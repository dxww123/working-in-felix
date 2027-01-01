//! TPTP FOF and TH0 problem emitter (`Felix.Checking.Backend.Tptp`).
//!
//! Automatically selects FOF when every premise and the goal are FOF-projectable
//! (`FoundationBackendClass::FofProjectable`), otherwise emits typed TH0.

use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fmt::Write as _;

use felix_core::{
    classify_canonical_fof_structure, classify_frozen_core, CanonicalTerm, CoreIntrinsicTag,
    CoreType, FoundationBackendClass, FrozenCheckedCore, ScopedCheckedCore,
};
use felix_provers::{PreparedVerificationRequest, VampireTaskMode, VerificationDialect};

use crate::identity::{GlobalId, ObjectClosure};

/// Hard cap on serialized TPTP problem size (16 MiB) so compact shared DAGs
/// (e.g. `2^40` abbreviation diamonds) fail cleanly instead of exhausting RAM
/// (`R13-G4-F7`).
pub const MAX_TPTP_PROBLEM_BYTES: usize = 16 * 1024 * 1024;

/// A budget counts bytes before they are appended. Optional FOF fragments
/// share one budget, including nested definitions still being constructed.
struct BoundedText<'a> {
    text: String,
    remaining: &'a Cell<usize>,
}

impl<'a> BoundedText<'a> {
    fn new(remaining: &'a Cell<usize>) -> Self {
        Self {
            text: String::new(),
            remaining,
        }
    }

    /// Transfer a finished fragment out of the scratch budget.
    fn finish(mut self) -> String {
        self.remaining.set(self.remaining.get() + self.text.len());
        std::mem::take(&mut self.text)
    }
}

impl fmt::Write for BoundedText<'_> {
    fn write_str(&mut self, value: &str) -> fmt::Result {
        let left = self
            .remaining
            .get()
            .checked_sub(value.len())
            .ok_or(fmt::Error)?;
        self.remaining.set(left);
        self.text.push_str(value);
        Ok(())
    }
}

impl Drop for BoundedText<'_> {
    fn drop(&mut self) {
        self.remaining.set(self.remaining.get() + self.text.len());
    }
}

fn intrinsic_name(tag: CoreIntrinsicTag) -> &'static str {
    match tag {
        CoreIntrinsicTag::Member => "flx_in",
        CoreIntrinsicTag::Empty => "flx_empty",
        CoreIntrinsicTag::PairSet => "flx_pairset",
        CoreIntrinsicTag::FamilyUnion => "flx_unions",
        CoreIntrinsicTag::PowerSet => "flx_pow",
        CoreIntrinsicTag::Sep => "flx_sep",
        CoreIntrinsicTag::Repl => "flx_repl",
        CoreIntrinsicTag::UnivOf => "flx_univ",
        CoreIntrinsicTag::ISetLfp => "flx_lfp",
        CoreIntrinsicTag::GlobalChoice => "flx_choice",
        CoreIntrinsicTag::OrderedPair => "flx_opair",
        CoreIntrinsicTag::FirstProjection => "flx_fst",
        CoreIntrinsicTag::SecondProjection => "flx_snd",
    }
}

fn write_th0_type(out: &mut BoundedText<'_>, ty: &CoreType) -> fmt::Result {
    enum Frame<'a> {
        Ty(&'a CoreType),
        Text(&'static str),
    }
    let mut stack = vec![Frame::Ty(ty)];
    while let Some(frame) = stack.pop() {
        match frame {
            Frame::Text(s) => out.write_str(s)?,
            Frame::Ty(cur) => match cur {
                CoreType::Prop => out.write_str("$o")?,
                CoreType::Set => out.write_str("$i")?,
                CoreType::Arrow(d, c) => {
                    out.write_char('(')?;
                    stack.push(Frame::Text(")"));
                    stack.push(Frame::Ty(c));
                    stack.push(Frame::Text(" > "));
                    stack.push(Frame::Ty(d));
                }
            },
        }
    }
    Ok(())
}

fn opaque_integer_symbol(n: i128) -> String {
    if n >= 0 {
        format!("flx_int_{n}")
    } else {
        format!("flx_neg_{}", n.unsigned_abs())
    }
}

/// Single-pass DAG-memoized collector for all TH0 declaration symbols
/// (`R13-G7-P2-12`: replaces 4 separate term traversals per premise/hyp/goal).
fn collect_th0_symbols(
    term: &CanonicalTerm<GlobalId>,
    intrinsics: &mut BTreeSet<CoreIntrinsicTag>,
    globals: &mut BTreeSet<GlobalId>,
    select_types: &mut BTreeSet<CoreType>,
    opaque_ints: &mut BTreeSet<String>,
) {
    use CanonicalTerm::*;
    let mut visited = std::collections::HashSet::new();
    let mut stack = vec![term];
    while let Some(cur) = stack.pop() {
        if !visited.insert(cur as *const CanonicalTerm<GlobalId> as usize) {
            continue;
        }
        match cur {
            Intrinsic(t) => {
                intrinsics.insert(*t);
            }
            Global(g) => {
                globals.insert(*g);
            }
            LogicalSelect(ty) => {
                select_types.insert(ty.clone());
            }
            OpaqueInteger(n) => {
                opaque_ints.insert(opaque_integer_symbol(n.0));
            }
            App(l, r) | And(l, r) | Or(l, r) | Imp(l, r) | Eq(_, l, r) => {
                stack.push(l);
                stack.push(r);
            }
            Lam(_, b) | Not(b) | Forall(_, b) | Exists(_, b) => stack.push(b),
            Bound(_) | Truth | Falsum => {}
        }
    }
}

/// Write a FOF term directly into `out`.
///
/// `ambient_locals` is the number of outer Skolemized local binders (`flx_c0..flx_c{k-1}`).
/// Write a FOF term iteratively into `out` (stack-safe on arbitrary nesting depth, H12).
/// `depth` is the number of quantifier binders entered inside this term.
fn write_fof_term(
    out: &mut BoundedText<'_>,
    term: &CanonicalTerm<GlobalId>,
    ambient_locals: usize,
    depth: usize,
) -> fmt::Result {
    use CanonicalTerm::*;
    enum Frame<'a> {
        Term(&'a CanonicalTerm<GlobalId>, usize),
        Text(&'static str),
    }
    let mut stack = vec![Frame::Term(term, depth)];
    while let Some(frame) = stack.pop() {
        match frame {
            Frame::Text(s) => out.write_str(s)?,
            Frame::Term(cur, d) => match cur {
                Bound(idx) => {
                    if *idx < d {
                        let lvl = d - 1 - *idx;
                        write!(out, "X{lvl}")?;
                    } else {
                        let local_idx = ambient_locals.saturating_sub(1 + (*idx - d));
                        write!(out, "flx_c{local_idx}")?;
                    }
                }
                Global(g) => {
                    write!(out, "flx_g{}", g.0)?;
                }
                Intrinsic(tag) => out.write_str(intrinsic_name(*tag))?,
                OpaqueInteger(n) => out.write_str(&opaque_integer_symbol(n.0))?,
                App(_, _) => {
                    let (head, args) = cur.application_spine();
                    stack.push(Frame::Text(")"));
                    for (i, a) in args.iter().enumerate().rev() {
                        stack.push(Frame::Term(a, d));
                        if i > 0 {
                            stack.push(Frame::Text(", "));
                        }
                    }
                    stack.push(Frame::Text("("));
                    stack.push(Frame::Term(head, d));
                }
                Falsum => out.write_str("$false")?,
                Truth => out.write_str("$true")?,
                Not(p) => {
                    out.write_str("(~(")?;
                    stack.push(Frame::Text("))"));
                    stack.push(Frame::Term(p, d));
                }
                And(l, r) => {
                    out.write_char('(')?;
                    stack.push(Frame::Text(")"));
                    stack.push(Frame::Term(r, d));
                    stack.push(Frame::Text(" & "));
                    stack.push(Frame::Term(l, d));
                }
                Or(l, r) => {
                    out.write_char('(')?;
                    stack.push(Frame::Text(")"));
                    stack.push(Frame::Term(r, d));
                    stack.push(Frame::Text(" | "));
                    stack.push(Frame::Term(l, d));
                }
                Imp(l, r) => {
                    out.write_char('(')?;
                    stack.push(Frame::Text(")"));
                    stack.push(Frame::Term(r, d));
                    stack.push(Frame::Text(" => "));
                    stack.push(Frame::Term(l, d));
                }
                Eq(CoreType::Prop, l, r) => {
                    out.write_char('(')?;
                    stack.push(Frame::Text(")"));
                    stack.push(Frame::Term(r, d));
                    stack.push(Frame::Text(" <=> "));
                    stack.push(Frame::Term(l, d));
                }
                Eq(_, l, r) => {
                    out.write_char('(')?;
                    stack.push(Frame::Text(")"));
                    stack.push(Frame::Term(r, d));
                    stack.push(Frame::Text(" = "));
                    stack.push(Frame::Term(l, d));
                }
                Forall(_, _) => {
                    let mut c = cur;
                    let mut count = 0usize;
                    out.write_str("(! [")?;
                    while let Forall(_, b) = c {
                        if count > 0 {
                            out.write_str(", ")?;
                        }
                        write!(out, "X{}", d + count)?;
                        count += 1;
                        c = b;
                    }
                    out.write_str("] : ")?;
                    stack.push(Frame::Text(")"));
                    stack.push(Frame::Term(c, d + count));
                }
                Exists(_, _) => {
                    let mut c = cur;
                    let mut count = 0usize;
                    out.write_str("(? [")?;
                    while let Exists(_, b) = c {
                        if count > 0 {
                            out.write_str(", ")?;
                        }
                        write!(out, "X{}", d + count)?;
                        count += 1;
                        c = b;
                    }
                    out.write_str("] : ")?;
                    stack.push(Frame::Text(")"));
                    stack.push(Frame::Term(c, d + count));
                }
                Lam(_, _) | LogicalSelect(_) => {
                    unreachable!("higher-order syntax must use TH0 dialect")
                }
            },
        }
    }
    Ok(())
}

/// Prefix-free, bijective canonical encoding of a full recursive `CoreType`
/// using only TPTP-safe lowercase identifier characters (`p` = Prop, `s` = Set,
/// `a<dom><cod>` = Arrow). Iterative for stack safety.
fn write_core_type_key(out: &mut BoundedText<'_>, ty: &CoreType) -> fmt::Result {
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        match cur {
            CoreType::Prop => out.write_char('p')?,
            CoreType::Set => out.write_char('s')?,
            CoreType::Arrow(dom, cod) => {
                out.write_char('a')?;
                stack.push(cod);
                stack.push(dom);
            }
        }
    }
    Ok(())
}

/// Write the unique TH0 constant name for `LogicalSelect(ty)`.
fn write_select_symbol(out: &mut BoundedText<'_>, ty: &CoreType) -> fmt::Result {
    out.write_str("flx_sel_")?;
    write_core_type_key(out, ty)
}

/// Write a TH0 term iteratively into `out` (stack-safe on arbitrary nesting depth, H12).
fn write_th0_term(
    out: &mut BoundedText<'_>,
    term: &CanonicalTerm<GlobalId>,
    ambient_locals: usize,
    depth: usize,
) -> fmt::Result {
    use CanonicalTerm::*;
    enum Frame<'a> {
        Term(&'a CanonicalTerm<GlobalId>, usize),
        Text(&'static str),
    }
    let mut stack = vec![Frame::Term(term, depth)];
    while let Some(frame) = stack.pop() {
        match frame {
            Frame::Text(s) => out.write_str(s)?,
            Frame::Term(cur, d) => match cur {
                Bound(idx) => {
                    if *idx < d {
                        let lvl = d - 1 - *idx;
                        write!(out, "X{lvl}")?;
                    } else {
                        let local_idx = ambient_locals.saturating_sub(1 + (*idx - d));
                        write!(out, "flx_c{local_idx}")?;
                    }
                }
                Global(g) => {
                    write!(out, "flx_g{}", g.0)?;
                }
                Intrinsic(tag) => out.write_str(intrinsic_name(*tag))?,
                LogicalSelect(ty) => {
                    write_select_symbol(out, ty)?;
                }
                OpaqueInteger(n) => out.write_str(&opaque_integer_symbol(n.0))?,
                App(f, a) => {
                    out.write_char('(')?;
                    stack.push(Frame::Text(")"));
                    stack.push(Frame::Term(a, d));
                    stack.push(Frame::Text(" @ "));
                    stack.push(Frame::Term(f, d));
                }
                Lam(ty, b) => {
                    write!(out, "(^ [X{d} : ")?;
                    write_th0_type(out, ty)?;
                    out.write_str("] : ")?;
                    stack.push(Frame::Text(")"));
                    stack.push(Frame::Term(b, d + 1));
                }
                Falsum => out.write_str("$false")?,
                Truth => out.write_str("$true")?,
                Not(p) => {
                    out.write_str("(~(")?;
                    stack.push(Frame::Text("))"));
                    stack.push(Frame::Term(p, d));
                }
                // Vampire's 5.0/5.1 CASC TH0 portfolio is pathologically sensitive to
                // native `&` / `|` in TH0 (matching Haskell `Felix.Checking.Backend.Tptp`
                // `vampireConjunction` / `vampireDisjunction`). Classically equivalent
                // implication encoding avoids TH0 timeouts while checked Core and
                // kernel replay retain native logical connectives.
                And(l, r) => {
                    out.write_str("((")?;
                    stack.push(Frame::Text(" => $false)) => $false)"));
                    stack.push(Frame::Term(r, d));
                    stack.push(Frame::Text(" => ("));
                    stack.push(Frame::Term(l, d));
                }
                Or(l, r) => {
                    out.write_str("((")?;
                    stack.push(Frame::Text(")"));
                    stack.push(Frame::Term(r, d));
                    stack.push(Frame::Text(" => $false) => "));
                    stack.push(Frame::Term(l, d));
                }
                Imp(l, r) => {
                    out.write_char('(')?;
                    stack.push(Frame::Text(")"));
                    stack.push(Frame::Term(r, d));
                    stack.push(Frame::Text(" => "));
                    stack.push(Frame::Term(l, d));
                }
                Eq(CoreType::Prop, l, r) => {
                    out.write_char('(')?;
                    stack.push(Frame::Text(")"));
                    stack.push(Frame::Term(r, d));
                    stack.push(Frame::Text(" <=> "));
                    stack.push(Frame::Term(l, d));
                }
                Eq(_, l, r) => {
                    out.write_char('(')?;
                    stack.push(Frame::Text(")"));
                    stack.push(Frame::Term(r, d));
                    stack.push(Frame::Text(" = "));
                    stack.push(Frame::Term(l, d));
                }
                Forall(ty, b) => {
                    write!(out, "(! [X{d} : ")?;
                    write_th0_type(out, ty)?;
                    out.write_str("] : ")?;
                    stack.push(Frame::Text(")"));
                    stack.push(Frame::Term(b, d + 1));
                }
                Exists(ty, b) => {
                    write!(out, "(? [X{d} : ")?;
                    write_th0_type(out, ty)?;
                    out.write_str("] : ")?;
                    stack.push(Frame::Text(")"));
                    stack.push(Frame::Term(b, d + 1));
                }
            },
        }
    }
    Ok(())
}

fn global_type_is_fof_compatible(ty: &CoreType) -> bool {
    let mut cur = ty;
    while let CoreType::Arrow(dom, cod) = cur {
        if **dom != CoreType::Set {
            return false;
        }
        cur = cod;
    }
    matches!(cur, CoreType::Set | CoreType::Prop)
}

fn term_globals_are_fof_compatible(
    closure: &ObjectClosure,
    term: &CanonicalTerm<GlobalId>,
) -> bool {
    use CanonicalTerm::*;
    let mut visited = std::collections::HashSet::new();
    let mut stack = vec![term];
    while let Some(cur) = stack.pop() {
        if !visited.insert(cur as *const CanonicalTerm<GlobalId> as usize) {
            continue;
        }
        match cur {
            Global(g) => {
                if !closure
                    .lookup_id(*g)
                    .map(|info| global_type_is_fof_compatible(&info.core_type))
                    .unwrap_or(false)
                {
                    return false;
                }
            }
            Bound(_) | Intrinsic(_) | LogicalSelect(_) | OpaqueInteger(_) | Truth | Falsum => {}
            App(a, b) | Imp(a, b) | And(a, b) | Or(a, b) | Eq(_, a, b) => {
                stack.push(a);
                stack.push(b);
            }
            Not(a) | Lam(_, a) | Forall(_, a) | Exists(_, a) => stack.push(a),
        }
    }
    true
}

pub(crate) fn term_is_fof_compatible(
    closure: &ObjectClosure,
    term: &CanonicalTerm<GlobalId>,
) -> bool {
    classify_canonical_fof_structure(term) == FoundationBackendClass::FofProjectable
        && term_globals_are_fof_compatible(closure, term)
}

/// Emit a complete Vampire TPTP request (FOF or TH0) from checked premises and goal.
///
/// All three former infallible entry points now return a `Result`. Use
/// `emit_tptp_problem(...)?` (likewise for the scoped variants) to propagate
/// a size error. The `try_emit_*` names are aliases of the same functions.
pub fn emit_tptp_problem(
    closure: &ObjectClosure,
    premises: &[(String, FrozenCheckedCore<GlobalId>)],
    goal: &FrozenCheckedCore<GlobalId>,
    mode: VampireTaskMode,
) -> Result<PreparedVerificationRequest, String> {
    emit_scoped_tptp_problem(
        closure,
        &[],
        &[],
        premises,
        &goal.embed_in_context(felix_core::CoreContext::empty()),
        mode,
    )
}

pub use emit_scoped_tptp_problem as try_emit_scoped_tptp_problem;
pub use emit_scoped_tptp_problem_with_options as try_emit_scoped_tptp_problem_with_options;
pub use emit_tptp_problem as try_emit_tptp_problem;

/// Diagnostic-only names live in a namespace rejected by the source checker.
/// Search receives typed premise origins, never these transport strings.
pub(crate) fn aux_selection_name(index: usize) -> String {
    format!("\0aux_select_{index}")
}

pub(crate) fn is_aux_selection_name(name: &str) -> bool {
    name.starts_with("\0aux_select_")
}

/// Format the canonical auxiliary foundation axiom premise label for `tag`.
#[inline]
pub fn aux_foundation_name(tag: felix_core::FoundationAxiomTag) -> String {
    format!("\0aux_foundation_{:02x}", tag.code())
}

/// Parse an auxiliary foundation axiom premise label back into its typed `FoundationAxiomTag`.
#[inline]
pub fn parse_aux_foundation_tag(name: &str) -> Option<felix_core::FoundationAxiomTag> {
    let hex = name.strip_prefix("\0aux_foundation_")?;
    if hex.len() != 2 {
        return None;
    }
    let code = u8::from_str_radix(hex, 16).ok()?;
    felix_core::FoundationAxiomTag::from_code(code).ok()
}

/// True iff `name` is an auxiliary foundation axiom premise label (`aux_foundation_XX`).
#[inline]
pub fn is_aux_foundation_name(name: &str) -> bool {
    parse_aux_foundation_tag(name).is_some()
}

/// True iff every ambient binder (`binder_types_outer_first`) that actually occurs free in
/// `terms` has `CoreType::Set` (so unused ambient HO binders never force pure-FOF goals to TH0,
/// matching Haskell `Problem.hs:160-203`, `R15-G6-P1-2`, `R15-G7-P1-4`).
pub fn active_ambient_binders_are_fof<'a>(
    binder_types_outer_first: &[CoreType],
    terms: impl IntoIterator<Item = &'a CanonicalTerm<GlobalId>>,
) -> bool {
    if binder_types_outer_first
        .iter()
        .all(|ty| *ty == CoreType::Set)
    {
        return true;
    }
    let ambient = binder_types_outer_first.len();
    let mut stack: Vec<(&CanonicalTerm<GlobalId>, usize)> = Vec::new();
    let mut seen: Option<std::collections::HashSet<(usize, usize)>> = None;
    let mut steps = 0usize;
    for root in terms {
        stack.push((root, 0));
    }
    while let Some((cur, depth)) = stack.pop() {
        steps += 1;
        if steps > 16 {
            let map = seen.get_or_insert_with(std::collections::HashSet::new);
            if !map.insert((cur as *const CanonicalTerm<GlobalId> as usize, depth)) {
                continue;
            }
        }
        match cur {
            CanonicalTerm::Bound(ix) => {
                if *ix >= depth {
                    let off = *ix - depth;
                    if off < ambient && binder_types_outer_first[ambient - 1 - off] != CoreType::Set
                    {
                        return false;
                    }
                }
            }
            CanonicalTerm::Not(inner) => stack.push((inner.as_ref(), depth)),
            CanonicalTerm::Lam(_, body)
            | CanonicalTerm::Forall(_, body)
            | CanonicalTerm::Exists(_, body) => stack.push((body.as_ref(), depth + 1)),
            CanonicalTerm::And(l, r)
            | CanonicalTerm::Or(l, r)
            | CanonicalTerm::Imp(l, r)
            | CanonicalTerm::Eq(_, l, r)
            | CanonicalTerm::App(l, r) => {
                stack.push((r.as_ref(), depth));
                stack.push((l.as_ref(), depth));
            }
            CanonicalTerm::Truth
            | CanonicalTerm::Falsum
            | CanonicalTerm::Global(_)
            | CanonicalTerm::Intrinsic(_)
            | CanonicalTerm::LogicalSelect(_)
            | CanonicalTerm::OpaqueInteger(_) => {}
        }
    }
    true
}

/// Emit a scoped TPTP problem directly from local binders (Skolemized as `flx_c0..flx_c{k-1}`),
/// separate deduplicated local hypothesis axioms (`local_0..`), global premises (`ax_0..`),
/// and the scoped `goal` conjecture — matching Haskell `Felix.Checking.Backend.Tptp`.
pub fn emit_scoped_tptp_problem_with_options(
    closure: &ObjectClosure,
    binder_types_outer_first: &[CoreType],
    local_hyps: &[&ScopedCheckedCore<GlobalId>],
    premises: &[(String, FrozenCheckedCore<GlobalId>)],
    goal: &ScopedCheckedCore<GlobalId>,
    mode: VampireTaskMode,
    allow_ho_setext: bool,
) -> Result<PreparedVerificationRequest, String> {
    emit_with_limit(
        closure,
        binder_types_outer_first,
        local_hyps,
        premises,
        goal,
        mode,
        allow_ho_setext,
        MAX_TPTP_PROBLEM_BYTES,
    )
    .map_err(|_| {
        format!("serialized TPTP problem exceeds {MAX_TPTP_PROBLEM_BYTES} byte safety cap")
    })
}

#[allow(clippy::too_many_arguments)]
fn emit_with_limit(
    closure: &ObjectClosure,
    binder_types_outer_first: &[CoreType],
    local_hyps: &[&ScopedCheckedCore<GlobalId>],
    premises: &[(String, FrozenCheckedCore<GlobalId>)],
    goal: &ScopedCheckedCore<GlobalId>,
    mode: VampireTaskMode,
    allow_ho_setext: bool,
    limit: usize,
) -> Result<PreparedVerificationRequest, fmt::Error> {
    let ambient = binder_types_outer_first.len();
    let binders_fof = active_ambient_binders_are_fof(
        binder_types_outer_first,
        std::iter::once(goal.term()).chain(local_hyps.iter().map(|h| h.term())),
    );
    let all_fof = binders_fof
        && premises.iter().all(|(_, p)| {
            classify_frozen_core(p) == FoundationBackendClass::FofProjectable
                && term_globals_are_fof_compatible(closure, p.term())
        })
        && local_hyps.iter().all(|h| {
            classify_canonical_fof_structure(h.term()) == FoundationBackendClass::FofProjectable
                && term_globals_are_fof_compatible(closure, h.term())
        })
        && classify_canonical_fof_structure(goal.term()) == FoundationBackendClass::FofProjectable
        && term_globals_are_fof_compatible(closure, goal.term());

    let dialect = if all_fof {
        VerificationDialect::Fof
    } else {
        VerificationDialect::Th0
    };

    let budget = Cell::new(limit);
    let mut out = BoundedText::new(&budget);
    match dialect {
        VerificationDialect::Fof => {
            for (idx, (_name, prem)) in premises.iter().enumerate() {
                write!(out, "fof(ax_{idx}, axiom, ")?;
                write_fof_term(&mut out, prem.term(), 0, 0)?;
                out.write_str(").\n")?;
            }
            for (idx, hyp) in local_hyps.iter().enumerate() {
                write!(out, "fof(local_{idx}, axiom, ")?;
                write_fof_term(&mut out, hyp.term(), ambient, 0)?;
                out.write_str(").\n")?;
            }
            out.write_str("fof(goal, conjecture, ")?;
            write_fof_term(&mut out, goal.term(), ambient, 0)?;
            out.write_str(").\n")?;
        }
        VerificationDialect::Th0 => {
            let mut intrinsics = BTreeSet::new();
            let mut globals = BTreeSet::new();
            let mut select_types = BTreeSet::new();
            let mut opaque_ints = BTreeSet::new();
            for (_, p) in premises {
                collect_th0_symbols(
                    p.term(),
                    &mut intrinsics,
                    &mut globals,
                    &mut select_types,
                    &mut opaque_ints,
                );
                globals.extend(p.globals());
            }
            for h in local_hyps {
                collect_th0_symbols(
                    h.term(),
                    &mut intrinsics,
                    &mut globals,
                    &mut select_types,
                    &mut opaque_ints,
                );
            }
            collect_th0_symbols(
                goal.term(),
                &mut intrinsics,
                &mut globals,
                &mut select_types,
                &mut opaque_ints,
            );

            for tag in intrinsics {
                let name = intrinsic_name(tag);
                write!(out, "thf(ty_{name}, type, {name} : ")?;
                write_th0_type(&mut out, &tag.core_type())?;
                out.write_str(").\n")?;
            }
            for sym in opaque_ints {
                writeln!(out, "thf(ty_{sym}, type, {sym} : $i).")?;
            }
            for ty in select_types {
                let sel_ty =
                    CoreType::arrow(CoreType::arrow(ty.clone(), CoreType::Prop), ty.clone());
                out.write_str("thf(ty_")?;
                write_select_symbol(&mut out, &ty)?;
                out.write_str(", type, ")?;
                write_select_symbol(&mut out, &ty)?;
                out.write_str(" : ")?;
                write_th0_type(&mut out, &sel_ty)?;
                out.write_str(").\n")?;
            }
            for (idx, ty) in binder_types_outer_first.iter().enumerate() {
                write!(out, "thf(ty_flx_c{idx}, type, flx_c{idx} : ")?;
                write_th0_type(&mut out, ty)?;
                out.write_str(").\n")?;
            }
            for g in globals {
                if let Some(info) = closure.lookup_id(g) {
                    write!(out, "thf(ty_flx_g{}, type, flx_g{} : ", g.0, g.0)?;
                    write_th0_type(&mut out, &info.core_type)?;
                    out.write_str(").\n")?;
                }
            }
            for (idx, (_name, prem)) in premises.iter().enumerate() {
                write!(out, "thf(ax_{idx}, axiom, ")?;
                write_th0_term(&mut out, prem.term(), 0, 0)?;
                out.write_str(").\n")?;
            }
            for (idx, hyp) in local_hyps.iter().enumerate() {
                write!(out, "thf(local_{idx}, axiom, ")?;
                write_th0_term(&mut out, hyp.term(), ambient, 0)?;
                out.write_str(").\n")?;
            }
            out.write_str("thf(goal, conjecture, ")?;
            write_th0_term(&mut out, goal.term(), ambient, 0)?;
            out.write_str(").\n")?;
        }
    }

    let th0_req = PreparedVerificationRequest {
        dialect,
        mode,
        problem_text: out.finish(),
        fallback: None,
    };
    if dialect == VerificationDialect::Th0 {
        if let Some(mut abs_fof) = try_emit_abstracted_fof_problem_with_options(
            closure,
            binder_types_outer_first,
            local_hyps,
            premises,
            goal,
            mode,
            allow_ho_setext,
            limit,
        ) {
            abs_fof.fallback = Some(th0_req.into());
            return Ok(abs_fof);
        }
    }
    Ok(th0_req)
}

/// As above, with higher-order set extensionality enabled.
pub fn emit_scoped_tptp_problem(
    closure: &ObjectClosure,
    binder_types_outer_first: &[CoreType],
    local_hyps: &[&ScopedCheckedCore<GlobalId>],
    premises: &[(String, FrozenCheckedCore<GlobalId>)],
    goal: &ScopedCheckedCore<GlobalId>,
    mode: VampireTaskMode,
) -> Result<PreparedVerificationRequest, String> {
    emit_scoped_tptp_problem_with_options(
        closure,
        binder_types_outer_first,
        local_hyps,
        premises,
        goal,
        mode,
        true,
    )
}

/// Expected arity of a first-order (`Set -> ... -> Set|Prop`) type, or `None`
/// if higher-order.
fn fof_arity(ty: &CoreType) -> Option<usize> {
    let mut arity = 0usize;
    let mut cur = ty;
    loop {
        match cur {
            CoreType::Set | CoreType::Prop => return Some(arity),
            CoreType::Arrow(dom, cod) if **dom == CoreType::Set => {
                arity += 1;
                cur = cod;
            }
            _ => return None,
        }
    }
}

/// Return `Some(n)` iff `ty` is `Set -> ... -> Set -> Set` (`n` arguments returning `CoreType::Set`).
fn fof_set_arity(ty: &CoreType) -> Option<usize> {
    let mut cur = ty;
    let mut n = 0usize;
    loop {
        match cur {
            CoreType::Set => return Some(n),
            CoreType::Arrow(dom, cod) if **dom == CoreType::Set => {
                n += 1;
                cur = cod;
            }
            _ => return None,
        }
    }
}

/// Return `true` iff `ty` takes exactly `n` arguments (possibly higher-order)
/// and returns `CoreType::Set`.
fn returns_set_after_n_args(ty: &CoreType, n: usize) -> bool {
    let mut cur = ty;
    for _ in 0..n {
        let CoreType::Arrow(_, cod) = cur else {
            return false;
        };
        cur = cod;
    }
    *cur == CoreType::Set
}

fn is_ho_set_app(
    closure: &ObjectClosure,
    head: &CanonicalTerm<GlobalId>,
    arg_count: usize,
) -> bool {
    match head {
        CanonicalTerm::Intrinsic(
            CoreIntrinsicTag::Sep | CoreIntrinsicTag::Repl | CoreIntrinsicTag::ISetLfp,
        ) => arg_count == 2,
        CanonicalTerm::LogicalSelect(CoreType::Set) => arg_count == 1,
        CanonicalTerm::Global(g) => closure.lookup_id(*g).is_some_and(|info| {
            fof_arity(&info.core_type).is_none()
                && returns_set_after_n_args(&info.core_type, arg_count)
        }),
        _ => false,
    }
}

/// Maximum recursion depth for best-effort FOF abstraction of higher-order
/// problems. Deep terms exceeding this bound cleanly abort abstraction and
/// fall back to the iterative TH0 encoder without risking stack overflow.
const MAX_HO_ABS_DEPTH: usize = 128;

/// Unshift all free de Bruijn indices `>= cutoff + amount` down by `amount`
/// using the unified iterative DAG-memoized `unshift_canonical_dag` (`R13-G4-F7`, `R13-G7-P2-17`).
fn unshift_canonical(
    amount: usize,
    cutoff: usize,
    term: &CanonicalTerm<GlobalId>,
    rec_depth: usize,
) -> Result<Option<CanonicalTerm<GlobalId>>, ()> {
    if rec_depth >= MAX_HO_ABS_DEPTH {
        return Err(());
    }
    Ok(crate::elaboration::unshift_canonical_dag(
        term,
        amount,
        cutoff,
        Some(1_048_576),
    ))
}

/// Iterative, zero-allocation DAG-memoized check that `term` has NO free binder index in
/// `0..cutoff` (avoiding allocating a shifted clone via `unshift_canonical`, `R15-G7-P2-1`).
fn term_free_of_inner_binders(term: &CanonicalTerm<GlobalId>, cutoff: usize) -> bool {
    if cutoff == 0 {
        return true;
    }
    let mut stack = vec![(term, 0usize)];
    let mut seen: Option<std::collections::HashSet<(usize, usize)>> = None;
    let mut steps = 0usize;
    while let Some((cur, depth)) = stack.pop() {
        steps += 1;
        if steps > 16 {
            let map = seen.get_or_insert_with(std::collections::HashSet::new);
            if !map.insert((cur as *const CanonicalTerm<GlobalId> as usize, depth)) {
                continue;
            }
        }
        match cur {
            CanonicalTerm::Bound(ix) => {
                if *ix >= depth && *ix < depth + cutoff {
                    return false;
                }
            }
            CanonicalTerm::Not(inner) => stack.push((inner.as_ref(), depth)),
            CanonicalTerm::Lam(_, body)
            | CanonicalTerm::Forall(_, body)
            | CanonicalTerm::Exists(_, body) => stack.push((body.as_ref(), depth + 1)),
            CanonicalTerm::And(l, r)
            | CanonicalTerm::Or(l, r)
            | CanonicalTerm::Imp(l, r)
            | CanonicalTerm::Eq(_, l, r)
            | CanonicalTerm::App(l, r) => {
                stack.push((r.as_ref(), depth));
                stack.push((l.as_ref(), depth));
            }
            CanonicalTerm::Truth
            | CanonicalTerm::Falsum
            | CanonicalTerm::Global(_)
            | CanonicalTerm::Intrinsic(_)
            | CanonicalTerm::LogicalSelect(_)
            | CanonicalTerm::OpaqueInteger(_) => {}
        }
    }
    true
}

/// Check if `term` (occurring at `inner_depth` inside an HO abstraction) is a `CoreType::Set`
/// term free of inner binders `0..inner_depth` that can be lifted as a FOF parameter of `flx_ho_k`.
/// Returns `Err(())` if recursion depth exceeds `MAX_HO_ABS_DEPTH` so callers fail closed
/// instead of silently dropping quantified variables.
fn is_liftable_closed_set_term(
    closure: &ObjectClosure,
    term: &CanonicalTerm<GlobalId>,
    binder_types_outer_first: &[CoreType],
    outer_depth: usize,
    inner_depth: usize,
    rec_depth: usize,
) -> Result<bool, ()> {
    is_liftable_closed_set_term_memo(
        closure,
        term,
        binder_types_outer_first,
        outer_depth,
        inner_depth,
        rec_depth,
        &mut None,
    )
}

fn is_liftable_closed_set_term_memo(
    closure: &ObjectClosure,
    term: &CanonicalTerm<GlobalId>,
    binder_types_outer_first: &[CoreType],
    outer_depth: usize,
    inner_depth: usize,
    rec_depth: usize,
    memo: &mut Option<std::collections::HashMap<(usize, usize), bool>>,
) -> Result<bool, ()> {
    use CanonicalTerm::*;
    if rec_depth >= MAX_HO_ABS_DEPTH {
        return Err(());
    }
    let key = (term as *const CanonicalTerm<GlobalId> as usize, inner_depth);
    if let Some(map) = memo.as_ref() {
        if let Some(&cached) = map.get(&key) {
            return Ok(cached);
        }
    }
    let ambient_locals = binder_types_outer_first.len();
    let res = match term {
        Bound(idx) => {
            if *idx < inner_depth {
                false
            } else {
                let outer_idx = *idx - inner_depth;
                if outer_idx < outer_depth {
                    true
                } else {
                    let local_off = outer_idx - outer_depth;
                    local_off < ambient_locals
                        && binder_types_outer_first[ambient_locals - 1 - local_off] == CoreType::Set
                }
            }
        }
        OpaqueInteger(_) => true,
        Global(g) => closure
            .lookup_id(*g)
            .is_some_and(|info| info.core_type == CoreType::Set),
        Intrinsic(tag) => tag.core_type() == CoreType::Set,
        App(_, _) => {
            let (head, args) = term.application_spine();
            if is_ho_set_app(closure, head, args.len()) {
                term_free_of_inner_binders(term, inner_depth)
            } else {
                let expected = match head {
                    Global(g) => closure
                        .lookup_id(*g)
                        .and_then(|info| fof_set_arity(&info.core_type)),
                    Intrinsic(tag) => fof_set_arity(&tag.core_type()),
                    _ => None,
                };
                if expected != Some(args.len()) {
                    false
                } else {
                    let mut all_ok = true;
                    for a in args {
                        if !is_liftable_closed_set_term_memo(
                            closure,
                            a,
                            binder_types_outer_first,
                            outer_depth,
                            inner_depth,
                            rec_depth + 1,
                            memo,
                        )? {
                            all_ok = false;
                            break;
                        }
                    }
                    all_ok
                }
            }
        }
        _ => false,
    };
    if let Some(map) = memo.as_mut() {
        map.insert(key, res);
    }
    Ok(res)
}

/// Unsupported higher-order premises may be skipped. Exceeding any depth,
/// key or text budget abandons the entire optional abstraction.
#[derive(Debug, PartialEq)]
enum AbsError {
    Unsupported,
    Abort,
}

impl From<fmt::Error> for AbsError {
    fn from(_: fmt::Error) -> Self {
        Self::Abort
    }
}

struct HoGlobalApp {
    global_id: GlobalId,
    param_count: usize,
    closed_args: Vec<CanonicalTerm<GlobalId>>,
}

struct HoAbsCtx<'a> {
    closure: &'a ObjectClosure,
    ho_table: BTreeMap<String, usize>,
    budget: &'a Cell<usize>,
    key_limit: usize,
    remaining_key_bytes: usize,
    sep_repl_axioms: Vec<BoundedText<'a>>,
    ho_global_apps: Vec<HoGlobalApp>,
}

impl<'a> HoAbsCtx<'a> {
    fn new(closure: &'a ObjectClosure, budget: &'a Cell<usize>, key_limit: usize) -> Self {
        Self {
            closure,
            ho_table: BTreeMap::new(),
            budget,
            key_limit,
            remaining_key_bytes: key_limit,
            sep_repl_axioms: Vec::new(),
            ho_global_apps: Vec::new(),
        }
    }

    fn abstract_ho_set_term(
        &mut self,
        term: &CanonicalTerm<GlobalId>,
        binder_types_outer_first: &[CoreType],
        depth: usize,
        rec_depth: usize,
    ) -> Result<(usize, Vec<CanonicalTerm<GlobalId>>), AbsError> {
        if rec_depth >= MAX_HO_ABS_DEPTH {
            return Err(AbsError::Abort);
        }
        // Allow one bounded candidate even when the retained-key budget is
        // full. A repeated template can then still reuse its existing ID.
        let candidate = Cell::new(self.key_limit);
        let mut key = BoundedText::new(&candidate);
        let mut params: Vec<CanonicalTerm<GlobalId>> = Vec::new();
        let mut flags = HoTemplateFlags::default();
        write_ho_template_key_root(
            self.closure,
            &mut key,
            term,
            binder_types_outer_first,
            depth,
            &mut params,
            &mut flags,
            rec_depth + 1,
        )?;
        let key = key.finish();
        if let Some(&id) = self.ho_table.get(&key) {
            return Ok((id, params));
        }
        self.remaining_key_bytes = self
            .remaining_key_bytes
            .checked_sub(key.len())
            .ok_or(AbsError::Abort)?;
        let id = self.ho_table.len();
        self.ho_table.insert(key, id);
        if let Err(AbsError::Abort) = self.register_ho_definition(
            id,
            term,
            binder_types_outer_first,
            depth,
            &params,
            flags.has_non_set_ambient,
            rec_depth + 1,
        ) {
            return Err(AbsError::Abort);
        }
        Ok((id, params))
    }

    /// For newly abstracted `Sep`/`Repl` terms, emit their exact sound first-order
    /// defining membership axioms; for higher-order global applications (`graphOnDomainOp`, etc.),
    /// record their closed templates so cited HO axioms can be soundly instantiated in FOF.
    #[allow(clippy::too_many_arguments)]
    fn register_ho_definition(
        &mut self,
        id: usize,
        term: &CanonicalTerm<GlobalId>,
        binder_types_outer_first: &[CoreType],
        outer_depth: usize,
        params: &[CanonicalTerm<GlobalId>],
        has_non_set_ambient: bool,
        rec_depth: usize,
    ) -> Result<(), AbsError> {
        if rec_depth >= MAX_HO_ABS_DEPTH {
            return Err(AbsError::Abort);
        }
        let m = params.len();
        let (head, args) = term.application_spine();
        match head {
            CanonicalTerm::Intrinsic(tag @ (CoreIntrinsicTag::Sep | CoreIntrinsicTag::Repl))
                if args.len() == 2 =>
            {
                let CanonicalTerm::Lam(CoreType::Set, body) = args[1] else {
                    return Ok(());
                };
                let rebind = |t, inner| {
                    rebind_outer_to_params(
                        self.closure,
                        t,
                        binder_types_outer_first,
                        outer_depth,
                        inner,
                        params,
                        true,
                        rec_depth + 1,
                    )
                };
                let (Some(base), Some(body)) = (rebind(args[0], 0), rebind(body, 1)) else {
                    return Ok(());
                };
                // Write the whole definition transactionally. An unsupported
                // body drops this fragment, including its byte charge.
                let mut ax = BoundedText::new(self.budget);
                write!(ax, "fof(ax_ho_def_{id}, axiom, (! [")?;
                for i in 0..=m {
                    if i > 0 {
                        ax.write_str(", ")?;
                    }
                    write!(ax, "X{i}")?;
                }
                write!(ax, "] : (flx_in(X{m}, flx_ho_{id}")?;
                if m > 0 {
                    ax.write_char('(')?;
                    for i in 0..m {
                        if i > 0 {
                            ax.write_str(", ")?;
                        }
                        write!(ax, "X{i}")?;
                    }
                    ax.write_char(')')?;
                }
                if *tag == CoreIntrinsicTag::Sep {
                    write!(ax, ") <=> (flx_in(X{m}, ")?;
                    self.try_write_fof_term(
                        &mut ax,
                        &felix_core::shift_canonical(1, 0, &base),
                        binder_types_outer_first,
                        m + 1,
                        rec_depth + 1,
                    )?;
                    ax.write_str(") & ")?;
                    self.try_write_fof_term(
                        &mut ax,
                        &body,
                        binder_types_outer_first,
                        m + 1,
                        rec_depth + 1,
                    )?;
                    ax.write_str(")))).")?;
                } else {
                    let x_var = m + 1;
                    write!(ax, ") <=> (? [X{x_var}] : (flx_in(X{x_var}, ")?;
                    self.try_write_fof_term(
                        &mut ax,
                        &felix_core::shift_canonical(2, 0, &base),
                        binder_types_outer_first,
                        m + 2,
                        rec_depth + 1,
                    )?;
                    write!(ax, ") & (X{m} = ")?;
                    self.try_write_fof_term(
                        &mut ax,
                        &felix_core::shift_canonical(1, 1, &body),
                        binder_types_outer_first,
                        m + 2,
                        rec_depth + 1,
                    )?;
                    ax.write_str(")))))).")?;
                }
                self.sep_repl_axioms.push(ax);
            }
            CanonicalTerm::Global(g) if !has_non_set_ambient => {
                let mut closed_args = Vec::with_capacity(args.len());
                let mut ok = true;
                for a in args {
                    if let Some(ca) = rebind_outer_to_params(
                        self.closure,
                        a,
                        binder_types_outer_first,
                        outer_depth,
                        0,
                        params,
                        false,
                        rec_depth + 1,
                    ) {
                        closed_args.push(ca);
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    self.ho_global_apps.push(HoGlobalApp {
                        global_id: *g,
                        param_count: m,
                        closed_args,
                    });
                }
            }
            _ => {}
        }
        Ok(())
    }

    /// Roll back skipped premises. A limit error aborts the FOF attempt.
    fn try_axiom(
        &mut self,
        out: &mut BoundedText<'_>,
        label: fmt::Arguments<'_>,
        term: &CanonicalTerm<GlobalId>,
        binders: &[CoreType],
    ) -> Option<bool> {
        let mut ax = BoundedText::new(self.budget);
        write!(ax, "fof({label}, axiom, ").ok()?;
        match self.try_write_fof_term(&mut ax, term, binders, 0, 0) {
            Ok(()) => {
                ax.write_str(").\n").ok()?;
                out.write_str(&ax.finish()).ok()?;
                Some(true)
            }
            Err(AbsError::Unsupported) => Some(false),
            Err(AbsError::Abort) => None,
        }
    }

    fn try_write_fof_term(
        &mut self,
        out: &mut BoundedText<'_>,
        term: &CanonicalTerm<GlobalId>,
        binder_types_outer_first: &[CoreType],
        depth: usize,
        rec_depth: usize,
    ) -> Result<(), AbsError> {
        use CanonicalTerm::*;
        if rec_depth >= MAX_HO_ABS_DEPTH {
            return Err(AbsError::Abort);
        }
        let next_rec = rec_depth + 1;
        let ambient_locals = binder_types_outer_first.len();
        match term {
            Bound(idx) => {
                if *idx < depth {
                    let lvl = depth - 1 - *idx;
                    write!(out, "X{lvl}")?
                } else {
                    let off = *idx - depth;
                    if off >= ambient_locals {
                        return Err(AbsError::Unsupported);
                    }
                    let local_idx = ambient_locals - 1 - off;
                    if binder_types_outer_first[local_idx] != CoreType::Set {
                        return Err(AbsError::Unsupported);
                    }
                    write!(out, "flx_c{local_idx}")?
                }
            }
            Global(g) => {
                let Some(info) = self.closure.lookup_id(*g) else {
                    return Err(AbsError::Unsupported);
                };
                if fof_arity(&info.core_type) != Some(0) {
                    return Err(AbsError::Unsupported);
                }
                write!(out, "flx_g{}", g.0)?
            }
            Intrinsic(tag) => {
                if fof_arity(&tag.core_type()) != Some(0) {
                    return Err(AbsError::Unsupported);
                }
                out.write_str(intrinsic_name(*tag))?
            }
            OpaqueInteger(n) => {
                if n.0 >= 0 {
                    write!(out, "flx_int_{}", n.0)?;
                } else {
                    write!(out, "flx_neg_{}", n.0.unsigned_abs())?;
                }
            }
            App(_, _) => {
                let (head, args) = term.application_spine();
                if is_ho_set_app(self.closure, head, args.len()) {
                    let (id, params) =
                        self.abstract_ho_set_term(term, binder_types_outer_first, depth, next_rec)?;
                    write!(out, "flx_ho_{id}")?;
                    if !params.is_empty() {
                        out.write_char('(')?;
                        for (i, p) in params.iter().enumerate() {
                            if i > 0 {
                                out.write_str(", ")?;
                            }
                            self.try_write_fof_term(
                                out,
                                p,
                                binder_types_outer_first,
                                depth,
                                next_rec,
                            )?;
                        }
                        out.write_char(')')?;
                    }
                    return Ok(());
                }
                let expected = match head {
                    Global(g) => self
                        .closure
                        .lookup_id(*g)
                        .and_then(|info| fof_arity(&info.core_type)),
                    Intrinsic(tag) => fof_arity(&tag.core_type()),
                    _ => None,
                };
                if expected != Some(args.len()) {
                    return Err(AbsError::Unsupported);
                }
                match head {
                    Global(g) => {
                        write!(out, "flx_g{}", g.0)?;
                    }
                    Intrinsic(tag) => out.write_str(intrinsic_name(*tag))?,
                    _ => return Err(AbsError::Unsupported),
                }
                if !args.is_empty() {
                    out.write_char('(')?;
                    for (i, a) in args.iter().enumerate() {
                        if i > 0 {
                            out.write_str(", ")?;
                        }
                        self.try_write_fof_term(out, a, binder_types_outer_first, depth, next_rec)?;
                    }
                    out.write_char(')')?;
                }
            }
            Falsum => out.write_str("$false")?,
            Truth => out.write_str("$true")?,
            Not(p) => {
                out.write_str("(~(")?;
                self.try_write_fof_term(out, p, binder_types_outer_first, depth, next_rec)?;
                out.write_str("))")?
            }
            And(l, r) => {
                out.write_char('(')?;
                self.try_write_fof_term(out, l, binder_types_outer_first, depth, next_rec)?;
                out.write_str(" & ")?;
                self.try_write_fof_term(out, r, binder_types_outer_first, depth, next_rec)?;
                out.write_char(')')?
            }
            Or(l, r) => {
                out.write_char('(')?;
                self.try_write_fof_term(out, l, binder_types_outer_first, depth, next_rec)?;
                out.write_str(" | ")?;
                self.try_write_fof_term(out, r, binder_types_outer_first, depth, next_rec)?;
                out.write_char(')')?
            }
            Imp(l, r) => {
                out.write_char('(')?;
                self.try_write_fof_term(out, l, binder_types_outer_first, depth, next_rec)?;
                out.write_str(" => ")?;
                self.try_write_fof_term(out, r, binder_types_outer_first, depth, next_rec)?;
                out.write_char(')')?
            }
            Eq(CoreType::Prop, l, r) => {
                out.write_char('(')?;
                self.try_write_fof_term(out, l, binder_types_outer_first, depth, next_rec)?;
                out.write_str(" <=> ")?;
                self.try_write_fof_term(out, r, binder_types_outer_first, depth, next_rec)?;
                out.write_char(')')?
            }
            Eq(CoreType::Set, l, r) => {
                out.write_char('(')?;
                self.try_write_fof_term(out, l, binder_types_outer_first, depth, next_rec)?;
                out.write_str(" = ")?;
                self.try_write_fof_term(out, r, binder_types_outer_first, depth, next_rec)?;
                out.write_char(')')?
            }
            Eq(_, _, _) => return Err(AbsError::Unsupported),
            Forall(ty, _) => {
                if *ty != CoreType::Set {
                    return Err(AbsError::Unsupported);
                }
                let mut cur = term;
                let mut count = 0usize;
                out.write_str("(! [")?;
                while let Forall(bty, b) = cur {
                    if *bty != CoreType::Set {
                        return Err(AbsError::Unsupported);
                    }
                    if count > 0 {
                        out.write_str(", ")?;
                    }
                    write!(out, "X{}", depth + count)?;
                    count += 1;
                    cur = b;
                }
                out.write_str("] : ")?;
                self.try_write_fof_term(
                    out,
                    cur,
                    binder_types_outer_first,
                    depth + count,
                    next_rec,
                )?;
                out.write_char(')')?
            }
            Exists(ty, _) => {
                if *ty != CoreType::Set {
                    return Err(AbsError::Unsupported);
                }
                let mut cur = term;
                let mut count = 0usize;
                out.write_str("(? [")?;
                while let Exists(bty, b) = cur {
                    if *bty != CoreType::Set {
                        return Err(AbsError::Unsupported);
                    }
                    if count > 0 {
                        out.write_str(", ")?;
                    }
                    write!(out, "X{}", depth + count)?;
                    count += 1;
                    cur = b;
                }
                out.write_str("] : ")?;
                self.try_write_fof_term(
                    out,
                    cur,
                    binder_types_outer_first,
                    depth + count,
                    next_rec,
                )?;
                out.write_char(')')?
            }
            Lam(_, _) | LogicalSelect(_) => return Err(AbsError::Unsupported),
        }
        Ok(())
    }
}

#[derive(Default)]
struct HoTemplateFlags {
    has_non_set_ambient: bool,
    lift_memo: Option<std::collections::HashMap<(usize, usize), bool>>,
}

#[allow(clippy::too_many_arguments)]
fn write_ho_template_key_root(
    closure: &ObjectClosure,
    out: &mut BoundedText<'_>,
    term: &CanonicalTerm<GlobalId>,
    binder_types_outer_first: &[CoreType],
    outer_depth: usize,
    params: &mut Vec<CanonicalTerm<GlobalId>>,
    flags: &mut HoTemplateFlags,
    rec_depth: usize,
) -> Result<(), AbsError> {
    if rec_depth >= MAX_HO_ABS_DEPTH {
        return Err(AbsError::Abort);
    }
    let (head, args) = term.application_spine();
    write_ho_template_head(out, head)?;
    let _ = flags
        .lift_memo
        .get_or_insert_with(std::collections::HashMap::new);
    for a in args {
        out.write_char('@')?;
        write_ho_template_key(
            closure,
            out,
            a,
            binder_types_outer_first,
            outer_depth,
            0,
            params,
            flags,
            rec_depth + 1,
        )?;
    }
    Ok(())
}

fn write_ho_template_head(
    out: &mut BoundedText<'_>,
    head: &CanonicalTerm<GlobalId>,
) -> Result<(), AbsError> {
    match head {
        CanonicalTerm::Global(g) => write!(out, "g{}", g.0)?,
        CanonicalTerm::Intrinsic(tag) => out.write_str(intrinsic_name(*tag))?,
        CanonicalTerm::LogicalSelect(ty) => {
            out.write_str("sel_")?;
            write_core_type_key(out, ty)?;
        }
        _ => return Err(AbsError::Abort),
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn write_ho_template_key(
    closure: &ObjectClosure,
    out: &mut BoundedText<'_>,
    term: &CanonicalTerm<GlobalId>,
    binder_types_outer_first: &[CoreType],
    outer_depth: usize,
    inner_depth: usize,
    params: &mut Vec<CanonicalTerm<GlobalId>>,
    flags: &mut HoTemplateFlags,
    rec_depth: usize,
) -> Result<(), AbsError> {
    use CanonicalTerm::*;
    if rec_depth >= MAX_HO_ABS_DEPTH {
        return Err(AbsError::Abort);
    }
    let next_rec = rec_depth + 1;
    let Ok(liftable) = is_liftable_closed_set_term_memo(
        closure,
        term,
        binder_types_outer_first,
        outer_depth,
        inner_depth,
        next_rec,
        &mut flags.lift_memo,
    ) else {
        return Err(AbsError::Abort);
    };
    if liftable {
        let Ok(unshifted_opt) = unshift_canonical(inner_depth, 0, term, next_rec) else {
            return Err(AbsError::Abort);
        };
        if let Some(unshifted) = unshifted_opt {
            let pos = if let Some(p) = params.iter().position(|x| *x == unshifted) {
                p
            } else {
                let p = params.len();
                params.push(unshifted);
                p
            };
            write!(out, "P{pos}")?;
            return Ok(());
        }
    }
    let ambient_locals = binder_types_outer_first.len();
    let mut child = |out: &mut BoundedText<'_>, term: &CanonicalTerm<GlobalId>, depth| {
        write_ho_template_key(
            closure,
            out,
            term,
            binder_types_outer_first,
            outer_depth,
            depth,
            params,
            flags,
            next_rec,
        )
    };
    match term {
        Bound(idx) => {
            if *idx < inner_depth {
                write!(out, "B{}", inner_depth - 1 - *idx)?
            } else {
                let outer_idx = *idx - inner_depth;
                if outer_idx < outer_depth {
                    // An outer quantifier variable that could not be lifted into `params`
                    // MUST abort FOF abstraction (dropping it would equate distinct instances!).
                    return Err(AbsError::Abort);
                }
                let local_off = outer_idx - outer_depth;
                if local_off >= ambient_locals {
                    return Err(AbsError::Abort);
                }
                let local_idx = ambient_locals - 1 - local_off;
                if binder_types_outer_first[local_idx] == CoreType::Set {
                    // Ambient Set locals must always be lifted into `params`.
                    return Err(AbsError::Abort);
                }
                flags.has_non_set_ambient = true;
                write!(out, "C{local_idx}")?
            }
        }
        Global(_) | Intrinsic(_) | LogicalSelect(_) => write_ho_template_head(out, term)?,
        OpaqueInteger(n) => write!(out, "int_{}", n.0)?,
        Falsum => out.write_char('F')?,
        Truth => out.write_char('T')?,
        Not(p) => {
            out.write_str("(~")?;
            child(out, p, inner_depth)?;
            out.write_char(')')?
        }
        And(l, r) => {
            out.write_str("(&")?;
            child(out, l, inner_depth)?;
            out.write_char(',')?;
            child(out, r, inner_depth)?;
            out.write_char(')')?
        }
        Or(l, r) => {
            out.write_str("(|")?;
            child(out, l, inner_depth)?;
            out.write_char(',')?;
            child(out, r, inner_depth)?;
            out.write_char(')')?
        }
        Imp(l, r) => {
            out.write_str("(>")?;
            child(out, l, inner_depth)?;
            out.write_char(',')?;
            child(out, r, inner_depth)?;
            out.write_char(')')?
        }
        Eq(ty, l, r) => {
            out.write_str("(=")?;
            write_core_type_key(out, ty)?;
            out.write_char(' ')?;
            child(out, l, inner_depth)?;
            out.write_char(',')?;
            child(out, r, inner_depth)?;
            out.write_char(')')?
        }
        App(f, a) => {
            out.write_char('(')?;
            child(out, f, inner_depth)?;
            out.write_char('@')?;
            child(out, a, inner_depth)?;
            out.write_char(')')?
        }
        Lam(ty, b) => {
            out.write_str("(^")?;
            write_core_type_key(out, ty)?;
            out.write_char(':')?;
            child(out, b, inner_depth + 1)?;
            out.write_char(')')?
        }
        Forall(ty, b) => {
            out.write_str("(!")?;
            write_core_type_key(out, ty)?;
            out.write_char(':')?;
            child(out, b, inner_depth + 1)?;
            out.write_char(')')?
        }
        Exists(ty, b) => {
            out.write_str("(?")?;
            write_core_type_key(out, ty)?;
            out.write_char(':')?;
            child(out, b, inner_depth + 1)?;
            out.write_char(')')?
        }
    }
    Ok(())
}

/// Rebind lifted `inner_depth`-closed `Set` subterms in `term` to `Bound(inner_depth + (m - 1 - p))`
/// matching `params[p]`, producing a template valid under `m + inner_depth` binders (and, when
/// `allow_ambient_non_set` is set, referencing fixed non-`Set` ambient Skolem locals above them).
#[allow(clippy::too_many_arguments)]
fn rebind_outer_to_params(
    closure: &ObjectClosure,
    term: &CanonicalTerm<GlobalId>,
    binder_types_outer_first: &[CoreType],
    outer_depth: usize,
    inner_depth: usize,
    params: &[CanonicalTerm<GlobalId>],
    allow_ambient_non_set: bool,
    rec_depth: usize,
) -> Option<CanonicalTerm<GlobalId>> {
    use CanonicalTerm::*;
    if rec_depth >= MAX_HO_ABS_DEPTH {
        return None;
    }
    let next_rec = rec_depth + 1;
    let m = params.len();
    let Ok(liftable) = is_liftable_closed_set_term(
        closure,
        term,
        binder_types_outer_first,
        outer_depth,
        inner_depth,
        next_rec,
    ) else {
        return None;
    };
    if liftable {
        let unshifted = unshift_canonical(inner_depth, 0, term, next_rec).ok()??;
        let p = params.iter().position(|x| *x == unshifted)?;
        return Some(Bound(inner_depth + (m - 1 - p)));
    }
    match term {
        Bound(idx) => {
            if *idx < inner_depth {
                Some(Bound(*idx))
            } else if allow_ambient_non_set {
                let outer_idx = *idx - inner_depth;
                if outer_idx >= outer_depth {
                    let local_off = outer_idx - outer_depth;
                    let ambient = binder_types_outer_first.len();
                    if local_off < ambient
                        && binder_types_outer_first[ambient - 1 - local_off] != CoreType::Set
                    {
                        return Some(Bound(inner_depth + m + local_off));
                    }
                }
                None
            } else {
                None
            }
        }
        Global(_) | Intrinsic(_) | LogicalSelect(_) | OpaqueInteger(_) | Falsum | Truth => {
            Some(term.clone())
        }
        Not(p) => Some(CanonicalTerm::not(rebind_outer_to_params(
            closure,
            p,
            binder_types_outer_first,
            outer_depth,
            inner_depth,
            params,
            allow_ambient_non_set,
            next_rec,
        )?)),
        And(l, r) => Some(CanonicalTerm::and(
            rebind_outer_to_params(
                closure,
                l,
                binder_types_outer_first,
                outer_depth,
                inner_depth,
                params,
                allow_ambient_non_set,
                next_rec,
            )?,
            rebind_outer_to_params(
                closure,
                r,
                binder_types_outer_first,
                outer_depth,
                inner_depth,
                params,
                allow_ambient_non_set,
                next_rec,
            )?,
        )),
        Or(l, r) => Some(CanonicalTerm::or(
            rebind_outer_to_params(
                closure,
                l,
                binder_types_outer_first,
                outer_depth,
                inner_depth,
                params,
                allow_ambient_non_set,
                next_rec,
            )?,
            rebind_outer_to_params(
                closure,
                r,
                binder_types_outer_first,
                outer_depth,
                inner_depth,
                params,
                allow_ambient_non_set,
                next_rec,
            )?,
        )),
        Imp(l, r) => Some(CanonicalTerm::imp(
            rebind_outer_to_params(
                closure,
                l,
                binder_types_outer_first,
                outer_depth,
                inner_depth,
                params,
                allow_ambient_non_set,
                next_rec,
            )?,
            rebind_outer_to_params(
                closure,
                r,
                binder_types_outer_first,
                outer_depth,
                inner_depth,
                params,
                allow_ambient_non_set,
                next_rec,
            )?,
        )),
        Eq(ty, l, r) => Some(CanonicalTerm::eq_term(
            ty.clone(),
            rebind_outer_to_params(
                closure,
                l,
                binder_types_outer_first,
                outer_depth,
                inner_depth,
                params,
                allow_ambient_non_set,
                next_rec,
            )?,
            rebind_outer_to_params(
                closure,
                r,
                binder_types_outer_first,
                outer_depth,
                inner_depth,
                params,
                allow_ambient_non_set,
                next_rec,
            )?,
        )),
        App(f, a) => Some(CanonicalTerm::app(
            rebind_outer_to_params(
                closure,
                f,
                binder_types_outer_first,
                outer_depth,
                inner_depth,
                params,
                allow_ambient_non_set,
                next_rec,
            )?,
            rebind_outer_to_params(
                closure,
                a,
                binder_types_outer_first,
                outer_depth,
                inner_depth,
                params,
                allow_ambient_non_set,
                next_rec,
            )?,
        )),
        Lam(ty, b) => Some(CanonicalTerm::lam(
            ty.clone(),
            rebind_outer_to_params(
                closure,
                b,
                binder_types_outer_first,
                outer_depth,
                inner_depth + 1,
                params,
                allow_ambient_non_set,
                next_rec,
            )?,
        )),
        Forall(ty, b) => Some(CanonicalTerm::forall(
            ty.clone(),
            rebind_outer_to_params(
                closure,
                b,
                binder_types_outer_first,
                outer_depth,
                inner_depth + 1,
                params,
                allow_ambient_non_set,
                next_rec,
            )?,
        )),
        Exists(ty, b) => Some(CanonicalTerm::exists(
            ty.clone(),
            rebind_outer_to_params(
                closure,
                b,
                binder_types_outer_first,
                outer_depth,
                inner_depth + 1,
                params,
                allow_ambient_non_set,
                next_rec,
            )?,
        )),
    }
}

/// Iterative optional beta-reduction of `(Lam(_, body)) @ arg` redexes in `term`
/// before TPTP rendering (zero native recursion depth cap; aligned with Haskell's
/// `PRODUCTION_CONVERSION_OPERATION_LIMIT` to guard duplicating redexes while falling
/// back seamlessly to valid unreduced TH0).
fn beta_reduce_term(term: &CanonicalTerm<GlobalId>, fuel: &mut usize) -> CanonicalTerm<GlobalId> {
    let mut node_budget = felix_kernel::PRODUCTION_CONVERSION_OPERATION_LIMIT.amount() as usize;
    crate::recursion_proofs::beta_reduce_canonical(term, fuel, &mut node_budget, 0)
        .unwrap_or_else(|| term.clone())
}

/// Find a spine `Global(target_g)(Bound(b_0), ..., Bound(b_{n-1}))` inside `term`
/// where all `b_i` refer to outer binders (`>= inner_depth`) and are pairwise distinct.
fn find_ho_pattern_binders(
    term: &CanonicalTerm<GlobalId>,
    target_g: GlobalId,
    arity: usize,
    inner_depth: usize,
    outer_count: usize,
    rec_depth: usize,
) -> Option<Vec<usize>> {
    use CanonicalTerm::*;
    if rec_depth >= MAX_HO_ABS_DEPTH {
        return None;
    }
    let next_rec = rec_depth + 1;
    match term {
        App(_, _) => {
            let (h, args) = term.application_spine();
            if *h == Global(target_g) && args.len() == arity {
                let mut binder_positions = Vec::with_capacity(arity);
                let mut ok = true;
                for a in &args {
                    if let Bound(idx) = a {
                        if *idx >= inner_depth {
                            let outer_idx = *idx - inner_depth;
                            if outer_idx < outer_count {
                                let pos = outer_count - 1 - outer_idx;
                                if !binder_positions.contains(&pos) {
                                    binder_positions.push(pos);
                                    continue;
                                }
                            }
                        }
                    }
                    ok = false;
                    break;
                }
                if ok {
                    return Some(binder_positions);
                }
            }
            for a in args {
                if let Some(found) =
                    find_ho_pattern_binders(a, target_g, arity, inner_depth, outer_count, next_rec)
                {
                    return Some(found);
                }
            }
            None
        }
        Not(p) => find_ho_pattern_binders(p, target_g, arity, inner_depth, outer_count, next_rec),
        And(l, r) | Or(l, r) | Imp(l, r) | Eq(_, l, r) => {
            find_ho_pattern_binders(l, target_g, arity, inner_depth, outer_count, next_rec).or_else(
                || find_ho_pattern_binders(r, target_g, arity, inner_depth, outer_count, next_rec),
            )
        }
        Lam(_, b) | Forall(_, b) | Exists(_, b) => {
            find_ho_pattern_binders(b, target_g, arity, inner_depth + 1, outer_count, next_rec)
        }
        _ => None,
    }
}

/// Substitute outer binders `0..outer_count` in `term` according to `map` (each entry is
/// either a concrete term valid under `new_outer_count` outer binders, or a remapped outer
/// binder position `0..new_outer_count`), preserving inner binders `< inner_depth`.
#[allow(clippy::too_many_arguments)]
fn subst_outer_binders(
    term: &CanonicalTerm<GlobalId>,
    inner_depth: usize,
    outer_count: usize,
    new_outer_count: usize,
    subst: &[Option<CanonicalTerm<GlobalId>>],
    remap: &[Option<usize>],
    rec_depth: usize,
) -> Option<CanonicalTerm<GlobalId>> {
    use CanonicalTerm::*;
    if rec_depth >= MAX_HO_ABS_DEPTH {
        return None;
    }
    let next_rec = rec_depth + 1;
    match term {
        Bound(idx) => {
            if *idx < inner_depth {
                Some(Bound(*idx))
            } else {
                let outer_idx = *idx - inner_depth;
                if outer_idx < outer_count {
                    let pos = outer_count - 1 - outer_idx;
                    if let Some(ref repl) = subst[pos] {
                        return Some(felix_core::shift_canonical(inner_depth, 0, repl));
                    }
                    if let Some(new_pos) = remap[pos] {
                        return Some(Bound(inner_depth + (new_outer_count - 1 - new_pos)));
                    }
                }
                Some(Bound(*idx))
            }
        }
        Not(p) => Some(CanonicalTerm::not(subst_outer_binders(
            p,
            inner_depth,
            outer_count,
            new_outer_count,
            subst,
            remap,
            next_rec,
        )?)),
        And(l, r) => Some(CanonicalTerm::and(
            subst_outer_binders(
                l,
                inner_depth,
                outer_count,
                new_outer_count,
                subst,
                remap,
                next_rec,
            )?,
            subst_outer_binders(
                r,
                inner_depth,
                outer_count,
                new_outer_count,
                subst,
                remap,
                next_rec,
            )?,
        )),
        Or(l, r) => Some(CanonicalTerm::or(
            subst_outer_binders(
                l,
                inner_depth,
                outer_count,
                new_outer_count,
                subst,
                remap,
                next_rec,
            )?,
            subst_outer_binders(
                r,
                inner_depth,
                outer_count,
                new_outer_count,
                subst,
                remap,
                next_rec,
            )?,
        )),
        Imp(l, r) => Some(CanonicalTerm::imp(
            subst_outer_binders(
                l,
                inner_depth,
                outer_count,
                new_outer_count,
                subst,
                remap,
                next_rec,
            )?,
            subst_outer_binders(
                r,
                inner_depth,
                outer_count,
                new_outer_count,
                subst,
                remap,
                next_rec,
            )?,
        )),
        Eq(ty, l, r) => Some(CanonicalTerm::eq_term(
            ty.clone(),
            subst_outer_binders(
                l,
                inner_depth,
                outer_count,
                new_outer_count,
                subst,
                remap,
                next_rec,
            )?,
            subst_outer_binders(
                r,
                inner_depth,
                outer_count,
                new_outer_count,
                subst,
                remap,
                next_rec,
            )?,
        )),
        App(f, a) => Some(CanonicalTerm::app(
            subst_outer_binders(
                f,
                inner_depth,
                outer_count,
                new_outer_count,
                subst,
                remap,
                next_rec,
            )?,
            subst_outer_binders(
                a,
                inner_depth,
                outer_count,
                new_outer_count,
                subst,
                remap,
                next_rec,
            )?,
        )),
        Lam(ty, b) => Some(CanonicalTerm::lam(
            ty.clone(),
            subst_outer_binders(
                b,
                inner_depth + 1,
                outer_count,
                new_outer_count,
                subst,
                remap,
                next_rec,
            )?,
        )),
        Forall(ty, b) => Some(CanonicalTerm::forall(
            ty.clone(),
            subst_outer_binders(
                b,
                inner_depth + 1,
                outer_count,
                new_outer_count,
                subst,
                remap,
                next_rec,
            )?,
        )),
        Exists(ty, b) => Some(CanonicalTerm::exists(
            ty.clone(),
            subst_outer_binders(
                b,
                inner_depth + 1,
                outer_count,
                new_outer_count,
                subst,
                remap,
                next_rec,
            )?,
        )),
        _ => Some(term.clone()),
    }
}

/// Soundly instantiate a higher-order universal premise `∀x_0:T_0..x_{k-1}:T_{k-1}. body`
/// against a concrete abstracted application `G(a_0, ..., a_{n-1})` (valid under `m` outer `Set`
/// binders), beta-reducing all resulting lambda redexes into a closed first-order theorem.
fn instantiate_ho_premise_for_app(
    prem: &CanonicalTerm<GlobalId>,
    app: &HoGlobalApp,
) -> Option<CanonicalTerm<GlobalId>> {
    let mut tys = Vec::new();
    let mut cur = prem;
    while let CanonicalTerm::Forall(ty, body) = cur {
        tys.push(ty.clone());
        cur = body;
    }
    if tys.is_empty() || !tys.iter().any(|t| *t != CoreType::Set) {
        return None;
    }
    let k = tys.len();
    let positions = find_ho_pattern_binders(cur, app.global_id, app.closed_args.len(), 0, k, 0)?;
    // Verify every non-`Set` binder in `tys` is instantiated by `positions`.
    for (pos, ty) in tys.iter().enumerate() {
        if *ty != CoreType::Set && !positions.contains(&pos) {
            return None;
        }
    }
    let m = app.param_count;
    let mut remap: Vec<Option<usize>> = vec![None; k];
    let mut extra_sets = 0usize;
    for (pos, slot) in remap.iter_mut().enumerate() {
        if !positions.contains(&pos) {
            *slot = Some(m + extra_sets);
            extra_sets += 1;
        }
    }
    let new_outer_count = m + extra_sets;
    let mut subst: Vec<Option<CanonicalTerm<GlobalId>>> = vec![None; k];
    for (&pos, arg_c) in positions.iter().zip(app.closed_args.iter()) {
        // `arg_c` is valid under `m` outer binders (`0..m`); shift by `extra_sets` so it is
        // valid under `m + extra_sets` outer binders where `0..m` are the outermost binders.
        subst[pos] = Some(felix_core::shift_canonical(extra_sets, 0, arg_c));
    }
    let inst_body = subst_outer_binders(cur, 0, k, new_outer_count, &subst, &remap, 0)?;
    let mut fuel = 1024usize;
    let reduced = beta_reduce_term(&inst_body, &mut fuel);
    let mut closed = reduced;
    for _ in 0..new_outer_count {
        closed = CanonicalTerm::forall(CoreType::Set, closed);
    }
    Some(closed)
}

fn collect_flx_ho_ids(text: &str) -> BTreeSet<usize> {
    let mut ids = BTreeSet::new();
    let bytes = text.as_bytes();
    let needle = b"flx_ho_";
    let mut pos = 0usize;
    while let Some(rel) = text[pos..].find("flx_ho_") {
        let start = pos + rel;
        let prev_ok =
            start == 0 || !(bytes[start - 1].is_ascii_alphanumeric() || bytes[start - 1] == b'_');
        let digits_start = start + needle.len();
        let mut digits_end = digits_start;
        while digits_end < bytes.len() && bytes[digits_end].is_ascii_digit() {
            digits_end += 1;
        }
        let next_ok = digits_end == bytes.len()
            || !(bytes[digits_end].is_ascii_alphanumeric() || bytes[digits_end] == b'_');
        if prev_ok && next_ok && digits_end > digits_start {
            if let Ok(id) = text[digits_start..digits_end].parse::<usize>() {
                ids.insert(id);
            }
        }
        pos = digits_end;
    }
    ids
}

/// Soundly abstract `Set`-valued higher-order subterms (`Sep`, `Repl`, `ISetLfp`,
/// `LogicalSelect[Set]`, or HO-argument `Set`-returning globals) into first-order
/// function symbols `flx_ho_k(...)`, emitting exact first-order defining axioms for
/// `Sep`/`Repl` and sound beta-reduced FOF instances of cited higher-order axioms
/// (e.g. `logical_graph_on_domain_apply`). Always paired with a TH0 fallback if needed.
#[cfg(test)]
fn try_emit_abstracted_fof_problem(
    closure: &ObjectClosure,
    binder_types_outer_first: &[CoreType],
    local_hyps: &[&ScopedCheckedCore<GlobalId>],
    premises: &[(String, FrozenCheckedCore<GlobalId>)],
    goal: &ScopedCheckedCore<GlobalId>,
    mode: VampireTaskMode,
) -> Option<PreparedVerificationRequest> {
    try_emit_abstracted_fof_problem_with_options(
        closure,
        binder_types_outer_first,
        local_hyps,
        premises,
        goal,
        mode,
        true,
        MAX_TPTP_PROBLEM_BYTES,
    )
}

#[allow(clippy::too_many_arguments)]
fn try_emit_abstracted_fof_problem_with_options(
    closure: &ObjectClosure,
    binder_types_outer_first: &[CoreType],
    local_hyps: &[&ScopedCheckedCore<GlobalId>],
    premises: &[(String, FrozenCheckedCore<GlobalId>)],
    goal: &ScopedCheckedCore<GlobalId>,
    mode: VampireTaskMode,
    allow_ho_setext: bool,
    limit: usize,
) -> Option<PreparedVerificationRequest> {
    let budget = Cell::new(limit);
    let mut abs = HoAbsCtx::new(closure, &budget, limit);
    let mut goal_str = BoundedText::new(&budget);
    abs.try_write_fof_term(&mut goal_str, goal.term(), binder_types_outer_first, 0, 0)
        .ok()?;
    let mut out = BoundedText::new(&budget);
    let mut ax_idx = 0usize;
    let mut ho_premises: Vec<&FrozenCheckedCore<GlobalId>> = Vec::new();
    for (name, prem) in premises {
        if matches!(
            parse_aux_foundation_tag(name),
            Some(
                felix_core::FoundationAxiomTag::SeparationCharacteristic
                    | felix_core::FoundationAxiomTag::ReplacementCharacteristic
            )
        ) || is_aux_selection_name(name)
        {
            continue;
        }
        if abs.try_axiom(&mut out, format_args!("ax_{ax_idx}"), prem.term(), &[])? {
            ax_idx += 1;
        } else if !is_aux_foundation_name(name) {
            ho_premises.push(prem);
        }
    }
    let mut local_idx = 0usize;
    let mut skipped_ho_locals = 0usize;
    for hyp in local_hyps {
        if abs.try_axiom(
            &mut out,
            format_args!("local_{local_idx}"),
            hyp.term(),
            binder_types_outer_first,
        )? {
            local_idx += 1;
        } else {
            skipped_ho_locals += 1;
        }
    }
    // Instantiate any skipped higher-order premises against all recorded HO global applications
    // (capped to 2 rounds so newly uncovered nested applications also get instantiated).
    let mut ho_inst_idx = 0usize;
    let mut uninstantiated_ho_prems = 0usize;
    let initial_apps_len = abs.ho_global_apps.len();
    for hp in &ho_premises {
        let mut matched_any = false;
        for app_i in 0..initial_apps_len {
            let inst_opt = instantiate_ho_premise_for_app(hp.term(), &abs.ho_global_apps[app_i]);
            if let Some(inst) = inst_opt {
                if abs.try_axiom(
                    &mut out,
                    format_args!("ax_ho_inst_{ho_inst_idx}"),
                    &inst,
                    &[],
                )? {
                    ho_inst_idx += 1;
                    matched_any = true;
                }
            }
        }
        if !matched_any {
            uninstantiated_ho_prems += 1;
        }
    }
    // Second pass if instantiation discovered nested HO global apps (e.g. nested `graphOnDomainOp`).
    if abs.ho_global_apps.len() > initial_apps_len {
        let end_len = abs.ho_global_apps.len();
        for hp in &ho_premises {
            for app_i in initial_apps_len..end_len {
                if let Some(inst) =
                    instantiate_ho_premise_for_app(hp.term(), &abs.ho_global_apps[app_i])
                {
                    if abs.try_axiom(
                        &mut out,
                        format_args!("ax_ho_inst_{ho_inst_idx}"),
                        &inst,
                        &[],
                    )? {
                        ho_inst_idx += 1;
                    }
                }
            }
        }
    }
    // If explicitly cited non-aux HO premises could not be instantiated AND we have no
    // Sep/Repl axioms or HO instantiations to contribute, go straight to TH0.
    if uninstantiated_ho_prems > 0 && abs.sep_repl_axioms.is_empty() && ho_inst_idx == 0 {
        return None;
    }
    let definition_count = abs.sep_repl_axioms.len();
    for def_ax in abs.sep_repl_axioms {
        writeln!(out, "{}", def_ax.finish()).ok()?;
    }
    // When 2+ distinct `Sep`/`Repl` comprehensions are abstracted to `flx_ho_k`,
    // include `SetExtensionality` so Vampire can prove `flx_ho_i(...) = flx_ho_j(...)`
    // from their defining membership biconditionals `ax_ho_def_i` / `ax_ho_def_j`.
    if allow_ho_setext
        && definition_count >= 2
        && !premises.iter().any(|(name, _)| {
            name == "setext"
                || parse_aux_foundation_tag(name)
                    == Some(felix_core::FoundationAxiomTag::SetExtensionality)
        })
    {
        out.write_str(
            "fof(ax_ho_setext, axiom, (! [X0, X1] : ((! [X2] : (flx_in(X2, X0) => flx_in(X2, X1))) => ((! [X2] : (flx_in(X2, X1) => flx_in(X2, X0))) => (X0 = X1))))).\n",
        ).ok()?;
    }
    if abs.ho_table.is_empty() && (uninstantiated_ho_prems > 0 || skipped_ho_locals > 0) {
        return None;
    }
    // Every `flx_ho_N` symbol occurring in `goal_str` must appear in at least one
    // emitted axiom (`ax_ho_def_N`, `ax_ho_inst_*`, `ax_*`, or `local_*`); otherwise
    // it is completely uninterpreted in this FOF abstraction and we go straight to TH0.
    let goal_ho_ids = collect_flx_ho_ids(&goal_str.text);
    if !goal_ho_ids.is_empty() {
        let ax_ho_ids = collect_flx_ho_ids(&out.text);
        if goal_ho_ids.iter().any(|id| !ax_ho_ids.contains(id)) {
            return None;
        }
    }
    writeln!(out, "fof(goal, conjecture, {}).", goal_str.finish()).ok()?;
    Some(PreparedVerificationRequest {
        dialect: VerificationDialect::Fof,
        mode,
        problem_text: out.finish(),
        fallback: None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use felix_core::{
        check_canonical_core, check_scoped_canonical_core, checked_foundation, CoreContext,
        FoundationAxiomTag,
    };

    fn shared_type(depth: usize) -> CoreType {
        (0..depth).fold(CoreType::Set, |ty, _| {
            let child = std::sync::Arc::new(ty);
            CoreType::Arrow(child.clone(), child)
        })
    }

    #[test]
    fn selector_and_type_key_stop_at_the_budget_even_for_shared_types() {
        let expanded = CoreType::arrow(
            CoreType::arrow(CoreType::Set, CoreType::Set),
            CoreType::arrow(CoreType::Set, CoreType::Set),
        );
        for ty in [shared_type(2), expanded] {
            let budget = Cell::new(7);
            let mut out = BoundedText::new(&budget);
            write_core_type_key(&mut out, &ty).unwrap();
            assert_eq!(out.text, "aassass");
            assert!(out.write_char('s').is_err());
            assert_eq!(out.finish(), "aassass");
        }

        // The corresponding full key would be nearly 2 TiB long.
        let ty = shared_type(40);
        let budget = Cell::new(64);
        let mut out = BoundedText::new(&budget);
        out.write_str(&"x".repeat(63)).unwrap();
        assert!(write_select_symbol(&mut out, &ty).is_err());
        assert_eq!(out.text.len(), 63);
        assert!(write_core_type_key(&mut out, &ty).is_err());
        assert_eq!(out.text.len(), 64);
        drop(out);
        let mut out = BoundedText::new(&budget);
        assert!(write_th0_type(&mut out, &ty).is_err());
        assert!(out.text.len() <= 64);
    }

    fn sep_with_body(body: CanonicalTerm<GlobalId>) -> CanonicalTerm<GlobalId> {
        CanonicalTerm::app(
            CanonicalTerm::app(
                CanonicalTerm::Intrinsic(CoreIntrinsicTag::Sep),
                CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty),
            ),
            CanonicalTerm::lam(CoreType::Set, body),
        )
    }

    #[test]
    fn template_keys_require_complete_candidates_and_charge_distinct_keys_only() {
        let closure = ObjectClosure::new();
        let budget = Cell::new(4096);
        let term = |cod| {
            sep_with_body(CanonicalTerm::forall(
                CoreType::arrow(shared_type(7), cod),
                CanonicalTerm::Truth,
            ))
        };
        let a = term(CoreType::Set);
        let b = term(CoreType::Prop);
        let mut probe = HoAbsCtx::new(&closure, &budget, 4096);
        assert_eq!(probe.abstract_ho_set_term(&a, &[], 0, 0).unwrap().0, 0);
        let n = probe.ho_table.keys().next().unwrap().len();
        assert!(n > 255);
        assert_eq!(probe.abstract_ho_set_term(&b, &[], 0, 0).unwrap().0, 1);

        let mut too_small = HoAbsCtx::new(&closure, &budget, n - 1);
        for t in [&a, &b] {
            assert!(matches!(
                too_small.abstract_ho_set_term(t, &[], 0, 0),
                Err(AbsError::Abort)
            ));
        }
        assert!(too_small.ho_table.is_empty());
        let mut one = HoAbsCtx::new(&closure, &budget, n);
        for _ in 0..2 {
            assert_eq!(one.abstract_ho_set_term(&a, &[], 0, 0).unwrap().0, 0);
        }
        assert_eq!(one.remaining_key_bytes, 0);
        assert!(matches!(
            one.abstract_ho_set_term(&b, &[], 0, 0),
            Err(AbsError::Abort)
        ));
        assert_eq!(one.ho_table.len(), 1);
    }

    #[test]
    fn exact_problem_limits_and_optional_fof_fallback_preserve_complete_text() {
        let closure = ObjectClosure::new();
        let gt = closure.global_typing();
        let emit = |goal: &ScopedCheckedCore<GlobalId>, limit| {
            emit_with_limit(
                &closure,
                &[],
                &[],
                &[],
                goal,
                VampireTaskMode::Theorem,
                true,
                limit,
            )
        };
        let truth =
            check_scoped_canonical_core(&gt, &CoreContext::empty(), &CanonicalTerm::Truth).unwrap();
        let expected = "fof(goal, conjecture, $true).\n";
        assert_eq!(emit(&truth, expected.len()).unwrap().problem_text, expected);
        assert!(emit(&truth, expected.len() - 1).is_err());

        // Two definitions plus set extensionality make optional FOF larger than TH0.
        let term = CanonicalTerm::eq_term(
            CoreType::Set,
            sep_with_body(CanonicalTerm::Truth),
            sep_with_body(CanonicalTerm::Falsum),
        );
        let goal = check_scoped_canonical_core(&gt, &CoreContext::empty(), &term).unwrap();
        let full = emit(&goal, 4096).unwrap();
        assert_eq!(full.dialect, VerificationDialect::Fof);
        let th0 = full.fallback.as_deref().unwrap().problem_text.as_str();
        let n = full.problem_text.len();
        assert!(n > th0.len());
        assert_eq!(emit(&goal, n).unwrap().problem_text, full.problem_text);
        for limit in [n - 1, th0.len()] {
            let fallback = emit(&goal, limit).unwrap();
            assert_eq!(fallback.dialect, VerificationDialect::Th0);
            assert_eq!(fallback.problem_text, th0);
            assert!(fallback.fallback.is_none());
        }
        assert!(emit(&goal, th0.len() - 1).is_err());
    }

    #[test]
    fn ho_abstraction_lifts_closed_fof_subterms_and_fixes_setext_tag() {
        let mut closure = ObjectClosure::new();
        let f_id = closure.register(
            "f".to_string(),
            CoreType::arrow(CoreType::Set, CoreType::Set),
            None,
        );
        let p_id = closure.register(
            "p".to_string(),
            CoreType::arrow(CoreType::Set, CoreType::Prop),
            None,
        );
        let gt = closure.global_typing();
        // Two ambient Set binders: outer c0 = Bound(1), inner c1 = Bound(0).
        let ctx_types = CoreContext::empty().push(CoreType::Set).push(CoreType::Set);
        let c0 = CanonicalTerm::Bound(1);
        let c1 = CanonicalTerm::Bound(0);
        let f_c0 = CanonicalTerm::app(CanonicalTerm::Global(f_id), c0.clone());
        let sep_pred = CanonicalTerm::lam(
            CoreType::Set,
            CanonicalTerm::app(CanonicalTerm::Global(p_id), CanonicalTerm::Bound(0)),
        );
        let sep_a = CanonicalTerm::app(
            CanonicalTerm::app(
                CanonicalTerm::Intrinsic(CoreIntrinsicTag::Sep),
                f_c0.clone(),
            ),
            sep_pred.clone(),
        );
        let sep_b = CanonicalTerm::app(
            CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::Sep), c1.clone()),
            sep_pred,
        );
        let goal_term = CanonicalTerm::eq_term(CoreType::Set, sep_a, sep_b);
        let goal_sc = check_scoped_canonical_core(&gt, &ctx_types, &goal_term).unwrap();

        // 1. Both `Sep(f(c0), λx. p(x))` and `Sep(c1, λx. p(x))` MUST unify to the SAME `flx_ho_0`!
        let req = try_emit_abstracted_fof_problem(
            &closure,
            &[CoreType::Set, CoreType::Set],
            &[],
            &[],
            &goal_sc,
            VampireTaskMode::Theorem,
        )
        .expect("abstracted FOF request");
        assert!(
            req.problem_text.contains("flx_ho_0(flx_g0(flx_c0))")
                && req.problem_text.contains("flx_ho_0(flx_c1)"),
            "expected maximal closed FOF subterm lifting to unify both Sep terms to flx_ho_0:\n{}",
            req.problem_text
        );
        assert!(
            !req.problem_text.contains("flx_ho_1"),
            "identical Sep templates must not allocate distinct flx_ho_1:\n{}",
            req.problem_text
        );

        // 2. Regression test for `aux_foundation_00` vs `aux_foundation_06`:
        // With 2 distinct Sep templates and `aux_foundation_00` (EmptyCharacteristic),
        // `ax_ho_setext` MUST STILL be emitted; with `aux_foundation_06` (SetExtensionality),
        // `ax_ho_setext` is omitted (not duplicated).
        let q_id = closure.register(
            "q".to_string(),
            CoreType::arrow(CoreType::Set, CoreType::Prop),
            None,
        );
        let gt2 = closure.global_typing();
        let sep_q = CanonicalTerm::app(
            CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::Sep), c1.clone()),
            CanonicalTerm::lam(
                CoreType::Set,
                CanonicalTerm::app(CanonicalTerm::Global(q_id), CanonicalTerm::Bound(0)),
            ),
        );
        let sep_p = CanonicalTerm::app(
            CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::Sep), c0.clone()),
            CanonicalTerm::lam(
                CoreType::Set,
                CanonicalTerm::app(CanonicalTerm::Global(p_id), CanonicalTerm::Bound(0)),
            ),
        );
        let goal2_sc = check_scoped_canonical_core(
            &gt2,
            &ctx_types,
            &CanonicalTerm::eq_term(CoreType::Set, sep_p, sep_q),
        )
        .unwrap();
        let foundation = checked_foundation().unwrap();
        let empty_ax = check_canonical_core(
            &gt2,
            foundation
                .axiom_frozen(FoundationAxiomTag::EmptyCharacteristic)
                .eliminate_void::<GlobalId>()
                .term(),
        )
        .unwrap();
        let setext_ax = check_canonical_core(
            &gt2,
            foundation
                .axiom_frozen(FoundationAxiomTag::SetExtensionality)
                .eliminate_void::<GlobalId>()
                .term(),
        )
        .unwrap();
        let req_with_empty = try_emit_abstracted_fof_problem(
            &closure,
            &[CoreType::Set, CoreType::Set],
            &[],
            &[(
                aux_foundation_name(felix_core::FoundationAxiomTag::EmptyCharacteristic),
                empty_ax.clone(),
            )],
            &goal2_sc,
            VampireTaskMode::Theorem,
        )
        .unwrap();
        assert!(
            req_with_empty.problem_text.contains("fof(ax_ho_setext,"),
            "aux_foundation_00 (EmptyCharacteristic) must NOT suppress ax_ho_setext:\n{}",
            req_with_empty.problem_text
        );
        let req_with_setext = try_emit_abstracted_fof_problem(
            &closure,
            &[CoreType::Set, CoreType::Set],
            &[],
            &[(
                aux_foundation_name(felix_core::FoundationAxiomTag::SetExtensionality),
                setext_ax,
            )],
            &goal2_sc,
            VampireTaskMode::Theorem,
        )
        .unwrap();
        assert!(
            !req_with_setext.problem_text.contains("fof(ax_ho_setext,"),
            "aux_foundation_06 (SetExtensionality) should prevent duplicating ax_ho_setext:\n{}",
            req_with_setext.problem_text
        );
    }

    #[test]
    fn ho_abstraction_emits_repl_def_axioms_for_ambient_non_set_binders() {
        let mut closure = ObjectClosure::new();
        let fn_ty = CoreType::arrow(CoreType::Set, CoreType::arrow(CoreType::Set, CoreType::Set));
        let term_op_ty = CoreType::arrow(
            fn_ty.clone(),
            CoreType::arrow(CoreType::Set, CoreType::arrow(CoreType::Set, CoreType::Set)),
        );
        let term_op = closure.register("term_op".to_string(), term_op_ty, None);
        let gt = closure.global_typing();
        // Outer-first ambient binders: [Set (A), Set (x), fn_ty (g), fn_ty (h)]
        // In de Bruijn (inner-first): h=Bound(0), g=Bound(1), x=Bound(2), A=Bound(3)
        let ctx_types = CoreContext::empty()
            .push(CoreType::Set)
            .push(CoreType::Set)
            .push(fn_ty.clone())
            .push(fn_ty.clone());
        let binder_types = [CoreType::Set, CoreType::Set, fn_ty.clone(), fn_ty];
        let a_var = CanonicalTerm::Bound(3);
        let x_var = CanonicalTerm::Bound(2);
        let g_var = CanonicalTerm::Bound(1);
        let h_var = CanonicalTerm::Bound(0);
        // Repl(A, λp. term_op(g, x, p)) = Repl(A, λp. term_op(h, x, p))
        let mk_repl = |f_var: &CanonicalTerm<GlobalId>| {
            let f_s = felix_core::shift_canonical(1, 0, f_var);
            let x_s = felix_core::shift_canonical(1, 0, &x_var);
            let body = CanonicalTerm::app(
                CanonicalTerm::app(CanonicalTerm::app(CanonicalTerm::Global(term_op), f_s), x_s),
                CanonicalTerm::Bound(0),
            );
            CanonicalTerm::app(
                CanonicalTerm::app(
                    CanonicalTerm::Intrinsic(CoreIntrinsicTag::Repl),
                    a_var.clone(),
                ),
                CanonicalTerm::lam(CoreType::Set, body),
            )
        };
        let goal_term = CanonicalTerm::eq_term(CoreType::Set, mk_repl(&g_var), mk_repl(&h_var));
        let goal_sc = check_scoped_canonical_core(&gt, &ctx_types, &goal_term).unwrap();
        // Local hyp: ∀p. p ∈ A → term_op(g, x, p) = term_op(h, x, p)
        let hyp_term = CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::imp(
                CanonicalTerm::app(
                    CanonicalTerm::app(
                        CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                        CanonicalTerm::Bound(0),
                    ),
                    felix_core::shift_canonical(1, 0, &a_var),
                ),
                CanonicalTerm::eq_term(
                    CoreType::Set,
                    CanonicalTerm::app(
                        CanonicalTerm::app(
                            CanonicalTerm::app(
                                CanonicalTerm::Global(term_op),
                                felix_core::shift_canonical(1, 0, &g_var),
                            ),
                            felix_core::shift_canonical(1, 0, &x_var),
                        ),
                        CanonicalTerm::Bound(0),
                    ),
                    CanonicalTerm::app(
                        CanonicalTerm::app(
                            CanonicalTerm::app(
                                CanonicalTerm::Global(term_op),
                                felix_core::shift_canonical(1, 0, &h_var),
                            ),
                            felix_core::shift_canonical(1, 0, &x_var),
                        ),
                        CanonicalTerm::Bound(0),
                    ),
                ),
            ),
        );
        let hyp_sc = check_scoped_canonical_core(&gt, &ctx_types, &hyp_term).unwrap();
        let req = try_emit_abstracted_fof_problem(
            &closure,
            &binder_types,
            &[&hyp_sc],
            &[],
            &goal_sc,
            VampireTaskMode::Theorem,
        )
        .expect("abstracted FOF request");
        assert!(
            req.problem_text.contains("fof(ax_ho_def_0, axiom,")
                && req.problem_text.contains("fof(ax_ho_def_2, axiom,"),
            "expected Repl defining axioms for both ambient-HO templates:\n{}",
            req.problem_text
        );
        // The body `term_op(g, x, p)` inside `ax_ho_def_0` (`flx_ho_1`) and `term_op(h, x, p)`
        // inside `ax_ho_def_2` (`flx_ho_3`) must unify to the EXACT same symbols used in `local_0`!
        assert!(
            req.problem_text
                .contains("flx_ho_1(flx_c1, X0) = flx_ho_3(flx_c1, X0)")
                && !req.problem_text.contains("flx_ho_4"),
            "expected Repl body to unify with local_0 HO symbols:\n{}",
            req.problem_text
        );
        assert!(
            req.problem_text.contains("fof(ax_ho_setext, axiom,"),
            "expected setext axiom when 2 Repl templates are defined:\n{}",
            req.problem_text
        );
    }

    #[test]
    fn ho_abstraction_suppresses_def_axioms_for_inner_non_set_quantifier() {
        let mut closure = ObjectClosure::new();
        let pred_ty = CoreType::arrow(
            CoreType::arrow(CoreType::Set, CoreType::Set),
            CoreType::arrow(CoreType::Set, CoreType::Prop),
        );
        let pred_id = closure.register("ho_pred", pred_ty, None);
        let gt = closure.global_typing();
        // Outer-first binders: [Set (A), Set (B)] -> B = Bound(0), A = Bound(1).
        let ctx_types = CoreContext::empty().push(CoreType::Set).push(CoreType::Set);
        let a_var = CanonicalTerm::Bound(1);
        let b_var = CanonicalTerm::Bound(0);
        // Sep(A, \x:Set. ∀f:(Set->Set). ho_pred(f, x))
        let inner_ho_quant = CanonicalTerm::forall(
            CoreType::arrow(CoreType::Set, CoreType::Set),
            CanonicalTerm::app(
                CanonicalTerm::app(CanonicalTerm::Global(pred_id), CanonicalTerm::Bound(0)),
                CanonicalTerm::Bound(1),
            ),
        );
        let sep_term = CanonicalTerm::app(
            CanonicalTerm::app(
                CanonicalTerm::Intrinsic(CoreIntrinsicTag::Sep),
                a_var.clone(),
            ),
            CanonicalTerm::lam(CoreType::Set, inner_ho_quant),
        );
        let eq_b_sep = CanonicalTerm::eq_term(CoreType::Set, b_var.clone(), sep_term.clone());
        let hyp_sc = check_scoped_canonical_core(&gt, &ctx_types, &eq_b_sep).unwrap();
        let goal_sc = check_scoped_canonical_core(&gt, &ctx_types, &eq_b_sep).unwrap();
        // 1. With a congruence local hypothesis mentioning `sep_term`, FOF abstraction succeeds
        //    AND MUST NOT emit an ill-typed `ax_ho_def_`.
        let req = try_emit_abstracted_fof_problem(
            &closure,
            &[CoreType::Set, CoreType::Set],
            &[&hyp_sc],
            &[],
            &goal_sc,
            VampireTaskMode::Theorem,
        )
        .expect("abstracted FOF congruence request");
        assert!(
            !req.problem_text.contains("ax_ho_def_"),
            "Sep containing a non-Set quantifier must NOT emit an ill-typed ax_ho_def:\n{}",
            req.problem_text
        );
        // 2. Without any axiom mentioning `flx_ho_0`, `try_emit_abstracted_fof_problem` must
        //    return `None` so no goal-only uninterpreted `flx_ho_*` symbol is emitted.
        assert!(
            try_emit_abstracted_fof_problem(
                &closure,
                &[CoreType::Set, CoreType::Set],
                &[],
                &[],
                &goal_sc,
                VampireTaskMode::Theorem,
            )
            .is_none(),
            "goal-only uninterpreted flx_ho_* must route directly to TH0"
        );
    }

    #[test]
    fn ho_abstraction_routes_ambient_ho_function_repl_directly_to_th0() {
        let closure = ObjectClosure::new();
        let gt = closure.global_typing();
        let fn_ty = CoreType::arrow(CoreType::Set, CoreType::Set);
        // Outer-first binders: [Set (A), Set->Set (F), Set->Set (G)]
        // In de Bruijn (inner-first): G=Bound(0), F=Bound(1), A=Bound(2)
        let ctx_types = CoreContext::empty()
            .push(CoreType::Set)
            .push(fn_ty.clone())
            .push(fn_ty.clone());
        let binder_types = [CoreType::Set, fn_ty.clone(), fn_ty];
        let a_var = CanonicalTerm::Bound(2);
        let mk_repl = |f_idx: usize| {
            CanonicalTerm::app(
                CanonicalTerm::app(
                    CanonicalTerm::Intrinsic(CoreIntrinsicTag::Repl),
                    a_var.clone(),
                ),
                CanonicalTerm::lam(
                    CoreType::Set,
                    CanonicalTerm::app(CanonicalTerm::Bound(f_idx + 1), CanonicalTerm::Bound(0)),
                ),
            )
        };
        let goal_term = CanonicalTerm::eq_term(CoreType::Set, mk_repl(1), mk_repl(0));
        let goal_sc = check_scoped_canonical_core(&gt, &ctx_types, &goal_term).unwrap();
        let hyp_term = CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::imp(
                CanonicalTerm::app(
                    CanonicalTerm::app(
                        CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                        CanonicalTerm::Bound(0),
                    ),
                    CanonicalTerm::Bound(3),
                ),
                CanonicalTerm::eq_term(
                    CoreType::Set,
                    CanonicalTerm::app(CanonicalTerm::Bound(2), CanonicalTerm::Bound(0)),
                    CanonicalTerm::app(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                ),
            ),
        );
        let hyp_sc = check_scoped_canonical_core(&gt, &ctx_types, &hyp_term).unwrap();

        assert!(
            try_emit_abstracted_fof_problem(
                &closure,
                &binder_types,
                &[&hyp_sc],
                &[],
                &goal_sc,
                VampireTaskMode::Theorem,
            )
            .is_none(),
            "ambient HO-function Repl goal with uninterpreted flx_ho_0/flx_ho_1 must return None"
        );
        let full_req = emit_scoped_tptp_problem(
            &closure,
            &binder_types,
            &[&hyp_sc],
            &[],
            &goal_sc,
            VampireTaskMode::Theorem,
        )
        .unwrap();
        assert_eq!(full_req.dialect, VerificationDialect::Th0);
        assert!(full_req.fallback.is_none());
        assert!(!full_req.problem_text.contains("flx_ho_"));
    }

    #[test]
    fn ho_abstraction_distinguishes_arrow_types_in_quantifiers_eq_and_lambdas() {
        let closure = ObjectClosure::new();
        let gt = closure.global_typing();
        let set_to_set = CoreType::arrow(CoreType::Set, CoreType::Set);
        let prop_to_prop = CoreType::arrow(CoreType::Prop, CoreType::Prop);
        // Outer-first binders: [Set (A), Set (x)] => x = Bound(0), A = Bound(1)
        let ctx_types = CoreContext::empty().push(CoreType::Set).push(CoreType::Set);
        let binder_types = [CoreType::Set, CoreType::Set];

        let mk_sep_mem = |fn_ty: CoreType| {
            // x ∈ Sep(A, λz:Set. ∃f,g:fn_ty. ¬(f = g))
            let body = CanonicalTerm::exists(
                fn_ty.clone(),
                CanonicalTerm::exists(
                    fn_ty.clone(),
                    CanonicalTerm::not(CanonicalTerm::eq_term(
                        fn_ty,
                        CanonicalTerm::Bound(0),
                        CanonicalTerm::Bound(1),
                    )),
                ),
            );
            let sep = CanonicalTerm::app(
                CanonicalTerm::app(
                    CanonicalTerm::Intrinsic(CoreIntrinsicTag::Sep),
                    CanonicalTerm::Bound(1),
                ),
                CanonicalTerm::lam(CoreType::Set, body),
            );
            CanonicalTerm::app(
                CanonicalTerm::app(
                    CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                    CanonicalTerm::Bound(0),
                ),
                sep,
            )
        };

        let hyp_sc = check_scoped_canonical_core(&gt, &ctx_types, &mk_sep_mem(set_to_set)).unwrap();
        let goal_sc =
            check_scoped_canonical_core(&gt, &ctx_types, &mk_sep_mem(prop_to_prop)).unwrap();

        // Because the two separations quantify over different function types, their
        // template keys must NOT collide; the goal-only uninterpreted symbol must be
        // rejected by the FOF shortcut and routed directly to TH0.
        assert!(
            try_emit_abstracted_fof_problem(
                &closure,
                &binder_types,
                &[&hyp_sc],
                &[],
                &goal_sc,
                VampireTaskMode::Theorem,
            )
            .is_none(),
            "different arrow types must never collapse onto the same flx_ho_* symbol"
        );
        let req = emit_scoped_tptp_problem(
            &closure,
            &binder_types,
            &[&hyp_sc],
            &[],
            &goal_sc,
            VampireTaskMode::Theorem,
        )
        .unwrap();
        assert_eq!(req.dialect, VerificationDialect::Th0);
        assert!(req.problem_text.contains("$i > $i"));
        assert!(req.problem_text.contains("$o > $o"));
    }

    #[test]
    fn contradiction_mode_preserves_the_conjecture() {
        let closure = ObjectClosure::new();
        let gt = closure.global_typing();
        let falsum = felix_core::check_canonical_core(&gt, &CanonicalTerm::Falsum).unwrap();
        let req =
            emit_tptp_problem(&closure, &[], &falsum, VampireTaskMode::Contradiction).unwrap();
        assert_eq!(req.dialect, VerificationDialect::Fof);
        assert_eq!(req.problem_text, "fof(goal, conjecture, $false).\n");

        let truth = felix_core::check_canonical_core(&gt, &CanonicalTerm::Truth).unwrap();
        let premises = [("truth".to_owned(), truth)];
        let req = emit_tptp_problem(&closure, &premises, &falsum, VampireTaskMode::Contradiction)
            .unwrap();
        assert!(req
            .problem_text
            .ends_with("fof(goal, conjecture, $false).\n"));
    }

    #[test]
    fn th0_logical_select_uses_unique_symbol_per_full_recursive_type() {
        let closure = ObjectClosure::new();
        let gt = closure.global_typing();
        let set_to_set = CoreType::arrow(CoreType::Set, CoreType::Set);
        let prop_to_prop = CoreType::arrow(CoreType::Prop, CoreType::Prop);
        let sel_ss = CanonicalTerm::app(
            CanonicalTerm::LogicalSelect(set_to_set.clone()),
            CanonicalTerm::lam(set_to_set.clone(), CanonicalTerm::Truth),
        );
        let sel_pp = CanonicalTerm::app(
            CanonicalTerm::LogicalSelect(prop_to_prop.clone()),
            CanonicalTerm::lam(prop_to_prop.clone(), CanonicalTerm::Truth),
        );
        let goal_term = CanonicalTerm::and(
            CanonicalTerm::eq_term(set_to_set, sel_ss.clone(), sel_ss),
            CanonicalTerm::eq_term(prop_to_prop, sel_pp.clone(), sel_pp),
        );
        let goal = felix_core::check_canonical_core(&gt, &goal_term).unwrap();
        let req = emit_tptp_problem(&closure, &[], &goal, VampireTaskMode::Theorem).unwrap();
        let th0 = match req.dialect {
            VerificationDialect::Th0 => req.problem_text,
            VerificationDialect::Fof => req
                .fallback
                .as_deref()
                .expect("TH0 fallback")
                .problem_text
                .clone(),
        };
        assert!(
            th0.contains("thf(ty_flx_sel_ass, type, flx_sel_ass :"),
            "missing Set->Set selector declaration:\n{th0}"
        );
        assert!(
            th0.contains("thf(ty_flx_sel_app, type, flx_sel_app :"),
            "missing Prop->Prop selector declaration:\n{th0}"
        );
        assert!(
            !th0.contains("flx_sel_2"),
            "conflicting outer-tag-only flx_sel_2 must not appear:\n{th0}"
        );
    }

    #[test]
    fn beta_reduce_preserves_lambda_param_type_when_fuel_exhausted() {
        let closure = ObjectClosure::new();
        let gt = closure.global_typing();

        // Outer redex has a `Prop`-typed lambda parameter; inner argument consumes the
        // single available fuel unit so the outer redex hits the fuel-exhausted branch.
        let inner_prop_redex = CanonicalTerm::app(
            CanonicalTerm::lam(CoreType::Prop, CanonicalTerm::Bound(0)),
            CanonicalTerm::Truth,
        );
        let outer_prop_redex = CanonicalTerm::app(
            CanonicalTerm::lam(CoreType::Prop, CanonicalTerm::Bound(0)),
            inner_prop_redex,
        );
        let mut fuel = 1usize;
        let reduced = beta_reduce_term(&outer_prop_redex, &mut fuel);
        assert_eq!(fuel, 0);
        let checked = felix_core::check_canonical_core(&gt, &reduced)
            .expect("fuel-exhausted beta reduction must preserve lambda parameter type");
        assert_eq!(checked.core_type(), &CoreType::Prop);

        // Also verify higher-order arrow parameter types are preserved on fuel exhaustion.
        let p2p = CoreType::arrow(CoreType::Prop, CoreType::Prop);
        let id_prop = CanonicalTerm::lam(CoreType::Prop, CanonicalTerm::Bound(0));
        let inner_ho_redex = CanonicalTerm::app(
            CanonicalTerm::lam(p2p.clone(), CanonicalTerm::Bound(0)),
            id_prop,
        );
        let outer_ho_redex = CanonicalTerm::app(
            CanonicalTerm::lam(
                p2p,
                CanonicalTerm::app(CanonicalTerm::Bound(0), CanonicalTerm::Truth),
            ),
            inner_ho_redex,
        );
        let mut ho_fuel = 1usize;
        let ho_reduced = beta_reduce_term(&outer_ho_redex, &mut ho_fuel);
        assert_eq!(ho_fuel, 0);
        let ho_checked = felix_core::check_canonical_core(&gt, &ho_reduced)
            .expect("fuel-exhausted beta reduction must preserve arrow parameter type");
        assert_eq!(ho_checked.core_type(), &CoreType::Prop);
    }

    #[test]
    fn r1_group4_deep_th0_term_falls_back_without_stack_overflow() {
        let handle = std::thread::Builder::new()
            .name("r1-g4-tptp-2m".into())
            .stack_size(2 * 1024 * 1024)
            .spawn(|| {
                let closure = ObjectClosure::new();
                let gt = closure.global_typing();
                let sep = CanonicalTerm::app(
                    CanonicalTerm::app(
                        CanonicalTerm::Intrinsic(CoreIntrinsicTag::Sep),
                        CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty),
                    ),
                    CanonicalTerm::lam(CoreType::Set, CanonicalTerm::Truth),
                );
                let mut deep = CanonicalTerm::eq_term(CoreType::Set, sep.clone(), sep);
                for _ in 0..1200 {
                    deep = CanonicalTerm::not(deep);
                }
                let goal = felix_core::check_canonical_core(&gt, &deep).unwrap();
                let req = emit_tptp_problem(&closure, &[], &goal, VampireTaskMode::Theorem).unwrap();
                assert_eq!(
                    req.dialect,
                    VerificationDialect::Th0,
                    "deep HO term exceeding MAX_HO_ABS_DEPTH must fall back cleanly to iterative TH0"
                );
                assert!(req.fallback.is_none());
                assert!(req.problem_text.contains("thf(goal, conjecture,"));
            })
            .expect("spawn 2MiB stack thread");
        handle
            .join()
            .expect("deep TH0 emission must not overflow 2MiB stack");
    }

    #[test]
    fn r2_g4_1_ho_abstraction_never_drops_outer_quantified_var_at_depth_boundary() {
        let mut closure = ObjectClosure::new();
        closure.set_current_module(1);
        let a_id = closure.register("r2_A", CoreType::Set, None);
        let b_id = closure.register("r2_B", CoreType::Set, None);
        let c_id = closure.register("r2_C", CoreType::Set, None);
        let gt = closure.global_typing();

        // Build `∃u:Set. Sep(A, λx:Set. ¬^120 (x = u)) = target` — hits rec_depth == 127 right on `u`.
        let make_prem = |nots: usize, target: GlobalId| {
            let mut pred = CanonicalTerm::eq_term(
                CoreType::Set,
                CanonicalTerm::Bound(0),
                CanonicalTerm::Bound(1),
            );
            for _ in 0..nots {
                pred = CanonicalTerm::not(pred);
            }
            let sep = CanonicalTerm::app(
                CanonicalTerm::app(
                    CanonicalTerm::Intrinsic(CoreIntrinsicTag::Sep),
                    CanonicalTerm::Global(a_id),
                ),
                CanonicalTerm::lam(CoreType::Set, pred),
            );
            let f = CanonicalTerm::exists(
                CoreType::Set,
                CanonicalTerm::eq_term(CoreType::Set, sep, CanonicalTerm::Global(target)),
            );
            felix_core::check_canonical_core(&gt, &f).unwrap()
        };

        // 1. Exact P0 exploit (`nots = 120`, rec_depth == 127): MUST abort FOF abstraction to TH0!
        let p1 = make_prem(120, b_id);
        let p2 = make_prem(120, c_id);
        let goal = felix_core::check_canonical_core(
            &gt,
            &CanonicalTerm::eq_term(
                CoreType::Set,
                CanonicalTerm::Global(b_id),
                CanonicalTerm::Global(c_id),
            ),
        )
        .unwrap();
        let prems = vec![("p1".to_string(), p1), ("p2".to_string(), p2)];
        let req = emit_tptp_problem(&closure, &prems, &goal, VampireTaskMode::Theorem).unwrap();
        assert_eq!(
            req.dialect,
            VerificationDialect::Th0,
            "R2-G4-1 P0: depth-127 HO abstraction must abort to TH0 instead of dropping u/v:\n{}",
            req.problem_text
        );
        assert!(req.fallback.is_none());

        // 2. Shallow variant: outer non-Set quantifier `∃P:Set->Prop. Sep(A, λx. P(x)) = B` must ALSO abort to TH0!
        let pred_p = CanonicalTerm::app(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0));
        let sep_p = CanonicalTerm::app(
            CanonicalTerm::app(
                CanonicalTerm::Intrinsic(CoreIntrinsicTag::Sep),
                CanonicalTerm::Global(a_id),
            ),
            CanonicalTerm::lam(CoreType::Set, pred_p),
        );
        let p_ho = felix_core::check_canonical_core(
            &gt,
            &CanonicalTerm::exists(
                CoreType::arrow(CoreType::Set, CoreType::Prop),
                CanonicalTerm::eq_term(CoreType::Set, sep_p, CanonicalTerm::Global(b_id)),
            ),
        )
        .unwrap();
        let req_ho = emit_tptp_problem(
            &closure,
            &[("p_ho".to_string(), p_ho)],
            &goal,
            VampireTaskMode::Theorem,
        )
        .unwrap();
        assert_eq!(
            req_ho.dialect,
            VerificationDialect::Th0,
            "R2-G4-1 variant: non-Set outer quantifier inside Sep must abort to TH0"
        );

        // 3. Positive shallow case (`nots = 1`): lifts `u` into `flx_ho_0(flx_g..., X0)` cleanly!
        let p_ok = make_prem(1, b_id);
        let req_ok = emit_tptp_problem(
            &closure,
            &[("p_ok".to_string(), p_ok)],
            &goal,
            VampireTaskMode::Theorem,
        )
        .unwrap();
        assert_eq!(req_ok.dialect, VerificationDialect::Fof);
        assert!(
            req_ok.problem_text.contains("X0)"),
            "positive shallow HO abstraction must retain outer quantified variable X0:\n{}",
            req_ok.problem_text
        );
    }
}
