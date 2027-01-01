//! Extraction is transactional per definition direction or conjunct. Resource
//! exhaustion invalidates the entire problem, including earlier successes.
use super::*;
use std::collections::{BTreeSet, HashSet};

fn term_contains_sym(term: &FoTerm, target: SymId) -> bool {
    match term {
        FoTerm::Var(_) => false,
        FoTerm::App(s, args) => *s == target || args.iter().any(|a| term_contains_sym(a, target)),
    }
}

/// True iff `term` is an `And` tree (peeling leading `Forall`s per leaf) containing at least
/// one curried λ-definition leaf `Eq(Arrow(..), other, Lam(..))` (or symmetric).
fn has_conj_lambda_def<G>(root: &CanonicalTerm<G>) -> bool {
    let mut stack = vec![root];
    let mut leaves = 0usize;
    while let Some(mut node) = stack.pop() {
        if let CanonicalTerm::And(a, b) = node {
            if leaves + stack.len() >= MAX_CONJ_LEAVES {
                return false;
            }
            stack.push(b.as_ref());
            stack.push(a.as_ref());
            continue;
        }
        leaves += 1;
        if leaves > MAX_CONJ_LEAVES {
            return false;
        }
        while let CanonicalTerm::Forall(_, body) = node {
            node = body.as_ref();
        }
        if let CanonicalTerm::Eq(CoreType::Arrow(..), a, b) = node {
            if matches!(a.as_ref(), CanonicalTerm::Lam(..))
                != matches!(b.as_ref(), CanonicalTerm::Lam(..))
            {
                return true;
            }
        }
    }
    false
}

/// True iff the `arg_idx`-th curried parameter of `ty` is `CoreType::Prop`.
fn arrow_param_is_prop(mut ty: &CoreType, arg_idx: usize) -> bool {
    for _ in 0..arg_idx {
        let CoreType::Arrow(_, cod) = ty else {
            return false;
        };
        ty = cod.as_ref();
    }
    matches!(ty, CoreType::Arrow(dom, _) if **dom == CoreType::Prop)
}

/// Zero-allocation head and argument count of an application spine `head @ a₁ @ … @ aₖ`.
#[inline]
fn app_head_and_arity<G>(mut term: &CanonicalTerm<G>) -> (&CanonicalTerm<G>, usize) {
    let mut arity = 0usize;
    while let CanonicalTerm::App(f, _) = term {
        arity += 1;
        term = f.as_ref();
    }
    (term, arity)
}

/// Number of leading `CoreType::Arrow` layers in `ty`.
fn arrow_depth(mut ty: &CoreType) -> usize {
    let mut d = 0usize;
    while let CoreType::Arrow(_, cod) = ty {
        d += 1;
        ty = cod.as_ref();
    }
    d
}

/// True iff `ty` takes a `Prop`-typed argument somewhere (e.g. `Prop → Prop`,
/// `(Prop → Prop) → Prop`, `Set → Prop → Set`), while staying strictly `false` on pure FOF
/// and ordinary predicate/functional types like `Set → Prop` or `(Set → Prop) → Prop`.
fn type_takes_prop_arg(ty: &CoreType) -> bool {
    match ty {
        CoreType::Set | CoreType::Prop => false,
        CoreType::Arrow(dom, cod) => {
            **dom == CoreType::Prop
                || type_takes_prop_arg(dom)
                || type_takes_prop_arg(cod)
        }
    }
}

struct ArrowUsage<G: Ord> {
    has_bare_unapplied_and_applied: bool,
    has_partial_unapplied_and_applied: bool,
    /// True iff a `Global` whose `k`-th parameter has type `Prop` is actually applied to a
    /// `Bound`-headed argument (e.g. `f (P @ a)` where `f : Prop → Prop` and `P : Set → Prop`
    /// is a bound variable — closes the edge case where `is_prop_valued_arg` skips `Bound` heads
    /// without falsely triggering FOOL mode on unused/FO `Prop`-taking globals like `flx_ite`/`cif`).
    has_bound_prop_arg_call: bool,
    /// True iff an `Eq(CoreType::Arrow(..), ..)` exists that is NOT purely unpacked to FO by
    /// `LambdaDefUnpack` (so pure ZFC `Global = λx:Set. body` definitions never falsely force
    /// `has_non_set_ho = true`!).
    has_non_def_arrow_eq: bool,
    /// Arrow-typed `Global`s appearing unapplied/partially-applied outside their own top-level
    /// curried λ-definition `∀ȳ. g = λx₁…xₙ. body` (so `LambdaDefUnpack` knows whether the
    /// arrow-level equality must also be retained alongside the unpacked form).
    non_def_unapplied: std::collections::BTreeSet<G>,
    /// `Global`s appearing anywhere outside their own top-level curried λ-definition `g = λ...`.
    used_arrow_globals: std::collections::BTreeSet<G>,
    /// Quantified arrow types `∀x:A→B` / `∃x:A→B` present in the problem.
    quant_arrow_types: HashSet<CoreType>,
}

/// If `Eq(eq_ty, a, b)` is a curried λ-definition `Global(g) = λx₁:Set…λxₙ:Set. body` (or
/// symmetric) whose parameters are all `CoreType::Set` (`1 <= n <= MAX_LAMBDA_UNPACK`) and
/// whose unpacked codomain is `Set` or `Prop`, returns `Some(g)`.
fn fo_unpackable_lam_def_global<'a, G>(
    eq_ty: &CoreType,
    a: &'a CanonicalTerm<G>,
    b: &'a CanonicalTerm<G>,
) -> Option<&'a G> {
    let (g, mut body) = match (a, b) {
        (CanonicalTerm::Global(g), lam @ CanonicalTerm::Lam(..))
        | (lam @ CanonicalTerm::Lam(..), CanonicalTerm::Global(g)) => (g, lam),
        _ => return None,
    };
    let mut cod = eq_ty;
    let mut n = 0usize;
    while n < MAX_LAMBDA_UNPACK {
        let (CanonicalTerm::Lam(dom_ty, inner), CoreType::Arrow(arrow_dom, arrow_cod)) = (body, cod)
        else {
            break;
        };
        if *dom_ty != CoreType::Set || **arrow_dom != CoreType::Set {
            return None;
        }
        n += 1;
        body = inner.as_ref();
        cod = arrow_cod.as_ref();
    }
    (n > 0 && matches!(cod, CoreType::Set | CoreType::Prop)).then_some(g)
}

/// Single-pass DAG scan with `(ptr, is_head)` memoization, zero-allocation application-spine
/// peeling, and O(|Σ|) cached per-`Global` type inspection (detects bare unapplied globals
/// `H f`, partial applications `H(f a)`, `Bound`-headed `Prop` args `f (P @ a)`, and quantified
/// arrow types with zero false triggers on ZFC `Sep(A, λx. φ(x))`).
/// Top-level `Global(g) = λ...` roots are peeled before the DAG walk (never via a shared pointer
/// set) so DAG-shared subterms, multiple definitions of the same `g`, `Hyp` occurrences, and
/// outer-quantified definitions `∀y. g = λx. y` are all accounted for soundly.
fn scan_arrow_usage<'a, G: Clone + Ord + 'a>(
    roots: impl Iterator<Item = (bool, &'a CanonicalTerm<G>)>,
    ctx: &ProofContext<G>,
) -> ArrowUsage<G> {
    let mut max_applied_arity: BTreeMap<&'a G, usize> = BTreeMap::new();
    let mut min_unapplied_arity: BTreeMap<&'a G, usize> = BTreeMap::new();
    let mut non_def_unapplied: std::collections::BTreeSet<G> = std::collections::BTreeSet::new();
    let mut used_arrow_globals: std::collections::BTreeSet<G> = std::collections::BTreeSet::new();
    let mut quant_arrow_types: HashSet<CoreType> = HashSet::new();
    let mut has_bound_prop_arg_call = false;
    let mut has_non_def_arrow_eq = false;
    let mut fo_def_eqs: Vec<(&'a G, &'a CoreType)> = Vec::new();
    let mut top_def_counts: BTreeMap<&'a G, usize> = BTreeMap::new();
    let mut type_cache: BTreeMap<&'a G, Option<CoreType>> = BTreeMap::new();
    let mut visited: HashSet<(*const CanonicalTerm<G>, bool)> = HashSet::new();
    let mut stack: Vec<(&'a CanonicalTerm<G>, bool)> = Vec::new();

    for (is_premise, root) in roots {
        let mut cur = root;
        let mut n_foralls = 0usize;
        while let CanonicalTerm::Forall(ty, b) = cur {
            if matches!(ty, CoreType::Arrow(..)) {
                quant_arrow_types.insert(ty.clone());
            }
            n_foralls += 1;
            cur = b.as_ref();
        }
        if let CanonicalTerm::Eq(eq_ty @ CoreType::Arrow(..), a, b) = cur {
            let def_pair = match (a.as_ref(), b.as_ref()) {
                (CanonicalTerm::Global(g), lam @ CanonicalTerm::Lam(..))
                | (lam @ CanonicalTerm::Lam(..), CanonicalTerm::Global(g)) => Some((g, lam)),
                _ => None,
            };
            if let Some((g, lam)) = def_pair {
                if let Some(fg) = fo_unpackable_lam_def_global(eq_ty, a.as_ref(), b.as_ref()) {
                    fo_def_eqs.push((fg, eq_ty));
                } else {
                    has_non_def_arrow_eq = true;
                }
                let cnt = top_def_counts.entry(g).or_insert(0);
                *cnt += 1;
                // Only a unique, unquantified, top-level premise definition `g = λ...` may be
                // considered for conservative unused-definition pruning; any `Hyp`, outer-quantified
                // `∀y. g = λx. y`, or conflicting multi-definition marks `g` as used!
                if !is_premise || n_foralls > 0 || *cnt >= 2 {
                    used_arrow_globals.insert(g.clone());
                }
                stack.push((lam, false));
                continue;
            }
        }
        stack.push((root, false));
    }

    while let Some((node, is_head)) = stack.pop() {
        if !visited.insert((std::ptr::from_ref(node), is_head)) {
            continue;
        }
        match node {
            CanonicalTerm::Global(g) => {
                if is_head {
                    used_arrow_globals.insert(g.clone());
                } else {
                    let depth = type_cache
                        .entry(g)
                        .or_insert_with(|| ctx.global_typing().lookup(g))
                        .as_ref()
                        .map_or(0, arrow_depth);
                    if depth > 0 {
                        min_unapplied_arity.insert(g, 0);
                        non_def_unapplied.insert(g.clone());
                        used_arrow_globals.insert(g.clone());
                    }
                }
            }
            CanonicalTerm::App(f, a) => {
                if !is_head {
                    // Zero-allocation partial-application detection (`H(f a)` where `arrow_depth(f) > arity`):
                    // track `min_unapplied_arity` vs `max_applied_arity` so partial-app FuncExt
                    // triggers only when `g` occurs at two distinct arities `a1 < a2` (`a1 < depth`).
                    let (head, arity) = app_head_and_arity(node);
                    if let CanonicalTerm::Global(g) = head {
                        let e = max_applied_arity.entry(g).or_insert(0);
                        if arity > *e {
                            *e = arity;
                        }
                        let depth = type_cache
                            .entry(g)
                            .or_insert_with(|| ctx.global_typing().lookup(g))
                            .as_ref()
                            .map_or(0, arrow_depth);
                        if depth > arity {
                            let m = min_unapplied_arity.entry(g).or_insert(arity);
                            if arity < *m {
                                *m = arity;
                            }
                            non_def_unapplied.insert(g.clone());
                            used_arrow_globals.insert(g.clone());
                        }
                    }
                }
                if !has_bound_prop_arg_call {
                    let (arg_head, _) = app_head_and_arity(a.as_ref());
                    if matches!(arg_head, CanonicalTerm::Bound(_)) {
                        let (fn_head, fn_arity) = app_head_and_arity(f.as_ref());
                        if let CanonicalTerm::Global(g) = fn_head {
                            let ty_opt = type_cache
                                .entry(g)
                                .or_insert_with(|| ctx.global_typing().lookup(g));
                            if ty_opt
                                .as_ref()
                                .is_some_and(|ty| arrow_param_is_prop(ty, fn_arity))
                            {
                                has_bound_prop_arg_call = true;
                            }
                        }
                    }
                }
                stack.push((f.as_ref(), true));
                stack.push((a.as_ref(), false));
            }
            CanonicalTerm::Not(a) | CanonicalTerm::Lam(_, a) => {
                stack.push((a.as_ref(), false));
            }
            CanonicalTerm::Forall(ty, a) | CanonicalTerm::Exists(ty, a) => {
                if matches!(ty, CoreType::Arrow(..)) {
                    quant_arrow_types.insert(ty.clone());
                }
                stack.push((a.as_ref(), false));
            }
            CanonicalTerm::Eq(CoreType::Arrow(..), a, b) => {
                has_non_def_arrow_eq = true;
                stack.push((a.as_ref(), false));
                stack.push((b.as_ref(), false));
            }
            CanonicalTerm::And(a, b)
            | CanonicalTerm::Or(a, b)
            | CanonicalTerm::Imp(a, b)
            | CanonicalTerm::Eq(_, a, b) => {
                stack.push((a.as_ref(), false));
                stack.push((b.as_ref(), false));
            }
            _ => {}
        }
    }
    has_non_def_arrow_eq |= fo_def_eqs
        .iter()
        .any(|(g, ty)| non_def_unapplied.contains(*g) || quant_arrow_types.contains(*ty));
    let has_bare_unapplied_and_applied = min_unapplied_arity
        .iter()
        .any(|(g, &min_a)| min_a == 0 && max_applied_arity.get(g).is_some_and(|&max_a| max_a > 0));
    let has_partial_unapplied_and_applied = min_unapplied_arity.iter().any(|(g, &min_a)| {
        min_a > 0 && max_applied_arity.get(g).is_some_and(|&max_a| max_a > min_a)
    });
    ArrowUsage {
        has_bare_unapplied_and_applied,
        has_partial_unapplied_and_applied,
        has_bound_prop_arg_call,
        has_non_def_arrow_eq,
        non_def_unapplied,
        used_arrow_globals,
        quant_arrow_types,
    }
}

fn collect_arrow_sorts_in_term<G: Clone + Ord>(
    term: &FoTerm,
    table: &SymTable<G>,
    scan_original_args: bool,
    quant_arrow_types: &HashSet<CoreType>,
    out: &mut Vec<u16>,
) {
    if let FoTerm::App(sym, args) = term {
        let is_ho_app = matches!(table.kind(*sym), super::super::term::SymKind::HoApp);
        for (i, a) in args.iter().enumerate() {
            if !(is_ho_app && i == 0) {
                let eligible = match a {
                    FoTerm::App(asym, _) => match table.kind(*asym) {
                        super::super::term::SymKind::Original(_) => scan_original_args,
                        super::super::term::SymKind::TypedTemplate { .. } => {
                            let s = table.term_sort(a);
                            quant_arrow_types.contains(table.sort_type(s))
                        }
                        _ => false,
                    },
                    _ => false,
                };
                if eligible {
                    let s = table.term_sort(a);
                    if matches!(table.sort_type(s), CoreType::Arrow(..)) && !out.contains(&s) {
                        out.push(s);
                    }
                }
            }
            collect_arrow_sorts_in_term(a, table, scan_original_args, quant_arrow_types, out);
        }
    }
}

fn is_prop_valued_arg<G: Clone + Ord>(arg: &CanonicalTerm<G>, ctx: &ProofContext<G>) -> bool {
    if matches!(
        arg,
        CanonicalTerm::Truth
            | CanonicalTerm::Falsum
            | CanonicalTerm::Not(_)
            | CanonicalTerm::And(_, _)
            | CanonicalTerm::Or(_, _)
            | CanonicalTerm::Imp(_, _)
            | CanonicalTerm::Eq(_, _, _)
            | CanonicalTerm::Forall(_, _)
            | CanonicalTerm::Exists(_, _)
    ) {
        return true;
    }
    let (head, arity) = app_head_and_arity(arg);
    let CanonicalTerm::Global(g) = head else {
        return false;
    };
    let Some(ty) = ctx.global_typing().lookup(g) else {
        return false;
    };
    let mut cur = &ty;
    for _ in 0..arity {
        let CoreType::Arrow(_, cod) = cur else {
            return false;
        };
        cur = cod.as_ref();
    }
    *cur == CoreType::Prop
}

struct Problem<'a, 'b, G: Ord> {
    ctx: &'a ProofContext<G>,
    table: &'a mut SymTable<G>,
    set_quantifiers_only: bool,
    tier2: bool,
    has_prop_quant: bool,
    has_non_set_ho: bool,
    non_def_unapplied_arrow: std::collections::BTreeSet<G>,
    used_arrow_globals: std::collections::BTreeSet<G>,
    quant_arrow_types: HashSet<CoreType>,
    types: TypeCache<G>,
    analysis: Analysis<G>,
    conj_trim: BTreeMap<(bool, usize, u16), DefTrim>,
    cur_norm_target: Option<u32>,
    out: Vec<RawInputClause>,
    complete: bool,
    work: Work<'b>,
}

enum GuardStep<'a, G> {
    Forall(&'a CoreType),
    Imp(&'a CanonicalTerm<G>),
}

/// Peel interleaved outer `Forall` / single-clause `Imp` guards (`<= 24` steps, at least one
/// `Imp`) leading to an atomic-headed biconditional `A <=> B` (e.g. Mizar definitions
/// `∀A. (~v2(A) & l1(A)) => ∀B. m1(B, ...) => (P(A, B) <=> Φ(A, B))`).
fn peel_guarded_bicond<G>(
    formula: &CanonicalTerm<G>,
) -> Option<(Vec<GuardStep<'_, G>>, &CanonicalTerm<G>, &CanonicalTerm<G>)> {
    let mut steps = Vec::new();
    let mut cur = formula;
    let mut saw_imp = false;
    while steps.len() < 24 {
        match cur {
            CanonicalTerm::Forall(ty, body) => {
                steps.push(GuardStep::Forall(ty));
                cur = body.as_ref();
            }
            CanonicalTerm::Imp(g, rest) if is_single_clause_conj(g.as_ref()) => {
                saw_imp = true;
                steps.push(GuardStep::Imp(g.as_ref()));
                cur = rest.as_ref();
            }
            _ => break,
        }
    }
    if !saw_imp {
        return None;
    }
    let CanonicalTerm::Eq(CoreType::Prop, a, b) = cur else {
        return None;
    };
    if !(is_atomic_formula(a.as_ref()) || is_atomic_formula(b.as_ref())) {
        return None;
    }
    Some((steps, a.as_ref(), b.as_ref()))
}

#[derive(Clone, Copy)]
enum Part<'a, G> {
    Whole(&'a CanonicalTerm<G>),
    Direction {
        negative: &'a CanonicalTerm<G>,
        positive: &'a CanonicalTerm<G>,
        forward: bool,
    },
    GuardedDirection {
        steps: &'a [GuardStep<'a, G>],
        negative: &'a CanonicalTerm<G>,
        positive: &'a CanonicalTerm<G>,
        forward: bool,
    },
}

const MAX_CONJ_LEAVES: usize = 512;
const MAX_CONJ_DEPTH: usize = 512;
const MAX_LAMBDA_UNPACK: usize = 16;

impl<G: Clone + Ord> Problem<'_, '_, G> {
    #[allow(clippy::too_many_arguments)]
    fn emit_core(
        &mut self,
        part: Part<'_, G>,
        outer_tys: &[CoreType],
        conj_path: &[bool],
        leaf_tys: &[CoreType],
        lam_unpack: Option<(&[CoreType], bool)>,
        analysis_override: Option<&Analysis<G>>,
        source: InputSource,
        root_source: InputSource,
        conjecture: bool,
    ) -> Result<bool, IncompleteReason> {
        self.work.check()?;
        let mut definitions = Vec::new();
        let lam_tys = lam_unpack.map_or(&[][..], |(tys, _)| tys);
        let total_tys = outer_tys
            .len()
            .saturating_add(leaf_tys.len())
            .saturating_add(lam_tys.len());
        let mut outer_vars = Vec::with_capacity(outer_tys.len());
        let mut leaf_vars = Vec::with_capacity(leaf_tys.len());
        let mut lam_vars = Vec::with_capacity(lam_tys.len());
        let mut env = Vec::with_capacity(total_tys);
        for (i, ty) in outer_tys.iter().enumerate() {
            let Some(sort) = self.table.intern_sort(ty) else {
                return Ok(false);
            };
            let v = VarId::new(i as u32, sort);
            outer_vars.push(v);
            env.push(Some(FoTerm::Var(v)));
        }
        for (j, ty) in leaf_tys.iter().enumerate() {
            let Some(sort) = self.table.intern_sort(ty) else {
                return Ok(false);
            };
            let v = VarId::new((outer_tys.len() + j) as u32, sort);
            leaf_vars.push(v);
            env.push(Some(FoTerm::Var(v)));
        }
        let lam_base = outer_tys.len() + leaf_tys.len();
        for (k, ty) in lam_tys.iter().enumerate() {
            let Some(sort) = self.table.intern_sort(ty) else {
                return Ok(false);
            };
            let v = VarId::new((lam_base + k) as u32, sort);
            lam_vars.push(v);
            env.push(Some(FoTerm::Var(v)));
        }
        let mut next = total_tys as u32;
        let analysis = analysis_override.unwrap_or(&self.analysis);
        let mut cx = ClausifyCtx {
            ref_ctx: self.ctx,
            sym_table: self.table,
            type_cache: &mut self.types,
            extra_defs: &mut definitions,
            tseitin_emitted: BTreeMap::new(),
            root_source,
            is_conjecture: conjecture,
            tier2: self.tier2,
            has_prop_quant: self.has_prop_quant,
            has_non_set_ho: self.has_non_set_ho,
            work: &mut self.work,
            analysis,
        };
        let clauses = match &part {
            Part::Whole(t) => cx.clausify_signed(t, true, &mut env, &mut next),
            Part::Direction {
                negative,
                positive,
                forward,
            } => {
                let linear_n = self.tier2
                    && is_atomic_formula(positive)
                    && !is_atomic_formula(negative)
                    && cx.analysis.get(negative).count(false) > TSEITIN_THRESHOLD
                    && linear_clause_cap(
                        negative,
                        false,
                        cx.analysis,
                        MAX_LINEAR_DISTRIBUTE_CLAUSES,
                    )
                    .is_some();
                let linear_p = self.tier2
                    && is_atomic_formula(negative)
                    && !is_atomic_formula(positive)
                    && cx.analysis.get(positive).count(true) > TSEITIN_THRESHOLD
                    && linear_clause_cap(
                        positive,
                        true,
                        cx.analysis,
                        MAX_LINEAR_DISTRIBUTE_CLAUSES,
                    )
                    .is_some();
                let rename_n = self.tier2
                    && !is_atomic_formula(negative)
                    && cx.analysis.get(negative).count(false) > MAX_CLAUSES_PER_FORMULA
                    && !linear_n;
                let rename_p = self.tier2
                    && !is_atomic_formula(positive)
                    && cx.analysis.get(positive).count(true) > MAX_CLAUSES_PER_FORMULA
                    && !linear_p;
                let n = if linear_n {
                    cx.clausify_linear_or_rename(negative, false, &mut env, &mut next)
                } else {
                    cx.clausify_or_rename(negative, false, &mut env, &mut next, rename_n)
                };
                let p = if linear_p {
                    cx.clausify_linear_or_rename(positive, true, &mut env, &mut next)
                } else {
                    cx.clausify_or_rename(positive, true, &mut env, &mut next, rename_p)
                };
                n.zip(p).and_then(|(n, p)| {
                    let lim = if self.tier2 && (n.len() == 1 || p.len() == 1) {
                        MAX_LINEAR_DISTRIBUTE_CLAUSES
                    } else {
                        MAX_CLAUSES_PER_FORMULA
                    };
                    distribute_with_limit(cx.work, &n, &p, lim, |sa, sb| {
                        Arc::new(if *forward {
                            CnfStep::IffRefuteFwd(sa, sb)
                        } else {
                            CnfStep::IffRefuteBwd(sa, sb)
                        })
                    })
                })
            }
            Part::GuardedDirection {
                steps,
                negative,
                positive,
                forward,
            } => {
                enum Frame {
                    Forall(VarId),
                    Imp(Vec<SignedClause>),
                }
                let mut frames = Vec::with_capacity(steps.len());
                let mut ok = true;
                for st in *steps {
                    match *st {
                        GuardStep::Forall(ty) => {
                            let Some(sort) = cx.sym_table.intern_sort(ty) else {
                                ok = false;
                                break;
                            };
                            let var = VarId::new(next, sort);
                            let Some(n_next) = next.checked_add(1) else {
                                ok = false;
                                break;
                            };
                            next = n_next;
                            env.push(Some(FoTerm::Var(var)));
                            frames.push(Frame::Forall(var));
                        }
                        GuardStep::Imp(g) => {
                            let Some(cg) = cx.clausify_or_rename(g, false, &mut env, &mut next, false)
                            else {
                                ok = false;
                                break;
                            };
                            frames.push(Frame::Imp(cg));
                        }
                    }
                }
                if ok {
                    let linear_n = is_atomic_formula(positive)
                        && !is_atomic_formula(negative)
                        && cx.analysis.get(negative).count(false) > TSEITIN_THRESHOLD
                        && linear_clause_cap(
                            negative,
                            false,
                            cx.analysis,
                            MAX_LINEAR_DISTRIBUTE_CLAUSES,
                        )
                        .is_some();
                    let linear_p = is_atomic_formula(negative)
                        && !is_atomic_formula(positive)
                        && cx.analysis.get(positive).count(true) > TSEITIN_THRESHOLD
                        && linear_clause_cap(
                            positive,
                            true,
                            cx.analysis,
                            MAX_LINEAR_DISTRIBUTE_CLAUSES,
                        )
                        .is_some();
                    let rename_n = !is_atomic_formula(negative)
                        && cx.analysis.get(negative).count(false) > MAX_CLAUSES_PER_FORMULA
                        && !linear_n;
                    let rename_p = !is_atomic_formula(positive)
                        && cx.analysis.get(positive).count(true) > MAX_CLAUSES_PER_FORMULA
                        && !linear_p;
                    let n = if linear_n {
                        cx.clausify_linear_or_rename(negative, false, &mut env, &mut next)
                    } else {
                        cx.clausify_or_rename(negative, false, &mut env, &mut next, rename_n)
                    };
                    let p = if linear_p {
                        cx.clausify_linear_or_rename(positive, true, &mut env, &mut next)
                    } else {
                        cx.clausify_or_rename(positive, true, &mut env, &mut next, rename_p)
                    };
                    let mut acc = n.zip(p).and_then(|(n, p)| {
                        let lim = if n.len() == 1 || p.len() == 1 {
                            MAX_LINEAR_DISTRIBUTE_CLAUSES
                        } else {
                            MAX_CLAUSES_PER_FORMULA
                        };
                        distribute_with_limit(cx.work, &n, &p, lim, |sa, sb| {
                            Arc::new(if *forward {
                                CnfStep::IffRefuteFwd(sa, sb)
                            } else {
                                CnfStep::IffRefuteBwd(sa, sb)
                            })
                        })
                    });
                    for frame in frames.into_iter().rev() {
                        let Some(mut cur_rows) = acc else {
                            break;
                        };
                        acc = match frame {
                            Frame::Forall(var) => {
                                env.pop();
                                if cx.work.clauses(cur_rows.len()).is_none() {
                                    None
                                } else {
                                    for (_, s) in &mut cur_rows {
                                        let inner = s.clone();
                                        *s = Arc::new(CnfStep::ForallRefute { var, inner });
                                    }
                                    Some(cur_rows)
                                }
                            }
                            Frame::Imp(cg) => distribute_with_limit(
                                cx.work,
                                &cg,
                                &cur_rows,
                                MAX_LINEAR_DISTRIBUTE_CLAUSES,
                                |sg, sr| Arc::new(CnfStep::ImpRefute(sg, sr)),
                            ),
                        };
                    }
                    acc
                } else {
                    None
                }
            }
        };
        self.work.check()?;
        let Some(clauses) = clauses else {
            return Ok(false);
        };
        let new = clauses.len().saturating_add(definitions.len());
        self.work.retain(self.out.len(), new)?;
        let wrap_cost = total_tys.saturating_add(conj_path.len());
        self.work.spend(wrap_cost.saturating_mul(clauses.len()))?;
        for (lits, mut step) in clauses {
            if let Some((_, swapped)) = lam_unpack {
                step = Arc::new(CnfStep::LambdaDefUnpack {
                    vars: lam_vars.clone(),
                    swapped,
                    inner: step,
                });
            }
            step = wrap_outer_foralls(&leaf_vars, step);
            for &go_right in conj_path.iter().rev() {
                step = Arc::new(if go_right {
                    CnfStep::AndRefuteRight(step)
                } else {
                    CnfStep::AndRefuteLeft(step)
                });
            }
            let mut final_step = wrap_outer_foralls(&outer_vars, step);
            if let Some(target_id) = self.cur_norm_target {
                final_step = Arc::new(CnfStep::BetaEtaConvert {
                    target_id,
                    inner: final_step,
                });
            }
            self.out.push(RawInputClause {
                lits,
                meta: InputClauseMeta {
                    source,
                    root_source,
                    step: final_step,
                    is_conjecture: conjecture,
                },
            });
        }
        self.out.extend(definitions);
        Ok(true)
    }

    #[allow(clippy::too_many_arguments)]
    fn emit(
        &mut self,
        part: Part<'_, G>,
        outer_tys: &[CoreType],
        conj_path: &[bool],
        leaf_tys: &[CoreType],
        source: InputSource,
        root_source: InputSource,
        conjecture: bool,
    ) -> Result<bool, IncompleteReason> {
        self.emit_core(
            part,
            outer_tys,
            conj_path,
            leaf_tys,
            None,
            None,
            source,
            root_source,
            conjecture,
        )
    }

    /// Directly unpack a curried λ-definition `∀ȳ. lhs =_{τ₁→…→τₙ→cod} λx₁:τ₁…λxₙ:τₙ. body`
    /// (`1 <= n <= MAX_LAMBDA_UNPACK`, or symmetric) into `∀ȳ. ∀x₁…xₙ. (lhs @ x₁ @ … @ xₙ) =_{cod} body`
    /// with 0-TCB `CnfStep::LambdaDefUnpack` reconstruction (`n` `CongApp(_, Refl)` + 1 `BetaConv`).
    /// Uses a private local `Analysis` so `self.analysis` (keyed by pointers into the caller's
    /// formula) is never mutated or invalidated.
    /// Returns `Some((unpacked_ok, keep_arrow_eq))` if `cur` is a curried λ-definition.
    #[allow(clippy::too_many_arguments)]
    fn try_emit_lambda_def(
        &mut self,
        cur: &CanonicalTerm<G>,
        outer_tys: &[CoreType],
        conj_path: &[bool],
        leaf_tys: &[CoreType],
        source: InputSource,
        root_source: InputSource,
        conjecture: bool,
    ) -> Result<Option<(bool, bool)>, IncompleteReason> {
        let CanonicalTerm::Eq(eq_ty @ CoreType::Arrow(..), a, b) = cur else {
            return Ok(None);
        };
        let (other, lam_side, swapped) = match (a.as_ref(), b.as_ref()) {
            (lhs, rhs @ CanonicalTerm::Lam(..)) if !matches!(lhs, CanonicalTerm::Lam(..)) => {
                (lhs, rhs, false)
            }
            (lhs @ CanonicalTerm::Lam(..), rhs) if !matches!(rhs, CanonicalTerm::Lam(..)) => {
                (rhs, lhs, true)
            }
            _ => return Ok(None),
        };
        let mut lam_tys: Vec<CoreType> = Vec::new();
        let mut body = lam_side;
        let mut cod_ty = eq_ty;
        while lam_tys.len() < MAX_LAMBDA_UNPACK {
            let (CanonicalTerm::Lam(dom_ty, inner), CoreType::Arrow(arrow_dom, arrow_cod)) =
                (body, cod_ty)
            else {
                break;
            };
            if dom_ty != arrow_dom.as_ref() {
                break;
            }
            lam_tys.push(dom_ty.clone());
            body = inner.as_ref();
            cod_ty = arrow_cod.as_ref();
        }
        if lam_tys.is_empty() {
            return Ok(None);
        }
        // Skip 100% unused conservative top-level premise definitions (`g = λx₁…xₙ. body` where
        // there are no outer quantifiers, `g` has a single premise definition and never occurs
        // anywhere else in the problem, and `eq_ty` is not arrow-quantified). Mark `complete = false`
        // for belt-and-suspenders parity with `trim_predicate_defs`.
        if matches!(source, InputSource::Premise(_))
            && outer_tys.is_empty()
            && leaf_tys.is_empty()
            && conj_path.is_empty()
        {
            if let CanonicalTerm::Global(g) = other {
                if !self.used_arrow_globals.contains(g) && !self.quant_arrow_types.contains(eq_ty) {
                    self.complete = false;
                    return Ok(Some((true, false)));
                }
            }
        }
        let n = lam_tys.len();
        let mut applied_lhs = felix_core::shift_canonical(n, 0, other);
        for k in (0..n).rev() {
            applied_lhs = CanonicalTerm::App(
                Arc::new(applied_lhs),
                Arc::new(CanonicalTerm::Bound(k)),
            );
        }
        let unpacked_eq = CanonicalTerm::Eq(
            cod_ty.clone(),
            Arc::new(applied_lhs),
            Arc::new(body.clone()),
        );
        let mut local_analysis = Analysis::new();
        if local_analysis.inspect(&unpacked_eq, &mut self.work).is_none() {
            return Err(IncompleteReason::BudgetExhausted);
        }
        let CanonicalTerm::Eq(_, ref u_lhs, ref u_rhs) = unpacked_eq else {
            unreachable!()
        };
        let unpacked_ok = if *cod_ty == CoreType::Prop && is_atomic_formula(u_lhs.as_ref()) {
            let fwd_ok = self.emit_core(
                Part::Direction {
                    negative: u_lhs.as_ref(),
                    positive: u_rhs.as_ref(),
                    forward: true,
                },
                outer_tys,
                conj_path,
                leaf_tys,
                Some((&lam_tys, swapped)),
                Some(&local_analysis),
                source,
                root_source,
                conjecture,
            )?;
            let bwd_ok = self.emit_core(
                Part::Direction {
                    negative: u_rhs.as_ref(),
                    positive: u_lhs.as_ref(),
                    forward: false,
                },
                outer_tys,
                conj_path,
                leaf_tys,
                Some((&lam_tys, swapped)),
                Some(&local_analysis),
                source,
                root_source,
                conjecture,
            )?;
            fwd_ok && bwd_ok
        } else {
            self.emit_core(
                Part::Whole(&unpacked_eq),
                outer_tys,
                conj_path,
                leaf_tys,
                Some((&lam_tys, swapped)),
                Some(&local_analysis),
                source,
                root_source,
                conjecture,
            )?
        };
        let keep_arrow_eq = match other {
            CanonicalTerm::Global(g) => {
                self.non_def_unapplied_arrow.contains(g) || self.quant_arrow_types.contains(eq_ty)
            }
            _ => n <= 2,
        };
        Ok(Some((unpacked_ok, keep_arrow_eq)))
    }

    fn formula(
        &mut self,
        formula: &CanonicalTerm<G>,
        source: InputSource,
        conjecture: bool,
        trim: DefTrim,
    ) -> Result<(), IncompleteReason> {
        if trim.skip_fwd && trim.skip_bwd {
            self.complete = false;
            return Ok(());
        }
        let shape = self
            .analysis
            .inspect(formula, &mut self.work)
            .ok_or(IncompleteReason::BudgetExhausted)?;
        // A higher-order premise can already have useful concrete instances.
        // In this retry, keep those instances and omit the quantified schema.
        // Omission makes the clausal search incomplete, never authoritative.
        if self.set_quantifiers_only && !conjecture && shape.non_set_quantifier {
            self.complete = false;
            return Ok(());
        }
        match (source, formula) {
            (InputSource::Hyp(i), CanonicalTerm::Exists(_, body))
                if i > 0 && !self.ctx.types().is_empty() =>
            {
                self.work
                    .spend(shape.size.saturating_add(self.ctx.hypotheses().len()))?;
                if crate::engines::patterns::already_opened(self.ctx, body) {
                    return Ok(());
                }
            }
            (InputSource::Premise(_), _) if shape.lambda => {
                if super::normalize::shadowed(formula, self.ctx, &mut self.work)? {
                    return Ok(());
                }
            }
            _ => {}
        }
        let mut cur = formula;
        let mut outer_tys: Vec<CoreType> = Vec::new();
        while let CanonicalTerm::Forall(ty, body) = cur {
            outer_tys.push(ty.clone());
            cur = body;
        }
        // Each direction of a definition has its own Tseitin and variable
        // namespace. They share only the original formula's analysis and bill.
        if let CanonicalTerm::Eq(CoreType::Prop, a, b) = cur {
            if is_atomic_formula(a) || is_atomic_formula(b) {
                for (negative, positive, forward, skip) in [
                    (a, b, true, trim.skip_fwd),
                    (b, a, false, trim.skip_bwd),
                ] {
                    if skip {
                        self.complete = false;
                        continue;
                    }
                    let part = Part::Direction {
                        negative,
                        positive,
                        forward,
                    };
                    self.complete &=
                        self.emit(part, &outer_tys, &[], &[], source, source, conjecture)?;
                }
                return Ok(());
            }
        }
        // Also split guarded Mizar-style biconditional definitions
        // `∀x̄. G₁ ⇒ … ⇒ Gₖ ⇒ (A <=> B)` into independent forward/backward directions so
        // `trim_predicate_defs` can drop unused Skolem-heavy directions and each direction gets
        // its own linear clause budget!
        if self.tier2 {
            if let Some((steps, a, b)) = peel_guarded_bicond(formula) {
                for (negative, positive, forward, skip) in [
                    (a, b, true, trim.skip_fwd),
                    (b, a, false, trim.skip_bwd),
                ] {
                    if skip {
                        self.complete = false;
                        continue;
                    }
                    let part = Part::GuardedDirection {
                        steps: &steps,
                        negative,
                        positive,
                        forward,
                    };
                    self.complete &= self.emit(part, &[], &[], &[], source, source, conjecture)?;
                }
                return Ok(());
            }
        }
        // Direct N-ary curried λ-definition unpacking (`∀ȳ. C = λx₁…xₙ. body`):
        // avoids 4-layer `TypedTemplate`/`HoApp` truncation and unlocks arbitrary-arity
        // Isabelle/HOL/Mizar/TPTP definitions (e.g. 7-8 arg typeclasses, `sethood`, `exu`).
        if let Some((unpacked_ok, keep_arrow_eq)) =
            self.try_emit_lambda_def(cur, &outer_tys, &[], &[], source, source, conjecture)?
        {
            if unpacked_ok && !keep_arrow_eq {
                return Ok(());
            }
            if !unpacked_ok {
                self.complete = false;
            }
        }
        let split_top_conj_for_sine = self.tier2
            && outer_tys.is_empty()
            && !conjecture
            && matches!(cur, CanonicalTerm::And(_, _));
        let split_conj_for_lam_def =
            shape.lambda && matches!(cur, CanonicalTerm::And(_, _)) && has_conj_lambda_def(cur);
        if !split_top_conj_for_sine
            && !split_conj_for_lam_def
            && self.emit(Part::Whole(formula), &[], &[], &[], source, source, conjecture)?
        {
            return Ok(());
        }
        // Recursively split deep top-level conjunctions (e.g. 150+ conjunct bundled axioms
        // containing mixed FO/HO leaves) so non-FOF or oversized conjuncts never drop sibling
        // FO conjuncts, each top-level leaf receives its own SInE group (`PremiseConj`/`HypConj`),
        // and unused predicate definitions inside bundled conjunctions are trimmed cleanly;
        // `reconstruct_clausal` hoists shared `AndRefute*` spines in O(depth).
        if matches!(cur, CanonicalTerm::And(_, _)) {
            let mut stack: Vec<(&CanonicalTerm<G>, Vec<bool>)> = vec![(cur, Vec::new())];
            let mut leaves_seen = 0usize;
            while let Some((node, path)) = stack.pop() {
                if let CanonicalTerm::And(a, b) = node {
                    if leaves_seen.saturating_add(stack.len()).saturating_add(2) <= MAX_CONJ_LEAVES
                        && path.len() < MAX_CONJ_DEPTH
                    {
                        self.work.spend(1)?;
                        let mut pr = path.clone();
                        pr.push(true);
                        let mut pl = path;
                        pl.push(false);
                        stack.push((b.as_ref(), pr));
                        stack.push((a.as_ref(), pl));
                        continue;
                    }
                }
                if leaves_seen >= MAX_CONJ_LEAVES {
                    self.complete = false;
                    break;
                }
                leaves_seen += 1;
                let leaf_id = leaves_seen as u16;
                let leaf_root_source = if split_top_conj_for_sine {
                    match source {
                        InputSource::Premise(ix) => InputSource::PremiseConj(ix, leaf_id),
                        InputSource::Hyp(ix) => InputSource::HypConj(ix, leaf_id),
                        other => other,
                    }
                } else {
                    source
                };
                let leaf_trim = if split_top_conj_for_sine {
                    match source {
                        InputSource::Premise(ix) => self
                            .conj_trim
                            .get(&(true, ix, leaf_id))
                            .copied()
                            .unwrap_or_default(),
                        InputSource::Hyp(ix) => self
                            .conj_trim
                            .get(&(false, ix, leaf_id))
                            .copied()
                            .unwrap_or_default(),
                        _ => DefTrim::default(),
                    }
                } else {
                    DefTrim::default()
                };
                if leaf_trim.skip_fwd && leaf_trim.skip_bwd {
                    self.complete = false;
                    continue;
                }
                if split_top_conj_for_sine {
                    let (is_taut, ops) = super::tautology::is_qf_euf_tautology_with_work(node);
                    let _ = self.work.spend(ops / 64);
                    if is_taut {
                        continue;
                    }
                }
                let mut leaf_cur = node;
                let mut leaf_tys: Vec<CoreType> = Vec::new();
                while let CanonicalTerm::Forall(ty, body) = leaf_cur {
                    leaf_tys.push(ty.clone());
                    leaf_cur = body.as_ref();
                }
                if let Some((unpacked_ok, keep_arrow_eq)) = self.try_emit_lambda_def(
                    leaf_cur,
                    &outer_tys,
                    &path,
                    &leaf_tys,
                    source,
                    leaf_root_source,
                    conjecture,
                )? {
                    if unpacked_ok && !keep_arrow_eq {
                        continue;
                    }
                    if !unpacked_ok {
                        self.complete = false;
                    }
                }
                if leaf_trim.skip_fwd || leaf_trim.skip_bwd {
                    if let CanonicalTerm::Eq(CoreType::Prop, a, b) = leaf_cur {
                        if is_atomic_formula(a) || is_atomic_formula(b) {
                            for (negative, positive, forward, skip) in [
                                (a, b, true, leaf_trim.skip_fwd),
                                (b, a, false, leaf_trim.skip_bwd),
                            ] {
                                if skip {
                                    self.complete = false;
                                    continue;
                                }
                                let part = Part::Direction {
                                    negative,
                                    positive,
                                    forward,
                                };
                                self.complete &= self.emit(
                                    part,
                                    &outer_tys,
                                    &path,
                                    &leaf_tys,
                                    source,
                                    leaf_root_source,
                                    conjecture,
                                )?;
                            }
                            continue;
                        }
                    }
                }
                if self.emit(
                    Part::Whole(node),
                    &outer_tys,
                    &path,
                    &[],
                    source,
                    leaf_root_source,
                    conjecture,
                )? {
                    continue;
                }
                // Try split-direction biconditional extraction on an individual conjunct leaf
                // (e.g. `sym <=> large_formula` inside a giant bundled conjunction).
                if let CanonicalTerm::Eq(CoreType::Prop, a, b) = leaf_cur {
                    if is_atomic_formula(a) || is_atomic_formula(b) {
                        for (negative, positive, forward, skip) in [
                            (a, b, true, leaf_trim.skip_fwd),
                            (b, a, false, leaf_trim.skip_bwd),
                        ] {
                            if skip {
                                self.complete = false;
                                continue;
                            }
                            let part = Part::Direction {
                                negative,
                                positive,
                                forward,
                            };
                            self.complete &= self.emit(
                                part,
                                &outer_tys,
                                &path,
                                &leaf_tys,
                                source,
                                leaf_root_source,
                                conjecture,
                            )?;
                        }
                        continue;
                    }
                }
                self.complete = false;
            }
        } else {
            self.complete = false;
        }
        Ok(())
    }

    fn locals(
        &mut self,
        eff_hyps: &[&CanonicalTerm<G>],
        hyp_norm_ids: &[Option<u32>],
        defer: bool,
        theory_first: bool,
        mark_all: bool,
        skip_hyp: &[bool],
        hyp_trim: &[DefTrim],
    ) -> Result<(), IncompleteReason> {
        for (i, &term) in eff_hyps.iter().enumerate() {
            if skip_hyp.get(i).copied().unwrap_or(false) {
                continue;
            }
            if (theory_first && i > 0) == defer {
                let trim = hyp_trim.get(i).copied().unwrap_or_default();
                self.cur_norm_target = hyp_norm_ids.get(i).copied().flatten();
                let res = self.formula(term, InputSource::Hyp(i), i == 0 || mark_all, trim);
                self.cur_norm_target = None;
                res?;
            }
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Default)]
struct DefTrim {
    skip_fwd: bool,
    skip_bwd: bool,
}

fn check_pred_def_side<G: Clone + Ord>(
    lhs: &CanonicalTerm<G>,
    rhs: &CanonicalTerm<G>,
    n_outer: usize,
    ops: &mut usize,
    op_cap: usize,
) -> Option<G> {
    let (head, args) = lhs.application_spine();
    let CanonicalTerm::Global(g) = head else {
        return None;
    };
    *ops = ops.saturating_add(1 + args.len());
    if *ops > op_cap {
        return None;
    }
    let mut param_indices = Vec::with_capacity(args.len());
    for a in &args {
        let CanonicalTerm::Bound(i) = a else {
            return None;
        };
        if *i >= n_outer || param_indices.contains(i) {
            return None;
        }
        param_indices.push(*i);
    }
    let rhs_ok = crate::dag::scoped(rhs, 0, |node, loc| {
        *ops = ops.saturating_add(1);
        if *ops > op_cap {
            return None;
        }
        match node {
            CanonicalTerm::Global(other) if other == g => None,
            CanonicalTerm::Bound(i) if *i >= loc => {
                let rel = *i - loc;
                if rel < n_outer && !param_indices.contains(&rel) {
                    None
                } else {
                    Some(())
                }
            }
            _ => Some(()),
        }
    })
    .is_some();
    rhs_ok.then(|| g.clone())
}

fn extract_pred_def_globals<G: Clone + Ord>(
    formula: &CanonicalTerm<G>,
    ops: &mut usize,
    op_cap: usize,
) -> Option<(Option<G>, Option<G>)> {
    let mut cur = formula;
    let mut n_outer = 0usize;
    let mut guards: Vec<&CanonicalTerm<G>> = Vec::new();
    let mut steps = 0usize;
    while steps < 24 {
        match cur {
            CanonicalTerm::Forall(_, body) => {
                n_outer += 1;
                steps += 1;
                cur = body.as_ref();
            }
            CanonicalTerm::Imp(g, rest) if is_single_clause_conj(g.as_ref()) => {
                guards.push(g.as_ref());
                steps += 1;
                cur = rest.as_ref();
            }
            _ => break,
        }
    }
    *ops = ops.saturating_add(1 + steps);
    if *ops > op_cap {
        return None;
    }
    let CanonicalTerm::Eq(CoreType::Prop, a, b) = cur else {
        return None;
    };
    let guard_free_of = |g: &G, ops: &mut usize| -> bool {
        guards.iter().all(|guard| {
            crate::dag::scoped(guard, 0, |node, _| {
                *ops = ops.saturating_add(1);
                if *ops > op_cap {
                    return None;
                }
                match node {
                    CanonicalTerm::Global(other) if other == g => None,
                    _ => Some(()),
                }
            })
            .is_some()
        })
    };
    let ga = check_pred_def_side(a, b, n_outer, ops, op_cap)
        .filter(|g| *ops <= op_cap && guard_free_of(g, ops));
    if *ops > op_cap {
        return None;
    }
    let gb = check_pred_def_side(b, a, n_outer, ops, op_cap)
        .filter(|g| *ops <= op_cap && guard_free_of(g, ops));
    (ga.is_some() || gb.is_some()).then_some((ga, gb))
}

fn scan_global_polarities<'a, G: Ord>(
    root: &'a CanonicalTerm<G>,
    init_pol: u8,
    seen: &mut BTreeMap<&'a G, u8>,
    non_pred: &mut std::collections::BTreeSet<&'a G>,
    ops: &mut usize,
    op_cap: usize,
) -> bool {
    let flip = |p: u8| match p {
        1 => 2,
        2 => 1,
        _ => 3,
    };
    // Stack items: `(term, in_prop_pos, pol)` where `pol`: 1 = pos, 2 = neg, 3 = both.
    let mut visited: HashSet<(*const CanonicalTerm<G>, bool, u8)> = HashSet::new();
    let mut stack = vec![(root, true, init_pol)];
    while let Some((node, in_prop, pol)) = stack.pop() {
        if !visited.insert((std::ptr::from_ref(node), in_prop, pol)) {
            continue;
        }
        *ops += 1;
        if *ops > op_cap {
            return false;
        }
        match node {
            CanonicalTerm::Truth
            | CanonicalTerm::Falsum
            | CanonicalTerm::Bound(_)
            | CanonicalTerm::Intrinsic(_)
            | CanonicalTerm::OpaqueInteger(_)
            | CanonicalTerm::LogicalSelect(_) => {}
            CanonicalTerm::Global(g) => {
                if !in_prop {
                    non_pred.insert(g);
                }
                *seen.entry(g).or_insert(0) |= if in_prop { pol } else { 3 };
            }
            CanonicalTerm::Not(a) => {
                stack.push((a.as_ref(), in_prop, if in_prop { flip(pol) } else { 3 }));
            }
            CanonicalTerm::And(a, b) | CanonicalTerm::Or(a, b) => {
                let p = if in_prop { pol } else { 3 };
                stack.push((b.as_ref(), in_prop, p));
                stack.push((a.as_ref(), in_prop, p));
            }
            CanonicalTerm::Imp(a, b) => {
                stack.push((b.as_ref(), in_prop, if in_prop { pol } else { 3 }));
                stack.push((a.as_ref(), in_prop, if in_prop { flip(pol) } else { 3 }));
            }
            CanonicalTerm::Eq(CoreType::Prop, a, b) => {
                stack.push((b.as_ref(), in_prop, 3));
                stack.push((a.as_ref(), in_prop, 3));
            }
            CanonicalTerm::Eq(_, a, b) => {
                stack.push((b.as_ref(), false, 3));
                stack.push((a.as_ref(), false, 3));
            }
            CanonicalTerm::Forall(_, b) | CanonicalTerm::Exists(_, b) => {
                stack.push((b.as_ref(), in_prop, if in_prop { pol } else { 3 }));
            }
            CanonicalTerm::Lam(_, b) => {
                stack.push((b.as_ref(), false, 3));
            }
            CanonicalTerm::App(_, _) => {
                let (head, args) = node.application_spine();
                for a in args {
                    stack.push((a, false, 3));
                }
                if let CanonicalTerm::Global(g) = head {
                    if !in_prop {
                        non_pred.insert(g);
                    }
                    *seen.entry(g).or_insert(0) |= if in_prop { pol } else { 3 };
                } else {
                    stack.push((head, false, 3));
                }
            }
        }
    }
    true
}

fn scan_formula_polarities<'a, G: Ord>(
    formula: &'a CanonicalTerm<G>,
    trim: DefTrim,
    is_def: bool,
    pos_cnt: &mut BTreeMap<&'a G, u32>,
    neg_cnt: &mut BTreeMap<&'a G, u32>,
    non_pred: &mut std::collections::BTreeSet<&'a G>,
    ops: &mut usize,
    op_cap: usize,
) -> bool {
    if trim.skip_fwd && trim.skip_bwd {
        return true;
    }
    let mut seen: BTreeMap<&'a G, u8> = BTreeMap::new();
    let ok = if is_def && (trim.skip_fwd || trim.skip_bwd) {
        let mut cur = formula;
        let mut guards: Vec<&'a CanonicalTerm<G>> = Vec::new();
        let mut steps = 0usize;
        while steps < 24 {
            match cur {
                CanonicalTerm::Forall(_, b) => {
                    steps += 1;
                    cur = b.as_ref();
                }
                CanonicalTerm::Imp(g, rest) if is_single_clause_conj(g.as_ref()) => {
                    guards.push(g.as_ref());
                    steps += 1;
                    cur = rest.as_ref();
                }
                _ => break,
            }
        }
        if let CanonicalTerm::Eq(CoreType::Prop, a, b) = cur {
            let guards_ok = guards
                .into_iter()
                .all(|g| scan_global_polarities(g, 2, &mut seen, non_pred, ops, op_cap));
            if !guards_ok {
                false
            } else if !trim.skip_fwd {
                scan_global_polarities(a, 2, &mut seen, non_pred, ops, op_cap)
                    && scan_global_polarities(b, 1, &mut seen, non_pred, ops, op_cap)
            } else {
                scan_global_polarities(b, 2, &mut seen, non_pred, ops, op_cap)
                    && scan_global_polarities(a, 1, &mut seen, non_pred, ops, op_cap)
            }
        } else {
            scan_global_polarities(formula, 1, &mut seen, non_pred, ops, op_cap)
        }
    } else {
        scan_global_polarities(formula, 1, &mut seen, non_pred, ops, op_cap)
    };
    if !ok {
        return false;
    }
    for (g, mask) in seen {
        if mask & 1 != 0 {
            *pos_cnt.entry(g).or_insert(0) += 1;
        }
        if mask & 2 != 0 {
            *neg_cnt.entry(g).or_insert(0) += 1;
        }
    }
    true
}

/// Flatten a top-level unquantified `And` tree using the exact same left-to-right stack order
/// and `MAX_CONJ_LEAVES` / `MAX_CONJ_DEPTH` bounds as `Problem::formula`, so 1-based leaf IDs
/// match identically between `trim_predicate_defs` and clausification.
fn flatten_top_conj_leaves<'a, G>(root: &'a CanonicalTerm<G>) -> Option<Vec<&'a CanonicalTerm<G>>> {
    if !matches!(root, CanonicalTerm::And(_, _)) {
        return None;
    }
    let mut leaves: Vec<&'a CanonicalTerm<G>> = Vec::new();
    let mut stack: Vec<(&'a CanonicalTerm<G>, usize)> = vec![(root, 0)];
    while let Some((node, depth)) = stack.pop() {
        if let CanonicalTerm::And(a, b) = node {
            if leaves.len().saturating_add(stack.len()).saturating_add(2) <= MAX_CONJ_LEAVES
                && depth < MAX_CONJ_DEPTH
            {
                stack.push((b.as_ref(), depth + 1));
                stack.push((a.as_ref(), depth + 1));
                continue;
            }
        }
        if leaves.len() >= MAX_CONJ_LEAVES {
            break;
        }
        leaves.push(node);
    }
    (leaves.len() >= 2).then_some(leaves)
}

/// Extract the unary predicate head `g` if `formula` witnesses that `g` is inhabited
/// (`∃x:Set. g(x)` or ground `g(c)`).
fn inhabited_unary_guard_global<G: Clone>(formula: &CanonicalTerm<G>) -> Option<G> {
    match formula {
        CanonicalTerm::Exists(CoreType::Set, body) => {
            if let CanonicalTerm::App(h, arg) = body.as_ref() {
                if matches!(arg.as_ref(), CanonicalTerm::Bound(0)) {
                    if let CanonicalTerm::Global(g) = h.as_ref() {
                        return Some(g.clone());
                    }
                }
            }
            None
        }
        CanonicalTerm::App(h, _) => match h.as_ref() {
            CanonicalTerm::Global(g) => Some(g.clone()),
            _ => None,
        },
        _ => None,
    }
}

/// Vampire `PredicateDefinition`-style pre-CNF two-pass polarity trimming on Tier-2+ problems:
/// for a conservative predicate definition `∀x̄. P(x̄) <=> Φ(x̄)` (distinct vars, `fv(Φ) ⊆ x̄`,
/// `P` non-recursive and used strictly as a predicate), drops unused definitions and unused
/// one-polarity directions before Skolemization/clausification. Also trims individual leaves
/// inside top-level unquantified bundled conjunction axioms (e.g. `alg444_1`).
fn trim_predicate_defs<G: Clone + Ord>(
    hyp_terms: &[&CanonicalTerm<G>],
    prem_terms: &[&CanonicalTerm<G>],
    skip_hyp: &mut [bool],
    skip_premise: &mut [bool],
    budget: &mut BudgetTracker,
) -> (Vec<DefTrim>, Vec<DefTrim>, BTreeMap<(bool, usize, u16), DefTrim>, bool) {
    let n_hyps = hyp_terms.len();
    let n_prems = prem_terms.len();
    let mut hyp_trim = vec![DefTrim::default(); n_hyps];
    let mut prem_trim = vec![DefTrim::default(); n_prems];
    let mut conj_trim: BTreeMap<(bool, usize, u16), DefTrim> = BTreeMap::new();
    let op_cap = (budget.remaining_work() / 16).min(1024).saturating_mul(64);
    if budget.remaining_work() < 512 || op_cap < 256 {
        return (hyp_trim, prem_trim, conj_trim, false);
    }

    // Collect candidate conservative predicate definitions (never `Hyp(0)`), strictly metered.
    struct ConjLeafEntry<'a, G> {
        is_prem: bool,
        idx: usize,
        leaf_id: u16,
        term: &'a CanonicalTerm<G>,
        def_pair: Option<(Option<G>, Option<G>)>,
        trim: DefTrim,
    }
    let mut ops = 0usize;
    let mut credit = 0usize;
    let mut hyp_defs: Vec<Option<(Option<G>, Option<G>)>> = vec![None; n_hyps];
    let mut prem_defs: Vec<Option<(Option<G>, Option<G>)>> = vec![None; n_prems];
    let mut hyp_is_conj = vec![false; n_hyps];
    let mut prem_is_conj = vec![false; n_prems];
    let mut conj_entries: Vec<ConjLeafEntry<'_, G>> = Vec::new();
    let mut any_def = false;
    for i in 1..n_hyps {
        if !skip_hyp[i] {
            let ht = hyp_terms[i];
            if let Some(leaves) = flatten_top_conj_leaves(ht) {
                hyp_is_conj[i] = true;
                for (k, leaf) in leaves.into_iter().enumerate() {
                    let def_pair = extract_pred_def_globals(leaf, &mut ops, op_cap);
                    if ops > op_cap {
                        let _ = budget.prepay(ops, &mut credit);
                        return (hyp_trim, prem_trim, conj_trim, false);
                    }
                    any_def |= def_pair.is_some();
                    conj_entries.push(ConjLeafEntry {
                        is_prem: false,
                        idx: i,
                        leaf_id: (k + 1) as u16,
                        term: leaf,
                        def_pair,
                        trim: DefTrim::default(),
                    });
                }
            } else {
                hyp_defs[i] = extract_pred_def_globals(ht, &mut ops, op_cap);
                if ops > op_cap {
                    let _ = budget.prepay(ops, &mut credit);
                    return (hyp_trim, prem_trim, conj_trim, false);
                }
                any_def |= hyp_defs[i].is_some();
            }
        }
    }
    for i in 0..n_prems {
        if !skip_premise[i] {
            let pt = prem_terms[i];
            if let Some(leaves) = flatten_top_conj_leaves(pt) {
                prem_is_conj[i] = true;
                for (k, leaf) in leaves.into_iter().enumerate() {
                    let def_pair = extract_pred_def_globals(leaf, &mut ops, op_cap);
                    if ops > op_cap {
                        let _ = budget.prepay(ops, &mut credit);
                        return (hyp_trim, prem_trim, conj_trim, false);
                    }
                    any_def |= def_pair.is_some();
                    conj_entries.push(ConjLeafEntry {
                        is_prem: true,
                        idx: i,
                        leaf_id: (k + 1) as u16,
                        term: leaf,
                        def_pair,
                        trim: DefTrim::default(),
                    });
                }
            } else {
                prem_defs[i] = extract_pred_def_globals(pt, &mut ops, op_cap);
                if ops > op_cap {
                    let _ = budget.prepay(ops, &mut credit);
                    return (hyp_trim, prem_trim, conj_trim, false);
                }
                any_def |= prem_defs[i].is_some();
            }
        }
    }
    if !budget.prepay(ops, &mut credit) || !any_def {
        return (hyp_trim, prem_trim, conj_trim, false);
    }
    ops = 0;

    let mut trimmed_any = false;
    for _pass in 0..2 {
        let mut pos_cnt: BTreeMap<&G, u32> = BTreeMap::new();
        let mut neg_cnt: BTreeMap<&G, u32> = BTreeMap::new();
        let mut non_pred: std::collections::BTreeSet<&G> = std::collections::BTreeSet::new();

        let mut scan_ok = true;
        for (i, &ht) in hyp_terms.iter().enumerate() {
            if skip_hyp[i] || hyp_is_conj[i] {
                continue;
            }
            if !scan_formula_polarities(
                ht,
                hyp_trim[i],
                hyp_defs[i].is_some(),
                &mut pos_cnt,
                &mut neg_cnt,
                &mut non_pred,
                &mut ops,
                op_cap,
            ) {
                scan_ok = false;
                break;
            }
        }
        if scan_ok {
            for (i, &pt) in prem_terms.iter().enumerate() {
                if skip_premise[i] || prem_is_conj[i] {
                    continue;
                }
                if !scan_formula_polarities(
                    pt,
                    prem_trim[i],
                    prem_defs[i].is_some(),
                    &mut pos_cnt,
                    &mut neg_cnt,
                    &mut non_pred,
                    &mut ops,
                    op_cap,
                ) {
                    scan_ok = false;
                    break;
                }
            }
        }
        if scan_ok {
            for entry in &conj_entries {
                if entry.trim.skip_fwd && entry.trim.skip_bwd {
                    continue;
                }
                if !scan_formula_polarities(
                    entry.term,
                    entry.trim,
                    entry.def_pair.is_some(),
                    &mut pos_cnt,
                    &mut neg_cnt,
                    &mut non_pred,
                    &mut ops,
                    op_cap,
                ) {
                    scan_ok = false;
                    break;
                }
            }
        }
        let paid = budget.prepay(ops, &mut credit);
        ops = 0;
        if !scan_ok || !paid {
            break;
        }

        let mut changed = false;
        let mut try_trim = |def_pair: &(Option<G>, Option<G>), trim: &mut DefTrim| {
            if trim.skip_fwd && trim.skip_bwd {
                return;
            }
            for (g_opt, g_on_left) in [(&def_pair.0, true), (&def_pair.1, false)] {
                let Some(g) = g_opt.as_ref() else {
                    continue;
                };
                if non_pred.contains(g) {
                    continue;
                }
                let own_pos = u32::from(if g_on_left {
                    !trim.skip_bwd
                } else {
                    !trim.skip_fwd
                });
                let own_neg = u32::from(if g_on_left {
                    !trim.skip_fwd
                } else {
                    !trim.skip_bwd
                });
                let ext_pos = pos_cnt.get(g).copied().unwrap_or(0).saturating_sub(own_pos);
                let ext_neg = neg_cnt.get(g).copied().unwrap_or(0).saturating_sub(own_neg);
                let new_skip_fwd = trim.skip_fwd || if g_on_left { ext_pos == 0 } else { ext_neg == 0 };
                let new_skip_bwd = trim.skip_bwd || if g_on_left { ext_neg == 0 } else { ext_pos == 0 };
                if new_skip_fwd != trim.skip_fwd || new_skip_bwd != trim.skip_bwd {
                    let new_own_pos = u32::from(if g_on_left {
                        !new_skip_bwd
                    } else {
                        !new_skip_fwd
                    });
                    let new_own_neg = u32::from(if g_on_left {
                        !new_skip_fwd
                    } else {
                        !new_skip_bwd
                    });
                    if new_own_pos < own_pos {
                        if let Some(c) = pos_cnt.get_mut(g) {
                            *c = c.saturating_sub(own_pos - new_own_pos);
                        }
                    }
                    if new_own_neg < own_neg {
                        if let Some(c) = neg_cnt.get_mut(g) {
                            *c = c.saturating_sub(own_neg - new_own_neg);
                        }
                    }
                    trim.skip_fwd = new_skip_fwd;
                    trim.skip_bwd = new_skip_bwd;
                    changed = true;
                    trimmed_any = true;
                    return;
                }
            }
        };

        for i in 1..n_hyps {
            if !skip_hyp[i] {
                if let Some(ref pair) = hyp_defs[i] {
                    try_trim(pair, &mut hyp_trim[i]);
                    if hyp_trim[i].skip_fwd && hyp_trim[i].skip_bwd {
                        skip_hyp[i] = true;
                    }
                }
            }
        }
        for i in 0..n_prems {
            if !skip_premise[i] {
                if let Some(ref pair) = prem_defs[i] {
                    try_trim(pair, &mut prem_trim[i]);
                    if prem_trim[i].skip_fwd && prem_trim[i].skip_bwd {
                        skip_premise[i] = true;
                    }
                }
            }
        }
        for entry in &mut conj_entries {
            if let Some(ref pair) = entry.def_pair {
                try_trim(pair, &mut entry.trim);
            }
        }
        if !changed {
            break;
        }
    }
    for entry in conj_entries {
        if entry.trim.skip_fwd || entry.trim.skip_bwd {
            conj_trim.insert((entry.is_prem, entry.idx, entry.leaf_id), entry.trim);
        }
    }
    (hyp_trim, prem_trim, conj_trim, trimmed_any)
}

pub(in crate::engines::superposition) fn clausify_problem<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    premises: &[SolverPremise<'_, G>],
    table: &mut SymTable<G>,
    budget: &mut BudgetTracker,
) -> Result<(Vec<RawInputClause>, bool), IncompleteReason> {
    let tier2 = budget.is_tier2();
    let n_hyps = ctx.hypotheses().len();
    let n_prems = premises.len();

    // 0. Bounded pre-CNF βη-normalization (zero overhead on FOF formulas with no `Lam`):
    //    reduces β/η-redexes BEFORE tautology filtering, congruence filtering, `trim_predicate_defs`,
    //    `scan_arrow_usage`, and lowering, reconstructing via 1 kernel `prove_convert_in` node!
    let mut norm_hyp_terms: Vec<Option<(CanonicalTerm<G>, u32)>> = vec![None; n_hyps];
    let mut norm_prem_terms: Vec<Option<(CanonicalTerm<G>, u32)>> = vec![None; n_prems];
    if budget.remaining_work() >= 64 {
        let norm_cap = (budget.remaining_work() / 8)
            .clamp(64, 2048)
            .min(budget.remaining_work());
        let mut norm_budget = budget.with_work_cap(norm_cap);
        let norm_allowance = norm_budget.remaining_work();
        let mut norm_work = Work::new(&mut norm_budget);
        for (i, hyp) in ctx.hypotheses().iter().enumerate() {
            if norm_work.check().is_err() {
                break;
            }
            if let Some(norm) = super::normalize::beta_eta_norm_if_safe(hyp.term(), 256, &mut norm_work) {
                if ctx
                    .scoped_term(&norm)
                    .is_ok_and(|sc| *sc.core_type() == CoreType::Prop)
                {
                    let tid = table.push_norm_target(norm.clone());
                    norm_hyp_terms[i] = Some((norm, tid));
                }
            }
        }
        for (i, prem) in premises.iter().enumerate() {
            if norm_work.check().is_err() {
                break;
            }
            if let Some(norm) =
                super::normalize::beta_eta_norm_if_safe(prem.fact.term(), 256, &mut norm_work)
            {
                if ctx
                    .scoped_term(&norm)
                    .is_ok_and(|sc| *sc.core_type() == CoreType::Prop)
                {
                    let tid = table.push_norm_target(norm.clone());
                    norm_prem_terms[i] = Some((norm, tid));
                }
            }
        }
        budget.settle(norm_allowance, &norm_budget);
    }
    let eff_hyps: Vec<&CanonicalTerm<G>> = ctx
        .hypotheses()
        .iter()
        .enumerate()
        .map(|(i, h)| norm_hyp_terms[i].as_ref().map_or(h.term(), |(t, _)| t))
        .collect();
    let hyp_norm_ids: Vec<Option<u32>> = norm_hyp_terms
        .iter()
        .map(|o| o.as_ref().map(|&(_, id)| id))
        .collect();
    let eff_prems: Vec<&CanonicalTerm<G>> = premises
        .iter()
        .enumerate()
        .map(|(i, p)| norm_prem_terms[i].as_ref().map_or(p.fact.term(), |(t, _)| t))
        .collect();
    let prem_norm_ids: Vec<Option<u32>> = norm_prem_terms
        .iter()
        .map(|o| o.as_ref().map(|&(_, id)| id))
        .collect();

    // Pre-CNF quantifier-free Propositional + EUF tautology filter: skip universally quantified
    // tautology axioms in both `eff_hyps[1..]` (TPTP/THF axioms) and `eff_prems` BEFORE
    // computing `has_prop_quant` and clausifying so they never falsely force FOOL mode or flood
    // saturation with bare-`$o` Tseitin clauses. `eff_hyps[0]` (negated conjecture) is
    // NEVER skipped, and effort is strictly bounded and billed against `budget`.
    let mut skip_hyp = vec![false; n_hyps];
    let mut skip_premise = vec![false; n_prems];
    // Drop premises whose normalized form duplicates a local hypothesis in `ref_ctx`.
    if n_hyps > 0 && norm_prem_terms.iter().any(Option::is_some) {
        let hyp_set: BTreeSet<&CanonicalTerm<G>> = eff_hyps.iter().copied().collect();
        for (i, &pt) in eff_prems.iter().enumerate() {
            if norm_prem_terms[i].is_some() && hyp_set.contains(pt) {
                skip_premise[i] = true;
            }
        }
    }
    let mut taut_credit = 0usize;
    let mut taut_work_cap = (budget.remaining_work() / 8).min(2048);
    if budget.remaining_work() >= 512 && taut_work_cap >= 16 {
        let mut inhabited_guards: BTreeSet<G> = BTreeSet::new();
        for &ht in &eff_hyps {
            if let Some(g) = inhabited_unary_guard_global(ht) {
                inhabited_guards.insert(g);
            }
        }
        for (i, &pt) in eff_prems.iter().enumerate() {
            if !skip_premise[i] {
                if let Some(g) = inhabited_unary_guard_global(pt) {
                    inhabited_guards.insert(g);
                }
            }
        }
        for (i, &ht) in eff_hyps.iter().enumerate().skip(1) {
            if super::tautology::is_guarded_vacuous_quant_redundancy(ht, &inhabited_guards) {
                if !budget.prepay(1, &mut taut_credit) {
                    break;
                }
                skip_hyp[i] = true;
                continue;
            }
            let before = budget.remaining_work();
            let (is_taut, ops) = super::tautology::is_qf_euf_tautology_with_work(ht);
            if !budget.prepay(ops, &mut taut_credit) {
                break;
            }
            taut_work_cap = taut_work_cap.saturating_sub(before - budget.remaining_work());
            if is_taut {
                skip_hyp[i] = true;
            }
            if taut_work_cap == 0 || budget.remaining_work() == 0 {
                break;
            }
        }
        for (i, &pt) in eff_prems.iter().enumerate() {
            if skip_premise[i] {
                continue;
            }
            if taut_work_cap == 0 || budget.remaining_work() == 0 {
                break;
            }
            if super::tautology::is_guarded_vacuous_quant_redundancy(pt, &inhabited_guards) {
                if !budget.prepay(1, &mut taut_credit) {
                    break;
                }
                skip_premise[i] = true;
                continue;
            }
            let before = budget.remaining_work();
            let (is_taut, ops) = super::tautology::is_qf_euf_tautology_with_work(pt);
            if !budget.prepay(ops, &mut taut_credit) {
                break;
            }
            taut_work_cap = taut_work_cap.saturating_sub(before - budget.remaining_work());
            if is_taut {
                skip_premise[i] = true;
            }
        }
    }

    // Structural HO extensionality congruence & HO typing-guard axiom filter (0-TCB, zero
    // symbol-name matching):
    // - Unguarded pointwise congruence (or guarded congruence whose head `H` never occurs with
    //   >= 2 distinct/dynamic function args outside congruence axioms) => drop outright!
    // - Surviving congruence axioms whose head `H` IS used with >= 2 distinct/dynamic args =>
    //   tag `InputSource` in `table` for on-demand quarantine in `GuardedCongTable`.
    // - HO typing-guard axioms `∀v̄. (... ∀x̄. G'(F_i @ x̄) ...) ⇒ G_out(H(v̄))`:
    //   drop if `H` never occurs in the remaining problem; otherwise tag for on-demand
    //   quarantine in `GuardedHoTypeTable` (preventing eager Skolem-guard explosion!).
    let mut dropped_unguarded_arrows: HashSet<CoreType> = HashSet::new();
    let mut dropped_cong_incomplete = false;
    {
        let mut cong_hyps: Vec<(usize, super::tautology::HoCongAxiom<G>)> = Vec::new();
        let mut cong_prems: Vec<(usize, super::tautology::HoCongAxiom<G>)> = Vec::new();
        let mut tguard_hyps: Vec<(usize, super::tautology::HoTypeGuardAxiom<G>)> = Vec::new();
        let mut tguard_prems: Vec<(usize, super::tautology::HoTypeGuardAxiom<G>)> = Vec::new();
        let mut target_arities: BTreeMap<G, usize> = BTreeMap::new();
        let mut is_cong_hyp = vec![false; n_hyps];
        let mut is_cong_prem = vec![false; n_prems];
        let mut is_tguard_hyp = vec![false; n_hyps];
        let mut is_tguard_prem = vec![false; n_prems];
        for (i, &ht) in eff_hyps.iter().enumerate().skip(1) {
            if skip_hyp[i] {
                continue;
            }
            if let Some(ax) = super::tautology::classify_ho_congruence_axiom(ht) {
                let e = target_arities.entry(ax.head.clone()).or_insert(0);
                *e = (*e).max(ax.arity);
                is_cong_hyp[i] = true;
                cong_hyps.push((i, ax));
            } else if let Some(tax) = super::tautology::classify_ho_type_guard_axiom(ht) {
                let e = target_arities.entry(tax.head.clone()).or_insert(0);
                *e = (*e).max(tax.arity);
                is_tguard_hyp[i] = true;
                tguard_hyps.push((i, tax));
            }
        }
        for (i, &pt) in eff_prems.iter().enumerate() {
            if skip_premise[i] {
                continue;
            }
            if let Some(ax) = super::tautology::classify_ho_congruence_axiom(pt) {
                let e = target_arities.entry(ax.head.clone()).or_insert(0);
                *e = (*e).max(ax.arity);
                is_cong_prem[i] = true;
                cong_prems.push((i, ax));
            } else if let Some(tax) = super::tautology::classify_ho_type_guard_axiom(pt) {
                let e = target_arities.entry(tax.head.clone()).or_insert(0);
                *e = (*e).max(tax.arity);
                is_tguard_prem[i] = true;
                tguard_prems.push((i, tax));
            }
        }
        if !cong_hyps.is_empty()
            || !cong_prems.is_empty()
            || !tguard_hyps.is_empty()
            || !tguard_prems.is_empty()
        {
            let mut usage: BTreeMap<G, super::tautology::HeadArgUsage<'_, G>> = BTreeMap::new();
            let mut ops = 0usize;
            let op_cap = (budget.remaining_work() / 16)
                .clamp(256, 1024)
                .saturating_mul(64);
            let non_cong_roots = eff_hyps
                .iter()
                .enumerate()
                .filter(|&(i, _)| !skip_hyp[i] && !is_cong_hyp[i] && !is_tguard_hyp[i])
                .map(|(_, &t)| t)
                .chain(
                    eff_prems
                        .iter()
                        .enumerate()
                        .filter(|&(i, _)| !skip_premise[i] && !is_cong_prem[i] && !is_tguard_prem[i])
                        .map(|(_, &t)| t),
                );
            let scan_ok = super::tautology::collect_head_arg_usage(
                non_cong_roots,
                &target_arities,
                &mut usage,
                &mut ops,
                op_cap,
            );
            let _ = budget.prepay(ops, &mut taut_credit);
            let mut handle_cong = |ax: super::tautology::HoCongAxiom<G>,
                                   src: InputSource,
                                   skip_slot: &mut bool| {
                let needs = !scan_ok
                    || usage
                        .get(&ax.head)
                        .is_some_and(|u| u.needs_cong_at(&ax.diff_positions));
                if !needs {
                    *skip_slot = true;
                    if usage.get(&ax.head).is_some_and(|u| u.seen_any) {
                        dropped_cong_incomplete = true;
                    }
                } else if !ax.guarded && ax.all_cod_set {
                    *skip_slot = true;
                    dropped_cong_incomplete = true;
                    // For curried multi-arg arrow types (`A → (B → Set)`), also record every
                    // intermediate arrow codomain so `drop_for_unguarded` stays conservative.
                    for mut ty in ax.arrow_tys {
                        while matches!(ty, CoreType::Arrow(_, _)) {
                            let next = match &ty {
                                CoreType::Arrow(_, cod) => cod.as_ref().clone(),
                                _ => break,
                            };
                            dropped_unguarded_arrows.insert(ty);
                            ty = next;
                        }
                    }
                } else {
                    table.mark_ho_cong_source(src);
                }
            };
            for (i, ax) in cong_hyps {
                handle_cong(ax, InputSource::Hyp(i), &mut skip_hyp[i]);
            }
            for (i, ax) in cong_prems {
                handle_cong(ax, InputSource::Premise(i), &mut skip_premise[i]);
            }
            let mut handle_tguard = |tax: super::tautology::HoTypeGuardAxiom<G>,
                                     src: InputSource,
                                     skip_slot: &mut bool| {
                let seen = !scan_ok || usage.get(&tax.head).is_some_and(|u| u.seen_any);
                if !seen {
                    *skip_slot = true;
                    dropped_cong_incomplete = true;
                } else {
                    table.mark_ho_type_guard_source(src);
                }
            };
            for (i, tax) in tguard_hyps {
                handle_tguard(tax, InputSource::Hyp(i), &mut skip_hyp[i]);
            }
            for (i, tax) in tguard_prems {
                handle_tguard(tax, InputSource::Premise(i), &mut skip_premise[i]);
            }
        }
    }

    let (hyp_trim, prem_trim, conj_trim, trimmed_defs) = if tier2 {
        trim_predicate_defs(&eff_hyps, &eff_prems, &mut skip_hyp, &mut skip_premise, budget)
    } else {
        (Vec::new(), Vec::new(), BTreeMap::new(), false)
    };
    let active_hyps_iter = eff_hyps
        .iter()
        .enumerate()
        .filter(|&(i, _)| !skip_hyp[i])
        .map(|(_, &t)| t);
    let active_premises_iter = eff_prems
        .iter()
        .enumerate()
        .filter(|&(i, _)| !skip_premise[i])
        .map(|(_, &t)| t);
    let mut arrow_usage = scan_arrow_usage(
        active_hyps_iter
            .clone()
            .map(|t| (false, t))
            .chain(active_premises_iter.clone().map(|t| (true, t))),
        ctx,
    );
    let has_dropped_unguarded_arrows = !dropped_unguarded_arrows.is_empty();
    for ty in dropped_unguarded_arrows {
        arrow_usage.quant_arrow_types.insert(ty);
    }
    let has_prop_quant = arrow_usage.has_bound_prop_arg_call
        || ctx
            .types()
            .iter()
            .any(|ty| *ty == CoreType::Prop || type_takes_prop_arg(ty))
        || crate::dag::any(
            active_hyps_iter.clone().chain(active_premises_iter.clone()),
            |t| match t {
                CanonicalTerm::Forall(ty, _)
                | CanonicalTerm::Exists(ty, _)
                | CanonicalTerm::Lam(ty, _) => {
                    *ty == CoreType::Prop || type_takes_prop_arg(ty)
                }
                CanonicalTerm::App(_, arg) => is_prop_valued_arg(arg.as_ref(), ctx),
                _ => false,
            },
        );
    let has_unapplied_and_applied = arrow_usage.has_bare_unapplied_and_applied
        || (tier2 && arrow_usage.has_partial_unapplied_and_applied);
    let has_non_set_ho = has_prop_quant
        || has_dropped_unguarded_arrows
        || arrow_usage.has_non_def_arrow_eq
        || ctx.types().iter().any(|ty| *ty != CoreType::Set)
        || crate::dag::any(
            active_hyps_iter.chain(active_premises_iter),
            |t| match t {
                CanonicalTerm::Forall(ty, _) | CanonicalTerm::Exists(ty, _) => *ty != CoreType::Set,
                CanonicalTerm::Eq(ty, _, _) if !tier2 => {
                    *ty != CoreType::Set && *ty != CoreType::Prop
                }
                _ => false,
            },
        )
        || has_unapplied_and_applied;
    // Reduced views keep applications opaque and omit optional extensionality
    // clauses. A refutation must still reconstruct in the original context.
    // Saturating a reduced view never settles the full problem.
    use crate::engines::SearchProfile;
    let opaque = matches!(budget.profile, SearchProfile::Opaque | SearchProfile::Ground);
    let compact = opaque
        || ((budget.is_compact() || budget.profile == SearchProfile::Leaf) && !has_prop_quant);
    let mut problem = Problem {
        set_quantifiers_only: budget.profile == SearchProfile::SetQuantifiers,
        ctx,
        table,
        tier2,
        has_prop_quant: has_prop_quant && !opaque,
        has_non_set_ho: has_non_set_ho && !compact,
        non_def_unapplied_arrow: arrow_usage.non_def_unapplied,
        used_arrow_globals: arrow_usage.used_arrow_globals,
        quant_arrow_types: arrow_usage.quant_arrow_types,
        types: BTreeMap::new(),
        analysis: Analysis::new(),
        conj_trim,
        cur_norm_target: None,
        out: Vec::new(),
        complete: !trimmed_defs && !dropped_cong_incomplete && !compact,
        work: Work::new(budget),
    };
    // Keep conjecture first. The second portfolio inserts closed theory
    // premises before local facts under binders, retaining original indices.
    let mark_all = tier2 && premises.len() >= 64 && ctx.hypotheses().len() <= 32;
    let depth = ctx.types().len();
    let theory_first = tier2 && depth != 0;
    problem.locals(
        &eff_hyps,
        &hyp_norm_ids,
        false,
        theory_first,
        mark_all,
        &skip_hyp,
        &hyp_trim,
    )?;
    for (i, &pt) in eff_prems.iter().enumerate() {
        if skip_premise[i] {
            continue;
        }
        // SolverPremise contains a FrozenCheckedCore. All its variables are
        // bound, so shifting it through the local context leaves it unchanged.
        let trim = prem_trim.get(i).copied().unwrap_or_default();
        problem.cur_norm_target = prem_norm_ids[i];
        let res = problem.formula(pt, InputSource::Premise(i), false, trim);
        problem.cur_norm_target = None;
        res?;
    }
    if theory_first {
        problem.locals(
            &eff_hyps,
            &hyp_norm_ids,
            true,
            theory_first,
            mark_all,
            &skip_hyp,
            &hyp_trim,
        )?;
    }
    let before = problem.out.len();
    problem.work.spend(premises.len().saturating_add(before))?;
    super::derived::emit_derived_binary_union_clauses(
        premises,
        depth,
        tier2,
        problem.table,
        &mut problem.out,
    );
    let mut prop_sort_opt = None;
    let mut prop_true_opt = None;
    if problem.has_prop_quant && !problem.out.is_empty() {
        let prop_sort = problem.table.intern_sort(&CoreType::Prop).unwrap_or(SORT_PROP);
        let prop_true = problem.table.intern_prop_true_pred();
        let top_sym = problem.table.intern_sorted(CanonicalTerm::Truth, 0, prop_sort);
        let bot_sym = problem.table.intern_sorted(CanonicalTerm::Falsum, 0, prop_sort);
        problem.table.enable_fool(prop_sort, top_sym, bot_sym, prop_true);
        prop_sort_opt = Some(prop_sort);
        prop_true_opt = Some(prop_true);
        let top_t = FoTerm::constant(top_sym);
        let bot_t = FoTerm::constant(bot_sym);
        let fool_meta = |kind: FoolAxiomKind| InputClauseMeta {
            source: InputSource::FoolAxiom(kind),
            root_source: InputSource::FoolAxiom(kind),
            step: Arc::new(CnfStep::Leaf),
            is_conjecture: false,
        };
        problem.out.push(RawInputClause {
            lits: vec![FoLit {
                positive: true,
                atom: FoAtom::pred(prop_true, [top_t.clone()]),
            }],
            meta: fool_meta(FoolAxiomKind::TruthIsTrue),
        });
        problem.out.push(RawInputClause {
            lits: vec![FoLit {
                positive: false,
                atom: FoAtom::pred(prop_true, [bot_t.clone()]),
            }],
            meta: fool_meta(FoolAxiomKind::FalsumIsFalse),
        });
        problem.out.push(RawInputClause {
            lits: vec![FoLit {
                positive: false,
                atom: FoAtom::Eq(top_t, bot_t),
            }],
            meta: fool_meta(FoolAxiomKind::TruthNeqFalsum),
        });
    }

    // Demand-driven lazy `HoApp(dom, cod)` interning across curried arrow layers of arrow-sorted
    // equalities `s =_{A→(B→C)} t`: build `active_arrows` once per round (cached + work-billed),
    // stopping as soon as an outer arrow layer is opaque (never applied or abstracted).
    let intern_curried_ho_apps = |ctx: &ProofContext<G>,
                                  table: &mut SymTable<G>,
                                  types: &mut TypeCache<G>,
                                  out: &[RawInputClause],
                                  scan_original_args: bool,
                                  quant_arrow_types: &HashSet<CoreType>,
                                  complete: &mut bool,
                                  work: &mut Work<'_>|
     -> Result<(), IncompleteReason> {
        let scan_args = scan_original_args || !quant_arrow_types.is_empty();
        let mut arrow_eq_sorts: Vec<u16> = Vec::new();
        for cl in out {
            // Do not let pure η-contraction aliases (`T_eta(ȳ) = f`, emitted for e.g.
            // `flx_sep(A, λx. P(x))`) spuriously intern `HoApp` when no `HoApp` exists;
            // keep β-bridge aliases (`HoApp(T_lam, x) = rhs`) so nested curried λs unwind.
            if matches!(cl.meta.source, InputSource::AliasDef)
                && !cl.lits.iter().any(|l| {
                    matches!(
                        &l.atom,
                        FoAtom::Eq(FoTerm::App(s, _), _)
                            if matches!(table.kind(*s), super::super::term::SymKind::HoApp)
                    )
                })
            {
                continue;
            }
            for lit in &cl.lits {
                match &lit.atom {
                    FoAtom::Eq(l, r) => {
                        let s = table.term_sort(l);
                        if matches!(table.sort_type(s), CoreType::Arrow(..))
                            && !arrow_eq_sorts.contains(&s)
                        {
                            arrow_eq_sorts.push(s);
                        }
                        if scan_args {
                            collect_arrow_sorts_in_term(
                                l,
                                table,
                                scan_original_args,
                                quant_arrow_types,
                                &mut arrow_eq_sorts,
                            );
                            collect_arrow_sorts_in_term(
                                r,
                                table,
                                scan_original_args,
                                quant_arrow_types,
                                &mut arrow_eq_sorts,
                            );
                        }
                    }
                    FoAtom::Pred(pred, args) if scan_args => {
                        let is_ho_app = matches!(
                            table.kind(*pred),
                            super::super::term::SymKind::HoApp
                                | super::super::term::SymKind::PropTrue
                        );
                        for (i, a) in args.iter().enumerate() {
                            if !(is_ho_app && i == 0) {
                                let eligible = match a {
                                    FoTerm::App(asym, _) => match table.kind(*asym) {
                                        super::super::term::SymKind::Original(_) => {
                                            scan_original_args
                                        }
                                        super::super::term::SymKind::TypedTemplate { .. } => {
                                            let s = table.term_sort(a);
                                            quant_arrow_types.contains(table.sort_type(s))
                                        }
                                        _ => false,
                                    },
                                    _ => false,
                                };
                                if eligible {
                                    let s = table.term_sort(a);
                                    if matches!(table.sort_type(s), CoreType::Arrow(..))
                                        && !arrow_eq_sorts.contains(&s)
                                    {
                                        arrow_eq_sorts.push(s);
                                    }
                                }
                            }
                            collect_arrow_sorts_in_term(
                                a,
                                table,
                                scan_original_args,
                                quant_arrow_types,
                                &mut arrow_eq_sorts,
                            );
                        }
                    }
                    FoAtom::Pred(..) => {}
                }
            }
        }
        if arrow_eq_sorts.is_empty() {
            return Ok(());
        }
        work.spend(table.len().max(1))?;
        let active_arrows = table.collect_active_arrows(ctx, types);
        for s in arrow_eq_sorts {
            let mut cur_ty = table.sort_type(s).clone();
            let mut depth = 0usize;
            while let CoreType::Arrow(ref dom, ref cod) = cur_ty {
                if depth >= 10 {
                    *complete = false;
                    break;
                }
                depth += 1;
                if active_arrows.contains(&cur_ty) {
                    if let (Some(ds), Some(cs)) = (table.intern_sort(dom), table.intern_sort(cod)) {
                        table.intern_ho_app(ds, cs);
                    } else {
                        *complete = false;
                        break;
                    }
                } else {
                    break;
                }
                let next_ty = cod.as_ref().clone();
                cur_ty = next_ty;
            }
        }
        Ok(())
    };
    if problem.has_non_set_ho && !problem.out.is_empty() {
        intern_curried_ho_apps(
            problem.ctx,
            problem.table,
            &mut problem.types,
            &problem.out,
            has_unapplied_and_applied,
            &problem.quant_arrow_types,
            &mut problem.complete,
            &mut problem.work,
        )?;
    }

    // Bounded fixpoint worklist emitting:
    // 1. Bidirectional FOOL definitional clauses (`PropTrue(T(x̄)) ⇔ Φ(x̄)`) for compound
    //    Boolean formulas lowered into term position (including nested compounds!), AND
    // 2. Native βη-contraction/reduction bridges for λ-`TypedTemplate`s (`T_eta(f) = f`,
    //    `HoApp(T_lam(ȳ), x) = E(ȳ, x)`, and `Prop`-valued `HoApp(T_lam(ȳ), x) ⇔ Φ(ȳ, x)`).
    if !problem.out.is_empty() && (problem.has_prop_quant || problem.has_non_set_ho) {
        let mut defined_prop_templates: HashSet<SymId> = HashSet::new();
        let mut eta_emitted: HashSet<SymId> = HashSet::new();
        let mut beta_emitted: HashSet<SymId> = HashSet::new();
        let mut total_templates = 0usize;
        const MAX_TEMPLATES: usize = 64;

        for round in 0..8 {
            let mut progress = false;
            if let (Some(prop_sort), Some(prop_true)) = (prop_sort_opt, prop_true_opt) {
                let prop_templates = problem.table.prop_compound_templates(prop_sort);
                for (sym, param_sorts, proto) in prop_templates {
                    if !defined_prop_templates.insert(sym) {
                        continue;
                    }
                    if total_templates >= MAX_TEMPLATES {
                        problem.complete = false;
                        break;
                    }
                    problem.work.check()?;
                    let k = param_sorts.len();
                    let param_terms: Vec<CanonicalTerm<G>> =
                        (0..k).map(|i| CanonicalTerm::Bound(k - 1 - i)).collect();
                    let phi = proto.instantiate(&param_terms, k, 0);
                    if problem.analysis.inspect(&phi, &mut problem.work).is_none() {
                        problem.complete = false;
                        break;
                    }
                    let params: Vec<FoTerm> = param_sorts
                        .iter()
                        .enumerate()
                        .map(|(i, &s)| FoTerm::Var(VarId::new(i as u32, s)))
                        .collect();
                    let def_atom = FoAtom::pred(prop_true, [FoTerm::app(sym, params.clone())]);
                    let mut emitted_any = false;
                    for positive in [true, false] {
                        let mut def_env: Vec<Option<FoTerm>> =
                            params.iter().cloned().map(Some).collect();
                        let mut next = k as u32;
                        let mut extra_defs = Vec::new();
                        let rows = {
                            let mut cx = ClausifyCtx {
                                ref_ctx: problem.ctx,
                                sym_table: problem.table,
                                type_cache: &mut problem.types,
                                extra_defs: &mut extra_defs,
                                tseitin_emitted: BTreeMap::new(),
                                root_source: InputSource::TseitinPos(sym),
                                is_conjecture: false,
                                tier2: problem.tier2,
                                has_prop_quant: problem.has_prop_quant,
                                has_non_set_ho: problem.has_non_set_ho,
                                work: &mut problem.work,
                                analysis: &problem.analysis,
                            };
                            cx.clausify_signed(&phi, positive, &mut def_env, &mut next)
                        };
                        problem.work.check()?;
                        if let Some(rows) = rows {
                            let head = FoLit {
                                positive: !positive,
                                atom: def_atom.clone(),
                            };
                            let src = if positive {
                                InputSource::TseitinPos(sym)
                            } else {
                                InputSource::TseitinNeg(sym)
                            };
                            for (mut lits, step) in rows {
                                lits.insert(0, head.clone());
                                problem.out.push(RawInputClause {
                                    lits,
                                    meta: InputClauseMeta {
                                        source: src,
                                        root_source: InputSource::TseitinPos(sym),
                                        step,
                                        is_conjecture: false,
                                    },
                                });
                            }
                            problem.out.extend(extra_defs);
                            emitted_any = true;
                        } else {
                            problem.complete = false;
                        }
                    }
                    if emitted_any {
                        total_templates += 1;
                        progress = true;
                    }
                }
            }

            if problem.has_non_set_ho {
                if round > 0 {
                    intern_curried_ho_apps(
                        problem.ctx,
                        problem.table,
                        &mut problem.types,
                        &problem.out,
                        has_unapplied_and_applied,
                        &problem.quant_arrow_types,
                        &mut problem.complete,
                        &mut problem.work,
                    )?;
                }
                let lam_templates = problem.table.lam_templates();
                for (sym, ret_sort, param_sorts, _dom_ty, body_proto) in lam_templates {
                    if beta_emitted.contains(&sym) {
                        continue;
                    }
                    if total_templates >= MAX_TEMPLATES {
                        problem.complete = false;
                        break;
                    }
                    problem.work.check()?;
                    let CoreType::Arrow(ref dom, ref cod) =
                        problem.table.sort_type(ret_sort).clone()
                    else {
                        beta_emitted.insert(sym);
                        continue;
                    };
                    let k = param_sorts.len();
                    let y_vars: Vec<FoTerm> = param_sorts
                        .iter()
                        .enumerate()
                        .map(|(i, &s)| FoTerm::Var(VarId::new(i as u32, s)))
                        .collect();

                    // 1. Native η-contraction bridge (`T_eta(ȳ) = F(ȳ)` for `λx. F(ȳ) @ x`):
                    // Only skip the β-bridge when `rhs_fo` is a bare `Var` (strictly oriented
                    // `T_eta(f) → f` under every KBO/LPO precedence!).
                    if eta_emitted.insert(sym) {
                        if let ProtoTerm::App(fun_proto, arg_proto) = &body_proto {
                            if matches!(arg_proto.as_ref(), ProtoTerm::LocalBound(0))
                                && !fun_proto.uses_local_bound(0)
                            {
                                let param_terms: Vec<CanonicalTerm<G>> =
                                    (0..k).map(|i| CanonicalTerm::Bound(k - 1 - i)).collect();
                                let fun_term = fun_proto.instantiate(&param_terms, k, 0);
                                let env_k: Vec<Option<FoTerm>> =
                                    y_vars.iter().cloned().map(Some).collect();
                                let arrow_ty = CoreType::Arrow(dom.clone(), cod.clone());
                                if let Some(rhs_fo) = lower_typed_term(
                                    problem.ctx,
                                    &fun_term,
                                    &arrow_ty,
                                    &env_k,
                                    problem.table,
                                    &mut problem.types,
                                    true,
                                ) {
                                    let lhs_fo = FoTerm::app(sym, y_vars.clone());
                                    if rhs_fo != lhs_fo && !term_contains_sym(&rhs_fo, sym) {
                                        let strictly_smaller_var = matches!(rhs_fo, FoTerm::Var(_));
                                        problem.out.push(RawInputClause {
                                            lits: vec![FoLit {
                                                positive: true,
                                                atom: FoAtom::Eq(lhs_fo, rhs_fo),
                                            }],
                                            meta: InputClauseMeta {
                                                source: InputSource::AliasDef,
                                                root_source: InputSource::AliasDef,
                                                step: Arc::new(CnfStep::Leaf),
                                                is_conjecture: false,
                                            },
                                        });
                                        total_templates += 1;
                                        progress = true;
                                        if strictly_smaller_var {
                                            beta_emitted.insert(sym);
                                            continue;
                                        }
                                    }
                                }
                            }
                        }
                    }

                    // 2. Native β-reduction bridge (`HoApp(T_lam(ȳ), x) = / ⇔ body(ȳ, x)`),
                    // emitted whenever `HoApp(dom, cod)` is actually used in the problem!
                    // Do NOT mark `beta_emitted` if `HoApp(dom, cod)` isn't interned yet so a
                    // later round can revisit this template once an arrow equality interns it.
                    let Some(dom_sort) = problem.table.has_sort(&dom) else {
                        continue;
                    };
                    let Some(cod_sort) = problem.table.has_sort(&cod) else {
                        continue;
                    };
                    let Some(ho_sym) = problem.table.lookup_ho_app(dom_sort, cod_sort) else {
                        continue;
                    };
                    beta_emitted.insert(sym);
                    let x_var = FoTerm::Var(VarId::new(k as u32, dom_sort));
                    let param_terms: Vec<CanonicalTerm<G>> =
                        (0..k).map(|i| CanonicalTerm::Bound(k - i)).collect();
                    let body_term = body_proto.instantiate(&param_terms, k + 1, 0);
                    let mut env_k1: Vec<Option<FoTerm>> =
                        y_vars.iter().cloned().map(Some).collect();
                    env_k1.push(Some(x_var.clone()));
                    let lam_app_args = vec![FoTerm::app(sym, y_vars), x_var];

                    if **cod == CoreType::Prop {
                        if problem
                            .analysis
                            .inspect(&body_term, &mut problem.work)
                            .is_none()
                        {
                            problem.complete = false;
                            continue;
                        }
                        let head_atom = if let Some(prop_true) = prop_true_opt {
                            FoAtom::pred(prop_true, [FoTerm::app(ho_sym, lam_app_args)])
                        } else {
                            FoAtom::pred(ho_sym, lam_app_args)
                        };
                        let mut emitted_any = false;
                        for positive in [true, false] {
                            let mut def_env = env_k1.clone();
                            let mut next = (k + 1) as u32;
                            let mut extra_defs = Vec::new();
                            let rows = {
                                let mut cx = ClausifyCtx {
                                    ref_ctx: problem.ctx,
                                    sym_table: problem.table,
                                    type_cache: &mut problem.types,
                                    extra_defs: &mut extra_defs,
                                    tseitin_emitted: BTreeMap::new(),
                                    root_source: InputSource::BetaBridgePos(sym),
                                    is_conjecture: false,
                                    tier2: problem.tier2,
                                    has_prop_quant: problem.has_prop_quant,
                                    has_non_set_ho: problem.has_non_set_ho,
                                    work: &mut problem.work,
                                    analysis: &problem.analysis,
                                };
                                cx.clausify_signed(&body_term, positive, &mut def_env, &mut next)
                            };
                            problem.work.check()?;
                            if let Some(rows) = rows {
                                let head = FoLit {
                                    positive: !positive,
                                    atom: head_atom.clone(),
                                };
                                let src = if positive {
                                    InputSource::BetaBridgePos(sym)
                                } else {
                                    InputSource::BetaBridgeNeg(sym)
                                };
                                for (mut lits, step) in rows {
                                    lits.insert(0, head.clone());
                                    problem.out.push(RawInputClause {
                                        lits,
                                        meta: InputClauseMeta {
                                            source: src,
                                            root_source: InputSource::BetaBridgePos(sym),
                                            step,
                                            is_conjecture: false,
                                        },
                                    });
                                }
                                problem.out.extend(extra_defs);
                                emitted_any = true;
                            } else {
                                problem.complete = false;
                            }
                        }
                        if emitted_any {
                            total_templates += 1;
                            progress = true;
                        }
                    } else if let Some(rhs_fo) = lower_typed_term(
                        problem.ctx,
                        &body_term,
                        &cod,
                        &env_k1,
                        problem.table,
                        &mut problem.types,
                        true,
                    ) {
                        let lhs_fo = FoTerm::app(ho_sym, lam_app_args);
                        if rhs_fo != lhs_fo && !term_contains_sym(&rhs_fo, sym) {
                            problem.out.push(RawInputClause {
                                lits: vec![FoLit {
                                    positive: true,
                                    atom: FoAtom::Eq(lhs_fo, rhs_fo),
                                }],
                                meta: InputClauseMeta {
                                    source: InputSource::AliasDef,
                                    root_source: InputSource::AliasDef,
                                    step: Arc::new(CnfStep::Leaf),
                                    is_conjecture: false,
                                },
                            });
                            total_templates += 1;
                            progress = true;
                        }
                    } else {
                        problem.complete = false;
                    }
                }
            }
            if !progress {
                break;
            }
            if round == 7 {
                problem.complete = false;
            }
        }
        if problem.has_non_set_ho {
            for (sym, _, _, _, _) in problem.table.lam_templates() {
                if !beta_emitted.contains(&sym) {
                    problem.complete = false;
                    break;
                }
            }
        }
    }

    if problem.table.has_ho_app() {
        let mut conj_syms: HashSet<SymId> = HashSet::new();
        fn collect_t_syms(t: &FoTerm, out: &mut HashSet<SymId>) {
            if let FoTerm::App(s, args) = t {
                out.insert(*s);
                for a in args {
                    collect_t_syms(a, out);
                }
            }
        }
        for cl in &problem.out {
            if cl.meta.is_conjecture {
                for lit in &cl.lits {
                    match &lit.atom {
                        FoAtom::Pred(p, args) => {
                            conj_syms.insert(*p);
                            for a in args {
                                collect_t_syms(a, &mut conj_syms);
                            }
                        }
                        FoAtom::Eq(l, r) => {
                            collect_t_syms(l, &mut conj_syms);
                            collect_t_syms(r, &mut conj_syms);
                        }
                    }
                }
            }
        }
        let allow_binary_applied_only = problem.tier2 && (n_hyps + n_prems) <= 64;
        let bridges = problem.table.ho_app_bridges(
            problem.ctx,
            problem.has_prop_quant,
            &problem.quant_arrow_types,
            &conj_syms,
            allow_binary_applied_only,
        );
        for (ho_sym, head_k, head_k1, prefix_sorts, dom_sort, kind) in bridges {
            let mut prefix_vars = Vec::with_capacity(prefix_sorts.len());
            for (i, &ps) in prefix_sorts.iter().enumerate() {
                prefix_vars.push(FoTerm::Var(VarId::new(i as u32, ps)));
            }
            let x = FoTerm::Var(VarId::new(prefix_sorts.len() as u32, dom_sort));
            let ho_args = vec![FoTerm::app(head_k, prefix_vars.clone()), x.clone()];
            let mut app_next_args = prefix_vars;
            app_next_args.push(x);
            let meta = InputClauseMeta {
                source: InputSource::AliasDef,
                root_source: InputSource::AliasDef,
                step: Arc::new(CnfStep::Leaf),
                is_conjecture: false,
            };
            match kind {
                super::super::term::HoBridgeKind::Pred => {
                    let ho_atom = FoAtom::pred(ho_sym, ho_args);
                    let app1_atom = FoAtom::pred(head_k1, app_next_args);
                    problem.out.push(RawInputClause {
                        lits: vec![
                            FoLit { positive: false, atom: ho_atom.clone() },
                            FoLit { positive: true, atom: app1_atom.clone() },
                        ],
                        meta: meta.clone(),
                    });
                    problem.out.push(RawInputClause {
                        lits: vec![
                            FoLit { positive: false, atom: app1_atom },
                            FoLit { positive: true, atom: ho_atom },
                        ],
                        meta,
                    });
                }
                super::super::term::HoBridgeKind::FoolPred => {
                    if let Some(prop_true) = prop_true_opt {
                        let ho_atom = FoAtom::pred(prop_true, [FoTerm::app(ho_sym, ho_args)]);
                        let app1_atom = FoAtom::pred(head_k1, app_next_args);
                        problem.out.push(RawInputClause {
                            lits: vec![
                                FoLit { positive: false, atom: ho_atom.clone() },
                                FoLit { positive: true, atom: app1_atom.clone() },
                            ],
                            meta: meta.clone(),
                        });
                        problem.out.push(RawInputClause {
                            lits: vec![
                                FoLit { positive: false, atom: app1_atom },
                                FoLit { positive: true, atom: ho_atom },
                            ],
                            meta,
                        });
                    }
                }
                super::super::term::HoBridgeKind::Eq => {
                    problem.out.push(RawInputClause {
                        lits: vec![FoLit {
                            positive: true,
                            atom: FoAtom::Eq(
                                FoTerm::app(ho_sym, ho_args),
                                FoTerm::app(head_k1, app_next_args),
                            ),
                        }],
                        meta,
                    });
                }
            }
        }
    }
    if let (Some(prop_sort), Some(prop_true)) = (prop_sort_opt, prop_true_opt) {
        let meta = InputClauseMeta {
            source: InputSource::AliasDef,
            root_source: InputSource::AliasDef,
            step: Arc::new(CnfStep::Leaf),
            is_conjecture: false,
        };
        for (term_sym, pred_sym, arg_sorts) in
            problem.table.fool_pred_term_bridges(problem.ctx, prop_sort)
        {
            let vars: Vec<FoTerm> = arg_sorts
                .iter()
                .enumerate()
                .map(|(i, &s)| FoTerm::Var(VarId::new(i as u32, s)))
                .collect();
            let prop_atom = FoAtom::pred(prop_true, [FoTerm::app(term_sym, vars.clone())]);
            let pred_atom = FoAtom::pred(pred_sym, vars);
            problem.out.push(RawInputClause {
                lits: vec![
                    FoLit {
                        positive: false,
                        atom: prop_atom.clone(),
                    },
                    FoLit {
                        positive: true,
                        atom: pred_atom.clone(),
                    },
                ],
                meta: meta.clone(),
            });
            problem.out.push(RawInputClause {
                lits: vec![
                    FoLit {
                        positive: false,
                        atom: pred_atom,
                    },
                    FoLit {
                        positive: true,
                        atom: prop_atom,
                    },
                ],
                meta: meta.clone(),
            });
        }
    }
    if !problem.out.is_empty() && (problem.has_prop_quant || problem.table.has_ho_app()) {
        problem.table.populate_ho_templates();
    }
    problem.work.retain(before, problem.out.len() - before)?;
    // Pure contradiction / CNF problems (where `goal == Falsum` and `ctx.hypotheses()`
    // is empty) produce no `is_conjecture` clauses from `Hyp(0)`. Since every unsatisfiable
    // clause set contains at least one all-negative clause, seed SInE, goal distance, and
    // Set-of-Support from all-negative input clauses when they form a genuine denial subset.
    if !problem.out.iter().any(|c| c.meta.is_conjecture) {
        let is_denial = |c: &RawInputClause| {
            !matches!(c.meta.root_source, InputSource::FoolAxiom(_))
                && !c.lits.is_empty()
                && c.lits.iter().all(|l| !l.positive)
        };
        let is_ground_denial = |c: &RawInputClause| {
            is_denial(c) && c.lits.iter().all(|l| l.atom.is_ground())
        };
        let neg_count = problem.out.iter().filter(|c| is_denial(c)).count();
        let ground_neg_count = problem.out.iter().filter(|c| is_ground_denial(c)).count();
        // On larger pure-CNF clause sets that mix ground negated conjectures with universal
        // negative axioms (e.g. `~member(X, empty)`), prefer the ground denial clauses as
        // conjecture seeds so SInE and goal-distance stay focused on the actual conjecture;
        // unfiltered/non-SoS portfolio passes remain complete if a contradiction needs universal denials.
        let use_ground_only =
            problem.out.len() >= 32 && ground_neg_count > 0 && ground_neg_count < neg_count;
        let sel_count = if use_ground_only {
            ground_neg_count
        } else {
            neg_count
        };
        if sel_count > 0 && (sel_count <= 32 || sel_count * 10 <= problem.out.len()) {
            for c in &mut problem.out {
                if if use_ground_only {
                    is_ground_denial(c)
                } else {
                    is_denial(c)
                } {
                    c.meta.is_conjecture = true;
                }
            }
        }
    }
    Ok((problem.out, problem.complete))
}

fn wrap_outer_foralls(outer_vars: &[VarId], mut step: Arc<CnfStep>) -> Arc<CnfStep> {
    for &var in outer_vars.iter().rev() {
        step = Arc::new(CnfStep::ForallRefute { var, inner: step });
    }
    step
}
