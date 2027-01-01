//! Unified pure-data preorder AST serialization and type-checked decoding for
//! [`crate::guidance::Advisor::synthesize`].
//!
//! Security and 0-TCB invariants:
//! - Outbound [`SynthesisRequest`] contains only anonymous 1-based problem-local symbol IDs,
//!   preorder `CoreType` tokens, and preorder `AstToken` streams — never raw global names,
//!   term handles, kernel contexts, or mutable references.
//! - Inbound [`AstProgram`] candidates are decoded iteratively with strict token/depth limits
//!   and validated through `ProofContext::scoped_term` against `target_type`. Any malformed,
//!   truncated, out-of-range, ill-typed, or panicking candidate is silently discarded and
//!   never triggers `RejectionReason`.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use felix_core::{CanonicalTerm, CoreIntrinsicTag, CoreType, OpaqueInt, ScopedCheckedCore};
use felix_kernel::ProofContext;

use crate::relevance::symbols::SymbolGraph;
use crate::SolverPremise;

/// Maximum preorder tokens encoded for the goal formula in [`SynthesisRequest`].
pub const MAX_SYNTH_GOAL_TOKENS: usize = 512;
/// Maximum local hypotheses encoded in [`SynthesisRequest`].
pub const MAX_SYNTH_HYPS: usize = 32;
/// Maximum preorder tokens encoded per local hypothesis.
pub const MAX_SYNTH_HYP_TOKENS: usize = 256;
/// Maximum visible (or SInE-prefiltered) premises encoded in [`SynthesisRequest`].
pub const MAX_SYNTH_PREMISES: usize = 64;
/// Maximum preorder tokens encoded per premise.
pub const MAX_SYNTH_PREM_TOKENS: usize = 256;
/// Maximum distinct problem-local anonymous symbols in [`SynthesisRequest::symbols`].
pub const MAX_SYNTH_SYMBOLS: usize = 256;
/// Maximum preorder tokens allowed for any encoded or decoded `CoreType`.
pub const MAX_SYNTH_TYPE_TOKENS: usize = 64;
/// Maximum candidate programs inspected from one [`crate::guidance::Advisor::synthesize`] reply.
pub const MAX_SYNTH_CANDIDATES: usize = 16;
/// Maximum tokens allowed in a single decoded [`AstProgram`].
pub const MAX_DECODE_TOKENS: usize = 512;
/// Maximum AST nesting depth allowed in a single decoded [`AstProgram`].
pub const MAX_DECODE_DEPTH: usize = 64;

const MAX_SINE_SCAN_STEPS: usize = 8_192;
const MAX_DECODE_TYPE_DEPTH: usize = 32;

/// Which generative AST sub-task is requesting candidates from [`crate::guidance::Advisor::synthesize`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SynthesisTask {
    /// Existential witness term `w : target_type` for `∃x:target_type. body`.
    Witness,
    /// Higher-order induction / comprehension predicate `P : target_type` (e.g. `$i > $o`).
    InductionPred,
    /// Intermediate cut lemma `L : Prop` proved via `ctx ⊢ L` and `ctx, L ⊢ goal`.
    CutLemma,
}

/// Preorder token grammar for monomorphic `CoreType`:
/// `Prop` (0-ary), `Set` (0-ary), `Arrow` (2-ary: `Arrow, dom..., cod...`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TypeToken {
    Prop,
    Set,
    Arrow,
}

/// Preorder AST token grammar for `CanonicalTerm` (pure data, zero global names or handles).
///
/// Nodes carrying a `CoreType` payload (`LogicalSelect`, `Lam`, `Eq`, `Forall`, `Exists`) are
/// followed immediately by that type's preorder [`AstToken::Type`] sequence, then their term
/// children in left-to-right order:
/// - 0-ary leaves: `Bound(i)`, `Symbol(id)`, `Intrinsic(code)`, `OpaqueInt(v)`, `Falsum`, `Truth`
/// - `LogicalSelect`: `<type>`
/// - `Not`: `<term>`
/// - `App`, `And`, `Or`, `Imp`: `<term> <term>`
/// - `Lam`, `Forall`, `Exists`: `<type> <term>`
/// - `Eq`: `<type> <term> <term>`
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AstToken {
    /// Nearest-first de Bruijn index (`0` = innermost binder; `>= depth` = ambient binder).
    Bound(u32),
    /// Deterministic problem-local 1-based anonymous symbol ID indexing [`SynthesisRequest::symbols`].
    Symbol(u32),
    /// Built-in set-forming intrinsic (`CoreIntrinsicTag::code()`).
    Intrinsic(u8),
    /// Signed opaque integer literal (`OpaqueInt`).
    OpaqueInt(i128),
    LogicalSelect,
    App,
    Lam,
    Falsum,
    Truth,
    Not,
    And,
    Or,
    Imp,
    Eq,
    Forall,
    Exists,
    /// Type payload token inside `LogicalSelect`, `Lam`, `Eq`, `Forall`, or `Exists`.
    Type(TypeToken),
}

/// One entry in the problem-local 1-based anonymous symbol table (`symbols[id - 1].id == id`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SymbolInfo {
    /// 1-based anonymous symbol ID assigned deterministically by first preorder appearance.
    pub id: u32,
    /// Preorder `CoreType` encoding of this symbol's type.
    pub core_type: Vec<TypeToken>,
}

/// One generative AST candidate emitted by [`crate::guidance::Advisor::synthesize`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AstProgram {
    pub tokens: Vec<AstToken>,
}

/// Fully anonymous generative AST synthesis request passed to [`crate::guidance::Advisor::synthesize`].
#[derive(Debug)]
pub struct SynthesisRequest<'a> {
    pub task: SynthesisTask,
    /// Active solver tier (`1`, `2`, or `3`).
    pub tier: u8,
    /// Expected `CoreType` of every returned candidate in preorder [`TypeToken`] encoding.
    pub target_type: &'a [TypeToken],
    /// Nearest-first ambient binder types in the current `ProofContext` (`Bound(i)` at depth `0`
    /// has type `ctx_binders[i]`).
    pub ctx_binders: &'a [Vec<TypeToken>],
    /// Deterministic 1-based anonymous symbol table (`symbols[id - 1].id == id`).
    pub symbols: &'a [SymbolInfo],
    /// Compact preorder AST token sequence for the current goal.
    pub goal: &'a [AstToken],
    pub goal_truncated: bool,
    /// Compact preorder AST token sequences for local context hypotheses (nearest-first).
    pub hypotheses: &'a [Vec<AstToken>],
    pub hypotheses_truncated: bool,
    /// Compact preorder AST token sequences for visible (or SInE-prefiltered) premises.
    pub premises: &'a [Vec<AstToken>],
    pub premises_truncated: bool,
    /// Total premise count in the full problem before truncation or SInE coarse selection.
    pub total_premises: usize,
}

/// Iteratively encode `ty` into preorder [`TypeToken`]s, returning `None` if it exceeds
/// `max_tokens`.
pub(crate) fn encode_core_type(ty: &CoreType, max_tokens: usize) -> Option<Vec<TypeToken>> {
    let mut out = Vec::new();
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        if out.len() >= max_tokens {
            return None;
        }
        match cur {
            CoreType::Prop => out.push(TypeToken::Prop),
            CoreType::Set => out.push(TypeToken::Set),
            CoreType::Arrow(dom, cod) => {
                out.push(TypeToken::Arrow);
                stack.push(cod.as_ref());
                stack.push(dom.as_ref());
            }
        }
    }
    Some(out)
}

fn push_type_as_ast_tokens(ty: &CoreType, out: &mut Vec<AstToken>, max_tokens: usize) -> bool {
    let mut stack = vec![ty];
    let mut emitted = 0usize;
    while let Some(cur) = stack.pop() {
        if out.len() >= max_tokens || emitted >= MAX_SYNTH_TYPE_TOKENS {
            return false;
        }
        emitted += 1;
        match cur {
            CoreType::Prop => out.push(AstToken::Type(TypeToken::Prop)),
            CoreType::Set => out.push(AstToken::Type(TypeToken::Set)),
            CoreType::Arrow(dom, cod) => {
                out.push(AstToken::Type(TypeToken::Arrow));
                stack.push(cod.as_ref());
                stack.push(dom.as_ref());
            }
        }
    }
    true
}

struct SymbolEncoder<'a, G> {
    ctx: &'a ProofContext<G>,
    global_to_id: BTreeMap<G, u32>,
    id_to_global: Vec<G>,
    symbols: Vec<SymbolInfo>,
}

impl<'a, G: Clone + Ord> SymbolEncoder<'a, G> {
    fn new(ctx: &'a ProofContext<G>) -> Self {
        Self {
            ctx,
            global_to_id: BTreeMap::new(),
            id_to_global: Vec::new(),
            symbols: Vec::new(),
        }
    }

    fn intern(&mut self, global: &G) -> Option<u32> {
        if let Some(&id) = self.global_to_id.get(global) {
            return Some(id);
        }
        if self.id_to_global.len() >= MAX_SYNTH_SYMBOLS {
            return None;
        }
        let ty = self.ctx.global_typing().lookup(global)?;
        let core_type = encode_core_type(&ty, MAX_SYNTH_TYPE_TOKENS)?;
        let id = u32::try_from(self.id_to_global.len() + 1).ok()?;
        self.global_to_id.insert(global.clone(), id);
        self.id_to_global.push(global.clone());
        self.symbols.push(SymbolInfo { id, core_type });
        Some(id)
    }

    fn encode_term(&mut self, root: &CanonicalTerm<G>, max_tokens: usize) -> (Vec<AstToken>, bool) {
        let mut out = Vec::new();
        let mut stack = vec![root];
        let mut truncated = false;
        while let Some(node) = stack.pop() {
            if out.len() >= max_tokens {
                truncated = true;
                break;
            }
            match node {
                CanonicalTerm::Bound(i) => {
                    let Ok(idx) = u32::try_from(*i) else {
                        truncated = true;
                        break;
                    };
                    out.push(AstToken::Bound(idx));
                }
                CanonicalTerm::Global(g) => {
                    let Some(id) = self.intern(g) else {
                        truncated = true;
                        break;
                    };
                    out.push(AstToken::Symbol(id));
                }
                CanonicalTerm::Intrinsic(tag) => out.push(AstToken::Intrinsic(tag.code())),
                CanonicalTerm::OpaqueInteger(v) => out.push(AstToken::OpaqueInt(v.0)),
                CanonicalTerm::LogicalSelect(ty) => {
                    out.push(AstToken::LogicalSelect);
                    if !push_type_as_ast_tokens(ty, &mut out, max_tokens) {
                        truncated = true;
                        break;
                    }
                }
                CanonicalTerm::Falsum => out.push(AstToken::Falsum),
                CanonicalTerm::Truth => out.push(AstToken::Truth),
                CanonicalTerm::Not(a) => {
                    out.push(AstToken::Not);
                    stack.push(a.as_ref());
                }
                CanonicalTerm::App(a, b) => {
                    out.push(AstToken::App);
                    stack.push(b.as_ref());
                    stack.push(a.as_ref());
                }
                CanonicalTerm::And(a, b) => {
                    out.push(AstToken::And);
                    stack.push(b.as_ref());
                    stack.push(a.as_ref());
                }
                CanonicalTerm::Or(a, b) => {
                    out.push(AstToken::Or);
                    stack.push(b.as_ref());
                    stack.push(a.as_ref());
                }
                CanonicalTerm::Imp(a, b) => {
                    out.push(AstToken::Imp);
                    stack.push(b.as_ref());
                    stack.push(a.as_ref());
                }
                CanonicalTerm::Lam(ty, body) => {
                    out.push(AstToken::Lam);
                    if !push_type_as_ast_tokens(ty, &mut out, max_tokens) {
                        truncated = true;
                        break;
                    }
                    stack.push(body.as_ref());
                }
                CanonicalTerm::Forall(ty, body) => {
                    out.push(AstToken::Forall);
                    if !push_type_as_ast_tokens(ty, &mut out, max_tokens) {
                        truncated = true;
                        break;
                    }
                    stack.push(body.as_ref());
                }
                CanonicalTerm::Exists(ty, body) => {
                    out.push(AstToken::Exists);
                    if !push_type_as_ast_tokens(ty, &mut out, max_tokens) {
                        truncated = true;
                        break;
                    }
                    stack.push(body.as_ref());
                }
                CanonicalTerm::Eq(ty, l, r) => {
                    out.push(AstToken::Eq);
                    if !push_type_as_ast_tokens(ty, &mut out, max_tokens) {
                        truncated = true;
                        break;
                    }
                    stack.push(r.as_ref());
                    stack.push(l.as_ref());
                }
            }
        }
        (out, truncated)
    }
}

/// Iteratively decode one preorder `CoreType` from `tokens[*cursor..]`, enforcing strict depth
/// and token limits so adversarial streams can never overflow the stack.
fn decode_type_from_ast(tokens: &[AstToken], cursor: &mut usize) -> Option<CoreType> {
    enum TyFrame {
        ArrowDom,
        ArrowCod(CoreType),
    }
    let mut frames: Vec<TyFrame> = Vec::new();
    let mut consumed = 0usize;
    loop {
        if consumed >= MAX_SYNTH_TYPE_TOKENS || frames.len() > MAX_DECODE_TYPE_DEPTH {
            return None;
        }
        let AstToken::Type(tt) = *tokens.get(*cursor)? else {
            return None;
        };
        *cursor += 1;
        consumed += 1;
        let mut ready = match tt {
            TypeToken::Prop => CoreType::Prop,
            TypeToken::Set => CoreType::Set,
            TypeToken::Arrow => {
                if frames.len() >= MAX_DECODE_TYPE_DEPTH {
                    return None;
                }
                frames.push(TyFrame::ArrowDom);
                continue;
            }
        };
        loop {
            match frames.pop() {
                None => return Some(ready),
                Some(TyFrame::ArrowDom) => {
                    frames.push(TyFrame::ArrowCod(ready));
                    break;
                }
                Some(TyFrame::ArrowCod(dom)) => {
                    ready = CoreType::Arrow(Arc::new(dom), Arc::new(ready));
                }
            }
        }
    }
}

/// Iteratively decode one complete preorder [`CanonicalTerm`] from `tokens`, requiring exact
/// consumption (`cursor == tokens.len()`) and enforcing depth, length, intrinsic, and symbol
/// table bounds. Returns `None` on any syntactic error.
pub(crate) fn decode_program<G: Clone>(
    tokens: &[AstToken],
    id_to_global: &[G],
) -> Option<CanonicalTerm<G>> {
    if tokens.is_empty() || tokens.len() > MAX_DECODE_TOKENS {
        return None;
    }
    enum Frame<G> {
        Not,
        AppL,
        AppR(CanonicalTerm<G>),
        AndL,
        AndR(CanonicalTerm<G>),
        OrL,
        OrR(CanonicalTerm<G>),
        ImpL,
        ImpR(CanonicalTerm<G>),
        Lam(CoreType),
        Forall(CoreType),
        Exists(CoreType),
        EqL(CoreType),
        EqR(CoreType, CanonicalTerm<G>),
    }

    let mut frames: Vec<Frame<G>> = Vec::new();
    let mut cursor = 0usize;
    loop {
        if frames.len() > MAX_DECODE_DEPTH {
            return None;
        }
        let tok = *tokens.get(cursor)?;
        cursor += 1;
        let mut ready = match tok {
            AstToken::Bound(i) => CanonicalTerm::Bound(usize::try_from(i).ok()?),
            AstToken::Symbol(id) => {
                let slot = id.checked_sub(1)? as usize;
                CanonicalTerm::Global(id_to_global.get(slot)?.clone())
            }
            AstToken::Intrinsic(code) => {
                let tag = CoreIntrinsicTag::from_code(code).ok()?;
                CanonicalTerm::Intrinsic(tag)
            }
            AstToken::OpaqueInt(v) => CanonicalTerm::OpaqueInteger(OpaqueInt(v)),
            AstToken::LogicalSelect => {
                let ty = decode_type_from_ast(tokens, &mut cursor)?;
                CanonicalTerm::LogicalSelect(ty)
            }
            AstToken::Falsum => CanonicalTerm::Falsum,
            AstToken::Truth => CanonicalTerm::Truth,
            AstToken::Not => {
                if frames.len() >= MAX_DECODE_DEPTH {
                    return None;
                }
                frames.push(Frame::Not);
                continue;
            }
            AstToken::App => {
                if frames.len() >= MAX_DECODE_DEPTH {
                    return None;
                }
                frames.push(Frame::AppL);
                continue;
            }
            AstToken::And => {
                if frames.len() >= MAX_DECODE_DEPTH {
                    return None;
                }
                frames.push(Frame::AndL);
                continue;
            }
            AstToken::Or => {
                if frames.len() >= MAX_DECODE_DEPTH {
                    return None;
                }
                frames.push(Frame::OrL);
                continue;
            }
            AstToken::Imp => {
                if frames.len() >= MAX_DECODE_DEPTH {
                    return None;
                }
                frames.push(Frame::ImpL);
                continue;
            }
            AstToken::Lam => {
                if frames.len() >= MAX_DECODE_DEPTH {
                    return None;
                }
                let ty = decode_type_from_ast(tokens, &mut cursor)?;
                frames.push(Frame::Lam(ty));
                continue;
            }
            AstToken::Forall => {
                if frames.len() >= MAX_DECODE_DEPTH {
                    return None;
                }
                let ty = decode_type_from_ast(tokens, &mut cursor)?;
                frames.push(Frame::Forall(ty));
                continue;
            }
            AstToken::Exists => {
                if frames.len() >= MAX_DECODE_DEPTH {
                    return None;
                }
                let ty = decode_type_from_ast(tokens, &mut cursor)?;
                frames.push(Frame::Exists(ty));
                continue;
            }
            AstToken::Eq => {
                if frames.len() >= MAX_DECODE_DEPTH {
                    return None;
                }
                let ty = decode_type_from_ast(tokens, &mut cursor)?;
                frames.push(Frame::EqL(ty));
                continue;
            }
            AstToken::Type(_) => return None,
        };

        loop {
            match frames.pop() {
                None => return (cursor == tokens.len()).then_some(ready),
                Some(Frame::Not) => ready = CanonicalTerm::Not(Arc::new(ready)),
                Some(Frame::AppL) => {
                    frames.push(Frame::AppR(ready));
                    break;
                }
                Some(Frame::AppR(f)) => {
                    ready = CanonicalTerm::App(Arc::new(f), Arc::new(ready));
                }
                Some(Frame::AndL) => {
                    frames.push(Frame::AndR(ready));
                    break;
                }
                Some(Frame::AndR(l)) => {
                    ready = CanonicalTerm::And(Arc::new(l), Arc::new(ready));
                }
                Some(Frame::OrL) => {
                    frames.push(Frame::OrR(ready));
                    break;
                }
                Some(Frame::OrR(l)) => {
                    ready = CanonicalTerm::Or(Arc::new(l), Arc::new(ready));
                }
                Some(Frame::ImpL) => {
                    frames.push(Frame::ImpR(ready));
                    break;
                }
                Some(Frame::ImpR(a)) => {
                    ready = CanonicalTerm::Imp(Arc::new(a), Arc::new(ready));
                }
                Some(Frame::Lam(ty)) => ready = CanonicalTerm::Lam(ty, Arc::new(ready)),
                Some(Frame::Forall(ty)) => ready = CanonicalTerm::Forall(ty, Arc::new(ready)),
                Some(Frame::Exists(ty)) => ready = CanonicalTerm::Exists(ty, Arc::new(ready)),
                Some(Frame::EqL(ty)) => {
                    frames.push(Frame::EqR(ty, ready));
                    break;
                }
                Some(Frame::EqR(ty, l)) => {
                    ready = CanonicalTerm::Eq(ty, Arc::new(l), Arc::new(ready));
                }
            }
        }
    }
}

/// Query [`crate::guidance::Advisor::synthesize`] on an already-selected slice of visible premise
/// terms, returning only scope- and type-verified [`ScopedCheckedCore`] candidates matching
/// `target_type` (silently discarding all invalid/malformed/wrong-type/panicking outputs).
#[allow(clippy::too_many_arguments)]
pub(crate) fn suggest_terms<G: Clone + Ord>(
    task: SynthesisTask,
    tier: u8,
    ctx: &ProofContext<G>,
    goal: &ScopedCheckedCore<G>,
    visible_premises: &[&CanonicalTerm<G>],
    total_premises: usize,
    premises_truncated_in: bool,
    target_type: &CoreType,
) -> Vec<ScopedCheckedCore<G>> {
    if !super::synthesizes() {
        return Vec::new();
    }
    let Some(target_type_tokens) = encode_core_type(target_type, MAX_SYNTH_TYPE_TOKENS) else {
        return Vec::new();
    };
    let mut ctx_binders = Vec::with_capacity(ctx.types().len());
    for ty in ctx.types().iter() {
        let Some(enc) = encode_core_type(ty, MAX_SYNTH_TYPE_TOKENS) else {
            return Vec::new();
        };
        ctx_binders.push(enc);
    }

    let mut enc = SymbolEncoder::new(ctx);
    let (goal_tokens, goal_truncated) = enc.encode_term(goal.term(), MAX_SYNTH_GOAL_TOKENS);

    let all_hyps = ctx.hypotheses();
    let mut hypotheses_truncated = all_hyps.len() > MAX_SYNTH_HYPS;
    let mut hypotheses = Vec::with_capacity(all_hyps.len().min(MAX_SYNTH_HYPS));
    for h in all_hyps.iter().take(MAX_SYNTH_HYPS) {
        let (toks, trunc) = enc.encode_term(h.term(), MAX_SYNTH_HYP_TOKENS);
        hypotheses_truncated |= trunc;
        hypotheses.push(toks);
    }

    let mut premises_truncated =
        premises_truncated_in || visible_premises.len() > MAX_SYNTH_PREMISES;
    let mut premises = Vec::with_capacity(visible_premises.len().min(MAX_SYNTH_PREMISES));
    for &p in visible_premises.iter().take(MAX_SYNTH_PREMISES) {
        let (toks, trunc) = enc.encode_term(p, MAX_SYNTH_PREM_TOKENS);
        premises_truncated |= trunc;
        premises.push(toks);
    }

    let request = SynthesisRequest {
        task,
        tier,
        target_type: &target_type_tokens,
        ctx_binders: &ctx_binders,
        symbols: &enc.symbols,
        goal: &goal_tokens,
        goal_truncated,
        hypotheses: &hypotheses,
        hypotheses_truncated,
        premises: &premises,
        premises_truncated,
        total_premises,
    };

    let Some(programs) = super::synthesize_raw(&request) else {
        return Vec::new();
    };

    let mut seen: BTreeSet<CanonicalTerm<G>> = BTreeSet::new();
    let mut verified: Vec<ScopedCheckedCore<G>> = Vec::new();
    for prog in programs.into_iter().take(MAX_SYNTH_CANDIDATES) {
        let Some(term) = decode_program(&prog.tokens, &enc.id_to_global) else {
            continue;
        };
        let Ok(scoped) = ctx.scoped_term(&term) else {
            continue;
        };
        if scoped.core_type() != target_type {
            continue;
        }
        if seen.insert(term) {
            verified.push(scoped);
        }
    }
    verified
}

/// Select up to [`MAX_SYNTH_PREMISES`] visible premises (using bounded SInE coarse filtering on
/// wide theories) and query [`crate::guidance::Advisor::synthesize`].
pub(crate) fn suggest_terms_for_problem<G: Clone + Ord>(
    task: SynthesisTask,
    tier: u8,
    ctx: &ProofContext<G>,
    goal: &ScopedCheckedCore<G>,
    premises: &[SolverPremise<'_, G>],
    target_type: &CoreType,
) -> Vec<ScopedCheckedCore<G>> {
    if !super::synthesizes() {
        return Vec::new();
    }
    if premises.len() <= MAX_SYNTH_PREMISES {
        let refs: Vec<&CanonicalTerm<G>> = premises.iter().map(|p| p.fact.term()).collect();
        return suggest_terms(
            task,
            tier,
            ctx,
            goal,
            &refs,
            premises.len(),
            false,
            target_type,
        );
    }

    // Wide theory: run a strictly bounded SInE coarse filter to pick the closest premises.
    // Skip `SymbolGraph::build` when `premises.len() >= MAX_SINE_SCAN_STEPS` to avoid
    // eagerly allocating `O(premises.len())` vectors that would deterministically abort.
    let mut steps_left = MAX_SINE_SCAN_STEPS;
    let selected: Vec<&CanonicalTerm<G>> = if premises.len() < MAX_SINE_SCAN_STEPS {
        if let Some(graph) = SymbolGraph::build(
            ctx,
            goal.term(),
            premises.iter().map(|p| p.fact.term()),
            Default::default(),
            || {
                steps_left = steps_left.checked_sub(1)?;
                Some(())
            },
        ) {
            let levels = graph.levels(20, 16, 4, true);
            let seed_syms = graph.seed_syms();
            let prem_syms_all = graph.prem_syms();
            let mut ranked: Vec<(u8, usize, usize)> = levels
                .iter()
                .enumerate()
                .filter_map(|(ix, &lv)| {
                    if lv == u8::MAX {
                        return None;
                    }
                    let overlap = prem_syms_all[ix]
                        .iter()
                        .filter(|s| seed_syms.contains(*s))
                        .count();
                    Some((lv, overlap, ix))
                })
                .collect();
            if ranked.is_empty() {
                premises
                    .iter()
                    .take(MAX_SYNTH_PREMISES)
                    .map(|p| p.fact.term())
                    .collect()
            } else {
                ranked.sort_unstable_by_key(|&(lv, ov, ix)| (lv, std::cmp::Reverse(ov), ix));
                ranked
                    .into_iter()
                    .take(MAX_SYNTH_PREMISES)
                    .map(|(_, _, ix)| premises[ix].fact.term())
                    .collect()
            }
        } else {
            premises
                .iter()
                .take(MAX_SYNTH_PREMISES)
                .map(|p| p.fact.term())
                .collect()
        }
    } else {
        premises
            .iter()
            .take(MAX_SYNTH_PREMISES)
            .map(|p| p.fact.term())
            .collect()
    };

    suggest_terms(
        task,
        tier,
        ctx,
        goal,
        &selected,
        premises.len(),
        true,
        target_type,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use felix_core::{checked_foundation, GlobalTyping};

    #[test]
    fn preorder_encode_decode_roundtrips_all_canonical_forms_and_rejects_malformed() {
        let foundation = checked_foundation().expect("foundation");
        let s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
        let s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
        let gt = GlobalTyping::from_lookup(move |id: &u32| match *id {
            10 => Some(CoreType::Set),
            20 => Some(s2s.clone()),
            30 => Some(s2o.clone()),
            _ => None,
        });
        let ctx = ProofContext::root(foundation, gt).extend_binder(CoreType::Set);
        let complex = CanonicalTerm::Forall(
            CoreType::Set,
            Arc::new(CanonicalTerm::Imp(
                Arc::new(CanonicalTerm::And(
                    Arc::new(CanonicalTerm::App(
                        Arc::new(CanonicalTerm::Global(30)),
                        Arc::new(CanonicalTerm::Bound(0)),
                    )),
                    Arc::new(CanonicalTerm::Or(
                        Arc::new(CanonicalTerm::Not(Arc::new(CanonicalTerm::Eq(
                            CoreType::Set,
                            Arc::new(CanonicalTerm::App(
                                Arc::new(CanonicalTerm::Global(20)),
                                Arc::new(CanonicalTerm::Global(10)),
                            )),
                            Arc::new(CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty)),
                        )))),
                        Arc::new(CanonicalTerm::Eq(
                            CoreType::Set,
                            Arc::new(CanonicalTerm::OpaqueInteger(OpaqueInt(-7))),
                            Arc::new(CanonicalTerm::App(
                                Arc::new(CanonicalTerm::LogicalSelect(CoreType::Set)),
                                Arc::new(CanonicalTerm::Lam(
                                    CoreType::Set,
                                    Arc::new(CanonicalTerm::Truth),
                                )),
                            )),
                        )),
                    )),
                )),
                Arc::new(CanonicalTerm::Exists(
                    CoreType::Prop,
                    Arc::new(CanonicalTerm::Or(
                        Arc::new(CanonicalTerm::Bound(0)),
                        Arc::new(CanonicalTerm::Falsum),
                    )),
                )),
            )),
        );
        let mut enc = SymbolEncoder::new(&ctx);
        let (toks, trunc) = enc.encode_term(&complex, MAX_SYNTH_GOAL_TOKENS);
        assert!(!trunc);
        assert_eq!(enc.symbols.len(), 3);
        assert_eq!(enc.symbols[0].id, 1);
        assert_eq!(enc.symbols[1].id, 2);
        assert_eq!(enc.symbols[2].id, 3);
        let decoded = decode_program(&toks, &enc.id_to_global).expect("must roundtrip");
        assert_eq!(decoded, complex);

        // Malformed inputs must all return `None` cleanly (never panic).
        assert!(decode_program(&[], &enc.id_to_global).is_none());
        assert!(decode_program(&[AstToken::Symbol(0)], &enc.id_to_global).is_none());
        assert!(decode_program(&[AstToken::Symbol(99)], &enc.id_to_global).is_none());
        assert!(decode_program(&[AstToken::Intrinsic(255)], &enc.id_to_global).is_none());
        assert!(decode_program(&[AstToken::Type(TypeToken::Set)], &enc.id_to_global).is_none());
        assert!(decode_program(&[AstToken::Truth, AstToken::Truth], &enc.id_to_global).is_none());
        assert!(decode_program(&[AstToken::Lam, AstToken::Type(TypeToken::Set)], &enc.id_to_global)
            .is_none());
        // Adversarial deep unary chain exceeding MAX_DECODE_DEPTH.
        let mut deep = vec![AstToken::Not; MAX_DECODE_DEPTH + 4];
        deep.push(AstToken::Truth);
        assert!(decode_program(&deep, &enc.id_to_global).is_none());
    }
}
