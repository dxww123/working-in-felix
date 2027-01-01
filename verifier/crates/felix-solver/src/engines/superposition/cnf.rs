//! Pure-ND outer goal stripping, full FOF Skolemization, and Plaisted–Greenbaum
//! definitional (Tseitin) clausifier for `superposition` (inspired by `mrs-cnf`).
//!
//! Every emitted clause carries an exact `CnfStep` derivation trace so
//! `reconstruct_clausal.rs` can deterministically lift any refutation DAG back
//! into a kernel-checked `felix_kernel::BuiltProof<G>` with zero choice axioms
//! (using Drinker's Paradox for Skolem functions and direct proposition expansion
//! for Tseitin definitions).

use std::collections::BTreeMap;
use std::sync::Arc;

use felix_core::{CanonicalTerm, CoreType, ScopedCheckedCore};
use felix_kernel::ProofContext;

use super::term::{
    default_inhabitant, FoAtom, FoLit, FoTerm, ProtoTerm, SymId, SymTable, VarId, SORT_PROP,
    SORT_SET,
};
use crate::SolverPremise;

const MAX_CLAUSES_PER_FORMULA: usize = 32;
/// Upper bound for linear (`1 × N`) Tier-2 single-literal guard distribution across positive
/// conjunctions (`∀x̄. g₁ ⇒ … ⇒ (C₁ ∧ … ∧ Cₖ)`), preventing opaque multi-argument Tseitin
/// barriers when distribution has zero multiplicative blowup.
const MAX_LINEAR_DISTRIBUTE_CLAUSES: usize = 96;
const TSEITIN_THRESHOLD: usize = 6;
const MAX_OUTER_STRIP_DEPTH: usize = 12;

/// Outer natural-deduction frames peeled before entering classical proof-by-contradiction.
#[derive(Clone, Debug)]
pub(super) enum OuterWrapper<G> {
    ForallIntro {
        outer_ctx: ProofContext<G>,
        ty: CoreType,
    },
    ImpIntro {
        premise: ScopedCheckedCore<G>,
    },
    NotIntro {
        outer_ctx: ProofContext<G>,
        premise: ScopedCheckedCore<G>,
    },
    ExistsElim {
        outer_ctx: ProofContext<G>,
        hyp_ix: usize,
        body: ScopedCheckedCore<G>,
        goal_before: ScopedCheckedCore<G>,
    },
    ByContradiction {
        outer_ctx: ProofContext<G>,
        goal: ScopedCheckedCore<G>,
    },
}

/// Strip outer invertible ND rules (`∀`, `→`, `¬`, and local `∃` hypotheses)
/// and enter classical proof-by-contradiction (`assume ¬goal`, target `Falsum`).
pub(super) fn enter_refutation_context<G: Clone + Ord>(
    root_ctx: &ProofContext<G>,
    root_goal: &ScopedCheckedCore<G>,
) -> Option<(ProofContext<G>, Vec<OuterWrapper<G>>)> {
    let mut ctx = root_ctx.clone();
    let mut goal = root_goal.clone();
    let mut wrappers = Vec::new();
    let mut depth = 0usize;

    loop {
        if depth >= MAX_OUTER_STRIP_DEPTH {
            break;
        }
        let cur_goal_term = goal.term().clone();
        match &cur_goal_term {
            CanonicalTerm::Forall(ty, body) => {
                let outer_ctx = ctx.clone();
                let next_ctx = ctx.extend_binder(ty.clone());
                let next_goal = next_ctx.scoped_term(body).ok()?;
                wrappers.push(OuterWrapper::ForallIntro {
                    outer_ctx,
                    ty: ty.clone(),
                });
                ctx = next_ctx;
                goal = next_goal;
                depth += 1;
                continue;
            }
            CanonicalTerm::Imp(a, b) => {
                let a_sc = ctx.scoped_term(a).ok()?;
                let next_ctx = ctx.extend_hypothesis(a_sc.clone());
                let next_goal = next_ctx.scoped_term(b).ok()?;
                wrappers.push(OuterWrapper::ImpIntro { premise: a_sc });
                ctx = next_ctx;
                goal = next_goal;
                depth += 1;
                continue;
            }
            CanonicalTerm::Not(a) => {
                let outer_ctx = ctx.clone();
                let a_sc = ctx.scoped_term(a).ok()?;
                let next_ctx = ctx.extend_hypothesis(a_sc.clone());
                let next_goal = next_ctx.scoped_term(&CanonicalTerm::Falsum).ok()?;
                wrappers.push(OuterWrapper::NotIntro {
                    outer_ctx,
                    premise: a_sc,
                });
                ctx = next_ctx;
                goal = next_goal;
                break;
            }
            _ => {}
        }

        // Unpack one local existential hypothesis if present.
        let exists_hyp = ctx.hypotheses().iter().enumerate().find_map(|(ix, h)| {
            if let CanonicalTerm::Exists(ty, body) = h.term() {
                if crate::engines::patterns::already_opened(&ctx, body) {
                    return None;
                }
                Some((ix, ty.clone(), body.as_ref().clone()))
            } else {
                None
            }
        });
        if let Some((hyp_ix, ty, body)) = exists_hyp {
            let outer_ctx = ctx.clone();
            let goal_before = goal.clone();
            let ext_b = ctx.extend_binder(ty);
            let body_sc = ext_b.scoped_term(&body).ok()?;
            let shifted_goal = ext_b
                .scoped_term(&felix_core::shift_canonical(1, 0, goal.term()))
                .ok()?;
            let ext_h = ext_b.extend_hypothesis(body_sc.clone());
            wrappers.push(OuterWrapper::ExistsElim {
                outer_ctx,
                hyp_ix,
                body: body_sc,
                goal_before,
            });
            ctx = ext_h;
            goal = shifted_goal;
            depth += 1;
            continue;
        }
        break;
    }

    if *goal.term() != CanonicalTerm::Falsum {
        let outer_ctx = ctx.clone();
        let not_goal = ctx
            .scoped_term(&CanonicalTerm::Not(Arc::new(goal.term().clone())))
            .ok()?;
        let next_ctx = ctx.extend_hypothesis(not_goal);
        wrappers.push(OuterWrapper::ByContradiction { outer_ctx, goal });
        ctx = next_ctx;
    }

    Some((ctx, wrappers))
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub(super) enum BinaryUnionDir {
    Elim,
    IntroLeft,
    IntroRight,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub(super) struct BinaryUnionSpec {
    pub union_prem: usize,
    pub pair_prem: usize,
    pub unions_sym: SymId,
    pub pairset_sym: SymId,
    pub union_flipped: bool,
    pub union_elem_first: bool,
    pub union_and_swapped: bool,
    pub union_and_classical: bool,
    pub pair_flipped: bool,
    /// Maps `[slot_for_a, slot_for_b, slot_for_elem]` into binder positions `0..3` (`0` = outermost).
    pub pair_arg_order: [u8; 3],
    pub pair_eq0_swapped: bool,
    pub pair_eq1_swapped: bool,
    pub pair_or_classical: bool,
    pub dir: BinaryUnionDir,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub(super) enum SingletonDir {
    Elim,
    Intro,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub(super) enum EmptyAxKind {
    Not,
    ImpFalsum,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub(super) struct SingletonSpec {
    pub union_prem: usize,
    pub pair_prem: usize,
    pub empty_prem: usize,
    pub unions_sym: SymId,
    pub pairset_sym: SymId,
    pub empty_sym: SymId,
    pub empty_on_left: bool,
    pub empty_kind: EmptyAxKind,
    pub union_flipped: bool,
    pub union_elem_first: bool,
    pub union_and_swapped: bool,
    pub union_and_classical: bool,
    pub pair_flipped: bool,
    pub pair_arg_order: [u8; 3],
    pub pair_eq0_swapped: bool,
    pub pair_eq1_swapped: bool,
    pub pair_or_classical: bool,
    pub dir: SingletonDir,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub(super) enum InputSource {
    /// Local hypothesis `ix` in `ref_ctx`.
    Hyp(usize),
    /// Closed premise `ix` in `problem.premises`.
    Premise(usize),
    /// Per-conjunct SInE group key for an outer-unquantified `And`-tree local hypothesis
    /// (used strictly in `InputClauseMeta::root_source`, never in `meta.source`).
    HypConj(usize, u16),
    /// Per-conjunct SInE group key for an outer-unquantified `And`-tree premise
    /// (used strictly in `InputClauseMeta::root_source`, never in `meta.source`).
    PremiseConj(usize, u16),
    /// Positive Plaisted–Greenbaum definition clause `¬def(v̄) ∨ C` (`def → rhs`).
    TseitinPos(SymId),
    /// Negative Plaisted–Greenbaum definition clause `def(v̄) ∨ C` (`rhs → def`).
    TseitinNeg(SymId),
    /// Twee Goal Transformation (`tgt`) constant alias equality `u = d` (reconstructs to `prove_refl(u)`!).
    AliasDef,
    /// Skolem-free derived binary-union clause `in(x, unions(pairset(a, b))) <=> in(x, a) ∨ in(x, b)`
    /// synthesized directly from the problem's own ZF `unions` & `pairset` premises!
    DerivedBinaryUnion(BinaryUnionSpec),
    /// Skolem-free derived singleton clause `in(x, unions(pairset(pairset(a, a), empty))) <=> x = a`
    /// synthesized directly from the problem's own ZF `unions`, `pairset`, & `empty` premises!
    DerivedSingleton(SingletonSpec),
    /// Native ground FOOL `$o` Boolean theory axiom (`⊤`, `¬⊥`, `⊤ ≠ ⊥`).
    FoolAxiom(FoolAxiomKind),
    /// Positive higher-order λ β-bridge clause `¬((λx. Φ) @ x) ∨ C` (reconstructs via 1 β-conversion).
    BetaBridgePos(SymId),
    /// Negative higher-order λ β-bridge clause `+((λx. Φ) @ x) ∨ C` (reconstructs via 1 β-conversion).
    BetaBridgeNeg(SymId),
    /// Vampire-style choice-free `GeneralSplitting` component clause `¬P_split(X_s) ∨ mdvLits`
    /// (reconstructs as a pure `ForallElim` tautology against `P_split(X_s) := ∀V_mdv. enc(mdvLits)`).
    GeneralSplitComp,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub(super) enum FoolAxiomKind {
    TruthIsTrue,
    FalsumIsFalse,
    TruthNeqFalsum,
}

/// Deterministic proof-reconstruction recipe for an `Input` clause.
///
/// Mirrors the exact structural path taken by `clausify_signed`, carrying exact
/// `VarId`s for universal/negative-existential quantifiers and exact Skolem
/// terms `(sk_sym, args)` for Skolemized quantifiers.
#[derive(Clone, Debug)]
pub(super) enum CnfStep {
    /// Atomic literal (or Tseitin definition atom) closed directly from `pos_map`/`neg_map`,
    /// or `Truth`/`Falsum`.
    Leaf,
    Not(Arc<CnfStep>),
    AndRefuteLeft(Arc<CnfStep>),
    AndRefuteRight(Arc<CnfStep>),
    AndProve(Arc<CnfStep>, Arc<CnfStep>),
    OrRefute(Arc<CnfStep>, Arc<CnfStep>),
    OrProveLeft(Arc<CnfStep>),
    OrProveRight(Arc<CnfStep>),
    ImpRefute(Arc<CnfStep>, Arc<CnfStep>),
    ImpProveByRefuteAnt(Arc<CnfStep>),
    ImpProveByProveConcl(Arc<CnfStep>),
    IffRefuteFwd(Arc<CnfStep>, Arc<CnfStep>),
    IffRefuteBwd(Arc<CnfStep>, Arc<CnfStep>),
    IffProve {
        fwd: Arc<CnfStep>,
        bwd: Arc<CnfStep>,
    },
    ForallRefute {
        var: VarId,
        inner: Arc<CnfStep>,
    },
    /// Instantiate a positive `∀x. φ(x)` with a compound `FoTerm` (used by Mizar
    /// definitional-equality DER inlining `(f(x̄) = C) <=> Φ(x̄, C)` -> `Φ(x̄, f(x̄))`).
    ForallRefuteTerm {
        term: FoTerm,
        inner: Arc<CnfStep>,
    },
    ExistsProve {
        var: VarId,
        inner: Arc<CnfStep>,
    },
    ExistsRefuteSkolem {
        sk_sym: SymId,
        args: Vec<FoTerm>,
        inner: Arc<CnfStep>,
    },
    ForallProveSkolem {
        sk_sym: SymId,
        args: Vec<FoTerm>,
        inner: Arc<CnfStep>,
    },
    /// Convert the root input formula via 1 kernel βη-conversion (`prove_convert_in`)
    /// to `table.norm_target(target_id)` (in `ref_ctx`, shifted by `opened_binders`)
    /// before continuing with `inner`.
    BetaEtaConvert {
        target_id: u32,
        inner: Arc<CnfStep>,
    },
    /// Unpack a curried λ-definition `lhs =_{τ₁→…→τₙ→cod} λx₁:τ₁…λxₙ:τₙ. body`
    /// (or symmetric when `swapped == true`) via `n` `CongApp(_, Refl(wᵢ))` steps + 1
    /// `BetaConv` into `(lhs @ w₁ @ … @ wₙ) =_{cod} body[x̄ := w̄]`, then continue with `inner`.
    LambdaDefUnpack {
        vars: Vec<VarId>,
        swapped: bool,
        inner: Arc<CnfStep>,
    },
    /// Component clause `¬P_split(X_s) ∨ mdvLits` of Vampire `GeneralSplitting`.
    GeneralSplitComp {
        mdv_vars: Vec<VarId>,
    },
    /// Remainder clause `+P_split(X_s) ∨ otherLits` of Vampire `GeneralSplitting`, wrapping the
    /// parent clause's `CnfStep` (`parent_step`) over `otherLits ++ mdvLits`.
    GeneralSplitRem {
        mdv_vars: Vec<VarId>,
        mdv_lits: Vec<FoLit>,
        parent_step: Arc<CnfStep>,
    },
}

/// Metadata attached to a clause directly produced from an input formula or Tseitin definition.
#[derive(Clone, Debug)]
pub(super) struct InputClauseMeta {
    pub source: InputSource,
    /// Originating top-level formula (`Hyp(ix)` or `Premise(ix)`), shared across any
    /// Plaisted–Greenbaum Tseitin definition clauses derived from that formula.
    pub root_source: InputSource,
    pub step: Arc<CnfStep>,
    pub is_conjecture: bool,
}

type TypeCache<G> = BTreeMap<CanonicalTerm<G>, Option<CoreType>>;

/// Cached lookup of a head symbol / closed leaf's `CoreType` in `ref_ctx`.
fn cached_core_type<G: Clone + Ord>(
    ref_ctx: &ProofContext<G>,
    term: &CanonicalTerm<G>,
    type_cache: &mut TypeCache<G>,
) -> Option<CoreType> {
    if let Some(entry) = type_cache.get(term) {
        return entry.clone();
    }
    let ty = ref_ctx
        .scoped_term(term)
        .ok()
        .map(|sc| sc.core_type().clone());
    type_cache.insert(term.clone(), ty.clone());
    ty
}

/// A parsed input clause ready to enter the superposition search arena.
#[derive(Clone, Debug)]
pub(super) struct RawInputClause {
    pub lits: Vec<FoLit>,
    pub meta: InputClauseMeta,
}

mod analysis;
mod derived;
mod general_split;
mod lowering;
mod normalize;
mod problem;
mod signed;
mod tautology;
mod work;
use crate::{engines::BudgetTracker, IncompleteReason};
use analysis::Analysis;
use lowering::{build_proto_term, collect_free_slots, lower_atom, lower_typed_term};
pub(super) use general_split::build_general_split_view;
pub(super) use problem::clausify_problem;
pub(crate) use tautology::is_qf_euf_tautology_with_work;
use work::Work;

fn is_atomic_formula<G>(term: &CanonicalTerm<G>) -> bool {
    !matches!(
        term,
        CanonicalTerm::Not(_)
            | CanonicalTerm::And(_, _)
            | CanonicalTerm::Or(_, _)
            | CanonicalTerm::Imp(_, _)
            | CanonicalTerm::Eq(CoreType::Prop, _, _)
            | CanonicalTerm::Forall(_, _)
            | CanonicalTerm::Exists(_, _)
    )
}

/// True iff `term` is a conjunction (`And`-tree) of `1..=8` atomic or negated-atomic literals
/// (e.g. Mizar structure guards `~v2_struct_0(A) & v1_diraf(A) & l1_analoaf(A)`), which always
/// clausifies at negative polarity (`pos = false`) into a single clause with zero branching.
fn is_single_clause_conj<G>(term: &CanonicalTerm<G>) -> bool {
    let mut stack = vec![term];
    let mut lits = 0usize;
    let mut visits = 0usize;
    while let Some(node) = stack.pop() {
        visits += 1;
        if visits > 16 {
            return false;
        }
        match node {
            CanonicalTerm::And(a, b) => {
                stack.push(b.as_ref());
                stack.push(a.as_ref());
            }
            CanonicalTerm::Not(inner) if is_atomic_formula(inner.as_ref()) => {
                lits += 1;
                if lits > 8 {
                    return false;
                }
            }
            _ if is_atomic_formula(node) => {
                lits += 1;
                if lits > 8 {
                    return false;
                }
            }
            _ => return false,
        }
    }
    lits > 0
}

/// Stack-safe upper bound on the clause count of a linear conjunctive/implicational spine
/// `root` at polarity `init_pos` (e.g. positive `∀B..I. m1(B) => … => (C₁ ∧ … ∧ C₁₅)` or
/// negative `∀B..K. m1(B) => … => (H₁ ∧ … ∧ H₁₂ => G₁ ∨ … ∨ G₉)`). Returns `Some(est)` iff
/// `root` decomposes linearly into `1..=max_clauses` clauses without multiplicative blowup.
fn linear_clause_cap<G>(
    root: &CanonicalTerm<G>,
    init_pos: bool,
    analysis: &Analysis<G>,
    max_clauses: usize,
) -> Option<usize> {
    let mut stack = vec![(root, init_pos)];
    let mut est = 0usize;
    let mut visits = 0usize;
    let visit_cap = max_clauses.saturating_mul(4);
    while let Some((node, pos)) = stack.pop() {
        visits += 1;
        if visits > visit_cap {
            return None;
        }
        match (pos, node) {
            (true, CanonicalTerm::And(x, y)) => {
                stack.push((y.as_ref(), true));
                stack.push((x.as_ref(), true));
            }
            (false, CanonicalTerm::Or(x, y)) => {
                stack.push((y.as_ref(), false));
                stack.push((x.as_ref(), false));
            }
            (false, CanonicalTerm::Imp(x, y)) => {
                stack.push((y.as_ref(), false));
                stack.push((x.as_ref(), true));
            }
            (_, CanonicalTerm::Not(inner)) => {
                stack.push((inner.as_ref(), !pos));
            }
            (_, CanonicalTerm::Forall(_, body)) | (_, CanonicalTerm::Exists(_, body)) => {
                stack.push((body.as_ref(), pos));
            }
            (true, CanonicalTerm::Imp(g, rest)) if is_single_clause_conj(g.as_ref()) => {
                stack.push((rest.as_ref(), true));
            }
            _ => {
                let c = analysis.get(node).count(pos);
                if c > MAX_CLAUSES_PER_FORMULA {
                    return None;
                }
                est = est.saturating_add(c);
                if est > max_clauses {
                    return None;
                }
            }
        }
    }
    (est > 0).then_some(est)
}

type SignedClause = (Vec<FoLit>, Arc<CnfStep>);

struct ClausifyCtx<'a, 'b, G: Ord> {
    work: &'a mut Work<'b>,
    analysis: &'a Analysis<G>,
    ref_ctx: &'a ProofContext<G>,
    sym_table: &'a mut SymTable<G>,
    type_cache: &'a mut TypeCache<G>,
    extra_defs: &'a mut Vec<RawInputClause>,
    /// Tracks `(emitted_pos, emitted_neg)` per Tseitin symbol within this formula to avoid
    /// duplicate `TseitinPos`/`TseitinNeg` clauses when CSE reuses a definition symbol!
    tseitin_emitted: BTreeMap<SymId, (bool, bool)>,
    root_source: InputSource,
    is_conjecture: bool,
    tier2: bool,
    has_prop_quant: bool,
    has_non_set_ho: bool,
}

fn distribute_with<F>(
    work: &mut Work<'_>,
    a: &[SignedClause],
    b: &[SignedClause],
    combine: F,
) -> Option<Vec<SignedClause>>
where
    F: Fn(Arc<CnfStep>, Arc<CnfStep>) -> Arc<CnfStep>,
{
    distribute_with_limit(work, a, b, MAX_CLAUSES_PER_FORMULA, combine)
}

fn distribute_with_limit<F>(
    work: &mut Work<'_>,
    a: &[SignedClause],
    b: &[SignedClause],
    max_clauses: usize,
    combine: F,
) -> Option<Vec<SignedClause>>
where
    F: Fn(Arc<CnfStep>, Arc<CnfStep>) -> Arc<CnfStep>,
{
    if a.is_empty() || b.is_empty() {
        return Some(Vec::new());
    }
    if a.len().saturating_mul(b.len()) > max_clauses {
        return None;
    }
    work.clauses(a.len() * b.len())?;
    let mut out = Vec::with_capacity(a.len() * b.len());
    for (la, sa) in a {
        for (lb, sb) in b {
            work.charge(la.len().saturating_add(lb.len()))?;
            let mut merged = Vec::with_capacity(la.len() + lb.len());
            merged.extend_from_slice(la);
            merged.extend_from_slice(lb);
            out.push((merged, combine(Arc::clone(sa), Arc::clone(sb))));
        }
    }
    Some(out)
}

#[cfg(test)]
mod tests;
