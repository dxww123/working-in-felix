//! Goal-directed structural decomposition wrapper (`And`, `Iff`, and `SetExtensionality`).
//!
//! Splits invertible composite goals (`A ∧ B`, `A ↔ B`, and `A =_Set B` under Set
//! Extensionality) into independent subproblems so `prop_inst`, `ho_reduce`, and
//! `superposition` never suffer Cartesian clause-set blowup from coupled branches
//! or Skolemized extensionality clauses.
//!
//! Every decomposition is reconstructed directly through `felix-kernel` combinators
//! (`conjunction_introduction_proof`, `prove_prop_eq_from_iff_in`, `forall_elimination_proof`,
//! `implication_elimination_proof`, etc.).

use std::cell::Cell;
use std::collections::BTreeSet;
use std::sync::Arc;

use felix_core::{CanonicalTerm, CoreType, ScopedCheckedCore};
use felix_kernel::{BuiltProof, ProofContext};

use super::patterns::extract_conj;
use crate::engines::{BudgetTracker, EngineResult};
use crate::reconstruct::{ProofReconstructor, ReconstructError};
use crate::{IncompleteReason, SolverProblem};

mod strip;
use strip::{strip, unwind_strip, QuantStep};
mod extensionality;
use extensionality::{
    find_ext_axiom, find_rel_ext_axiom, prefers_extensionality_first, RelExtAxiom,
};
mod matching;
use matching::{contains_head_sym, match_pred_def_pattern, pattern_nonvar_size};
mod predicates;
use predicates::{is_invertible_rhs, Definitions, HypDefMatch};
mod rules;
use rules::{find_best_goal_pred_def, GoalRuleKind};
mod disjunctions;
use disjunctions::{
    extract_disj_hyp, find_relevant_ctor_exhaustion, find_relevant_or_premise,
    find_relevant_quantified_disj, find_relevant_unfoldable_disj_premise, gs_term_size,
    instantiate_guarded_quant_steps, is_same_head_ho_prop_eq, CtorExhaustionMatch, DisjKind,
    QuantDisjMatch,
};
mod backchain;
mod biconditional;
mod cases;
mod conjunction;
pub(crate) use conjunction::RootConjCache;
mod existential;
mod local_rule;
mod locality;
pub(super) use locality::try_evaluate;
mod relation;
mod set_equality;
mod unfold;

pub const ENGINE_NAME: &str = "goal_split";

pub(crate) fn has_root_conjunction<G>(mut term: &CanonicalTerm<G>) -> bool {
    for _ in 0..MAX_STRIP_DEPTH {
        if extract_conj(term).is_some() {
            return true;
        }
        match term {
            CanonicalTerm::Forall(_, b) | CanonicalTerm::Imp(_, b) => {
                term = b.as_ref();
            }
            _ => return false,
        }
    }
    false
}

const MAX_SPLIT_DEPTH: usize = 3;
const TIER2_SPLIT_DEPTH: usize = 6;
const MAX_GOAL_UNFOLDS: usize = 2;
const MAX_STRIP_DEPTH: usize = 20;

thread_local! {
    /// Scoped guard preventing recursive `ho_reduce -> goal_split -> ho_reduce` loops when
    /// `ho_reduce::finish` delegates derived induction subgoals to `goal_split::run_fo_only`.
    static FO_LEAF_ONLY: Cell<bool> = const { Cell::new(false) };
}

struct FoLeafGuard(bool);

impl FoLeafGuard {
    fn enter() -> Self {
        let prev = FO_LEAF_ONLY.with(|c| c.replace(true));
        Self(prev)
    }
}

impl Drop for FoLeafGuard {
    fn drop(&mut self) {
        FO_LEAF_ONLY.with(|c| c.set(self.0));
    }
}

fn fo_leaf_only() -> bool {
    FO_LEAF_ONLY.with(Cell::get)
}

pub(crate) fn has_local_induction_backchain<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
) -> bool {
    let cap = budget.remaining_work().min(256);
    if cap == 0 {
        return false;
    }
    let mut slice = budget.with_work_cap(cap);
    let found = backchain::has_local_backchain_candidate(
        problem.ctx,
        problem.goal.term(),
        problem.premises,
        &mut slice,
    );
    budget.settle(cap, &slice);
    found
}

#[derive(Clone, Copy, Debug)]
enum ExtSource {
    Premise(usize),
    Hyp(usize),
}

/// Fast check: can `problem` benefit from structural goal decomposition (`And`, `Iff`,
/// `SetExtensionality` / `RelExtensionality` on `A =_Set B`, `Or` hyp split, or
/// invertible definitional predicate unfolding)?
pub fn should_attempt<G: Clone + Ord>(problem: &SolverProblem<'_, G>) -> bool {
    should_attempt_inner(problem, false, None)
}

pub fn should_attempt_tier2<G: Clone + Ord>(problem: &SolverProblem<'_, G>) -> bool {
    should_attempt_inner(problem, true, None)
}

/// Fast Tier-2 check for non-recursive datatype constructor exhaustion (`Z0 | Zpos | Zneg`,
/// `option`, `bool`, `comparison`) that should run `goal_split` even when the problem also
/// contains higher-order induction axioms on auxiliary sorts (e.g. Coq `ZArith` with `Pos_ind`).
pub(crate) fn should_attempt_tier2_ctor<G: Clone + Ord>(problem: &SolverProblem<'_, G>) -> bool {
    if problem.premises.len() > 128 {
        return false;
    }
    let mut work_ctx = problem.ctx.clone();
    let mut cur = problem.goal.term().clone();
    let mut depth = 0usize;
    while depth < MAX_STRIP_DEPTH {
        let next = match &cur {
            CanonicalTerm::Forall(ty, b) => {
                work_ctx = work_ctx.extend_binder(ty.clone());
                Some(b.as_ref().clone())
            }
            CanonicalTerm::Imp(a, b) => {
                if let Ok(a_sc) = work_ctx.scoped_term(a) {
                    work_ctx = work_ctx.extend_hypothesis(a_sc);
                    Some(b.as_ref().clone())
                } else {
                    return false;
                }
            }
            _ => break,
        };
        if let Some(n) = next {
            cur = n;
            depth += 1;
        } else {
            return false;
        }
    }
    find_relevant_ctor_exhaustion(&work_ctx, &cur, problem).is_some_and(|cm| !cm.is_recursive)
}

/// Fast Tier-2 check for multi-existential conjunction goals (`∃w_1..w_k. C_1 ∧ ... ∧ C_m`,
/// `2 <= k <= 12`) whose witnesses are rigidly determined by local hypotheses / equations.
pub(crate) fn should_attempt_tier2_multi_exists<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
) -> bool {
    if problem.premises.len() > 128 {
        return false;
    }
    let mut work_ctx = problem.ctx.clone();
    let mut cur = problem.goal.term().clone();
    let mut depth = 0usize;
    while depth < MAX_STRIP_DEPTH {
        let next = match &cur {
            CanonicalTerm::Forall(ty, b) => {
                work_ctx = work_ctx.extend_binder(ty.clone());
                Some(b.as_ref().clone())
            }
            CanonicalTerm::Imp(a, b) => {
                if let Ok(a_sc) = work_ctx.scoped_term(a) {
                    work_ctx = work_ctx.extend_hypothesis(a_sc);
                    Some(b.as_ref().clone())
                } else {
                    return false;
                }
            }
            _ => break,
        };
        if let Some(n) = next {
            cur = n;
            depth += 1;
        } else {
            return false;
        }
    }
    existential::has_multi_exists_witnesses(&work_ctx, &cur)
}

pub(crate) fn should_attempt_inner<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    tier2: bool,
    higher: Option<bool>,
) -> bool {
    if tier2 && !backchain::find_backchain_imp_premises(problem.goal.term(), problem.premises).is_empty() {
        return true;
    }
    let mut work_ctx = problem.ctx.clone();
    let mut cur = problem.goal.term().clone();
    let mut depth = 0usize;
    while depth < MAX_STRIP_DEPTH {
        let next = match &cur {
            CanonicalTerm::Forall(ty, b) => {
                work_ctx = work_ctx.extend_binder(ty.clone());
                Some(b.as_ref().clone())
            }
            CanonicalTerm::Imp(a, b) => {
                if let Ok(a_sc) = work_ctx.scoped_term(a) {
                    work_ctx = work_ctx.extend_hypothesis(a_sc);
                    Some(b.as_ref().clone())
                } else {
                    return false;
                }
            }
            CanonicalTerm::Not(inner) if tier2 => {
                if let CanonicalTerm::Exists(_, body) = inner.as_ref() {
                    // Only intercept `¬∃x. B(x)` in Tier-2 when `B(x)` has further structural
                    // decomposition (`And`/`Or`/`Exists`); peeling a bare atomic `¬∃x. P(x)`
                    // into goal `⊥` would strip conjecture symbols from SInE without any gain!
                    let has_inner_structure = matches!(
                        body.as_ref(),
                        CanonicalTerm::And(_, _)
                            | CanonicalTerm::Or(_, _)
                            | CanonicalTerm::Exists(_, _)
                    ) || extract_conj(body).is_some()
                        || extract_disj_hyp(body).is_some();
                    if has_inner_structure {
                        return true;
                    }
                }
                break;
            }
            CanonicalTerm::And(_, _) => return true,
            _ if extract_conj(&cur).is_some() => return true,
            CanonicalTerm::Eq(CoreType::Prop, l, r) => {
                // Defer `h @ ā =_Prop h @ b̄` with non-`Set` differing arguments (e.g.,
                // `p @ (a & b) = p @ (b & a)`) directly to `ho_reduce` Goal-Head Congruence!
                if is_same_head_ho_prop_eq(&work_ctx, l, r) {
                    return false;
                }
                return true;
            }
            CanonicalTerm::Eq(CoreType::Set, l, r) if l != r => {
                return find_ext_axiom(&work_ctx, problem).is_some()
                    || find_rel_ext_axiom(&work_ctx, problem).is_some();
            }
            CanonicalTerm::App(_, _) | CanonicalTerm::Global(_) => {
                if find_best_goal_pred_def(&work_ctx, &cur, problem, tier2).is_some() {
                    return true;
                }
                break;
            }
            CanonicalTerm::Exists(_, _) if tier2 => {
                if existential::has_multi_exists_witnesses(&work_ctx, &cur) {
                    return true;
                }
                break;
            }
            _ => break,
        };
        if let Some(n) = next {
            cur = n;
            depth += 1;
        } else {
            return false;
        }
    }
    // Also trigger decomposition if any local hypothesis is a disjunction `A ∨ B`,
    // classical disjunction `(A → ⊥) → B` / `(¬A) → B`, or unfolds definitionally to a disjunctive form,
    // OR if a small relevant ground premise is an explicit disjunction `A ∨ B` (or, on HO problems,
    // unfolds to one).
    let defs = std::cell::OnceCell::new();
    work_ctx.hypotheses().iter().any(|h| {
        extract_disj_hyp(h.term()).is_some()
            || (matches!(h.term(), CanonicalTerm::App(..))
                && defs
                    .get_or_init(|| Definitions::new(&work_ctx, problem))
                    .best(&work_ctx, h.term(), !tier2, false)
                    .is_some())
    }) || find_relevant_or_premise(&work_ctx, &cur, problem, tier2).is_some()
        || (tier2 && find_relevant_quantified_disj(&work_ctx, problem).is_some())
        || (tier2 && find_relevant_ctor_exhaustion(&work_ctx, &cur, problem).is_some())
        || (higher.unwrap_or_else(|| crate::engines::ho_reduce::has_ho_features(problem))
            && find_relevant_unfoldable_disj_premise(&work_ctx, &cur, problem).is_some())
}

/// A repeated backchaining probe competes with the main refutation.
/// Equalities and quantifiers also need substitution or witness search,
/// so retain the longer allowance for those leaves. Even on a small
/// residual goal at least half the balance stays available to the main pass.
fn instantiation_share<G>(goal: &CanonicalTerm<G>, remaining: usize) -> usize {
    let ceiling = match goal {
        CanonicalTerm::App(..) | CanonicalTerm::Global(_) | CanonicalTerm::And(..) => 512,
        _ => 1536,
    };
    (remaining / 8).clamp(256, ceiling).min(remaining / 2)
}

/// Solve a single leaf subproblem via the full fast pipeline (`direct -> congruence -> prop_inst -> ho_reduce/superposition`).
fn solve_leaf<G: Clone + Ord>(
    sub_problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    reconstructor: &mut ProofReconstructor<'_, G>,
) -> EngineResult<G> {
    solve_leaf_with_flags(sub_problem, false, false, budget, reconstructor)
}

fn solve_leaf_with_flags<G: Clone + Ord>(
    sub_problem: &SolverProblem<'_, G>,
    skip_direct: bool,
    skip_front: bool,
    budget: &mut BudgetTracker,
    reconstructor: &mut ProofReconstructor<'_, G>,
) -> EngineResult<G> {
    let mut work_used = 0usize;
    let mut clauses_generated = 0usize;
    let mut last_reason = IncompleteReason::Saturated;

    if let Some(reason) = budget.rejection().or_else(|| reconstructor.rejection()) {
        return EngineResult::Incomplete {
            reason,
            work_used: 0,
            clauses_generated: 0,
        };
    }
    type EngineFn<G> = fn(
        &SolverProblem<'_, G>,
        &mut BudgetTracker,
        &mut ProofReconstructor<'_, G>,
    ) -> EngineResult<G>;

    // Do not inspect the whole graph when a cheap leaf strategy succeeds.
    fn main_engine<G: Clone + Ord>(
        p: &SolverProblem<'_, G>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
    ) -> EngineResult<G> {
        let run_ho = |p: &SolverProblem<'_, G>,
                      b: &mut BudgetTracker,
                      r: &mut ProofReconstructor<'_, G>| {
            if matches!(
                b.profile,
                crate::engines::SearchProfile::Opaque
                    | crate::engines::SearchProfile::SetQuantifiers
            ) {
                crate::engines::ho_reduce::run(p, b, r)
            } else {
                crate::engines::ho_reduce::run_after_front(p, b, r)
            }
        };
        if !fo_leaf_only() && crate::engines::ho_reduce::has_ho_features(p) {
            fn has_prop_domain_type(mut ty: &CoreType) -> bool {
                while let CoreType::Arrow(dom, cod) = ty {
                    if **dom == CoreType::Prop || has_prop_domain_type(dom) {
                        return true;
                    }
                    ty = cod.as_ref();
                }
                false
            }
            fn term_has_prop_domain_global<G: Clone + Ord>(
                ctx: &ProofContext<G>,
                root: &CanonicalTerm<G>,
            ) -> bool {
                crate::dag::any([root], |t| {
                    if let CanonicalTerm::Global(g) = t {
                        ctx.global_typing()
                            .lookup(g)
                            .is_some_and(|ty| has_prop_domain_type(&ty))
                    } else {
                        false
                    }
                })
            }
            // When the leaf goal and local context are purely first-order (or purely
            // opaque `Set`-valued `HO_Global(..., λ...)` with no active non-`Set` HO,
            // β-redexes, or `Set`-DER premises), route strictly inert `abs_fof` leaves
            // directly to `superposition` in Tier-1 (100% of `b`, avoiding split-budget
            // mid-clausify failure and double `ho_reduce` setup), or try a 2/3
            // `superposition` probe first in Tier-2/3 before falling back to `ho_reduce`.
            let local_is_pure_fo = !crate::engines::ho_reduce::term_has_ho(p.ctx, p.goal.term())
                && p.ctx
                    .types()
                    .iter()
                    .all(|ty| *ty == CoreType::Set)
                && p.ctx
                    .hypotheses()
                    .iter()
                    .all(|h| !crate::engines::ho_reduce::term_has_ho(p.ctx, h.term()));
            let local_is_abs_fof = !local_is_pure_fo
                && p.ctx
                    .types()
                    .iter()
                    .all(|ty| *ty == CoreType::Set)
                && !crate::engines::ho_reduce::term_has_active_ho_or_beta(p.goal.term())
                && p.ctx
                    .hypotheses()
                    .iter()
                    .all(|h| !crate::engines::ho_reduce::term_has_active_ho_or_beta(h.term()))
                && p.premises
                    .iter()
                    .all(|pr| !crate::engines::ho_reduce::term_has_active_ho_or_beta(pr.fact.term()))
                && !crate::engines::ho_reduce::has_set_der_premise(p, b.is_tier3());
            let strictly_inert_abs_fof = (local_is_pure_fo || local_is_abs_fof)
                && !crate::engines::ho_reduce::term_has_ho(p.ctx, p.goal.term())
                && p.premises
                    .iter()
                    .all(|pr| !crate::engines::ho_reduce::term_has_ho(p.ctx, pr.fact.term()))
                && !crate::engines::ho_reduce::has_set_der_premise(p, false)
                && p.ctx
                    .hypotheses()
                    .iter()
                    .all(|h| !term_has_prop_domain_global(p.ctx, h.term()));
            if !b.is_tier2() && strictly_inert_abs_fof {
                return crate::engines::superposition::run(p, b, r);
            }
            if (local_is_pure_fo || local_is_abs_fof) && !b.limit_expansion() {
                let fo_cap = if strictly_inert_abs_fof {
                    crate::engines::share(b.remaining_work(), 2, 3).min(196_608)
                } else {
                    crate::engines::share(b.remaining_work(), 1, 3).min(12_288)
                };
                if fo_cap >= 256 {
                    let mut fo_rec = r.clone();
                    match b.run_capped(fo_cap, |sub_b| {
                        crate::engines::superposition::run(p, sub_b, &mut fo_rec)
                    }) {
                        EngineResult::Proved {
                            proof,
                            work_used,
                            clauses_generated,
                        } => {
                            *r = fo_rec;
                            return EngineResult::Proved {
                                proof,
                                work_used,
                                clauses_generated,
                            };
                        }
                        EngineResult::Incomplete {
                            reason,
                            work_used,
                            clauses_generated,
                        } if reason.is_rejected() => {
                            return EngineResult::Incomplete {
                                reason,
                                work_used,
                                clauses_generated,
                            };
                        }
                        EngineResult::Incomplete {
                            work_used: fw,
                            clauses_generated: fc,
                            ..
                        } => {
                            return run_ho(p, b, r).with_prior(fw, fc);
                        }
                    }
                }
            }
            run_ho(p, b, r)
        } else {
            crate::engines::superposition::run(p, b, r)
        }
    }

    let pipeline: [(&'static str, EngineFn<G>); 4] = [
        (
            crate::engines::direct::ENGINE_NAME,
            crate::engines::direct::run,
        ),
        (
            crate::engines::congruence::ENGINE_NAME,
            crate::engines::congruence::run,
        ),
        (
            crate::engines::prop_inst::ENGINE_NAME,
            crate::engines::prop_inst::run,
        ),
        ("main", main_engine),
    ];

    for (name, run_sub) in pipeline {
        if skip_front && name != "main" {
            continue;
        }
        if skip_direct && name == crate::engines::direct::ENGINE_NAME {
            continue;
        }
        let rem = budget.remaining_work();
        if rem == 0 {
            return EngineResult::Incomplete {
                reason: IncompleteReason::BudgetExhausted,
                work_used,
                clauses_generated,
            };
        }
        let cap = if name == crate::engines::congruence::ENGINE_NAME {
            (rem / 8).clamp(128, 1_024).min(rem)
        } else if name == crate::engines::prop_inst::ENGINE_NAME {
            // The compact retry has already tried instantiation at the root.
            // Save the remaining leaf budget for the main engine.
            if matches!(
                budget.profile,
                crate::engines::SearchProfile::Compact
                    | crate::engines::SearchProfile::Opaque
                    | crate::engines::SearchProfile::SetQuantifiers
            ) {
                continue;
            }
            // Small Tier-1 residual existential slices (e.g. `prop_inst`'s
            // `witnesses::residual`) should hand the full residual cap to
            // `superposition` instead of re-entering `prop_inst` recursively.
            if !budget.is_tier2()
                && rem <= 1_536
                && matches!(sub_problem.goal.term(), CanonicalTerm::Exists(..))
            {
                continue;
            }
            instantiation_share(sub_problem.goal.term(), rem)
        } else {
            rem
        };
        if cap == 0 {
            continue;
        }
        let mut sub_rec = reconstructor.clone();

        match budget.run_capped(cap, |b| run_sub(sub_problem, b, &mut sub_rec)) {
            EngineResult::Proved {
                proof,
                work_used: sw,
                clauses_generated: sc,
            } => {
                work_used = work_used.saturating_add(sw);
                clauses_generated = clauses_generated.saturating_add(sc);
                *reconstructor = sub_rec;
                return EngineResult::Proved {
                    proof,
                    work_used,
                    clauses_generated,
                };
            }
            EngineResult::Incomplete {
                reason,
                work_used: sw,
                clauses_generated: sc,
            } => {
                work_used = work_used.saturating_add(sw);
                clauses_generated = clauses_generated.saturating_add(sc);
                last_reason = reason;
                if reason.is_rejected() {
                    break;
                }
            }
        }
    }

    let res = EngineResult::Incomplete {
        reason: last_reason,
        work_used,
        clauses_generated,
    };
    res
}

/// A single node in the split tree, after introducing invertible hypotheses.
/// Bottom-indexed sets remain stable when a branch extends its hypothesis stack.
struct Branch<'a, 'p, G> {
    root_problem: &'a SolverProblem<'p, G>,
    root_ctx_addr: usize,
    depth: usize,
    goal_unfolds: usize,
    max_goal_unfolds: usize,
    work_ctx: ProofContext<G>,
    work_goal: ScopedCheckedCore<G>,
    unpacked_ex_hyps: BTreeSet<usize>,
    unfolded_hyps: BTreeSet<usize>,
    skip_direct: bool,
    skip_front: bool,
}

impl<G: Clone + Ord> Branch<'_, '_, G> {
    fn leaf(&self) -> SolverProblem<'_, G> {
        SolverProblem {
            ctx: &self.work_ctx,
            goal: &self.work_goal,
            premises: self.root_problem.premises,
            task_mode: self.root_problem.task_mode,
            import_base: self.root_problem.import_base,
        }
    }

    fn solve_leaf(
        &self,
        budget: &mut BudgetTracker,
        reconstructor: &mut ProofReconstructor<'_, G>,
    ) -> EngineResult<G> {
        let leaf = self.leaf();
        solve_leaf_with_flags(&leaf, self.skip_direct, self.skip_front, budget, reconstructor)
    }
}
/// Recursively decompose `goal` in `ctx` and solve subgoals independently.
#[allow(clippy::too_many_arguments)]
fn solve_decomposed<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &ScopedCheckedCore<G>,
    root_problem: &SolverProblem<'_, G>,
    depth: usize,
    goal_unfolds: usize,
    inherited_unpacked_ex: &BTreeSet<usize>,
    inherited_unfolded: &BTreeSet<usize>,
    budget: &mut BudgetTracker,
    reconstructor: &mut ProofReconstructor<'_, G>,
) -> EngineResult<G> {
    solve_decomposed_with_backchain(
        ctx,
        goal,
        root_problem,
        std::ptr::from_ref(root_problem.ctx) as usize,
        depth,
        goal_unfolds,
        inherited_unpacked_ex,
        inherited_unfolded,
        false,
        None,
        false,
        budget,
        reconstructor,
    )
}

#[allow(clippy::too_many_arguments)]
fn solve_decomposed_with_backchain<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &ScopedCheckedCore<G>,
    root_problem: &SolverProblem<'_, G>,
    root_ctx_addr: usize,
    depth: usize,
    goal_unfolds: usize,
    inherited_unpacked_ex: &BTreeSet<usize>,
    inherited_unfolded: &BTreeSet<usize>,
    allow_backchain: bool,
    root_conj_cache: Option<&mut RootConjCache<G>>,
    front_already_ran: bool,
    budget: &mut BudgetTracker,
    reconstructor: &mut ProofReconstructor<'_, G>,
) -> EngineResult<G> {
    let max_split_depth = if budget.is_tier2() {
        TIER2_SPLIT_DEPTH
    } else if budget.generated == 0 && budget.remaining_work() >= 2_048 {
        // Pure structural splits with zero clauses generated so far (`direct`/`prop_inst`
        // leaves) can descend to depth 5 in Tier-1 without hitting the depth-3 cliff.
        5
    } else {
        MAX_SPLIT_DEPTH
    };
    let max_goal_unfolds = if budget.is_tier2() {
        4
    } else {
        MAX_GOAL_UNFOLDS
    };
    if depth >= max_split_depth {
        let leaf = SolverProblem {
            ctx,
            goal,
            premises: root_problem.premises,
            task_mode: root_problem.task_mode,
            import_base: root_problem.import_base,
        };
        return solve_leaf(&leaf, budget, reconstructor);
    }

    let (bc_work, bc_clauses) = if allow_backchain {
        let (bc_res, w, c) = backchain::try_backchain_imp(
            ctx,
            goal,
            root_problem,
            depth,
            inherited_unpacked_ex,
            inherited_unfolded,
            budget,
            reconstructor,
        );
        if let Some(res) = bc_res {
            return res;
        }
        (w, c)
    } else {
        (0, 0)
    };
    let before_strip = budget.remaining_work();
    let (mut branch, wrappers) = strip(
        ctx,
        goal,
        root_problem,
        depth,
        goal_unfolds,
        max_goal_unfolds,
        inherited_unpacked_ex,
        inherited_unfolded,
        budget,
    );
    branch.root_ctx_addr = root_ctx_addr;
    branch.skip_front = front_already_ran && depth == 0 && wrappers.is_empty();
    let strip_cost = before_strip - budget.remaining_work();
    if budget.remaining_work() == 0 {
        return EngineResult::Incomplete {
            reason: IncompleteReason::BudgetExhausted,
            work_used: bc_work.saturating_add(strip_cost),
            clauses_generated: bc_clauses,
        };
    }
    // On sub-branches (`depth > 0`), check constant-work `direct` before doing further
    // case splits so trivially closed cases (e.g. `X = Z0 |- X = Z0 | Y = Z0`) finish immediately.
    let mut dir_work = 0usize;
    let mut dir_clauses = 0usize;
    if depth > 0 && budget.profile != crate::engines::SearchProfile::Ground {
        let leaf = branch.leaf();
        let mut dir_rec = reconstructor.clone();
        match budget.run_capped(64, |b| crate::engines::direct::run(&leaf, b, &mut dir_rec)) {
            EngineResult::Proved {
                proof,
                work_used,
                clauses_generated,
            } => {
                *reconstructor = dir_rec;
                let total_w = bc_work.saturating_add(strip_cost).saturating_add(work_used);
                let total_c = bc_clauses.saturating_add(clauses_generated);
                return match unwind_strip(proof, wrappers, reconstructor) {
                    Ok(full_proof) => EngineResult::Proved {
                        proof: full_proof,
                        work_used: total_w,
                        clauses_generated: total_c,
                    },
                    Err(error) => EngineResult::Incomplete {
                        reason: error.reason(),
                        work_used: total_w,
                        clauses_generated: total_c,
                    },
                };
            }
            EngineResult::Incomplete {
                reason,
                work_used: dw,
                clauses_generated: dc,
            } => {
                dir_work = dw;
                dir_clauses = dc;
                if reason != IncompleteReason::BudgetExhausted {
                    branch.skip_direct = true;
                }
                if let Some(rej) = dir_rec.rejection() {
                    return EngineResult::Incomplete {
                        reason: rej,
                        work_used: bc_work.saturating_add(strip_cost).saturating_add(dw),
                        clauses_generated: bc_clauses.saturating_add(dc),
                    };
                }
                if reason.is_rejected() {
                    return EngineResult::Incomplete {
                        reason,
                        work_used: bc_work.saturating_add(strip_cost).saturating_add(dw),
                        clauses_generated: bc_clauses.saturating_add(dc),
                    };
                }
                if budget.remaining_work() == 0 {
                    return EngineResult::Incomplete {
                        reason: IncompleteReason::BudgetExhausted,
                        work_used: bc_work.saturating_add(strip_cost).saturating_add(dw),
                        clauses_generated: bc_clauses.saturating_add(dc),
                    };
                }
            }
        }
    }
    let gt = branch.work_goal.term();
    let mut already_tried_leaf = false;
    // Try to transport a local existential witness before splitting unrelated cases.
    let before = budget.remaining_work();
    let focused = locality::attempt(&branch, budget, reconstructor);
    dir_work = dir_work.saturating_add(before - budget.remaining_work());
    let cases = focused.or_else(|| branch.try_split_cases(budget, reconstructor));
    let split_cases = cases.is_some();
    let inner_res = if let Some(result) = cases {
        result
    } else {
        match gt {
            _ if extract_conj(gt).is_some() => {
                branch.split_conjunction(budget, reconstructor, root_conj_cache)
            }
            CanonicalTerm::Eq(CoreType::Prop, a, b)
                if !is_same_head_ho_prop_eq(&branch.work_ctx, a, b) =>
            {
                branch.split_iff(a, b, budget, reconstructor)
            }
            CanonicalTerm::Eq(CoreType::Set, lhs, rhs) if lhs != rhs => {
                already_tried_leaf = true;
                branch.split_set_equality(lhs, rhs, budget, reconstructor)
            }
            CanonicalTerm::App(..) | CanonicalTerm::Global(_) => {
                already_tried_leaf = true;
                branch.solve_atom(budget, reconstructor)
            }
            CanonicalTerm::Exists(ty, body) if budget.is_tier2() => {
                already_tried_leaf = true;
                branch.split_exists(ty, body, budget, reconstructor)
            }
            _ => {
                already_tried_leaf = true;
                branch.solve_leaf(budget, reconstructor)
            }
        }
    };
    // A disjunction may be irrelevant even when its branches saturate. For
    // conjunction and iff, only retry when the per-branch caps intervened.
    let inner_res = if depth == 0
        && !already_tried_leaf
        && (split_cases
            || !matches!(
                inner_res,
                EngineResult::Incomplete {
                    reason: IncompleteReason::Saturated,
                    ..
                }
            ))
        && budget.remaining_work() >= 1_024
    {
        inner_res.retry(|| {
            let mut trial = reconstructor.clone();
            let outcome = branch.solve_leaf(budget, &mut trial);
            if matches!(outcome, EngineResult::Proved { .. }) {
                *reconstructor = trial;
            }
            outcome
        })
    } else {
        inner_res
    };

    match inner_res.with_prior(
        bc_work.saturating_add(strip_cost).saturating_add(dir_work),
        bc_clauses.saturating_add(dir_clauses),
    ) {
        EngineResult::Proved {
            proof,
            work_used,
            clauses_generated,
        } => match unwind_strip(proof, wrappers, reconstructor) {
            Ok(full_proof) => EngineResult::Proved {
                proof: full_proof,
                work_used,
                clauses_generated,
            },
            Err(error) => EngineResult::Incomplete {
                reason: error.reason(),
                work_used,
                clauses_generated,
            },
        },
        incomplete => incomplete,
    }
}

pub fn run<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    reconstructor: &mut ProofReconstructor<'_, G>,
) -> EngineResult<G> {
    run_inner(problem, budget, reconstructor, None, false)
}

pub(crate) fn run_with_cache<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    reconstructor: &mut ProofReconstructor<'_, G>,
    root_conj_cache: Option<&mut RootConjCache<G>>,
) -> EngineResult<G> {
    run_inner(problem, budget, reconstructor, root_conj_cache, false)
}

pub(crate) fn run_after_front_with_cache<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    reconstructor: &mut ProofReconstructor<'_, G>,
    root_conj_cache: Option<&mut RootConjCache<G>>,
) -> EngineResult<G> {
    run_inner(problem, budget, reconstructor, root_conj_cache, true)
}

fn run_inner<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    reconstructor: &mut ProofReconstructor<'_, G>,
    mut root_conj_cache: Option<&mut RootConjCache<G>>,
    front_already_ran: bool,
) -> EngineResult<G> {
    let empty = BTreeSet::new();
    let root_ctx_addr = std::ptr::from_ref(problem.ctx) as usize;
    let mut prior_work = 0usize;
    let mut prior_clauses = 0usize;

    // Apply `Set`-DER once at the root of Tier-2/3 `goal_split` (never in Tier-1 or
    // `Compact`/`Ground` profiles) when a multi-binder definitional premise exists, so
    // all conjunct / split leaves share the simplified lemma without hurting fast Tier-1
    // `prop_inst` / `Compact` matches against the original premise.
    if !fo_leaf_only()
        && budget.is_tier2()
        && !budget.limit_expansion()
        && !matches!(
            budget.profile,
            crate::engines::SearchProfile::Compact | crate::engines::SearchProfile::Ground
        )
        && crate::engines::ho_reduce::has_set_der_premise(problem, budget.is_tier3())
    {
        let before_der = budget.remaining_work();
        let mut der_rec = reconstructor.clone();
        if let Some(rc) = root_conj_cache.as_deref() {
            if der_rec.used_premises_slice().is_empty()
                && rc.matches_rec_at(root_ctx_addr, problem.import_base, &der_rec)
            {
                rc.seed_into(&mut der_rec);
            }
        }
        let der_applied = crate::engines::ho_reduce::ho_der::apply_root_set_der(
            problem.ctx,
            problem.premises,
            budget,
            &mut der_rec,
        );
        let der_prep_work = before_der.saturating_sub(budget.remaining_work());
        if let Some(rej) = der_rec.rejection() {
            return EngineResult::Incomplete {
                reason: rej,
                work_used: der_prep_work,
                clauses_generated: 0,
            };
        }
        if let Some((der_ctx, cuts, kept)) = der_applied {
            if let Ok(der_goal) = der_ctx.scoped_term(problem.goal.term()) {
                let chosen: Vec<_> = kept.iter().map(|&ix| problem.premises[ix].clone()).collect();
                if let Ok(mut sub_rec) = der_rec
                    .with_context(&der_ctx)
                    .with_premise_subset_view(&kept, &chosen)
                {
                    let der_problem = SolverProblem {
                        ctx: &der_ctx,
                        goal: &der_goal,
                        premises: &chosen,
                        task_mode: problem.task_mode,
                        import_base: problem.import_base,
                    };
                    let res = solve_decomposed_with_backchain(
                        &der_ctx,
                        &der_goal,
                        &der_problem,
                        root_ctx_addr,
                        0,
                        0,
                        &empty,
                        &empty,
                        true,
                        root_conj_cache.as_deref_mut(),
                        false,
                        budget,
                        &mut sub_rec,
                    );
                    match res {
                        EngineResult::Proved {
                            proof,
                            work_used,
                            clauses_generated,
                        } => {
                            let total_w = der_prep_work.saturating_add(work_used);
                            der_rec.commit_context_child(sub_rec);
                            let mut full = proof;
                            for (stmt, cut_pf) in cuts.into_iter().rev() {
                                full = match der_rec
                                    .prove_imp_intro(stmt, full)
                                    .and_then(|imp| der_rec.prove_imp_elim(imp, cut_pf))
                                {
                                    Ok(next) => next,
                                    Err(err) => {
                                        return EngineResult::Incomplete {
                                            reason: err.reason(),
                                            work_used: total_w,
                                            clauses_generated,
                                        };
                                    }
                                };
                            }
                            *reconstructor = der_rec;
                            return EngineResult::Proved {
                                proof: full,
                                work_used: total_w,
                                clauses_generated,
                            };
                        }
                        EngineResult::Incomplete {
                            reason,
                            work_used,
                            clauses_generated,
                        } => {
                            let total_w = der_prep_work.saturating_add(work_used);
                            if reason.is_rejected()
                                || reason != IncompleteReason::Saturated
                                || budget.remaining_work() < 512
                            {
                                return EngineResult::Incomplete {
                                    reason,
                                    work_used: total_w,
                                    clauses_generated,
                                };
                            }
                            prior_work = total_w;
                            prior_clauses = clauses_generated;
                        }
                    }
                }
            }
        } else {
            prior_work = der_prep_work;
        }
    }

    // A local witness can close an entire structured goal before eager
    // unpacking duplicates the surrounding context across branches.
    let before = budget.remaining_work();
    if let Some(result) = locality::attempt_root(problem, budget, reconstructor) {
        return result.with_prior(prior_work, prior_clauses);
    }
    prior_work = prior_work.saturating_add(before - budget.remaining_work());

    solve_decomposed_with_backchain(
        problem.ctx,
        problem.goal,
        problem,
        root_ctx_addr,
        0,
        0,
        &empty,
        &empty,
        true,
        root_conj_cache,
        front_already_ran,
        budget,
        reconstructor,
    )
    .with_prior(prior_work, prior_clauses)
}

/// Non-recursive entry point invoked from `ho_reduce::finish` to split instantiated
/// higher-order induction hypotheses (`Base ∧ Step => Concl` or `Base => Step => Concl`)
/// into independent FO subgoals without re-entering `ho_reduce`.
pub(crate) fn run_fo_only<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    reconstructor: &mut ProofReconstructor<'_, G>,
) -> EngineResult<G> {
    let _guard = FoLeafGuard::enter();
    run(problem, budget, reconstructor)
}

#[test]
fn small_leaf_budgets_reserve_the_main_refutation() {
    use CanonicalTerm::{Eq, Global};
    let atom = Global(0u32);
    let equation = Eq(CoreType::Set, atom.clone().into(), Global(1).into());
    for (goal, ceiling) in [(&atom, 512), (&equation, 1536)] {
        for n in 0..=16_384 {
            let share = instantiation_share(goal, n);
            assert!(share <= n - share);
            if n >= 512 {
                assert_eq!(share, (n / 8).clamp(256, ceiling));
            }
        }
        assert_eq!(instantiation_share(goal, 1), 0);
        assert_eq!(instantiation_share(goal, usize::MAX), ceiling);
    }
}

#[cfg(test)]
mod r37a_tests {
    use super::*;
    use crate::{PremiseSource, SolverBudget, SolverPremise, SolverTaskMode};
    use felix_core::{checked_foundation, GlobalTyping};
    use felix_kernel::replay_derivation;

    #[test]
    fn tier2_large_hyps_compound_set_eq_leaf_retains_prop_inst_and_replays() {
        let s2s = CoreType::arrow(CoreType::Set, CoreType::Set);
        let gt = GlobalTyping::from_lookup(move |id: &u32| match *id {
            1 => Some(s2s.clone()), // f : Set -> Set
            2..=10 => Some(CoreType::Set),
            100..=150 => Some(CoreType::Prop),
            _ => None,
        });
        let mut ctx = ProofContext::root(checked_foundation().unwrap(), gt);
        // Add 34 unrelated hypotheses (`hyps.len() >= 32`).
        for id in 100u32..134u32 {
            let h = ctx.scoped_term(&CanonicalTerm::Global(id)).unwrap();
            ctx = ctx.extend_hypothesis(h);
        }
        let f = |x| CanonicalTerm::app(CanonicalTerm::Global(1), x);
        let eq_s = |a, b| CanonicalTerm::eq_term(CoreType::Set, a, b);
        // Premise: ∀x:Set. ∀y:Set. (x = y) => f(x) = f(y) + ground eq `2 = 3`.
        let p_eq = ctx
            .scoped_term(&eq_s(CanonicalTerm::Global(2), CanonicalTerm::Global(3)))
            .unwrap()
            .close()
            .unwrap();
        // Premise 1: ∀x:Set. f(x) = f(x) is trivial, so make `prop_inst` prove a 2-step chain:
        // `∀x. f(x) = g(x)` style: `∀x:Set. f(f(x)) = f(x)` with goal `f(f(2)) = f(3)`.
        let p_idem = ctx
            .scoped_term(&CanonicalTerm::forall(
                CoreType::Set,
                eq_s(f(f(CanonicalTerm::Bound(0))), f(CanonicalTerm::Bound(0))),
            ))
            .unwrap()
            .close()
            .unwrap();
        let prems = [
            SolverPremise {
                name: "a_eq_b",
                fact: &p_eq,
                source: PremiseSource::Imported,
            },
            SolverPremise {
                name: "f_idem",
                fact: &p_idem,
                source: PremiseSource::Imported,
            },
        ];
        let goal_term = eq_s(f(f(CanonicalTerm::Global(2))), f(CanonicalTerm::Global(3)));
        let goal = ctx.scoped_term(&goal_term).unwrap();
        let problem = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &prems,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        assert!(ctx.hypotheses().len() >= 32);
        assert_eq!(
            instantiation_share(&goal_term, 16_384),
            1_536,
            "Tier-2 compound Eq(Set) leaf must retain full 1536 prop_inst share"
        );

        let mut b = BudgetTracker::new_tier2(SolverBudget {
            max_work: 4_096,
            ..Default::default()
        });
        let mut rec = ProofReconstructor::new(&ctx, &prems, 0, 4_096);
        let EngineResult::Proved { proof, .. } = solve_leaf(&problem, &mut b, &mut rec) else {
            panic!("Tier-2 leaf with >= 32 hyps and compound Eq(Set) must retain prop_inst and prove");
        };
        let used = rec.into_used_premises();
        let imports: Vec<_> = used.iter().map(|&i| prems[i].fact.clone()).collect();
        let rep = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &imports,
            ctx.types(),
            ctx.hypotheses(),
            proof.derivation(),
        )
        .expect("kernel replay must succeed");
        assert_eq!(rep.term(), goal.term());
    }

    #[test]
    fn small_tier1_residual_exists_leaf_skips_recursive_prop_inst_and_replays() {
        let s2p = CoreType::arrow(CoreType::Set, CoreType::Prop);
        let s2s = CoreType::arrow(CoreType::Set, CoreType::Set);
        let gt = GlobalTyping::from_lookup(move |id: &u32| match *id {
            1 => Some(CoreType::Set), // a : Set
            2 => Some(s2s.clone()),   // f : Set -> Set
            3 | 4 | 5 => Some(s2p.clone()), // P, Q, R : Set -> Prop
            _ => None,
        });
        let ctx = ProofContext::root(checked_foundation().unwrap(), gt);
        let p = |x| CanonicalTerm::app(CanonicalTerm::Global(3), x);
        let q = |x| CanonicalTerm::app(CanonicalTerm::Global(4), x);
        let r = |x| CanonicalTerm::app(CanonicalTerm::Global(5), x);
        let f = |x| CanonicalTerm::app(CanonicalTerm::Global(2), x);

        let p0 = ctx
            .scoped_term(&r(CanonicalTerm::Global(1)))
            .unwrap()
            .close()
            .unwrap();
        let p1 = ctx
            .scoped_term(&CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::imp(
                    r(CanonicalTerm::Bound(0)),
                    CanonicalTerm::and(p(f(CanonicalTerm::Bound(0))), q(f(CanonicalTerm::Bound(0)))),
                ),
            ))
            .unwrap()
            .close()
            .unwrap();
        let prems = [
            SolverPremise {
                name: "r_a",
                fact: &p0,
                source: PremiseSource::Imported,
            },
            SolverPremise {
                name: "r_imp_pq",
                fact: &p1,
                source: PremiseSource::Imported,
            },
        ];
        // Residual existential leaf under small Tier-1 budget (`<= 1536`).
        let goal_term = CanonicalTerm::exists(
            CoreType::Set,
            CanonicalTerm::and(p(CanonicalTerm::Bound(0)), q(CanonicalTerm::Bound(0))),
        );
        let goal = ctx.scoped_term(&goal_term).unwrap();
        let problem = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &prems,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let mut b = BudgetTracker::new(SolverBudget {
            max_work: 1_200,
            ..Default::default()
        });
        let mut rec = ProofReconstructor::new(&ctx, &prems, 0, 4_096);
        let EngineResult::Proved {
            proof, work_used, ..
        } = run(&problem, &mut b, &mut rec)
        else {
            panic!("small Tier-1 residual Exists leaf must skip recursive prop_inst and prove via superposition");
        };
        assert!(
            work_used < 600,
            "expected fast superposition close without prop_inst recursion, used {work_used}"
        );
        let used = rec.into_used_premises();
        let imports: Vec<_> = used.iter().map(|&i| prems[i].fact.clone()).collect();
        let rep = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &imports,
            ctx.types(),
            ctx.hypotheses(),
            proof.derivation(),
        )
        .expect("kernel replay must succeed");
        assert_eq!(rep.term(), goal.term());
    }

    #[test]
    fn r40a_dead_end_unguarded_iff_unfold_prioritizes_solve_leaf_and_replays() {
        let s2p = CoreType::arrow(CoreType::Set, CoreType::Prop);
        let gt = GlobalTyping::from_lookup(move |id: &u32| match *id {
            1 => Some(CoreType::Set),             // a : Set
            2 | 3 | 4 | 5 => Some(s2p.clone()),   // P, R, Q, DeadGlobal : Set -> Prop
            _ => None,
        });
        let root = ProofContext::root(checked_foundation().unwrap(), gt);
        let p = |x| CanonicalTerm::app(CanonicalTerm::Global(2), x);
        let r = |x| CanonicalTerm::app(CanonicalTerm::Global(3), x);
        let q = |x| CanonicalTerm::app(CanonicalTerm::Global(4), x);
        let dead = |x| CanonicalTerm::app(CanonicalTerm::Global(5), x);
        let a = CanonicalTerm::Global(1);

        // Premise 0: `∀x:Set. P(x) <=> (DeadGlobal(x) ∧ Q(x))` where `DeadGlobal` occurs nowhere else.
        let p_def = root
            .scoped_term(&CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::eq_term(
                    CoreType::Prop,
                    p(CanonicalTerm::Bound(0)),
                    CanonicalTerm::and(dead(CanonicalTerm::Bound(0)), q(CanonicalTerm::Bound(0))),
                ),
            ))
            .unwrap()
            .close()
            .unwrap();
        // Premise 1: `∀x:Set. R(x) => P(x)`.
        let p_rule = root
            .scoped_term(&CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::imp(r(CanonicalTerm::Bound(0)), p(CanonicalTerm::Bound(0))),
            ))
            .unwrap()
            .close()
            .unwrap();
        let h_ra = root.scoped_term(&r(a.clone())).unwrap();
        let ctx = root.extend_hypothesis(h_ra);
        let goal = ctx.scoped_term(&p(a)).unwrap();
        let prems = [
            SolverPremise {
                name: "dead_end_def",
                fact: &p_def,
                source: PremiseSource::Imported,
            },
            SolverPremise {
                name: "r_imp_p",
                fact: &p_rule,
                source: PremiseSource::Imported,
            },
        ];
        let problem = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &prems,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let mut b = BudgetTracker::new_tier2(SolverBudget {
            max_work: 2_048,
            ..Default::default()
        });
        let mut rec = ProofReconstructor::new(&ctx, &prems, 0, 4_096);
        let EngineResult::Proved {
            proof, work_used, ..
        } = run(&problem, &mut b, &mut rec)
        else {
            panic!("dead-end UnguardedIff unfold must prioritize solve_leaf and prove P(a)");
        };
        assert!(
            work_used < 500,
            "solve_leaf-first on dead-end unfold should close rapidly, used {work_used}"
        );
        let used = rec.into_used_premises();
        let imports: Vec<_> = used.iter().map(|&i| prems[i].fact.clone()).collect();
        let rep = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &imports,
            ctx.types(),
            ctx.hypotheses(),
            proof.derivation(),
        )
        .expect("kernel replay must succeed");
        assert_eq!(rep.term(), goal.term());
    }

    #[test]
    fn r40a_case_split_bound_eq_substitutes_into_goal_and_replays() {
        let ss2p = CoreType::arrow(CoreType::Set, CoreType::arrow(CoreType::Set, CoreType::Prop));
        let gt = GlobalTyping::from_lookup(move |id: &u32| match *id {
            1 => Some(ss2p.clone()), // P : Set -> Set -> Prop
            _ => None,
        });
        let root = ProofContext::root(checked_foundation().unwrap(), gt)
            .extend_binder(CoreType::Set) // Bound(3) = c5
            .extend_binder(CoreType::Set) // Bound(2) = c6
            .extend_binder(CoreType::Set) // Bound(1) = c8
            .extend_binder(CoreType::Set); // Bound(0) = c9
        let p = |x, y| CanonicalTerm::app(CanonicalTerm::app(CanonicalTerm::Global(1), x), y);
        let eq_s = |x, y| CanonicalTerm::eq_term(CoreType::Set, x, y);
        let c5 = CanonicalTerm::Bound(3);
        let c6 = CanonicalTerm::Bound(2);
        let c8 = CanonicalTerm::Bound(1);
        let c9 = CanonicalTerm::Bound(0);
        let mut ctx = root;
        for h_term in [
            CanonicalTerm::or(eq_s(c9.clone(), c5.clone()), eq_s(c9.clone(), c6.clone())),
            CanonicalTerm::or(eq_s(c8.clone(), c5.clone()), eq_s(c8.clone(), c6.clone())),
            p(c5.clone(), c5.clone()),
            p(c5.clone(), c6.clone()),
            p(c6.clone(), c5.clone()),
            p(c6.clone(), c6.clone()),
        ] {
            let h = ctx.scoped_term(&h_term).unwrap();
            ctx = ctx.extend_hypothesis(h);
        }
        let goal = ctx.scoped_term(&p(c8, c9)).unwrap();
        let problem = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &[],
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let mut b = BudgetTracker::new(SolverBudget {
            max_work: 2_048,
            ..Default::default()
        });
        let mut rec = ProofReconstructor::new(&ctx, &[], 0, 4_096);
        let EngineResult::Proved {
            proof,
            clauses_generated,
            ..
        } = run(&problem, &mut b, &mut rec)
        else {
            panic!("2x2 case-split Bound=Bound GoalSubstEq must prove P(c8, c9)");
        };
        assert_eq!(
            clauses_generated, 0,
            "case-split GoalSubstEq should close all 4 leaves via direct with 0 clauses"
        );
        let rep = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &[],
            ctx.types(),
            ctx.hypotheses(),
            proof.derivation(),
        )
        .expect("kernel replay must succeed");
        assert_eq!(rep.term(), goal.term());
    }

    #[test]
    fn r40a_tier1_zero_clause_depth5_structural_split_proves_in_tier1() {
        let gt = GlobalTyping::from_lookup(|_: &u32| Some(CoreType::Prop));
        let mut ctx = ProofContext::root(checked_foundation().unwrap(), gt);
        let g = |id| CanonicalTerm::Global(id);
        // 4 nested disjunctions (`depth 0 -> 1 -> 2 -> 3 -> 4`) where every leaf closes via direct.
        // Tier-1 previously stopped at MAX_SPLIT_DEPTH = 3; with 0 clauses generated, depth 5 closes in Tier-1!
        for i in 0..4u32 {
            let h = ctx
                .scoped_term(&CanonicalTerm::or(g(10 + i), g(20 + i)))
                .unwrap();
            ctx = ctx.extend_hypothesis(h);
        }
        // Goal: `g(10) | g(20) => ...` — simpler: 4-way nested implication/conjunction or
        // `((g10 & g11 & g12 & g13) | g20 | g21 | g22 | g23)` — use exact `And` of 4 hyps:
        let goal_t = CanonicalTerm::or(
            g(20),
            CanonicalTerm::or(
                g(21),
                CanonicalTerm::or(
                    g(22),
                    CanonicalTerm::or(
                        g(23),
                        CanonicalTerm::and(
                            CanonicalTerm::and(g(10), g(11)),
                            CanonicalTerm::and(g(12), g(13)),
                        ),
                    ),
                ),
            ),
        );
        let goal = ctx.scoped_term(&goal_t).unwrap();
        let problem = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &[],
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let mut b = BudgetTracker::new(SolverBudget::default());
        let mut rec = ProofReconstructor::new(&ctx, &[], 0, 8_192);
        let EngineResult::Proved {
            proof,
            clauses_generated,
            ..
        } = run(&problem, &mut b, &mut rec)
        else {
            panic!("Tier-1 zero-clause depth-5 structural split must prove depth-4 Or tree");
        };
        assert_eq!(clauses_generated, 0);
        let rep = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &[],
            ctx.types(),
            ctx.hypotheses(),
            proof.derivation(),
        )
        .expect("kernel replay must succeed");
        assert_eq!(rep.term(), goal.term());
    }

    #[test]
    fn r41a_cases_defers_goal_disconnected_or_hyp_behind_setext_and_splits_connected_or_hyp() {
        use felix_core::{CoreIntrinsicTag, FoundationAxiomTag};
        let s2p = CoreType::arrow(CoreType::Set, CoreType::Prop);
        let gt = GlobalTyping::from_lookup(move |id: &u32| match *id {
            1..=4 => Some(s2p.clone()), // P, Q1, Q2, Q3 : Set -> Prop
            _ => None,
        });
        let base = ProofContext::root(checked_foundation().unwrap(), gt);
        let mem = |x, s| {
            CanonicalTerm::app(
                CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member), x),
                s,
            )
        };
        let eq_s = |a, b| CanonicalTerm::eq_term(CoreType::Set, a, b);
        let p = |x| CanonicalTerm::app(CanonicalTerm::Global(1), x);
        let q1 = |x| CanonicalTerm::app(CanonicalTerm::Global(2), x);
        let q2 = |x| CanonicalTerm::app(CanonicalTerm::Global(3), x);
        let q3 = |x| CanonicalTerm::app(CanonicalTerm::Global(4), x);

        // Part A: 4 irrelevant 3-way goal-disconnected `Or` hypotheses
        // over `d0..d3` (Bound(2..=5)) + goal `A = B` (`Bound(1) = Bound(0)`) with `SetExtensionality`
        // + direct membership equivalences `∀x. x ∈ A => x ∈ B` and `∀x. x ∈ B => x ∈ A`.
        // Without deferring goal-disconnected `Or` hyps behind `SetExt` AND trying `solve_leaf`
        // first at `depth > 0`, 4× 3-way disconnected splits multiply into `3^4 = 81` branches!
        let mut ctx = base
            .clone()
            .extend_binder(CoreType::Set) // Bound(5) = d3
            .extend_binder(CoreType::Set) // Bound(4) = d2
            .extend_binder(CoreType::Set) // Bound(3) = d1
            .extend_binder(CoreType::Set) // Bound(2) = d0
            .extend_binder(CoreType::Set) // Bound(1) = A
            .extend_binder(CoreType::Set); // Bound(0) = B
        for d_idx in 2..=5usize {
            let dis = CanonicalTerm::or(
                CanonicalTerm::or(q1(CanonicalTerm::Bound(d_idx)), q2(CanonicalTerm::Bound(d_idx))),
                q3(CanonicalTerm::Bound(d_idx)),
            );
            let h = ctx.scoped_term(&dis).unwrap();
            ctx = ctx.extend_hypothesis(h);
        }
        let h_ab = ctx
            .scoped_term(&CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::imp(
                    mem(CanonicalTerm::Bound(0), CanonicalTerm::Bound(2)),
                    mem(CanonicalTerm::Bound(0), CanonicalTerm::Bound(1)),
                ),
            ))
            .unwrap();
        let h_ba = ctx
            .scoped_term(&CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::imp(
                    mem(CanonicalTerm::Bound(0), CanonicalTerm::Bound(1)),
                    mem(CanonicalTerm::Bound(0), CanonicalTerm::Bound(2)),
                ),
            ))
            .unwrap();
        ctx = ctx.extend_hypothesis(h_ab).extend_hypothesis(h_ba);
        let ext_tag = FoundationAxiomTag::SetExtensionality;
        let ext_fact = ctx
            .foundation()
            .axiom_frozen(ext_tag)
            .clone()
            .eliminate_void::<u32>();
        let prems = [SolverPremise {
            name: "setext",
            fact: &ext_fact,
            source: PremiseSource::Foundation(ext_tag),
        }];
        let goal = ctx
            .scoped_term(&eq_s(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)))
            .unwrap();
        let problem = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &prems,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let mut b = BudgetTracker::new_tier2(SolverBudget {
            max_work: 4_096,
            ..Default::default()
        });
        let mut rec = ProofReconstructor::new(&ctx, &prems, 0, 8_192);
        let EngineResult::Proved {
            proof, work_used, ..
        } = run(&problem, &mut b, &mut rec)
        else {
            panic!("SetExt with 4 disconnected 3-way Or hyps must defer them and prove fast");
        };
        assert!(
            work_used < 1_500,
            "deferring goal-disconnected Or hyps should avoid 3^4 branching, used {work_used}"
        );
        let used = rec.into_used_premises();
        let imports: Vec<_> = used.iter().map(|&i| prems[i].fact.clone()).collect();
        let rep = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &imports,
            ctx.types(),
            ctx.hypotheses(),
            proof.derivation(),
        )
        .expect("kernel replay must succeed");
        assert_eq!(rep.term(), goal.term());

        // Part B: Goal-connected local `Or` hypothesis `x = a ∨ x = b` alongside a disconnected
        // `Or` hypothesis STILL splits the goal-connected one immediately and replays cleanly!
        let mut ctx2 = base
            .extend_binder(CoreType::Set) // Bound(3) = d_unrel
            .extend_binder(CoreType::Set) // Bound(2) = a
            .extend_binder(CoreType::Set) // Bound(1) = b
            .extend_binder(CoreType::Set); // Bound(0) = x
        for h_t in [
            CanonicalTerm::or(q1(CanonicalTerm::Bound(3)), q2(CanonicalTerm::Bound(3))),
            CanonicalTerm::or(
                eq_s(CanonicalTerm::Bound(0), CanonicalTerm::Bound(2)),
                eq_s(CanonicalTerm::Bound(0), CanonicalTerm::Bound(1)),
            ),
            p(CanonicalTerm::Bound(2)),
            p(CanonicalTerm::Bound(1)),
        ] {
            let h = ctx2.scoped_term(&h_t).unwrap();
            ctx2 = ctx2.extend_hypothesis(h);
        }
        let goal2 = ctx2.scoped_term(&p(CanonicalTerm::Bound(0))).unwrap();
        let prob2 = SolverProblem {
            ctx: &ctx2,
            goal: &goal2,
            premises: &[],
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let mut b2 = BudgetTracker::new(SolverBudget {
            max_work: 2_048,
            ..Default::default()
        });
        let mut rec2 = ProofReconstructor::new(&ctx2, &[], 0, 4_096);
        let EngineResult::Proved {
            proof: pf2,
            clauses_generated: c2,
            ..
        } = run(&prob2, &mut b2, &mut rec2)
        else {
            panic!("goal-connected Or hyp must still split ahead of disconnected Or hyp");
        };
        assert_eq!(
            c2, 0,
            "splitting goal-connected x=a|x=b should close both leaves in 0 clauses"
        );
        let rep2 = replay_derivation(
            ctx2.foundation(),
            ctx2.global_typing(),
            &[],
            ctx2.types(),
            ctx2.hypotheses(),
            pf2.derivation(),
        )
        .expect("kernel replay must succeed");
        assert_eq!(rep2.term(), goal2.term());
    }

    #[test]
    fn r41a_strip_unfolds_guarded_iff_hypothesis_and_replays() {
        use felix_core::CoreIntrinsicTag;
        let s2s = CoreType::arrow(CoreType::Set, CoreType::Set);
        let ss2s = CoreType::arrow(CoreType::Set, s2s.clone());
        let s2p = CoreType::arrow(CoreType::Set, CoreType::Prop);
        let gt = GlobalTyping::from_lookup(move |id: &u32| match *id {
            1 | 2 => Some(s2p.clone()), // g_ok1, g_ok2 : Set -> Prop
            3 | 4 => Some(s2s.clone()), // ran, dom : Set -> Set
            5 => Some(ss2s.clone()),    // app : Set -> Set -> Set
            _ => None,
        });
        let base = ProofContext::root(checked_foundation().unwrap(), gt);
        let mem = |x, s| {
            CanonicalTerm::app(
                CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member), x),
                s,
            )
        };
        let g1 = |f| CanonicalTerm::app(CanonicalTerm::Global(1), f);
        let g2 = |f| CanonicalTerm::app(CanonicalTerm::Global(2), f);
        let ran = |f| CanonicalTerm::app(CanonicalTerm::Global(3), f);
        let dom = |f| CanonicalTerm::app(CanonicalTerm::Global(4), f);
        let app = |f, x| CanonicalTerm::app(CanonicalTerm::app(CanonicalTerm::Global(5), f), x);
        let eq_s = |a, b| CanonicalTerm::eq_term(CoreType::Set, a, b);

        // Guarded biconditional (`fun_ran_iff` shape):
        //   ∀f y. (g1(f) ∧ g2(f)) => (y ∈ ran(f) <=> ∃x. x ∈ dom(f) ∧ app(f, x) = y)
        let fun_ran_iff = base
            .scoped_term(&CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::forall(
                    CoreType::Set,
                    CanonicalTerm::imp(
                        CanonicalTerm::and(g1(CanonicalTerm::Bound(1)), g2(CanonicalTerm::Bound(1))),
                        CanonicalTerm::eq_term(
                            CoreType::Prop,
                            mem(CanonicalTerm::Bound(0), ran(CanonicalTerm::Bound(1))),
                            CanonicalTerm::exists(
                                CoreType::Set,
                                CanonicalTerm::and(
                                    mem(CanonicalTerm::Bound(0), dom(CanonicalTerm::Bound(2))),
                                    eq_s(
                                        app(CanonicalTerm::Bound(2), CanonicalTerm::Bound(0)),
                                        CanonicalTerm::Bound(1),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ))
            .unwrap()
            .close()
            .unwrap();
        let prems = [SolverPremise {
            name: "fun_ran_iff",
            fact: &fun_ran_iff,
            source: PremiseSource::Imported,
        }];
        let mut ctx = base
            .extend_binder(CoreType::Set) // Bound(2) = B
            .extend_binder(CoreType::Set) // Bound(1) = f
            .extend_binder(CoreType::Set); // Bound(0) = y
        for h_t in [
            g1(CanonicalTerm::Bound(1)),
            g2(CanonicalTerm::Bound(1)),
            CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::imp(
                    mem(CanonicalTerm::Bound(0), dom(CanonicalTerm::Bound(2))),
                    mem(
                        app(CanonicalTerm::Bound(2), CanonicalTerm::Bound(0)),
                        CanonicalTerm::Bound(3),
                    ),
                ),
            ),
            mem(CanonicalTerm::Bound(0), ran(CanonicalTerm::Bound(1))),
        ] {
            let h = ctx.scoped_term(&h_t).unwrap();
            ctx = ctx.extend_hypothesis(h);
        }
        let goal = ctx
            .scoped_term(&mem(CanonicalTerm::Bound(0), CanonicalTerm::Bound(2)))
            .unwrap();
        let problem = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &prems,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let mut b = BudgetTracker::new_tier2(SolverBudget {
            max_work: 4_096,
            ..Default::default()
        });
        let mut rec = ProofReconstructor::new(&ctx, &prems, 0, 8_192);
        let EngineResult::Proved {
            proof, work_used, ..
        } = run(&problem, &mut b, &mut rec)
        else {
            panic!("Tier-2 strip must unfold GuardedIff hypothesis y ∈ ran(f) and prove y ∈ B");
        };
        assert!(
            work_used < 500,
            "guarded hypothesis unfolding should prove y ∈ B rapidly, used {work_used}"
        );
        let used = rec.into_used_premises();
        let imports: Vec<_> = used.iter().map(|&i| prems[i].fact.clone()).collect();
        let rep = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &imports,
            ctx.types(),
            ctx.hypotheses(),
            proof.derivation(),
        )
        .expect("kernel replay must succeed");
        assert_eq!(rep.term(), goal.term());
    }

    #[test]
    fn r42a_rules_non_dead_end_guarded_horn_outranks_dead_end_unguarded_iff_and_replays() {
        use felix_core::CoreIntrinsicTag;
        let s2s = CoreType::arrow(CoreType::Set, CoreType::Set);
        let ss2s = CoreType::arrow(CoreType::Set, s2s.clone());
        let s2p = CoreType::arrow(CoreType::Set, CoreType::Prop);
        let gt = GlobalTyping::from_lookup(move |id: &u32| match *id {
            1 | 2 => Some(ss2s.clone()), // funs, DeadGlobal : Set -> Set -> Set
            3 => Some(s2p.clone()),      // is_func : Set -> Prop
            4 => Some(ss2s.clone()),     // app : Set -> Set -> Set
            5..=7 => Some(CoreType::Set), // f_c, A_c, B_c : Set
            _ => None,
        });
        let base = ProofContext::root(checked_foundation().unwrap(), gt);
        let mem = |x, s| {
            CanonicalTerm::app(
                CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member), x),
                s,
            )
        };
        let funs = |a, b| CanonicalTerm::app(CanonicalTerm::app(CanonicalTerm::Global(1), a), b);
        let dead = |a, b| CanonicalTerm::app(CanonicalTerm::app(CanonicalTerm::Global(2), a), b);
        let is_fn = |f| CanonicalTerm::app(CanonicalTerm::Global(3), f);
        let app = |f, x| CanonicalTerm::app(CanonicalTerm::app(CanonicalTerm::Global(4), f), x);
        let fc = CanonicalTerm::Global(5);
        let ac = CanonicalTerm::Global(6);
        let bc = CanonicalTerm::Global(7);

        // Premise 0 (`funs` shape): UnguardedIff introducing DeadGlobal (occurs nowhere else).
        let p_dead_iff = base
            .scoped_term(&CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::forall(
                    CoreType::Set,
                    CanonicalTerm::forall(
                        CoreType::Set,
                        CanonicalTerm::eq_term(
                            CoreType::Prop,
                            mem(CanonicalTerm::Bound(0), funs(CanonicalTerm::Bound(2), CanonicalTerm::Bound(1))),
                            CanonicalTerm::and(
                                mem(CanonicalTerm::Bound(0), dead(CanonicalTerm::Bound(2), CanonicalTerm::Bound(1))),
                                is_fn(CanonicalTerm::Bound(0)),
                            ),
                        ),
                    ),
                ),
            ))
            .unwrap()
            .close()
            .unwrap();
        // Premise 1 (`funs_intro` shape): clean GuardedHorn at same specificity = 2.
        let p_clean_horn = base
            .scoped_term(&CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::forall(
                    CoreType::Set,
                    CanonicalTerm::forall(
                        CoreType::Set,
                        CanonicalTerm::imp(
                            CanonicalTerm::and(
                                is_fn(CanonicalTerm::Bound(2)),
                                CanonicalTerm::forall(
                                    CoreType::Set,
                                    CanonicalTerm::imp(
                                        mem(CanonicalTerm::Bound(0), CanonicalTerm::Bound(2)),
                                        mem(
                                            app(CanonicalTerm::Bound(3), CanonicalTerm::Bound(0)),
                                            CanonicalTerm::Bound(1),
                                        ),
                                    ),
                                ),
                            ),
                            mem(
                                CanonicalTerm::Bound(2),
                                funs(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                            ),
                        ),
                    ),
                ),
            ))
            .unwrap()
            .close()
            .unwrap();
        let prems = [
            SolverPremise {
                name: "funs_dead_iff",
                fact: &p_dead_iff,
                source: PremiseSource::Imported,
            },
            SolverPremise {
                name: "funs_clean_intro",
                fact: &p_clean_horn,
                source: PremiseSource::Imported,
            },
        ];
        let mut ctx = base;
        for h_t in [
            is_fn(fc.clone()),
            CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::imp(
                    mem(CanonicalTerm::Bound(0), ac.clone()),
                    mem(app(fc.clone(), CanonicalTerm::Bound(0)), bc.clone()),
                ),
            ),
        ] {
            let h = ctx.scoped_term(&h_t).unwrap();
            ctx = ctx.extend_hypothesis(h);
        }
        let goal = ctx.scoped_term(&mem(fc, funs(ac, bc))).unwrap();
        let problem = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &prems,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let best = find_best_goal_pred_def(&ctx, goal.term(), &problem, true)
            .expect("must find a goal pred def");
        assert!(
            !best.is_dead_end && matches!(best.source, ExtSource::Premise(1)),
            "clean GuardedHorn (Premise 1) must outrank dead-end UnguardedIff (Premise 0), got {:?}",
            best.source
        );
        let mut b = BudgetTracker::new_tier2(SolverBudget {
            max_work: 4_096,
            ..Default::default()
        });
        let mut rec = ProofReconstructor::new(&ctx, &prems, 0, 8_192);
        let EngineResult::Proved {
            proof, work_used, ..
        } = run(&problem, &mut b, &mut rec)
        else {
            panic!("goal_split must prove via clean GuardedHorn");
        };
        assert!(work_used < 500, "clean GuardedHorn unfold should close fast, used {work_used}");
        let used = rec.into_used_premises();
        let imports: Vec<_> = used.iter().map(|&i| prems[i].fact.clone()).collect();
        let rep = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &imports,
            ctx.types(),
            ctx.hypotheses(),
            proof.derivation(),
        )
        .expect("kernel replay must succeed");
        assert_eq!(rep.term(), goal.term());
    }

    #[test]
    fn r42a_dead_end_global_survives_hyp_unfold_and_guarded_horn_orders_atomic_before_quant() {
        use felix_core::{checked_foundation, CoreIntrinsicTag, GlobalTyping};
        use felix_kernel::replay_derivation;

        let s_to_s = CoreType::arrow(CoreType::Set, CoreType::Set);
        let ss_to_s = CoreType::arrow(CoreType::Set, s_to_s.clone());
        let s_to_p = CoreType::arrow(CoreType::Set, CoreType::Prop);
        let gt = GlobalTyping::from_lookup(move |g: &u32| match *g {
            1 | 2 | 4 => Some(ss_to_s.clone()), // 1=funs, 2=rels(dead-end), 4=app
            3 => Some(s_to_p.clone()),          // 3=is_fn
            5 => Some(s_to_s.clone()),          // 5=dom
            10..=15 => Some(CoreType::Set),     // f, A, B, g_other, C, D
            _ => None,
        });
        let base = ProofContext::root(checked_foundation().unwrap(), gt);
        let mem = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
            CanonicalTerm::app(
                CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member), x),
                y,
            )
        };
        let funs = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
            CanonicalTerm::app(CanonicalTerm::app(CanonicalTerm::Global(1), a), b)
        };
        let rels = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
            CanonicalTerm::app(CanonicalTerm::app(CanonicalTerm::Global(2), a), b)
        };
        let is_fn = |x: CanonicalTerm<u32>| CanonicalTerm::app(CanonicalTerm::Global(3), x);
        let app = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
            CanonicalTerm::app(CanonicalTerm::app(CanonicalTerm::Global(4), f), x)
        };
        let dom = |f: CanonicalTerm<u32>| CanonicalTerm::app(CanonicalTerm::Global(5), f);
        let fc = CanonicalTerm::Global(10);
        let ac = CanonicalTerm::Global(11);
        let bc = CanonicalTerm::Global(12);
        let gc = CanonicalTerm::Global(13);
        let cc = CanonicalTerm::Global(14);
        let dc = CanonicalTerm::Global(15);

        // Premise 0: dead-end `funs` iff introducing `rels` (Global(2)).
        let p_dead_iff = base
            .scoped_term(&CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::forall(
                    CoreType::Set,
                    CanonicalTerm::forall(
                        CoreType::Set,
                        CanonicalTerm::eq_term(
                            CoreType::Prop,
                            mem(
                                CanonicalTerm::Bound(2),
                                funs(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                            ),
                            CanonicalTerm::and(
                                mem(
                                    CanonicalTerm::Bound(2),
                                    rels(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                                ),
                                is_fn(CanonicalTerm::Bound(2)),
                            ),
                        ),
                    ),
                ),
            ))
            .unwrap()
            .close()
            .unwrap();
        // Premise 1: clean 2-guard `GuardedHorn` with quantified guard FIRST and atomic
        // equality guard `A = dom(f)` SECOND (mirroring `funs_intro`).
        let p_clean_horn = base
            .scoped_term(&CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::forall(
                    CoreType::Set,
                    CanonicalTerm::forall(
                        CoreType::Set,
                        CanonicalTerm::imp(
                            CanonicalTerm::and(
                                is_fn(CanonicalTerm::Bound(2)),
                                CanonicalTerm::forall(
                                    CoreType::Set,
                                    CanonicalTerm::imp(
                                        mem(
                                            CanonicalTerm::Bound(0),
                                            dom(CanonicalTerm::Bound(3)),
                                        ),
                                        mem(
                                            app(CanonicalTerm::Bound(3), CanonicalTerm::Bound(0)),
                                            CanonicalTerm::Bound(1),
                                        ),
                                    ),
                                ),
                            ),
                            CanonicalTerm::imp(
                                CanonicalTerm::eq_term(
                                    CoreType::Set,
                                    CanonicalTerm::Bound(1),
                                    dom(CanonicalTerm::Bound(2)),
                                ),
                                mem(
                                    CanonicalTerm::Bound(2),
                                    funs(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                                ),
                            ),
                        ),
                    ),
                ),
            ))
            .unwrap()
            .close()
            .unwrap();
        let prems = [
            SolverPremise {
                name: "funs_dead_iff",
                fact: &p_dead_iff,
                source: PremiseSource::Imported,
            },
            SolverPremise {
                name: "funs_clean_intro",
                fact: &p_clean_horn,
                source: PremiseSource::Imported,
            },
        ];
        // Include an unrelated `gc ∈ funs(cc, dc)` hyp so `strip::HypUnfoldDef` unfolds it via
        // Premise 0, inserting `rels(cc, dc)` into `work_ctx` before `unfold_predicate` runs!
        let mut ctx = base;
        for h_t in [
            mem(gc, funs(cc, dc)),
            is_fn(fc.clone()),
            CanonicalTerm::eq_term(CoreType::Set, ac.clone(), dom(fc.clone())),
            CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::imp(
                    mem(CanonicalTerm::Bound(0), ac.clone()),
                    mem(app(fc.clone(), CanonicalTerm::Bound(0)), bc.clone()),
                ),
            ),
        ] {
            let h = ctx.scoped_term(&h_t).unwrap();
            ctx = ctx.extend_hypothesis(h);
        }
        let goal = ctx.scoped_term(&mem(fc, funs(ac, bc))).unwrap();
        let problem = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &prems,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let mut b = BudgetTracker::new_tier2(SolverBudget {
            max_work: 4_096,
            ..Default::default()
        });
        let mut rec = ProofReconstructor::new(&ctx, &prems, 0, 8_192);
        let EngineResult::Proved {
            proof, work_used, ..
        } = run(&problem, &mut b, &mut rec)
        else {
            panic!("goal_split must prove via GuardedHorn even after HypUnfoldDef introduces rels");
        };
        assert!(
            work_used < 800,
            "reordered GuardedHorn must close cleanly, used {work_used}"
        );
        let used = rec.into_used_premises();
        let imports: Vec<_> = used.iter().map(|&i| prems[i].fact.clone()).collect();
        let rep = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &imports,
            ctx.types(),
            ctx.hypotheses(),
            proof.derivation(),
        )
        .expect("kernel replay must succeed");
        assert_eq!(rep.term(), goal.term());
    }

    #[test]
    fn r43a_strictly_inert_abs_fof_leaf_runs_direct_superposition_in_tier1_and_replays() {
        use felix_core::{checked_foundation, GlobalTyping};
        use felix_kernel::replay_derivation;

        let s2s = CoreType::arrow(CoreType::Set, CoreType::Set);
        let ho_s = CoreType::arrow(s2s.clone(), CoreType::Set);
        let s2p = CoreType::arrow(CoreType::Set, CoreType::Prop);
        let gt = GlobalTyping::from_lookup(move |g: &u32| match *g {
            1..=4 => Some(CoreType::Set),
            10 => Some(ho_s.clone()), // opaque Set-valued HO constructor `G(λx:Set. ...)`
            11 => Some(s2s.clone()),  // FO function `f`
            20 | 21 => Some(s2p.clone()), // FO predicates `P`, `Q`
            _ => None,
        });
        let base = ProofContext::root(checked_foundation().unwrap(), gt);
        let f_app = |x| CanonicalTerm::app(CanonicalTerm::Global(11), x);
        let p_app = |x| CanonicalTerm::app(CanonicalTerm::Global(20), x);
        let q_app = |x| CanonicalTerm::app(CanonicalTerm::Global(21), x);
        let opaque_term = CanonicalTerm::app(
            CanonicalTerm::Global(10),
            CanonicalTerm::lam(CoreType::Set, f_app(CanonicalTerm::Bound(0))),
        );
        // Pure FO premise: `∀x. P(x) -> Q(f(x))` and `∀x. Q(x) -> P(f(x))`
        let r_pq = base
            .scoped_term(&CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::imp(
                    p_app(CanonicalTerm::Bound(0)),
                    q_app(f_app(CanonicalTerm::Bound(0))),
                ),
            ))
            .unwrap()
            .close()
            .unwrap();
        let r_qp = base
            .scoped_term(&CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::imp(
                    q_app(CanonicalTerm::Bound(0)),
                    p_app(f_app(CanonicalTerm::Bound(0))),
                ),
            ))
            .unwrap()
            .close()
            .unwrap();
        let prems = [
            SolverPremise {
                name: "r_pq",
                fact: &r_pq,
                source: PremiseSource::Imported,
            },
            SolverPremise {
                name: "r_qp",
                fact: &r_qp,
                source: PremiseSource::Imported,
            },
        ];
        // Local context contains an opaque Set-valued lambda (`has_ho_features == true`!)
        // plus FO hypothesis `P(c1)` and `c1 = opaque_term` (making it strictly inert `abs_fof`).
        let mut ctx = base;
        for h_t in [
            CanonicalTerm::eq_term(CoreType::Set, CanonicalTerm::Global(1), opaque_term),
            p_app(CanonicalTerm::Global(1)),
        ] {
            let h = ctx.scoped_term(&h_t).unwrap();
            ctx = ctx.extend_hypothesis(h);
        }
        let goal = ctx
            .scoped_term(&CanonicalTerm::and(
                q_app(f_app(CanonicalTerm::Global(1))),
                p_app(f_app(f_app(CanonicalTerm::Global(1)))),
            ))
            .unwrap();
        let problem = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &prems,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        assert!(crate::engines::ho_reduce::has_ho_features(&problem));
        let mut b = BudgetTracker::new(SolverBudget {
            max_work: 2_048,
            ..Default::default()
        });
        // Even with `Compact` (`limit_expansion() == true`), strictly inert `abs_fof` in Tier-1
        // routes directly to `superposition` with 100% of leaf budget (no double clausify!).
        b.profile = crate::engines::SearchProfile::Compact;
        let mut rec = ProofReconstructor::new(&ctx, &prems, 0, 8_192);
        let EngineResult::Proved { proof, .. } = run(&problem, &mut b, &mut rec) else {
            panic!("strictly_inert_abs_fof leaf must prove directly via superposition in Tier-1");
        };
        let used = rec.into_used_premises();
        let imports: Vec<_> = used.iter().map(|&i| prems[i].fact.clone()).collect();
        let rep = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &imports,
            ctx.types(),
            ctx.hypotheses(),
            proof.derivation(),
        )
        .expect("kernel replay must succeed");
        assert_eq!(rep.term(), goal.term());
    }

    #[test]
    fn r44a_strip_goal_head_and_priority_and_hyp_unfold_not_starved() {
        use felix_core::{checked_foundation, GlobalTyping};
        use felix_kernel::replay_derivation;

        let s2p = CoreType::arrow(CoreType::Set, CoreType::Prop);
        let gt = GlobalTyping::from_lookup(move |g: &u32| match *g {
            1..=4 => Some(CoreType::Set),
            10..=60 => Some(s2p.clone()),
            _ => None,
        });
        let base = ProofContext::root(checked_foundation().unwrap(), gt);
        let pred = |id, x| CanonicalTerm::app(CanonicalTerm::Global(id), x);
        let c1 = CanonicalTerm::Global(1);

        // Part A: Goal-head-priority `AndUnpack` surfaces a buried goal-mentioning conjunction
        // ahead of 15 unrelated `And` hypotheses (past the Tier-1 `and_unpacks = 12` cap).
        let mut ctx_a = base.clone();
        // Buried at the bottom (highest `ix` in newest-first order): `P50(c1) /\ P51(c1)`
        let buried = ctx_a
            .scoped_term(&CanonicalTerm::and(pred(50, c1.clone()), pred(51, c1.clone())))
            .unwrap();
        ctx_a = ctx_a.extend_hypothesis(buried);
        // 15 unrelated `And` hypotheses stacked on top of `buried`
        for i in 0..15u32 {
            let h = ctx_a
                .scoped_term(&CanonicalTerm::and(
                    pred(10 + i, c1.clone()),
                    pred(25 + i, c1.clone()),
                ))
                .unwrap();
            ctx_a = ctx_a.extend_hypothesis(h);
        }
        let goal_a = ctx_a.scoped_term(&pred(50, c1.clone())).unwrap();
        let prob_a = SolverProblem {
            ctx: &ctx_a,
            goal: &goal_a,
            premises: &[],
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let mut b_a = BudgetTracker::new(SolverBudget {
            max_work: 2_048,
            max_clauses: 0,
            ..Default::default()
        });
        let mut rec_a = ProofReconstructor::new(&ctx_a, &[], 0, 4_096);
        let EngineResult::Proved {
            proof: pf_a,
            clauses_generated: cl_a,
            ..
        } = run(&prob_a, &mut b_a, &mut rec_a)
        else {
            panic!("goal-head-priority AndUnpack must surface buried P50(c1) before 15 noise Ands");
        };
        assert_eq!(cl_a, 0);
        let rep_a = replay_derivation(
            ctx_a.foundation(),
            ctx_a.global_typing(),
            &[],
            ctx_a.types(),
            ctx_a.hypotheses(),
            pf_a.derivation(),
        )
        .expect("Part A kernel replay must succeed");
        assert_eq!(rep_a.term(), goal_a.term());

        // Part B: A deep 18-way right-nested `And` chain must NEVER starve `HypUnfoldDef`
        // under Tier-1 `max_unpack_d = 16`.
        let def_f = base
            .scoped_term(&CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::eq_term(
                    CoreType::Prop,
                    pred(55, CanonicalTerm::Bound(0)),
                    CanonicalTerm::and(
                        pred(56, CanonicalTerm::Bound(0)),
                        pred(57, CanonicalTerm::Bound(0)),
                    ),
                ),
            ))
            .unwrap()
            .close()
            .unwrap();
        let prems_b = [SolverPremise {
            name: "def_f",
            fact: &def_f,
            source: PremiseSource::Imported,
        }];
        let mut chain = pred(40, c1.clone());
        for i in (10..28u32).rev() {
            chain = CanonicalTerm::and(pred(i, c1.clone()), chain);
        }
        let mut ctx_b = base;
        let h_def = ctx_b.scoped_term(&pred(55, c1.clone())).unwrap();
        ctx_b = ctx_b.extend_hypothesis(h_def);
        let h_chain = ctx_b.scoped_term(&chain).unwrap();
        ctx_b = ctx_b.extend_hypothesis(h_chain);
        let goal_b = ctx_b.scoped_term(&pred(56, c1.clone())).unwrap();
        let prob_b = SolverProblem {
            ctx: &ctx_b,
            goal: &goal_b,
            premises: &prems_b,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let mut b_b = BudgetTracker::new(SolverBudget {
            max_work: 2_048,
            max_clauses: 0,
            ..Default::default()
        });
        let mut rec_b = ProofReconstructor::new(&ctx_b, &prems_b, 0, 4_096);
        let EngineResult::Proved {
            proof: pf_b,
            clauses_generated: cl_b,
            ..
        } = run(&prob_b, &mut b_b, &mut rec_b)
        else {
            panic!("HypUnfoldDef must not be starved by an 18-way And chain under Tier-1");
        };
        assert_eq!(cl_b, 0);
        let used_b = rec_b.into_used_premises();
        let imports_b: Vec<_> = used_b.iter().map(|&i| prems_b[i].fact.clone()).collect();
        let rep_b = replay_derivation(
            ctx_b.foundation(),
            ctx_b.global_typing(),
            &imports_b,
            ctx_b.types(),
            ctx_b.hypotheses(),
            pf_b.derivation(),
        )
        .expect("Part B kernel replay must succeed");
        assert_eq!(rep_b.term(), goal_b.term());
    }
}
