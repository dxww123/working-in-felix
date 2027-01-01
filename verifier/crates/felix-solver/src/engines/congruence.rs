//! Phase 1 engine: Proof-producing Congruence Closure (Nieuwenhuis–Oliveras style).
//!
//! Capabilities:
//! - Extracts ground equalities, disequalities, and positive/negative atoms from
//!   local hypotheses (splitting top-level conjunctions lazily) and 0-ary premises.
//! - Maintains union-find + signature table over `CanonicalTerm::App` + an
//!   uncompressed proof forest for shortest equality explanations.
//! - Reconstructs reflexivity, symmetry, transitivity, `App` congruence, and
//!   predicate rewriting (`equality_modus_ponens_proof`) directly via `ProofReconstructor`.
//! - Detects ground disequality contradictions (`s ≠ t` with `s ==_cc t`) and
//!   congruent predicate contradictions (`P`, `¬Q` with `P ==_cc Q`).
//! - Handles negated equality goals `¬(s = t)` and `(s = t) → False` by assuming
//!   `s = t` and checking for congruence contradiction.

mod attempt;
mod candidates;
mod facts;
mod forest;
mod rewrite;
mod syntax;
#[cfg(test)]
mod tests;

use std::collections::HashMap;

use felix_core::{CanonicalTerm, CoreType, ScopedCheckedCore};
use felix_kernel::{BuiltProof, ProofContext};

use crate::engines::{BudgetTracker, EngineResult};
use crate::reconstruct::{ProofReconstructor, ReconstructError};
use crate::{IncompleteReason, SolverPremise, SolverProblem};
use attempt::Work;
use candidates::{Candidates, ProofGoal};
use forest::CcEngine;
type Search<T> = Result<T, IncompleteReason>;

pub const ENGINE_NAME: &str = "congruence";

const MAX_CC_NODES: usize = 4_096;
const MAX_CONJ_SPLIT_DEPTH: usize = 8;

type ExtraMaterializer<'f, G> = dyn FnMut(
        usize,
        &ProofContext<G>,
        &mut ProofReconstructor<'_, G>,
    ) -> Result<BuiltProof<G>, ReconstructError>
    + 'f;

fn as_negation<G>(term: &CanonicalTerm<G>) -> Option<(&CanonicalTerm<G>, bool)> {
    match term {
        CanonicalTerm::Not(inner) => Some((inner.as_ref(), false)),
        CanonicalTerm::Imp(inner, rhs) if matches!(rhs.as_ref(), CanonicalTerm::Falsum) => {
            Some((inner.as_ref(), true))
        }
        _ => None,
    }
}

/// Core Congruence Closure solver usable both as Phase 1 and as a leaf solver
/// inside Phase 2 (`prop_inst`) in an arbitrary extended `sub_ctx` with lazy
/// extra derived facts.
#[allow(clippy::too_many_arguments)]
pub(crate) fn solve_with_lazy_extras<G: Clone + Ord>(
    sub_ctx: &ProofContext<G>,
    goal: &ScopedCheckedCore<G>,
    premises: &[SolverPremise<'_, G>],
    extra_terms: &[CanonicalTerm<G>],
    materialize_extra: &mut ExtraMaterializer<'_, G>,
    budget: &mut BudgetTracker,
    reconstructor: &mut ProofReconstructor<'_, G>,
) -> EngineResult<G> {
    solve_with_lazy_extras_opts(
        sub_ctx,
        goal,
        premises,
        extra_terms,
        materialize_extra,
        None,
        false,
        budget,
        reconstructor,
    )
}

/// Fast local-only Congruence Closure solver inspecting ONLY the `top_hyps` most recently
/// added local hypotheses (`0..top_hyps`) in `sub_ctx`, skipping outer cut lemmas and premises.
/// Used for `StepOrigin::GroundEufLemma` reconstruction inside `superposition`.
pub(crate) fn solve_local_hyps_only<G: Clone + Ord>(
    sub_ctx: &ProofContext<G>,
    goal: &ScopedCheckedCore<G>,
    top_hyps: usize,
    budget: &mut BudgetTracker,
    reconstructor: &mut ProofReconstructor<'_, G>,
) -> EngineResult<G> {
    let mut no_extras = |_: usize, _: &ProofContext<G>, _: &mut ProofReconstructor<'_, G>| {
        Err(ReconstructError::CoreCheck)
    };
    solve_with_lazy_extras_opts(
        sub_ctx,
        goal,
        &[],
        &[],
        &mut no_extras,
        Some(top_hyps),
        false,
        budget,
        reconstructor,
    )
}

#[allow(clippy::too_many_arguments)]
fn solve_with_lazy_extras_opts<G: Clone + Ord>(
    sub_ctx: &ProofContext<G>,
    goal: &ScopedCheckedCore<G>,
    premises: &[SolverPremise<'_, G>],
    extra_terms: &[CanonicalTerm<G>],
    materialize_extra: &mut ExtraMaterializer<'_, G>,
    max_hyps: Option<usize>,
    guarded: bool,
    budget: &mut BudgetTracker,
    reconstructor: &mut ProofReconstructor<'_, G>,
) -> EngineResult<G> {
    attempt::measured(budget, reconstructor, |work, rec| {
        let mut cc = CcEngine::new();
        let mut candidates = Candidates::default();
        let mut facts = Vec::new();
        for source in facts::facts(sub_ctx, max_hyps, extra_terms, premises) {
            work.visit(1)?;
            let index = facts.len();
            let term = source.term;
            facts.push(source);
            // A cheap first witness must not be charged for its unseen suffix.
            // Compare only constant-size forms directly. Applications
            // meet through canonical syntax IDs shared with registration.
            let absurd = matches!(term, CanonicalTerm::Falsum);
            let exact = match (term, goal.term()) {
                (CanonicalTerm::App(..), CanonicalTerm::App(..)) => {
                    cc.same_application(term, goal.term(), work)?
                }
                (CanonicalTerm::Global(_) | CanonicalTerm::Bound(_) | CanonicalTerm::Truth, _) => {
                    term == goal.term()
                }
                _ => false,
            };
            if absurd || exact {
                if let Some(proof) = work.attempt(goal, rec, |_, rec| {
                    let pf = facts::materialize_fact(
                        index,
                        sub_ctx,
                        &facts,
                        materialize_extra,
                        rec,
                        &mut HashMap::new(),
                    )
                    .map_err(|e| e.reason())?;
                    if absurd && !matches!(goal.term(), CanonicalTerm::Falsum) {
                        rec.prove_ex_falso(pf, goal).map_err(|e| e.reason())
                    } else {
                        Ok(pf)
                    }
                })? {
                    return Ok(proof);
                }
                continue;
            }
            candidates.index(&mut cc, index, term, work)?;
        }

        let goal_eq = if let CanonicalTerm::Eq(_, l, r) = goal.term() {
            Some((cc.intern(l, work)?, cc.intern(r, work)?))
        } else {
            None
        };
        let goal_id = cc.intern(goal.term(), work)?;
        if let Some((eq @ CanonicalTerm::Eq(..), is_imp)) = as_negation(goal.term()) {
            if candidates.needs_refutation() {
                if let Some(proof) = work.attempt(goal, rec, |work, rec| {
                    let hypothesis = sub_ctx
                        .scoped_term(eq)
                        .map_err(|_| IncompleteReason::ReconstructionLimit)?;
                    let ext = sub_ctx.extend_hypothesis(hypothesis.clone());
                    let mut shifted =
                        |i: usize, _: &ProofContext<G>, rec: &mut ProofReconstructor<'_, G>| {
                            materialize_extra(i, sub_ctx, rec).map(|pf| pf.weaken_hypotheses(1))
                        };
                    let bottom = ext
                        .scoped_term(&CanonicalTerm::Falsum)
                        .map_err(|_| IncompleteReason::ReconstructionLimit)?;
                    let pf = match solve_with_lazy_extras_opts(
                        &ext,
                        &bottom,
                        premises,
                        extra_terms,
                        &mut shifted,
                        max_hyps.map(|limit| limit.saturating_add(1)),
                        false,
                        work.budget,
                        rec,
                    ) {
                        EngineResult::Proved { proof, .. } => proof,
                        EngineResult::Incomplete { reason, .. } => return Err(reason),
                    };
                    if is_imp {
                        rec.prove_imp_intro(hypothesis, pf)
                    } else {
                        rec.prove_not_intro_in(sub_ctx, hypothesis, pf)
                    }
                    .map_err(|e| e.reason())
                })? {
                    return Ok(proof);
                }
            }
        }

        let mut proof = ProofGoal {
            ctx: sub_ctx,
            goal,
            facts: &facts,
            guarded,
            materialize: materialize_extra,
        };
        candidates.finish(&mut cc, goal_eq, goal_id, &mut proof, rec, work)
    })
}

pub fn run<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    reconstructor: &mut ProofReconstructor<'_, G>,
) -> EngineResult<G> {
    let initial = budget.remaining_work();
    let mut no_extras = |_: usize, _: &ProofContext<G>, _: &mut ProofReconstructor<'_, G>| {
        Err(ReconstructError::CoreCheck)
    };
    let cc_res = solve_with_lazy_extras_opts(
        problem.ctx,
        problem.goal,
        problem.premises,
        &[],
        &mut no_extras,
        None,
        !problem.ctx.hypotheses().is_empty() && (1..=32).contains(&problem.premises.len()),
        budget,
        reconstructor,
    );
    let EngineResult::Incomplete { reason, .. } = cc_res else {
        return cc_res;
    };
    if reason.is_rejected() || problem.premises.len() > 96 || budget.remaining_work() < 32 {
        return cc_res;
    }
    let mut result = attempt::measured(budget, reconstructor, |work, rec| {
        work.miss = reason;
        work.attempt(problem.goal, rec, |work, rec| {
            rewrite::try_ground_rewrite_goal(problem, work, rec)
        })?
        .ok_or(work.miss)
    });
    match &mut result {
        EngineResult::Proved { work_used, .. } | EngineResult::Incomplete { work_used, .. } => {
            *work_used = initial.saturating_sub(budget.remaining_work());
        }
    }
    result
}
