//! Direct matching. Each hypothesis pays for goal comparison and indexing for
//! local contradictions. Only successfully debited work reaches telemetry.
use crate::engines::{BudgetTracker, EngineResult};
use crate::reconstruct::{ProofReconstructor, ReconstructError};
use crate::{IncompleteReason, SolverProblem};
use felix_core::CanonicalTerm;
use felix_kernel::BuiltProof;
use std::collections::BTreeMap;

mod comparison;
use comparison::{Complements, Row};

pub const ENGINE_NAME: &str = "direct";

pub fn run<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> EngineResult<G> {
    let before = budget.remaining_work();
    let mark = rec.checkpoint();
    let result = search(problem, budget, rec);
    let work_used = before - budget.remaining_work();
    match result {
        Ok(proof) => EngineResult::Proved {
            proof,
            work_used,
            clauses_generated: 0,
        },
        Err(reason) => {
            rec.rollback(mark);
            EngineResult::Incomplete {
                reason,
                work_used,
                clauses_generated: 0,
            }
        }
    }
}

fn debit(budget: &mut BudgetTracker) -> Result<(), IncompleteReason> {
    budget
        .consume_work(1)
        .then_some(())
        .ok_or(IncompleteReason::BudgetExhausted)
}

fn failed(error: ReconstructError) -> IncompleteReason {
    error.reason()
}

fn search<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<BuiltProof<G>, IncompleteReason> {
    let ctx = problem.ctx;
    let goal = problem.goal.term();
    if *goal == CanonicalTerm::Truth {
        debit(budget)?;
        return rec.prove_truth_in(ctx).map_err(failed);
    }
    if let CanonicalTerm::Eq(_, a, b) = goal {
        if Row::begin(budget)?.same(a, b)? {
            let lhs = ctx
                .scoped_term(a)
                .map_err(|_| IncompleteReason::ReconstructionLimit)?;
            return rec.prove_refl(&lhs).map_err(failed);
        }
    }

    let mut negative = false;
    for (ix, hyp) in ctx.hypotheses().iter().enumerate() {
        let mut row = Row::begin(budget)?;
        row.reserve_index();
        let fact = hyp.term();
        if row.same(goal, fact)? {
            return rec.use_hypothesis_in(ctx, ix).map_err(failed);
        }
        if *fact == CanonicalTerm::Falsum {
            let f = rec.use_hypothesis_in(ctx, ix).map_err(failed)?;
            return rec.prove_ex_falso(f, problem.goal).map_err(failed);
        }
        if row.reversed(goal, fact)? {
            let eq = rec.use_hypothesis_in(ctx, ix).map_err(failed)?;
            return rec.prove_symm_in(ctx, eq).map_err(failed);
        }
        negative |= matches!(fact, CanonicalTerm::Not(_));
    }
    // An exact hit should never wait for indexing an unrelated large local
    // formula. Each inspected hypothesis has already paid the index base fee.
    let mut index = Complements::new();
    if negative {
        for (ix, hyp) in ctx.hypotheses().iter().enumerate() {
            index.insert(&mut Row::index(budget), ix, hyp.term())?;
        }
    }
    // Do not import an axiom if the local context already proves the goal.
    if let Some((neg, pos)) = index.pair {
        let positive = rec.use_hypothesis_in(ctx, pos).map_err(failed)?;
        let negative = rec.use_hypothesis_in(ctx, neg).map_err(failed)?;
        return rec
            .prove_from_contradiction_in(ctx, positive, negative, problem.goal)
            .map_err(failed);
    }

    // Frozen premises are closed. Embedding under more binders leaves every
    // de Bruijn index unchanged. The constructor still checks the embedding.
    for (ix, premise) in problem.premises.iter().enumerate() {
        let mut row = Row::begin(budget)?;
        let fact = premise.fact.term();
        if row.same(goal, fact)? {
            return rec.use_premise_in(ctx, ix).map_err(failed);
        }
        if row.reversed(goal, fact)? {
            let eq = rec.use_premise_in(ctx, ix).map_err(failed)?;
            return rec.prove_symm_in(ctx, eq).map_err(failed);
        }
    }
    Err(IncompleteReason::Saturated)
}
