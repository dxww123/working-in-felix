//! Charge actual work even on misses. A speculative proof owns only the
//! newly allocated suffix of imports and proof nodes. The first integrity
//! error belongs to the request; no subsequent candidate can overwrite it.
use super::*;

pub(super) struct Work<'a> {
    pub budget: &'a mut BudgetTracker,
    credit: usize,
    pub miss: IncompleteReason,
}

impl<'a> Work<'a> {
    pub fn new(budget: &'a mut BudgetTracker) -> Self {
        Self {
            budget,
            credit: 0,
            miss: IncompleteReason::Saturated,
        }
    }

    pub fn visit(&mut self, count: usize) -> Search<()> {
        self.budget
            .prepay(count, &mut self.credit)
            .then_some(())
            .ok_or(IncompleteReason::BudgetExhausted)
    }

    pub fn step(&mut self) -> Search<()> {
        self.budget
            .consume_work(1)
            .then_some(())
            .ok_or(IncompleteReason::BudgetExhausted)
    }

    pub fn attempt<G: Clone + Ord>(
        &mut self,
        goal: &ScopedCheckedCore<G>,
        rec: &mut ProofReconstructor<'_, G>,
        build: impl FnOnce(&mut Work<'_>, &mut ProofReconstructor<'_, G>) -> Search<BuiltProof<G>>,
    ) -> Search<Option<BuiltProof<G>>> {
        let mark = rec.checkpoint();
        let before = rec.proof_nodes();
        let result = build(self, rec);
        let fail = match rec.rejection().or_else(|| self.budget.rejection()) {
            Some(rejection) => rejection,
            None => match result {
                Ok(proof) if proof.statement().term() == goal.term() => return Ok(Some(proof)),
                Ok(_) => IncompleteReason::Rejected(crate::RejectionReason::GoalMismatch),
                Err(reason) => reason,
            },
        };
        let spent = rec.proof_nodes().saturating_sub(before);
        rec.rollback(mark);
        match fail {
            IncompleteReason::Saturated | IncompleteReason::ReconstructionLimit => {
                if fail == IncompleteReason::ReconstructionLimit {
                    self.miss = fail;
                }
                self.visit(spent.max(1))?;
                Ok(None)
            }
            other => Err(other),
        }
    }
}

pub(super) fn measured<G: Clone + Ord>(
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    run: impl FnOnce(&mut Work<'_>, &mut ProofReconstructor<'_, G>) -> Search<BuiltProof<G>>,
) -> EngineResult<G> {
    let before = budget.remaining_work();
    let mark = rec.checkpoint();
    let result = match rec.rejection().or_else(|| budget.rejection()) {
        Some(reason) => Err(reason),
        None => run(&mut Work::new(budget), rec),
    };
    let work_used = before.saturating_sub(budget.remaining_work());
    match result {
        Ok(proof) => EngineResult::Proved {
            proof,
            work_used,
            clauses_generated: 0,
        },
        Err(reason) => {
            rec.rollback(mark);
            let reason = match rec
                .rejection()
                .or_else(|| budget.rejection())
                .unwrap_or(reason)
            {
                IncompleteReason::Rejected(why) => budget.reject(why),
                other => other,
            };
            EngineResult::Incomplete {
                reason,
                work_used,
                clauses_generated: 0,
            }
        }
    }
}
