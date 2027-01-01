//! Accounting and completion rules shared by all refutation strategies.
//! A preliminary pass may solve a problem, but exhausting one heuristic
//! cannot establish saturation of the full search.
use super::search::SaturationOutcome;
use crate::engines::{BudgetTracker, EngineResult};
use crate::{IncompleteReason, ProofReconstructor, ReconstructError, RejectionReason};
use felix_kernel::BuiltProof;

/// Only a recoverable miss permits trying another strategy.
pub(super) type SearchResult<G> = Result<Option<BuiltProof<G>>, RejectionReason>;

impl SaturationOutcome {
    pub(super) fn counts(&self) -> (usize, usize) {
        match self {
            Self::Refuted {
                work_used,
                clauses_generated,
                ..
            }
            | Self::BudgetExhausted {
                work_used,
                clauses_generated,
                ..
            }
            | Self::ClauseLimit {
                work_used,
                clauses_generated,
                ..
            }
            | Self::Saturated {
                work_used,
                clauses_generated,
                ..
            } => (*work_used, *clauses_generated),
        }
    }
}

pub(super) struct Progress {
    work: usize,
    clauses: usize,
    last_reason: IncompleteReason,
    pub(super) reconstruction_failures: usize,
    pub(super) complete_sat: bool,
}

impl Progress {
    pub(super) fn new() -> Self {
        Self {
            work: 0,
            clauses: 0,
            last_reason: IncompleteReason::Saturated,
            reconstruction_failures: 0,
            complete_sat: false,
        }
    }

    /// Rebuild one candidate transactionally. An integrity failure survives
    /// rollback even when an inner helper discarded its original error.
    /// Also verifies large derivations against `felix-kernel`'s replay limits so
    /// an oversized proof rolls back cleanly and lets remaining portfolio strategies run.
    pub(super) fn rebuild<'p, G: Clone + Ord>(
        &mut self,
        target_ctx: &felix_kernel::ProofContext<G>,
        rec: &mut ProofReconstructor<'p, G>,
        budget: &mut BudgetTracker,
        build: impl FnOnce(
            &mut ProofReconstructor<'p, G>,
            &mut BudgetTracker,
        ) -> Result<BuiltProof<G>, ReconstructError>,
    ) -> SearchResult<G> {
        let mark = rec.checkpoint();
        let before = budget.remaining_work();
        #[cfg(feature = "workload")]
        let started = std::time::Instant::now();
        let result = build(rec, budget);
        self.charge(before - budget.remaining_work(), 0);
        let reason = rec
            .rejection()
            .or_else(|| budget.rejection())
            .or_else(|| result.as_ref().err().map(ReconstructError::reason));
        let reason = match (reason, &result) {
            (Some(r), _) => Some(r),
            (None, Ok(proof)) => rec.verify_replay_limits_in(target_ctx, proof).err(),
            (None, Err(_)) => None,
        };
        #[cfg(feature = "workload")]
        crate::workload::reconstructed(started.elapsed(), reason.is_some());
        if let Some(reason) = reason {
            rec.rollback(mark);
            if let IncompleteReason::Rejected(why) = reason {
                budget.reject(why);
            }
            return self.failed(reason);
        }
        Ok(result.ok())
    }

    pub(super) fn failed<G>(&mut self, reason: IncompleteReason) -> SearchResult<G> {
        self.reconstruction_failures = self.reconstruction_failures.saturating_add(1);
        match reason {
            IncompleteReason::Rejected(why) => Err(why),
            _ => Ok(None),
        }
    }

    pub(super) fn charge(&mut self, work: usize, clauses: usize) {
        self.work = self.work.saturating_add(work);
        self.clauses = self.clauses.saturating_add(clauses);
    }

    /// Report the debit separately for batches that ran on private budgets.
    pub(super) fn record(&mut self, outcome: &SaturationOutcome) -> usize {
        let (work, clauses) = outcome.counts();
        self.charge(work, clauses);
        match outcome {
            SaturationOutcome::BudgetExhausted { .. } => {
                self.last_reason = IncompleteReason::BudgetExhausted
            }
            SaturationOutcome::ClauseLimit { .. } => {
                self.last_reason = IncompleteReason::ClauseLimit
            }
            _ => {}
        }
        work
    }

    pub(super) fn record_strategy(
        &mut self,
        outcome: &SaturationOutcome,
        all_clausified: bool,
    ) -> usize {
        let work = self.record(outcome);
        if let SaturationOutcome::Saturated { complete, .. } = outcome {
            if *complete && all_clausified {
                self.complete_sat = true;
                self.last_reason = IncompleteReason::Saturated;
            } else if !self.complete_sat {
                self.last_reason = IncompleteReason::ClauseLimit;
            }
        }
        work
    }

    pub(super) fn incomplete<G>(&self, reason: IncompleteReason) -> EngineResult<G> {
        EngineResult::Incomplete {
            reason,
            work_used: self.work,
            clauses_generated: self.clauses,
        }
    }

    pub(super) fn finish<G>(&self, proof: Option<BuiltProof<G>>) -> EngineResult<G> {
        if let Some(proof) = proof {
            return EngineResult::Proved {
                proof,
                work_used: self.work,
                clauses_generated: self.clauses,
            };
        }
        self.incomplete(if self.reconstruction_failures > 0 {
            IncompleteReason::ReconstructionLimit
        } else if !self.complete_sat && self.last_reason == IncompleteReason::Saturated {
            IncompleteReason::ClauseLimit
        } else {
            self.last_reason
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn preliminary_or_partial_saturation_cannot_finish_a_search() {
        let mut progress = Progress::new();
        let outcome = SaturationOutcome::Saturated {
            complete: true,
            work_used: 3,
            clauses_generated: 7,
        };
        progress.record(&outcome);
        assert!(!progress.complete_sat);
        assert_eq!(progress.record_strategy(&outcome, false), 3);
        assert!(!progress.complete_sat);
        assert!(matches!(
            progress.finish::<u32>(None),
            EngineResult::Incomplete {
                reason: IncompleteReason::ClauseLimit,
                work_used: 6,
                clauses_generated: 14,
            }
        ));
        progress.record_strategy(&outcome, true);
        assert!(progress.complete_sat);
        assert!(matches!(
            progress.finish::<u32>(None),
            EngineResult::Incomplete {
                reason: IncompleteReason::Saturated,
                work_used: 9,
                clauses_generated: 21,
            }
        ));
    }

    #[test]
    fn batch_charges_every_strategy_even_if_reconstruction_failed() {
        let mut progress = Progress::new();
        progress.reconstruction_failures = 1;
        let mut debit = 0;
        for outcome in [
            SaturationOutcome::BudgetExhausted {
                work_used: 17,
                clauses_generated: usize::MAX,
                split_candidates: vec![],
                demod_goals: vec![],
            },
            SaturationOutcome::ClauseLimit {
                work_used: 19,
                clauses_generated: 1,
                split_candidates: vec![],
                demod_goals: vec![],
            },
        ] {
            debit += progress.record_strategy(&outcome, true);
        }
        assert_eq!(debit, 36);
        assert!(matches!(
            progress.finish::<u32>(None),
            EngineResult::Incomplete {
                reason: IncompleteReason::ReconstructionLimit,
                work_used: 36,
                clauses_generated: usize::MAX,
            }
        ));
    }
}
