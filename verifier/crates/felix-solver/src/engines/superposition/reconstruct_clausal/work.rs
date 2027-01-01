//! Work spent by congruence closure during reconstruction belongs to the
//! original request, including speculative Skolem branches that are discarded.
use super::BudgetTracker;
use crate::engines::EngineResult;
use crate::{IncompleteReason, ReconstructError, SolverBudget};
use felix_kernel::BuiltProof;
use std::{cell::Cell, rc::Rc};

/// Skolem states are cloned while exploring alternatives. Their proof state
/// is private, but all of them draw from the same non-refundable allowance.
/// Only the coordinator reconstructs proofs, never the saturation workers.
#[derive(Clone)]
pub(super) struct RebuildBudget(Rc<Cell<BudgetTracker>>);

impl RebuildBudget {
    pub(super) fn new(parent: &BudgetTracker) -> Self {
        Self(Rc::new(Cell::new(*parent)))
    }

    pub(super) fn finish(&self, parent: &mut BudgetTracker) {
        *parent = self.0.get();
    }

    pub(super) fn congruence<G>(
        &self,
        mut bounds: SolverBudget,
        run: impl FnOnce(&mut BudgetTracker) -> EngineResult<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        let mut parent = self.0.get();
        if let Some(IncompleteReason::Rejected(why)) = parent.rejection() {
            return Err(ReconstructError::Rejected(why));
        }
        bounds.max_work = bounds.max_work.min(parent.remaining_work());
        bounds.max_clauses = bounds.max_clauses.min(parent.max_clauses());
        if bounds.max_work == 0 {
            return Err(ReconstructError::CoreCheck);
        }
        let mut child = BudgetTracker::new(bounds);
        let outcome = child.run_capped(bounds.max_work, run);
        parent.settle(bounds.max_work, &child);
        self.0.set(parent);
        match outcome {
            EngineResult::Proved { proof, .. } => Ok(proof),
            EngineResult::Incomplete {
                reason: IncompleteReason::Rejected(why),
                ..
            } => Err(ReconstructError::Rejected(why)),
            EngineResult::Incomplete { .. } => Err(ReconstructError::CoreCheck),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{ProofReconstructor, RejectionReason};
    use felix_core::{checked_foundation, CoreType, GlobalTyping};
    use felix_kernel::ProofContext;

    fn bounds(work: usize) -> SolverBudget {
        SolverBudget {
            max_work: work,
            max_clauses: 20,
            ..Default::default()
        }
    }

    #[test]
    fn cloned_branches_debit_the_same_allowance_on_failure_and_success() {
        let mut parent = BudgetTracker::new_tier2(bounds(9));
        let shared = RebuildBudget::new(&parent);
        let miss = shared.clone().congruence::<u32>(bounds(4), |local| {
            assert_eq!(local.remaining_work(), 4);
            local.deduct(3);
            EngineResult::Incomplete {
                reason: IncompleteReason::Saturated,
                work_used: 1,
                clauses_generated: 0,
            }
        });
        assert!(matches!(miss, Err(ReconstructError::CoreCheck)));
        let ctx = ProofContext::root(
            checked_foundation().unwrap(),
            GlobalTyping::from_lookup(|_: &u32| Some(CoreType::Prop)),
        );
        let mut rec = ProofReconstructor::new(&ctx, &[], 0, 1);
        let mut large = bounds(256);
        large.max_clauses = 64;
        shared
            .congruence(large, |local| {
                assert_eq!((local.remaining_work(), local.max_clauses()), (6, 20));
                EngineResult::Proved {
                    proof: rec.prove_truth().unwrap(),
                    work_used: 6,
                    clauses_generated: 0,
                }
            })
            .unwrap();
        assert!(shared
            .congruence::<u32>(large, |_| panic!("exhausted"))
            .is_err());
        shared.finish(&mut parent);
        assert_eq!(parent.remaining_work(), 0);
        assert!(parent.is_tier2());
    }

    #[test]
    fn a_discarded_nested_rejection_still_stops_the_parent() {
        let mut parent = BudgetTracker::new(bounds(9));
        let shared = RebuildBudget::new(&parent);
        let reason = IncompleteReason::Rejected(RejectionReason::GoalMismatch);
        let _ = shared
            .clone()
            .congruence::<u32>(bounds(4), |_| EngineResult::Incomplete {
                reason,
                work_used: 3,
                clauses_generated: 0,
            });
        let later = shared.congruence::<u32>(bounds(4), |_| panic!("rejected"));
        assert_eq!(later.unwrap_err().reason(), reason);
        shared.finish(&mut parent);
        assert_eq!(parent.remaining_work(), 6);
        assert_eq!(parent.rejection(), Some(reason));
    }
}
