//! One debit path and one proof transaction for every speculative subgoal.
use super::*;

pub(super) type Attempt<G> = Result<BuiltProof<G>, IncompleteReason>;

#[derive(Clone, Copy, Default)]
pub(super) struct Depth {
    pub(super) witness: usize,
    pub(super) ext: usize,
    pub(super) boolean: usize,
    pub(super) ind: usize,
}
impl Depth {
    pub(super) fn is_root(self) -> bool {
        self.ext == 0 && self.witness == 0 && self.boolean == 0 && self.ind == 0
    }

    pub(super) fn next_ext(self) -> Self {
        Self {
            ext: self.ext + 1,
            ..self
        }
    }
    pub(super) fn next_bool(self) -> Self {
        Self {
            boolean: self.boolean + 1,
            ..self
        }
    }
    pub(super) fn next_witness(self) -> Self {
        Self {
            witness: self.witness + 1,
            ..self
        }
    }
    pub(super) fn next_ind(self) -> Self {
        Self {
            ind: self.ind + 1,
            ..self
        }
    }
}

pub(super) struct Search<'s, 'a, G> {
    pub(super) budget: &'s mut BudgetTracker,
    pub(super) rec: &'s mut ProofReconstructor<'a, G>,
    pub(super) clauses: &'s mut usize,
    pub(super) tautology_premises: &'s mut Option<Vec<bool>>,
    /// Cached result of scanning `problem.premises` for 1-ary induction schemas (`None` = uncomputed).
    pub(super) has_premise_ind_schema: &'s mut Option<bool>,
    /// Cached metered pure-FO premise subset for induction Base/Step leaves (`None` = uncomputed).
    pub(super) fo_premise_keep: &'s mut Option<Option<Vec<usize>>>,
    /// True when the scheduler's `front()` (`direct`/`congruence`/`prop_inst`) already ran on
    /// this exact root problem, so `finish()` can skip duplicate front-end passes on no-op rounds.
    pub(super) front_already_ran: bool,
}

pub(super) fn failure(error: ReconstructError) -> IncompleteReason {
    error.reason()
}

pub(super) fn check<G, E>(result: Result<G, E>) -> Result<G, IncompleteReason> {
    result.map_err(|_| IncompleteReason::ReconstructionLimit)
}

impl<'a, G: Clone + Ord> Search<'_, 'a, G> {
    pub(super) fn remaining(&self) -> usize {
        self.budget.remaining_work()
    }
    pub(super) fn ready(&mut self) -> Result<(), IncompleteReason> {
        if let Some(IncompleteReason::Rejected(reason)) =
            self.budget.rejection().or_else(|| self.rec.rejection())
        {
            return Err(self.budget.reject(reason));
        }
        if self.remaining() == 0 {
            return Err(IncompleteReason::BudgetExhausted);
        }
        Ok(())
    }

    /// Refund unused work, never generated clauses. Roll back every proof
    /// import and builder node on failure, even if a first premise succeeded.
    pub(super) fn attempt(
        &mut self,
        cap: usize,
        search: impl FnOnce(&mut Search<'_, 'a, G>) -> Attempt<G>,
    ) -> Attempt<G> {
        self.ready()?;
        let mut child = self.budget.with_work_cap(cap);
        let allowance = child.remaining_work();
        if allowance == 0 {
            return Err(IncompleteReason::BudgetExhausted);
        }
        let mark = self.rec.checkpoint();
        let result = search(&mut Search {
            budget: &mut child,
            rec: self.rec,
            clauses: self.clauses,
            tautology_premises: self.tautology_premises,
            has_premise_ind_schema: self.has_premise_ind_schema,
            fo_premise_keep: self.fo_premise_keep,
            front_already_ran: self.front_already_ran,
        });
        self.budget.settle(allowance, &child);
        let rejected = self
            .budget
            .rejection()
            .or_else(|| self.rec.rejection())
            .or_else(|| result.as_ref().err().copied());
        if let Some(reason) = rejected {
            self.rec.rollback(mark);
            return Err(match reason {
                IncompleteReason::Rejected(why) => self.budget.reject(why),
                _ => reason,
            });
        }
        result
    }

    pub(super) fn alternative(
        &mut self,
        cap: usize,
        search: impl FnOnce(&mut Search<'_, 'a, G>) -> Attempt<G>,
    ) -> Result<Option<BuiltProof<G>>, IncompleteReason> {
        match self.attempt(cap, search) {
            Ok(proof) => Ok(Some(proof)),
            Err(reason) if reason.is_rejected() => Err(reason),
            Err(_) => Ok(None),
        }
    }
    pub(super) fn target(
        &mut self,
        problem: &SolverProblem<'_, G>,
        proof: BuiltProof<G>,
    ) -> Attempt<G> {
        if proof.statement().term() != problem.goal.term() {
            return Err(self.budget.reject(crate::RejectionReason::GoalMismatch));
        }
        Ok(proof)
    }

    pub(super) fn leaf(
        &mut self,
        problem: &SolverProblem<'_, G>,
        cap: usize,
        engine: fn(
            &SolverProblem<'_, G>,
            &mut BudgetTracker,
            &mut ProofReconstructor<'_, G>,
        ) -> EngineResult<G>,
    ) -> Attempt<G> {
        self.attempt(cap, |s| {
            let result = s
                .budget
                .run_capped(s.remaining(), |b| engine(problem, b, s.rec));
            match result {
                EngineResult::Proved {
                    proof,
                    clauses_generated,
                    ..
                } => {
                    *s.clauses = s.clauses.saturating_add(clauses_generated);
                    s.target(problem, proof)
                }
                EngineResult::Incomplete {
                    reason,
                    clauses_generated,
                    ..
                } => {
                    *s.clauses = s.clauses.saturating_add(clauses_generated);
                    Err(reason)
                }
            }
        })
    }

    pub(super) fn leaf_tier1(
        &mut self,
        problem: &SolverProblem<'_, G>,
        cap: usize,
        engine: fn(
            &SolverProblem<'_, G>,
            &mut BudgetTracker,
            &mut ProofReconstructor<'_, G>,
        ) -> EngineResult<G>,
    ) -> Attempt<G> {
        self.attempt(cap, |s| {
            let result = s
                .budget
                .run_tier1_capped(s.remaining(), |b| engine(problem, b, s.rec));
            match result {
                EngineResult::Proved {
                    proof,
                    clauses_generated,
                    ..
                } => {
                    *s.clauses = s.clauses.saturating_add(clauses_generated);
                    s.target(problem, proof)
                }
                EngineResult::Incomplete {
                    reason,
                    clauses_generated,
                    ..
                } => {
                    *s.clauses = s.clauses.saturating_add(clauses_generated);
                    Err(reason)
                }
            }
        })
    }

    pub(super) fn leaf_on_subset(
        &mut self,
        problem: &SolverProblem<'_, G>,
        keep: &[usize],
        cap: usize,
        force_t1: bool,
        engine: fn(
            &SolverProblem<'_, G>,
            &mut BudgetTracker,
            &mut ProofReconstructor<'_, G>,
        ) -> EngineResult<G>,
    ) -> Attempt<G> {
        self.attempt(cap, |s| {
            let mut sub_prems = Vec::with_capacity(keep.len());
            for &ix in keep {
                let prem = problem
                    .premises
                    .get(ix)
                    .ok_or(IncompleteReason::Rejected(crate::RejectionReason::Premise))?;
                sub_prems.push(prem.clone());
            }
            let mut sub_rec = s
                .rec
                .with_premise_subset_view(keep, &sub_prems)
                .map_err(failure)?;
            let sub_problem = SolverProblem {
                premises: &sub_prems,
                ..*problem
            };
            let rem = s.remaining();
            let result = if force_t1 {
                s.budget
                    .run_tier1_capped(rem, |b| engine(&sub_problem, b, &mut sub_rec))
            } else {
                s.budget
                    .run_capped(rem, |b| engine(&sub_problem, b, &mut sub_rec))
            };
            match result {
                EngineResult::Proved {
                    proof,
                    clauses_generated,
                    ..
                } => {
                    *s.clauses = s.clauses.saturating_add(clauses_generated);
                    s.rec.commit_context_child(sub_rec);
                    s.target(&sub_problem, proof)
                }
                EngineResult::Incomplete {
                    reason,
                    clauses_generated,
                    ..
                } => {
                    *s.clauses = s.clauses.saturating_add(clauses_generated);
                    Err(reason)
                }
            }
        })
    }

    pub(super) fn descend(
        &mut self,
        problem: &SolverProblem<'_, G>,
        ctx: &ProofContext<G>,
        goal: &ScopedCheckedCore<G>,
        depth: Depth,
    ) -> Attempt<G> {
        let child = SolverProblem {
            ctx,
            goal,
            ..*problem
        };
        self.attempt(self.remaining(), |s| {
            reserve_scan(&child, s.budget)?;
            let proof = run_inner(&child, depth, s)?;
            s.target(&child, proof)
        })
    }

    pub(super) fn direct_or_descend(
        &mut self,
        problem: &SolverProblem<'_, G>,
        ctx: &ProofContext<G>,
        goal: &ScopedCheckedCore<G>,
        depth: Depth,
    ) -> Attempt<G> {
        let child = SolverProblem {
            ctx,
            goal,
            ..*problem
        };
        match self.leaf(&child, self.remaining(), crate::engines::direct::run) {
            Err(reason) if !reason.is_rejected() => self.descend(problem, ctx, goal, depth),
            result => result,
        }
    }
}
