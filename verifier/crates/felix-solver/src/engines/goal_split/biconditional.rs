use super::*;

impl<G: Clone + Ord> Branch<'_, '_, G> {
    pub(super) fn split_iff(
        &self,
        a: &Arc<CanonicalTerm<G>>,
        b: &Arc<CanonicalTerm<G>>,
        budget: &mut BudgetTracker,
        reconstructor: &mut ProofReconstructor<'_, G>,
    ) -> EngineResult<G> {
        let mut total_work = 0usize;
        let mut total_clauses = 0usize;
        if let (Ok(a_sc), Ok(b_sc)) = (self.work_ctx.scoped_term(a), self.work_ctx.scoped_term(b)) {
            let ctx_a = self.work_ctx.extend_hypothesis(a_sc.clone());
            let ctx_b = self.work_ctx.extend_hypothesis(b_sc.clone());
            if let (Ok(b_in_a), Ok(a_in_b)) = (ctx_a.scoped_term(b), ctx_b.scoped_term(a)) {
                let branch1_cap = crate::engines::percent(budget.remaining_work(), 65).max(1);
                let mut rec1 = reconstructor.clone();
                match budget.run_capped(branch1_cap, |child| {
                    solve_decomposed(
                        &ctx_a,
                        &b_in_a,
                        self.root_problem,
                        self.depth + 1,
                        self.goal_unfolds,
                        &self.unpacked_ex_hyps,
                        &self.unfolded_hyps,
                        child,
                        &mut rec1,
                    )
                }) {
                    EngineResult::Proved {
                        proof: pf_b,
                        work_used: w1,
                        clauses_generated: c1,
                    } => {
                        total_work = total_work.saturating_add(w1);
                        total_clauses = total_clauses.saturating_add(c1);
                        let mut rec2 = rec1;
                        match solve_decomposed(
                            &ctx_b,
                            &a_in_b,
                            self.root_problem,
                            self.depth + 1,
                            self.goal_unfolds,
                            &self.unpacked_ex_hyps,
                            &self.unfolded_hyps,
                            budget,
                            &mut rec2,
                        ) {
                            EngineResult::Proved {
                                proof: pf_a,
                                work_used: w2,
                                clauses_generated: c2,
                            } => {
                                total_work = total_work.saturating_add(w2);
                                total_clauses = total_clauses.saturating_add(c2);
                                let combined = (|| -> Result<BuiltProof<G>, ReconstructError> {
                                    let a_to_b = rec2.prove_imp_intro(a_sc.clone(), pf_b)?;
                                    let b_to_a = rec2.prove_imp_intro(b_sc.clone(), pf_a)?;
                                    rec2.prove_prop_eq_from_iff_in(
                                        &self.work_ctx,
                                        a_sc,
                                        b_sc,
                                        a_to_b,
                                        b_to_a,
                                    )
                                })();
                                match combined {
                                    Ok(pf_iff) => {
                                        *reconstructor = rec2;
                                        EngineResult::Proved {
                                            proof: pf_iff,
                                            work_used: total_work,
                                            clauses_generated: total_clauses,
                                        }
                                    }
                                    Err(_) => EngineResult::Incomplete {
                                        reason: IncompleteReason::ReconstructionLimit,
                                        work_used: total_work,
                                        clauses_generated: total_clauses,
                                    },
                                }
                            }
                            EngineResult::Incomplete {
                                reason,
                                work_used: w2,
                                clauses_generated: c2,
                            } => EngineResult::Incomplete {
                                reason,
                                work_used: total_work.saturating_add(w2),
                                clauses_generated: total_clauses.saturating_add(c2),
                            },
                        }
                    }
                    EngineResult::Incomplete {
                        reason,
                        work_used: w1,
                        clauses_generated: c1,
                    } => EngineResult::Incomplete {
                        reason,
                        work_used: w1,
                        clauses_generated: c1,
                    },
                }
            } else {
                self.solve_leaf(budget, reconstructor)
            }
        } else {
            self.solve_leaf(budget, reconstructor)
        }
    }
}
