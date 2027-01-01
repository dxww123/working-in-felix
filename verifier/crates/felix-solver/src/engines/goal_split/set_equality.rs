use super::*;

impl<G: Clone + Ord> Branch<'_, '_, G> {
    pub(super) fn split_set_equality(
        &self,
        lhs: &Arc<CanonicalTerm<G>>,
        rhs: &Arc<CanonicalTerm<G>>,
        budget: &mut BudgetTracker,
        reconstructor: &mut ProofReconstructor<'_, G>,
    ) -> EngineResult<G> {
        if let Some(ext) = find_ext_axiom(&self.work_ctx, self.root_problem) {
            let ext_first = prefers_extensionality_first(
                &self.work_ctx,
                self.root_problem,
                &ext,
                lhs.as_ref(),
                rhs.as_ref(),
            );
            let attempt_ext = |budget: &mut BudgetTracker,
                               rec: &mut ProofReconstructor<'_, G>|
             -> EngineResult<G> {
                let Ok(lhs_sc) = self.work_ctx.scoped_term(lhs) else {
                    return EngineResult::Incomplete {
                        reason: IncompleteReason::UnsupportedFragment,
                        work_used: 0,
                        clauses_generated: 0,
                    };
                };
                let Ok(rhs_sc) = self.work_ctx.scoped_term(rhs) else {
                    return EngineResult::Incomplete {
                        reason: IncompleteReason::UnsupportedFragment,
                        work_used: 0,
                        clauses_generated: 0,
                    };
                };
                let ext_b = self.work_ctx.extend_binder(CoreType::Set);
                let rel_s1 = felix_core::shift_canonical(1, 0, &ext.mem_rel);
                let lhs_s1 = felix_core::shift_canonical(1, 0, lhs);
                let rhs_s1 = felix_core::shift_canonical(1, 0, rhs);
                let x_in_l = CanonicalTerm::App(
                    Arc::new(CanonicalTerm::App(
                        Arc::new(rel_s1.clone()),
                        Arc::new(CanonicalTerm::Bound(0)),
                    )),
                    Arc::new(lhs_s1),
                );
                let x_in_r = CanonicalTerm::App(
                    Arc::new(CanonicalTerm::App(
                        Arc::new(rel_s1),
                        Arc::new(CanonicalTerm::Bound(0)),
                    )),
                    Arc::new(rhs_s1),
                );
                let (Ok(xl_sc), Ok(xr_sc)) =
                    (ext_b.scoped_term(&x_in_l), ext_b.scoped_term(&x_in_r))
                else {
                    return EngineResult::Incomplete {
                        reason: IncompleteReason::UnsupportedFragment,
                        work_used: 0,
                        clauses_generated: 0,
                    };
                };
                let ctx_l = ext_b.extend_hypothesis(xl_sc.clone());
                let ctx_r = ext_b.extend_hypothesis(xr_sc.clone());
                let (Ok(xr_in_l), Ok(xl_in_r)) =
                    (ctx_l.scoped_term(&x_in_r), ctx_r.scoped_term(&x_in_l))
                else {
                    return EngineResult::Incomplete {
                        reason: IncompleteReason::UnsupportedFragment,
                        work_used: 0,
                        clauses_generated: 0,
                    };
                };

                let branch1_cap = crate::engines::percent(budget.remaining_work(), 65).max(1);
                let mut rec1 = rec.clone();
                match budget.run_capped(branch1_cap, |child| {
                    solve_decomposed(
                        &ctx_l,
                        &xr_in_l,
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
                        proof: pf_lr,
                        work_used: w1,
                        clauses_generated: c1,
                    } => {
                        let mut rec2 = rec1;
                        match solve_decomposed(
                            &ctx_r,
                            &xl_in_r,
                            self.root_problem,
                            self.depth + 1,
                            self.goal_unfolds,
                            &self.unpacked_ex_hyps,
                            &self.unfolded_hyps,
                            budget,
                            &mut rec2,
                        ) {
                            EngineResult::Proved {
                                proof: pf_rl,
                                work_used: w2,
                                clauses_generated: c2,
                            } => {
                                let combined = (|| -> Result<BuiltProof<G>, ReconstructError> {
                                    let imp_lr = rec2.prove_imp_intro(xl_sc.clone(), pf_lr)?;
                                    let imp_rl = rec2.prove_imp_intro(xr_sc.clone(), pf_rl)?;
                                    let ext_pf = match ext.source {
                                        ExtSource::Premise(ix) => {
                                            rec2.use_premise_in(&self.work_ctx, ix)?
                                        }
                                        ExtSource::Hyp(ix) => {
                                            rec2.use_hypothesis_in(&self.work_ctx, ix)?
                                        }
                                    };
                                    let (arg0, arg1) = if ext.flipped_eq {
                                        (rhs_sc, lhs_sc)
                                    } else {
                                        (lhs_sc, rhs_sc)
                                    };
                                    let ext_0 = rec2.prove_forall_elim(ext_pf, arg0)?;
                                    let ext_01 = rec2.prove_forall_elim(ext_0, arg1)?;
                                    if ext.is_iff {
                                        let swap_iff = ext.flipped_eq ^ ext.sub_flipped;
                                        let iff_x = if swap_iff {
                                            rec2.prove_prop_eq_from_iff_in(
                                                &ext_b, xr_sc, xl_sc, imp_rl, imp_lr,
                                            )?
                                        } else {
                                            rec2.prove_prop_eq_from_iff_in(
                                                &ext_b, xl_sc, xr_sc, imp_lr, imp_rl,
                                            )?
                                        };
                                        let all_iff = rec2.prove_forall_intro_in(
                                            &self.work_ctx,
                                            CoreType::Set,
                                            iff_x,
                                        )?;
                                        if ext.outer_is_iff {
                                            let eq_pf = if ext.outer_flipped {
                                                rec2.prove_symm_in(&self.work_ctx, ext_01)?
                                            } else {
                                                ext_01
                                            };
                                            rec2.prove_eq_mp(eq_pf, all_iff)
                                        } else {
                                            rec2.prove_imp_elim(ext_01, all_iff)
                                        }
                                    } else {
                                        let all_lr = rec2.prove_forall_intro_in(
                                            &self.work_ctx,
                                            CoreType::Set,
                                            imp_lr,
                                        )?;
                                        let all_rl = rec2.prove_forall_intro_in(
                                            &self.work_ctx,
                                            CoreType::Set,
                                            imp_rl,
                                        )?;
                                        let (first, second) = if ext.flipped_eq {
                                            (all_rl, all_lr)
                                        } else {
                                            (all_lr, all_rl)
                                        };
                                        let step1 = rec2.prove_imp_elim(ext_01, first)?;
                                        rec2.prove_imp_elim(step1, second)
                                    }
                                })();
                                match combined {
                                    Ok(pf_eq) => {
                                        *rec = rec2;
                                        EngineResult::Proved {
                                            proof: pf_eq,
                                            work_used: w1.saturating_add(w2),
                                            clauses_generated: c1.saturating_add(c2),
                                        }
                                    }
                                    Err(_) => EngineResult::Incomplete {
                                        reason: IncompleteReason::ReconstructionLimit,
                                        work_used: w1.saturating_add(w2),
                                        clauses_generated: c1.saturating_add(c2),
                                    },
                                }
                            }
                            EngineResult::Incomplete {
                                reason,
                                work_used: w2,
                                clauses_generated: c2,
                            } => EngineResult::Incomplete {
                                reason,
                                work_used: w1.saturating_add(w2),
                                clauses_generated: c1.saturating_add(c2),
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
            };

            let leaf = self.leaf();

            if ext_first {
                let cap_ext = crate::engines::percent(budget.remaining_work(), 70).max(1);
                let mut rec_ext = reconstructor.clone();
                match budget.run_capped(cap_ext, |child| attempt_ext(child, &mut rec_ext)) {
                    EngineResult::Proved {
                        proof,
                        work_used,
                        clauses_generated,
                    } => {
                        *reconstructor = rec_ext;
                        EngineResult::Proved {
                            proof,
                            work_used,
                            clauses_generated,
                        }
                    }
                    EngineResult::Incomplete {
                        work_used: w1,
                        clauses_generated: c1,
                        ..
                    } => self.solve_leaf(budget, reconstructor).with_prior(w1, c1),
                }
            } else {
                // Pure equational first (70% on HO goals so `ho_reduce` doesn't starve, 55% on FOF),
                // extensionality fallback for the remainder.
                let eq_pct = if crate::engines::ho_reduce::has_ho_features(&leaf) {
                    70
                } else {
                    55
                };
                let cap_eq = crate::engines::percent(budget.remaining_work(), eq_pct).max(1);
                let mut rec_eq = reconstructor.clone();
                match budget.run_capped(cap_eq, |child| self.solve_leaf(child, &mut rec_eq)) {
                    EngineResult::Proved {
                        proof,
                        work_used,
                        clauses_generated,
                    } => {
                        *reconstructor = rec_eq;
                        EngineResult::Proved {
                            proof,
                            work_used,
                            clauses_generated,
                        }
                    }
                    EngineResult::Incomplete {
                        work_used: w1,
                        clauses_generated: c1,
                        ..
                    } => match attempt_ext(budget, reconstructor) {
                        EngineResult::Proved {
                            proof,
                            work_used: w2,
                            clauses_generated: c2,
                        } => EngineResult::Proved {
                            proof,
                            work_used: w1.saturating_add(w2),
                            clauses_generated: c1.saturating_add(c2),
                        },
                        EngineResult::Incomplete {
                            reason,
                            work_used: w2,
                            clauses_generated: c2,
                        } => EngineResult::Incomplete {
                            reason,
                            work_used: w1.saturating_add(w2),
                            clauses_generated: c1.saturating_add(c2),
                        },
                    },
                }
            }
        } else if let Some(rel_ext) = find_rel_ext_axiom(&self.work_ctx, self.root_problem) {
            self.split_relation(lhs, rhs, rel_ext, budget, reconstructor)
        } else {
            self.solve_leaf(budget, reconstructor)
        }
    }
}
