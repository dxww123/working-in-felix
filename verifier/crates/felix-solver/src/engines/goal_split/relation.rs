use super::*;

/// Eliminate the outer binder first. The core shifts each argument under
/// all remaining binders, including any point variables of the relation.
fn instantiate_pair<G: Clone>(
    template: &CanonicalTerm<G>,
    first: &CanonicalTerm<G>,
    second: &CanonicalTerm<G>,
    points: usize,
) -> CanonicalTerm<G> {
    let step = felix_core::instantiate_canonical_at(points + 1, first, template);
    felix_core::instantiate_canonical_at(points, second, &step)
}

impl<G: Clone + Ord> Branch<'_, '_, G> {
    pub(super) fn split_relation(
        &self,
        lhs: &Arc<CanonicalTerm<G>>,
        rhs: &Arc<CanonicalTerm<G>>,
        rel_ext: RelExtAxiom<G>,
        budget: &mut BudgetTracker,
        reconstructor: &mut ProofReconstructor<'_, G>,
    ) -> EngineResult<G> {
        // Try guarded relation extensionality (e.g. `circ_assoc`):
        // discharge guards `G0(a, b)` & `G1(a, b)` quickly via `direct`/`prop_inst`,
        // then split `∀x, y. iff_lhs ↔ iff_rhs` into two clean directional subgoals!
        let (a_t, b_t) = if rel_ext.flipped_eq {
            (rhs.as_ref(), lhs.as_ref())
        } else {
            (lhs.as_ref(), rhs.as_ref())
        };
        let inst_ab = |t: &CanonicalTerm<G>, extra: usize| instantiate_pair(t, a_t, b_t, extra);
        let g0_t = inst_ab(&rel_ext.guard0, 0);
        let g1_t = inst_ab(&rel_ext.guard1, 0);
        let mut rec_re = reconstructor.clone();
        let mut prove_guard = |g_t: &CanonicalTerm<G>,
                               rec: &mut ProofReconstructor<'_, G>|
         -> Option<BuiltProof<G>> {
            let g_sc = self.work_ctx.scoped_term(g_t).ok()?;
            let gp = SolverProblem {
                ctx: &self.work_ctx,
                goal: &g_sc,
                premises: self.root_problem.premises,
                task_mode: self.root_problem.task_mode,
                import_base: self.root_problem.import_base,
            };
            let cap = 512.min(budget.remaining_work());
            let mut slice = budget.with_work_cap(cap);
            let result = slice
                .run_capped(cap, |b| crate::engines::direct::run(&gp, b, rec))
                .retry(|| {
                    slice.run_capped(slice.remaining_work(), |b| {
                        crate::engines::prop_inst::run(&gp, b, rec)
                    })
                });
            budget.settle(cap, &slice);
            if let EngineResult::Proved { proof, .. } = result {
                return Some(proof);
            }
            None
        };

        if let (Some(pf_g0), Some(pf_g1), Ok(a_sc), Ok(b_sc)) = (
            prove_guard(&g0_t, &mut rec_re),
            prove_guard(&g1_t, &mut rec_re),
            self.work_ctx.scoped_term(a_t),
            self.work_ctx.scoped_term(b_t),
        ) {
            let ext_b1 = self.work_ctx.extend_binder(CoreType::Set);
            let ext_b2 = ext_b1.extend_binder(CoreType::Set);
            let lhs_xy = inst_ab(&rel_ext.iff_lhs, 2);
            let rhs_xy = inst_ab(&rel_ext.iff_rhs, 2);
            if let (Ok(lx_sc), Ok(rx_sc)) =
                (ext_b2.scoped_term(&lhs_xy), ext_b2.scoped_term(&rhs_xy))
            {
                let ctx_lr = ext_b2.extend_hypothesis(lx_sc.clone());
                let ctx_rl = ext_b2.extend_hypothesis(rx_sc.clone());
                if let (Ok(rx_in_lr), Ok(lx_in_rl)) =
                    (ctx_lr.scoped_term(&rhs_xy), ctx_rl.scoped_term(&lhs_xy))
                {
                    let cap_re = crate::engines::percent(budget.remaining_work(), 70).max(1);
                    let re_attempt = budget.run_capped(cap_re, |b_re| {
                        let branch1_cap = crate::engines::percent(b_re.remaining_work(), 65).max(1);
                        match b_re.run_capped(branch1_cap, |child| {
                            solve_decomposed(
                                &ctx_lr,
                                &rx_in_lr,
                                self.root_problem,
                                self.depth + 1,
                                self.goal_unfolds,
                                &self.unpacked_ex_hyps,
                                &self.unfolded_hyps,
                                child,
                                &mut rec_re,
                            )
                        }) {
                            EngineResult::Proved {
                                proof: pf_lr,
                                work_used: w1,
                                clauses_generated: c1,
                            } => {
                                match solve_decomposed(
                                    &ctx_rl,
                                    &lx_in_rl,
                                    self.root_problem,
                                    self.depth + 1,
                                    self.goal_unfolds,
                                    &self.unpacked_ex_hyps,
                                    &self.unfolded_hyps,
                                    b_re,
                                    &mut rec_re,
                                ) {
                                    EngineResult::Proved {
                                        proof: pf_rl,
                                        work_used: w2,
                                        clauses_generated: c2,
                                    } => {
                                        let combined =
                                            (|| -> Result<BuiltProof<G>, ReconstructError> {
                                                let imp_lr =
                                                    rec_re.prove_imp_intro(lx_sc.clone(), pf_lr)?;
                                                let imp_rl =
                                                    rec_re.prove_imp_intro(rx_sc.clone(), pf_rl)?;
                                                let iff_xy = rec_re.prove_prop_eq_from_iff_in(
                                                    &ext_b2, lx_sc, rx_sc, imp_lr, imp_rl,
                                                )?;
                                                let all_y = rec_re.prove_forall_intro_in(
                                                    &ext_b1,
                                                    CoreType::Set,
                                                    iff_xy,
                                                )?;
                                                let all_xy = rec_re.prove_forall_intro_in(
                                                    &self.work_ctx,
                                                    CoreType::Set,
                                                    all_y,
                                                )?;
                                                let ax_pf = match rel_ext.source {
                                                    ExtSource::Premise(ix) => {
                                                        rec_re.use_premise_in(&self.work_ctx, ix)?
                                                    }
                                                    ExtSource::Hyp(ix) => rec_re
                                                        .use_hypothesis_in(&self.work_ctx, ix)?,
                                                };
                                                let s0 = rec_re.prove_forall_elim(ax_pf, a_sc)?;
                                                let s1 = rec_re.prove_forall_elim(s0, b_sc)?;
                                                let s2 = rec_re.prove_imp_elim(s1, pf_g0)?;
                                                let s3 = rec_re.prove_imp_elim(s2, pf_g1)?;
                                                rec_re.prove_imp_elim(s3, all_xy)
                                            })();
                                        match combined {
                                            Ok(pf) => EngineResult::Proved {
                                                proof: pf,
                                                work_used: w1.saturating_add(w2),
                                                clauses_generated: c1.saturating_add(c2),
                                            },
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
                    });
                    match re_attempt {
                        EngineResult::Proved {
                            proof,
                            work_used,
                            clauses_generated,
                        } => {
                            *reconstructor = rec_re;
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
                    self.solve_leaf(budget, reconstructor)
                }
            } else {
                self.solve_leaf(budget, reconstructor)
            }
        } else {
            self.solve_leaf(budget, reconstructor)
        }
    }
}

#[test]
fn ambient_arguments_survive_both_relation_binders() {
    use CanonicalTerm::Bound;
    type T = CanonicalTerm<u32>;
    let first = T::app(Bound(0), Bound(1));
    let second = Bound(0);
    let guard = T::app(Bound(1), Bound(0));
    assert_eq!(
        instantiate_pair(&guard, &first, &second, 0),
        T::app(first.clone(), second.clone())
    );
    let template = T::app(T::app(Bound(3), Bound(1)), T::app(Bound(2), Bound(0)));
    let result = instantiate_pair(&template, &first, &second, 2);
    assert_eq!(
        result,
        T::app(
            T::app(T::app(Bound(2), Bound(3)), Bound(1)),
            T::app(Bound(2), Bound(0))
        )
    );
}
