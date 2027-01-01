use super::*;

impl<G: Clone + Ord> Reduction<G> {
    pub(super) fn strip(
        &mut self,
        problem: &SolverProblem<'_, G>,
        ext_depth: usize,
        budget: &mut BudgetTracker,
    ) {
        // --- Step 1: Strip outer invertible ND rules for ALL `CoreType`s + β-normalize goal ---
        loop {
            if self.strip_depth >= MAX_STRIP_DEPTH {
                break;
            }
            let gt = self.work_goal.term().clone();
            if has_beta_redex(&gt) && !self.failed_beta.contains(&gt) {
                if let Some(norm) =
                    beta_norm_checked(&gt, budget).or_else(|| beta_norm_checked_wide(&gt, budget))
                {
                    if norm != gt {
                        if let Ok(norm_sc) = self.work_ctx.scoped_term(&norm) {
                            self.wrappers.push(HoWrapper::ConvertGoal {
                                outer_ctx: self.work_ctx.clone(),
                                target_goal: self.work_goal.clone(),
                            });
                            self.work_goal = norm_sc;
                            self.progress = true;
                            continue;
                        }
                    }
                } else {
                    self.failed_beta.insert(gt.clone());
                }
            }

            match &gt {
                CanonicalTerm::Forall(ty, body) => {
                    let outer_ctx = self.work_ctx.clone();
                    let next_ctx = self.work_ctx.extend_binder(ty.clone());
                    let Ok(next_goal) = next_ctx.scoped_term(body) else {
                        break;
                    };
                    self.wrappers.push(HoWrapper::ForallIntro {
                        outer_ctx,
                        ty: ty.clone(),
                    });
                    self.work_ctx = next_ctx;
                    self.work_goal = next_goal;
                    // Binder shift invalidated previous `known_hyps` / `unfolded_terms` indices.
                    self.known_hyps = self
                        .work_ctx
                        .hypotheses()
                        .iter()
                        .map(|h| h.term().clone())
                        .collect();
                    self.unfolded_terms.clear();
                    self.unfolded_eqs.clear();
                    self.rewritten_facts.clear();
                    self.derived_instances.clear();
                    self.tried_ho_insts.clear();
                    self.tried_interleaved.clear();
                    self.strip_depth += 1;
                    self.progress = true;
                    continue;
                }
                CanonicalTerm::Imp(a, b)
                    if !(!self.goal_unfolded
                        && budget.is_tier2()
                        && ext_depth < MAX_EXT_DEPTH
                        && extract_conj(&gt).is_some_and(|(_, ca, cb)| {
                            matches!(ca, CanonicalTerm::Forall(_, _))
                                || matches!(cb, CanonicalTerm::Forall(_, _))
                        })) =>
                {
                    let Ok(a_sc) = self.work_ctx.scoped_term(a) else {
                        break;
                    };
                    let next_ctx = self.work_ctx.extend_hypothesis(a_sc.clone());
                    let Ok(next_goal) = next_ctx.scoped_term(b) else {
                        break;
                    };
                    self.wrappers.push(HoWrapper::ImpIntro { premise: a_sc });
                    self.work_ctx = next_ctx;
                    self.work_goal = next_goal;
                    self.known_hyps.insert(a.as_ref().clone());
                    self.strip_depth += 1;
                    self.progress = true;
                    continue;
                }
                CanonicalTerm::Not(a) => {
                    let outer_ctx = self.work_ctx.clone();
                    let Ok(a_sc) = self.work_ctx.scoped_term(a) else {
                        break;
                    };
                    let next_ctx = self.work_ctx.extend_hypothesis(a_sc.clone());
                    let Ok(next_goal) = next_ctx.scoped_term(&CanonicalTerm::Falsum) else {
                        break;
                    };
                    self.wrappers.push(HoWrapper::NotIntro {
                        outer_ctx,
                        premise: a_sc,
                    });
                    self.work_ctx = next_ctx;
                    self.work_goal = next_goal;
                    self.known_hyps.insert(a.as_ref().clone());
                    self.strip_depth += 1;
                    self.progress = true;
                    continue;
                }
                _ => {}
            }

            // Unpack any local existential hypothesis `∃x:ty. body` (for ANY `CoreType`), at most once each.
            let hlen = self.work_ctx.hypotheses().len();
            let ex_hyp = self
                .work_ctx
                .hypotheses()
                .iter()
                .enumerate()
                .find_map(|(ix, h)| {
                    let bottom_ix = hlen - 1 - ix;
                    if self.unpacked_ex_hyps.contains(&bottom_ix) {
                        return None;
                    }
                    if let CanonicalTerm::Exists(ty, body) = h.term() {
                        Some((ix, bottom_ix, ty.clone(), body.as_ref().clone()))
                    } else {
                        None
                    }
                });
            if let Some((hyp_ix, bottom_ix, ty, body)) = ex_hyp {
                let outer_ctx = self.work_ctx.clone();
                let goal_before = self.work_goal.clone();
                let ext_b = self.work_ctx.extend_binder(ty);
                let Ok(body_sc) = ext_b.scoped_term(&body) else {
                    break;
                };
                let Ok(shifted_goal) =
                    ext_b.scoped_term(&felix_core::shift_canonical(1, 0, self.work_goal.term()))
                else {
                    break;
                };
                let ext_h = ext_b.extend_hypothesis(body_sc.clone());
                let Ok(goal_in_h) = ext_h.scoped_term(shifted_goal.term()) else {
                    break;
                };
                self.wrappers.push(HoWrapper::ExistsElim {
                    outer_ctx,
                    hyp_ix,
                    body: body_sc,
                    goal_before,
                });
                self.unpacked_ex_hyps.insert(bottom_ix);
                self.work_ctx = ext_h;
                self.work_goal = goal_in_h;
                self.known_hyps = self
                    .work_ctx
                    .hypotheses()
                    .iter()
                    .map(|h| h.term().clone())
                    .collect();
                self.unfolded_terms.clear();
                self.unfolded_eqs.clear();
                self.rewritten_facts.clear();
                self.derived_instances.clear();
                self.tried_ho_insts.clear();
                self.tried_interleaved.clear();
                self.strip_depth += 1;
                self.progress = true;
                continue;
            }

            // Unpack any higher-order (non-`Set`) existential premise `∃x:ty. body`
            // (e.g. `∃f:($i>$i). ...` in `logical_if_one`).
            let cur_depth = self.work_ctx.types().len();
            let ex_prem = problem.premises.iter().enumerate().find_map(|(ix, p)| {
                if self.unpacked_ex_premises.contains(&ix) {
                    return None;
                }
                let embedded = if cur_depth == 0 {
                    p.fact.term().clone()
                } else {
                    felix_core::shift_canonical(cur_depth, 0, p.fact.term())
                };
                if let CanonicalTerm::Exists(ty, body) = &embedded {
                    if *ty != CoreType::Set {
                        return Some((ix, ty.clone(), body.as_ref().clone()));
                    }
                }
                None
            });
            if let Some((prem_ix, ty, body)) = ex_prem {
                let outer_ctx = self.work_ctx.clone();
                let goal_before = self.work_goal.clone();
                let ext_b = self.work_ctx.extend_binder(ty);
                let Ok(body_sc) = ext_b.scoped_term(&body) else {
                    break;
                };
                let Ok(shifted_goal) =
                    ext_b.scoped_term(&felix_core::shift_canonical(1, 0, self.work_goal.term()))
                else {
                    break;
                };
                let ext_h = ext_b.extend_hypothesis(body_sc.clone());
                let Ok(goal_in_h) = ext_h.scoped_term(shifted_goal.term()) else {
                    break;
                };
                self.wrappers.push(HoWrapper::ExistsElimPremise {
                    outer_ctx,
                    prem_ix,
                    body: body_sc,
                    goal_before,
                });
                self.unpacked_ex_premises.insert(prem_ix);
                self.work_ctx = ext_h;
                self.work_goal = goal_in_h;
                self.known_hyps = self
                    .work_ctx
                    .hypotheses()
                    .iter()
                    .map(|h| h.term().clone())
                    .collect();
                self.unfolded_terms.clear();
                self.unfolded_eqs.clear();
                self.rewritten_facts.clear();
                self.derived_instances.clear();
                self.tried_ho_insts.clear();
                self.tried_interleaved.clear();
                self.strip_depth += 1;
                self.progress = true;
                continue;
            }

            // Unpack local conjunction hypotheses (`A ∧ B` or Felix classical `((A → (B → ⊥)) → ⊥)`)
            // into `A` and `B` so nested HO defs / universals / existentials become directly visible!
            let limit = if matches!(
                budget.profile,
                crate::engines::SearchProfile::Standard | crate::engines::SearchProfile::SetQuantifiers
            ) {
                128
            } else {
                56
            };
            if self.work_ctx.hypotheses().len() < limit {
                let hlen = self.work_ctx.hypotheses().len();
                let mut redundant_and = Vec::new();
                let and_hyp = self
                    .work_ctx
                    .hypotheses()
                    .iter()
                    .enumerate()
                    .find_map(|(ix, h)| {
                        let bottom_ix = hlen - 1 - ix;
                        if self.unpacked_and_hyps.contains(&bottom_ix) {
                            return None;
                        }
                        if let Some((is_classical, a, b)) = extract_conj(h.term()) {
                            if !self.known_hyps.contains(a) || !self.known_hyps.contains(b) {
                                return Some((ix, bottom_ix, is_classical, a.clone(), b.clone()));
                            }
                            redundant_and.push(bottom_ix);
                        }
                        None
                    });
                for bix in redundant_and {
                    self.unpacked_and_hyps.insert(bix);
                }
                if let Some((hyp_ix, bottom_ix, is_classical, a_t, b_t)) = and_hyp {
                    let outer_ctx = self.work_ctx.clone();
                    if let (Ok(a_sc), Ok(b_sc)) =
                        (outer_ctx.scoped_term(&a_t), outer_ctx.scoped_term(&b_t))
                    {
                        let ctx_a = outer_ctx.extend_hypothesis(a_sc.clone());
                        if let Ok(b_in_a) = ctx_a.scoped_term(&b_t) {
                            let ctx_ab = ctx_a.extend_hypothesis(b_in_a);
                            if let Ok(goal_ab) = ctx_ab.scoped_term(self.work_goal.term()) {
                                self.wrappers.push(HoWrapper::AndUnpack {
                                    outer_ctx,
                                    hyp_ix,
                                    left: a_sc,
                                    right: b_sc,
                                    is_classical,
                                });
                                self.unpacked_and_hyps.insert(bottom_ix);
                                self.work_ctx = ctx_ab;
                                self.work_goal = goal_ab;
                                self.known_hyps.insert(a_t);
                                self.known_hyps.insert(b_t);
                                self.strip_depth += 1;
                                self.progress = true;
                                continue;
                            }
                        }
                    }
                }
            }
            break;
        }
    }
}
