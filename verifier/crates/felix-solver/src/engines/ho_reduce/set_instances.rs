use super::*;

impl<G: Clone + Ord> Reduction<G> {
    pub(super) fn instantiate_sets(
        &mut self,
        round: &Round<G>,
        budget: &mut BudgetTracker,
        reconstructor: &mut ProofReconstructor<'_, G>,
    ) {
        // Targeted 1- or 2-step `Set` instantiation of `∀x:Set. ...` (and `∀x,y:Set. ...`) facts
        // that either mention an unfoldable lambda/HO definition head OR still contain inner
        // higher-order quantifiers (`∀X1:$i. (...) => ∀X2:($i>$i). ...`)!
        // Use a separate cross-round cap (`set_def_insts < 16`) to preserve
        // the `total_ho_instances` budget for Step 3 HO axioms.
        if self.set_def_insts < 16 {
            let mut set_q_facts: Vec<(u8, FactRef, CanonicalTerm<G>)> = Vec::new();
            for (ix, h) in self.work_ctx.hypotheses().iter().enumerate() {
                if matches!(h.term(), CanonicalTerm::Forall(CoreType::Set, _)) {
                    set_q_facts.push((0, hyp_ref(&self.work_ctx, ix), h.term().clone()));
                }
            }
            for (ix, emb) in round.embedded_premises.iter().enumerate() {
                let src = FactRef::Premise(ix);
                if round.is_connected(src) && matches!(emb, CanonicalTerm::Forall(CoreType::Set, _))
                {
                    set_q_facts.push((fact_sine_level(src, &round.prem_levels), src, emb.clone()));
                }
            }
            if set_q_facts.is_empty() {
                return;
            }
            let mut goal_set_terms = BTreeSet::new();
            collect_small_set_terms(
                &self.work_ctx,
                self.work_goal.term(),
                0,
                &mut goal_set_terms,
            );
            for h in self.work_ctx.hypotheses() {
                if goal_set_terms.len() >= 12 {
                    break;
                }
                collect_small_set_terms(&self.work_ctx, h.term(), 0, &mut goal_set_terms);
            }
            set_q_facts.sort_by_key(|f| f.0);
            for (_, src, f_term) in set_q_facts {
                if self.set_def_insts >= 16 {
                    break;
                }
                let CanonicalTerm::Forall(CoreType::Set, body) = &f_term else {
                    continue;
                };
                let mentions_def = round.defs.iter().any(|d| {
                    d.source != src
                        && contains_term(body, &felix_core::shift_canonical(1, 0, &d.head), 0)
                });
                let has_inner_ho_imp = (matches!(body.as_ref(), CanonicalTerm::Imp(_, _))
                    || matches!(body.as_ref(), CanonicalTerm::Forall(CoreType::Set, b2) if matches!(b2.as_ref(), CanonicalTerm::Imp(_, _))))
                    && has_ho_quantifier(body);
                // Also trigger 1-binder conditional `Set` equations `∀x:Set. cond(x) => lhs(x) = rhs(x)`
                // when `lhs(t)` matches a ground subterm of `work_goal`.
                let cond_eq_lhs = match body.as_ref() {
                    CanonicalTerm::Imp(_, concl) => match concl.as_ref() {
                        CanonicalTerm::Eq(CoreType::Set, l, _) if has_free_bound(l, 0) => {
                            Some(l.as_ref())
                        }
                        _ => None,
                    },
                    _ => None,
                };
                let mut matched_set_terms: Vec<CanonicalTerm<G>> = Vec::new();
                if let Some(lhs_pat) = cond_eq_lhs {
                    for st in &goal_set_terms {
                        let inst_lhs = felix_core::instantiate_canonical(st, lhs_pat);
                        if contains_term(self.work_goal.term(), &inst_lhs, 0) {
                            matched_set_terms.push(st.clone());
                        }
                    }
                }
                if !mentions_def && !has_inner_ho_imp && matched_set_terms.is_empty() {
                    continue;
                }
                // Special 2-`Set` trigger match for `∀X0:Set. ∀X1:Set. cond(X0, X1) => ...` containing
                // inner HO quantifiers.
                if has_inner_ho_imp {
                    if let CanonicalTerm::Forall(CoreType::Set, b2) = body.as_ref() {
                        if let CanonicalTerm::Imp(cond2, _) = b2.as_ref() {
                            let mut pairs_2: Vec<(CanonicalTerm<G>, CanonicalTerm<G>)> = Vec::new();
                            let mut credit = 0;
                            for h in self.work_ctx.hypotheses() {
                                let mut slots = [None, None];
                                let mut visit = |n| budget.prepay(n, &mut credit).then_some(());
                                let Some(matches) = triggers::match_metered(
                                    cond2,
                                    h.term(),
                                    2,
                                    0,
                                    0,
                                    &mut slots,
                                    &mut visit,
                                ) else {
                                    return;
                                };
                                if matches {
                                    if let [Some(a), Some(b)] = slots {
                                        pairs_2.push((a, b));
                                        if pairs_2.len() == 4 {
                                            break;
                                        }
                                    }
                                }
                            }
                            for (a0, a1) in pairs_2.into_iter().take(4) {
                                if self.set_def_insts >= 16 || !budget.consume_work(2) {
                                    break;
                                }
                                let mut trial_rec = reconstructor.clone();
                                let res = (|| -> Result<BuiltProof<G>, ReconstructError> {
                                    let sc0 = self
                                        .work_ctx
                                        .scoped_term(&a0)
                                        .map_err(|_| ReconstructError::CoreCheck)?;
                                    let sc1 = self
                                        .work_ctx
                                        .scoped_term(&a1)
                                        .map_err(|_| ReconstructError::CoreCheck)?;
                                    let pf = materialize_fact(src, &self.work_ctx, &mut trial_rec)?;
                                    let pf = trial_rec.prove_forall_elim(pf, sc0)?;
                                    trial_rec.prove_forall_elim(pf, sc1)
                                })();
                                if let Ok(inst_pf) = res {
                                    let stmt_t = inst_pf.statement().term().clone();
                                    if !self.known_hyps.contains(&stmt_t)
                                        && self.derived_instances.insert(stmt_t.clone())
                                    {
                                        *reconstructor = trial_rec;
                                        let stmt = inst_pf.statement().clone();
                                        self.work_ctx =
                                            self.work_ctx.extend_hypothesis(stmt.clone());
                                        self.wrappers
                                            .push(HoWrapper::CutLemma { stmt, pf: inst_pf });
                                        self.known_hyps.insert(stmt_t);
                                        self.set_def_insts += 1;
                                        self.progress = true;
                                    }
                                }
                            }
                        }
                    }
                }
                let inst_candidates: Vec<CanonicalTerm<G>> = if !matched_set_terms.is_empty() {
                    matched_set_terms
                } else {
                    goal_set_terms.iter().take(4).cloned().collect()
                };
                for st in &inst_candidates {
                    if self.set_def_insts >= 16 {
                        break;
                    }
                    if !budget.consume_work(1) {
                        break;
                    }
                    let mut trial_rec = reconstructor.clone();
                    let res = (|| -> Result<BuiltProof<G>, ReconstructError> {
                        let st_sc = self
                            .work_ctx
                            .scoped_term(st)
                            .map_err(|_| ReconstructError::CoreCheck)?;
                        let pf = materialize_fact(src, &self.work_ctx, &mut trial_rec)?;
                        trial_rec.prove_forall_elim(pf, st_sc)
                    })();
                    if let Ok(inst_pf) = res {
                        let stmt_t = inst_pf.statement().term().clone();
                        if !self.known_hyps.contains(&stmt_t)
                            && self.derived_instances.insert(stmt_t.clone())
                        {
                            *reconstructor = trial_rec;
                            let stmt = inst_pf.statement().clone();
                            self.work_ctx = self.work_ctx.extend_hypothesis(stmt.clone());
                            self.wrappers
                                .push(HoWrapper::CutLemma { stmt, pf: inst_pf });
                            self.known_hyps.insert(stmt_t);
                            self.set_def_insts += 1;
                            self.progress = true;
                        }
                    }
                }
            }
        }
    }
}
