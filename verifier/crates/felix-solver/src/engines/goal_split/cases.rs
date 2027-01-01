use super::*;

impl<G: Clone + Ord> Branch<'_, '_, G> {
    pub(super) fn try_split_cases(
        &self,
        budget: &mut BudgetTracker,
        reconstructor: &mut ProofReconstructor<'_, G>,
    ) -> Option<EngineResult<G>> {
        // Check for an unsplit local disjunction hypothesis `A ∨ B` (or classical `(A → ⊥) → B` / `(¬A) → B`),
        // a small relevant ground `Or` premise, or (at depth 0) a goal-connected ground atomic premise
        // that unfolds definitionally to an immediate disjunction. Split into two branches.
        enum DisjSource<G> {
            Hyp(usize),
            Premise(usize),
            UnfoldedPremise(usize, HypDefMatch<G>),
            UnfoldedQuantPremise(Box<QuantDisjMatch<G>>),
            CtorExhaustion(Box<CtorExhaustionMatch<G>>),
        }
        // Partition unsplit local `Or` hypotheses into goal-connected (shares an ambient
        // free `Bound` or non-intrinsic `Global` with `work_goal`) vs goal-disconnected.
        // Always split goal-connected `Or` hyps immediately; defer goal-disconnected ones
        // whenever `work_goal` itself has an invertible decomposition (`And`/`Iff`/`SetExt`/
        // goal predicate unfolding) so irrelevant 3-way disjunctions never multiply the tree!
        // Most branches contain no live local disjunction. Build symbol
        // sets on first use, with exactly the same bounded traversal.
        let symbols = std::cell::OnceCell::new();
        let hyp_shares_goal_sym = |term: &CanonicalTerm<G>| -> bool {
            let (goal_bounds, goal_globals) = symbols.get_or_init(|| {
                let mut goal_bounds = BTreeSet::new();
                let mut goal_globals = BTreeSet::new();
                let mut goal_nodes = 0usize;
                crate::dag::scoped(self.work_goal.term(), 0, |t, d| {
                    goal_nodes += 1;
                    if goal_nodes > 256 {
                        return None;
                    }
                    match t {
                        CanonicalTerm::Bound(i) => {
                            if let Some(amb) = i.checked_sub(d) {
                                goal_bounds.insert(amb);
                            }
                        }
                        CanonicalTerm::Global(g) => {
                            goal_globals.insert(g);
                        }
                        _ => {}
                    }
                    Some(())
                });
                (goal_bounds, goal_globals)
            });
            let mut hit = false;
            let mut nodes = 0usize;
            crate::dag::scoped(term, 0, |t, d| {
                nodes += 1;
                if nodes > 256 {
                    return None;
                }
                match t {
                    CanonicalTerm::Bound(i) => {
                        if let Some(amb) = i.checked_sub(d) {
                            if goal_bounds.contains(&amb) {
                                hit = true;
                                return None;
                            }
                        }
                    }
                    CanonicalTerm::Global(g) if goal_globals.contains(g) => {
                        hit = true;
                        return None;
                    }
                    _ => {}
                }
                Some(())
            });
            hit
        };
        let mut disconnected_or_hyp = None;
        let mut connected_or_hyp = None;
        for (ix, h) in self.work_ctx.hypotheses().iter().enumerate() {
            let Some((kind, a, b)) = extract_disj_hyp(h.term()) else {
                continue;
            };
            let has_either = self
                .work_ctx
                .hypotheses()
                .iter()
                .any(|o| *o.term() == a || *o.term() == b);
            if has_either {
                continue;
            }
            if hyp_shares_goal_sym(&a) || hyp_shares_goal_sym(&b) {
                connected_or_hyp = Some((DisjSource::Hyp(ix), kind, a, b));
                break;
            } else if disconnected_or_hyp.is_none() {
                disconnected_or_hyp = Some((DisjSource::Hyp(ix), kind, a, b));
            }
        }
        // A connected local case wins unconditionally. Otherwise only
        // tier two or a disconnected case needs an invertibility query.
        let goal_is_invertible_local = if connected_or_hyp.is_none()
            && (budget.is_tier2() || disconnected_or_hyp.is_some())
        {
            let goal_is_set_ext = matches!(
                self.work_goal.term(),
                CanonicalTerm::Eq(CoreType::Set, l, r) if l != r
            ) && find_ext_axiom(&self.work_ctx, self.root_problem).is_some();
            extract_conj(self.work_goal.term()).is_some()
                || matches!(
                    self.work_goal.term(),
                    CanonicalTerm::Eq(CoreType::Prop, _, _)
                )
                || goal_is_set_ext
                || (self.goal_unfolds < self.max_goal_unfolds
                    && matches!(
                        self.work_goal.term(),
                        CanonicalTerm::App(_, _) | CanonicalTerm::Global(_)
                    )
                    && find_best_goal_pred_def(
                        &self.work_ctx,
                        self.work_goal.term(),
                        self.root_problem,
                        budget.is_tier2(),
                    )
                    .is_some())
        } else {
            false
        };
        let goal_is_invertible = budget.is_tier2() && goal_is_invertible_local;
        let defer_disconnected_or = goal_is_invertible_local
            || (budget.is_tier2() && matches!(self.work_goal.term(), CanonicalTerm::Exists(..)));
        let is_disconnected_local_hyp = connected_or_hyp.is_none()
            && !defer_disconnected_or
            && disconnected_or_hyp.is_some();
        let or_hyp = connected_or_hyp
            .or_else(|| (!defer_disconnected_or).then_some(disconnected_or_hyp).flatten())
            .or_else(|| {
                // In Tier-2, defer premise-`Or` splitting whenever `work_goal` itself has an
                // invertible structural decomposition (`And`, `Iff`, or goal-predicate unfolding),
                // preventing irrelevant premise disjunctions from burning `MAX_SPLIT_DEPTH`!
                if goal_is_invertible {
                    None
                } else {
                    find_relevant_or_premise(
                        &self.work_ctx,
                        self.work_goal.term(),
                        self.root_problem,
                        budget.is_tier2(),
                    )
                    .map(|(p_ix, kind, a, b)| (DisjSource::Premise(p_ix), kind, a, b))
                }
            })
            .or_else(|| {
                if self.depth == 0 && crate::engines::ho_reduce::has_ho_features(self.root_problem)
                {
                    find_relevant_unfoldable_disj_premise(
                        &self.work_ctx,
                        self.work_goal.term(),
                        self.root_problem,
                    )
                    .map(|u| {
                        (
                            DisjSource::UnfoldedPremise(u.p_ix, u.def_match),
                            u.kind,
                            u.left,
                            u.right,
                        )
                    })
                } else {
                    None
                }
            })
            .or_else(|| {
                if budget.is_tier2() && self.depth == 0 {
                    find_relevant_quantified_disj(&self.work_ctx, self.root_problem).map(|q| {
                        let kind = q.kind;
                        let left = q.left.clone();
                        let right = q.right.clone();
                        (
                            DisjSource::UnfoldedQuantPremise(Box::new(q)),
                            kind,
                            left,
                            right,
                        )
                    })
                } else {
                    None
                }
            })
            .or_else(|| {
                if budget.is_tier2() && !goal_is_invertible && self.depth <= 4 {
                    find_relevant_ctor_exhaustion(
                        &self.work_ctx,
                        self.work_goal.term(),
                        self.root_problem,
                    )
                    .filter(|cm| !cm.is_recursive || self.depth == 0 || !cm.had_prior_split)
                    .map(|cm| {
                        let kind = cm.kind;
                        let left = cm.left.clone();
                        let right = cm.right.clone();
                        (DisjSource::CtorExhaustion(Box::new(cm)), kind, left, right)
                    })
                } else {
                    None
                }
            });
        if let Some((or_src, disj_kind, a_t, b_t)) = or_hyp {
            // Inside a decomposed subgoal (`depth > 0`), try `solve_leaf` BEFORE splitting
            // a goal-disconnected local `Or` hypothesis (which shares zero ambient variables
            // or globals with `work_goal`) so irrelevant multi-way disjunctions never multiply
            // decomposed leaves by `3^k` when the leaf already closes directly!
            let mut prior_leaf_w = 0usize;
            let mut prior_leaf_c = 0usize;
            if is_disconnected_local_hyp && self.depth > 0 {
                let leaf_cap = crate::engines::percent(budget.remaining_work(), 65).max(1);
                let mut leaf_rec = reconstructor.clone();
                match budget.run_capped(leaf_cap, |child| self.solve_leaf(child, &mut leaf_rec)) {
                    EngineResult::Proved {
                        proof,
                        work_used,
                        clauses_generated,
                    } => {
                        *reconstructor = leaf_rec;
                        return Some(EngineResult::Proved {
                            proof,
                            work_used,
                            clauses_generated,
                        });
                    }
                    EngineResult::Incomplete {
                        reason,
                        work_used,
                        clauses_generated,
                    } => {
                        if reason.is_rejected()
                            || leaf_rec.rejection().is_some()
                            || budget.remaining_work() == 0
                        {
                            return Some(EngineResult::Incomplete {
                                reason: leaf_rec.rejection().unwrap_or(reason),
                                work_used,
                                clauses_generated,
                            });
                        }
                        prior_leaf_w = work_used;
                        prior_leaf_c = clauses_generated;
                    }
                }
            }
            // For speculative root-level constructor exhaustion (especially recursive datatypes
            // like `nat` that may need structural induction instead of case splitting), reserve
            // a substantial fallback share so `goal_split`'s root `solve_leaf` retry still runs.
            let total_split_cap = match &or_src {
                DisjSource::CtorExhaustion(cm) if self.depth == 0 && cm.is_recursive => {
                    crate::engines::share(budget.remaining_work(), 1, 3)
                }
                DisjSource::CtorExhaustion(_) if self.depth == 0 => {
                    crate::engines::share(budget.remaining_work(), 2, 3)
                }
                _ => budget.remaining_work(),
            };
            if total_split_cap == 0 {
                return if prior_leaf_w > 0 || prior_leaf_c > 0 {
                    Some(EngineResult::Incomplete {
                        reason: IncompleteReason::BudgetExhausted,
                        work_used: prior_leaf_w,
                        clauses_generated: prior_leaf_c,
                    })
                } else {
                    None
                };
            }
            if let (Ok(a_sc), Ok(b_sc)) = (
                self.work_ctx.scoped_term(&a_t),
                self.work_ctx.scoped_term(&b_t),
            ) {
                let ctx_a = self.work_ctx.extend_hypothesis(a_sc.clone());
                let ctx_b = self.work_ctx.extend_hypothesis(b_sc.clone());
                if let (Ok(goal_a), Ok(goal_b)) = (
                    ctx_a.scoped_term(self.work_goal.term()),
                    ctx_b.scoped_term(self.work_goal.term()),
                ) {
                    let split_res = budget.run_capped(total_split_cap, |split_budget| {
                    let b1_pct = if split_budget.is_tier2() && self.depth > 0 {
                        55
                    } else {
                        65
                    };
                    let branch1_cap =
                        crate::engines::percent(split_budget.remaining_work(), b1_pct).max(1);
                    let mut rec1 = reconstructor.clone();
                    match split_budget.run_capped(branch1_cap, |child| {
                        solve_decomposed(
                            &ctx_a,
                            &goal_a,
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
                            proof: pf_a,
                            work_used: w1,
                            clauses_generated: c1,
                        } => {
                            let mut rec2 = rec1;
                            match solve_decomposed(
                                &ctx_b,
                                &goal_b,
                                self.root_problem,
                                self.depth + 1,
                                self.goal_unfolds,
                                &self.unpacked_ex_hyps,
                                &self.unfolded_hyps,
                                split_budget,
                                &mut rec2,
                            ) {
                                EngineResult::Proved {
                                    proof: pf_b,
                                    work_used: w2,
                                    clauses_generated: c2,
                                } => {
                                    let combined =
                                        (|| -> Result<BuiltProof<G>, ReconstructError> {
                                            let disj_pf = match or_src {
                                                DisjSource::Hyp(ix) => {
                                                    rec2.use_hypothesis_in(&self.work_ctx, ix)?
                                                }
                                                DisjSource::Premise(ix) => {
                                                    rec2.use_premise_in(&self.work_ctx, ix)?
                                                }
                                                DisjSource::UnfoldedPremise(p_ix, m) => {
                                                    let p_pf =
                                                        rec2.use_premise_in(&self.work_ctx, p_ix)?;
                                                    let mut def_pf = match m.source {
                                                        ExtSource::Premise(ix) => {
                                                            rec2.use_premise_in(&self.work_ctx, ix)?
                                                        }
                                                        ExtSource::Hyp(ix) => rec2
                                                            .use_hypothesis_in(
                                                                &self.work_ctx,
                                                                ix,
                                                            )?,
                                                    };
                                                    for a in &m.args {
                                                        let a_sc =
                                                            self.work_ctx.scoped_term(a).map_err(
                                                                |_| ReconstructError::CoreCheck,
                                                            )?;
                                                        def_pf =
                                                            rec2.prove_forall_elim(def_pf, a_sc)?;
                                                    }
                                                    if m.flipped {
                                                        def_pf = rec2.prove_symm_in(
                                                            &self.work_ctx,
                                                            def_pf,
                                                        )?;
                                                    }
                                                    rec2.prove_eq_mp(def_pf, p_pf)?
                                                }
                                                DisjSource::UnfoldedQuantPremise(q) => {
                                                    let p_pf = rec2
                                                        .use_premise_in(&self.work_ctx, q.p_ix)?;
                                                    let mut def_pf = match q.def_match.source {
                                                        ExtSource::Premise(ix) => {
                                                            rec2.use_premise_in(&self.work_ctx, ix)?
                                                        }
                                                        ExtSource::Hyp(ix) => rec2
                                                            .use_hypothesis_in(
                                                                &self.work_ctx,
                                                                ix,
                                                            )?,
                                                    };
                                                    for a in &q.def_match.args {
                                                        let a_sc =
                                                            self.work_ctx.scoped_term(a).map_err(
                                                                |_| ReconstructError::CoreCheck,
                                                            )?;
                                                        def_pf =
                                                            rec2.prove_forall_elim(def_pf, a_sc)?;
                                                    }
                                                    if q.def_match.flipped {
                                                        def_pf = rec2.prove_symm_in(
                                                            &self.work_ctx,
                                                            def_pf,
                                                        )?;
                                                    }
                                                    let conj_pf = rec2.prove_eq_mp(def_pf, p_pf)?;
                                                    let mut quant_pf = if q.is_classical {
                                                        let ct = conj_pf.statement().term().clone();
                                                        let Some((_, b0, b1)) = extract_conj(&ct)
                                                        else {
                                                            return Err(
                                                                ReconstructError::CoreCheck,
                                                            );
                                                        };
                                                        if q.take_right {
                                                            let b1_sc = self
                                                                .work_ctx
                                                                .scoped_term(b1)
                                                                .map_err(|_| {
                                                                    ReconstructError::CoreCheck
                                                                })?;
                                                            rec2.prove_classical_and_right_in(
                                                                &self.work_ctx,
                                                                b0,
                                                                b1_sc,
                                                                conj_pf,
                                                            )?
                                                        } else {
                                                            let b0_sc = self
                                                                .work_ctx
                                                                .scoped_term(b0)
                                                                .map_err(|_| {
                                                                    ReconstructError::CoreCheck
                                                                })?;
                                                            rec2.prove_classical_and_left_in(
                                                                &self.work_ctx,
                                                                b0_sc,
                                                                b1,
                                                                conj_pf,
                                                            )?
                                                        }
                                                    } else if q.take_right {
                                                        rec2.prove_and_right(conj_pf)?
                                                    } else {
                                                        rec2.prove_and_left(conj_pf)?
                                                    };
                                                    for st in q.steps {
                                                        quant_pf = match st {
                                                            QuantStep::Forall(a) => {
                                                                let a_sc = self
                                                                    .work_ctx
                                                                    .scoped_term(&a)
                                                                    .map_err(|_| {
                                                                        ReconstructError::CoreCheck
                                                                    })?;
                                                                rec2.prove_forall_elim(
                                                                    quant_pf, a_sc,
                                                                )?
                                                            }
                                                            QuantStep::Imp(g_ix) => {
                                                                let g_pf = rec2.use_hypothesis_in(
                                                                    &self.work_ctx,
                                                                    g_ix,
                                                                )?;
                                                                rec2.prove_imp_elim(quant_pf, g_pf)?
                                                            }
                                                            QuantStep::ImpAnd(g1_ix, g2_ix) => {
                                                                let g1_pf = rec2.use_hypothesis_in(
                                                                    &self.work_ctx,
                                                                    g1_ix,
                                                                )?;
                                                                let g2_pf = rec2.use_hypothesis_in(
                                                                    &self.work_ctx,
                                                                    g2_ix,
                                                                )?;
                                                                let and_pf = rec2
                                                                    .prove_and_intro(g1_pf, g2_pf)?;
                                                                rec2.prove_imp_elim(
                                                                    quant_pf, and_pf,
                                                                )?
                                                            }
                                                        };
                                                    }
                                                    quant_pf
                                                }
                                                DisjSource::CtorExhaustion(cm) => {
                                                    let p_pf = match cm.source {
                                                        ExtSource::Premise(p_ix) => rec2
                                                            .use_premise_in(&self.work_ctx, p_ix)?,
                                                        ExtSource::Hyp(h_ix) => rec2
                                                            .use_hypothesis_in(
                                                                &self.work_ctx,
                                                                h_ix,
                                                            )?,
                                                    };
                                                    let arg_sc = self
                                                        .work_ctx
                                                        .scoped_term(&cm.arg)
                                                        .map_err(|_| ReconstructError::CoreCheck)?;
                                                    let inst_pf =
                                                        rec2.prove_forall_elim(p_pf, arg_sc)?;
                                                    if let Some(g_ix) = cm.guard_hyp_ix {
                                                        let g_pf = rec2.use_hypothesis_in(
                                                            &self.work_ctx,
                                                            g_ix,
                                                        )?;
                                                        rec2.prove_imp_elim(inst_pf, g_pf)?
                                                    } else {
                                                        inst_pf
                                                    }
                                                }
                                            };
                                            match disj_kind {
                                                DisjKind::Or => {
                                                    let imp_a = rec2.prove_imp_intro(a_sc, pf_a)?;
                                                    let imp_b = rec2.prove_imp_intro(b_sc, pf_b)?;
                                                    rec2.prove_or_elim_in(
                                                        &self.work_ctx,
                                                        disj_pf,
                                                        imp_a,
                                                        imp_b,
                                                    )
                                                }
                                                DisjKind::ImpFalsum => rec2
                                                    .prove_classical_disj_elim_in(
                                                        &self.work_ctx,
                                                        disj_pf,
                                                        false,
                                                        a_sc,
                                                        b_sc,
                                                        &self.work_goal,
                                                        pf_a,
                                                        pf_b,
                                                    ),
                                                DisjKind::NotImp => rec2
                                                    .prove_classical_disj_elim_in(
                                                        &self.work_ctx,
                                                        disj_pf,
                                                        true,
                                                        a_sc,
                                                        b_sc,
                                                        &self.work_goal,
                                                        pf_a,
                                                        pf_b,
                                                    ),
                                            }
                                        })();
                                    match combined {
                                        Ok(pf) => {
                                            *reconstructor = rec2;
                                            EngineResult::Proved {
                                                proof: pf,
                                                work_used: w1.saturating_add(w2),
                                                clauses_generated: c1.saturating_add(c2),
                                            }
                                        }
                                        Err(e) => EngineResult::Incomplete {
                                            reason: e.reason(),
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
                    return Some(split_res.with_prior(prior_leaf_w, prior_leaf_c));
                }
            }
            if prior_leaf_w > 0 || prior_leaf_c > 0 {
                return Some(EngineResult::Incomplete {
                    reason: IncompleteReason::BudgetExhausted,
                    work_used: prior_leaf_w,
                    clauses_generated: prior_leaf_c,
                });
            }
        }
        None
    }
}
