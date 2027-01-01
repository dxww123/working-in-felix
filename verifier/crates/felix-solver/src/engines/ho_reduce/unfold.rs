use super::*;

impl<G: Clone + Ord> Reduction<G> {
    pub(super) fn unfold_definitions(
        &mut self,
        round: &Round<G>,
        budget: &mut BudgetTracker,
        reconstructor: &mut ProofReconstructor<'_, G>,
    ) -> Option<macros::FactUses> {
        let mut scan_credit = 0;
        if round.defs.is_empty() {
            return Some(Default::default());
        }
        // This phase only prepends hypotheses. Borrow the immutable tail
        // from its initial context, and scan each new prefix and rewritten
        // goal separately so a preceding unfold can expose the next one.
        let original = self.work_ctx.clone();
        let roots = original
            .hypotheses()
            .iter()
            .enumerate()
            .map(|(i, h)| (hyp_ref(&original, i), h.term()))
            .chain(
                round
                    .embedded_premises
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| round.is_connected(FactRef::Premise(*i)))
                    .map(|(i, p)| (FactRef::Premise(i), p)),
            );
        let index = occurrences::Index::build(roots, occurrences::Scope::Definitions, |n| {
            budget.prepay(n, &mut scan_credit).then_some(())
        })?;
        // Pass 2.1: Full-arity `EqDef` unfolding FIRST (before bare 0-binder goal unfolds!)
        let mut goal = None;
        let mut goal_hits = BTreeMap::new();
        let mut added_hits = BTreeMap::new();
        let mut indexed = original.hypotheses().len();
        let mut guard_index: Option<guarded::GuardIndex<G>> = None;
        let mut guard_credit = 0usize;
        let mut failed_guarded: BTreeSet<(FactRef, CanonicalTerm<G>)> = BTreeSet::new();
        let mut guarded_failures = 0usize;
        const MAX_GUARDED_FAILURES_PER_ROUND: usize = 32;
        for (i, def) in round.defs.iter().enumerate() {
            if self.unfolds_this_round >= MAX_UNFOLDS_PER_ROUND
                || reconstructor.rejection().is_some()
            {
                break;
            }
            if def.is_guarded() && guarded_failures >= MAX_GUARDED_FAILURES_PER_ROUND {
                continue;
            }
            if goal.as_ref() != Some(self.work_goal.term()) {
                goal_hits.clear();
                let roots = [self.work_goal.term()];
                update_hits(
                    roots,
                    &round.defs,
                    i,
                    &mut goal_hits,
                    budget,
                    &mut scan_credit,
                )?;
                goal = Some(self.work_goal.term().clone());
            }
            let hyps = self.work_ctx.hypotheses();
            if hyps.len() > indexed {
                let roots = hyps[..hyps.len() - indexed].iter().map(|h| h.term());
                update_hits(
                    roots,
                    &round.defs,
                    i,
                    &mut added_hits,
                    budget,
                    &mut scan_credit,
                )?;
                indexed = hyps.len();
            }
            let mut occs = goal_hits.remove(&i).unwrap_or_default();
            if let Some(more) = added_hits.remove(&i) {
                occs.extend(more);
            }
            let extra = def.def_arg_order.len() + def.lam_arity;
            for hit in index.hits(&def.head, 0, extra) {
                if matches!(hit.source, FactRef::Premise(_)) && hit.source == def.source {
                    continue;
                }
                if !budget.prepay(extra.saturating_add(1), &mut scan_credit) {
                    return None;
                }
                if let Some(occ) = hit.application(def) {
                    occs.insert(occ);
                }
            }

            for occ in occs {
                if self.unfolds_this_round >= MAX_UNFOLDS_PER_ROUND
                    || reconstructor.rejection().is_some()
                    || (def.is_guarded() && guarded_failures >= MAX_GUARDED_FAILURES_PER_ROUND)
                {
                    break;
                }
                let (eq_pf, rhs_norm, is_cached, mut pending_rec) =
                    if let Some((cached_ref, cached_rhs)) = self.unfolded_eqs.get(&occ).cloned() {
                        let mut trial_rec = reconstructor.clone();
                        let Ok(pf) = materialize_fact(cached_ref, &self.work_ctx, &mut trial_rec)
                        else {
                            continue;
                        };
                        (pf, cached_rhs, true, trial_rec)
                    } else {
                        if def.is_guarded() {
                            if self.unfolded_terms.contains(&occ)
                                || failed_guarded.contains(&(def.source, occ.clone()))
                            {
                                continue;
                            }
                        } else if !self.unfolded_terms.insert(occ.clone()) {
                            continue;
                        }
                        if !budget.consume_work(2) {
                            break;
                        }
                        let gidx_opt = if def.is_guarded() {
                            Some(guard_index.get_or_insert_with(|| {
                                guarded::GuardIndex::build(
                                    &self.work_ctx,
                                    round,
                                    budget,
                                    &mut guard_credit,
                                )
                            }) as &guarded::GuardIndex<G>)
                        } else {
                            None
                        };
                        let mut trial_rec = reconstructor.clone();
                        let Ok((pf, rhs_norm)) = prove_unfold_eq_with_guards(
                            &self.work_ctx,
                            def,
                            &occ,
                            gidx_opt,
                            &mut trial_rec,
                            budget,
                            &mut guard_credit,
                        ) else {
                            if def.is_guarded() {
                                failed_guarded.insert((def.source, occ.clone()));
                                guarded_failures += 1;
                            }
                            continue;
                        };
                        if def.is_guarded() {
                            self.unfolded_terms.insert(occ.clone());
                        }
                        if rhs_norm == occ {
                            continue;
                        }
                        self.unfolds_this_round += 1;
                        (pf, rhs_norm, false, trial_rec)
                    };
                let mut used_eq = false;

                // 2a. Rewrite `work_goal` if `occ` appears free in it (wide cap 1536 + immediate
                //     β-normalization for pure-macro/Church/modal defs!).
                let orig_goal = self.work_goal.term().clone();
                let (rw_goal, goal_changed) = replace_subterm(&orig_goal, &occ, &rhs_norm, 0);
                let rw_goal_norm = if goal_changed && term_size_bounded(&rw_goal, 1536) <= 1536 {
                    beta_norm_checked(&rw_goal, budget).or_else(|| {
                        (def.binder_types.is_empty())
                            .then(|| beta_norm_checked_wide(&rw_goal, budget))
                            .flatten()
                    })
                } else {
                    None
                };
                if let Some(rw_goal_norm) = rw_goal_norm {
                    if let (Some(pred_body), Ok(rw_goal_sc)) = (
                        build_leibniz_pred(&orig_goal, &occ),
                        self.work_ctx.scoped_term(&rw_goal),
                    ) {
                        let mut sym_rec = pending_rec.clone();
                        if let Ok(eq_symm_pf) = sym_rec.prove_symm_in(&self.work_ctx, eq_pf.clone())
                        {
                            pending_rec = sym_rec;
                            used_eq = true;
                            self.wrappers.push(HoWrapper::RewriteGoal {
                                outer_ctx: self.work_ctx.clone(),
                                orig_goal,
                                eq_symm_pf,
                                pred_body,
                            });
                            self.work_goal = rw_goal_sc;
                            self.goal_unfolded = true;
                            if rw_goal_norm != rw_goal {
                                if let Ok(norm_sc) = self.work_ctx.scoped_term(&rw_goal_norm) {
                                    self.wrappers.push(HoWrapper::ConvertGoal {
                                        outer_ctx: self.work_ctx.clone(),
                                        target_goal: self.work_goal.clone(),
                                    });
                                    self.work_goal = norm_sc;
                                }
                            }
                            self.progress = true;
                        }
                    }
                }
                if def.binder_types.is_empty() && occ == def.head && def.lam_arity > 0 {
                    if used_eq {
                        *reconstructor = pending_rec;
                    }
                    continue;
                }

                // 2b. Bind `eq_pf` (if fresh) and cache its `FactRef` in `unfolded_eqs` so later
                //     rounds can reuse it on newly derived hypotheses. Rewrite facts in
                //     priority order (`to_bind.len() < 10`).
                let mut added_here = 0usize;
                let eq_t = eq_pf.statement().term().clone();
                let mut to_bind: Vec<BuiltProof<G>> = Vec::new();
                if self.work_ctx.hypotheses().len() < 72 {
                    if !is_cached
                        && !self.known_hyps.contains(&eq_t)
                        && term_size_bounded(&eq_t, 384) <= 384
                    {
                        to_bind.push(eq_pf.clone());
                        used_eq = true;
                    }
                    let mut facts_to_rewrite: Vec<(u8, usize, FactRef, CanonicalTerm<G>)> = self
                        .work_ctx
                        .hypotheses()
                        .iter()
                        .enumerate()
                        .map(|(i, h)| {
                            let fref = hyp_ref(&self.work_ctx, i);
                            let sz = term_size_bounded(h.term(), 256);
                            (0u8, sz, fref, h.term().clone())
                        })
                        .collect();
                    for (p_ix, emb) in round.embedded_premises.iter().enumerate() {
                        let src = FactRef::Premise(p_ix);
                        if def.source != src && round.is_connected(src) {
                            let lvl = fact_sine_level(src, &round.prem_levels);
                            let sz = term_size_bounded(emb, 256);
                            facts_to_rewrite.push((lvl, sz, src, emb.clone()));
                        }
                    }
                    facts_to_rewrite.sort_by_key(|(lvl, sz, _, _)| (*lvl, *sz));
                    let skip_def_sources =
                        round.defs.len() > 8 || (def.binder_types.is_empty() && def.lam_arity == 0);
                    for (_, sz, f_ref, f_t) in facts_to_rewrite {
                        if to_bind.len() >= 10 {
                            break;
                        }
                        if !budget.prepay(1 + sz / 32, &mut scan_credit) {
                            break;
                        }
                        if f_t == eq_t
                            || (skip_def_sources && round.defs.iter().any(|d| d.source == f_ref))
                            || self.rewritten_facts.contains(&(f_ref, occ.clone()))
                        {
                            continue;
                        }
                        let (rw_h, h_changed) = replace_subterm(&f_t, &occ, &rhs_norm, 0);
                        if !h_changed || term_size_bounded(&rw_h, 384) > 384 {
                            continue;
                        }
                        let Some(rw_h_norm) = beta_norm_checked(&rw_h, budget) else {
                            continue;
                        };
                        self.rewritten_facts.insert((f_ref, occ.clone()));
                        if term_size_bounded(&rw_h_norm, 384) > 384
                            || self.known_hyps.contains(&rw_h_norm)
                            || to_bind.iter().any(|p| p.statement().term() == &rw_h_norm)
                        {
                            continue;
                        }
                        if let Some(pred_body) = build_leibniz_pred(&f_t, &occ) {
                            let mut rw_rec = pending_rec.clone();
                            let res = (|| -> Result<BuiltProof<G>, ReconstructError> {
                                let h_pf = materialize_fact(f_ref, &self.work_ctx, &mut rw_rec)?;
                                let mut sub_pf = rw_rec.prove_subst_eq_in(
                                    &self.work_ctx,
                                    h_pf,
                                    eq_pf.clone(),
                                    &pred_body,
                                    &rw_h,
                                )?;
                                if rw_h_norm != rw_h {
                                    let norm_sc = self
                                        .work_ctx
                                        .scoped_term(&rw_h_norm)
                                        .map_err(|_| ReconstructError::CoreCheck)?;
                                    sub_pf = rw_rec.prove_convert_in(
                                        &self.work_ctx,
                                        sub_pf,
                                        &norm_sc,
                                    )?;
                                }
                                Ok(sub_pf)
                            })();
                            if let Ok(new_h_pf) = res {
                                pending_rec = rw_rec;
                                used_eq = true;
                                to_bind.push(new_h_pf);
                            }
                        }
                    }
                }
                if used_eq {
                    *reconstructor = pending_rec;
                }
                for (bind_idx, pf_to_bind) in to_bind.into_iter().enumerate() {
                    let weakened = if added_here == 0 {
                        pf_to_bind
                    } else {
                        pf_to_bind.weaken_hypotheses(added_here)
                    };
                    let stmt = weakened.statement().clone();
                    let is_eq_bind = !is_cached && bind_idx == 0 && stmt.term() == &eq_t;
                    self.known_hyps.insert(stmt.term().clone());
                    self.work_ctx = self.work_ctx.extend_hypothesis(stmt.clone());
                    self.wrappers
                        .push(HoWrapper::CutLemma { stmt, pf: weakened });
                    if is_eq_bind {
                        let eq_ref = hyp_ref(&self.work_ctx, 0);
                        self.unfolded_eqs
                            .insert(occ.clone(), (eq_ref, rhs_norm.clone()));
                    }
                    added_here += 1;
                    self.progress = true;
                }
            }
        }
        macros::FactUses::capture(round, &original, &index, budget, &mut scan_credit)
    }
}
impl<G: Clone + Ord> Reduction<G> {
    pub(super) fn rewrite_compounds(
        &mut self,
        round: &Round<G>,
        budget: &mut BudgetTracker,
        reconstructor: &mut ProofReconstructor<'_, G>,
    ) {
        // Step 2b+: Rewrite occurrences of ground compound `Arrow`-typed equalities
        // (`F @ a = G @ b` at type `A -> B`), ground `Set` constant-alias equalities
        // (`compound = c` where `c` is an atomic constant occurring elsewhere),
        // AND ground `Set` trigger-exposing equalities (`F @ ... = G @ ...` where `G` is
        // a different head appearing in a connected HO `Forall` axiom) inside `work_goal`!
        if self.unfolds_this_round < MAX_UNFOLDS_PER_ROUND {
            struct GoalEqRewrite<G> {
                src: FactRef,
                lhs: CanonicalTerm<G>,
                rhs: CanonicalTerm<G>,
                flipped: bool,
                is_set: bool,
            }
            let mut arrow_eqs: Vec<GoalEqRewrite<G>> = Vec::new();
            let collect_arrow_eq =
                |src: FactRef, t: &CanonicalTerm<G>, out: &mut Vec<GoalEqRewrite<G>>| {
                    if let CanonicalTerm::Eq(eq_ty, l, r) = t {
                        let is_arrow = matches!(eq_ty, CoreType::Arrow(_, _));
                        let is_set = *eq_ty == CoreType::Set;
                        if is_arrow || is_set {
                            for (lhs, rhs, flipped) in [
                                (l.as_ref(), r.as_ref(), false),
                                (r.as_ref(), l.as_ref(), true),
                            ] {
                                if matches!(lhs, CanonicalTerm::App(_, _))
                                    && lhs != rhs
                                    && !contains_term(rhs, lhs, 0)
                                    && term_size_bounded(rhs, 128) <= 128
                                {
                                    out.push(GoalEqRewrite {
                                        src,
                                        lhs: lhs.clone(),
                                        rhs: rhs.clone(),
                                        flipped,
                                        is_set,
                                    });
                                }
                            }
                        }
                    }
                };
            for (ix, h) in self.work_ctx.hypotheses().iter().enumerate() {
                collect_arrow_eq(hyp_ref(&self.work_ctx, ix), h.term(), &mut arrow_eqs);
            }
            for (ix, emb) in round.embedded_premises.iter().enumerate() {
                if round.is_connected(FactRef::Premise(ix)) {
                    collect_arrow_eq(FactRef::Premise(ix), emb, &mut arrow_eqs);
                }
            }
            for GoalEqRewrite {
                src,
                lhs,
                rhs,
                flipped,
                is_set,
            } in arrow_eqs
            {
                if self.unfolds_this_round >= MAX_UNFOLDS_PER_ROUND {
                    break;
                }
                let orig_goal = self.work_goal.term().clone();
                if !contains_term(&orig_goal, &lhs, 0) {
                    continue;
                }
                // Never revert an already-unfolded target back into an opaque constant!
                if self.unfolded_terms.contains(&rhs) {
                    continue;
                }
                let rhs_is_useful = if is_set {
                    // For ground `Set` equalities, ONLY fire when:
                    // (a) `rhs` is an atomic constant (`Global`/`Bound`) occurring in
                    //     another fact (normalizes `compound -> c` before clausification!), OR
                    // (b) `rhs` is a compound `App` with a DIFFERENT head appearing in a
                    //     connected HO `Forall` axiom (exposes multi-trigger heads like `G`!).
                    let is_used_const =
                        matches!(&rhs, CanonicalTerm::Global(_) | CanonicalTerm::Bound(_))
                            && (self.work_ctx.hypotheses().iter().enumerate().any(|(i, h)| {
                                hyp_ref(&self.work_ctx, i) != src
                                    && contains_term(h.term(), &rhs, 0)
                            }) || round.embedded_premises.iter().enumerate().any(
                                |(ix, emb)| {
                                    FactRef::Premise(ix) != src
                                        && round.is_connected(FactRef::Premise(ix))
                                        && contains_term(emb, &rhs, 0)
                                },
                            ));
                    let exposes_ho_head = matches!(&rhs, CanonicalTerm::App(_, _)) && {
                        let lh = lhs.application_spine().0;
                        let rh = rhs.application_spine().0;
                        rh != lh
                            && matches!(rh, CanonicalTerm::Global(_) | CanonicalTerm::Intrinsic(_))
                            && (self.work_ctx.hypotheses().iter().any(|h| {
                                has_ho_quantifier(h.term()) && contains_term(h.term(), rh, 0)
                            }) || round.embedded_premises.iter().enumerate().any(
                                |(ix, emb)| {
                                    round.is_connected(FactRef::Premise(ix))
                                        && has_ho_quantifier(emb)
                                        && contains_term(emb, rh, 0)
                                },
                            ))
                    };
                    is_used_const || exposes_ho_head
                } else {
                    // For `Arrow` equalities: fire when `rhs` introduces a `Lam`, a defined
                    // `EqDef` head, is strictly smaller, OR introduces an application whose head
                    // appears in a connected `Forall` axiom!
                    let rhs_head_in_forall = matches!(&rhs, CanonicalTerm::App(_, _)) && {
                        let rh = rhs.application_spine().0;
                        matches!(rh, CanonicalTerm::Global(_) | CanonicalTerm::Intrinsic(_))
                            && (self.work_ctx.hypotheses().iter().any(|h| {
                                matches!(h.term(), CanonicalTerm::Forall(_, _))
                                    && contains_term(h.term(), rh, 0)
                            }) || round.embedded_premises.iter().enumerate().any(
                                |(ix, emb)| {
                                    round.is_connected(FactRef::Premise(ix))
                                        && matches!(emb, CanonicalTerm::Forall(_, _))
                                        && contains_term(emb, rh, 0)
                                },
                            ))
                    };
                    matches!(rhs, CanonicalTerm::Lam(_, _))
                        || round.defs.iter().any(|d| contains_term(&rhs, &d.head, 0))
                        || term_size_bounded(&rhs, 64) < term_size_bounded(&lhs, 64)
                        || rhs_head_in_forall
                };
                if !rhs_is_useful || !self.unfolded_terms.insert(lhs.clone()) {
                    continue;
                }
                if !budget.consume_work(2) {
                    break;
                }
                let rhs_norm = beta_norm(&rhs, budget);
                let (rw_goal, goal_changed) = replace_subterm(&orig_goal, &lhs, &rhs_norm, 0);
                if goal_changed && term_size_bounded(&rw_goal, 384) <= 384 {
                    if let (Some(pred_body), Ok(rw_goal_sc)) = (
                        build_leibniz_pred(&orig_goal, &lhs),
                        self.work_ctx.scoped_term(&rw_goal),
                    ) {
                        let mut rw_rec = reconstructor.clone();
                        let res = (|| -> Result<BuiltProof<G>, ReconstructError> {
                            let mut eq_pf = materialize_fact(src, &self.work_ctx, &mut rw_rec)?;
                            if flipped {
                                eq_pf = rw_rec.prove_symm_in(&self.work_ctx, eq_pf)?;
                            }
                            if rhs_norm != rhs {
                                let CanonicalTerm::Eq(eq_ty, eq_l, _) = eq_pf.statement().term()
                                else {
                                    return Err(ReconstructError::CoreCheck);
                                };
                                let tgt = CanonicalTerm::Eq(
                                    eq_ty.clone(),
                                    eq_l.clone(),
                                    Arc::new(rhs_norm.clone()),
                                );
                                let tgt_sc = self
                                    .work_ctx
                                    .scoped_term(&tgt)
                                    .map_err(|_| ReconstructError::CoreCheck)?;
                                eq_pf = rw_rec.prove_convert_in(&self.work_ctx, eq_pf, &tgt_sc)?;
                            }
                            rw_rec.prove_symm_in(&self.work_ctx, eq_pf)
                        })();
                        if let Ok(eq_symm_pf) = res {
                            *reconstructor = rw_rec;
                            self.wrappers.push(HoWrapper::RewriteGoal {
                                outer_ctx: self.work_ctx.clone(),
                                orig_goal,
                                eq_symm_pf,
                                pred_body,
                            });
                            self.work_goal = rw_goal_sc;
                            self.goal_unfolded = true;
                            self.unfolds_this_round += 1;
                            self.progress = true;
                        }
                    }
                }
            }
        }
    }
}

/// Index only the changed goal or newly prepended hypotheses. The
/// immutable remainder was indexed once before processing definitions.
fn update_hits<'a, G: Clone + Ord + 'a>(
    roots: impl IntoIterator<Item = &'a CanonicalTerm<G>>,
    defs: &[EqDef<G>],
    next: usize,
    hits: &mut BTreeMap<usize, BTreeSet<CanonicalTerm<G>>>,
    budget: &mut BudgetTracker,
    credit: &mut usize,
) -> Option<()> {
    let index = occurrences::Index::build(
        roots.into_iter().map(|t| ((), t)),
        occurrences::Scope::Definitions,
        |n| budget.prepay(n, credit).then_some(()),
    )?;
    for (i, def) in defs.iter().enumerate().skip(next) {
        budget.prepay(1, credit).then_some(())?;
        let extra = def.def_arg_order.len() + def.lam_arity;
        for hit in index.hits(&def.head, 0, extra) {
            budget
                .prepay(extra.saturating_add(1), credit)
                .then_some(())?;
            if let Some(occ) = hit.application(def) {
                hits.entry(i).or_default().insert(occ);
            }
        }
    }
    Some(())
}
