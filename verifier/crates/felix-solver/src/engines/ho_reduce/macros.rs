use super::*;

impl<G: Clone + Ord> Reduction<G> {
    pub(super) fn unfold_macros(
        &mut self,
        round: &mut Round<G>,
        mut used: FactUses,
        budget: &mut BudgetTracker,
        reconstructor: &mut ProofReconstructor<'_, G>,
    ) {
        let mut scan_credit = 0;
        // Pure macros are closed lambda definitions whose head has no
        // rigid use outside definitions. Inspect each statement once,
        // retaining ordinary occurrences for the subsequent rewrite.
        let candidates = candidates(&round.defs);
        if candidates.is_empty()
            || used
                .extend(&self.work_ctx, &candidates, budget, &mut scan_credit)
                .is_none()
        {
            return;
        }
        round.pure_macro_sources = candidates
            .iter()
            .filter(|d| !used.index.rigid.contains(&d.source))
            .map(|d| d.source)
            .collect();

        let mut goal = None;
        let mut in_goal = MacroUses::default();

        for def in &candidates {
            if self.unfolds_this_round >= MAX_UNFOLDS_PER_ROUND
                || reconstructor.rejection().is_some()
            {
                break;
            }
            if !round.pure_macro_sources.contains(&def.source)
                || self.unfolded_terms.contains(&def.head)
            {
                continue;
            }
            if used
                .extend(&self.work_ctx, &candidates, budget, &mut scan_credit)
                .is_none()
            {
                return;
            }
            if goal.as_ref() != Some(self.work_goal.term()) {
                in_goal = MacroUses::default();
                if in_goal
                    .record(
                        [((), self.work_goal.term())],
                        &candidates,
                        budget,
                        &mut scan_credit,
                    )
                    .is_none()
                {
                    return;
                }
                goal = Some(self.work_goal.term().clone());
            }
            let facts = used.index.facts.get(&def.source);
            if facts.is_none() && !in_goal.facts.contains_key(&def.source) {
                continue;
            }
            let occ = &def.head;
            self.unfolded_terms.insert(occ.clone());
            if !budget.consume_work(2) {
                break;
            }
            let mut trial_rec = reconstructor.clone();
            let Ok((eq_pf, rhs_norm)) =
                prove_unfold_eq(&self.work_ctx, def, occ, &mut trial_rec, budget)
            else {
                continue;
            };
            if &rhs_norm == occ {
                continue;
            }
            *reconstructor = trial_rec;
            self.rewrite_macro_goal(occ, &rhs_norm, &eq_pf, budget, reconstructor);
            if let Some(facts) = facts {
                if !matches!(self.work_goal.term(), CanonicalTerm::Eq(..))
                    && self.work_ctx.hypotheses().len() < 72
                    && reconstructor.rejection().is_none()
                {
                    self.rewrite_macro_facts(
                        round,
                        facts,
                        (occ, &rhs_norm, &eq_pf),
                        budget,
                        reconstructor,
                    );
                }
            }
        }
    }

    fn rewrite_macro_goal(
        &mut self,
        occ: &CanonicalTerm<G>,
        rhs: &CanonicalTerm<G>,
        eq_pf: &BuiltProof<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) {
        let orig_goal = self.work_goal.term().clone();
        let (rw_goal, changed) = replace_subterm(&orig_goal, occ, rhs, 0);
        if !changed || term_size_bounded(&rw_goal, 2048) > 2048 {
            return;
        }
        let closed = matches!(&orig_goal, CanonicalTerm::Eq(CoreType::Arrow(..), ..))
            && !has_ho_quantifier(&orig_goal);
        let norm = if closed {
            beta_norm_checked_church(&rw_goal, budget)
        } else {
            beta_norm_checked_wide(&rw_goal, budget)
        };
        let Some(norm) = norm else { return };
        let Some(pred_body) = build_leibniz_pred(&orig_goal, occ) else {
            return;
        };
        let Ok(goal) = self.work_ctx.scoped_term(&rw_goal) else {
            return;
        };
        let mut trial = rec.clone();
        let Ok(eq_symm_pf) = trial.prove_symm_in(&self.work_ctx, eq_pf.clone()) else {
            return;
        };
        *rec = trial;
        self.wrappers.push(HoWrapper::RewriteGoal {
            outer_ctx: self.work_ctx.clone(),
            orig_goal,
            eq_symm_pf,
            pred_body,
        });
        self.work_goal = goal;
        self.goal_unfolded = true;
        if norm != rw_goal {
            if let Ok(normal) = self.work_ctx.scoped_term(&norm) {
                self.wrappers.push(HoWrapper::ConvertGoal {
                    outer_ctx: self.work_ctx.clone(),
                    target_goal: self.work_goal.clone(),
                });
                self.work_goal = normal;
            }
        }
        self.unfolds_this_round += 1;
        self.pure_macro_unfolded = true;
        self.progress = true;
    }

    fn rewrite_macro_facts(
        &mut self,
        round: &Round<G>,
        matching: &BTreeSet<FactRef>,
        rewrite: (&CanonicalTerm<G>, &CanonicalTerm<G>, &BuiltProof<G>),
        budget: &mut BudgetTracker,
        reconstructor: &mut ProofReconstructor<'_, G>,
    ) {
        let (occ, rhs_norm, eq_pf) = rewrite;
        // Visit only matching facts, newest hypothesis first and premises
        // in input order. The index stores stable levels, not stack slots.
        let local = matching.range(FactRef::HypFromBottom(0)..).rev();
        let imported = matching.range(..FactRef::HypFromBottom(0));
        let facts = local.chain(imported).copied();
        let mut to_bind: Vec<BuiltProof<G>> = Vec::new();
        for f_ref in facts {
            let f_t = match f_ref {
                FactRef::Premise(i) => &round.embedded_premises[i],
                FactRef::HypFromBottom(i) => {
                    self.work_ctx.hypotheses()[self.work_ctx.hypotheses().len() - 1 - i].term()
                }
            };

            if to_bind.len() >= 2 {
                break;
            }
            let (rw_h, h_changed) = replace_subterm(f_t, occ, rhs_norm, 0);
            if !h_changed || term_size_bounded(&rw_h, 768) > 768 {
                continue;
            }
            let Some(rw_h_norm) = beta_norm_checked_wide(&rw_h, budget) else {
                continue;
            };
            if term_size_bounded(&rw_h_norm, 768) > 768
                || self.known_hyps.contains(&rw_h_norm)
                || to_bind.iter().any(|p| p.statement().term() == &rw_h_norm)
            {
                continue;
            }
            if let Some(pred_body) = build_leibniz_pred(f_t, occ) {
                let mut rw_rec = reconstructor.clone();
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
                        sub_pf = rw_rec.prove_convert_in(&self.work_ctx, sub_pf, &norm_sc)?;
                    }
                    Ok(sub_pf)
                })();
                if let Ok(new_h_pf) = res {
                    *reconstructor = rw_rec;
                    to_bind.push(new_h_pf);
                }
            }
        }
        for (added_here, pf_to_bind) in to_bind.into_iter().enumerate() {
            let weakened = if added_here == 0 {
                pf_to_bind
            } else {
                pf_to_bind.weaken_hypotheses(added_here)
            };
            let stmt = weakened.statement().clone();
            self.known_hyps.insert(stmt.term().clone());
            self.work_ctx = self.work_ctx.extend_hypothesis(stmt.clone());
            self.wrappers
                .push(HoWrapper::CutLemma { stmt, pf: weakened });
            self.unfolds_this_round += 1;
            self.pure_macro_unfolded = true;
            self.progress = true;
        }
    }
}

/// Only macro occurrence identities survive a goal rewrite or hypothesis
/// extension. The actual substitution and proof are checked in the new context.
struct MacroUses<S> {
    facts: BTreeMap<FactRef, BTreeSet<S>>,
    rigid: BTreeSet<FactRef>,
}
impl<S> Default for MacroUses<S> {
    fn default() -> Self {
        Self {
            facts: BTreeMap::new(),
            rigid: BTreeSet::new(),
        }
    }
}
impl<S: Ord + Copy> MacroUses<S> {
    fn record<'a, G: Clone + Ord + 'a>(
        &mut self,
        roots: impl IntoIterator<Item = (S, &'a CanonicalTerm<G>)>,
        candidates: &[&EqDef<G>],
        budget: &mut BudgetTracker,
        credit: &mut usize,
    ) -> Option<()> {
        let roots = roots.into_iter().map(|(src, t)| {
            let rigid = rigid(t);
            ((src, rigid), t)
        });
        let index = occurrences::Index::build(roots, occurrences::Scope::Definitions, |n| {
            budget.prepay(n, credit).then_some(())
        })?;
        self.collect(&index, candidates, Some, budget, credit)
    }

    fn collect<G: Clone + Ord, U: Copy>(
        &mut self,
        index: &occurrences::Index<'_, G, U>,
        candidates: &[&EqDef<G>],
        mut source: impl FnMut(U) -> Option<(S, bool)>,
        budget: &mut BudgetTracker,
        credit: &mut usize,
    ) -> Option<()> {
        for def in candidates {
            budget.prepay(1, credit).then_some(())?;
            for hit in index.hits(&def.head, 0, 0) {
                budget.prepay(1, credit).then_some(())?;
                if unshift_canonical(hit.term, hit.depth, 0).as_ref() != Some(&def.head) {
                    continue;
                }
                let Some((src, rigid)) = source(hit.source) else {
                    continue;
                };
                self.facts.entry(def.source).or_default().insert(src);
                if rigid {
                    self.rigid.insert(def.source);
                }
            }
        }
        Some(())
    }
}

fn rigid<G>(t: &CanonicalTerm<G>) -> bool {
    matches!(
        t,
        CanonicalTerm::Forall(_, _)
            | CanonicalTerm::Eq(CoreType::Arrow(_, _) | CoreType::Set, _, _)
    )
}

fn candidates<G>(defs: &[EqDef<G>]) -> Vec<&EqDef<G>> {
    defs.iter()
        .filter(|d| !d.is_guarded() && d.binder_types.is_empty() && d.lam_arity > 0)
        .collect()
}

/// The definition pass has already indexed the immutable hypotheses and
/// connected premises. Retain only their exact macro hits as stable levels.
/// The intervening passes prepend facts, so only that prefix needs scanning.
#[derive(Default)]
pub(super) struct FactUses {
    index: MacroUses<FactRef>,
    indexed: usize,
}

impl FactUses {
    pub(super) fn capture<G: Clone + Ord>(
        round: &Round<G>,
        ctx: &ProofContext<G>,
        index: &occurrences::Index<'_, G, FactRef>,
        budget: &mut BudgetTracker,
        credit: &mut usize,
    ) -> Option<Self> {
        let mut out = Self {
            indexed: ctx.hypotheses().len(),
            ..Self::default()
        };
        let candidates = candidates(&round.defs);
        if candidates.is_empty() {
            return Some(out);
        }
        let definitions: BTreeSet<_> = round.defs.iter().map(|d| d.source).collect();
        let classify = |src| {
            if definitions.contains(&src) {
                return None;
            }
            let t = match src {
                FactRef::Premise(i) => &round.embedded_premises[i],
                FactRef::HypFromBottom(i) => {
                    ctx.hypotheses()[ctx.hypotheses().len() - 1 - i].term()
                }
            };
            Some((src, rigid(t)))
        };
        out.index
            .collect(index, &candidates, classify, budget, credit)?;
        Some(out)
    }

    fn extend<G: Clone + Ord>(
        &mut self,
        ctx: &ProofContext<G>,
        candidates: &[&EqDef<G>],
        budget: &mut BudgetTracker,
        credit: &mut usize,
    ) -> Option<()> {
        let current = ctx.hypotheses();
        let count = current.len().checked_sub(self.indexed)?;
        if count > 0 {
            let added = current[..count]
                .iter()
                .enumerate()
                .map(|(i, h)| (hyp_ref(ctx, i), h.term()));
            self.index.record(added, candidates, budget, credit)?;
            self.indexed = current.len();
        }
        Some(())
    }
}
