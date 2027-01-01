use super::*;

impl<G: Clone + Ord> Reduction<G> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn fallback(
        &self,
        problem: &SolverProblem<'_, G>,
        depth: Depth,
        ext: bool,
        congruence: bool,
        atom: Option<CanonicalTerm<G>>,
        last: IncompleteReason,
        search: &mut Search<'_, '_, G>,
    ) -> Attempt<G> {
        if ext {
            let cap = if congruence || atom.is_some() {
                crate::engines::percent(search.remaining(), 45).max(1)
            } else {
                search.remaining()
            };
            if let Some(pf) = search.alternative(cap, |s| self.extensionality(problem, depth, s))? {
                return Ok(pf);
            }
        }
        if depth.ext < MAX_EXT_DEPTH && search.remaining() >= 128 {
            if let CanonicalTerm::Or(a, b) = self.work_goal.term() {
                if [a, b]
                    .iter()
                    .any(|t| matches!(t.as_ref(), CanonicalTerm::Eq(CoreType::Arrow(..), ..)))
                {
                    let cap = crate::engines::percent(search.remaining(), 90);
                    if let Some(pf) = search.alternative(cap, |s| {
                        let ctx = &self.work_ctx;
                        let neg = check(ctx.scoped_term(&CanonicalTerm::Not(a.clone())))?;
                        let child = ctx.extend_hypothesis(neg);
                        let goal = check(child.scoped_term(b))?;
                        let proof = s.descend(problem, &child, &goal, depth.next_ext())?;
                        s.rec
                            .prove_classical_or_goal_in(
                                ctx,
                                check(ctx.scoped_term(a))?,
                                check(ctx.scoped_term(b))?,
                                proof,
                            )
                            .map_err(failure)
                    })? {
                        return Ok(pf);
                    }
                }
            }
        }
        if congruence && search.remaining() >= 128 {
            let cap = if atom.is_some() {
                search.remaining() / 2
            } else {
                search.remaining()
            };
            if let Some(proof) =
                search.alternative(cap, |s| self.head_congruence(problem, depth, s))?
            {
                return Ok(proof);
            }
        }
        if let Some(atom) = atom {
            if search.remaining() >= 256 {
                let split = check(self.work_ctx.scoped_term(&atom))?;
                let cap = crate::engines::percent(search.remaining(), 55);
                let a =
                    search.attempt(cap, |s| self.bool_branch(problem, depth, &atom, true, s))?;
                let b = self.bool_branch(problem, depth, &atom, false, search)?;
                return search
                    .rec
                    .prove_by_bool_cases_in(&self.work_ctx, split, &self.work_goal, a, b)
                    .map_err(failure);
            }
        }
        Err(search
            .budget
            .rejection()
            .unwrap_or(if search.remaining() == 0 {
                IncompleteReason::BudgetExhausted
            } else {
                last
            }))
    }

    fn head_congruence(
        &self,
        problem: &SolverProblem<'_, G>,
        depth: Depth,
        search: &mut Search<'_, '_, G>,
    ) -> Attempt<G> {
        let CanonicalTerm::Eq(_, l, r) = self.work_goal.term() else {
            return Err(IncompleteReason::UnsupportedFragment);
        };
        let ctx = &self.work_ctx;
        let (head, a) = l.application_spine();
        let (_, b) = r.application_spine();
        let mut proof = search
            .rec
            .prove_refl(&check(ctx.scoped_term(head))?)
            .map_err(failure)?;
        for (left, right) in a.into_iter().zip(b) {
            if !search.budget.consume_work(1) {
                return Err(IncompleteReason::BudgetExhausted);
            }
            let lhs = check(ctx.scoped_term(left))?;
            let argument = if left == right {
                search.rec.prove_refl(&lhs).map_err(failure)?
            } else {
                let eq = CanonicalTerm::Eq(
                    lhs.core_type().clone(),
                    Arc::new(left.clone()),
                    Arc::new(right.clone()),
                );
                let goal = check(ctx.scoped_term(&eq))?;
                search.descend(problem, ctx, &goal, depth.next_ext())?
            };
            proof = search
                .rec
                .prove_cong_app(proof, argument)
                .map_err(failure)?;
        }
        Ok(proof)
    }

    fn bool_branch(
        &self,
        problem: &SolverProblem<'_, G>,
        depth: Depth,
        p_t: &CanonicalTerm<G>,
        is_true: bool,
        search: &mut Search<'_, '_, G>,
    ) -> Attempt<G> {
        let work_ctx = &self.work_ctx;
        let work_goal = &self.work_goal;
        let b_rec = &mut *search.rec;
        let val = if is_true {
            CanonicalTerm::Truth
        } else {
            CanonicalTerm::Falsum
        };
        let eq_t = CanonicalTerm::Eq(CoreType::Prop, Arc::new(p_t.clone()), Arc::new(val.clone()));
        let eq_sc = check(work_ctx.scoped_term(&eq_t))?;
        let mut b_ctx = work_ctx.extend_hypothesis(eq_sc);
        let mut b_goal = check(b_ctx.scoped_term(work_goal.term()))?;
        let mut b_wrappers: Vec<HoWrapper<G>> = Vec::new();
        let eq_ref = hyp_ref(&b_ctx, 0);

        // Eagerly rewrite `p_t -> val` up to 4 times in `b_goal` (collapses
        // `f@(f@(f@⊤)) = f@⊤` under `f@⊤ = ⊤` all the way to `⊤ = ⊤`!).
        for _ in 0..4 {
            if !search.budget.consume_work(1) {
                return Err(IncompleteReason::BudgetExhausted);
            }
            let cur_g = b_goal.term().clone();
            let (rw_g, changed) = replace_subterm(&cur_g, p_t, &val, 0);
            if !changed {
                break;
            }
            let pred_body =
                build_leibniz_pred(&cur_g, p_t).ok_or(IncompleteReason::ReconstructionLimit)?;
            let rw_g_sc = check(b_ctx.scoped_term(&rw_g))?;
            let eq_pf = materialize_fact(eq_ref, &b_ctx, b_rec).map_err(failure)?;
            let eq_symm_pf = b_rec.prove_symm_in(&b_ctx, eq_pf).map_err(failure)?;
            b_wrappers.push(HoWrapper::RewriteGoal {
                outer_ctx: b_ctx.clone(),
                orig_goal: cur_g,
                eq_symm_pf,
                pred_body,
            });
            b_goal = rw_g_sc;
        }

        // Rewrite `p_t -> val` in local hypotheses containing `p_t`!
        let hyps_snap: Vec<(FactRef, CanonicalTerm<G>)> = b_ctx
            .hypotheses()
            .iter()
            .enumerate()
            .skip(1)
            .map(|(i, h)| (hyp_ref(&b_ctx, i), h.term().clone()))
            .collect();
        let mut b_known: BTreeSet<CanonicalTerm<G>> = b_ctx
            .hypotheses()
            .iter()
            .map(|h| h.term().clone())
            .collect();
        for (h_ref, h_t) in hyps_snap {
            let mut cur_h = h_t;
            let mut cur_pf_opt: Option<BuiltProof<G>> = None;
            for _ in 0..3 {
                if !search.budget.consume_work(1) {
                    return Err(IncompleteReason::BudgetExhausted);
                }
                let (rw_h, changed) = replace_subterm(&cur_h, p_t, &val, 0);
                if !changed {
                    break;
                }
                let Some(pb) = build_leibniz_pred(&cur_h, p_t) else {
                    break;
                };
                let eq_pf = materialize_fact(eq_ref, &b_ctx, b_rec).map_err(failure)?;
                let base_pf = match cur_pf_opt.take() {
                    Some(pf) => pf,
                    None => materialize_fact(h_ref, &b_ctx, b_rec).map_err(failure)?,
                };
                let next_pf = b_rec
                    .prove_subst_eq_in(&b_ctx, base_pf, eq_pf, &pb, &rw_h)
                    .map_err(failure)?;
                cur_h = rw_h;
                cur_pf_opt = Some(next_pf);
            }
            if let Some(new_pf) = cur_pf_opt {
                if b_known.insert(cur_h) {
                    let stmt = new_pf.statement().clone();
                    b_ctx = b_ctx.extend_hypothesis(stmt.clone());
                    b_goal = check(b_ctx.scoped_term(b_goal.term()))?;
                    b_wrappers.push(HoWrapper::CutLemma { stmt, pf: new_pf });
                }
            }
        }

        let proof = search.direct_or_descend(problem, &b_ctx, &b_goal, depth.next_bool())?;
        unwind_wrappers(proof, b_wrappers, search.rec).map_err(failure)
    }
}
