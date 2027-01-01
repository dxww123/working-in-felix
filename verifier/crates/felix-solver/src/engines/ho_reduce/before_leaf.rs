use super::*;

impl<G: Clone + Ord> Reduction<G> {
    pub(super) fn try_before_leaf(
        &self,
        problem: &SolverProblem<'_, G>,
        depth: Depth,
        prefer_ext: bool,
        search: &mut Search<'_, '_, G>,
    ) -> Result<Option<BuiltProof<G>>, IncompleteReason> {
        let ctx = &self.work_ctx;
        let goal = &self.work_goal;
        if depth.ext < MAX_EXT_DEPTH && !self.known_hyps.contains(goal.term()) {
            let cap = crate::engines::percent(search.remaining(), 50);
            let proof = match goal.term() {
                CanonicalTerm::Or(a, b)
                    if matches!(a.as_ref(), CanonicalTerm::Falsum)
                        || matches!(b.as_ref(), CanonicalTerm::Falsum) =>
                {
                    // The other disjunct is the only viable constructive choice.
                    // Preserve the ordinary leaf path if search cannot prove it.
                    let left = matches!(b.as_ref(), CanonicalTerm::Falsum);
                    search.alternative(cap, |s| {
                        let a = check(ctx.scoped_term(a))?;
                        let b = check(ctx.scoped_term(b))?;
                        let pf = s.direct_or_descend(
                            problem,
                            ctx,
                            if left { &a } else { &b },
                            depth.next_ext(),
                        )?;
                        if left {
                            s.rec.prove_or_left_in(ctx, pf, b)
                        } else {
                            s.rec.prove_or_right_in(ctx, a, pf)
                        }
                        .map_err(failure)
                    })?
                }
                CanonicalTerm::App(head, right)
                    if matches!(right.as_ref(), CanonicalTerm::Lam(..)) =>
                {
                    search.alternative(cap, |s| {
                        self.transport_argument(problem, depth, s, head, right)
                    })?
                }
                _ => None,
            };
            if proof.is_some() {
                return Ok(proof);
            }
        }
        if prefer_ext {
            let cap = crate::engines::percent(search.remaining(), 65).max(1);
            if let Some(proof) =
                search.alternative(cap, |s| self.extensionality(problem, depth, s))?
            {
                return Ok(Some(proof));
            }
        }
        search.ready()?;
        if let CanonicalTerm::Eq(_, lhs, rhs) = goal.term() {
            if lhs != rhs && (has_beta_redex(lhs) || has_beta_redex(rhs)) {
                if let Some(proof) = search.alternative(search.remaining(), |s| {
                    let l = beta_norm_checked_church(lhs, s.budget)
                        .ok_or(IncompleteReason::ReconstructionLimit)?;
                    let r = beta_norm_checked_church(rhs, s.budget)
                        .ok_or(IncompleteReason::ReconstructionLimit)?;
                    if l != r {
                        return Err(IncompleteReason::Saturated);
                    }
                    let refl = s
                        .rec
                        .prove_refl(&check(ctx.scoped_term(&l))?)
                        .map_err(failure)?;
                    s.rec.prove_convert_in(ctx, refl, goal).map_err(failure)
                })? {
                    return Ok(Some(proof));
                }
            }
        }
        if depth.ext >= MAX_EXT_DEPTH {
            return Ok(None);
        }
        let Some((classical, a, b)) = extract_conj(goal.term()) else {
            return Ok(None);
        };
        let left = check(ctx.scoped_term(a))?;
        let right = check(ctx.scoped_term(b))?;
        // A conjunction split is a speculative route to the original goal.
        // Roll back both halves on failure and let the leaf portfolio spend
        // any remaining work, also for primitive conjunctions. True kernel
        // rejections are terminal through Search::alternative.
        search.alternative(search.remaining(), |branch| {
            let cap = crate::engines::percent(branch.remaining(), 55).max(1);
            let a_pf = branch.attempt(cap, |s| s.descend(problem, ctx, &left, depth.next_ext()))?;
            let b_pf = branch.descend(problem, ctx, &right, depth.next_ext())?;
            if classical {
                branch.rec.prove_classical_and_intro_in(ctx, a_pf, b_pf)
            } else {
                branch.rec.prove_and_intro(a_pf, b_pf)
            }
            .map_err(failure)
        })
    }
}

impl<G: Clone + Ord> Reduction<G> {
    /// Use congruence of P on function arguments. Every P(u) candidate
    /// requires a proof of u = v, including any extensionality subgoals.
    fn transport_argument(
        &self,
        problem: &SolverProblem<'_, G>,
        depth: Depth,
        search: &mut Search<'_, '_, G>,
        head: &CanonicalTerm<G>,
        right: &CanonicalTerm<G>,
    ) -> Attempt<G> {
        let ctx = &self.work_ctx;
        let mut credit = 0;
        let ty = check(ctx.scoped_term(right))?.core_type().clone();
        for (slot, hyp) in ctx.hypotheses().iter().enumerate() {
            if !search.budget.prepay(1, &mut credit) {
                return Err(IncompleteReason::BudgetExhausted);
            }
            let CanonicalTerm::App(op, left) = hyp.term() else {
                continue;
            };
            if op.as_ref() != head || left.as_ref() == right {
                continue;
            }
            let eq = CanonicalTerm::Eq(ty.clone(), left.clone(), Arc::new(right.clone()));
            let target = check(ctx.scoped_term(&eq))?;

            if let Some(proof) = search.alternative(search.remaining(), |s| {
                let arg = s.descend(problem, ctx, &target, depth.next_ext())?;
                let func = s
                    .rec
                    .prove_refl(&check(ctx.scoped_term(head))?)
                    .map_err(failure)?;
                let cong = s.rec.prove_cong_app(func, arg).map_err(failure)?;
                let base = materialize_fact(hyp_ref(ctx, slot), ctx, s.rec).map_err(failure)?;
                s.rec.prove_eq_mp(cong, base).map_err(failure)
            })? {
                return Ok(proof);
            }
        }
        Err(IncompleteReason::Saturated)
    }
}
