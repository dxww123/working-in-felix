use super::*;

impl<G: Clone + Ord> Reduction<G> {
    pub(super) fn extensionality(
        &self,
        problem: &SolverProblem<'_, G>,
        depth: Depth,
        search: &mut Search<'_, '_, G>,
    ) -> Attempt<G> {
        let ctx = &self.work_ctx;
        match self.work_goal.term() {
            CanonicalTerm::Eq(ty @ CoreType::Arrow(dom, cod), l, r) if l != r => {
                let nested = ctx.extend_binder(dom.as_ref().clone());
                let apply = |f: &CanonicalTerm<G>| {
                    Arc::new(CanonicalTerm::App(
                        Arc::new(felix_core::shift_canonical(1, 0, f)),
                        Arc::new(CanonicalTerm::Bound(0)),
                    ))
                };
                let raw = CanonicalTerm::Eq(cod.as_ref().clone(), apply(l), apply(r));
                let goal = check(nested.scoped_term(&beta_norm(&raw, search.budget)))?;
                let mut pf = search.descend(problem, &nested, &goal, depth.next_ext())?;
                if goal.term() != &raw {
                    let target = check(nested.scoped_term(&raw))?;
                    pf = search
                        .rec
                        .prove_convert_in(&nested, pf, &target)
                        .map_err(failure)?;
                }
                search
                    .rec
                    .prove_fun_ext_in(ctx, dom.as_ref().clone(), ty.clone(), l, r, pf)
                    .map_err(failure)
            }
            CanonicalTerm::Eq(CoreType::Prop, l, r) if l != r => {
                let a = check(ctx.scoped_term(l))?;
                let b = check(ctx.scoped_term(r))?;
                let ctx_a = ctx.extend_hypothesis(a.clone());
                let ctx_b = ctx.extend_hypothesis(b.clone());
                let b_in_a = check(ctx_a.scoped_term(r))?;
                let a_in_b = check(ctx_b.scoped_term(l))?;
                let cap = crate::engines::percent(search.remaining(), 55).max(1);
                let right = search.attempt(cap, |s| {
                    s.descend(problem, &ctx_a, &b_in_a, depth.next_ext())
                })?;
                let left = search.descend(problem, &ctx_b, &a_in_b, depth.next_ext())?;
                let ab = search
                    .rec
                    .prove_imp_intro(a.clone(), right)
                    .map_err(failure)?;
                let ba = search
                    .rec
                    .prove_imp_intro(b.clone(), left)
                    .map_err(failure)?;
                search
                    .rec
                    .prove_prop_eq_from_iff_in(ctx, a, b, ab, ba)
                    .map_err(failure)
            }
            _ => Err(IncompleteReason::Saturated),
        }
    }
}
