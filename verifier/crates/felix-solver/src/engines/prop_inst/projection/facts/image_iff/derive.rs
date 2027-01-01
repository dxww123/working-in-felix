use super::*;

pub(super) fn reflect<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    mid: &Term<G>,
    end: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let a = ctx.scoped_term(mid).ok()?;
    let c = ctx.scoped_term(end).ok()?;
    let inner = ctx.extend_hypothesis(a.clone());
    let mut db = Local::projected(&inner, b)?;
    let exists = db.image_elim(mid, b, r)?;
    let Exists(Set, body) = exists.statement().term() else {
        return None;
    };
    let scope = inner.extend_binder(Set);
    let h = scope.scoped_term(body).ok()?;
    let branch = scope.extend_hypothesis(h.clone());
    let mut db = Local::projected(&branch, b)?;
    let step = db.reflect_witness(&shift_canonical(1, 0, end), body, b, r)?;
    let branch_pf = r.prove_imp_intro(h, step).ok()?;
    let inner_pf = r
        .prove_exists_elim_in(&inner, exists, c.clone(), branch_pf)
        .ok()?;
    let fwd = r.prove_imp_intro(a.clone(), inner_pf).ok()?;
    let other = ctx.extend_hypothesis(c.clone());
    let mut db = Local::projected(&other, b)?;
    let go = db.image_intro(mid, b, r)?;
    let back = r.prove_imp_intro(c.clone(), go).ok()?;
    r.prove_prop_eq_from_iff_in(ctx, a, c, fwd, back).ok()
}

impl<G: Clone + Ord> Local<'_, G> {
    // The domain of a map can have two naming steps, e.g. a projection
    // of its type and the carrier of a local structure.
    fn member_alias(
        &mut self,
        g: &Term<G>,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        if let Some(pf) = self.known(g, r) {
            return Some(pf);
        }
        let (x, set) = member(g)?;
        for id in 0..self.pool.facts.len() {
            let t = self.pool.facts[id].term.clone();
            let Some((y, other)) = member(&t) else {
                continue;
            };
            if x != y {
                continue;
            }
            let Some(eq) = self.bridge_alias(other, set, r) else {
                continue;
            };
            let App(h, _) = g else { return None };
            let pf = r.prove_refl(&self.ctx.scoped_term(h).ok()?).ok()?;
            let change = r.prove_cong_app(pf, eq).ok()?;
            let fact = self.pool.materialize(id, self.ctx, r).ok()?;
            return r.prove_eq_mp(change, fact).ok();
        }
        None
    }
    fn image_intro(
        &mut self,
        g: &Term<G>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        for (i, p) in r.premises().iter().enumerate() {
            let (n, steps, out) = conclusion(p.fact.term());
            if steps > MAX_DEPTH || member(out).is_none() || steps != n + 2 {
                continue;
            }
            b.consume_work(1).then_some(())?;
            let mut slots = vec![None; n];
            if !self.matches(out, g, &mut slots, MAX_DEPTH) {
                continue;
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            b.consume_work(steps).then_some(())?;
            let from = instantiate_many(out, &args);
            let Some(link) = self.congruence(&from, g, r) else {
                continue;
            };
            let src = r.use_premise_in(self.ctx, i).ok()?;
            let pf =
                backchain::apply_with(self.ctx, src, steps, args.into_iter(), r, |input, r| {
                    self.known(input, r).or_else(|| self.intersect(input, b, r))
                })?;
            return r.prove_eq_mp(link, pf).ok();
        }
        None
    }
    fn intersect(
        &mut self,
        g: &Term<G>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        for (i, p) in r.premises().iter().enumerate() {
            let (n, steps, out) = conclusion(p.fact.term());
            if steps > MAX_DEPTH || steps != n + 1 || member(out).is_none() {
                continue;
            }
            b.consume_work(1).then_some(())?;
            let mut slots = vec![None; n];
            if !matching::match_trigger(out, g, &mut slots, b)? {
                continue;
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            b.consume_work(steps).then_some(())?;
            let src = r.use_premise_in(self.ctx, i).ok()?;
            return backchain::apply_with(self.ctx, src, steps, args.into_iter(), r, |input, r| {
                let And(a, c) = input else { return None };
                let x = self.member_alias(a, r)?;
                let y = self.member_alias(c, r)?;
                r.prove_and_intro(x, y).ok()
            });
        }
        None
    }
    fn image_elim(
        &mut self,
        mid: &Term<G>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        for (i, p) in r.premises().iter().enumerate() {
            let (n, steps, out) = conclusion(p.fact.term());
            if steps > MAX_DEPTH || !matches!(out, Exists(Set, _)) || steps != n + 2 {
                continue;
            }
            let mut t = p.fact.term();
            while let Forall(_, body) = t {
                t = body;
            }
            let Imp(_, body) = t else {
                continue;
            };
            let Imp(pattern, _) = body.as_ref() else {
                continue;
            };
            b.consume_work(1).then_some(())?;
            let mut slots = vec![None; n];
            if !self.matches(pattern, mid, &mut slots, MAX_DEPTH) {
                continue;
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            b.consume_work(steps).then_some(())?;
            let src = r.use_premise_in(self.ctx, i).ok()?;
            return backchain::apply_with(self.ctx, src, steps, args.into_iter(), r, |g, r| {
                self.known(g, r)
            });
        }
        None
    }
    fn reflect_witness(
        &mut self,
        end: &Term<G>,
        body: &Term<G>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let And(inside_pair, equation) = body else {
            return None;
        };
        let Eq(Set, l, _) = equation.as_ref() else {
            return None;
        };
        let (x, set) = member(end)?;
        let App(h, z) = l.as_ref() else { return None };
        let App(_, map) = h.as_ref() else { return None };
        if x != z.as_ref() {
            return None;
        }
        let wanted = inside(&Bound(0), set);
        let in_source = self.projection_from(inside_pair, &wanted, b, r)?;
        for (i, p) in r.premises().iter().enumerate() {
            let (n, steps, out) = conclusion(p.fact.term());
            let Eq(Prop, _, rhs) = out else {
                continue;
            };
            if steps > MAX_DEPTH
                || n != 1
                || !matches!(rhs.as_ref(), Forall(Set, _))
                || !matches!(conclusion(rhs).2, Eq(Set, ..))
            {
                continue;
            }
            b.consume_work(steps + 5).then_some(())?;
            let src = r.use_premise_in(self.ctx, i).ok()?;
            let rule = backchain::apply_with(
                self.ctx,
                src,
                steps,
                [map.as_ref().clone()].into_iter(),
                r,
                |g, r| self.known(g, r),
            )?;
            let Eq(Prop, property, _) = rule.statement().term() else {
                return None;
            };
            let given = self.known(property, r)?;
            let inject = r.prove_eq_mp(rule, given).ok()?;
            let eq = backchain::apply_with(
                self.ctx,
                inject,
                5,
                [x.clone(), Bound(0)].into_iter(),
                r,
                |g, r| {
                    self.member_alias(g, r)
                        .or_else(|| self.via_subset(&in_source, g, b, r))
                },
            )?;
            let Eq(Set, a, c) = eq.statement().term() else {
                return None;
            };
            if a.as_ref() != x || c.as_ref() != &Bound(0) {
                continue;
            }
            let rev = r.prove_symm_in(self.ctx, eq).ok()?;
            let pred = inside(&Bound(0), &shift_canonical(1, 0, set));
            return r
                .prove_subst_eq_in(self.ctx, in_source, rev, &pred, end)
                .ok();
        }
        None
    }
    fn via_subset(
        &mut self,
        source: &BuiltProof<G>,
        g: &Term<G>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let (x, set) = member(g)?;
        for id in 0..self.pool.facts.len() {
            let t = self.pool.facts[id].term.clone();
            let Forall(Set, body) = &t else { continue };
            let Imp(lhs, rhs) = &felix_core::instantiate_canonical(x, body) else {
                continue;
            };
            if lhs.as_ref() != source.statement().term() {
                continue;
            }
            let (y, other) = member(rhs)?;
            if x != y {
                continue;
            }
            b.consume_work(2).then_some(())?;
            let Some(eq) = self
                .congruence(other, set, r)
                .or_else(|| self.bridge_alias(other, set, r))
            else {
                continue;
            };
            let all = self.pool.materialize(id, self.ctx, r).ok()?;
            let step = r
                .prove_forall_elim(all, self.ctx.scoped_term(x).ok()?)
                .ok()?;
            let result = r.prove_imp_elim(step, source.clone()).ok()?;
            let App(h, _) = g else { return None };
            let op = r.prove_refl(&self.ctx.scoped_term(h).ok()?).ok()?;
            let change = r.prove_cong_app(op, eq).ok()?;
            return r.prove_eq_mp(change, result).ok();
        }
        None
    }
    fn projection_from(
        &mut self,
        h: &Term<G>,
        g: &Term<G>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        for (i, p) in r.premises().iter().enumerate() {
            let (n, steps, out) = conclusion(p.fact.term());
            if steps > MAX_DEPTH || steps != n + 1 || member(out).is_none() {
                continue;
            }
            let mut t = p.fact.term();
            while let Forall(_, body) = t {
                t = body;
            }
            let Imp(arg, _) = t else {
                continue;
            };
            let mut slots = vec![None; n];
            b.consume_work(1).then_some(())?;
            if !matching::match_trigger(out, g, &mut slots, b)?
                || !matching::match_trigger(arg, h, &mut slots, b)?
            {
                continue;
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            b.consume_work(steps).then_some(())?;
            let src = r.use_premise_in(self.ctx, i).ok()?;
            return backchain::apply_with(self.ctx, src, steps, args.into_iter(), r, |g, r| {
                self.known(g, r)
            });
        }
        None
    }
}
