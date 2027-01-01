//! Closing cases using local equality, inequality, and existential witnesses.
use super::*;

impl<G: Clone + Ord> Search<'_, '_, G> {
    fn edge(&mut self, ctx: &Context<G>, index: usize, forward: bool) -> Option<Proof<G>> {
        let pf = self.rec.use_hypothesis_in(ctx, index).ok()?;
        if forward {
            Some(pf)
        } else {
            self.rec.prove_symm_in(ctx, pf).ok()
        }
    }

    /// At most two local edges suffice for joining two projections with a
    /// common coordinate. More involved equality search belongs to congruence.
    pub(super) fn equality(
        &mut self,
        ctx: &Context<G>,
        a: &Term<G>,
        b: &Term<G>,
    ) -> Option<Proof<G>> {
        if !self.budget.consume_work(1) {
            return None;
        }
        if a == b {
            return self.rec.prove_refl(&ctx.scoped_term(a).ok()?).ok();
        }
        let edges = || {
            ctx.hypotheses().iter().enumerate().filter_map(|(i, h)| {
                let Term::Eq(Set, x, y) = h.term() else {
                    return None;
                };
                Some((i, x.as_ref(), y.as_ref()))
            })
        };
        for (i, x, y) in edges() {
            let mid = if x == a {
                y
            } else if y == a {
                x
            } else {
                continue;
            };
            if mid == b {
                return self.edge(ctx, i, x == a);
            }
            for (j, u, v) in edges() {
                if (u == mid && v == b) || (v == mid && u == b) {
                    let first = self.edge(ctx, i, x == a)?;
                    let second = self.edge(ctx, j, u == mid)?;
                    return self.rec.prove_trans_in(ctx, first, second).ok();
                }
            }
        }
        None
    }

    pub(super) fn contradiction(&mut self, ctx: &Context<G>, goal: &Term<G>) -> Option<Proof<G>> {
        for (i, h) in ctx.hypotheses().iter().enumerate() {
            if !matches!(h.term(), Term::Not(_) | Term::And(..)) {
                continue;
            }
            let pf = self.rec.use_hypothesis_in(ctx, i).ok()?;
            if let Some(bottom) = self.refute(ctx, pf, 0) {
                return self
                    .rec
                    .prove_ex_falso(bottom, &ctx.scoped_term(goal).ok()?)
                    .ok();
            }
        }
        None
    }

    fn refute(&mut self, ctx: &Context<G>, pf: Proof<G>, depth: usize) -> Option<Proof<G>> {
        if depth > MAX_ITEMS || !self.budget.consume_work(1) {
            return None;
        }
        match pf.statement().term() {
            Term::And(..) => {
                let left = self.rec.prove_and_left(pf.clone()).ok()?;
                if let Some(bottom) = self.refute(ctx, left, depth + 1) {
                    return Some(bottom);
                }
                let right = self.rec.prove_and_right(pf).ok()?;
                self.refute(ctx, right, depth + 1)
            }
            Term::Not(eq) => {
                let Term::Eq(Set, a, b) = eq.as_ref() else {
                    return None;
                };
                let pos = self.equality(ctx, a, b)?;
                self.rec.prove_not_elim_in(ctx, pos, pf).ok()
            }
            _ => None,
        }
    }

    /// First match the entire existential body against a local fact.
    /// For membership, project candidate components from the finite set and
    /// prove the instantiated membership before introducing the witness.
    pub(super) fn witness(&mut self, ctx: &Context<G>, goal: &Term<G>) -> Option<Proof<G>> {
        let mut n = 0;
        let mut formula = goal;
        while let Term::Exists(Set, body) = formula {
            n += 1;
            if n > MAX_BINDERS {
                return None;
            }
            formula = body;
        }
        for (i, h) in ctx.hypotheses().iter().enumerate() {
            if !self.budget.consume_work(1) {
                return None;
            }
            let mut slots = vec![None; n];
            if !match_pattern(formula, h.term(), n, 0, &mut slots) {
                continue;
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            let pf = self.rec.use_hypothesis_in(ctx, i).ok()?;
            return self.introduce(ctx, goal, &args, pf);
        }
        if n != 1 {
            return None;
        }
        let Term::Exists(Set, b) = goal else {
            return None;
        };
        let probe = instantiate_canonical(&Term::Intrinsic(Tag::Empty), b);
        let (_, set) = binary(&probe, Tag::Member)?;
        for arg in self.candidates(ctx, set)? {
            let instantiated = instantiate_canonical(&arg, b);
            let (item, target) = binary(&instantiated, Tag::Member)?;
            if target != set {
                continue;
            }
            if let Some(pf) = self.attempt(|s| s.introduce_member(ctx, item, target)) {
                return self.introduce(ctx, goal, &[arg], pf);
            }
        }
        None
    }

    /// Backchain once through a rule containing a membership guard. Every
    /// quantified argument must be fixed by the conclusion. Other guards must
    /// already be available locally, or be conjunctions of such facts.
    pub(super) fn membership_rule(&mut self, ctx: &Context<G>, goal: &Term<G>) -> Option<Proof<G>> {
        for i in 0..self.rec.premises().len() {
            if !self.budget.consume_work(1) {
                return None;
            }
            let Some((n, mut conclusion)) = schema(self.rec.premises()[i].fact.term()) else {
                continue;
            };
            let mut membership = false;
            while let Term::Imp(guard, body) = conclusion {
                if !self.budget.consume_work(1) {
                    return None;
                }
                membership |= binary(guard, Tag::Member).is_some();
                conclusion = body;
            }
            let mut slots = vec![None; n];
            if !membership || !match_pattern(conclusion, goal, n, 0, &mut slots) {
                continue;
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            if let Some(pf) = self.attempt(|s| {
                let pf = s.guarded(ctx, i, &args)?;
                (pf.statement().term() == goal).then_some(pf)
            }) {
                return Some(pf);
            }
        }
        None
    }

    pub(super) fn guarded(
        &mut self,
        ctx: &Context<G>,
        index: usize,
        args: &[Term<G>],
    ) -> Option<Proof<G>> {
        let mut pf = self.instantiate(ctx, index, args)?;
        while let Term::Imp(cond, _) = pf.statement().term() {
            let arg = self.guard(ctx, cond, 0)?;
            pf = self.rec.prove_imp_elim(pf, arg).ok()?;
        }
        Some(pf)
    }

    fn guard(&mut self, ctx: &Context<G>, goal: &Term<G>, depth: usize) -> Option<Proof<G>> {
        if depth > MAX_BINDERS || !self.budget.consume_work(1) {
            return None;
        }
        if let Some(i) = ctx.hypotheses().iter().position(|h| h.term() == goal) {
            return self.rec.use_hypothesis_in(ctx, i).ok();
        }
        if let Term::And(a, b) = goal {
            let left = self.guard(ctx, a, depth + 1)?;
            let right = self.guard(ctx, b, depth + 1)?;
            return self.rec.prove_and_intro(left, right).ok();
        }
        let (item, set) = binary(goal, Tag::Member)?;
        self.attempt(|s| s.introduce_member(ctx, item, set))
            .or_else(|| self.projected_member(ctx, goal))
    }

    pub(super) fn introduce(
        &mut self,
        ctx: &Context<G>,
        goal: &Term<G>,
        args: &[Term<G>],
        pf: Proof<G>,
    ) -> Option<Proof<G>> {
        let Some((first, rest)) = args.split_first() else {
            return (pf.statement().term() == goal).then_some(pf);
        };
        let Term::Exists(Set, body) = goal else {
            return None;
        };
        let inner = self.introduce(ctx, &instantiate_canonical(first, body), rest, pf)?;
        self.rec
            .prove_exists_intro_in(
                ctx,
                ctx.scoped_term(first).ok()?,
                ctx.extend_binder(Set).scoped_term(body).ok()?,
                inner,
            )
            .ok()
    }
}
