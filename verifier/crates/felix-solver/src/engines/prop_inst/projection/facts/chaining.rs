//! Guarded rule applications using already projected atomic facts.
//! Match the head first. A fact can supply an omitted argument only when
//! it agrees with the slots fixed by the conclusion.
use super::*;

impl<G: Clone + Ord> Local<'_, G> {
    pub(in super::super) fn bind_from_atoms(
        &self,
        mut rule: &Term<G>,
        slots: &mut [Option<Term<G>>],
        budget: &mut BudgetTracker,
    ) -> Option<()> {
        while let Term::Forall(_, b) = rule {
            rule = b;
        }
        // Prefer a join with an already fixed parameter over an unanchored
        // fact of the right shape. Otherwise the first unrelated unary
        // predicate can determine a hidden parameter for an entire rule.
        let mut guards = Vec::new();
        while let Term::Imp(guard, b) = rule {
            rule = b;
            if !matches!(guard.as_ref(), Term::App(..)) {
                continue;
            }
            let (_, args) = guard.application_spine();
            let anchors=args.into_iter().filter(|a|
                matches!(a,Term::Bound(i) if *i<slots.len() && slots[slots.len()-1-i].is_some())
            ).count();
            guards.push((std::cmp::Reverse(anchors), guard));
        }
        guards.sort_by_key(|(anchors, _)| *anchors);
        for (_, guard) in guards {
            let head = guard.application_spine().0;
            for fact in &self.pool.facts {
                if !matches!(fact.term, Term::App(..)) || fact.term.application_spine().0 != head {
                    continue;
                }
                if !budget.consume_work(1) {
                    return None;
                }
                let mut next = slots.to_vec();
                if self.matches(guard, &fact.term, &mut next, MAX_DEPTH)
                    && next.iter().all(Option::is_some)
                {
                    slots.clone_from_slice(&next);
                    return Some(());
                }
            }
            // A local universal may expose the remaining parameters in the
            // rigid arguments of its conclusion. Ignore positions referring
            // to the local binders, then re-check the whole guard below.
            for fact in &self.pool.facts {
                if !matches!(fact.term, Term::Forall(..)) {
                    continue;
                }
                let (bound, _, body) = conclusion(&fact.term);
                if !matches!(body, Term::App(..)) || body.application_spine().0 != head {
                    continue;
                }
                let (_, args) = guard.application_spine();
                let (_, values) = body.application_spine();
                if args.len() != values.len() || args.len() > MAX_DEPTH {
                    continue;
                }
                if !budget.consume_work(1) {
                    return None;
                }
                let mut next = slots.to_vec();
                if args.into_iter().zip(values).all(|(a, v)| {
                    contains_bound_below(v, bound)
                        || self.matches(a, &unshift_canonical(bound, 0, v), &mut next, MAX_DEPTH)
                }) && next.iter().all(Option::is_some)
                {
                    slots.clone_from_slice(&next);
                    return Some(());
                }
            }
        }
        None
    }

    pub(in super::super) fn by_equivalence(
        &mut self,
        goal: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
        depth: usize,
    ) -> Option<BuiltProof<G>> {
        if depth == 0 {
            return None;
        }
        for (i, p) in rec.premises().iter().enumerate().take(MAX_RULES) {
            let (n, steps, out) = conclusion(p.fact.term());
            let Term::Eq(CoreType::Prop, left, right) = out else {
                continue;
            };
            if n != steps
                || n > MAX_DEPTH
                || !matches!(right.as_ref(), Term::And(..) | Term::Or(..))
            {
                continue;
            }
            if !budget.consume_work(1) {
                return None;
            }
            let mut slots = vec![None; n];
            if !match_pattern(left, goal, n, 0, &mut slots) {
                continue;
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            let need = instantiate_many(right, &args);
            let Some(have) = self.input(&need, budget, rec, depth - 1) else {
                continue;
            };
            let src = rec.use_premise_in(self.ctx, i).ok()?;
            let eq =
                backchain::apply_with(self.ctx, src, steps, args.into_iter(), rec, |_, _| None)?;
            let rev = rec.prove_symm_in(self.ctx, eq).ok()?;
            return rec.prove_eq_mp(rev, have).ok();
        }
        None
    }

    pub(in super::super) fn guard(
        &mut self,
        goal: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
        depth: usize,
    ) -> Option<BuiltProof<G>> {
        if depth == 0 || !budget.consume_work(1) {
            return None;
        }
        if let Some(pf) = self.known(goal, rec) {
            return Some(pf);
        }
        if let Term::Not(inner) = goal {
            if let Term::Eq(ty, a, b) = inner.as_ref() {
                let other = Term::Not(Term::Eq(ty.clone(), b.clone(), a.clone()).into());
                if let Some(neg) = self.known(&other, rec) {
                    let hyp = self.ctx.scoped_term(inner).ok()?;
                    let child = self.ctx.extend_hypothesis(hyp.clone());
                    let pos = rec.use_hypothesis_in(&child, 0).ok()?;
                    let swapped = rec.prove_symm_in(&child, pos).ok()?;
                    let absurd = rec
                        .prove_not_elim_in(&child, swapped, neg.weaken_hypotheses(1))
                        .ok()?;
                    return rec.prove_not_intro_in(self.ctx, hyp, absurd).ok();
                }
            }
        }
        if let Term::And(a, b) = goal {
            let left = self.guard(a, budget, rec, depth - 1)?;
            let right = self.guard(b, budget, rec, depth - 1)?;
            return rec.prove_and_intro(left, right).ok();
        }
        if let Term::Eq(_, a, b) = goal {
            if self.compatible(a, b, MAX_DEPTH) {
                return self.congruence(a, b, rec);
            }
        }
        for id in 0..self.pool.facts.len() {
            let t = &self.pool.facts[id].term;
            if !matches!(t, Term::Forall(..)) {
                continue;
            }
            let (n, steps, tail) = conclusion(t);
            if n > MAX_DEPTH
                || steps > 2 * MAX_DEPTH
                || std::mem::discriminant(goal) != std::mem::discriminant(tail)
            {
                continue;
            }
            if !budget.consume_work(1) {
                return None;
            }
            let mut slots = vec![None; n];
            if !match_pattern(tail, goal, n, 0, &mut slots) {
                continue;
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            let rule = self.pool.materialize(id, self.ctx, rec).ok()?;
            if let Some(pf) =
                backchain::apply_with(self.ctx, rule, steps, args.into_iter(), rec, |g, r| {
                    self.guard(g, budget, r, depth - 1)
                        .or_else(|| self.input(g, budget, r, depth - 1))
                })
            {
                if pf.statement().term() == goal {
                    return Some(pf);
                }
            }
        }
        None
    }

    /// Try a known image as a middle term. Only names already connected
    /// to one endpoint via local congruence are considered.
    pub(in super::super) fn through_image(
        &mut self,
        a: &Term<G>,
        b: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        for (x, y, flip) in [(a, b, false), (b, a, true)] {
            for id in 0..self.pool.facts.len() {
                let Term::Eq(CoreType::Set, l, r) = &self.pool.facts[id].term else {
                    continue;
                };
                if !matches!(l.as_ref(), Term::App(..)) || !self.compatible(x, l, MAX_DEPTH) {
                    continue;
                }
                if !budget.consume_work(1) {
                    return None;
                }
                let target = Term::Eq(CoreType::Set, y.clone().into(), r.clone());
                let prefix = self.congruence(x, &l.clone(), rec)?;
                let Some(right) = self.guard(&target, budget, rec, 7).or_else(|| {
                    self.apply(y, budget, rec, true)
                        .filter(|pf| pf.statement().term() == &target)
                }) else {
                    continue;
                };
                let edge = self.pool.materialize(id, self.ctx, rec).ok()?;
                let left = rec.prove_trans_in(self.ctx, prefix, edge).ok()?;
                let (start, end) = if flip { (right, left) } else { (left, right) };
                let back = rec.prove_symm_in(self.ctx, end).ok()?;
                return rec.prove_trans_in(self.ctx, start, back).ok();
            }
        }
        None
    }
}
