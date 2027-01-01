//! Compare a named graph to a composite operation at a common argument.
//! Specialize nested contracts only at applications encountered on this path.
use super::*;
use CoreType::Set;
use Term::{And, App, Bound, Eq, Forall, Lam};
#[cfg(test)]
mod tests;

pub(in super::super) fn relevant<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> bool {
    let Eq(Set, l, r) = p.goal.term() else {
        return false;
    };
    let (App(f, x), App(g, y)) = (l.as_ref(), r.as_ref()) else {
        return false;
    };
    let (App(op, u), App(other, v)) = (f.as_ref(), g.as_ref()) else {
        return false;
    };
    if op != other
        || x != y
        || p.premises.is_empty()
        || p.premises.len() > MAX_RULES
        || p.ctx.hypotheses().len() > 128
    {
        return false;
    }
    [(u, v), (v, u)].into_iter().any(|(name, app)| {
        matches!(name.as_ref(), Bound(_))
            && matches!(app.as_ref(), App(..))
            && p.ctx.hypotheses().iter().any(|h| {
                let Eq(Set, a, c) = h.term() else {
                    return false;
                };
                [(a, c), (c, a)].into_iter().any(|(k, graph)| {
                    k == name
                        && matches!(graph.as_ref(), App(_,f) if matches!(f.as_ref(), Lam(Set,_)))
                })
            })
    })
}

pub(in super::super) fn derive<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let Eq(Set, l, right) = p.goal.term() else {
        return None;
    };
    b.consume_work(p.ctx.hypotheses().len() + p.premises.len())
        .then_some(())?;
    let mut db = Local::projected(p.ctx, b)?;
    let mut chain = |side: &Term<G>| {
        let mut pf = db.apply(side, b, r, true)?;
        for _ in 0..MAX_DEPTH {
            let Eq(Set, _, t) = pf.statement().term() else {
                return None;
            };
            let Some(step) = db.coordinate_step(t, b, r, MAX_DEPTH) else {
                break;
            };
            let Eq(Set, _, changed) = step.statement().term() else {
                return None;
            };
            if t == changed {
                break;
            }
            pf = r.prove_trans_in(p.ctx, pf, step).ok()?;
        }
        Some(pf)
    };
    let first = chain(l)?;
    let last = chain(right)?;
    let (Eq(Set, _, x), Eq(Set, _, y)) = (first.statement().term(), last.statement().term()) else {
        return None;
    };
    let mid = db.congruence(x, y, r)?;
    let left = r.prove_trans_in(p.ctx, first, mid).ok()?;
    let rev = r.prove_symm_in(p.ctx, last).ok()?;
    r.prove_trans_in(p.ctx, left, rev).ok()
}

impl<G: Clone + Ord> Local<'_, G> {
    fn coordinate_step(
        &mut self,
        t: &Term<G>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
        depth: usize,
    ) -> Option<BuiltProof<G>> {
        let App(f, x) = t else { return None };
        if depth == 0 || !b.consume_work(1) {
            return None;
        }
        if let Some(pf) = self
            .direct(t, r)
            .or_else(|| self.coordinate_unit(t, b, r))
            .or_else(|| self.apply(t, b, r, true))
            .or_else(|| self.coordinate_field(t, b, r))
        {
            return Some(pf);
        }
        if let Some(left) = self.coordinate_step(f, b, r, depth - 1) {
            let right = r.prove_refl(&self.ctx.scoped_term(x).ok()?).ok()?;
            return r.prove_cong_app(left, right).ok();
        }
        let right = self.coordinate_step(x, b, r, depth - 1)?;
        let left = r.prove_refl(&self.ctx.scoped_term(f).ok()?).ok()?;
        r.prove_cong_app(left, right).ok()
    }

    // Contract a neutral operand even when the surviving coordinate's
    // type follows from an evaluation rule with a hidden domain.
    fn coordinate_unit(
        &mut self,
        t: &Term<G>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        for (i, p) in r.premises().iter().enumerate() {
            let (n, steps, end) = conclusion(p.fact.term());
            let Eq(Set, from, to) = end else {
                continue;
            };
            if !matches!(to.as_ref(), Bound(_))
                || !matches!(from.as_ref(), App(..))
                || from.application_spine().0 != t.application_spine().0
                || steps > MAX_DEPTH
            {
                continue;
            }
            let mut slots = vec![None; n];
            b.consume_work(1).then_some(())?;
            if !matching::match_trigger(from, t, &mut slots, b)? {
                continue;
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            b.consume_work(steps).then_some(())?;
            let mut trial = r.clone();
            let src = trial.use_premise_in(self.ctx, i).ok()?;
            if let Some(pf) = backchain::apply_with(
                self.ctx,
                src,
                steps,
                args.into_iter(),
                &mut trial,
                |g, r| self.known(g, r).or_else(|| self.coordinate_type(g, b, r)),
            ) {
                *r = trial;
                return Some(pf);
            }
            self.discard_cache();
        }
        None
    }

    fn coordinate_type(
        &mut self,
        g: &Term<G>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let App(wanted, _) = g else { return None };
        for (i, p) in r.premises().iter().enumerate() {
            let law = p.fact.term();
            let (n, steps, out) = conclusion(law);
            let App(head, _) = out else { continue };
            if steps > MAX_DEPTH || n == 0 {
                continue;
            }
            let mut slots = vec![None; n];
            b.consume_work(1).then_some(())?;
            if !matching::match_trigger(head, wanted, &mut slots, b)? {
                continue;
            }
            if slots.iter().any(Option::is_none)
                && self.bind_from_atoms(law, &mut slots, b).is_none()
            {
                continue;
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            let have = instantiate_many(out, &args);
            if !self.compatible(&have, g, MAX_DEPTH) {
                continue;
            }
            b.consume_work(steps).then_some(())?;
            let mut trial = r.clone();
            let src = trial.use_premise_in(self.ctx, i).ok()?;
            if let Some(pf) = backchain::apply_with(
                self.ctx,
                src,
                steps,
                args.into_iter(),
                &mut trial,
                |g, r| self.known(g, r),
            ) {
                let eq = self.congruence(&have, g, &mut trial)?;
                let pf = trial.prove_eq_mp(eq, pf).ok()?;
                *r = trial;
                return Some(pf);
            }
            self.discard_cache();
        }
        None
    }

    fn coordinate_field(
        &mut self,
        t: &Term<G>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        for id in 0..self.pool.facts.len() {
            let fact = self.pool.facts[id].term.clone();
            if !matches!(fact, Forall(..)) {
                continue;
            }
            let (n, steps, out) = conclusion(&fact);
            if !matches!(out, And(..)) || steps > MAX_DEPTH {
                continue;
            }
            for part in backchain::conjuncts(out)? {
                if !matches!(part, Forall(..)) {
                    continue;
                }
                let (k, more, result) = conclusion(part);
                let Eq(Set, l, _) = result else {
                    continue;
                };
                if k + more > MAX_DEPTH || !matches!(l.as_ref(), App(..)) {
                    continue;
                }
                b.consume_work(1).then_some(())?;
                let mut slots = vec![None; n + k];
                if !self.matches(l, t, &mut slots, MAX_DEPTH) {
                    continue;
                }
                let Some(mut args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                    continue;
                };
                let inner = args.split_off(n);
                let target = instantiate_many(part, &args);
                let mark = r.checkpoint();
                let run = || {
                    b.consume_work(steps + more).then_some(())?;
                    let rule = self.pool.materialize(id, self.ctx, r).ok()?;
                    let fields = backchain::apply_with(
                        self.ctx,
                        rule,
                        steps,
                        args.into_iter(),
                        r,
                        |g, r| self.known(g, r),
                    )?;
                    let item = backchain::project(self.ctx, fields, &target, r)?;
                    let pf = backchain::apply_with(
                        self.ctx,
                        item,
                        more,
                        inner.into_iter(),
                        r,
                        |g, r| self.known(g, r),
                    )?;
                    let Eq(Set, from, _) = pf.statement().term() else {
                        return None;
                    };
                    if from.as_ref() == t {
                        return Some(pf);
                    }
                    let rename = self.congruence(t, from, r)?;
                    r.prove_trans_in(self.ctx, rename, pf).ok()
                };
                if let Some(pf) = run() {
                    return Some(pf);
                }
                r.rollback(mark);
                self.discard_cache();
            }
        }
        None
    }
}
