//! An existential may reuse witnesses provided by a membership
//! characterization. Split the source first, then choose witnesses from
//! a matching conjunct and prove every other conjunct under that choice.
use super::*;

impl<G: Clone + Ord> Search<'_, '_, G> {
    pub(super) fn derive_from_member(
        &mut self,
        ctx: &Context<G>,
        goal: &Term<G>,
    ) -> Option<Proof<G>> {
        let projecting = binary(goal, Tag::Member).is_some();
        if !matches!(goal, Term::Exists(Set, _)) && !projecting {
            return None;
        }
        for (i, h) in ctx.hypotheses().iter().enumerate() {
            if !self.budget.consume_work(1) {
                return None;
            }
            if binary(h.term(), Tag::Member).is_none() {
                continue;
            }
            if let Some(result) = self.attempt(|s| {
                let pf = s.rec.use_hypothesis_in(ctx, i).ok()?;
                if projecting {
                    if let Some(result) = s.project_from_member(ctx, &pf, goal) {
                        return Some(result);
                    }
                }
                let split = s.eliminate_member(ctx, pf)?;
                let t = split.statement().term();
                if !matches!(t, Term::Exists(..) | Term::Or(..) | Term::And(..)) {
                    return None;
                }
                let step = s.arrow(ctx, t, goal, ctx.hypotheses().len(), 1)?;
                s.rec.prove_imp_elim(step, split).ok()
            }) {
                return Some(result);
            }
        }
        None
    }

    pub(super) fn derive_from_conjunct(
        &mut self,
        ctx: &Context<G>,
        goal: &Term<G>,
        depth: usize,
    ) -> Option<Proof<G>> {
        let mut n = 0;
        let mut t = goal;
        while let Term::Exists(Set, b) = t {
            n += 1;
            if n > MAX_BINDERS {
                return None;
            }
            t = b;
        }
        if !matches!(t, Term::And(..)) {
            return None;
        }
        let mut pending = vec![t];
        while let Some(pattern) = pending.pop() {
            if !self.budget.consume_work(1) {
                return None;
            }
            if let Term::And(a, b) = pattern {
                pending.extend([a.as_ref(), b.as_ref()]);
                continue;
            }
            if !matches!(pattern, Term::App(..) | Term::Eq(Set, ..)) {
                continue;
            }
            for h in ctx.hypotheses() {
                if !self.budget.consume_work(1) {
                    return None;
                }
                let mut slots = vec![None; n];
                if !match_pattern(pattern, h.term(), n, 0, &mut slots) {
                    continue;
                }
                let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                    continue;
                };
                let mut body = goal.clone();
                for arg in &args {
                    let Term::Exists(Set, next) = &body else {
                        return None;
                    };
                    body = instantiate_canonical(arg, next);
                }
                if let Some(pf) =
                    self.attempt(|s| s.prove(ctx, &body, ctx.hypotheses().len(), depth))
                {
                    return self.introduce(ctx, goal, &args, pf);
                }
            }
        }
        None
    }
}
