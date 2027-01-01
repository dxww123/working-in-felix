//! A single guarded projection can apply immediately to a membership
//! branch, or after moving the same element along a local inclusion.
use super::*;

impl<G: Clone + Ord> Search<'_, '_, G> {
    pub(super) fn project_from_member(
        &mut self,
        ctx: &Context<G>,
        source: &Proof<G>,
        goal: &Term<G>,
    ) -> Option<Proof<G>> {
        let (item, set) = binary(source.statement().term(), Tag::Member)?;
        let (wanted, _) = binary(goal, Tag::Member)?;
        if !item.application_spine().1.contains(&wanted) {
            return None;
        }
        if let Some(result) = self.project_rule(ctx, source, goal) {
            return Some(result);
        }
        for (i, h) in ctx.hypotheses().iter().enumerate() {
            if !self.budget.consume_work(1) {
                return None;
            }
            if !matches!(h.term(), Term::App(..)) || !h.term().application_spine().1.contains(&set)
            {
                continue;
            }
            if let Some(result) = self.attempt(|s| {
                let iff = s.rule(ctx, Prop, h.term())?;
                let Term::Forall(Set, body) = rhs(&iff)? else {
                    return None;
                };
                let Term::Imp(input, output) = &instantiate_canonical(item, body) else {
                    return None;
                };
                if input.as_ref() != source.statement().term()
                    || binary(output, Tag::Member)?.0 != item
                {
                    return None;
                }
                let hyp = s.rec.use_hypothesis_in(ctx, i).ok()?;
                let all = s.rec.prove_eq_mp(iff, hyp).ok()?;
                let implication = s
                    .rec
                    .prove_forall_elim(all, ctx.scoped_term(item).ok()?)
                    .ok()?;
                let typed = s.rec.prove_imp_elim(implication, source.clone()).ok()?;
                s.project_rule(ctx, &typed, goal)
            }) {
                return Some(result);
            }
        }
        None
    }

    fn project_rule(
        &mut self,
        ctx: &Context<G>,
        source: &Proof<G>,
        goal: &Term<G>,
    ) -> Option<Proof<G>> {
        for i in 0..self.rec.premises().len() {
            if !self.budget.consume_work(1) {
                return None;
            }
            let Some((n, Term::Imp(guard, output))) = schema(self.rec.premises()[i].fact.term())
            else {
                continue;
            };
            let Term::And(a, b) = output.as_ref() else {
                continue;
            };
            if binary(guard, Tag::Member).is_none() {
                continue;
            }
            let mut slots = vec![None; n];
            if !match_pattern(guard, source.statement().term(), n, 0, &mut slots) {
                continue;
            }
            for (left, component) in [(true, a), (false, b)] {
                let mut args = slots.clone();
                if !match_pattern(component, goal, n, 0, &mut args) {
                    continue;
                }
                let Some(args) = args.into_iter().collect::<Option<Vec<_>>>() else {
                    continue;
                };
                let rule = self.instantiate(ctx, i, &args)?;
                let pair = self.rec.prove_imp_elim(rule, source.clone()).ok()?;
                return if left {
                    self.rec.prove_and_left(pair)
                } else {
                    self.rec.prove_and_right(pair)
                }
                .ok();
            }
        }
        None
    }
}
