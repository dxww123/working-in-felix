//! Reflect membership along a map by opening its image witness, proving
//! both domain facts and specializing an injectivity theorem. Couple it
//! with the pointwise characterization of the intermediate set.
use super::*;
use felix_core::shift_canonical;
use CoreType::{Prop, Set};
use Term::{And, App, Bound, Eq, Exists, Forall, Imp, Intrinsic};
mod derive;
#[cfg(test)]
mod tests;

fn member<G>(t: &Term<G>) -> Option<(&Term<G>, &Term<G>)> {
    let App(h, y) = t else { return None };
    let App(f, x) = h.as_ref() else { return None };
    matches!(f.as_ref(), Intrinsic(CoreIntrinsicTag::Member)).then_some((x, y))
}
fn inside<G: Clone>(x: &Term<G>, y: &Term<G>) -> Term<G> {
    Term::app(
        Term::app(Intrinsic(CoreIntrinsicTag::Member), x.clone()),
        y.clone(),
    )
}

pub(in super::super) fn relevant<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> bool {
    let Imp(g, t) = p.goal.term() else {
        return false;
    };
    let And(a, c) = t.as_ref() else { return false };
    let (Eq(Prop, _, mid), Eq(Prop, q, end)) = (a.as_ref(), c.as_ref()) else {
        return false;
    };
    if mid != q || p.premises.len() > MAX_RULES || p.ctx.hypotheses().len() > 96 {
        return false;
    }
    let (Some((x, _)), Some((y, _)), Some((App(_, z), _))) = (member(g), member(end), member(mid))
    else {
        return false;
    };
    x == y
        && x == z.as_ref()
        && p.premises
            .iter()
            .any(|a| matches!(conclusion(a.fact.term()).2, Exists(Set, _)))
}

pub(in super::super) fn derive<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let Imp(guard, body) = p.goal.term() else {
        return None;
    };
    let And(a, c) = body.as_ref() else {
        return None;
    };
    let (Eq(Prop, property, mid), Eq(Prop, _, end)) = (a.as_ref(), c.as_ref()) else {
        return None;
    };
    let (App(h, _), _) = member(mid)? else {
        return None;
    };
    let App(_, map) = h.as_ref() else { return None };
    let hyp = p.ctx.scoped_term(guard).ok()?;
    let outer = p.ctx.extend_hypothesis(hyp.clone());
    b.consume_work(p.premises.len() + p.ctx.hypotheses().len())
        .then_some(())?;
    let mut local = Local::projected(&outer, b)?;
    let mut start = 0;
    let initial = local.pool.facts.len();
    // Saturate unary contracts only on this map or the source set.
    let (_, set) = member(end)?;
    for _ in 0..3 {
        let mut inputs = vec![];
        for (id, v) in local.pool.facts.iter().enumerate().skip(start) {
            if !matches!(v.term, App(..)) {
                continue;
            }
            let (head, args) = v.term.application_spine();
            if args
                .first()
                .is_some_and(|a| *a == map.as_ref() || *a == set)
            {
                inputs.push((id, head.clone()));
            }
        }
        start = local.pool.facts.len();
        local.apply_contracts(inputs, None, b, r)?;
        if start == local.pool.facts.len() {
            break;
        }
    }
    let mut add = None;
    for i in initial..local.pool.facts.len() {
        if !matches!(
            local.pool.facts[i].origin,
            FactOrigin::ImpElim(..) | FactOrigin::IffMp(..)
        ) {
            continue;
        }
        let pf = local.pool.materialize(i, &outer, r).ok()?;
        add = Some(if let Some(h) = add {
            r.prove_and_intro(h, pf).ok()?
        } else {
            pf
        });
    }
    let evidence = add?;
    let bundle = evidence.statement().clone();
    let ctx = outer.extend_hypothesis(bundle.clone());
    let mut db = Local::projected(&ctx, b)?;
    let left = db.characterize_member(property, mid, b, r)?;
    let right = derive::reflect(&ctx, mid, end, b, r)?;
    let pair = r.prove_and_intro(left, right).ok()?;
    let imp = r.prove_imp_intro(bundle, pair).ok()?;
    let body = r.prove_imp_elim(imp, evidence).ok()?;
    r.prove_imp_intro(hyp, body).ok()
}

impl<G: Clone + Ord> Local<'_, G> {
    fn characterize_member(
        &mut self,
        property: &Term<G>,
        mid: &Term<G>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        for (i, p) in r.premises().iter().enumerate() {
            let law = p.fact.term();
            let (n, steps, out) = conclusion(law);
            let Eq(Prop, _, rhs) = out else {
                continue;
            };
            let And(_, pred) = rhs.as_ref() else {
                continue;
            };
            if steps > MAX_DEPTH {
                continue;
            }
            let mut slots = vec![None; n];
            b.consume_work(1).then_some(())?;
            if !matching::match_trigger(pred, property, &mut slots, b)? {
                continue;
            }
            if slots.iter().any(Option::is_none) {
                self.bind_from_atoms(law, &mut slots, b)?;
            }
            let args = slots.into_iter().collect::<Option<Vec<_>>>()?;
            b.consume_work(steps).then_some(())?;
            let src = r.use_premise_in(self.ctx, i).ok()?;
            let iff = backchain::apply_with(self.ctx, src, steps, args.into_iter(), r, |g, r| {
                self.known(g, r)
            })?;
            let Eq(Prop, lhs, body) = iff.statement().term() else {
                return None;
            };
            let And(typed, tail) = body.as_ref() else {
                return None;
            };
            if tail.as_ref() != property {
                continue;
            }
            let link = self.congruence(mid, lhs, r)?;
            let eq = r.prove_trans_in(self.ctx, link, iff.clone()).ok()?;
            let base = self.member_typed(typed, b, r)?;
            let a = self.ctx.scoped_term(property).ok()?;
            let c = self.ctx.scoped_term(mid).ok()?;
            let f = self.ctx.extend_hypothesis(a.clone());
            let h = r.use_hypothesis_in(&f, 0).ok()?;
            let pair = r.prove_and_intro(base.weaken_hypotheses(1), h).ok()?;
            let rev = r.prove_symm_in(self.ctx, eq.clone()).ok()?;
            let forward = r.prove_eq_mp(rev.weaken_hypotheses(1), pair).ok()?;
            let fwd = r.prove_imp_intro(a.clone(), forward).ok()?;
            let g = self.ctx.extend_hypothesis(c.clone());
            let h = r.use_hypothesis_in(&g, 0).ok()?;
            let pair = r.prove_eq_mp(eq.weaken_hypotheses(1), h).ok()?;
            let backward = r.prove_and_right(pair).ok()?;
            let back = r.prove_imp_intro(c.clone(), backward).ok()?;
            return r.prove_prop_eq_from_iff_in(self.ctx, a, c, fwd, back).ok();
        }
        None
    }
    fn member_typed(
        &mut self,
        goal: &Term<G>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        if let Some(pf) = self.known(goal, r) {
            return Some(pf);
        }
        let (x, set) = member(goal)?;
        for (i, p) in r.premises().iter().enumerate() {
            let (n, steps, out) = conclusion(p.fact.term());
            if n != steps || n > MAX_DEPTH || !matches!(out, And(..)) {
                continue;
            }
            for part in backchain::conjuncts(out)? {
                let Eq(Set, l, t) = part else { continue };
                let mut slots = vec![None; n];
                b.consume_work(1).then_some(())?;
                if !matching::match_trigger(l, set, &mut slots, b)? {
                    continue;
                }
                let args = slots.into_iter().collect::<Option<Vec<_>>>()?;
                let need = inside(x, &instantiate_many(t, &args));
                let sub = self.type_by_application(&need, b, r)?;
                let eq = instantiate_many(part, &args);
                let src = r.use_premise_in(self.ctx, i).ok()?;
                let fields =
                    backchain::apply_with(self.ctx, src, steps, args.into_iter(), r, |_, _| None)?;
                let field = backchain::project(self.ctx, fields, &eq, r)?;
                let rev = r.prove_symm_in(self.ctx, field).ok()?;
                let App(h, _) = goal else { return None };
                let pf = r.prove_refl(&self.ctx.scoped_term(h).ok()?).ok()?;
                let cong = r.prove_cong_app(pf, rev).ok()?;
                return r.prove_eq_mp(cong, sub).ok();
            }
        }
        None
    }

    fn type_by_application(
        &mut self,
        need: &Term<G>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let (App(h, _), _) = member(need)? else {
            return None;
        };
        let App(_, f) = h.as_ref() else { return None };
        for (i, p) in r.premises().iter().enumerate() {
            let (n, steps, out) = conclusion(p.fact.term());
            if steps != n + 2 || steps > MAX_DEPTH || member(out).is_none() {
                continue;
            }
            let mut rule = p.fact.term();
            while let Forall(_, body) = rule {
                rule = body;
            }
            let Imp(guard, _) = rule else {
                continue;
            };
            let mut slots = vec![None; n];
            b.consume_work(1).then_some(())?;
            if !matching::match_trigger(out, need, &mut slots, b)? {
                continue;
            }
            for item in &self.pool.facts {
                if !member(&item.term).is_some_and(|(x, _)| x == f.as_ref()) {
                    continue;
                }
                b.consume_work(1).then_some(())?;
                let mut bound = slots.clone();
                if !matching::match_trigger(guard, &item.term, &mut bound, b)? {
                    continue;
                }
                let Some(args) = bound.into_iter().collect::<Option<Vec<_>>>() else {
                    continue;
                };
                b.consume_work(steps).then_some(())?;
                let src = r.use_premise_in(self.ctx, i).ok()?;
                return backchain::apply_with(self.ctx, src, steps, args.into_iter(), r, |g, r| {
                    self.known(g, r)
                });
            }
        }
        None
    }
}
