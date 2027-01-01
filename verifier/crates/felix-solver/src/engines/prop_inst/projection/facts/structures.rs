//! Apply guarded packages of structure laws whose parameters are fixed
//! by explicit local definitions. Use the derived fields to specialize a
//! nested membership rule and then normalize a map on a computed argument.
use super::*;
mod pointwise;
#[cfg(test)]
mod tests;
use CoreType::{Prop, Set};
use Term::{And, App, Bound, Eq, Forall, Imp};
fn mem<G>(t: &Term<G>) -> Option<(&Term<G>, &Term<G>)> {
    let App(m, set) = t else {
        return None;
    };
    let App(h, x) = m.as_ref() else {
        return None;
    };
    matches!(h.as_ref(), Term::Intrinsic(CoreIntrinsicTag::Member)).then_some((x, set))
}
fn package<G>(mut t: &Term<G>) -> bool {
    while let Forall(Set, body) = t {
        t = body;
    }
    let mut def = false;
    while let Imp(g, q) = t {
        if matches!(g.as_ref(),Eq(Set,x,v) if matches!(x.as_ref(),Bound(_))&&matches!(v.as_ref(),App(..)))
        {
            def = true;
        }
        t = q;
    }
    def && matches!(t, And(..))
}
pub(in super::super) fn relevant<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> bool {
    let And(pair, end) = p.goal.term() else {
        return false;
    };
    if !matches!(end.as_ref(), Eq(Set, ..))
        || p.premises.len() > MAX_RULES
        || p.ctx.hypotheses().len() > 96
    {
        return false;
    }
    let And(a, c) = pair.as_ref() else {
        return false;
    };
    mem(a).is_some()
        && (mem(c).is_some() || matches!(c.as_ref(), Eq(Set, ..)))
        && p.premises.iter().any(|p| package(p.fact.term()))
}
pub(in super::super) fn derive<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let mut local = Local::projected(p.ctx, b)?;
    for (i, pr) in p.premises.iter().enumerate() {
        if !package(pr.fact.term()) {
            continue;
        }
        let (n, steps, _) = conclusion(pr.fact.term());
        if n > MAX_DEPTH || steps > MAX_DEPTH * 2 {
            continue;
        }
        let mut slots = vec![None; n];
        local.bind_from_equalities(pr.fact.term(), &mut slots, b)?;
        let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        b.consume_work(steps).then_some(())?;
        let mark = r.checkpoint();
        let run = || {
            let src = r.use_premise_in(p.ctx, i).ok()?;
            let fields = backchain::apply_with(p.ctx, src, steps, args.into_iter(), r, |g, r| {
                local.known(g, r)
            })?;
            let h = fields.statement().clone();
            let ext = p.ctx.extend_hypothesis(h.clone());
            let pf = if matches!(p.goal.term(),And(a,_) if matches!(a.as_ref(),And(_,q) if matches!(q.as_ref(),Eq(Set,..))))
            {
                pointwise::derive(&ext, p.goal.term(), b, r)?
            } else {
                argument(&ext, p.goal.term(), b, r)?
            };
            let used = r.prove_imp_intro(h, pf).ok()?;
            r.prove_imp_elim(used, fields).ok()
        };
        if let Some(pf) = run() {
            return Some(pf);
        }
        r.rollback(mark);
        local.discard_cache();
    }
    None
}
fn argument<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let And(pair, end) = goal else {
        return None;
    };
    let And(first, second) = pair.as_ref() else {
        return None;
    };
    let (x, _) = mem(first)?;
    let (z, _) = mem(second)?;
    let Eq(Set, l, rhs) = end.as_ref() else {
        return None;
    };
    let App(map, actual) = l.as_ref() else {
        return None;
    };
    if actual.as_ref() != z {
        return None;
    }
    let mut local = Local::projected(ctx, b)?;
    let (inside, edge) = local.double_membership(first, b, r)?;
    let value = App(map.clone(), x.clone().into());
    let (_, name) = mem(&edge)?;
    let wanted = Eq(Set, value.into(), name.clone().into());
    let ext = ctx.extend_hypothesis(inside.statement().clone());
    let mut here = Local::projected(&ext, b)?;
    let image = here.identify(&edge, &wanted, b, r)?;
    let child = ext.extend_hypothesis(image.statement().clone());
    let mut child_local = Local::projected(&child, b)?;
    let def = child_local.direct(z, r)?;
    let Eq(Set, u, t) = def.statement().term() else {
        return None;
    };
    if u.as_ref() != z {
        return None;
    }
    let App(m, d) = second.as_ref() else {
        return None;
    };
    let App(h, _) = m.as_ref() else {
        return None;
    };
    let expanded = App(App(h.clone(), t.clone()).into(), d.clone());
    let fact = child_local.apply(&expanded, b, r, false)?;
    let change = child_local.congruence(&expanded, second, r)?;
    let member = r.prove_eq_mp(change, fact).ok()?;
    let fixed = r.prove_refl(&child.scoped_term(map).ok()?).ok()?;
    let start = r.prove_cong_app(fixed, def).ok()?;
    let Eq(Set, _, mapped) = start.statement().term() else {
        return None;
    };
    let eval = child_local.map_step(mapped, rhs, b, r)?;
    let done = r.prove_trans_in(&child, start, eval).ok()?;
    let left = r.use_hypothesis_in(&child, 1).ok()?;
    let pair = r.prove_and_intro(left, member).ok()?;
    let both = r.prove_and_intro(pair, done).ok()?;
    let imp = r.prove_imp_intro(image.statement().clone(), both).ok()?;
    let proof = r.prove_imp_elim(imp, image).ok()?;
    let imp = r.prove_imp_intro(inside.statement().clone(), proof).ok()?;
    r.prove_imp_elim(imp, inside).ok()
}
impl<G: Clone + Ord> Local<'_, G> {
    /// From u ∈ V and a contract on V's elements, project an output for u.
    fn double_membership(
        &mut self,
        goal: &Term<G>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<(BuiltProof<G>, Term<G>)> {
        let (x, _) = mem(goal)?;
        for edge in 0..self.pool.facts.len() {
            let Some((y, q)) = mem(&self.pool.facts[edge].term) else {
                continue;
            };
            if y != x {
                continue;
            }
            let q = q.clone();
            let input = self.pool.facts[edge].term.clone();
            for i in 0..self.pool.facts.len() {
                let Forall(Set, body) = &self.pool.facts[i].term else {
                    continue;
                };
                if !matches!(body.as_ref(),Imp(_,t) if matches!(t.as_ref(),And(..))) {
                    continue;
                }
                b.consume_work(2).then_some(())?;
                let Imp(g, parts) = &instantiate_many(body, std::slice::from_ref(&q)) else {
                    continue;
                };
                let Some(guard) = self.pool.find(g) else {
                    continue;
                };
                for sub in backchain::conjuncts(parts)? {
                    let Forall(Set, tail) = sub else {
                        continue;
                    };
                    let Imp(test, facts) = &instantiate_many(tail, std::slice::from_ref(x)) else {
                        continue;
                    };
                    if test.as_ref() != &input || !backchain::conjuncts(facts)?.contains(&goal) {
                        continue;
                    }
                    let pf = self.pool.materialize(i, self.ctx, r).ok()?;
                    let have = self.pool.materialize(guard, self.ctx, r).ok()?;
                    let rule = r
                        .prove_forall_elim(pf, self.ctx.scoped_term(&q).ok()?)
                        .ok()?;
                    let all = r.prove_imp_elim(rule, have).ok()?;
                    let inner = backchain::project(self.ctx, all, sub, r)?;
                    let rule = r
                        .prove_forall_elim(inner, self.ctx.scoped_term(x).ok()?)
                        .ok()?;
                    let source = self.pool.materialize(edge, self.ctx, r).ok()?;
                    let out = r.prove_imp_elim(rule, source).ok()?;
                    let result = if out.statement().term() == goal {
                        out
                    } else {
                        backchain::project(self.ctx, out, goal, r)?
                    };
                    return Some((result, input));
                }
            }
        }
        None
    }
    fn identify(
        &mut self,
        edge: &Term<G>,
        wanted: &Term<G>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        for i in 0..self.pool.facts.len() {
            let (n, steps, out) = conclusion(&self.pool.facts[i].term);
            let Eq(Prop, a, c) = out else {
                continue;
            };
            if n > MAX_DEPTH || steps > MAX_DEPTH * 2 {
                continue;
            }
            let mut slots = vec![None; n];
            if !match_pattern(a, edge, n, 0, &mut slots)
                || !match_pattern(c, wanted, n, 0, &mut slots)
            {
                continue;
            }
            let args = slots.into_iter().collect::<Option<Vec<_>>>()?;
            b.consume_work(steps).then_some(())?;
            let src = self.pool.materialize(i, self.ctx, r).ok()?;
            let pf = backchain::apply_with(self.ctx, src, steps, args.into_iter(), r, |g, r| {
                self.guard(g, b, r, 3)
            })?;
            let inside = self.known(edge, r)?;
            return r.prove_eq_mp(pf, inside).ok();
        }
        None
    }

    fn map_step(
        &mut self,
        input: &Term<G>,
        out: &Term<G>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let start = self.apply(input, b, r, true)?;
        let Eq(Set, _, value) = start.statement().term() else {
            return None;
        };
        let App(op, p) = value.as_ref() else {
            return None;
        };
        let App(left, y) = p.as_ref() else {
            return None;
        };
        let App(pair, x) = left.as_ref() else {
            return None;
        };
        let a = self.operand(x, b, r)?;
        let c = self.operand(y, b, r)?;
        let base = r.prove_refl(&self.ctx.scoped_term(pair).ok()?).ok()?;
        let left = r.prove_cong_app(base, a).ok()?;
        let pair = r.prove_cong_app(left, c).ok()?;
        let fixed = r.prove_refl(&self.ctx.scoped_term(op).ok()?).ok()?;
        let middle = r.prove_cong_app(fixed, pair).ok()?;
        let Eq(Set, _, result) = middle.statement().term() else {
            return None;
        };
        let end = self.apply(result, b, r, true)?;
        if !matches!(end.statement().term(),Eq(Set,_,v) if v.as_ref()==out) {
            return None;
        }
        let part = r.prove_trans_in(self.ctx, start, middle).ok()?;
        r.prove_trans_in(self.ctx, part, end).ok()
    }
    fn operand(
        &mut self,
        input: &Term<G>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        if let Some(known) = self.direct(input, r) {
            return Some(known);
        }
        let step = self.apply(input, b, r, true)?;
        let Eq(Set, _, value) = step.statement().term() else {
            return None;
        };
        let App(head, x) = value.as_ref() else {
            return Some(step);
        };
        let Some(alias) = self.direct(x, r) else {
            return Some(step);
        };
        let fixed = r.prove_refl(&self.ctx.scoped_term(head).ok()?).ok()?;
        let change = r.prove_cong_app(fixed, alias).ok()?;
        r.prove_trans_in(self.ctx, step, change).ok()
    }
}
