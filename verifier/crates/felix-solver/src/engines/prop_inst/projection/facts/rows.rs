//! Reassemble a finite system of equations. Enumerate only a domain
//! with a given covering disjunction, and specialize each guarded
//! equation only at arguments with an independent membership proof.
use super::*;
use felix_core::instantiate_canonical;
use CoreType::{Prop, Set};
use Term::{And, Bound, Eq, Forall, Imp, Or};
#[cfg(test)]
mod tests;
fn row<G>(t: &Term<G>) -> Option<(&Term<G>, &Term<G>)> {
    let Forall(Set, body) = t else {
        return None;
    };
    let Imp(g, out) = body.as_ref() else {
        return None;
    };
    let Term::App(pred, _) = g.as_ref() else {
        return None;
    };
    let Term::App(member, x) = pred.as_ref() else {
        return None;
    };
    if !matches!(member.as_ref(), Term::Intrinsic(CoreIntrinsicTag::Member))
        || !matches!(x.as_ref(), Bound(0))
    {
        return None;
    }
    matches!(out.as_ref(), Eq(Set, ..)).then_some((g, out))
}
fn cover<G: Clone + std::cmp::Eq>(t: &Term<G>, guard: &Term<G>) -> Option<Vec<Term<G>>> {
    let Forall(Set, body) = t else {
        return None;
    };
    let Imp(g, cases) = body.as_ref() else {
        return None;
    };
    if g.as_ref() != guard || !matches!(cases.as_ref(), Or(..)) {
        return None;
    }
    let mut stack = vec![cases.as_ref()];
    let mut values = Vec::new();
    while let Some(part) = stack.pop() {
        if stack.len() + values.len() >= MAX_DEPTH {
            return None;
        }
        match part {
            Or(a, b) => stack.extend([b.as_ref(), a.as_ref()]),
            Eq(Set, l, r) if matches!(l.as_ref(), Bound(0)) && !contains_bound_below(r, 1) => {
                values.push(instantiate_canonical(&Bound(0), r));
            }
            _ => return None,
        }
    }
    Some(values)
}
// Traverse a bounded prefix of conjunctions, never the bodies of
// unrelated implications. Both systems must have explicit covers.
fn select<'a, G: Clone + Ord>(p: &'a SolverProblem<'_, G>) -> Option<(usize, Vec<Cover<'a, G>>)> {
    let Eq(Prop, l, r) = p.goal.term() else {
        return None;
    };
    if p.premises.len() > MAX_RULES || p.ctx.hypotheses().len() > 96 {
        return None;
    }
    let (all, fields) = match (l.as_ref(), r.as_ref()) {
        (Forall(Set, _), And(..)) => (l, r),
        (And(..), Forall(Set, _)) => (r, l),
        _ => return None,
    };
    let mut guards = vec![row(all)?.0];
    for part in backchain::conjuncts(fields)? {
        if let Some((g, _)) = row(part) {
            if !guards.contains(&g) {
                guards.push(g);
            }
        } else if !matches!(part, Eq(Set, ..)) {
            return None;
        }
    }
    if guards.len() < 2 || guards.len() > MAX_DEPTH {
        return None;
    }
    let mut scanned = 0;
    for (i, pr) in p.premises.iter().enumerate() {
        if !matches!(pr.fact.term(), And(..)) {
            continue;
        }
        let mut stack = vec![pr.fact.term()];
        let mut covers = vec![];
        while let Some(t) = stack.pop() {
            scanned += 1;
            if scanned > MAX_RULES * 4 {
                return None;
            }
            if let And(x, y) = t {
                stack.extend([x.as_ref(), y.as_ref()]);
            } else if matches!(t, Forall(Set, _)) {
                for &guard in &guards {
                    if covers.iter().any(|(h, _, _)| *h == guard) {
                        continue;
                    }
                    if let Some(values) = cover(t, guard) {
                        covers.push((guard, t, values));
                        if covers.len() == guards.len() {
                            return Some((i, covers));
                        }
                    }
                }
            }
        }
    }
    None
}

pub(in super::super) fn try_prove<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
    work: &mut usize,
) -> Option<BuiltProof<G>> {
    let (i, covers) = select(p)?;
    attempt(b, r, work, |b, r| {
        let Eq(Prop, l, right) = p.goal.term() else {
            return None;
        };
        let a = p.ctx.scoped_term(l).ok()?;
        let z = p.ctx.scoped_term(right).ok()?;
        let mut direction = |input: &ScopedCheckedCore<G>, target: &Term<G>| {
            let ext = p.ctx.extend_hypothesis(input.clone());
            let mut pool = FactPool::new();
            for (j, h) in ext.hypotheses().iter().enumerate() {
                pool.insert(h.term().clone(), FactOrigin::Hyp(j))?;
            }
            pool.insert(p.premises[i].fact.term().clone(), FactOrigin::Premise(i))?;
            let mut local = Local::from_pool(&ext, b, false, pool)?;
            local.add_rows(&covers, b)?;
            let pf = local.fields(target, &covers, b, r, MAX_DEPTH)?;
            r.prove_imp_intro(input.clone(), pf).ok()
        };
        let az = direction(&a, right)?;
        let za = direction(&z, l)?;
        r.prove_prop_eq_from_iff_in(p.ctx, a, z, az, za).ok()
    })
}

type Cover<'a, G> = (&'a Term<G>, &'a Term<G>, Vec<Term<G>>);
impl<G: Clone + Ord> Local<'_, G> {
    fn add_rows(&mut self, covers: &[Cover<'_, G>], b: &mut BudgetTracker) -> Option<()> {
        let start = self.pool.facts.len();
        for id in 0..start {
            let t = self.pool.facts[id].term.clone();
            let Some((guard, _)) = row(&t) else {
                continue;
            };
            let Some((_, _, values)) = covers.iter().find(|(h, _, _)| *h == guard) else {
                continue;
            };
            let Forall(_, body) = &t else {
                return None;
            };
            for x in values {
                b.consume_work(2).then_some(())?;
                let instance = instantiate_canonical(x, body);
                let Imp(g, out) = &instance else {
                    return None;
                };
                let Some(arg) = self.pool.find(g) else {
                    continue;
                };
                let Eq(Set, l, r) = out.as_ref() else {
                    return None;
                };
                let rule = self.pool.insert(
                    instance.clone(),
                    FactOrigin::ForallElim(id, vec![x.clone()]),
                )?;
                let value = self
                    .pool
                    .insert(out.as_ref().clone(), FactOrigin::ImpElim(rule, arg))?;
                self.equations.entry(l.as_ref().clone()).or_default().push((
                    r.as_ref().clone(),
                    value,
                    false,
                ));
                self.equations.entry(r.as_ref().clone()).or_default().push((
                    l.as_ref().clone(),
                    value,
                    true,
                ));
            }
        }
        Some(())
    }
    fn fields(
        &mut self,
        goal: &Term<G>,
        covers: &[Cover<'_, G>],
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
        depth: usize,
    ) -> Option<BuiltProof<G>> {
        if depth == 0 || !b.consume_work(1) {
            return None;
        }
        if let And(l, right) = goal {
            let x = self.fields(l, covers, b, r, depth - 1)?;
            let y = self.fields(right, covers, b, r, depth - 1)?;
            return r.prove_and_intro(x, y).ok();
        }
        if let Some((guard, out)) = row(goal) {
            let (_, law, vals) = covers.iter().find(|(h, _, _)| *h == guard)?;
            let mut cases = None;
            for value in vals {
                let target = instantiate_canonical(value, out);
                let pf = self.row_chain(&target, &mut vec![], b, r)?;
                cases = Some(if let Some(left) = cases {
                    r.prove_and_intro(left, pf).ok()?
                } else {
                    pf
                });
            }
            let rule = self.known(law, r)?;
            let evidence = cases?;
            let choice = rule.statement().clone();
            let ext = self.ctx.extend_hypothesis(choice.clone());
            let h = evidence.statement().clone();
            let child = ext.extend_hypothesis(h.clone());
            let pf = finite::solve(&child, goal, b, r)?;
            let pf = r.prove_imp_intro(h, pf).ok()?;
            let pf = r.prove_imp_elim(pf, evidence.weaken_hypotheses(1)).ok()?;
            let pf = r.prove_imp_intro(choice, pf).ok()?;
            return r.prove_imp_elim(pf, rule).ok();
        }
        self.row_chain(goal, &mut vec![], b, r)
    }
    fn row_chain(
        &mut self,
        goal: &Term<G>,
        seen: &mut Vec<Term<G>>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        if seen.len() >= MAX_DEPTH || seen.contains(goal) || !b.consume_work(1) {
            return None;
        }
        let Eq(Set, x, z) = goal else {
            return None;
        };
        if let Some(id) = self.pool.find(goal) {
            return self.pool.materialize(id, self.ctx, r).ok();
        }
        seen.push(goal.clone());
        for id in 0..self.pool.facts.len() {
            let Eq(Prop, l, right) = &self.pool.facts[id].term else {
                continue;
            };
            let (other, flip) = if l.as_ref() == goal {
                (right.clone(), true)
            } else if right.as_ref() == goal {
                (l.clone(), false)
            } else {
                continue;
            };
            if let Some(input) = self.row_chain(&other, seen, b, r) {
                let mut iff = self.pool.materialize(id, self.ctx, r).ok()?;
                if flip {
                    iff = r.prove_symm_in(self.ctx, iff).ok()?;
                }
                return r.prove_eq_mp(iff, input).ok();
            }
        }
        for (y, id, flip) in self.equations.get(x).cloned().unwrap_or_default() {
            if !b.consume_work(1) {
                return None;
            }
            let target = Eq(Set, Arc::new(y), z.clone());
            if let Some(end) = self.row_chain(&target, seen, b, r) {
                let mut first = self.pool.materialize(id, self.ctx, r).ok()?;
                if flip {
                    first = r.prove_symm_in(self.ctx, first).ok()?;
                }
                return r.prove_trans_in(self.ctx, first, end).ok();
            }
        }
        seen.pop();
        None
    }
}
