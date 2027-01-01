//! Prove simultaneous evaluations of named functions and compositions.
//! Instantiate type contracts only at source functions that occur in
//! the goal. A previously proved evaluation can then supply the argument
//! of the next map, with every change justified by congruence.
use super::*;
use CoreType::Set;
use Term::{And, App, Bound, Eq};
#[cfg(test)]
mod tests;

fn binary<G>(t: &Term<G>) -> Option<(&Term<G>, &Term<G>, &Term<G>)> {
    let App(f, x) = t else {
        return None;
    };
    let App(h, y) = f.as_ref() else {
        return None;
    };
    Some((h, y, x))
}

pub(in super::super) fn relevant<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> bool {
    if !matches!(p.goal.term(), And(..))
        || p.premises.is_empty()
        || p.premises.len() > MAX_RULES
        || p.ctx.hypotheses().len() > 96
    {
        return false;
    }
    let Some(parts) = backchain::conjuncts(p.goal.term()) else {
        return false;
    };
    if parts.len() > MAX_DEPTH {
        return false;
    }
    let mut first = None;
    let (mut named, mut composed) = (false, false);
    for part in parts {
        let Eq(Set, t, _) = part else {
            return false;
        };
        let Some((eval, f, x)) = binary(t) else {
            return false;
        };
        if !matches!(eval, Term::Global(_) | Term::Intrinsic(_)) {
            return false;
        }
        if first.is_some_and(|pair| pair != (eval, x)) {
            return false;
        }
        first = Some((eval, x));
        named |= matches!(f, Bound(_));
        composed |= binary(f).is_some();
    }
    named && composed && p.premises.iter().any(|p| outputs::relevant(p.fact.term()))
}

pub(in super::super) fn derive<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let mut local = Local::projected(p.ctx, b)?;
    let mut maps = vec![];
    for part in backchain::conjuncts(p.goal.term())? {
        b.consume_work(1).then_some(())?;
        let Eq(Set, t, _) = part else {
            return None;
        };
        let (_, f, _) = binary(t)?;
        maps.push(f.clone());
        for value in std::iter::once(f).chain(
            local
                .equations
                .get(f)
                .into_iter()
                .flatten()
                .map(|(v, ..)| v),
        ) {
            if let Some((_, outer, inner)) = binary(value) {
                maps.extend_from_slice(&[outer.clone(), inner.clone()]);
            }
        }
    }
    let derived = local.map_membership(&maps, b, r)?;

    let hyp = derived.statement().clone();
    let child = p.ctx.extend_hypothesis(hyp.clone());
    let mut local = Local::projected(&child, b)?;
    // First expose the underlying function type of the source.
    // Then specialize the domain and range laws only at typed operands.
    let id = local.pool.find(hyp.term())?;
    local.apply_contracts(
        vec![(id, hyp.term().application_spine().0.clone())],
        None,
        b,
        r,
    )?;

    for (i, p) in p.premises.iter().enumerate() {
        if matches!(p.fact.term(), App(..)) {
            local
                .pool
                .insert(p.fact.term().clone(), FactOrigin::Premise(i))?;
        }
    }
    let mut inputs = vec![];
    for (id, f) in local.pool.facts.iter().enumerate() {
        let Some((head, x, ty)) = binary(&f.term) else {
            continue;
        };
        if maps.contains(x) && binary(ty).is_some() {
            inputs.push((id, head.clone()));
        }
    }

    local.apply_contracts(inputs, None, b, r)?;

    local.import_equations(r, b)?;
    let pf = local.compose_values(p.goal.term(), &mut vec![], b, r)?;
    let intro = r.prove_imp_intro(hyp, pf).ok()?;
    r.prove_imp_elim(intro, derived).ok()
}

impl<G: Clone + Ord> Local<'_, G> {
    /// A field theorem can identify a named carrier with a function
    /// space. Transport the original membership across that projection.
    fn map_membership(
        &mut self,
        maps: &[Term<G>],
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        for (i, p) in r.premises().iter().enumerate() {
            let rule = p.fact.term();
            if !outputs::relevant(rule) {
                continue;
            }
            let (n, steps, out) = conclusion(rule);
            let mut slots = vec![None; n];
            self.bind_from_equalities(rule, &mut slots, b)?;
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            for part in backchain::conjuncts(out)? {
                let Eq(Set, a, _) = part else {
                    continue;
                };
                let carrier = instantiate_many(a, &args);
                let Some((id, op)) = self.pool.facts.iter().enumerate().find_map(|(id, h)| {
                    let (_, f, domain) = binary(&h.term)?;
                    let App(op, _) = &h.term else {
                        return None;
                    };
                    (domain == &carrier && maps.contains(f)).then_some((id, op.clone()))
                }) else {
                    continue;
                };
                b.consume_work(steps).then_some(())?;
                let source = r.use_premise_in(self.ctx, i).ok()?;
                let fields = backchain::apply_with(
                    self.ctx,
                    source,
                    steps,
                    args.clone().into_iter(),
                    r,
                    |g, r| self.known(g, r),
                )?;
                let eq = backchain::project(self.ctx, fields, &instantiate_many(part, &args), r)?;
                let fixed = r.prove_refl(&self.ctx.scoped_term(&op).ok()?).ok()?;
                let transport = r.prove_cong_app(fixed, eq).ok()?;
                let base = self.pool.materialize(id, self.ctx, r).ok()?;
                return r.prove_eq_mp(transport, base).ok();
            }
        }
        None
    }

    /// First evaluate the composition. The inner argument may have
    /// already been computed by an earlier conjunct. Use its proof to
    /// simplify the argument, then apply the outer function's own law.
    fn compose_values(
        &mut self,
        t: &Term<G>,
        prior: &mut Vec<BuiltProof<G>>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        if let And(a, c) = t {
            let left = self.compose_values(a, prior, b, r)?;
            let right = self.compose_values(c, prior, b, r)?;
            return r.prove_and_intro(left, right).ok();
        }
        let Eq(Set, l, right) = t else {
            return None;
        };

        let mut pf = self.value_step(l, b, r)?;

        let Eq(Set, _, mid) = pf.statement().term() else {
            return None;
        };
        if let App(op, x) = mid.as_ref() {
            if let Some(eq) = prior
                .iter()
                .find(|p| matches!(p.statement().term(),Eq(Set,a,_) if a==x))
            {
                let head = r.prove_refl(&self.ctx.scoped_term(op).ok()?).ok()?;
                let step = r.prove_cong_app(head, eq.clone()).ok()?;
                pf = r.prove_trans_in(self.ctx, pf, step).ok()?;
            }
        }
        let Eq(Set, _, mid) = pf.statement().term() else {
            return None;
        };
        let applied = self.value_step(mid, b, r)?;

        let Eq(Set, _, end) = applied.statement().term() else {
            return None;
        };
        let finish = self.congruence(end, right, r)?;
        let tail = r.prove_trans_in(self.ctx, applied, finish).ok()?;
        let proof = r.prove_trans_in(self.ctx, pf, tail).ok()?;
        prior.push(proof.clone());
        Some(proof)
    }

    fn value_step(
        &mut self,
        goal: &Term<G>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        for (i, p) in r.premises().iter().enumerate() {
            let (n, steps, out) = conclusion(p.fact.term());
            let Eq(Set, l, _) = out else {
                continue;
            };
            if n == 0 || n > MAX_DEPTH || steps > MAX_DEPTH * 2 {
                continue;
            }
            b.consume_work(1).then_some(())?;
            let mut slots = vec![None; n];
            if !self.matches(l, goal, &mut slots, MAX_DEPTH) {
                continue;
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            let lhs = instantiate_many(l, &args);

            if !self.compatible(goal, &lhs, MAX_DEPTH) {
                continue;
            }
            let src = r.use_premise_in(self.ctx, i).ok()?;
            let pf = backchain::apply_with(self.ctx, src, steps, args.into_iter(), r, |g, r| {
                self.map_guard(g, b, r)
            })?;
            if &lhs == goal {
                return Some(pf);
            }
            let eq = self.congruence(goal, &lhs, r)?;
            return r.prove_trans_in(self.ctx, eq, pf).ok();
        }
        None
    }

    fn map_guard(
        &mut self,
        t: &Term<G>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        b.consume_work(1).then_some(())?;
        if let Some(pf) = self.known(t, r) {
            return Some(pf);
        }
        if let And(a, c) = t {
            let left = self.known(a, r)?;
            let right = self.known(c, r)?;
            return r.prove_and_intro(left, right).ok();
        }
        let App(f, _) = t else {
            return None;
        };
        for id in 0..self.pool.facts.len() {
            let g = self.pool.facts[id].term.clone();
            if !matches!(&g,App(x,_) if x==f) {
                continue;
            }
            if let Some(eq) = self.by_components(&g, t, b, r, MAX_DEPTH) {
                let pf = self.pool.materialize(id, self.ctx, r).ok()?;
                return r.prove_eq_mp(eq, pf).ok();
            }
        }

        None
    }
}
