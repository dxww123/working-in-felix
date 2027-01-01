//! Evaluate both sides of an equality at their common argument using a
//! guarded universal projected from a structure theorem. Its domain
//! equation and its evaluation law are used in the same scope.
use super::*;
use CoreType::Set;
use Term::{And, App, Eq, Forall};
#[cfg(test)]
mod tests;

pub(in super::super) fn relevant<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> bool {
    let Eq(Set, l, r) = p.goal.term() else {
        return false;
    };
    let (App(f, x), App(g, y)) = (l.as_ref(), r.as_ref()) else {
        return false;
    };
    if !matches!((f.as_ref(), g.as_ref()), (App(..), App(..)))
        || x != y
        || f.application_spine().0 != g.application_spine().0
        || p.premises.len() > MAX_RULES
        || p.ctx.hypotheses().len() > 96
    {
        return false;
    }
    p.ctx
        .hypotheses()
        .iter()
        .any(|h| matches!(h.term(), Forall(Set, _)))
        && p.premises.iter().any(|p| outputs::relevant(p.fact.term()))
}

pub(in super::super) fn derive<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let Eq(Set, l, right) = p.goal.term() else {
        return None;
    };

    for (i, pr) in p.premises.iter().enumerate() {
        let law = pr.fact.term();
        if !outputs::relevant(law) {
            continue;
        }
        let (n, steps, out) = conclusion(law);
        for part in backchain::conjuncts(out)? {
            if !matches!(part, Forall(Set, _)) {
                continue;
            }
            let (k, inner, body) = conclusion(part);
            if k == 0
                || k > MAX_DEPTH
                || inner <= k
                || inner > MAX_DEPTH * 2
                || !matches!(body, And(..))
            {
                continue;
            }
            for (position, selected) in backchain::conjuncts(body)?.into_iter().enumerate() {
                let Eq(Set, pattern, _) = selected else {
                    continue;
                };
                if !b.consume_work(1) {
                    return None;
                }
                let mut left = vec![None; n + k];
                if !match_pattern(pattern, l, n + k, 0, &mut left) {
                    continue;
                }
                let mut second = left.clone();
                second[n..].fill(None);
                if !match_pattern(pattern, right, n + k, 0, &mut second) {
                    continue;
                }
                let Some(xs) = left.split_off(n).into_iter().collect::<Option<Vec<_>>>() else {
                    continue;
                };
                let Some(ys) = second.split_off(n).into_iter().collect::<Option<Vec<_>>>() else {
                    continue;
                };
                let mark = r.checkpoint();
                let run = || {
                    b.consume_work(steps + 2 * inner).then_some(())?;
                    let mut local = Local::projected(p.ctx, b)?;
                    local.bind_from_equalities(law, &mut left, b)?;
                    let args = left.into_iter().collect::<Option<Vec<_>>>()?;
                    let rule = instantiate_many(part, &args);
                    let output = *backchain::conjuncts(conclusion(&rule).2)?.get(position)?;

                    let theorem = r.use_premise_in(p.ctx, i).ok()?;
                    let fields = backchain::apply_with(
                        p.ctx,
                        theorem,
                        steps,
                        args.into_iter(),
                        r,
                        |g, r| local.known(g, r),
                    )?;

                    let hyp = fields.statement().clone();
                    let child = p.ctx.extend_hypothesis(hyp.clone());
                    let mut local = Local::projected(&child, b)?;
                    let mut evaluate = |args: Vec<Term<G>>| {
                        let all = local.known(&rule, r)?;
                        let target = instantiate_many(output, &args);
                        let values = backchain::apply_with(
                            &child,
                            all,
                            inner,
                            args.into_iter(),
                            r,
                            |g, r| local.pointwise_input(g, b, r, MAX_DEPTH),
                        )?;
                        backchain::project(&child, values, &target, r)
                    };
                    let first = evaluate(xs)?;

                    let last = evaluate(ys)?;

                    let (Eq(Set, _, a), Eq(Set, _, c)) =
                        (first.statement().term(), last.statement().term())
                    else {
                        return None;
                    };
                    let middle = local.apply(a, b, r, true)?;

                    let Eq(Set, _, actual) = middle.statement().term() else {
                        return None;
                    };
                    let end = local.congruence(actual, c, r)?;
                    let link = r.prove_trans_in(&child, middle, end).ok()?;
                    let lhs = r.prove_trans_in(&child, first, link).ok()?;
                    let rhs = r.prove_symm_in(&child, last).ok()?;
                    let proof = r.prove_trans_in(&child, lhs, rhs).ok()?;
                    let arrow = r.prove_imp_intro(hyp, proof).ok()?;
                    r.prove_imp_elim(arrow, fields).ok()
                };
                if let Some(pf) = run() {
                    return Some(pf);
                }
                r.rollback(mark);
            }
        }
    }
    None
}

impl<G: Clone + Ord> Local<'_, G> {
    /// A composite operand can have a closure proof under a local name
    /// for the same domain. Determine all parameters from the operand,
    /// then transport the proved membership along actual equalities.
    fn pointwise_input(
        &mut self,
        goal: &Term<G>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
        depth: usize,
    ) -> Option<BuiltProof<G>> {
        if depth == 0 || !b.consume_work(1) {
            return None;
        }
        if let Some(pf) = self.known(goal, r) {
            return Some(pf);
        }
        if let And(x, y) = goal {
            let a = self.pointwise_input(x, b, r, depth - 1)?;
            let c = self.pointwise_input(y, b, r, depth - 1)?;
            return r.prove_and_intro(a, c).ok();
        }
        let App(wanted, _) = goal else {
            return None;
        };
        for id in 0..self.pool.facts.len() {
            let fact = self.pool.facts[id].term.clone();
            if !matches!(fact, App(..) | Forall(Set, _)) {
                continue;
            }
            let (n, steps, out) = conclusion(&fact);
            if n > MAX_DEPTH || steps > 2 * MAX_DEPTH {
                continue;
            }
            for part in backchain::conjuncts(out)? {
                let App(pattern, _) = part else {
                    continue;
                };
                if n == 0 && pattern != wanted {
                    continue;
                }
                b.consume_work(1).then_some(())?;
                let mut slots = vec![None; n];
                if !match_pattern(pattern, wanted, n, 0, &mut slots) {
                    continue;
                }
                let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                    continue;
                };
                let given = instantiate_many(part, &args);
                let mark = r.checkpoint();
                let run = || {
                    let eq = self.by_components(&given, goal, b, r, MAX_DEPTH)?;
                    let source = self.pool.materialize(id, self.ctx, r).ok()?;
                    let proof = backchain::apply_with(
                        self.ctx,
                        source,
                        steps,
                        args.into_iter(),
                        r,
                        |g, r| self.known(g, r),
                    )?;
                    let atom = if proof.statement().term() == &given {
                        proof
                    } else {
                        backchain::project(self.ctx, proof, &given, r)?
                    };
                    r.prove_eq_mp(eq, atom).ok()
                };
                if let Some(pf) = run() {
                    return Some(pf);
                }
                self.discard_cache();
                r.rollback(mark);
            }
        }

        None
    }
}
