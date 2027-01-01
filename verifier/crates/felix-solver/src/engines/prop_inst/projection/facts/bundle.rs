//! Preserve the correlation of an output condition and its equation.
//! Matching them separately may lose the arguments needed to discharge
//! the same theorem's input conditions. Matching never proves an alias.
use super::*;
use CoreType::Set;
use Term::{And, App, Eq};

fn pair<G>(term: &Term<G>) -> Option<(&Term<G>, &Term<G>)> {
    let And(a, b) = term else {
        return None;
    };
    matches!((a.as_ref(), b.as_ref()), (App(..), Eq(Set, ..))).then_some((a, b))
}

pub(in super::super) fn prove<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let (condition, equation) = pair(goal)?;
    for (index, p) in rec.premises().iter().enumerate().take(MAX_RULES) {
        let rule = p.fact.term();
        let (n, steps, out) = conclusion(rule);
        if n == 0 || n > MAX_DEPTH || steps <= n || steps > 2 * MAX_DEPTH {
            continue;
        }
        let Some((guard, result)) = pair(out) else {
            continue;
        };
        if guard.application_spine().0 != condition.application_spine().0 {
            continue;
        }
        if !budget.consume_work(steps) {
            return None;
        }
        let mut local = Local::new(ctx, budget)?;
        let mut slots = vec![None; n];
        if !local.matches(guard, condition, &mut slots, MAX_DEPTH)
            || !local.matches(result, equation, &mut slots, MAX_DEPTH)
        {
            continue;
        }
        if slots.iter().any(Option::is_none) {
            local.bind_from_equalities(rule, &mut slots, budget)?;
        }
        let Some(values) = slots.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        let mut trial = rec.clone();
        let law = trial.use_premise_in(ctx, index).ok()?;
        let Some(instance) =
            backchain::apply_with(ctx, law, steps, values.into_iter(), &mut trial, |g, r| {
                if let Eq(Set, a, b) = g {
                    local.link(a, b, budget, r)
                } else {
                    local.input(g, budget, r, MAX_DEPTH)
                }
            })
        else {
            continue;
        };
        let Some(proof) = local.transport_pair(instance, condition, equation, &mut trial) else {
            continue;
        };
        *rec = trial;
        return Some(proof);
    }
    None
}

impl<G: Clone + Ord> Local<'_, G> {
    /// Transport one projected equality between the requested endpoints.
    /// Every adjustment must itself be justified by congruence.
    pub(in super::super) fn link(
        &mut self,
        from: &Term<G>,
        to: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        if self.compatible(from, to, MAX_DEPTH) {
            return self.congruence(from, to, rec);
        }
        for id in 0..self.pool.facts.len() {
            let Eq(Set, l, r) = &self.pool.facts[id].term else {
                continue;
            };
            if !budget.consume_work(1) {
                return None;
            }
            let reverse =
                if self.compatible(from, l, MAX_DEPTH) && self.compatible(r, to, MAX_DEPTH) {
                    false
                } else if self.compatible(from, r, MAX_DEPTH) && self.compatible(l, to, MAX_DEPTH) {
                    true
                } else {
                    continue;
                };
            let proof = self.pool.materialize(id, self.ctx, rec).ok()?;
            let proof = if reverse {
                rec.prove_symm_in(self.ctx, proof).ok()?
            } else {
                proof
            };
            return self.adjust(proof, from, to, rec);
        }
        None
    }

    fn adjust(
        &mut self,
        pf: BuiltProof<G>,
        from: &Term<G>,
        to: &Term<G>,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let Eq(Set, l, r) = pf.statement().term() else {
            return None;
        };
        let after = if r.as_ref() == to {
            None
        } else {
            Some(self.congruence(r, to, rec)?)
        };
        let pf = if l.as_ref() == from {
            pf
        } else {
            let before = self.congruence(from, l, rec)?;
            rec.prove_trans_in(self.ctx, before, pf).ok()?
        };
        if let Some(after) = after {
            rec.prove_trans_in(self.ctx, pf, after).ok()
        } else {
            Some(pf)
        }
    }

    fn transport_pair(
        &mut self,
        instance: BuiltProof<G>,
        condition: &Term<G>,
        equation: &Term<G>,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let Eq(Set, l, r) = equation else {
            return None;
        };
        let mut guard = rec.prove_and_left(instance.clone()).ok()?;
        if guard.statement().term() != condition {
            let eq = self.congruence(guard.statement().term(), condition, rec)?;
            guard = rec.prove_eq_mp(eq, guard).ok()?;
        }
        let result = rec.prove_and_right(instance).ok()?;
        let result = self.adjust(result, l, r, rec)?;
        rec.prove_and_intro(guard, result).ok()
    }
}
