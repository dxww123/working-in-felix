//! Relate a conjunction of equations to guard-based equality criteria.
//! The criterion is just an imported equivalence. All domain hypotheses
//! and the equality on its other side must have independent derivations.
use super::*;
use CoreType::{Prop, Set};
use Term::{And, App, Eq};

pub(super) fn relevant<G>(problem: &SolverProblem<'_, G>) -> bool {
    matches!(problem.goal.term(), And(..))
        && problem.premises.iter().any(|p| {
            let (arity, steps, out) = conclusion(p.fact.term());
            arity > 0
                && arity < steps
                && matches!(out,Eq(Prop,a,b)
            if matches!((a.as_ref(),b.as_ref()),(Eq(Set,..),Eq(Set,..))|(App(..),And(..))))
        })
}

impl<G: Clone + Ord> Local<'_, G> {
    pub(super) fn compare_outputs(
        &mut self,
        goal: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
        depth: usize,
    ) -> Option<BuiltProof<G>> {
        if depth == 0 || !budget.consume_work(1) {
            return None;
        }
        if let And(a, b) = goal {
            let l = self.compare_outputs(a, budget, rec, depth - 1)?;
            let r = self.compare_outputs(b, budget, rec, depth - 1)?;
            return rec.prove_and_intro(l, r).ok();
        }
        if matches!(goal, App(..)) {
            return self.expand_conjunctive_predicate(goal, budget, rec);
        }
        let Eq(Set, x, y) = goal else {
            return None;
        };
        if let Some(pf) = self.guard(goal, budget, rec, 4) {
            return Some(pf);
        }
        for (i, p) in rec.premises().iter().enumerate().take(MAX_RULES) {
            let (n, steps, out) = conclusion(p.fact.term());
            let Eq(Prop, l, r) = out else {
                continue;
            };
            if steps > 2 * MAX_DEPTH || n > MAX_DEPTH {
                continue;
            }
            for (side, other, rev) in [(l, r, true), (r, l, false)] {
                if !budget.consume_work(1) {
                    return None;
                }
                let mut slots = vec![None; n];
                if !self.matches(side, goal, &mut slots, MAX_DEPTH) {
                    continue;
                }
                let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                    continue;
                };
                let need = instantiate_many(other, &args);
                let Some(proof) = self.guard(&need, budget, rec, 6) else {
                    continue;
                };
                let source = rec.use_premise_in(self.ctx, i).ok()?;
                let Some(eq) = backchain::apply_with(
                    self.ctx,
                    source,
                    steps,
                    args.into_iter(),
                    rec,
                    |g, r| self.guard(g, budget, r, 6),
                ) else {
                    continue;
                };
                let eq = if rev {
                    rec.prove_symm_in(self.ctx, eq).ok()?
                } else {
                    eq
                };
                let step = rec.prove_eq_mp(eq, proof).ok()?;
                let Eq(Set, a, b) = step.statement().term() else {
                    continue;
                };
                let start = self.congruence(x, a, rec)?;
                let end = self.congruence(b, y, rec)?;
                let middle = rec.prove_trans_in(self.ctx, start, step).ok()?;
                return rec.prove_trans_in(self.ctx, middle, end).ok();
            }
        }
        None
    }

    /// A guarded equivalence can define a predicate by a conjunction.
    /// Bind hidden parameters via the defining equations that will later
    /// be checked. Prove the entire expansion, including pointwise clauses.
    fn expand_conjunctive_predicate(
        &mut self,
        goal: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        if let Some(pf) = self.known(goal, rec) {
            return Some(pf);
        }
        for (i, p) in rec.premises().iter().take(MAX_RULES).enumerate() {
            let (n, steps, t) = conclusion(p.fact.term());
            let Eq(Prop, pattern, other) = t else {
                continue;
            };
            if n >= steps
                || n > MAX_DEPTH
                || steps > 2 * MAX_DEPTH
                || !matches!(other.as_ref(), And(..))
                || pattern.application_spine().0 != goal.application_spine().0
            {
                continue;
            }
            if !budget.consume_work(steps) {
                return None;
            }
            let mut slots = vec![None; n];
            if !match_pattern(pattern, goal, n, 0, &mut slots) {
                continue;
            }
            self.bind_from_equalities(p.fact.term(), &mut slots, budget)?;
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            let mut trial = rec.clone();
            let law = trial.use_premise_in(self.ctx, i).ok()?;
            let attempt = || {
                let eq = backchain::apply_with(
                    self.ctx,
                    law,
                    steps,
                    args.into_iter(),
                    &mut trial,
                    |g, r| self.guard(g, budget, r, 6),
                )?;
                let Eq(Prop, _, need) = eq.statement().term() else {
                    return None;
                };
                let proof = build(self.ctx, need, budget, &mut trial, MAX_DEPTH)?;
                let reverse = trial.prove_symm_in(self.ctx, eq).ok()?;
                trial.prove_eq_mp(reverse, proof).ok()
            };
            if let Some(pf) = attempt() {
                *rec = trial;
                return Some(pf);
            }
            self.discard_cache();
        }
        None
    }
}
