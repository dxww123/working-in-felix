//! Conditional equations may introduce names for the operands of a
//! constructor. A local definition of the right hand side can determine
//! those names both in the result and in a guard. Verify each guard after
//! matching, allowing one further, fully determined equation per guard.
use super::*;
use CoreType::Set;
use Term::{And, App, Eq, Forall, Imp};

pub(in super::super) fn relevant<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> bool {
    let And(a, b) = p.goal.term() else {
        return false;
    };
    if ![a, b]
        .iter()
        .all(|t| matches!(t.as_ref(),Eq(Set,l,_) if matches!(l.as_ref(),App(..))))
    {
        return false;
    }
    p.premises.iter().take(MAX_RULES).any(|rule| {
        let (n, steps, end) = conclusion(rule.fact.term());
        n > 0
            && steps > n
            && matches!(end,Eq(Set,x,y) if matches!((x.as_ref(),y.as_ref()),(App(..),App(..))))
    })
}

pub(in super::super) fn derive<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let And(a, b) = p.goal.term() else {
        return None;
    };
    let mut local = Local::new(p.ctx, budget)?;
    let first = local.by_definition(a, budget, rec)?;
    let second = local.by_definition(b, budget, rec)?;
    rec.prove_and_intro(first, second).ok()
}

impl<G: Clone + Ord> Local<'_, G> {
    fn by_definition(
        &mut self,
        t: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let Eq(Set, x, y) = t else {
            return None;
        };
        if let Some(pf) = self.known(t, rec) {
            return Some(pf);
        }
        for (value, _, rev) in self.equations.get(y)?.clone() {
            if !matches!(value, App(..)) {
                continue;
            }
            let def = if rev {
                Eq(Set, value.clone().into(), y.clone())
            } else {
                Eq(Set, y.clone(), value.clone().into())
            };
            for (i, premise) in rec.premises().iter().take(MAX_RULES).enumerate() {
                let term = premise.fact.term();
                let (n, steps, out) = conclusion(term);
                let Eq(Set, l, r) = out else {
                    continue;
                };
                if n == 0
                    || n > MAX_DEPTH
                    || steps > 2 * MAX_DEPTH
                    || steps == n
                    || !matches!(r.as_ref(), App(..))
                {
                    continue;
                }
                if !budget.consume_work(1) {
                    return None;
                }
                let mut slots = vec![None; n];
                if !match_pattern(l, x, n, 0, &mut slots)
                    || !match_pattern(r, &value, n, 0, &mut slots)
                {
                    continue;
                }
                let mut body = term;
                while let Forall(_, b) = body {
                    body = b;
                }
                while let Imp(g, b) = body {
                    body = b;
                    if !matches!(g.as_ref(), Eq(Set, ..)) {
                        continue;
                    }
                    if !budget.consume_work(1) {
                        return None;
                    }
                    let mut test = slots.clone();
                    if match_pattern(g, &def, n, 0, &mut test) {
                        slots = test;
                        break;
                    }
                }
                let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                    continue;
                };
                let mut trial = rec.clone();
                let rule = trial.use_premise_in(self.ctx, i).ok()?;
                let Some(pf) = backchain::apply_with(
                    self.ctx,
                    rule,
                    steps,
                    args.into_iter(),
                    &mut trial,
                    |g, r| {
                        self.known(g, r)
                            .or_else(|| self.resolve_equality(g, budget, r))
                    },
                ) else {
                    self.discard_cache();
                    continue;
                };
                let close = self.congruence(&value, y, &mut trial)?;
                let proof = trial.prove_trans_in(self.ctx, pf, close).ok()?;
                *rec = trial;
                return Some(proof);
            }
        }
        None
    }

    fn resolve_equality(
        &mut self,
        t: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let Eq(Set, a, b) = t else {
            return None;
        };
        for (i, premise) in rec.premises().iter().take(MAX_RULES).enumerate() {
            let (n, steps, out) = conclusion(premise.fact.term());
            let Eq(Set, l, r) = out else {
                continue;
            };
            if n > MAX_DEPTH || steps > 2 * MAX_DEPTH {
                continue;
            }
            for (x, y, rev) in [(a, b, false), (b, a, true)] {
                if !budget.consume_work(1) {
                    return None;
                }
                let mut slots = vec![None; n];
                if !self.matches(r, y, &mut slots, MAX_DEPTH)
                    || !self.matches(l, x, &mut slots, MAX_DEPTH)
                {
                    continue;
                }
                let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                    continue;
                };
                let mut trial = rec.clone();
                let rule = trial.use_premise_in(self.ctx, i).ok()?;
                let Some(pf) = backchain::apply_with(
                    self.ctx,
                    rule,
                    steps,
                    args.into_iter(),
                    &mut trial,
                    |g, r| self.guard(g, budget, r, 2),
                ) else {
                    self.discard_cache();
                    continue;
                };
                let Eq(Set, left, right) = pf.statement().term() else {
                    return None;
                };
                if !self.compatible(x, left, MAX_DEPTH) || !self.compatible(right, y, MAX_DEPTH) {
                    self.discard_cache();
                    continue;
                }
                let before = self.congruence(x, left, &mut trial)?;
                let after = self.congruence(right, y, &mut trial)?;
                let first = trial.prove_trans_in(self.ctx, before, pf).ok()?;
                let mut result = trial.prove_trans_in(self.ctx, first, after).ok()?;
                if rev {
                    result = trial.prove_symm_in(self.ctx, result).ok()?;
                }
                *rec = trial;
                return Some(result);
            }
        }
        None
    }
}
