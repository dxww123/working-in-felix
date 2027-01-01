//! Transport equality across two instances of the same projected law.
//! Either side of the projection is an admissible matching pattern, but
//! the intermediate equality must be justified in the local context.
use super::*;
use CoreType::Set;
use Term::{App, Eq};

impl<G: Clone + Ord> Local<'_, G> {
    pub(super) fn compare_instances(
        &mut self,
        x: &Term<G>,
        y: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        if !matches!((x, y), (App(..), App(..)))
            || x.application_spine().0 != y.application_spine().0
        {
            return None;
        }
        let ctx = self.ctx;
        for (i, p) in rec.premises().iter().enumerate().take(MAX_RULES) {
            if !outputs::relevant(p.fact.term()) {
                continue;
            }
            let (_, _, out) = conclusion(p.fact.term());
            let Some(parts) = backchain::quantified::conjuncts(out) else {
                continue;
            };
            for part in parts {
                let Eq(Set, l, r) = part else {
                    continue;
                };
                for (pattern, rev) in [(r, true), (l, false)] {
                    if pattern.application_spine().0 != x.application_spine().0 {
                        continue;
                    }
                    let mut trial = rec.clone();
                    let mut apply = |t: &Term<G>| {
                        if !budget.consume_work(1) {
                            return None;
                        }
                        let rule = p.fact.term();
                        let (n, steps, _) = conclusion(rule);
                        let mut slots = vec![None; n];
                        if !match_pattern(pattern, t, n, 0, &mut slots) {
                            return None;
                        }
                        if slots.iter().any(Option::is_none) {
                            self.bind_from_equalities(rule, &mut slots, budget)?;
                        }
                        if slots.iter().any(Option::is_none) {
                            self.bind_from_atoms(rule, &mut slots, budget)?;
                        }
                        let args = slots.into_iter().collect::<Option<Vec<_>>>()?;
                        let selected = instantiate_many(part, &args);
                        let source = trial.use_premise_in(ctx, i).ok()?;
                        let both = backchain::apply_with(
                            ctx,
                            source,
                            steps,
                            args.into_iter(),
                            &mut trial,
                            |g, r| self.guard(g, budget, r, 6),
                        )?;
                        let eq = backchain::project(ctx, both, &selected, &mut trial)?;
                        if rev {
                            trial.prove_symm_in(ctx, eq).ok()
                        } else {
                            Some(eq)
                        }
                    };
                    let Some((a, b)) = apply(x).zip(apply(y)) else {
                        self.discard_cache();
                        continue;
                    };
                    let (Eq(_, _, u), Eq(_, _, v)) = (a.statement().term(), b.statement().term())
                    else {
                        return None;
                    };
                    let need = Eq(Set, u.clone(), v.clone());
                    let Some(bridge) = self.guard(&need, budget, &mut trial, 4) else {
                        self.discard_cache();
                        continue;
                    };
                    let first = trial.prove_trans_in(ctx, a, bridge).ok()?;
                    let back = trial.prove_symm_in(ctx, b).ok()?;
                    let result = trial.prove_trans_in(ctx, first, back).ok()?;
                    *rec = trial;
                    return Some(result);
                }
            }
        }
        None
    }
}
