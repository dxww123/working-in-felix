//! Instantiate a guarded conclusion using a local name for one of its
//! compound arguments. Determine parameters from the result before
//! joining the remaining guards. Equalities are proved in both phases.
use super::*;
use crate::engines::patterns::substitution::{build_leibniz_pred, replace_subterm};

pub(in super::super) fn relevant<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> bool {
    let goal = p.goal.term();
    if !matches!(goal, App(..)) {
        return false;
    }
    p.premises.iter().take(MAX_RULES).any(|r| {
        let (n, s, t) = conclusion(r.fact.term());
        n > 0
            && s > n
            && s <= MAX_RULES * 2
            && matches!(t, App(..))
            && t.application_spine().0 == goal.application_spine().0
            && t.application_spine().1.iter().any(|x| matches!(x, App(..)))
            && goal
                .application_spine()
                .1
                .iter()
                .any(|x| matches!(x, Bound(_)))
    })
}
pub(in super::super) fn derive<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let ctx = p.ctx;
    let goal = p.goal.term();
    let db = Local::projected(ctx, budget)?;
    for (i, rule) in p.premises.iter().take(MAX_RULES).enumerate() {
        let (types, mut out) = strip_foralls(rule.fact.term());
        if types.len() > MAX_RULES || types.iter().any(|t| t != &Set) {
            continue;
        }
        let mut guards = Vec::new();
        while let Imp(g, b) = out {
            guards.push(g.as_ref());
            if guards.len() > 2 * MAX_RULES {
                return None;
            }
            out = b;
        }
        if !matches!(out, App(..)) || out.application_spine().0 != goal.application_spine().0 {
            continue;
        }
        let pairs = out
            .application_spine()
            .1
            .into_iter()
            .zip(goal.application_spine().1);
        for (pattern, name) in pairs {
            if !matches!((pattern, name), (App(..), Bound(_))) {
                continue;
            }
            for (h, hyp) in ctx.hypotheses().iter().enumerate() {
                let Eq(Set, x, value) = hyp.term() else {
                    continue;
                };
                if x.as_ref() != name || !matches!(value.as_ref(), App(..)) {
                    continue;
                }
                if !budget.consume_work(1) {
                    return None;
                }
                let expanded = replace_subterm(goal, name, value, 0).0;
                let mut slots = vec![None; types.len()];
                if !db.matches(out, &expanded, &mut slots, MAX_DEPTH) {
                    continue;
                }
                // A guard that names a result gives constraints on its arguments.
                for guard in &guards {
                    let Eq(Set, k, v) = guard else {
                        continue;
                    };
                    let Bound(j) = k.as_ref() else {
                        continue;
                    };
                    let Some(fixed) = slots.get(types.len().checked_sub(j + 1)?)?.clone() else {
                        continue;
                    };
                    if !budget.consume_work(1) {
                        return None;
                    }
                    let mut next = slots.clone();
                    if db.matches(v, &fixed, &mut next, MAX_DEPTH) {
                        slots = next;
                    }
                }
                let Some(opts) = inputs::candidates(&db, &guards, slots, budget) else {
                    continue;
                };
                for row in opts {
                    let Some(xs) = row.into_iter().collect::<Option<Vec<_>>>() else {
                        continue;
                    };
                    let steps = types.len() + guards.len();
                    if !budget.consume_work(steps) {
                        return None;
                    }
                    let mut trial = rec.clone();
                    let rule = trial.use_premise_in(ctx, i).ok()?;
                    let mut local = Local::projected(ctx, budget)?;
                    let Some(mut pf) = backchain::apply_with(
                        ctx,
                        rule,
                        steps,
                        xs.into_iter(),
                        &mut trial,
                        |g, r| {
                            local.guard(g, budget, r, 5).or_else(|| {
                                if matches!(g, Forall(..)) {
                                    known_instance(ctx, g, budget, r)
                                } else {
                                    None
                                }
                            })
                        },
                    ) else {
                        continue;
                    };
                    if pf.statement().term() != &expanded {
                        if !local.compatible(pf.statement().term(), &expanded, MAX_DEPTH) {
                            continue;
                        }
                        let eq = local.congruence(pf.statement().term(), &expanded, &mut trial)?;
                        pf = trial.prove_eq_mp(eq, pf).ok()?;
                    }
                    let eq = trial.use_hypothesis_in(ctx, h).ok()?;
                    let eq = trial.prove_symm_in(ctx, eq).ok()?;
                    let pred = build_leibniz_pred(goal, name)?;
                    let result = trial.prove_subst_eq_in(ctx, pf, eq, &pred, goal).ok()?;
                    *rec = trial;
                    return Some(result);
                }
            }
        }
    }
    None
}
