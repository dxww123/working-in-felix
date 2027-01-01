//! Some higher-order operators are defined only when a supplied predicate
//! holds pointwise. On an impossible input the pointwise condition still
//! needs a proof. Derive contradiction from its actual characteristic law.
//! A conjunction of field equations may discharge the final reduction.
use super::*;
use CoreType::{Prop, Set};
use T::{And, App, Eq, Falsum, Forall, Imp};

#[cfg(test)]
mod tests;

pub(super) fn guard<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &T<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    if !matches!(goal, App(..) | Forall(..)) || rec.premises().len() > 32 {
        return None;
    }
    if matches!(goal, App(..))
        && !term_has_ho_syntactic(goal)
        && !rec.premises().iter().any(|p| {
            matches!(
                Law::parse(0, p.fact.term()),
                Some(Law {
                    output: And(..),
                    ..
                })
            )
        })
    {
        return None;
    }
    direct(ctx, goal, budget, rec, 8)
}
pub(super) fn projected<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &T<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    if rec.premises().len() > 32
        || !rec.premises().iter().any(|p| {
            matches!(
                Law::parse(0, p.fact.term()),
                Some(Law {
                    output: And(..),
                    ..
                })
            )
        })
    {
        return None;
    }
    specialize(ctx, goal, budget, rec, 4, true)
}

fn direct<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &T<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !budget.consume_work(1) {
        return None;
    }
    if let Some(i) = ctx.hypotheses().iter().position(|h| h.term() == goal) {
        return rec.use_hypothesis_in(ctx, i).ok();
    }
    if let Forall(Set, b) = goal {
        if let Imp(a, out) = b.as_ref() {
            let scope = ctx.extend_binder(Set);
            let input = scope.scoped_term(a).ok()?;
            let child = scope.extend_hypothesis(input.clone());
            let impossible = Eq(Prop, a.clone(), Falsum.into());
            // Only unconditional equivalences qualify here.
            if let Some(eq) = specialize(&child, &impossible, budget, rec, 1, false) {
                let h = rec.use_hypothesis_in(&child, 0).ok()?;
                let absurd = rec.prove_eq_mp(eq, h).ok()?;
                let fact = rec
                    .prove_ex_falso(absurd, &child.scoped_term(out).ok()?)
                    .ok()?;
                let arrow = rec.prove_imp_intro(input, fact).ok()?;
                return rec.prove_forall_intro_in(ctx, Set, arrow).ok();
            }
        }
    }
    specialize(ctx, goal, budget, rec, depth, false)
}

fn specialize<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &T<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
    conjunction_only: bool,
) -> Option<BuiltProof<G>> {
    for (i, p) in rec.premises().iter().enumerate() {
        let mut term = p.fact.term();
        let mut arity = 0;
        for steps in 0..MAX_STRIP_DEPTH {
            let parts = if matches!(term, And(..)) {
                backchain::conjuncts(term).unwrap_or_default()
            } else if !conjunction_only {
                vec![term]
            } else {
                Vec::new()
            };
            for part in parts {
                if std::mem::discriminant(part) != std::mem::discriminant(goal) {
                    continue;
                }
                if matches!(part, App(..))
                    && part.application_spine().0 != goal.application_spine().0
                {
                    continue;
                }
                if !budget.consume_work(1) {
                    return None;
                }
                let mut slots = vec![None; arity];
                if !match_pattern(part, goal, arity, 0, &mut slots) {
                    continue;
                }
                let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                    continue;
                };
                let mut trial = rec.clone();
                let rule = trial.use_premise_in(ctx, i).ok()?;
                let Some(mut pf) = backchain::apply_with(
                    ctx,
                    rule,
                    steps,
                    args.into_iter(),
                    &mut trial,
                    |g, r| direct(ctx, g, budget, r, depth - 1),
                ) else {
                    continue;
                };
                if pf.statement().term() != goal {
                    let Some(projected) = backchain::project(ctx, pf, goal, &mut trial) else {
                        continue;
                    };
                    pf = projected;
                }
                *rec = trial;
                return Some(pf);
            }
            match term {
                Forall(_, b) => {
                    arity += 1;
                    term = b;
                }
                Imp(_, b) => term = b,
                _ => break,
            }
        }
    }
    None
}
