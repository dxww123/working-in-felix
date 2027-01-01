//! Instantiate the supplied constructor rules for higher-order values
//! named in the equality goal. Re-express each fact using its local name
//! and discharge every derived assumption after using the contract.
use super::*;
use crate::engines::patterns::substitution::{build_leibniz_pred, replace_subterm};

pub(in super::super) fn prove_named<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let Term::Eq(CoreType::Set, x, y) = goal else {
        return None;
    };
    if !matches!((x.as_ref(), y.as_ref()), (Term::Bound(_), Term::Bound(_))) {
        return None;
    }
    let mut derived = Vec::new();
    for (i, h) in ctx.hypotheses().iter().enumerate() {
        let Term::Eq(CoreType::Set, name, rhs) = h.term() else {
            continue;
        };
        if (name != x && name != y)
            || !rhs
                .application_spine()
                .1
                .iter()
                .any(|a| matches!(a, Term::Lam(..)))
        {
            continue;
        }
        if !budget.consume_work(1) {
            return None;
        }
        for (j, p) in rec.premises().iter().enumerate().take(MAX_RULES) {
            let (n, steps, t) = conclusion(p.fact.term());
            if n == 0 || n > MAX_DEPTH || steps != n {
                continue;
            }
            let subject = match t {
                Term::Eq(CoreType::Set, l, _) => l.as_ref(),
                Term::App(..) => t,
                _ => continue,
            };
            for pattern in subject.application_spine().1 {
                if !matches!(pattern, Term::App(..))
                    || pattern.application_spine().0 != rhs.application_spine().0
                {
                    continue;
                }
                if !budget.consume_work(1) {
                    return None;
                }
                let mut slots = vec![None; n];
                if !match_pattern(pattern, rhs, n, 0, &mut slots) {
                    continue;
                }
                let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                    continue;
                };
                let source = rec.use_premise_in(ctx, j).ok()?;
                let pf = backchain::apply_with(ctx, source, n, args.into_iter(), rec, |_, _| None)?;
                let (target, changed) = replace_subterm(pf.statement().term(), rhs, name, 0);
                if !changed {
                    continue;
                }
                let pred = build_leibniz_pred(pf.statement().term(), rhs)?;
                let local = rec.use_hypothesis_in(ctx, i).ok()?;
                let reverse = rec.prove_symm_in(ctx, local).ok()?;
                let named = rec
                    .prove_subst_eq_in(ctx, pf, reverse, &pred, &target)
                    .ok()?;
                derived.push(named);
                break;
            }
        }
    }
    let mut combined = None;
    for fact in derived {
        let enriched = consequence(ctx, &fact, budget, rec).unwrap_or(fact);
        combined = Some(if let Some(prev) = combined {
            rec.prove_and_intro(prev, enriched).ok()?
        } else {
            enriched
        });
    }
    let facts = combined?;
    let hyp = facts.statement().clone();
    let child = ctx.extend_hypothesis(hyp.clone());
    let proof = prove(&child, goal, budget, rec, MAX_DEPTH)?;
    let arrow = rec.prove_imp_intro(hyp, proof).ok()?;
    rec.prove_imp_elim(arrow, facts).ok()
}

/// A constructor's typing fact may imply a conjunction of requirements.
fn consequence<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    fact: &BuiltProof<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    if !matches!(fact.statement().term(), Term::App(..)) {
        return None;
    }
    for (i, p) in rec.premises().iter().enumerate().take(MAX_RULES) {
        let (n, steps, t) = conclusion(p.fact.term());
        if n > MAX_DEPTH || steps != n + 1 || !matches!(t, Term::And(..)) {
            continue;
        }
        let (_, body) = strip_foralls(p.fact.term());
        let Term::Imp(guard, _) = body else {
            continue;
        };
        if !budget.consume_work(1) {
            return None;
        }
        let mut slots = vec![None; n];
        if !match_pattern(guard, fact.statement().term(), n, 0, &mut slots) {
            continue;
        }
        let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        let source = rec.use_premise_in(ctx, i).ok()?;
        return backchain::apply_with(ctx, source, steps, args.into_iter(), rec, |_, _| {
            Some(fact.clone())
        });
    }
    None
}
