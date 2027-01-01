//! A definition may require several dependent guarded inputs before
//! yielding existential outputs. Choose inputs only from existing proofs,
//! carrying earlier substitutions through the remaining guard pattern.
use super::*;
use CanonicalTerm::{Exists, Forall, Imp};

pub(super) fn select<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    source: BuiltProof<G>,
    goal: &CanonicalTerm<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !budget.consume_work(1) {
        return None;
    }
    if matches!(source.statement().term(), Exists(..)) {
        return backchain::quantified::regroup(ctx, source, goal, budget, rec, 16);
    }
    let Forall(CoreType::Set, b) = source.statement().term() else {
        return None;
    };
    let Imp(guard, _) = b.as_ref() else {
        return None;
    };
    let mut seen = BTreeSet::new();
    for (i, h) in ctx.hypotheses().iter().enumerate().skip(1) {
        let Some(facts) = backchain::quantified::conjuncts(h.term()) else {
            continue;
        };
        for t in facts {
            if std::mem::discriminant(guard.as_ref()) != std::mem::discriminant(t) {
                continue;
            }
            if !budget.consume_work(1) {
                return None;
            }
            let mut slot = [None];
            if !match_pattern(guard, t, 1, 0, &mut slot) {
                continue;
            }
            let Some(arg) = slot[0].take() else {
                continue;
            };
            if !seen.insert(arg.clone()) {
                continue;
            }
            let mut trial = rec.clone();
            let full = trial.use_hypothesis_in(ctx, i).ok()?;
            let fact = if h.term() == t {
                full
            } else {
                backchain::project(ctx, full, t, &mut trial)?
            };
            let instance = trial
                .prove_forall_elim(source.clone(), ctx.scoped_term(&arg).ok()?)
                .ok()?;
            let rest = trial.prove_imp_elim(instance, fact).ok()?;
            if let Some(pf) = select(ctx, rest, goal, budget, &mut trial, depth - 1) {
                *rec = trial;
                return Some(pf);
            }
        }
    }
    None
}
