//! If the residual source or target is one side of a local
//! equivalence, transport its other side under the remaining binders.
use super::*;

pub(super) fn route<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    target: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    let source = ctx.hypotheses().first()?.term();
    for (i, h) in ctx.hypotheses().iter().enumerate() {
        let (n, steps, out) = conclusion(h.term());
        let Eq(Prop, a, b) = out else {
            continue;
        };
        if n > MAX_DEPTH
            || steps > MAX_DEPTH * 2
            || !matches!(
                (a.as_ref(), b.as_ref()),
                (Exists(..), Exists(..)) | (Forall(..), Forall(..))
            )
        {
            continue;
        }
        for (known, other, rev) in [(a, b, false), (b, a, true)] {
            for (side, back) in [(source, false), (target, true)] {
                if !budget.consume_work(1) {
                    return None;
                }
                let mut slots = vec![None; n];
                if !match_pattern(known, side, n, 0, &mut slots) {
                    continue;
                }
                let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                    continue;
                };
                let mid = instantiate_many(other, &args);
                if &mid == source || &mid == target {
                    continue;
                }
                let mut trial = rec.clone();
                let rule = trial.use_hypothesis_in(ctx, i).ok()?;
                let Some(eq) = backchain::apply_with(
                    ctx,
                    rule,
                    steps,
                    args.into_iter(),
                    &mut trial,
                    |g, r| local_input(ctx, g, budget, r),
                ) else {
                    continue;
                };
                let eq = if rev != back {
                    trial.prove_symm_in(ctx, eq).ok()?
                } else {
                    eq
                };
                let proof = if back {
                    let Some(prior) = descend(ctx, &mid, budget, &mut trial, depth - 1) else {
                        continue;
                    };
                    trial.prove_eq_mp(eq, prior).ok()?
                } else {
                    let fact = trial.use_hypothesis_in(ctx, 0).ok()?;
                    let first = trial.prove_eq_mp(eq, fact).ok()?;
                    let hyp = first.statement().clone();
                    let sub = ctx.extend_hypothesis(hyp.clone());
                    let Some(last) = descend(&sub, target, budget, &mut trial, depth - 1) else {
                        continue;
                    };
                    let implication = trial.prove_imp_intro(hyp, last).ok()?;
                    trial.prove_imp_elim(implication, first).ok()?
                };
                *rec = trial;
                return Some(proof);
            }
        }
    }
    None
}
