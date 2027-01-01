use super::*;
use CanonicalTerm as Term;

/// A parameter such as a carrier can be fixed by an equality guard even
/// when it is absent from both sides of the equation. Recover bindings from
/// local equations. The caller still proves the instantiated guards.
pub(super) fn complete<'a, G: Clone + Ord + 'a>(
    slots: &mut [Option<Term<G>>],
    guards: impl IntoIterator<Item = &'a Term<G>>,
    facts: impl Iterator<Item = &'a Term<G>> + Clone,
    budget: &mut BudgetTracker,
) {
    if slots.iter().all(Option::is_some) {
        return;
    }
    for guard in guards {
        if !matches!(guard, Term::Eq(CoreType::Set, ..)) {
            continue;
        }
        for fact in facts.clone() {
            if !matches!(fact, Term::Eq(CoreType::Set, ..)) {
                continue;
            }
            if !budget.consume_work(1) {
                return;
            }
            let mut attempt = slots.to_vec();
            if match_pattern(guard, fact, slots.len(), 0, &mut attempt)
                && attempt.iter().all(Option::is_some)
            {
                slots.clone_from_slice(&attempt);
                return;
            }
        }
    }
}

/// Specialize a guarded equation in either orientation. With an unspecified
/// right hand side only constant-valued reductions are considered.
pub(super) fn step<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    rec: &mut ProofReconstructor<'_, G>,
    budget: &mut BudgetTracker,
    l: &Term<G>,
    r: Option<&Term<G>>,
) -> Option<BuiltProof<G>> {
    step_with(ctx, rec, budget, l, r, |_, _, _| None)
}

pub(in crate::engines::prop_inst) fn step_with<'a, G: Clone + Ord>(
    ctx: &ProofContext<G>,
    rec: &mut ProofReconstructor<'a, G>,
    budget: &mut BudgetTracker,
    l: &Term<G>,
    r: Option<&Term<G>>,
    mut fallback: impl FnMut(
        &Term<G>,
        &mut BudgetTracker,
        &mut ProofReconstructor<'a, G>,
    ) -> Option<BuiltProof<G>>,
) -> Option<BuiltProof<G>> {
    if !budget.consume_work(1) {
        return None;
    }
    for (ix, p) in rec.premises().iter().enumerate() {
        let (mut arity, mut steps) = (0, 0);
        let mut t = p.fact.term();
        let mut guards = Vec::new();
        while let Term::Forall(_, b) | Term::Imp(_, b) = t {
            match t {
                Term::Forall(..) => guards.clear(),
                Term::Imp(a, _) => guards.push(a.as_ref()),
                _ => unreachable!(),
            }
            arity += usize::from(matches!(t, Term::Forall(..)));
            t = b;
            steps += 1;
        }
        let Term::Eq(CoreType::Set, a, b) = t else {
            continue;
        };
        for (left, right, rev) in [(a, b, false), (b, a, true)] {
            let mut slots = vec![None; arity];
            if !match_pattern(left, l, arity, 0, &mut slots)
                || !match r {
                    Some(r) => match_pattern(right, r, arity, 0, &mut slots),
                    None => matches!(right.as_ref(), Term::Global(_) | Term::Intrinsic(_)),
                }
            {
                continue;
            }
            complete(
                &mut slots,
                guards.iter().copied(),
                ctx.hypotheses().iter().map(|h| h.term()),
                budget,
            );
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            let mut trial = rec.clone();
            let source = trial.use_premise_in(ctx, ix).ok()?;
            let Some(mut proof) = backchain::apply_with(
                ctx,
                source,
                steps,
                args.into_iter(),
                &mut trial,
                |guard, r| {
                    let mark = r.import_mark();
                    backchain::prove(ctx, guard, budget, r, 8).or_else(|| {
                        r.rollback_imports(mark);
                        fallback(guard, budget, r)
                    })
                },
            ) else {
                continue;
            };
            if rev {
                proof = trial.prove_symm_in(ctx, proof).ok()?;
            }
            *rec = trial;
            return Some(proof);
        }
    }
    None
}
