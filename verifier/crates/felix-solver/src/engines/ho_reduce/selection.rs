//! Trigger a choice law on a predicate appearing in the goal. A law is always
//! specialized from an existing premise. Recognizing a selector never creates
//! an axiom or changes the proof context.

use std::collections::BTreeSet;

use felix_core::CoreType;

use super::{
    beta_norm_checked, hyp_ref, materialize_fact, triggers::match_metered, unshift_canonical,
    BudgetTracker, BuiltProof, CanonicalTerm, FactRef, ProofContext, ProofReconstructor,
    ScopedCheckedCore,
};
mod guarded;

pub(super) struct SelectorLaw<'a, G> {
    pub(super) pred_ty: &'a CoreType,
    pub(super) elem_ty: &'a CoreType,
    pub(super) op: CanonicalTerm<G>,
}

/// Recognize ∀P x. P x → P (s P), retaining the unshifted selector and domain types so
/// this also works under ambient binders and for user-defined choice operators.
fn selector<G: Clone>(law: &CanonicalTerm<G>) -> Option<SelectorLaw<'_, G>> {
    use CanonicalTerm::*;
    let Forall(pred_ty, body) = law else {
        return None;
    };
    let Forall(elem_ty, body) = body.as_ref() else {
        return None;
    };
    let Imp(guard, result) = body.as_ref() else {
        return None;
    };
    let App(p, x) = guard.as_ref() else {
        return None;
    };
    let App(q, choice) = result.as_ref() else {
        return None;
    };
    let App(s, r) = choice.as_ref() else {
        return None;
    };
    if matches!(
        (p.as_ref(), x.as_ref(), q.as_ref(), r.as_ref()),
        (Bound(1), Bound(0), Bound(1), Bound(1))
    ) {
        let op = unshift_canonical(s, 2, 0)?;
        Some(SelectorLaw {
            pred_ty,
            elem_ty,
            op,
        })
    } else {
        None
    }
}

#[cfg(test)]
pub(super) fn try_prove<'a, G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &ScopedCheckedCore<G>,
    premises: &[CanonicalTerm<G>],
    rec: &ProofReconstructor<'a, G>,
    budget: &mut BudgetTracker,
) -> Option<(BuiltProof<G>, ProofReconstructor<'a, G>)> {
    try_prove_filtered(ctx, goal, premises, &BTreeSet::new(), rec, budget)
}

pub(super) fn try_prove_filtered<'a, G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &ScopedCheckedCore<G>,
    premises: &[CanonicalTerm<G>],
    shadowed: &BTreeSet<usize>,
    rec: &ProofReconstructor<'a, G>,
    budget: &mut BudgetTracker,
) -> Option<(BuiltProof<G>, ProofReconstructor<'a, G>)> {
    if rec.rejection().is_some() {
        return None;
    }
    try_direct(ctx, goal, premises, shadowed, rec, budget).or_else(|| {
        if rec.rejection().is_some() {
            return None;
        }
        guarded::try_prove_filtered(ctx, goal, premises, shadowed, rec, budget)
    })
}

fn try_direct<'a, G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &ScopedCheckedCore<G>,
    premises: &[CanonicalTerm<G>],
    shadowed: &BTreeSet<usize>,
    rec: &ProofReconstructor<'a, G>,
    budget: &mut BudgetTracker,
) -> Option<(BuiltProof<G>, ProofReconstructor<'a, G>)> {
    use CanonicalTerm::*;
    let App(outer_pred, choice) = goal.term() else {
        return None;
    };
    let App(op, pred) = choice.as_ref() else {
        return None;
    };
    let mut credit = 0usize;
    let mut pred_sc: Option<ScopedCheckedCore<G>> = None;
    let mut found_law: Option<(usize, &CoreType)> = None;
    for (ix, law) in premises.iter().enumerate() {
        if !budget.prepay(1, &mut credit) {
            return None;
        }
        if shadowed.contains(&ix) {
            continue;
        }
        let Some(sl) = selector(law) else {
            continue;
        };
        if sl.op != *op.as_ref() {
            continue;
        }
        let sc = match &pred_sc {
            Some(sc) => sc,
            None => {
                pred_sc = Some(ctx.scoped_term(pred).ok()?);
                pred_sc.as_ref()?
            }
        };
        if sl.pred_ty == sc.core_type() {
            found_law = Some((ix, sl.elem_ty));
            break;
        }
    }
    let (law, elem_ty) = found_law?;
    let pred_sc = pred_sc?;
    if !budget.consume_work(1) {
        return None;
    }
    // The selection law proves `pred (op pred)`, never `Q (op pred)` for an unrelated `Q`.
    // Verify βη-equivalence of `outer_pred` and `pred` up front (without eagerly normalizing
    // `App(outer_pred, choice)`, which can hit arg-size limits on large lambdas when
    // `outer_pred == pred` already matches syntactically).
    if outer_pred.as_ref() != pred.as_ref()
        && beta_norm_checked(outer_pred, budget)? != beta_norm_checked(pred, budget)?
    {
        return None;
    }
    let expected_conclusion = CanonicalTerm::app(pred.as_ref().clone(), choice.as_ref().clone());
    // Match P ?x in normal form, so P may be an unapplied lambda or an
    // eta-contracted partial application. Ambient bound variables stay rigid.
    let pattern = beta_norm_checked(
        &CanonicalTerm::app(felix_core::shift_canonical(1, 0, pred), Bound(0)),
        budget,
    )?;
    let facts = ctx
        .hypotheses()
        .iter()
        .enumerate()
        .map(|(ix, h)| (hyp_ref(ctx, ix), h.term()))
        .chain(premises.iter().enumerate().filter_map(|(ix, p)| {
            (!shadowed.contains(&ix)).then_some((FactRef::Premise(ix), p))
        }));
    for (src, fact) in facts {
        let mut args = [None];
        if !budget.prepay(1, &mut credit) {
            return None;
        }
        let matched = match_metered(&pattern, fact, 1, 0, 0, &mut args, &mut |cost| {
            budget.prepay(cost.max(1), &mut credit).then_some(())
        })?;
        if !matched {
            continue;
        }
        let [Some(witness)] = args else { continue };
        let Ok(witness_sc) = ctx.scoped_term(&witness) else {
            continue;
        };
        if witness_sc.core_type() != elem_ty {
            continue;
        }
        let mut trial = rec.clone();
        let proof = (|| {
            let law = trial.use_premise_in(ctx, law).ok()?;
            let law = trial.prove_forall_elim(law, pred_sc.clone()).ok()?;
            let law = trial.prove_forall_elim(law, witness_sc).ok()?;
            let Imp(guard, _) = law.statement().term() else {
                return None;
            };
            let guard_sc = ctx.scoped_term(guard).ok()?;
            let pf = materialize_fact(src, ctx, &mut trial).ok()?;
            let pf = if pf.statement().term() == guard_sc.term() {
                pf
            } else {
                if beta_norm_checked(pf.statement().term(), budget)?
                    != beta_norm_checked(guard_sc.term(), budget)?
                {
                    return None;
                }
                trial.prove_convert_in(ctx, pf, &guard_sc).ok()?
            };
            let pf = trial.prove_imp_elim(law, pf).ok()?;
            if pf.statement().term() == goal.term() {
                Some(pf)
            } else if pf.statement().term() == &expected_conclusion {
                // Congruence from verified `outer_pred ≡_βη pred` guarantees convertibility.
                trial.prove_convert_in(ctx, pf, goal).ok()
            } else {
                None
            }
        })();
        if let Some(proof) = proof {
            return Some((proof, trial));
        }
        if trial.rejection().is_some() {
            return None;
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{PremiseSource, SolverPremise};
    use felix_core::{checked_foundation, logical_selection_witness, CoreType, GlobalTyping};
    use felix_kernel::replay_derivation;

    #[test]
    fn selection_requires_both_law_and_witness() {
        use CanonicalTerm::{Global, LogicalSelect};
        use CoreType::{Prop, Set};
        type T = CanonicalTerm<u32>;
        let gt = GlobalTyping::from_lookup(|id| match id {
            0 => Some(CoreType::arrow(Set, Prop)),
            1 => Some(Set),
            _ => None,
        });
        let root = ProofContext::root(checked_foundation().unwrap(), gt);
        let ctx = root.extend_hypothesis(root.scoped_term(&T::app(Global(0), Global(1))).unwrap());
        let goal = ctx
            .scoped_term(&T::app(Global(0), T::app(LogicalSelect(Set), Global(0))))
            .unwrap();
        let law = logical_selection_witness(Set).eliminate_void::<u32>();
        let premises = [SolverPremise {
            name: "choice",
            fact: &law,
            source: PremiseSource::Imported,
        }];
        let terms = [law.term().clone()];
        let rec = ProofReconstructor::new(&ctx, &premises, 0, 12);
        assert!(try_prove(
            &ctx,
            &goal,
            &[],
            &rec,
            &mut BudgetTracker::new(Default::default())
        )
        .is_none());
        assert!(try_prove(
            &root,
            &goal,
            &terms,
            &rec,
            &mut BudgetTracker::new(Default::default())
        )
        .is_none());
        assert!(try_prove(
            &ctx,
            &goal,
            &terms,
            &rec,
            &mut BudgetTracker::new(crate::SolverBudget {
                max_work: 0,
                ..Default::default()
            })
        )
        .is_none());
        let (proof, trial) = try_prove(
            &ctx,
            &goal,
            &terms,
            &rec,
            &mut BudgetTracker::new(Default::default()),
        )
        .unwrap();
        assert_eq!(trial.into_used_premises(), vec![0]);
        let replayed = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &[law],
            ctx.types(),
            ctx.hypotheses(),
            proof.derivation(),
        )
        .unwrap();
        assert_eq!(replayed.term(), goal.term());
    }

    #[test]
    fn selection_mismatched_outer_predicate_or_sort_never_rejects() {
        use CanonicalTerm::{Bound, Global, Lam, LogicalSelect};
        use CoreType::{Prop, Set};
        use std::sync::Arc;
        type T = CanonicalTerm<u32>;
        let set_to_prop = CoreType::arrow(Set, Prop);
        let gt = GlobalTyping::from_lookup(|id| match id {
            0 | 1 => Some(CoreType::arrow(Set, Prop)), // P, Q : Set -> Prop
            2 => Some(Set),                            // witness a : Set
            3 => Some(CoreType::arrow(Prop, Prop)),    // R : Prop -> Prop
            4 => Some(Prop),                           // witness p : Prop
            5 => Some(CoreType::arrow(Set, Set)),      // f : Set -> Set
            _ => None,
        });
        let root = ProofContext::root(checked_foundation().unwrap(), gt);
        let ctx = root
            .extend_hypothesis(root.scoped_term(&T::app(Global(0), Global(2))).unwrap())
            .extend_hypothesis(root.scoped_term(&T::app(Global(3), Global(4))).unwrap());
        let law_set = logical_selection_witness(Set).eliminate_void::<u32>();
        let law_prop = logical_selection_witness(Prop).eliminate_void::<u32>();
        let premises = [
            SolverPremise {
                name: "choice_set",
                fact: &law_set,
                source: PremiseSource::Imported,
            },
            SolverPremise {
                name: "choice_prop",
                fact: &law_prop,
                source: PremiseSource::Imported,
            },
        ];
        let terms_set_only = [law_set.term().clone()];

        // 1. Atomic mismatched outer predicate `Q (ε_Set P)` must abstain without rejecting.
        let mismatched_goal = ctx
            .scoped_term(&T::app(Global(1), T::app(LogicalSelect(Set), Global(0))))
            .unwrap();
        let rec = ProofReconstructor::new(&ctx, &premises, 0, 32);
        assert!(try_prove(
            &ctx,
            &mismatched_goal,
            &terms_set_only,
            &rec,
            &mut BudgetTracker::new(Default::default()),
        )
        .is_none());
        assert!(rec.rejection().is_none());

        // 2. Non-atomic mismatched outer lambda `(λx. Q x) (ε_Set P)` must abstain without rejecting.
        let mismatched_lam = Lam(Set, Arc::new(T::app(Global(1), Bound(0))));
        let mismatched_lam_goal = ctx
            .scoped_term(&T::app(mismatched_lam, T::app(LogicalSelect(Set), Global(0))))
            .unwrap();
        let rec_lam = ProofReconstructor::new(&ctx, &premises, 0, 32);
        assert!(try_prove(
            &ctx,
            &mismatched_lam_goal,
            &terms_set_only,
            &rec_lam,
            &mut BudgetTracker::new(Default::default()),
        )
        .is_none());
        assert!(rec_lam.rejection().is_none());

        // 3. Mismatched sort: only `choice_set` available while goal uses `LogicalSelect(Prop)`.
        let sort_mismatch_goal = ctx
            .scoped_term(&T::app(Global(3), T::app(LogicalSelect(Prop), Global(3))))
            .unwrap();
        let rec_sort = ProofReconstructor::new(&ctx, &premises, 0, 32);
        assert!(try_prove(
            &ctx,
            &sort_mismatch_goal,
            &terms_set_only,
            &rec_sort,
            &mut BudgetTracker::new(Default::default()),
        )
        .is_none());
        assert!(rec_sort.rejection().is_none());

        // 4. Genuine β-redex outer predicate `((λQ x. Q x) P) (ε_Set P)` must prove & replay cleanly.
        let beta_outer = T::app(
            Lam(
                set_to_prop,
                Arc::new(Lam(Set, Arc::new(T::app(Bound(1), Bound(0))))),
            ),
            Global(0),
        );
        let equiv_goal = ctx
            .scoped_term(&T::app(beta_outer, T::app(LogicalSelect(Set), Global(0))))
            .unwrap();
        let rec2 = ProofReconstructor::new(&ctx, &premises, 0, 64);
        let (proof, trial) = try_prove(
            &ctx,
            &equiv_goal,
            &terms_set_only,
            &rec2,
            &mut BudgetTracker::new(Default::default()),
        )
        .expect("beta-equivalent outer predicate should prove");
        assert!(rec2.rejection().is_none() && trial.rejection().is_none());
        let replayed = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &[law_set.clone()],
            ctx.types(),
            ctx.hypotheses(),
            proof.derivation(),
        )
        .unwrap();
        assert_eq!(replayed.term(), equiv_goal.term());

        // 5. Large balanced lambda `|pred| > 256` (depth 8) with `outer_pred == pred` must still
        //    prove without hitting eager `goal_nf` arg-size limits (`Limits::arg = 256`).
        let mut big_body = T::app(Global(0), Bound(0));
        let mut big_fact = T::app(Global(0), Global(2));
        for _ in 0..6 {
            big_body = T::and(big_body.clone(), big_body);
            big_fact = T::and(big_fact.clone(), big_fact);
        }
        let big_pred = Lam(Set, Arc::new(big_body));
        let ctx_big = root.extend_hypothesis(root.scoped_term(&big_fact).unwrap());
        let big_goal = ctx_big
            .scoped_term(&T::app(
                big_pred.clone(),
                T::app(LogicalSelect(Set), big_pred),
            ))
            .unwrap();
        let rec_big = ProofReconstructor::new(&ctx_big, &premises, 0, 64);
        let (pf_big, trial_big) = try_prove(
            &ctx_big,
            &big_goal,
            &terms_set_only,
            &rec_big,
            &mut BudgetTracker::new(Default::default()),
        )
        .expect("large-lambda outer_pred == pred must still prove");
        assert!(rec_big.rejection().is_none() && trial_big.rejection().is_none());
        let rep_big = replay_derivation(
            ctx_big.foundation(),
            ctx_big.global_typing(),
            &[law_set],
            ctx_big.types(),
            ctx_big.hypotheses(),
            pf_big.derivation(),
        )
        .unwrap();
        assert_eq!(rep_big.term(), big_goal.term());

        // 6. Ambient-binder selector `∀P x. P x → P (b0 P)` (under 1 ambient binder) must unshift & replay.
        let sel_ty = CoreType::arrow(CoreType::arrow(Set, Prop), Set);
        let ctx_amb = root.extend_binder(sel_ty);
        let amb_law_term = T::forall(
            CoreType::arrow(Set, Prop),
            T::forall(
                Set,
                T::imp(
                    T::app(Bound(1), Bound(0)),
                    T::app(Bound(1), T::app(Bound(2), Bound(1))),
                ),
            ),
        );
        let ctx_amb = ctx_amb
            .extend_hypothesis(ctx_amb.scoped_term(&T::app(Global(0), Global(2))).unwrap());
        let amb_goal = ctx_amb
            .scoped_term(&T::app(Global(0), T::app(Bound(0), Global(0))))
            .unwrap();
        // Verify `selector` unshifts `Bound(2)` to ambient `Bound(0)` and rejects bound capture.
        let sl = selector(&amb_law_term).expect("ambient selector should unshift");
        assert_eq!(sl.op, Bound(0));
        let bad_capture = T::forall(
            CoreType::arrow(Set, Prop),
            T::forall(
                Set,
                T::imp(
                    T::app(Bound(1), Bound(0)),
                    T::app(Bound(1), T::app(Bound(0), Bound(1))),
                ),
            ),
        );
        assert!(selector(&bad_capture).is_none());
        assert_eq!(amb_goal.core_type(), &Prop);
    }
}
