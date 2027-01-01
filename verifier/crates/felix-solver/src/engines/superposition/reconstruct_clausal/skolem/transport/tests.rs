use super::super::super::work::RebuildBudget;
use super::super::SkolemState;
use super::*;
use crate::engines::BudgetTracker;
use crate::SolverBudget;
use felix_core::{checked_foundation, CanonicalTerm::*, CoreType::Set, GlobalTyping};
use felix_kernel::replay_derivation;

fn state() -> SkolemState<u32> {
    SkolemState {
        work: RebuildBudget::new(&BudgetTracker::new(SolverBudget::default())),
        ctx: ProofContext::root(
            checked_foundation().unwrap(),
            GlobalTyping::from_lookup(|_: &u32| Some(Set)),
        )
        .extend_binder(Set),
        opened_binders: 0,
        added_hyps: 0,
        sk_level: Default::default(),
        sk_drinker_hyp: Default::default(),
        sk_neq_hyp: Default::default(),
        sk_eq_conj_hyp: Default::default(),
        hoisted_lemmas: Default::default(),
        hoisted_lifts: Default::default(),
        lift_guard_assumes: Default::default(),
        flipped_diseq_lemmas: Default::default(),
    }
}

#[test]
fn converted_skolem_tuple_replays_in_either_direction_with_outer_binder() {
    let st = state();
    let ctx = &st.ctx;
    let redex = CanonicalTerm::app(Lam(Set, Bound(1).into()), Global(1));
    let left = [Bound(0), Global(0)];
    let right = [redex, Global(0)];
    for (a, b) in [(&left, &right), (&right, &left)] {
        let mut rec = ProofReconstructor::new(ctx, &[], 0, 3);
        let proofs = try_prove_args_eq_direct(&st, a, b, &[Set, Set], &mut rec).unwrap();
        assert_eq!(rec.proof_nodes(), 3);
        assert_eq!(proofs.len(), 2);
        for (i, pf) in proofs.into_iter().enumerate() {
            let checked = replay_derivation(
                ctx.foundation(),
                ctx.global_typing(),
                &[],
                ctx.types(),
                ctx.hypotheses(),
                pf.derivation(),
            )
            .unwrap();
            assert_eq!(
                checked.term(),
                &Eq(Set, a[i].clone().into(), b[i].clone().into())
            );
        }
        assert!(rec.into_used_premises().is_empty());
    }
}

#[test]
fn a_wrong_argument_or_short_proof_budget_cannot_reuse_a_witness() {
    let st = state();
    let redex = CanonicalTerm::app(Lam(Set, Bound(1).into()), Global(1));
    for (n, arg) in [(1, Bound(0)), (64, Global(1))] {
        let mut rec = ProofReconstructor::new(&st.ctx, &[], 0, n);
        assert!(
            try_prove_args_eq_direct(&st, &[redex.clone()], &[arg], &[Set], &mut rec).is_none()
        );
        assert_eq!(rec.proof_nodes(), 0);
        assert_eq!(rec.rejection(), None);
    }
}
