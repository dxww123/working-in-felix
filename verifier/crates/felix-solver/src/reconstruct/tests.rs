use super::*;
use felix_core::{checked_foundation, GlobalTyping};

fn root() -> ProofContext<u8> {
    ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(|_| None),
    )
}

#[test]
fn ignored_constructor_rejection_survives_trial_rollback() {
    let ctx = root();
    let mut rec = ProofReconstructor::new(&ctx, &[], 0, 4);
    let mark = rec.checkpoint();
    let mut child = rec.clone();
    assert!(child.use_hypothesis(0).ok().is_none());
    rec.rollback(mark);
    let expected = IncompleteReason::Rejected(RejectionReason::Kernel);
    assert_eq!(rec.rejection(), Some(expected));
    assert_eq!(child.rejection(), Some(expected));
    assert_eq!(rec.prove_truth().unwrap_err().reason(), expected);
    assert_eq!(rec.proof_nodes(), 0);
}

#[test]
fn premise_errors_preserve_the_first_rejection_and_are_request_local() {
    let ctx = root();
    let mut rec = ProofReconstructor::new(&ctx, &[], 0, 3);
    assert!(matches!(
        rec.use_premise(0),
        Err(ReconstructError::PremiseOutOfRange(0))
    ));
    assert_eq!(
        rec.use_hypothesis(0).unwrap_err().reason(),
        IncompleteReason::Rejected(RejectionReason::Premise)
    );
    let mut clean = ProofReconstructor::new(&ctx, &[], 0, 1);
    assert!(clean.prove_truth().is_ok());
    assert_eq!(clean.rejection(), None);
}

#[test]
fn ordinary_node_exhaustion_is_not_an_integrity_failure() {
    let ctx = root();
    let mut rec = ProofReconstructor::new(&ctx, &[], 0, 1);
    let mark = rec.checkpoint();
    rec.prove_truth().unwrap();
    assert!(matches!(
        rec.prove_truth(),
        Err(ReconstructError::ProofNodeLimitExceeded)
    ));
    rec.rollback(mark);
    assert!(rec.prove_truth().is_ok());
    assert_eq!(rec.rejection(), None);
}

#[test]
fn falsum_fast_paths_minimize_nodes_and_replay_cleanly() {
    let gt = GlobalTyping::from_lookup(|_: &u8| Some(CoreType::Prop));
    let root_ctx = ProofContext::root(checked_foundation().unwrap(), gt);
    let a = CanonicalTerm::Global(1u8);
    let b = CanonicalTerm::Global(2u8);

    // 1. `prove_classical_disj_elim_in` with `goal = Falsum` for both `is_not = true` and `false`.
    for is_not in [false, true] {
        let disj_term = if is_not {
            CanonicalTerm::imp(CanonicalTerm::not(a.clone()), b.clone())
        } else {
            CanonicalTerm::imp(
                CanonicalTerm::imp(a.clone(), CanonicalTerm::Falsum),
                b.clone(),
            )
        };
        let not_a = CanonicalTerm::not(a.clone());
        let not_b = CanonicalTerm::not(b.clone());
        let ctx = root_ctx
            .extend_hypothesis(root_ctx.scoped_term(&disj_term).unwrap())
            .extend_hypothesis(root_ctx.scoped_term(&not_a).unwrap())
            .extend_hypothesis(root_ctx.scoped_term(&not_b).unwrap());
        let a_sc = ctx.scoped_term(&a).unwrap();
        let b_sc = ctx.scoped_term(&b).unwrap();
        let bot_sc = ctx.scoped_term(&CanonicalTerm::Falsum).unwrap();

        let mut rec = ProofReconstructor::new(&ctx, &[], 0, 64);
        let disj_pf = rec.use_hypothesis_in(&ctx, 2).unwrap();
        let ctx_a = ctx.extend_hypothesis(a_sc.clone());
        let h_a = rec.use_hypothesis_in(&ctx_a, 0).unwrap();
        let h_na = rec.use_hypothesis_in(&ctx_a, 2).unwrap();
        let pf_a = rec.prove_not_elim_in(&ctx_a, h_a, h_na).unwrap();
        let ctx_b = ctx.extend_hypothesis(b_sc.clone());
        let h_b = rec.use_hypothesis_in(&ctx_b, 0).unwrap();
        let h_nb = rec.use_hypothesis_in(&ctx_b, 1).unwrap();
        let pf_b = rec.prove_not_elim_in(&ctx_b, h_b, h_nb).unwrap();

        let nodes_before = rec.proof_nodes();
        let falsum_pf = rec
            .prove_classical_disj_elim_in(&ctx, disj_pf, is_not, a_sc, b_sc, &bot_sc, pf_a, pf_b)
            .unwrap();
        assert_eq!(
            rec.proof_nodes() - nodes_before,
            4,
            "Falsum fast path for is_not={is_not} must emit exactly 4 kernel nodes"
        );
        let replayed = felix_kernel::replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &[],
            ctx.types(),
            ctx.hypotheses(),
            falsum_pf.derivation(),
        )
        .expect("Falsum fast path must replay cleanly");
        assert_eq!(replayed.term(), &CanonicalTerm::Falsum);
    }

    // 2. `prove_by_contradiction_in` with `goal = Falsum`.
    let bot_sc = root_ctx.scoped_term(&CanonicalTerm::Falsum).unwrap();
    let not_bot_sc = root_ctx
        .scoped_term(&CanonicalTerm::not(CanonicalTerm::Falsum))
        .unwrap();
    // Assume `¬(¬⊥)` in `ctx` so `ctx + ¬⊥ ⊢ ⊥` is directly provable.
    let nn_bot_sc = root_ctx
        .scoped_term(&CanonicalTerm::not(not_bot_sc.term().clone()))
        .unwrap();
    let ctx = root_ctx.extend_hypothesis(nn_bot_sc);
    let ctx_nb = ctx.extend_hypothesis(ctx.scoped_term(not_bot_sc.term()).unwrap());
    let mut rec = ProofReconstructor::new(&ctx, &[], 0, 32);
    let h_nb = rec.use_hypothesis_in(&ctx_nb, 0).unwrap();
    let h_nnb = rec.use_hypothesis_in(&ctx_nb, 1).unwrap();
    let fal_under_nb = rec.prove_not_elim_in(&ctx_nb, h_nb, h_nnb).unwrap();
    let pf = rec
        .prove_by_contradiction_in(&ctx, &ctx.scoped_term(bot_sc.term()).unwrap(), fal_under_nb)
        .unwrap();
    let replayed = felix_kernel::replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        &[],
        ctx.types(),
        ctx.hypotheses(),
        pf.derivation(),
    )
    .expect("prove_by_contradiction_in(Falsum) must replay cleanly");
    assert_eq!(replayed.term(), &CanonicalTerm::Falsum);
}

#[test]
fn exact_context_leaf_sharing_respects_rollback_and_verified_replay_guard() {
    let gt = GlobalTyping::from_lookup(|_: &u8| Some(CoreType::Prop));
    let ctx = ProofContext::root(checked_foundation().unwrap(), gt);
    let f0 = ctx
        .scoped_term(&CanonicalTerm::Global(0u8))
        .unwrap()
        .close()
        .unwrap();
    let f1 = ctx
        .scoped_term(&CanonicalTerm::Global(1u8))
        .unwrap()
        .close()
        .unwrap();
    let prems = [
        SolverPremise {
            name: "p0",
            fact: &f0,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "p1",
            fact: &f1,
            source: PremiseSource::Imported,
        },
    ];

    // 1. Rollback must invalidate `cached_root_premises` so reassigned ImportIx slots stay sound.
    let mut rec = ProofReconstructor::new(&ctx, &prems, 0, 128);
    let cp = rec.checkpoint();
    let p0_first = rec.use_premise(0).unwrap();
    let p0_shared = rec.use_premise(0).unwrap();
    assert_eq!(p0_first, p0_shared);
    rec.rollback(cp);
    let _p1_slot0 = rec.use_premise(1).unwrap();
    let p0_slot1 = rec.use_premise(0).unwrap();
    assert_ne!(p0_first, p0_slot1);
    let imports = [f1.clone(), f0.clone()];
    let rep = felix_kernel::replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        &imports,
        ctx.types(),
        ctx.hypotheses(),
        p0_slot1.derivation(),
    )
    .expect("reassigned premise after rollback must replay cleanly");
    assert_eq!(rep.term(), &CanonicalTerm::Global(0u8));

    // 2. `verified_replay` guard: exact root match skips duplicate replay; headroom allows
    //    unary wrappers up to 32 nodes, while binary combinators (`prove_and_intro`) clear it.
    let mut rec_v = ProofReconstructor::new(&ctx, &[], 0, 4_096);
    for _ in 0..(REPLAY_VERIFY_THRESHOLD + 8) {
        rec_v.prove_truth().unwrap();
    }
    let truth_pf = rec_v.prove_truth().unwrap();
    assert!(!rec_v.replay_already_verified());
    rec_v.verify_replay_limits_in(&ctx, &truth_pf).unwrap();
    assert!(rec_v.replay_already_verified());
    let truth_sc = ctx.scoped_term(&CanonicalTerm::Truth).unwrap();
    let sub_ctx = ctx.extend_hypothesis(truth_sc.clone());
    let truth_in_sub = rec_v.prove_truth_in(&sub_ctx).unwrap();
    assert!(
        !rec_v.replay_already_verified(),
        "adding a node after exact-root verification must invalidate 0-extra-node cache"
    );
    rec_v.verify_replay_limits_in(&sub_ctx, &truth_in_sub).unwrap();
    assert!(
        rec_v.replay_already_verified(),
        "headroom verification in sub_ctx must certify up to 32 unary wrapper nodes"
    );
    let imp_pf = rec_v.prove_imp_intro(truth_sc, truth_in_sub).unwrap();
    assert!(
        rec_v.replay_already_verified(),
        "unary ImpIntro wrapper must stay within headroom"
    );
    let _and_pf = rec_v.prove_and_intro(imp_pf, truth_pf).unwrap();
    assert!(
        !rec_v.replay_already_verified(),
        "binary AndIntro combinator must clear verified_replay"
    );

    // 3. `commit_context_child` must clear `verified_replay` when child was forked onto an
    //    extended context (`child.ctx != self.ctx`), and `with_premise_subset_view` exposes
    //    the filtered view via `premises()` while translating imports to root indices.
    let mut parent = ProofReconstructor::new(&ctx, &prems, 0, 4_096);
    for _ in 0..(REPLAY_VERIFY_THRESHOLD + 8) {
        parent.prove_truth().unwrap();
    }
    let mut child = parent.with_context(&sub_ctx);
    let sub_pf = child.prove_truth_in(&sub_ctx).unwrap();
    child.verify_replay_limits_in(&sub_ctx, &sub_pf).unwrap();
    assert!(child.replay_already_verified());
    parent.commit_context_child(child);
    assert!(
        !parent.replay_already_verified(),
        "commit_context_child must NOT inherit verified_replay from a child with extended ctx"
    );

    let view = [prems[1].clone()];
    let mut sub_view = ProofReconstructor::new(&ctx, &prems, 0, 128)
        .with_premise_subset_view(&[1], &view)
        .unwrap();
    assert_eq!(sub_view.premises().len(), 1);
    assert_eq!(sub_view.premises()[0].name, "p1");
    let pf_v = sub_view.use_premise(0).unwrap();
    assert_eq!(sub_view.into_used_premises(), vec![1]);
    let rep_v = felix_kernel::replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        std::slice::from_ref(&f1),
        ctx.types(),
        ctx.hypotheses(),
        pf_v.derivation(),
    )
    .expect("with_premise_subset_view proof must replay cleanly against root premise 1");
    assert_eq!(rep_v.term(), &CanonicalTerm::Global(1u8));
}
