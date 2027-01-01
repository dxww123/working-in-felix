//! Felix sealed proof-checking kernel: deterministic conversion machine,
//! natural-deduction derivation replay, set-lfp guarded rules, and proof combinators.
//!
//! # TCB Compile-Fail Boundary Tests
//!
//! `ConversionCost` cannot be forged outside `felix-kernel`:
//! ```compile_fail
//! use felix_kernel::ConversionCost;
//! let _forged = ConversionCost(0);
//! ```
//!
//! `SuccessfulConversion` cannot be forged outside `felix-kernel`:
//! ```compile_fail
//! use felix_kernel::SuccessfulConversion;
//! use felix_core::{check_scoped_canonical_core, empty_global_typing, CanonicalTerm, CoreContext};
//! let gt = empty_global_typing();
//! let t = check_scoped_canonical_core(&gt, &CoreContext::empty(), &CanonicalTerm::Truth).unwrap();
//! let _forged = SuccessfulConversion { source: t.clone(), target: t, cost: todo!() };
//! ```
//!
//! `KernelDerivation` cannot be forged outside `felix-kernel`:
//! ```compile_fail
//! use felix_kernel::KernelDerivation;
//! let _forged: KernelDerivation<()> = KernelDerivation { node: todo!() };
//! ```

#![forbid(unsafe_code)]

pub mod certificate;
pub mod conversion;
pub mod derivation;
pub mod proof;
pub mod semantics;
pub mod set_lfp;

pub use conversion::{
    beta_normalize_checked, convertible_checked, prepare_implication_spine_checked,
    replay_stored_conversion_checked, residualize_head_checked, witness_conversion_checked,
    ConversionCost, ConversionDecision, ConversionFailure, ConversionInputError,
    ConversionInternalError, ConversionLimit, ConversionPool, ConversionRecoveryTyping,
    ConversionReport, ConversionWitnessResult, PreparedSpine, PreparedSpineStep,
    SuccessfulConversion, PRODUCTION_CONVERSION_OPERATION_LIMIT,
};
pub use derivation::{
    replay_closed_derivation, replay_closed_derivation_with_limits, replay_counters,
    replay_derivation, replay_derivation_with_limits, DerivationReplayError, HypothesisIx,
    ImportIx, KernelDerivation, KernelReplayLimits,
};
pub use proof::{
    conjunction_introduction_proof, conjunction_left_proof, conjunction_right_proof,
    conversion_proof, conversion_proof_from_witness, conversion_proof_with_limit,
    disjunction_elimination_proof, disjunction_left_proof, disjunction_right_proof,
    double_negation_elimination_proof, equality_congruence_application_proof,
    equality_congruence_lambda_proof, equality_modus_ponens_proof, equality_reflexivity_proof,
    existential_elimination_proof, existential_introduction_proof, falsum_elimination_proof,
    forall_elimination_proof, forall_introduction_proof, foundation_proof, hypothesis_proof,
    implication_elimination_proof, implication_introduction_proof, imported_proof,
    negation_elimination_proof, negation_introduction_proof, set_lfp_bound_proof,
    set_lfp_fixed_proof, set_lfp_induct_proof, set_lfp_least_proof, truth_introduction_proof,
    BuiltProof, ProofBuildError, ProofContext,
};
pub use semantics::{
    conjunction_introduction, conjunction_left_elimination, conjunction_right_elimination,
    counted_conjunction_introduction, counted_equality_modus_ponens, counted_equality_reflexivity,
    counted_existential_elimination, counted_existential_introduction, counted_forall_elimination,
    counted_implication_elimination, counted_implication_introduction, counted_truth_introduction,
    disjunction_elimination, disjunction_left_introduction, disjunction_right_introduction,
    equality_congruence_application, equality_congruence_lambda, equality_modus_ponens,
    equality_reflexivity, existential_elimination, existential_introduction, falsum_elimination,
    forall_elimination, forall_introduction, implication_elimination, implication_introduction,
    negation_elimination, negation_introduction, truth_introduction, KernelSemanticsError,
};
pub use set_lfp::{
    bounded_mono_proposition, induction_closure_proposition, member_proposition, set_lfp_bound,
    set_lfp_fixed, set_lfp_induct, set_lfp_least, set_lfp_term, subset_proposition,
    SetLfpRuleError,
};

#[cfg(test)]
mod tests {
    use super::*;
    use felix_core::{
        check_scoped_canonical_core, checked_foundation, empty_global_typing, CanonicalTerm,
        CoreContext, CoreIntrinsicTag, CoreType,
    };

    #[test]
    fn conversion_facade_rejects_changed_global_types() {
        let gt_set = felix_core::GlobalTyping::from_lookup(|_: &u32| Some(CoreType::Set));
        let gt_prop = felix_core::GlobalTyping::from_lookup(|_: &u32| Some(CoreType::Prop));
        let term = check_scoped_canonical_core(
            &gt_set,
            &CoreContext::empty(),
            &CanonicalTerm::eq_term(
                CoreType::Set,
                CanonicalTerm::Global(0),
                CanonicalTerm::Global(0),
            ),
        )
        .unwrap();
        assert!(matches!(
            convertible_checked(
                &gt_prop,
                PRODUCTION_CONVERSION_OPERATION_LIMIT,
                &term,
                &term
            )
            .into_result(),
            Err(ConversionFailure::InputFailure(
                ConversionInputError::AdmissionFailure(_)
            ))
        ));
        assert!(matches!(
            witness_conversion_checked(
                &gt_prop,
                PRODUCTION_CONVERSION_OPERATION_LIMIT,
                &term,
                &term
            )
            .into_result(),
            Err(ConversionFailure::InputFailure(
                ConversionInputError::AdmissionFailure(_)
            ))
        ));
        let report =
            convertible_checked(&gt_set, PRODUCTION_CONVERSION_OPERATION_LIMIT, &term, &term);
        let cost = report.cost();
        assert_eq!(report.into_result(), Ok(ConversionDecision::Convertible));
        assert_eq!(
            replay_stored_conversion_checked(&gt_set, cost, &term, &term).into_result(),
            Ok(ConversionDecision::Convertible)
        );
        assert!(
            replay_stored_conversion_checked(&gt_prop, cost, &term, &term)
                .into_result()
                .is_err()
        );
    }

    #[test]
    fn replay_shared_dag_is_linear_bounded_and_stack_independent() {
        let foundation = checked_foundation().unwrap();
        let gt = empty_global_typing();
        let ctx = ProofContext::root(foundation.clone(), gt.clone());
        let mut proof = truth_introduction_proof(&ctx).unwrap();
        let depth = 96;
        for _ in 0..depth {
            proof = conjunction_left_proof(
                conjunction_introduction_proof(proof.clone(), proof).unwrap(),
            )
            .unwrap();
        }
        let goal = proof.statement().close().unwrap();
        // Each level adds two distinct nodes and one visit to a cached child.
        let nodes = 3 * depth + 1;
        let height = 2 * depth + 1;
        assert_eq!(
            replay_closed_derivation_with_limits(
                &foundation,
                &gt,
                &[],
                proof.derivation(),
                &goal,
                KernelReplayLimits::new(nodes, height)
            ),
            Ok(goal.clone())
        );
        assert_eq!(
            replay_closed_derivation_with_limits(
                &foundation,
                &gt,
                &[],
                proof.derivation(),
                &goal,
                KernelReplayLimits::new(nodes - 1, height)
            ),
            Err(DerivationReplayError::NodeLimitExceeded { limit: nodes - 1 })
        );
        assert_eq!(
            replay_closed_derivation_with_limits(
                &foundation,
                &gt,
                &[],
                proof.derivation(),
                &goal,
                KernelReplayLimits::new(nodes, height - 1)
            ),
            Err(DerivationReplayError::DepthLimitExceeded { limit: height - 1 })
        );
        assert_eq!(
            proof.derivation().used_imports_and_external_hypotheses(),
            Default::default()
        );
        let weakened = proof.derivation().weaken_hypotheses(1, 0);
        assert_eq!(
            replay_closed_derivation_with_limits(
                &foundation,
                &gt,
                &[],
                &weakened,
                &goal,
                KernelReplayLimits::new(nodes, height)
            ),
            Ok(goal)
        );
    }

    #[test]
    fn dependency_scan_and_weakening_distinguish_shared_assumption_depths() {
        use crate::derivation::DerivationNode as D;
        use std::collections::BTreeSet;

        let foundation = checked_foundation().unwrap();
        let gt = empty_global_typing();
        let ctx = ProofContext::root(foundation.clone(), gt.clone());
        let truth = ctx.scoped_term(&CanonicalTerm::Truth).unwrap();
        let falsum = ctx.scoped_term(&CanonicalTerm::Falsum).unwrap();
        let shared = KernelDerivation::new(D::UseLocalHypothesis(HypothesisIx(1)));
        let proof = KernelDerivation::new(D::ConjunctionIntroduction(
            KernelDerivation::new(D::ConjunctionIntroduction(
                shared.clone(),
                KernelDerivation::new(D::ImplicationIntroduction(truth.clone(), shared)),
            )),
            KernelDerivation::new(D::UseImportedFact(ImportIx(0))),
        ));
        assert_eq!(
            proof.used_imports_and_external_hypotheses(),
            (
                BTreeSet::from([ImportIx(0)]),
                BTreeSet::from([HypothesisIx(0), HypothesisIx(1)])
            )
        );
        let imported = [truth.close().unwrap()];
        let original = replay_derivation(
            &foundation,
            &gt,
            &imported,
            &CoreContext::empty(),
            &[truth.clone(), falsum.clone()],
            &proof,
        )
        .unwrap();
        let weakened = proof.weaken_hypotheses(2, 0);
        assert_eq!(
            weakened.used_imports_and_external_hypotheses(),
            (
                BTreeSet::from([ImportIx(0)]),
                BTreeSet::from([HypothesisIx(2), HypothesisIx(3)])
            )
        );
        assert_eq!(
            replay_derivation(
                &foundation,
                &gt,
                &imported,
                &CoreContext::empty(),
                &[falsum.clone(), falsum.clone(), truth.clone(), falsum],
                &weakened,
            ),
            Ok(original)
        );
        // An occurrence bound by introduction remains local after weakening.
        let local = KernelDerivation::new(D::ImplicationIntroduction(
            truth,
            KernelDerivation::new(D::UseLocalHypothesis(HypothesisIx(0))),
        ));
        assert_eq!(
            local
                .weaken_hypotheses(2, 0)
                .used_imports_and_external_hypotheses(),
            Default::default()
        );
    }

    #[test]
    fn replay_memo_cannot_cross_hypotheses_contexts_or_invocations() {
        use crate::derivation::DerivationNode as D;
        let foundation = checked_foundation().unwrap();
        let gt = empty_global_typing();
        let ctx = ProofContext::root(foundation.clone(), gt.clone());
        let truth = ctx.scoped_term(&CanonicalTerm::Truth).unwrap();
        let falsum = ctx.scoped_term(&CanonicalTerm::Falsum).unwrap();
        let shared = KernelDerivation::new(D::UseLocalHypothesis(HypothesisIx(0)));
        let proof = KernelDerivation::new(D::ConjunctionIntroduction(
            KernelDerivation::new(D::ImplicationIntroduction(truth.clone(), shared.clone())),
            KernelDerivation::new(D::ImplicationIntroduction(falsum.clone(), shared)),
        ));
        let result =
            replay_derivation(&foundation, &gt, &[], &CoreContext::empty(), &[], &proof).unwrap();
        assert_eq!(
            result.term(),
            &CanonicalTerm::and(
                CanonicalTerm::imp(CanonicalTerm::Truth, CanonicalTerm::Truth),
                CanonicalTerm::imp(CanonicalTerm::Falsum, CanonicalTerm::Falsum)
            )
        );

        let bound = ctx
            .extend_binder(CoreType::Set)
            .scoped_term(&CanonicalTerm::Bound(0))
            .unwrap();
        let shared = KernelDerivation::new(D::EqualityReflexivity(bound));
        let mixed = KernelDerivation::new(D::ConjunctionIntroduction(
            KernelDerivation::new(D::ForallIntroduction(CoreType::Set, shared.clone())),
            KernelDerivation::new(D::ForallIntroduction(CoreType::Prop, shared)),
        ));
        assert!(matches!(
            replay_derivation(&foundation, &gt, &[], &CoreContext::empty(), &[], &mixed),
            Err(DerivationReplayError::SemanticsError(
                KernelSemanticsError::ContextMismatch(_, _)
            ))
        ));

        let imported = KernelDerivation::new(D::UseImportedFact(ImportIx(0)));
        let truth = truth.close().unwrap();
        let falsum = falsum.close().unwrap();
        assert_eq!(
            replay_closed_derivation(
                &foundation,
                &gt,
                std::slice::from_ref(&truth),
                &imported,
                &truth
            ),
            Ok(truth.clone())
        );
        assert_eq!(
            replay_closed_derivation(&foundation, &gt, &[falsum], &imported, &truth),
            Err(DerivationReplayError::GoalMismatch)
        );
    }

    #[test]
    fn replay_cached_subtree_still_counts_toward_depth() {
        let foundation = checked_foundation().unwrap();
        let gt = empty_global_typing();
        let ctx = ProofContext::root(foundation.clone(), gt.clone());
        let mut shared = truth_introduction_proof(&ctx).unwrap();
        for _ in 0..8 {
            shared = conjunction_left_proof(
                conjunction_introduction_proof(shared.clone(), shared).unwrap(),
            )
            .unwrap();
        }
        let mut deeper = shared.clone();
        for _ in 0..4 {
            deeper = conjunction_left_proof(
                conjunction_introduction_proof(deeper.clone(), deeper).unwrap(),
            )
            .unwrap();
        }
        let proof = conjunction_introduction_proof(shared, deeper).unwrap();
        assert!(matches!(
            replay_derivation_with_limits(
                &foundation,
                &gt,
                &[],
                &CoreContext::empty(),
                &[],
                proof.derivation(),
                KernelReplayLimits::new(100, 20)
            ),
            Err(DerivationReplayError::DepthLimitExceeded { limit: 20 })
        ));
    }

    #[test]
    fn beta_eta_conversion_and_exact_replay() {
        let gt = empty_global_typing();
        let ctx = CoreContext::empty();
        // ((\x:Set. x = x) Empty) == (Empty = Empty)
        let empty = CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty);
        let redex = CanonicalTerm::app(
            CanonicalTerm::lam(
                CoreType::Set,
                CanonicalTerm::eq_term(
                    CoreType::Set,
                    CanonicalTerm::Bound(0),
                    CanonicalTerm::Bound(0),
                ),
            ),
            empty.clone(),
        );
        let contractum = CanonicalTerm::eq_term(CoreType::Set, empty.clone(), empty);
        let lhs = check_scoped_canonical_core(&gt, &ctx, &redex).unwrap();
        let rhs = check_scoped_canonical_core(&gt, &ctx, &contractum).unwrap();

        let report =
            witness_conversion_checked(&gt, PRODUCTION_CONVERSION_OPERATION_LIMIT, &lhs, &rhs);
        let cost = report.cost();
        assert!(cost.amount() > 0);
        let witness = match report.into_result().unwrap() {
            ConversionWitnessResult::Convertible(w) => w,
            ConversionWitnessResult::NotConvertible => panic!("expected convertible"),
        };
        // Exact cost replay must succeed with identical cost!
        let replay = replay_stored_conversion_checked(&gt, witness.cost(), &lhs, &rhs);
        assert_eq!(replay.result(), &Ok(ConversionDecision::Convertible));
        assert_eq!(replay.cost(), cost);

        // One unit below recorded cost must fail replay!
        let short = replay_stored_conversion_checked(
            &gt,
            ConversionCost::from_raw(cost.amount() - 1),
            &lhs,
            &rhs,
        );
        assert!(short.result().is_err());
    }

    #[test]
    fn eta_equivalence_lambda_and_neutral() {
        let gt = empty_global_typing();
        let ctx = CoreContext::empty();
        // (\x:Set. PowerSet x) == PowerSet
        let lhs_term = CanonicalTerm::lam(
            CoreType::Set,
            CanonicalTerm::app(
                CanonicalTerm::Intrinsic(CoreIntrinsicTag::PowerSet),
                CanonicalTerm::Bound(0),
            ),
        );
        let rhs_term = CanonicalTerm::Intrinsic(CoreIntrinsicTag::PowerSet);
        let lhs = check_scoped_canonical_core(&gt, &ctx, &lhs_term).unwrap();
        let rhs = check_scoped_canonical_core(&gt, &ctx, &rhs_term).unwrap();
        let rep = convertible_checked(&gt, PRODUCTION_CONVERSION_OPERATION_LIMIT, &lhs, &rhs);
        assert_eq!(rep.result(), &Ok(ConversionDecision::Convertible));
    }

    #[test]
    fn build_and_independently_replay_proof_with_conversion() {
        let foundation = checked_foundation().unwrap();
        let gt = empty_global_typing();
        let root_ctx = ProofContext::root(foundation.clone(), gt.clone());

        // Prove: forall x:Set. (\y:Set. y = y) x
        let inner_ctx = root_ctx.extend_binder(CoreType::Set);
        let x = inner_ctx.scoped_term(&CanonicalTerm::Bound(0)).unwrap();
        let refl = equality_reflexivity_proof(x).unwrap();
        let target = inner_ctx
            .scoped_term(&CanonicalTerm::app(
                CanonicalTerm::lam(
                    CoreType::Set,
                    CanonicalTerm::eq_term(
                        CoreType::Set,
                        CanonicalTerm::Bound(0),
                        CanonicalTerm::Bound(0),
                    ),
                ),
                CanonicalTerm::Bound(0),
            ))
            .unwrap();
        let converted = conversion_proof(&inner_ctx, refl, target).unwrap();
        let closed_proof = forall_introduction_proof(&root_ctx, CoreType::Set, converted).unwrap();
        let goal = closed_proof.statement().close().unwrap();

        let replayed =
            replay_closed_derivation(&foundation, &gt, &[], closed_proof.derivation(), &goal)
                .expect("independent kernel replay must succeed");
        assert_eq!(replayed, goal);
    }

    #[test]
    fn prepare_implication_spine_extracts_foralls_and_premises() {
        let gt = empty_global_typing();
        let typing = ConversionRecoveryTyping {
            operation_typing: gt.clone(),
            destination_typing: gt.clone(),
        };
        // forall x:Set. (x = x) -> Truth
        let term = CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::imp(
                CanonicalTerm::eq_term(
                    CoreType::Set,
                    CanonicalTerm::Bound(0),
                    CanonicalTerm::Bound(0),
                ),
                CanonicalTerm::Truth,
            ),
        );
        let scoped = check_scoped_canonical_core(&gt, &CoreContext::empty(), &term).unwrap();
        let report = prepare_implication_spine_checked(
            &typing,
            PRODUCTION_CONVERSION_OPERATION_LIMIT,
            &scoped,
        );
        let spine = report.into_result().unwrap();
        assert_eq!(spine.steps().len(), 2);
        assert!(matches!(
            spine.steps()[0],
            PreparedSpineStep::Universal(CoreType::Set)
        ));
        assert!(matches!(spine.steps()[1], PreparedSpineStep::Premise(_)));
        assert_eq!(*spine.terminal().term(), CanonicalTerm::Truth);
    }

    #[test]
    fn replay_rejects_cross_closure_global_type_confusion() {
        use felix_core::GlobalTyping;

        let foundation = checked_foundation().unwrap();
        let gt_set = GlobalTyping::from_lookup(|g: &u32| match g {
            0 => Some(CoreType::Set),
            _ => None,
        });
        let gt_prop = GlobalTyping::from_lookup(|g: &u32| match g {
            0 => Some(CoreType::Prop),
            _ => None,
        });

        // Build `g0 =_Set g0` under `gt_set` where `g0 : Set`.
        let root_set = ProofContext::root(foundation.clone(), gt_set.clone());
        let g0_set = root_set.scoped_term(&CanonicalTerm::Global(0)).unwrap();
        let refl_proof = equality_reflexivity_proof(g0_set.clone()).unwrap();
        let goal_set = refl_proof.statement().close().unwrap();

        // Direct `admit` into `gt_prop` (where `g0 : Prop`) MUST fail!
        assert!(g0_set.admit(&gt_prop).is_err());
        assert!(goal_set.admit(&gt_prop).is_err());

        // Replaying `EqualityReflexivity(g0_set)` under `gt_prop` MUST fail!
        let replay_err = replay_derivation(
            &foundation,
            &gt_prop,
            &[],
            &CoreContext::empty(),
            &[],
            refl_proof.derivation(),
        );
        assert!(
            matches!(
                replay_err,
                Err(DerivationReplayError::TermAdmissionFailed(_))
            ),
            "expected TermAdmissionFailed on cross-closure GlobalId(0) Set->Prop replay, got {replay_err:?}"
        );

        // Replaying via `UseLocalHypothesis` with a hypothesis from `gt_set` under `gt_prop` MUST fail!
        let hyp_ctx = root_set.extend_hypothesis(goal_set.embed_in_context(CoreContext::empty()));
        let hyp_proof = hypothesis_proof(&hyp_ctx, HypothesisIx(0)).unwrap();
        let hyp_err = replay_derivation(
            &foundation,
            &gt_prop,
            &[],
            &CoreContext::empty(),
            &[goal_set.embed_in_context(CoreContext::empty())],
            hyp_proof.derivation(),
        );
        assert!(
            matches!(hyp_err, Err(DerivationReplayError::TermAdmissionFailed(_))),
            "expected TermAdmissionFailed on cross-closure hypothesis replay, got {hyp_err:?}"
        );

        // Replaying via `UseImportedFact` with an import from `gt_set` under `gt_prop` MUST fail!
        let imp_proof = imported_proof(&root_set, ImportIx(0), &goal_set);
        let imp_err = replay_derivation(
            &foundation,
            &gt_prop,
            std::slice::from_ref(&goal_set),
            &CoreContext::empty(),
            &[],
            imp_proof.derivation(),
        );
        assert!(
            matches!(
                imp_err,
                Err(DerivationReplayError::ImportAdmissionFailed(_))
            ),
            "expected ImportAdmissionFailed on cross-closure import replay, got {imp_err:?}"
        );

        // Context mismatch in `EqualityReflexivity(t)` MUST fail!
        let inner_ctx = root_set.extend_binder(CoreType::Set);
        let b0 = inner_ctx.scoped_term(&CanonicalTerm::Bound(0)).unwrap();
        let inner_refl = equality_reflexivity_proof(b0).unwrap();
        let ctx_err = replay_derivation(
            &foundation,
            &gt_set,
            &[],
            &CoreContext::empty(),
            &[],
            inner_refl.derivation(),
        );
        assert!(
            matches!(
                ctx_err,
                Err(DerivationReplayError::SemanticsError(
                    KernelSemanticsError::ContextMismatch(_, _)
                ))
            ),
            "expected ContextMismatch when replaying inner-context EqualityReflexivity at root, got {ctx_err:?}"
        );
    }

    #[test]
    fn closed_replay_budget_guards_and_memoizes_shared_goal_type_checks() {
        use felix_core::GlobalTyping;
        use std::sync::atomic::{AtomicUsize, Ordering};
        use std::sync::Arc;

        let foundation = checked_foundation().unwrap();
        let build_gt = GlobalTyping::from_lookup(|g: &u32| (*g == 0).then_some(CoreType::Set));
        let root = ProofContext::root(foundation.clone(), build_gt.clone());
        let truth_proof = truth_introduction_proof(&root).unwrap();

        let make_shared_goal = |depth: usize| {
            let g0 = Arc::new(CanonicalTerm::Global(0u32));
            let mut node = Arc::new(CanonicalTerm::Eq(
                CoreType::Set,
                Arc::clone(&g0),
                Arc::clone(&g0),
            ));
            for _ in 0..depth {
                node = Arc::new(CanonicalTerm::And(Arc::clone(&node), Arc::clone(&node)));
            }
            felix_core::check_canonical_core(&build_gt, &node).unwrap()
        };

        for depth in [4usize, 8, 12] {
            let shared_goal = make_shared_goal(depth);
            let lookups = Arc::new(AtomicUsize::new(0));
            let lookups_c = Arc::clone(&lookups);
            let counting_gt = GlobalTyping::from_lookup(move |g: &u32| {
                lookups_c.fetch_add(1, Ordering::Relaxed);
                (*g == 0).then_some(CoreType::Set)
            });

            // 1. Zero depth or node budget must fail immediately BEFORE touching `expected_goal`.
            let err_depth = replay_closed_derivation_with_limits(
                &foundation,
                &counting_gt,
                &[],
                truth_proof.derivation(),
                &shared_goal,
                KernelReplayLimits::new(0, 0),
            );
            assert_eq!(
                err_depth,
                Err(DerivationReplayError::DepthLimitExceeded { limit: 0 })
            );
            assert_eq!(
                lookups.load(Ordering::Relaxed),
                0,
                "zero-depth-budget closed replay must perform 0 global lookups on depth={depth} goal"
            );

            let err_nodes = replay_closed_derivation_with_limits(
                &foundation,
                &counting_gt,
                &[],
                truth_proof.derivation(),
                &shared_goal,
                KernelReplayLimits::new(0, 1),
            );
            assert_eq!(
                err_nodes,
                Err(DerivationReplayError::NodeLimitExceeded { limit: 0 })
            );
            assert_eq!(
                lookups.load(Ordering::Relaxed),
                0,
                "zero-node-budget closed replay must perform 0 global lookups on depth={depth} goal"
            );

            // 2. Even when replay completes and checks a mismatched shared goal,
            //    DAG memoization must perform O(1) lookups (not 2^(depth+1)).
            let err_mismatch = replay_closed_derivation_with_limits(
                &foundation,
                &counting_gt,
                &[],
                truth_proof.derivation(),
                &shared_goal,
                KernelReplayLimits::new(4, 4),
            );
            assert_eq!(err_mismatch, Err(DerivationReplayError::GoalMismatch));
            assert!(
                lookups.load(Ordering::Relaxed) <= 2,
                "shared goal at depth={depth} performed {} lookups instead of O(1) memoized lookups",
                lookups.load(Ordering::Relaxed)
            );
        }
    }

    #[test]
    fn conversion_engine_handles_deep_nesting_without_stack_overflow() {
        // Match the CLI's 32 MiB thread stack and construct a 50,000-deep valid
        // nested `Not` term (the exact shape that previously overflowed the stack
        // inside `conversion::pure::quote_value`), plus a deep quantifier/implication spine.
        let handle = std::thread::Builder::new()
            .name("deep-conversion-engine".into())
            .stack_size(32 * 1024 * 1024)
            .spawn(|| {
                let gt = empty_global_typing();
                let recovery = ConversionRecoveryTyping {
                    operation_typing: gt.clone(),
                    destination_typing: gt.clone(),
                };
                let depth = 50_000usize;
                let mut deep_not = CanonicalTerm::Truth;
                let mut deep_not_diff = CanonicalTerm::Falsum;
                for _ in 0..depth {
                    deep_not = CanonicalTerm::not(deep_not);
                    deep_not_diff = CanonicalTerm::not(deep_not_diff);
                }
                let checked =
                    felix_core::check_scoped_canonical_core(&gt, &CoreContext::empty(), &deep_not)
                        .expect("50k deep Not must type-check");
                let checked_diff = felix_core::check_scoped_canonical_core(
                    &gt,
                    &CoreContext::empty(),
                    &deep_not_diff,
                )
                .expect("50k deep Not(Falsum) must type-check");

                // 1. Tight budget on `beta_normalize_checked` must return `LimitExhausted`, never crash.
                let tight = ConversionLimit::new(20_000);
                let limited = beta_normalize_checked(&recovery, tight, &checked);
                assert_eq!(
                    limited.result(),
                    &Err(ConversionFailure::LimitExhausted(tight))
                );

                // 2. Sufficient budget on `beta_normalize_checked` must succeed cleanly.
                let ample = ConversionLimit::new(10_000_000);
                let norm = beta_normalize_checked(&recovery, ample, &checked);
                let normalized = norm
                    .into_result()
                    .expect("50k deep beta_normalize_checked must succeed with ample budget");
                assert_eq!(normalized.term(), checked.term());

                // 3. `convertible_checked` comparing two distinct 50k-deep terms forces full
                //    `compare_values`/`compare_suspensions` traversal without stack overflow.
                let cmp = convertible_checked(&gt, ample, &checked, &checked_diff);
                assert_eq!(cmp.result(), &Ok(ConversionDecision::NotConvertible));

                // 4. `residualize_head_checked` exercises iterative `materialize_term`.
                let resid = residualize_head_checked(&recovery, ample, &checked);
                assert!(resid.result().is_ok());

                // 5. `prepare_implication_spine_checked` exercises iterative spine walking
                //    and iterative `Environment` drop on a 5,000-binder chain.
                let spine_depth = 5_000usize;
                let mut spine_term = CanonicalTerm::Truth;
                for _ in 0..spine_depth {
                    spine_term = CanonicalTerm::forall(
                        CoreType::Set,
                        CanonicalTerm::imp(CanonicalTerm::Truth, spine_term),
                    );
                }
                let checked_spine = felix_core::check_scoped_canonical_core(
                    &gt,
                    &CoreContext::empty(),
                    &spine_term,
                )
                .expect("deep spine must type-check");
                let prepared = prepare_implication_spine_checked(&recovery, ample, &checked_spine)
                    .into_result()
                    .expect("deep implication spine preparation must succeed");
                assert_eq!(prepared.steps().len(), 2 * spine_depth);
            })
            .expect("spawn bounded-stack test thread");
        handle
            .join()
            .expect("deep kernel conversion must not overflow stack");
    }

    #[test]
    fn eliminate_void_preserves_shared_proof_dag_and_conversion_witness_checks_source() {
        use felix_core::GlobalTyping;
        use std::convert::Infallible;

        let foundation = checked_foundation().unwrap();
        let void_gt = GlobalTyping::from_lookup(|_: &Infallible| None);
        let root_void = ProofContext::root(foundation.clone(), void_gt);

        // Build an 8-layer shared conjunction DAG: 256 leaves / 766 tree nodes if expanded,
        // but only 9 unique derivation nodes when Arc sharing is preserved.
        let mut cur = truth_introduction_proof(&root_void).unwrap();
        for _ in 0..8 {
            cur = conjunction_introduction_proof(cur.clone(), cur).unwrap();
        }
        let lifted = cur.derivation().eliminate_void::<u32>();

        let target_gt = GlobalTyping::from_lookup(|_: &u32| None);
        // Tight node limit (30 << 766) must succeed iff `eliminate_void` preserved DAG sharing.
        let replayed = replay_derivation_with_limits(
            &foundation,
            &target_gt,
            &[],
            &CoreContext::empty(),
            &[],
            &lifted,
            KernelReplayLimits::new(30, 20),
        )
        .expect("eliminate_void must preserve shared DAG so tight replay budget succeeds");
        assert_eq!(replayed.core_type(), &CoreType::Prop);

        // `conversion_proof_from_witness` must succeed for a matching proof statement and
        // reject a proof whose statement does not match `witness.source()`.
        let root = ProofContext::root(foundation.clone(), target_gt.clone());
        let id_app_truth = CanonicalTerm::app(
            CanonicalTerm::lam(CoreType::Prop, CanonicalTerm::Bound(0)),
            CanonicalTerm::Truth,
        );
        let lhs_sc = root.scoped_term(&id_app_truth).unwrap();
        let rhs_sc = root.scoped_term(&CanonicalTerm::Truth).unwrap();
        let wit_rep = witness_conversion_checked(
            &target_gt,
            PRODUCTION_CONVERSION_OPERATION_LIMIT,
            &rhs_sc,
            &lhs_sc,
        );
        let ConversionWitnessResult::Convertible(witness) = wit_rep.into_result().unwrap() else {
            panic!("Truth and (\\x. x) Truth must be convertible");
        };
        let truth_pf = truth_introduction_proof(&root).unwrap();
        let conv_pf = conversion_proof_from_witness(truth_pf, &witness)
            .expect("matching proof and conversion witness must build conversion proof");
        assert_eq!(conv_pf.statement(), &lhs_sc);

        let wrong_ctx = root.extend_hypothesis(lhs_sc.clone());
        let wrong_pf = hypothesis_proof(&wrong_ctx, HypothesisIx(0)).unwrap();
        assert!(
            conversion_proof_from_witness(wrong_pf, &witness).is_err(),
            "conversion_proof_from_witness must reject a proof whose statement != witness.source()"
        );
    }

    #[test]
    fn p3_tcb_kernel_derivation_iterative_drop_and_dag_partial_eq() {
        let handle = std::thread::Builder::new()
            .name("p3-tcb-derivation-drop-and-eq".into())
            .stack_size(2 * 1024 * 1024)
            .spawn(|| {
                let foundation = checked_foundation().unwrap();
                let gt = empty_global_typing();
                let root = ProofContext::root(foundation, gt);

                // 1. 15,000-deep derivation chain must drop cleanly on a 2 MiB stack.
                let mut chain = truth_introduction_proof(&root).unwrap();
                let truth_sc = root.scoped_term(&CanonicalTerm::Truth).unwrap();
                for _ in 0..15_000 {
                    let pair = conjunction_introduction_proof(
                        chain,
                        truth_introduction_proof(&root).unwrap(),
                    )
                    .unwrap();
                    chain = conjunction_left_proof(pair).unwrap();
                }
                assert_eq!(chain.statement(), &truth_sc);
                drop(chain);

                // 2. Two independent 60-level exponential shared DAGs (2^60 paths) must compare
                //    in O(depth) time via DAG-memoized `PartialEq`.
                let mut dag_a = truth_introduction_proof(&root).unwrap();
                let mut dag_b = truth_introduction_proof(&root).unwrap();
                let mut dag_diff = {
                    let t = truth_introduction_proof(&root).unwrap();
                    let p = conjunction_introduction_proof(t.clone(), t).unwrap();
                    conjunction_left_proof(p).unwrap()
                };
                for _ in 0..60 {
                    dag_a = conjunction_introduction_proof(dag_a.clone(), dag_a).unwrap();
                    dag_b = conjunction_introduction_proof(dag_b.clone(), dag_b).unwrap();
                    dag_diff = conjunction_introduction_proof(dag_diff.clone(), dag_diff).unwrap();
                }
                assert_eq!(dag_a.derivation(), dag_b.derivation());
                assert_ne!(dag_a.derivation(), dag_diff.derivation());
            })
            .expect("spawn 2 MiB stack thread");
        handle.join().expect(
            "KernelDerivation iterative Drop and DAG PartialEq must succeed on 2 MiB stack",
        );
    }

    #[test]
    fn r1_group1_conversion_env_drop_and_replay_dag_sharing() {
        let handle = std::thread::Builder::new()
            .name("r1-g1-kernel-env-drop-and-dag".into())
            .stack_size(2 * 1024 * 1024)
            .spawn(|| {
                let foundation = checked_foundation().unwrap();
                let gt = empty_global_typing();
                let root = ProofContext::root(foundation.clone(), gt.clone());

                // 1. G1-1: Deep beta-reduction chain building singly-owned `Environment` ->
                //    `TypedSuspension` -> `Environment` chain via Church-style step `S`:
                //    `S = \f:(Prop->Prop). \x:Prop. f x`, `T_0 = \x:Prop. x`, `T_{k+1} = S T_k`,
                //    evaluating `T_n Truth` against `Truth` on a 2 MiB stack!
                let p_to_p = CoreType::arrow(CoreType::Prop, CoreType::Prop);
                let step_fn = CanonicalTerm::lam(
                    p_to_p,
                    CanonicalTerm::lam(
                        CoreType::Prop,
                        CanonicalTerm::app(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                    ),
                );
                let mut chain_fn = CanonicalTerm::lam(CoreType::Prop, CanonicalTerm::Bound(0));
                for _ in 0..12_000 {
                    chain_fn = CanonicalTerm::app(step_fn.clone(), chain_fn);
                }
                let lhs = CanonicalTerm::app(chain_fn, CanonicalTerm::Truth);
                let lhs_sc = root.scoped_term(&lhs).unwrap();
                let rhs_sc = root.scoped_term(&CanonicalTerm::Truth).unwrap();
                let cmp = convertible_checked(
                    &gt,
                    PRODUCTION_CONVERSION_OPERATION_LIMIT,
                    &lhs_sc,
                    &rhs_sc,
                );
                assert_eq!(cmp.result(), &Ok(ConversionDecision::Convertible));

                // 2. G1-2: 3-node proof over a 50-level diamond DAG (2^50 tree paths) must
                //    replay under tight `KernelReplayLimits::new(10, 10)` in O(V) without OOM!
                let mut d50 = CanonicalTerm::Truth;
                for _ in 0..50 {
                    d50 = CanonicalTerm::and(d50.clone(), d50);
                }
                let d50_sc = root.scoped_term(&d50).unwrap();
                let ctx_imp = root.extend_hypothesis(d50_sc.clone());
                let ctx_fa = ctx_imp.extend_binder(CoreType::Set);
                let inner = truth_introduction_proof(&ctx_fa).unwrap();
                let fa = forall_introduction_proof(&ctx_imp, CoreType::Set, inner).unwrap();
                let imp = implication_introduction_proof(d50_sc, fa).unwrap();
                let goal_closed = imp.statement().close().unwrap();
                let replayed = replay_closed_derivation_with_limits(
                    &foundation,
                    &gt,
                    &[],
                    imp.derivation(),
                    &goal_closed,
                    KernelReplayLimits::new(10, 10),
                )
                .expect("3-node replay over 50-level DAG must stay O(V) and succeed");
                assert_eq!(replayed, goal_closed);

                // 3. G1-2: 50 chained instantiations over `PairSet x x` preserve Arc sharing!
                let pair_self = CanonicalTerm::app(
                    CanonicalTerm::app(
                        CanonicalTerm::Intrinsic(felix_core::CoreIntrinsicTag::PairSet),
                        CanonicalTerm::Bound(0),
                    ),
                    CanonicalTerm::Bound(0),
                );
                let mut cur_term: CanonicalTerm<std::convert::Infallible> =
                    CanonicalTerm::Intrinsic(felix_core::CoreIntrinsicTag::Empty);
                for _ in 0..50 {
                    cur_term = felix_core::instantiate_canonical(&cur_term, &pair_self);
                }
                let checked_pair_dag = root.scoped_term(&cur_term).unwrap();
                assert_eq!(checked_pair_dag.core_type(), &CoreType::Set);
            })
            .expect("spawn 2 MiB stack thread");
        handle.join().unwrap();
    }

    #[test]
    fn r2_group1_kernel_conversion_replay_weakening_and_debug() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        use std::sync::Arc;

        let foundation = checked_foundation().unwrap();
        let void_gt = empty_global_typing();
        let root = ProofContext::root(foundation.clone(), void_gt.clone());

        // 1. R2-G1-1: Interior-mutable GlobalTyping caught by conversion and derivation replay!
        let flips = Arc::new(AtomicUsize::new(0));
        let flips_c = Arc::clone(&flips);
        let gt_mut = felix_core::GlobalTyping::from_lookup(move |g: &u32| {
            if *g == 0 {
                let n = flips_c.fetch_add(1, Ordering::SeqCst);
                if n == 0 {
                    Some(CoreType::Set)
                } else {
                    Some(CoreType::Prop)
                }
            } else {
                None
            }
        });
        let gt_set =
            felix_core::GlobalTyping::from_lookup(|g: &u32| (*g == 0).then_some(CoreType::Set));
        let gt_prop =
            felix_core::GlobalTyping::from_lookup(|g: &u32| (*g == 0).then_some(CoreType::Prop));
        let t_set = check_scoped_canonical_core(
            &gt_set,
            &CoreContext::empty(),
            &CanonicalTerm::eq_term(
                CoreType::Set,
                CanonicalTerm::Global(0),
                CanonicalTerm::Global(0),
            ),
        )
        .unwrap();
        let t_prop =
            check_scoped_canonical_core(&gt_prop, &CoreContext::empty(), &CanonicalTerm::Global(0))
                .unwrap();
        // Flip between admitting left (Set) and right (Prop) in convertible_checked!
        flips.store(0, Ordering::SeqCst);
        let conv_flip = convertible_checked(
            &gt_mut,
            PRODUCTION_CONVERSION_OPERATION_LIMIT,
            &t_set,
            &t_prop,
        );
        assert!(conv_flip.result().is_err());

        // 2. R2-G1-2: 2,000-arg beta application spine runs in O(N) without O(N^2) copy blowup.
        let n_args = 2_000usize;
        let mut lam = CanonicalTerm::Bound(0);
        for _ in 0..n_args {
            lam = CanonicalTerm::lam(CoreType::Prop, lam);
        }
        let mut applied = lam;
        for _ in 0..n_args {
            applied = CanonicalTerm::app(applied, CanonicalTerm::Truth);
        }
        let app_sc = root.scoped_term(&applied).unwrap();
        let truth_sc = root.scoped_term(&CanonicalTerm::Truth).unwrap();
        let conv = convertible_checked(
            &void_gt,
            PRODUCTION_CONVERSION_OPERATION_LIMIT,
            &app_sc,
            &truth_sc,
        );
        assert_eq!(conv.result(), &Ok(ConversionDecision::Convertible));

        // 3. R2-G1-3: 256 nested hypotheses + 256 nested binders with shared DAG premise
        //    replays cleanly in O(nodes) memory without eager quadratic shifting OOM,
        //    and lazy hypothesis lookup at innermost scope still verifies exact indices!
        let mut dag_prem = CanonicalTerm::Truth;
        for _ in 0..30 {
            dag_prem = CanonicalTerm::and(dag_prem.clone(), dag_prem);
        }
        let dag_prem_sc = root.scoped_term(&dag_prem).unwrap();
        let mut ctx_stack = vec![root.clone()];
        for _ in 0..256 {
            let next = ctx_stack
                .last()
                .unwrap()
                .extend_hypothesis(dag_prem_sc.clone());
            ctx_stack.push(next);
        }
        let mut binder_ctxs = vec![ctx_stack.last().unwrap().clone()];
        for _ in 0..256 {
            let next = binder_ctxs.last().unwrap().extend_binder(CoreType::Set);
            binder_ctxs.push(next);
        }
        // Use the outermost hypothesis (index 255) beneath 256 binders!
        let mut built = hypothesis_proof(binder_ctxs.last().unwrap(), HypothesisIx(255)).unwrap();
        for prev_ctx in binder_ctxs[..256].iter().rev() {
            built = forall_introduction_proof(prev_ctx, CoreType::Set, built).unwrap();
        }
        for _ in 0..256 {
            built = implication_introduction_proof(dag_prem_sc.clone(), built).unwrap();
        }
        let goal = built.statement().close().unwrap();
        let replayed = replay_closed_derivation_with_limits(
            &foundation,
            &void_gt,
            &[],
            built.derivation(),
            &goal,
            KernelReplayLimits::new(50_000, 1_024),
        )
        .expect("256 hyps + 256 binders lazy replay must succeed cleanly");
        assert_eq!(replayed, goal);

        // 4. R2-G1-4: weaken_hypotheses at cutoff == usize::MAX never panics or wraps!
        let hyp0_ctx = root.extend_hypothesis(truth_sc.clone());
        let hyp0_proof = hypothesis_proof(&hyp0_ctx, HypothesisIx(0)).unwrap();
        let imp_proof = implication_introduction_proof(truth_sc.clone(), hyp0_proof).unwrap();
        let weakened = imp_proof.derivation().weaken_hypotheses(1, usize::MAX);
        assert_eq!(&weakened, imp_proof.derivation());

        // 5. R2-G1-5: 15,000-deep KernelDerivation `fmt::Debug` on tight 512 KiB stack!
        let handle = std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(move || {
                let foundation = checked_foundation().unwrap();
                let gt = empty_global_typing();
                let ctx = ProofContext::root(foundation, gt);
                let truth = ctx.scoped_term(&CanonicalTerm::Truth).unwrap();
                let mut cur = truth_introduction_proof(&ctx).unwrap();
                for _ in 0..15_000 {
                    cur = implication_introduction_proof(truth.clone(), cur).unwrap();
                }
                let dbg = format!("{:?}", cur.derivation());
                assert!(dbg.contains("<...>"));
            })
            .expect("spawn 512 KiB stack thread");
        handle.join().unwrap();
    }

    #[test]
    fn r3_group1_kernel_replay_limits_and_conversion_witness_evidence() {
        let foundation = checked_foundation().unwrap();
        let gt = felix_core::GlobalTyping::from_lookup(|g: &u32| match *g {
            1 => Some(CoreType::Prop),
            2 => Some(CoreType::Set),
            _ => None,
        });
        let root = ProofContext::root(foundation.clone(), gt.clone());

        // 1. R3-G1-2: 1-node `EqualityReflexivity` over a 10,000-node term MUST hit
        //    `NodeLimitExceeded { limit: 1 }` under `KernelReplayLimits::new(1, 4)`!
        let mut big: CanonicalTerm<u32> = CanonicalTerm::Truth;
        for _ in 0..10_000 {
            big = CanonicalTerm::not(big);
        }
        let big_sc = root.scoped_term(&big).unwrap();
        let refl_proof = equality_reflexivity_proof(big_sc).unwrap();
        let refl_goal = refl_proof.statement().close().unwrap();
        let err = replay_closed_derivation_with_limits(
            &foundation,
            &gt,
            &[],
            refl_proof.derivation(),
            &refl_goal,
            KernelReplayLimits::new(1, 4),
        )
        .expect_err("R3-G1-2: 1-node proof over 10,000-node term must exceed tight replay limits");
        assert_eq!(err, DerivationReplayError::NodeLimitExceeded { limit: 1 });

        // 2. R3-G1-2: Oversized mismatched `expected_goal` MUST also hit `NodeLimitExceeded`!
        let tiny_proof = truth_introduction_proof(&root).unwrap();
        let big_goal = felix_core::check_canonical_core(&gt, &big).unwrap();
        let goal_err = replay_closed_derivation_with_limits(
            &foundation,
            &gt,
            &[],
            tiny_proof.derivation(),
            &big_goal,
            KernelReplayLimits::new(1, 4),
        )
        .expect_err("R3-G1-2: oversized mismatched expected_goal must exceed tight replay limits");
        assert_eq!(
            goal_err,
            DerivationReplayError::NodeLimitExceeded { limit: 1 }
        );

        // 3. R3-G1-2 positive: 40-level alternating-binder closed DAG `f_40` replays in O(V)!
        let mut f40: CanonicalTerm<u32> = CanonicalTerm::Global(1);
        for _ in 0..40 {
            let a = CanonicalTerm::forall(CoreType::Set, f40.clone());
            let b = CanonicalTerm::forall(CoreType::Prop, f40);
            f40 = CanonicalTerm::and(a, b);
        }
        let f40_sc = root.scoped_term(&f40).unwrap();
        let ctx_imp = root.extend_hypothesis(f40_sc.clone());
        let hyp0 = hypothesis_proof(&ctx_imp, HypothesisIx(0)).unwrap();
        let imp = implication_introduction_proof(f40_sc, hyp0).unwrap();
        let f40_goal = imp.statement().close().unwrap();
        let replayed = replay_closed_derivation_with_limits(
            &foundation,
            &gt,
            &[],
            imp.derivation(),
            &f40_goal,
            KernelReplayLimits::new(10, 10),
        )
        .expect("R3-G1-2 positive: 40-level alternating-binder DAG proof must replay in O(V)");
        assert_eq!(replayed, f40_goal);

        // 4. R3-G1-4: `witness_conversion_checked` seals admitted `source` & `target` carrying
        //    the `global_typing` evidence verified during conversion!
        let g1_term = CanonicalTerm::Global(1u32);
        let beta_g1 = CanonicalTerm::app(
            CanonicalTerm::lam(CoreType::Prop, CanonicalTerm::Bound(0)),
            g1_term.clone(),
        );
        let lhs_sc = check_scoped_canonical_core(&gt, &CoreContext::empty(), &beta_g1).unwrap();
        let rhs_sc = check_scoped_canonical_core(&gt, &CoreContext::empty(), &g1_term).unwrap();
        let w = witness_conversion_checked(
            &gt,
            PRODUCTION_CONVERSION_OPERATION_LIMIT,
            &lhs_sc,
            &rhs_sc,
        )
        .into_result()
        .expect("witness_conversion_checked must succeed");
        match w {
            ConversionWitnessResult::Convertible(conv) => {
                assert_eq!(
                    conv.source().global_type_entries(),
                    &[(1u32, CoreType::Prop)]
                );
                assert_eq!(
                    conv.target().global_type_entries(),
                    &[(1u32, CoreType::Prop)]
                );
            }
            ConversionWitnessResult::NotConvertible => panic!("expected Convertible"),
        }
    }

    #[test]
    fn r4_group1_kernel_snapshot_confusion_and_budgeted_replay() {
        use felix_core::GlobalTyping;

        let foundation = checked_foundation().unwrap();
        let gt_a = GlobalTyping::from_lookup(|g: &u32| match *g {
            0 => Some(CoreType::arrow(CoreType::Set, CoreType::Prop)),
            1 => Some(CoreType::Set),
            2 => Some(CoreType::arrow(CoreType::Set, CoreType::Set)),
            3 => Some(CoreType::Set),
            _ => None,
        });
        let gt_b = GlobalTyping::from_lookup(|g: &u32| match *g {
            0 => Some(CoreType::arrow(CoreType::Prop, CoreType::Prop)),
            1 => Some(CoreType::Prop),
            2 => Some(CoreType::arrow(CoreType::Prop, CoreType::Set)),
            3 => Some(CoreType::Prop),
            _ => None,
        });
        let p_term = CanonicalTerm::app(CanonicalTerm::Global(0u32), CanonicalTerm::Global(1u32));
        let p_a = check_scoped_canonical_core(&gt_a, &CoreContext::empty(), &p_term).unwrap();
        let p_b = check_scoped_canonical_core(&gt_b, &CoreContext::empty(), &p_term).unwrap();
        assert_eq!(p_a, p_b, "syntactic equality omits global_types");

        // 1. R4-G1-3: `conversion_proof_from_witness` rejects cross-snapshot BuiltProof!
        let beta_p = CanonicalTerm::app(
            CanonicalTerm::lam(CoreType::Prop, CanonicalTerm::Bound(0)),
            p_term.clone(),
        );
        let beta_p_a = check_scoped_canonical_core(&gt_a, &CoreContext::empty(), &beta_p).unwrap();
        let ConversionWitnessResult::Convertible(witness_a) = witness_conversion_checked(
            &gt_a,
            PRODUCTION_CONVERSION_OPERATION_LIMIT,
            &p_a,
            &beta_p_a,
        )
        .into_result()
        .unwrap() else {
            panic!("expected convertible under gt_a");
        };
        let p_b_frozen = p_b.close().unwrap();
        let ctx_b = ProofContext::root(foundation.clone(), gt_b.clone());
        let proof_b = imported_proof(&ctx_b, ImportIx(0), &p_b_frozen);
        assert_eq!(
            conversion_proof_from_witness(proof_b, &witness_a).unwrap_err(),
            ProofBuildError::NotConvertible,
            "R4-G1-3: cross-snapshot witness must be rejected"
        );
        // Positive: matching snapshot succeeds.
        let p_a_frozen = p_a.close().unwrap();
        let ctx_a = ProofContext::root(foundation.clone(), gt_a.clone());
        let proof_a = imported_proof(&ctx_a, ImportIx(0), &p_a_frozen);
        assert!(conversion_proof_from_witness(proof_a, &witness_a).is_ok());

        // 2. R4-G1-3: Multi-premise semantics rules reject cross-snapshot premises!
        let imp_a = check_scoped_canonical_core(
            &gt_a,
            &CoreContext::empty(),
            &CanonicalTerm::imp(p_term.clone(), CanonicalTerm::Falsum),
        )
        .unwrap();
        let not_a = check_scoped_canonical_core(
            &gt_a,
            &CoreContext::empty(),
            &CanonicalTerm::not(p_term.clone()),
        )
        .unwrap();
        let eq_a = check_scoped_canonical_core(
            &gt_a,
            &CoreContext::empty(),
            &CanonicalTerm::eq_term(CoreType::Prop, p_term.clone(), CanonicalTerm::Falsum),
        )
        .unwrap();
        assert!(implication_elimination(&imp_a, &p_b).is_err());
        assert!(counted_implication_elimination(1000, &imp_a, &p_b)
            .0
            .is_err());
        assert!(equality_modus_ponens(&eq_a, &p_b).is_err());
        assert!(counted_equality_modus_ponens(1000, &eq_a, &p_b).0.is_err());
        assert!(negation_elimination(&gt_a, &p_b, &not_a).is_err());
        // Positive under matching snapshot.
        assert!(implication_elimination(&imp_a, &p_a).is_ok());
        assert!(equality_modus_ponens(&eq_a, &p_a).is_ok());
        assert!(negation_elimination(&gt_a, &p_a, &not_a).is_ok());

        // 3. R4-G1-3: `set_lfp_fixed` rejects cross-snapshot `monotone_premise`!
        let empty_a = check_scoped_canonical_core(
            &gt_a,
            &CoreContext::empty(),
            &CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty),
        )
        .unwrap();
        let empty_b = check_scoped_canonical_core(
            &gt_b,
            &CoreContext::empty(),
            &CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty),
        )
        .unwrap();
        let op_term = CanonicalTerm::lam(
            CoreType::Set,
            CanonicalTerm::app(CanonicalTerm::Global(2u32), CanonicalTerm::Global(3u32)),
        );
        let op_a = check_scoped_canonical_core(&gt_a, &CoreContext::empty(), &op_term).unwrap();
        let op_b = check_scoped_canonical_core(&gt_b, &CoreContext::empty(), &op_term).unwrap();
        let mono_b = bounded_mono_proposition(&gt_b, &empty_b, &op_b).unwrap();
        assert!(
            set_lfp_fixed(&foundation, &gt_a, &empty_a, &op_a, &mono_b).is_err(),
            "R4-G1-3: set_lfp_fixed must reject cross-snapshot monotone premise"
        );
        let mono_a = bounded_mono_proposition(&gt_a, &empty_a, &op_a).unwrap();
        assert!(set_lfp_fixed(&foundation, &gt_a, &empty_a, &op_a, &mono_a).is_ok());

        // 4. R4-G1-4: Replay with tight limits handles closed DAG shift in O(V) AND
        //    meters ForallElimination / open-arg shifting against `KernelReplayLimits`!
        let gt_empty = GlobalTyping::from_lookup(|_: &u32| None);
        let mut tk: CanonicalTerm<u32> = CanonicalTerm::Truth;
        for _ in 0..2_500 {
            tk = CanonicalTerm::and(CanonicalTerm::forall(CoreType::Set, tk.clone()), tk);
        }
        let tk_sc = check_scoped_canonical_core(&gt_empty, &CoreContext::empty(), &tk).unwrap();
        let ctx_empty = ProofContext::root(foundation.clone(), gt_empty.clone());
        let ctx_hyp = ctx_empty.extend_hypothesis(tk_sc.clone());
        let ctx_inner = ctx_hyp.extend_binder(CoreType::Set);
        let use_hyp = hypothesis_proof(&ctx_inner, HypothesisIx(0)).unwrap();
        let forall_tk = forall_introduction_proof(&ctx_hyp, CoreType::Set, use_hyp).unwrap();
        let imp_tk = implication_introduction_proof(tk_sc, forall_tk).unwrap();
        let goal_tk = imp_tk.statement().close().unwrap();
        // Because `shift_canonical` short-circuits closed DAGs in O(V), this succeeds fast
        // under linear budget (128,000 << k^2 = 3,126,250) without O(k^2) node allocation!
        let replayed_tk = replay_closed_derivation_with_limits(
            &foundation,
            &gt_empty,
            &[],
            imp_tk.derivation(),
            &goal_tk,
            KernelReplayLimits::new(500, 10),
        )
        .expect("R4-G1-4: closed DAG hypothesis shift must succeed in O(V)");
        assert_eq!(replayed_tk, goal_tk);

        // Now test an OPEN argument substituted across many distinct binder depths under tight
        // limits: `ForallElimination` must fail closed with `NodeLimitExceeded` rather than
        // bypassing limits!
        let mut open_arg: CanonicalTerm<u32> = CanonicalTerm::Bound(0);
        for _ in 0..200 {
            open_arg = CanonicalTerm::not(open_arg);
        }
        let mut big_body: CanonicalTerm<u32> = CanonicalTerm::Bound(200);
        for d in (1..=200).rev() {
            big_body = CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::and(CanonicalTerm::Bound(d), big_body),
            );
        }
        let hyp_open_term = CanonicalTerm::forall(CoreType::Prop, big_body);
        let ctx_x = ctx_empty.extend_binder(CoreType::Prop);
        let hyp_open_sc =
            check_scoped_canonical_core(&gt_empty, ctx_x.types(), &hyp_open_term).unwrap();
        let arg_open_sc = check_scoped_canonical_core(&gt_empty, ctx_x.types(), &open_arg).unwrap();
        let ctx_xh = ctx_x.extend_hypothesis(hyp_open_sc.clone());
        let h0 = hypothesis_proof(&ctx_xh, HypothesisIx(0)).unwrap();
        let elim = forall_elimination_proof(h0, arg_open_sc).unwrap();
        let imp_open = implication_introduction_proof(hyp_open_sc, elim).unwrap();
        let closed_open = forall_introduction_proof(&ctx_empty, CoreType::Prop, imp_open).unwrap();
        let closed_open_goal = closed_open.statement().close().unwrap();
        // With tiny `maximum_nodes = 10` (`admission_remaining = 2,560`), `ForallElimination`
        // must exhaust budget and return `NodeLimitExceeded`!
        let err = replay_closed_derivation_with_limits(
            &foundation,
            &gt_empty,
            &[],
            closed_open.derivation(),
            &closed_open_goal,
            KernelReplayLimits::new(10, 10),
        )
        .expect_err("R4-G1-4: budgeted ForallElimination must fail closed under tight limits");
        assert!(
            matches!(err, DerivationReplayError::NodeLimitExceeded { .. }),
            "expected NodeLimitExceeded, got {err:?}"
        );
    }

    #[test]
    fn r5_group1_replay_goal_globals_conv_budget_hyp_dag_and_proof_guards() {
        let foundation = checked_foundation().unwrap();
        let gt_set =
            felix_core::GlobalTyping::from_lookup(|g: &u32| (*g == 0).then_some(CoreType::Set));
        let gt_prop =
            felix_core::GlobalTyping::from_lookup(|g: &u32| (*g == 0).then_some(CoreType::Prop));
        let gt_empty = felix_core::GlobalTyping::from_lookup(|_: &u32| None);

        // 1. R5-G1-1: `replay_closed_derivation_with_limits` rejects an `expected_goal`
        //    carrying poisoned sealed globals even when `closed == *expected_goal`!
        let g0_set =
            check_scoped_canonical_core(&gt_set, &CoreContext::empty(), &CanonicalTerm::Global(0))
                .unwrap();
        let truth_set =
            check_scoped_canonical_core(&gt_set, &CoreContext::empty(), &CanonicalTerm::Truth)
                .unwrap();
        let poisoned_goal = felix_core::scoped_with_merged_globals(&truth_set, &[&g0_set])
            .unwrap()
            .close()
            .unwrap();
        let ctx_prop = ProofContext::root(foundation.clone(), gt_prop.clone());
        let truth_proof = truth_introduction_proof(&ctx_prop).unwrap();
        for bad_gt in [&gt_prop, &gt_empty] {
            let err = replay_closed_derivation(
                &foundation,
                bad_gt,
                &[],
                truth_proof.derivation(),
                &poisoned_goal,
            )
            .expect_err("R5-G1-1: replay_closed_derivation must reject incompatible goal globals");
            assert!(matches!(err, DerivationReplayError::TermAdmissionFailed(_)));
        }
        // Compatible `gt_set` succeeds cleanly.
        assert!(replay_closed_derivation(
            &foundation,
            &gt_set,
            &[],
            truth_proof.derivation(),
            &poisoned_goal,
        )
        .is_ok());

        // 2. R5-G1-4: Cumulative `ConvertJudgement` cost is metered against replay limits.
        let void_gt = empty_global_typing();
        let root_void = ProofContext::root(foundation.clone(), void_gt.clone());
        // Build a non-trivial beta redex whose conversion cost is > 200 units.
        let mut nested_redex = CanonicalTerm::Truth;
        for _ in 0..80 {
            nested_redex = CanonicalTerm::app(
                CanonicalTerm::lam(CoreType::Prop, CanonicalTerm::Bound(0)),
                nested_redex,
            );
        }
        let redex_sc = root_void.scoped_term(&nested_redex).unwrap();
        let truth_sc = root_void.scoped_term(&CanonicalTerm::Truth).unwrap();
        let mut p = truth_introduction_proof(&root_void).unwrap();
        for _ in 0..4 {
            p = conversion_proof(&root_void, p, redex_sc.clone()).unwrap();
            p = conversion_proof(&root_void, p, truth_sc.clone()).unwrap();
        }
        let goal_truth = truth_sc.close().unwrap();
        // With tight `maximum_nodes = 15` (`admission_budget = 3,840`), repeated heavy
        // conversions exceed budget and fail closed with `NodeLimitExceeded`!
        let conv_err = replay_closed_derivation_with_limits(
            &foundation,
            &void_gt,
            &[],
            p.derivation(),
            &goal_truth,
            KernelReplayLimits::new(15, 32),
        )
        .expect_err("R5-G1-4: cumulative ConvertJudgement cost must respect replay budget");
        assert!(
            matches!(conv_err, DerivationReplayError::NodeLimitExceeded { .. }),
            "expected NodeLimitExceeded, got {conv_err:?}"
        );
        // Adequate budget replays cleanly.
        assert!(replay_closed_derivation_with_limits(
            &foundation,
            &void_gt,
            &[],
            p.derivation(),
            &goal_truth,
            KernelReplayLimits::new(200, 32),
        )
        .is_ok());

        // 3. R5-G1-5: 40-level alternating `ImplicationIntroduction`/`ConjunctionIntroduction`
        //    closed derivation DAG finishes `weaken_hypotheses` and
        //    `used_imports_and_external_hypotheses` in O(V) microseconds!
        let imp_fact = truth_sc.close().unwrap();
        let mut dag_proof = imported_proof(&root_void, ImportIx(7), &imp_fact);
        for _ in 0..40 {
            let imp_step =
                implication_introduction_proof(truth_sc.clone(), dag_proof.weaken_hypotheses(1))
                    .unwrap();
            let conj_step = conjunction_introduction_proof(imp_step, dag_proof.clone()).unwrap();
            dag_proof = conjunction_right_proof(conj_step).unwrap();
        }
        let weakened_dag = dag_proof.derivation().weaken_hypotheses(3, 0);
        assert_eq!(weakened_dag, *dag_proof.derivation());
        let (used_imps, used_hyps) = dag_proof
            .derivation()
            .used_imports_and_external_hypotheses();
        assert_eq!(used_imps, std::collections::BTreeSet::from([ImportIx(7)]));
        assert!(used_hyps.is_empty());

        // 4. R5-G1-6: `conversion_proof_from_witness` rejects non-Prop witnesses and
        //    preserves `proof.statement()` global_types; `hypothesis_proof` rejects
        //    non-Prop and context-mismatched hypotheses!
        let non_prop_ctx = ProofContext::scoped(
            foundation.clone(),
            gt_set.clone(),
            CoreContext::empty(),
            vec![g0_set.clone()],
        );
        assert!(matches!(
            hypothesis_proof(&non_prop_ctx, HypothesisIx(0)),
            Err(ProofBuildError::Semantics(
                KernelSemanticsError::ExpectedProposition(CoreType::Set)
            ))
        ));
        let wrong_ctx_hyp = check_scoped_canonical_core(
            &gt_set,
            &CoreContext::empty().push(CoreType::Set),
            &CanonicalTerm::Truth,
        )
        .unwrap();
        let bad_ctx = ProofContext::scoped(
            foundation.clone(),
            gt_set.clone(),
            CoreContext::empty(),
            vec![wrong_ctx_hyp],
        );
        assert!(matches!(
            hypothesis_proof(&bad_ctx, HypothesisIx(0)),
            Err(ProofBuildError::Semantics(
                KernelSemanticsError::ContextMismatch(_, _)
            ))
        ));

        // `conversion_proof_from_witness` preserves sealed global_types from `proof.statement()`
        // when `witness` itself was created from a global-free `Truth -> (λp.p) Truth`!
        let truth_set_frozen = truth_with_g0_proof_check(&foundation, &gt_set, &g0_set);
        let id_truth = CanonicalTerm::app(
            CanonicalTerm::lam(CoreType::Prop, CanonicalTerm::Bound(0)),
            CanonicalTerm::Truth,
        );
        let id_truth_sc =
            check_scoped_canonical_core(&gt_set, &CoreContext::empty(), &id_truth).unwrap();
        let clean_truth_sc =
            check_scoped_canonical_core(&gt_set, &CoreContext::empty(), &CanonicalTerm::Truth)
                .unwrap();
        let ConversionWitnessResult::Convertible(witness) = witness_conversion_checked(
            &gt_set,
            PRODUCTION_CONVERSION_OPERATION_LIMIT,
            &clean_truth_sc,
            &id_truth_sc,
        )
        .into_result()
        .unwrap() else {
            panic!("expected convertible");
        };
        let converted = conversion_proof_from_witness(truth_set_frozen, &witness).unwrap();
        assert_eq!(
            converted.statement().global_type_entries(),
            &[(0, CoreType::Set)],
            "R5-G1-6: conversion_proof_from_witness must preserve proof statement global_types"
        );
        // Non-Prop witness (even matching a non-Prop imported_proof) must be rejected.
        let non_prop_imp = imported_proof(
            &ProofContext::root(foundation.clone(), gt_set.clone()),
            ImportIx(0),
            &g0_set.close().unwrap(),
        );
        let ConversionWitnessResult::Convertible(set_witness) = witness_conversion_checked(
            &gt_set,
            PRODUCTION_CONVERSION_OPERATION_LIMIT,
            &g0_set,
            &g0_set,
        )
        .into_result()
        .unwrap() else {
            panic!("expected convertible set term");
        };
        assert_eq!(
            conversion_proof_from_witness(non_prop_imp, &set_witness),
            Err(ProofBuildError::NotConvertible)
        );
    }

    fn truth_with_g0_proof_check(
        foundation: &felix_core::CheckedFoundation,
        gt_set: &felix_core::GlobalTyping<u32>,
        g0_set: &felix_core::ScopedCheckedCore<u32>,
    ) -> BuiltProof<u32> {
        let ctx = ProofContext::root(foundation.clone(), gt_set.clone());
        let truth_clean =
            check_scoped_canonical_core(gt_set, &CoreContext::empty(), &CanonicalTerm::Truth)
                .unwrap();
        let truth_with_g0 = felix_core::scoped_with_merged_globals(&truth_clean, &[g0_set])
            .unwrap()
            .close()
            .unwrap();
        imported_proof(&ctx, ImportIx(0), &truth_with_g0)
    }

    #[test]
    fn r6_group1_conversion_replay_limits_global_preservation_and_selection_witness() {
        use felix_core::GlobalTyping;
        use std::sync::atomic::{AtomicUsize, Ordering};
        use std::sync::Arc;

        let foundation = checked_foundation().unwrap();
        let gt_set = GlobalTyping::from_lookup(|_: &u32| Some(CoreType::Set));
        let gt_prop = GlobalTyping::from_lookup(|_: &u32| Some(CoreType::Prop));
        let ctx_set = ProofContext::root(foundation.clone(), gt_set.clone());
        let g0_set =
            check_scoped_canonical_core(&gt_set, &CoreContext::empty(), &CanonicalTerm::Global(0))
                .unwrap();
        let g0_eq = felix_core::equal_scoped_core(&g0_set, &g0_set).unwrap();

        // 1. R6-G1-1: conversion_proof_from_witness + replay_closed_derivation succeeds
        //    symmetrically whether hidden globals live on proof.statement(), witness.source(),
        //    or witness.target().
        {
            let p_hidden = implication_elimination_proof(
                implication_introduction_proof(
                    g0_eq.clone(),
                    truth_introduction_proof(&ctx_set).unwrap(),
                )
                .unwrap(),
                equality_reflexivity_proof(g0_set.clone()).unwrap(),
            )
            .unwrap();
            assert_eq!(
                p_hidden.statement().global_type_entries(),
                &[(0, CoreType::Set)]
            );
            let id_truth = CanonicalTerm::app(
                CanonicalTerm::lam(CoreType::Prop, CanonicalTerm::Bound(0)),
                CanonicalTerm::Truth,
            );
            let id_truth_sc =
                check_scoped_canonical_core(&gt_set, &CoreContext::empty(), &id_truth).unwrap();
            let clean_truth_sc =
                check_scoped_canonical_core(&gt_set, &CoreContext::empty(), &CanonicalTerm::Truth)
                    .unwrap();
            // (a) Hidden global on proof.statement(), clean witness:
            let ConversionWitnessResult::Convertible(w_clean) = witness_conversion_checked(
                &gt_set,
                PRODUCTION_CONVERSION_OPERATION_LIMIT,
                &clean_truth_sc,
                &id_truth_sc,
            )
            .into_result()
            .unwrap() else {
                panic!("expected convertible");
            };
            let conv_a = conversion_proof_from_witness(p_hidden.clone(), &w_clean).unwrap();
            let rep_a = replay_closed_derivation(
                &foundation,
                &gt_set,
                &[],
                conv_a.derivation(),
                &conv_a.statement().close().unwrap(),
            )
            .expect("R6-G1-1(a): hidden global on proof must replay symmetrically");
            assert_eq!(rep_a.global_type_entries(), &[(0, CoreType::Set)]);

            // (b) Hidden global on witness.source(), clean proof:
            let ConversionWitnessResult::Convertible(w_hidden_src) = witness_conversion_checked(
                &gt_set,
                PRODUCTION_CONVERSION_OPERATION_LIMIT,
                p_hidden.statement(),
                &id_truth_sc,
            )
            .into_result()
            .unwrap() else {
                panic!("expected convertible");
            };
            assert_eq!(w_clean.cost(), w_hidden_src.cost());
            let p_clean = truth_introduction_proof(&ctx_set).unwrap();
            let conv_b = conversion_proof_from_witness(p_clean, &w_hidden_src).unwrap();
            replay_closed_derivation(
                &foundation,
                &gt_set,
                &[],
                conv_b.derivation(),
                &conv_b.statement().close().unwrap(),
            )
            .expect("R6-G1-1(b): hidden global on witness.source must replay symmetrically");

            // (c) Hidden global on witness.target() (as produced by split_scoped_conjunction):
            let conj = felix_core::conjoin_exact_scoped_core(&g0_eq, &id_truth_sc).unwrap();
            let (_, id_truth_with_g0) = felix_core::split_scoped_conjunction(&conj).unwrap();
            assert_eq!(
                id_truth_with_g0.global_type_entries(),
                &[(0, CoreType::Set)]
            );
            let ConversionWitnessResult::Convertible(w_hidden_tgt) = witness_conversion_checked(
                &gt_set,
                PRODUCTION_CONVERSION_OPERATION_LIMIT,
                &clean_truth_sc,
                &id_truth_with_g0,
            )
            .into_result()
            .unwrap() else {
                panic!("expected convertible");
            };
            assert_eq!(w_clean.cost(), w_hidden_tgt.cost());
            let conv_c = conversion_proof_from_witness(
                truth_introduction_proof(&ctx_set).unwrap(),
                &w_hidden_tgt,
            )
            .unwrap();
            replay_closed_derivation(
                &foundation,
                &gt_set,
                &[],
                conv_c.derivation(),
                &conv_c.statement().close().unwrap(),
            )
            .expect("R6-G1-1(c): hidden global on witness.target must replay symmetrically");
        }

        // 2. R6-G1-2: EqualityCongruenceApplication meters merged global_types allocations
        //    under KernelReplayLimits, and reused large global slices hit O(1) dedup in replay.
        {
            let m = 2_000u32;
            let mut body = CanonicalTerm::Global(0);
            for i in 1..m {
                body = CanonicalTerm::and(body, CanonicalTerm::Global(i));
            }
            let lam_body = CanonicalTerm::lam(
                CoreType::Prop,
                CanonicalTerm::and(body.clone(), CanonicalTerm::Bound(0)),
            );
            let f_sc =
                check_scoped_canonical_core(&gt_prop, &CoreContext::empty(), &lam_body).unwrap();
            let f_eq = equality_reflexivity_proof(f_sc).unwrap();
            let a_sc = check_scoped_canonical_core(
                &gt_prop,
                &CoreContext::empty(),
                &CanonicalTerm::Global(m),
            )
            .unwrap();
            let a_eq = equality_reflexivity_proof(a_sc).unwrap();
            let compose_sc = check_scoped_canonical_core(
                &gt_prop,
                &CoreContext::empty(),
                &CanonicalTerm::lam(
                    CoreType::Prop,
                    CanonicalTerm::lam(CoreType::Prop, CanonicalTerm::Bound(1)),
                ),
            )
            .unwrap();
            let compose_eq = equality_reflexivity_proof(compose_sc).unwrap();

            // Build 40 distinct congruence leaves -> each merges 2,000 globals 3x (~6,000 units),
            // exceeding a tight 400-node budget (~102,400 units) cleanly without OOM.
            let mut leaves: Vec<BuiltProof<u32>> = (0..40)
                .map(|_| equality_congruence_application_proof(f_eq.clone(), a_eq.clone()).unwrap())
                .collect();
            while leaves.len() > 1 {
                let mut next = Vec::new();
                let mut it = leaves.into_iter();
                while let Some(l) = it.next() {
                    if let Some(r) = it.next() {
                        let c1 =
                            equality_congruence_application_proof(compose_eq.clone(), l).unwrap();
                        let c2 = equality_congruence_application_proof(c1, r).unwrap();
                        next.push(c2);
                    } else {
                        next.push(l);
                    }
                }
                leaves = next;
            }
            let root = leaves.pop().unwrap();
            let tight = KernelReplayLimits::new(400, 100);
            let err = replay_derivation_with_limits(
                &foundation,
                &gt_prop,
                &[],
                &CoreContext::empty(),
                &[],
                root.derivation(),
                tight,
            )
            .expect_err("R6-G1-2(a): repeated EqualityCongruenceApplication global-merge must exhaust budget");
            assert!(
                matches!(err, DerivationReplayError::NodeLimitExceeded { limit: 400 }),
                "expected NodeLimitExceeded, got {err:?}"
            );

            // (b) Reused identical Arc global_types across 1,500 ConjunctionIntroduction nodes
            //     must finish fast via `seen_global_slices` O(1) dedup!
            let big_imp = check_scoped_canonical_core(&gt_prop, &CoreContext::empty(), &body)
                .unwrap()
                .close()
                .unwrap();
            let ctx_prop = ProofContext::root(foundation.clone(), gt_prop.clone());
            let mut cur = imported_proof(&ctx_prop, ImportIx(0), &big_imp);
            for _ in 0..750 {
                let c = conjunction_introduction_proof(cur.clone(), cur).unwrap();
                cur = conjunction_left_proof(c).unwrap();
            }
            let t0 = std::time::Instant::now();
            replay_closed_derivation(
                &foundation,
                &gt_prop,
                &[big_imp],
                cur.derivation(),
                &cur.statement().close().unwrap(),
            )
            .expect("R6-G1-2(b): reused global slice must replay cleanly");
            assert!(
                t0.elapsed().as_secs() < 5,
                "R6-G1-2(b): reused global slice replay took {:?}",
                t0.elapsed()
            );
        }

        // 3. R6-G1-3: negation_elimination / negation_introduction / disjunction / existential /
        //    forall / set_lfp all preserve sealed global_types and reject cross-snapshot & flip attacks.
        {
            let not_g0_eq = felix_core::negate_scoped_core(&g0_eq).unwrap();
            let bot = semantics::negation_elimination(&gt_set, &g0_eq, &not_g0_eq).unwrap();
            assert_eq!(
                bot.global_type_entries(),
                &[(0, CoreType::Set)],
                "R6-G1-3: negation_elimination must retain (0, Set) on Falsum"
            );
            assert!(
                bot.admit(&gt_prop).is_err(),
                "R6-G1-3: Falsum derived from Global(0):Set must NOT admit under gt_prop"
            );

            // Replayed closed derivation using NegationElimination retains (0, Set) on Truth:
            let ctx_hyp = ctx_set
                .extend_hypothesis(g0_eq.clone())
                .extend_hypothesis(not_g0_eq.clone());
            let p_bot = negation_elimination_proof(
                &ctx_hyp,
                hypothesis_proof(&ctx_hyp, HypothesisIx(1)).unwrap(),
                hypothesis_proof(&ctx_hyp, HypothesisIx(0)).unwrap(),
            )
            .unwrap();
            let p_truth = falsum_elimination_proof(
                p_bot,
                check_scoped_canonical_core(&gt_set, &CoreContext::empty(), &CanonicalTerm::Truth)
                    .unwrap(),
            )
            .unwrap();
            let p_imp1 = implication_introduction_proof(not_g0_eq.clone(), p_truth).unwrap();
            let p_imp2 = implication_introduction_proof(g0_eq.clone(), p_imp1).unwrap();
            let rep = replay_closed_derivation(
                &foundation,
                &gt_set,
                &[],
                p_imp2.derivation(),
                &p_imp2.statement().close().unwrap(),
            )
            .unwrap();
            assert_eq!(rep.global_type_entries(), &[(0, CoreType::Set)]);

            // Interior-mutable GlobalTyping flipping inside negation_introduction must fail!
            let calls = Arc::new(AtomicUsize::new(0));
            let calls_c = Arc::clone(&calls);
            let gt_flip = GlobalTyping::from_lookup(move |g: &u32| {
                let n = calls_c.fetch_add(1, Ordering::SeqCst);
                let after_flip = n >= 2;
                match (g, after_flip) {
                    (0, false) => Some(CoreType::Set),
                    (1, false) => Some(CoreType::arrow(CoreType::Set, CoreType::Prop)),
                    (0, true) => Some(CoreType::Prop),
                    (1, true) => Some(CoreType::arrow(CoreType::Prop, CoreType::Prop)),
                    _ => None,
                }
            });
            let gt_orig = GlobalTyping::from_lookup(|g: &u32| match g {
                0 => Some(CoreType::Set),
                1 => Some(CoreType::arrow(CoreType::Set, CoreType::Prop)),
                _ => None,
            });
            let p_app = check_scoped_canonical_core(
                &gt_orig,
                &CoreContext::empty(),
                &CanonicalTerm::app(CanonicalTerm::Global(1), CanonicalTerm::Global(0)),
            )
            .unwrap();
            let bot_clean = check_scoped_canonical_core(
                &gt_orig,
                &CoreContext::empty(),
                &CanonicalTerm::Falsum,
            )
            .unwrap();
            assert!(
                semantics::negation_introduction(&gt_flip, &p_app, &bot_clean).is_err(),
                "R6-G1-3: interior-mutable GlobalTyping flip during negation_introduction must fail"
            );

            // SetLfpBound preserves hidden globals carried by its inputs:
            let empty_set = check_scoped_canonical_core(
                &gt_set,
                &CoreContext::empty(),
                &CanonicalTerm::Intrinsic(felix_core::CoreIntrinsicTag::Empty),
            )
            .unwrap();
            let dom_with_g0 =
                felix_core::scoped_with_merged_globals(&empty_set, &[&g0_set]).unwrap();
            let op_id = check_scoped_canonical_core(
                &gt_set,
                &CoreContext::empty(),
                &CanonicalTerm::lam(CoreType::Set, CanonicalTerm::Bound(0)),
            )
            .unwrap();
            let lfp_b = set_lfp::set_lfp_bound(&foundation, &gt_set, &dom_with_g0, &op_id).unwrap();
            assert_eq!(
                lfp_b.global_type_entries(),
                &[(0, CoreType::Set)],
                "R6-G1-3: set_lfp_bound must preserve input sealed global_types"
            );
        }

        // 4. R6-G1-4: logical_selection_witness succeeds without panicking on a >2M-node CoreType!
        {
            let mut huge_ty = CoreType::Set;
            for _ in 0..2_000_050 {
                huge_ty = CoreType::arrow(CoreType::Set, huge_ty);
            }
            let witness = felix_core::logical_selection_witness(huge_ty);
            assert_eq!(*witness.core_type(), CoreType::Prop);
        }
    }

    #[test]
    fn r7_group1_conversion_and_replay_budget_accounting() {
        use felix_core::GlobalTyping;

        let foundation = checked_foundation().unwrap();

        // Helper: build a fresh deep `CoreType` of `depth` arrows (distinct allocations each call).
        let make_deep_type = |depth: usize| {
            let mut ty = CoreType::Set;
            for _ in 0..depth {
                ty = CoreType::arrow(CoreType::Set, ty);
            }
            ty
        };

        // 1. R7-G1-1: Hidden sealed globals in `convertible_checked`, `witness_conversion_checked`,
        //    `replay_stored_conversion_checked`, and `ConvertJudgement` replay are strictly budgeted.
        {
            let gt_many = GlobalTyping::from_lookup(|_: &u32| Some(CoreType::Set));
            let m = 2_000u32;
            let mut big_eq = CanonicalTerm::eq_term(
                CoreType::Set,
                CanonicalTerm::Global(0),
                CanonicalTerm::Global(0),
            );
            for i in 1..m {
                big_eq = CanonicalTerm::and(
                    big_eq,
                    CanonicalTerm::eq_term(
                        CoreType::Set,
                        CanonicalTerm::Global(i),
                        CanonicalTerm::Global(i),
                    ),
                );
            }
            let big_sc =
                check_scoped_canonical_core(&gt_many, &CoreContext::empty(), &big_eq).unwrap();
            let clean_truth =
                check_scoped_canonical_core(&gt_many, &CoreContext::empty(), &CanonicalTerm::Truth)
                    .unwrap();
            let hidden_truth =
                felix_core::scoped_with_merged_globals(&clean_truth, &[&big_sc]).unwrap();
            assert_eq!(hidden_truth.global_type_entries().len(), m as usize);

            // (a) Tight `ConversionLimit(6)` MUST fail closed on `hidden_truth`!
            let tiny = ConversionLimit::new(6);
            let rep = convertible_checked(&gt_many, tiny, &hidden_truth, &hidden_truth);
            assert_eq!(
                rep.result(),
                &Err(ConversionFailure::LimitExhausted(tiny)),
                "R7-G1-1(a): convertible_checked must not bypass ConversionLimit(6) with hidden globals"
            );
            assert_eq!(rep.cost().amount(), 6);

            // (b) With ample limit, `report.cost()` must charge all M hidden globals (no ConversionPool bypass),
            //     while `witness.cost()` stays syntactic and replays symmetrically!
            let ample = convertible_checked(
                &gt_many,
                PRODUCTION_CONVERSION_OPERATION_LIMIT,
                &hidden_truth,
                &hidden_truth,
            );
            assert_eq!(ample.result(), &Ok(ConversionDecision::Convertible));
            assert!(
                ample.cost().amount() >= u64::from(m) * 2,
                "R7-G1-1(b): report.cost() ({}) must include hidden global work",
                ample.cost().amount()
            );
            let wit_rep = witness_conversion_checked(
                &gt_many,
                PRODUCTION_CONVERSION_OPERATION_LIMIT,
                &hidden_truth,
                &hidden_truth,
            );
            assert!(wit_rep.cost().amount() >= u64::from(m) * 2);
            let ConversionWitnessResult::Convertible(wit) = wit_rep.into_result().unwrap() else {
                panic!("expected convertible");
            };
            assert!(wit.cost().amount() <= 16);

            // (c) Direct `replay_stored_conversion_checked` with small recorded cost rejects M=2000 hidden globals!
            let direct_replay = replay_stored_conversion_checked(
                &gt_many,
                wit.cost(),
                &hidden_truth,
                &hidden_truth,
            );
            assert!(
                matches!(
                    direct_replay.result(),
                    Err(ConversionFailure::InvariantFailure(
                        ConversionInternalError::WitnessReplayMismatch
                    ))
                ),
                "R7-G1-1(c): direct replay_stored_conversion_checked must bound hidden global checks by recorded_cost"
            );

            // (d) Repeated `ConvertJudgement` carrying M=2000 hidden globals in `replay_derivation_with_limits`
            //     must charge `admission_remaining` and fail closed with `NodeLimitExceeded`!
            let ctx_many = ProofContext::root(foundation.clone(), gt_many.clone());
            let hidden_imp = hidden_truth.close().unwrap();
            let mut chain = imported_proof(&ctx_many, ImportIx(0), &hidden_imp);
            for _ in 0..20 {
                chain = conversion_proof_from_witness(chain, &wit).unwrap();
            }
            let tight_limits = KernelReplayLimits::new(30, 64);
            let err = replay_derivation_with_limits(
                &foundation,
                &gt_many,
                std::slice::from_ref(&hidden_imp),
                &CoreContext::empty(),
                &[],
                chain.derivation(),
                tight_limits,
            )
            .expect_err("R7-G1-1(d): repeated ConvertJudgement with hidden globals must hit NodeLimitExceeded");
            assert_eq!(err, DerivationReplayError::NodeLimitExceeded { limit: 30 });

            // Positive: adequate replay limits succeed!
            replay_derivation_with_limits(
                &foundation,
                &gt_many,
                &[hidden_imp],
                &CoreContext::empty(),
                &[],
                chain.derivation(),
                KernelReplayLimits::new(2_000, 64),
            )
            .expect("R7-G1-1 positive: adequate replay limits must succeed");
        }

        // 2. R7-G1-2: `merge_replay_globals` meters `CoreType` equality on distinct allocations!
        {
            let big_ty_1 = make_deep_type(600);
            let big_ty_2 = make_deep_type(600);
            let big_ty_for_gt = big_ty_1.clone();
            let gt_big =
                GlobalTyping::from_lookup(move |g: &u32| (*g == 0).then(|| big_ty_for_gt.clone()));
            let big_ty_for_gt2 = big_ty_2.clone();
            let gt_big2 =
                GlobalTyping::from_lookup(move |g: &u32| (*g == 0).then(|| big_ty_for_gt2.clone()));
            let g0_a = check_scoped_canonical_core(
                &gt_big,
                &CoreContext::empty(),
                &CanonicalTerm::Global(0),
            )
            .unwrap();
            let g0_b = check_scoped_canonical_core(
                &gt_big2,
                &CoreContext::empty(),
                &CanonicalTerm::Global(0),
            )
            .unwrap();
            let truth_clean =
                check_scoped_canonical_core(&gt_big, &CoreContext::empty(), &CanonicalTerm::Truth)
                    .unwrap();
            let imp_a = felix_core::scoped_with_merged_globals(&truth_clean, &[&g0_a])
                .unwrap()
                .close()
                .unwrap();
            let imp_b = felix_core::scoped_with_merged_globals(&truth_clean, &[&g0_b])
                .unwrap()
                .close()
                .unwrap();
            let ctx = ProofContext::root(foundation.clone(), gt_big.clone());
            let p_a = imported_proof(&ctx, ImportIx(0), &imp_a);
            let p_b = imported_proof(&ctx, ImportIx(1), &imp_b);
            let both = conjunction_introduction_proof(p_a, p_b).unwrap();
            // 3 proof nodes -> admission budget 3*256 = 768 < 2*600 + overhead -> must hit NodeLimitExceeded!
            let err = replay_derivation_with_limits(
                &foundation,
                &gt_big,
                &[imp_a.clone(), imp_b.clone()],
                &CoreContext::empty(),
                &[],
                both.derivation(),
                KernelReplayLimits::new(3, 8),
            )
            .expect_err("R7-G1-2: huge CoreType comparison in merge_replay_globals must hit NodeLimitExceeded");
            assert_eq!(err, DerivationReplayError::NodeLimitExceeded { limit: 3 });

            // Positive: adequate limits succeed!
            replay_derivation_with_limits(
                &foundation,
                &gt_big,
                &[imp_a, imp_b],
                &CoreContext::empty(),
                &[],
                both.derivation(),
                KernelReplayLimits::new(50, 8),
            )
            .expect("R7-G1-2 positive: adequate limits must succeed");
        }

        // 3. R7-G1-3: Unbudgeted `CoreContext` / `CoreType` / `CanonicalTerm` equality checks
        //    in `replay_derivation_with_limits`, `replay_closed_derivation_with_limits`,
        //    `semantics::*_budgeted`, and `set_lfp::*_budgeted` are strictly metered!
        {
            let gt_empty = empty_global_typing();
            // (a) `admit_scoped_in_context` & `semantics::disjunction_left_introduction_budgeted`
            //     on two distinct allocations of a context holding a 1,000-arrow `CoreType`!
            let deep_ty_a = make_deep_type(1_000);
            let deep_ty_b = make_deep_type(1_000);
            let ctx_a = CoreContext::empty().push(deep_ty_a.clone());
            let ctx_b = CoreContext::empty().push(deep_ty_b.clone());
            let truth_in_a =
                check_scoped_canonical_core(&gt_empty, &ctx_a, &CanonicalTerm::Truth).unwrap();
            let truth_in_b =
                check_scoped_canonical_core(&gt_empty, &ctx_b, &CanonicalTerm::Truth).unwrap();
            let root_a =
                ProofContext::scoped(foundation.clone(), gt_empty.clone(), ctx_a.clone(), vec![]);
            let p_truth = truth_introduction_proof(&root_a).unwrap();
            let p_disj = disjunction_left_proof(&root_a, p_truth, truth_in_b).unwrap();
            let err_ctx = replay_derivation_with_limits(
                &foundation,
                &gt_empty,
                &[],
                &ctx_a,
                &[],
                p_disj.derivation(),
                KernelReplayLimits::new(2, 8),
            )
            .expect_err("R7-G1-3(a): context comparison with distinct 1000-node CoreType must hit NodeLimitExceeded");
            assert_eq!(
                err_ctx,
                DerivationReplayError::NodeLimitExceeded { limit: 2 }
            );

            // (b) `forall_introduction_budgeted` with distinct 1,000-node `binder_type`!
            let p_fa = forall_introduction_proof(
                &ProofContext::root(foundation.clone(), gt_empty.clone()),
                deep_ty_b,
                truth_introduction_proof(&root_a).unwrap(),
            )
            .unwrap();
            let err_fa = replay_derivation_with_limits(
                &foundation,
                &gt_empty,
                &[],
                &CoreContext::empty(),
                &[],
                p_fa.derivation(),
                KernelReplayLimits::new(2, 8),
            )
            .expect_err(
                "R7-G1-3(b): ForallIntroduction binder type comparison must hit NodeLimitExceeded",
            );
            assert_eq!(
                err_fa,
                DerivationReplayError::NodeLimitExceeded { limit: 2 }
            );

            // (c) `set_lfp_bound_budgeted` in a context with distinct 1,000-node `CoreType`!
            let empty_in_a = check_scoped_canonical_core(
                &gt_empty,
                &ctx_a,
                &CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty),
            )
            .unwrap();
            let op_in_b = check_scoped_canonical_core(
                &gt_empty,
                &ctx_b,
                &CanonicalTerm::lam(CoreType::Set, CanonicalTerm::Bound(0)),
            )
            .unwrap();
            let p_lfp = set_lfp_bound_proof(&root_a, empty_in_a, op_in_b).unwrap();
            let err_lfp = replay_derivation_with_limits(
                &foundation,
                &gt_empty,
                &[],
                &ctx_a,
                &[],
                p_lfp.derivation(),
                KernelReplayLimits::new(2, 8),
            )
            .expect_err("R7-G1-3(c): SetLfp context comparison must hit NodeLimitExceeded");
            assert_eq!(
                err_lfp,
                DerivationReplayError::NodeLimitExceeded { limit: 2 }
            );

            // (d) `replay_closed_derivation_with_limits`: matching 1,000-node `expected_goal`
            //     built as a distinct allocation from `closed` must be metered!
            let mut deep_not_1: CanonicalTerm<std::convert::Infallible> = CanonicalTerm::Truth;
            let mut deep_not_2: CanonicalTerm<std::convert::Infallible> = CanonicalTerm::Truth;
            for _ in 0..1_000 {
                deep_not_1 = CanonicalTerm::not(deep_not_1);
                deep_not_2 = CanonicalTerm::not(deep_not_2);
            }
            let goal_1 = felix_core::check_canonical_core(&gt_empty, &deep_not_1).unwrap();
            let goal_2 = felix_core::check_canonical_core(&gt_empty, &deep_not_2).unwrap();
            let root = ProofContext::root(foundation.clone(), gt_empty.clone());
            let imp_p = imported_proof(&root, ImportIx(0), &goal_1);
            let err_goal = replay_closed_derivation_with_limits(
                &foundation,
                &gt_empty,
                std::slice::from_ref(&goal_1),
                imp_p.derivation(),
                &goal_2,
                KernelReplayLimits::new(1, 4),
            )
            .expect_err("R7-G1-3(d): oversized closed==expected_goal must hit NodeLimitExceeded");
            assert_eq!(
                err_goal,
                DerivationReplayError::NodeLimitExceeded { limit: 1 }
            );

            // Positive: adequate limits accept all of (a)-(d)!
            assert!(replay_closed_derivation_with_limits(
                &foundation,
                &gt_empty,
                &[goal_1],
                imp_p.derivation(),
                &goal_2,
                KernelReplayLimits::new(20, 4),
            )
            .is_ok());
            assert!(truth_in_a.core_type() == &CoreType::Prop);
        }
    }

    #[test]
    fn r8_group1_kernel_hyp_slice_and_bound_budget() {
        use crate::derivation::DerivationNode;
        use felix_core::{GlobalTyping, ScopedCheckedCore};
        let foundation = checked_foundation().expect("compiled foundation must audit");
        let gt_empty: GlobalTyping<usize> = GlobalTyping::from_lookup(|_| None);
        let truth_sc =
            check_scoped_canonical_core(&gt_empty, &CoreContext::empty(), &CanonicalTerm::Truth)
                .unwrap();

        // 1. R8-G1-3: `replay_derivation_with_limits` with huge `hypotheses` slice and tiny limits
        //    must NOT eagerly allocate `Arc<HypNode>` for every hypothesis before limit checks!
        let hyps_big: Vec<ScopedCheckedCore<usize>> = vec![truth_sc.clone(); 200_000];
        let root = ProofContext::root(foundation.clone(), gt_empty.clone());
        let truth_p = truth_introduction_proof(&root).unwrap();
        let t0 = std::time::Instant::now();
        let err = replay_derivation_with_limits(
            &foundation,
            &gt_empty,
            &[],
            &CoreContext::empty(),
            &hyps_big,
            truth_p.derivation(),
            KernelReplayLimits::new(0, 0),
        )
        .expect_err("R8-G1-3: zero depth limit must reject immediately");
        assert_eq!(err, DerivationReplayError::DepthLimitExceeded { limit: 0 });
        assert!(
            t0.elapsed() < std::time::Duration::from_secs(2),
            "R8-G1-3: zero-limit replay with 200k hypotheses took too long: {:?}",
            t0.elapsed()
        );
        // Positive: using the last hypothesis in a large root slice succeeds in O(1)!
        let hyp_use = replay_derivation_with_limits(
            &foundation,
            &gt_empty,
            &[],
            &CoreContext::empty(),
            &hyps_big,
            &KernelDerivation::new(DerivationNode::UseLocalHypothesis(HypothesisIx(199_999))),
            KernelReplayLimits::new(2, 2),
        )
        .expect("R8-G1-3 positive: O(1) slice indexing on root hypothesis must succeed");
        assert_eq!(hyp_use.term(), &CanonicalTerm::Truth);

        // 2. R8-G1-1 via kernel replay: `UseLocalHypothesis(0)` on `Bound(49_999)` must hit
        //    `NodeLimitExceeded` when `admission_budget` is tiny!
        let mut deep_ctx = CoreContext::empty();
        for _ in 0..50_000 {
            deep_ctx = deep_ctx.push(CoreType::Prop);
        }
        let deep_hyp =
            check_scoped_canonical_core(&gt_empty, &deep_ctx, &CanonicalTerm::Bound(49_999))
                .unwrap();
        let err_bound = replay_derivation_with_limits(
            &foundation,
            &gt_empty,
            &[],
            &deep_ctx,
            std::slice::from_ref(&deep_hyp),
            &KernelDerivation::new(DerivationNode::UseLocalHypothesis(HypothesisIx(0))),
            KernelReplayLimits::new(1, 2),
        )
        .expect_err("R8-G1-1: UseLocalHypothesis on Bound(49_999) must exhaust admission budget");
        assert_eq!(
            err_bound,
            DerivationReplayError::NodeLimitExceeded { limit: 1 }
        );
    }

    #[test]
    fn r9_group1_replay_stored_conversion_checked_matches_hidden_sealed_globals() {
        let gt = felix_core::GlobalTyping::from_lookup(|g: &u32| (*g < 3).then_some(CoreType::Set));
        let truth =
            check_scoped_canonical_core(&gt, &CoreContext::empty(), &CanonicalTerm::Truth).unwrap();
        // Build `Truth` carrying 1 hidden sealed global `(0, Set)` and 3 hidden sealed globals `0, 1, 2`.
        let make_hidden_truth = |count: u32| -> felix_core::ScopedCheckedCore<u32> {
            let mut acc = truth.clone();
            for g in 0..count {
                let eq = CanonicalTerm::eq_term(
                    CoreType::Set,
                    CanonicalTerm::Global(g),
                    CanonicalTerm::Global(g),
                );
                let eq_sc = check_scoped_canonical_core(&gt, &CoreContext::empty(), &eq).unwrap();
                let conj = felix_core::conjoin_exact_scoped_core(&eq_sc, &acc).unwrap();
                acc = felix_core::split_scoped_conjunction(&conj).unwrap().1;
            }
            acc
        };
        for count in [0u32, 1, 3] {
            let hidden_truth = make_hidden_truth(count);
            assert_eq!(hidden_truth.global_type_entries().len(), count as usize);
            let rep = convertible_checked(
                &gt,
                PRODUCTION_CONVERSION_OPERATION_LIMIT,
                &hidden_truth,
                &hidden_truth,
            );
            assert_eq!(rep.result(), &Ok(ConversionDecision::Convertible));
            let recorded = rep.cost();
            let replay =
                replay_stored_conversion_checked(&gt, recorded, &hidden_truth, &hidden_truth);
            assert_eq!(
                replay.result(),
                &Ok(ConversionDecision::Convertible),
                "R9-G1-2: replay_stored_conversion_checked must match convertible_checked for {count} hidden globals"
            );
            assert_eq!(replay.cost(), recorded);
            // Off-by-one lower recorded cost must still be rejected.
            let too_low = ConversionCost::from_raw(recorded.amount().saturating_sub(1));
            assert!(
                replay_stored_conversion_checked(&gt, too_low, &hidden_truth, &hidden_truth)
                    .result()
                    .is_err(),
                "R9-G1-2: undersized recorded_cost must still fail replay"
            );
        }
    }

    #[test]
    fn r12_group1_kernel_derivation_shared_debug_budget() {
        // Exact R12-G1-2 48-node PoC (previously produced ~96.1 GiB -> guaranteed OOM).
        let gt = felix_core::GlobalTyping::from_lookup(|_: &u32| None);
        let mut ty12 = CoreType::Prop;
        for _ in 0..12 {
            ty12 = CoreType::arrow(ty12.clone(), ty12);
        }
        let mut v11: CanonicalTerm<u32> = CanonicalTerm::Truth;
        for _ in 0..11 {
            let w = CanonicalTerm::forall(ty12.clone(), v11);
            v11 = CanonicalTerm::and(w.clone(), w);
        }
        let sc_v11 = check_scoped_canonical_core(&gt, &CoreContext::empty(), &v11).unwrap();
        let mut d = equality_reflexivity_proof(sc_v11).unwrap();
        for _ in 0..11 {
            d = conjunction_introduction_proof(d.clone(), d).unwrap();
        }
        let dbg = format!("{:?}", d.derivation());
        assert!(
            dbg.len() < 256 * 1024,
            "R12-G1-2: KernelDerivation Debug must stay bounded (was 96 GiB!), got {} bytes",
            dbg.len()
        );
        assert!(dbg.contains("<...>"));
    }

    #[test]
    fn r13_group1_forall_elim_shared_dag_drop_no_stack_overflow() {
        let handle = std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let gt = felix_core::empty_global_typing();
                let dup = check_scoped_canonical_core(
                    &gt,
                    &CoreContext::empty(),
                    &CanonicalTerm::forall(
                        CoreType::Prop,
                        CanonicalTerm::and(CanonicalTerm::Bound(0), CanonicalTerm::Bound(0)),
                    ),
                )
                .unwrap();
                let mut p =
                    check_scoped_canonical_core(&gt, &CoreContext::empty(), &CanonicalTerm::Truth)
                        .unwrap();
                for _ in 0..10_000 {
                    p = semantics::forall_elimination(&dup, &p).unwrap();
                }
                drop(p);
            })
            .expect("spawn 512 KiB kernel drop test");
        handle.join().expect(
            "R13-G1-1 Trigger B: sealed forall_elimination shared DAG drop overflowed stack",
        );
    }
}
