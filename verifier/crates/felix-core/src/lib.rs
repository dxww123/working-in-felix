//! Felix checked monomorphic HOL/HOTG canonical syntax, region-scoped builder,
//! foundation manifest, and preserving core operations.
//!
//! # TCB Compile-Fail Boundary Tests
//!
//! Sealed wrappers cannot be forged by struct literal outside `felix-core`:
//! ```compile_fail,E0451
//! use felix_core::{CanonicalTerm, CoreType, FrozenCheckedCore};
//! let _forged: FrozenCheckedCore<()> = FrozenCheckedCore {
//!     core_type: CoreType::Prop,
//!     term: CanonicalTerm::Truth,
//!     global_types: None,
//! };
//! ```
//!
//! Region-branded `LocalRef<'id>` cannot escape `run_closed_builder`:
//! ```compile_fail
//! use felix_core::resolved::{run_closed_builder_void, LocalRef};
//! use felix_core::CoreType;
//! let mut leaked = None;
//! let _ = run_closed_builder_void(|b| {
//!     b.for_all(CoreType::Set, |b, x| {
//!         leaked = Some(x);
//!         b.falsum()
//!     })
//! });
//! ```
//!
//! Two `run_closed_builder` regions cannot mix `LocalRef` handles:
//! ```compile_fail
//! use felix_core::resolved::run_closed_builder_void;
//! use felix_core::CoreType;
//! let _ = run_closed_builder_void(|b1| {
//!     b1.for_all(CoreType::Set, |_b1, x1| {
//!         let _ = run_closed_builder_void(|b2| {
//!             b2.use_local(&x1)
//!         });
//!         _b1.falsum()
//!     })
//! });
//! ```

#![forbid(unsafe_code)]

pub mod admission;
pub mod checked;
pub mod foundation;
pub mod global_typing;
pub mod resolved;
pub mod term;
pub mod types;

pub use admission::{
    DecoderBudget, DecoderLimitFailure, DecoderLimits, DecoderResource, DecoderUsage,
};
pub use checked::{
    abstract_scoped_core, analyse_canonical_occurrences, apply_scoped_core, check_canonical_core,
    check_scoped_canonical_core, check_scoped_canonical_core_with_budget, close_scoped_exists,
    close_scoped_forall, conjoin_exact_scoped_core, conjoin_scoped_core,
    counted_abstract_scoped_core, counted_admit_scoped_checked_core, counted_align_scoped_core,
    counted_align_scoped_core_at, counted_analyse_canonical_occurrences,
    counted_analyse_scoped_occurrences_under_binders, counted_apply_scoped_core,
    counted_canonical_identity, counted_canonical_identity_detailed, counted_canonical_ordering,
    counted_check_scoped_canonical_core, counted_conjoin_exact_scoped_core,
    counted_core_type_identity, counted_core_type_list_identity, counted_equal_scoped_core,
    counted_frozen_compatible_with_global_typing, counted_frozen_global_types_compatible,
    counted_imply_scoped_core, counted_instantiate_scoped_core, counted_instantiate_scoped_prefix,
    counted_pointwise_body_scoped_core, counted_rebase_checked_occurrence,
    counted_replace_scoped_core_occurrence, counted_scoped_compatible_with_global_typing,
    counted_scoped_core_identity, counted_scoped_core_identity_detailed, counted_scoped_level_key,
    counted_scoped_with_merged_globals, counted_shift_scoped_core_into,
    counted_weaken_checked_scoped_core, counted_weaken_scoped_core, disjoin_scoped_core,
    equal_scoped_core, falsum_scoped_core, frozen_compatible_with_global_typing,
    frozen_global_types_compatible, imply_scoped_core, instantiate_scoped_core,
    logical_selection_witness, member_scoped_core, negate_scoped_core, open_scoped_exists,
    open_scoped_forall, open_scoped_implication, pointwise_body_scoped_core,
    replace_scoped_core_occurrence, scoped_bound, scoped_characteristic_definition,
    scoped_compatible_with_global_typing, scoped_definition, scoped_global_types_compatible,
    scoped_replacement_graph, scoped_set_definition, scoped_set_induction_instance,
    scoped_with_merged_globals, split_scoped_conjunction, split_scoped_disjunction,
    split_scoped_equality, split_scoped_membership, split_scoped_negation,
    split_scoped_set_equality, weaken_checked_scoped_core, weaken_checked_scoped_core_at,
    weaken_scoped_core, CheckedOccurrence, CheckedOccurrenceAnalysisError,
    CheckedOccurrenceRebaseInvariant, CheckedOccurrenceView, CoreDifferenceKind,
    CoreDifferenceStep, CoreIdentityDifference, CountedIdentityResult, FrozenCheckedCore,
    LevelOrGlobal, ScopedCheckedCore, ScopedConjunctionError, ScopedCoreReplacement,
    ScopedInstantiationError, ScopedInstantiationResult, ScopedOccurrenceReplacementError,
};
pub use foundation::{
    audit_foundation_manifest, checked_foundation, classify_canonical_fof_structure,
    classify_frozen_core, compiled_foundation_axiom_rows, compiled_foundation_intrinsic_rows,
    compiled_foundation_rule_rows, expected_foundation_backend_class,
    foundation_axiom_dependencies, CheckedFoundation, FofExclusion,
    FoundationAxiomConstructionError, FoundationAxiomInput, FoundationAxiomTag,
    FoundationBackendClass, FoundationError, FoundationManifestError, FoundationRuleInput,
    KernelRuleSignature, KernelRuleTag, UnknownFoundationAxiomCode, UnknownKernelRuleCode,
};
pub use global_typing::{empty_global_typing, GlobalTyping};
pub use resolved::{
    run_closed_builder, run_closed_builder_void, CheckedExpr, CoreBuilder, CoreBuilderError,
    LocalRef,
};
pub use term::{
    beta_normalize_canonical, canonical_closed_with, canonical_free_indices_with,
    compare_canonical_with, counted_canonical_globals, counted_instantiate_canonical,
    counted_instantiate_canonical_at, counted_instantiate_canonical_prefix,
    counted_instantiate_canonical_slots, counted_shift_canonical, instantiate_canonical,
    instantiate_canonical_at, instantiate_canonical_with, shift_canonical, shift_canonical_with,
    traverse_canonical_scope, CanonicalTerm,
};
pub use types::{
    consume_core_structural_work, CoreCheckError, CoreContext, CoreIntrinsicTag, CoreType,
    CountedCoreFailure, OpaqueInt, UnknownCoreIntrinsicCode, MAX_DEBUG_NODES,
};

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;

    #[test]
    fn counted_admission_rechecks_types_and_charges_inference_and_root_comparison() {
        let gt_set = GlobalTyping::from_lookup(|_: &u32| Some(CoreType::Set));
        let gt_prop = GlobalTyping::from_lookup(|_: &u32| Some(CoreType::Prop));
        let global =
            check_scoped_canonical_core(&gt_set, &CoreContext::empty(), &CanonicalTerm::Global(0))
                .unwrap();
        let (bad, remaining) = counted_admit_scoped_checked_core(&gt_prop, 10, &global);
        assert_eq!(remaining, 8); // one term constructor, one root type comparison
        assert!(matches!(
            bad,
            Err(CountedCoreFailure::OperationFailed(
                CoreCheckError::ExpectedCoreType {
                    expected: CoreType::Set,
                    actual: CoreType::Prop
                }
            ))
        ));
        let (ok, remaining) = counted_admit_scoped_checked_core(&gt_set, 2, &global);
        assert_eq!(ok.unwrap(), global);
        assert_eq!(remaining, 0);
        let (short, remaining) = counted_admit_scoped_checked_core(&gt_set, 1, &global);
        assert_eq!(short, Err(CountedCoreFailure::StructuralWorkExhausted));
        assert_eq!(remaining, 0);

        // The root remains Prop, but its equality operands have changed type.
        let eq = check_scoped_canonical_core(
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
            counted_admit_scoped_checked_core(&gt_prop, 100, &eq).0,
            Err(CountedCoreFailure::OperationFailed(
                CoreCheckError::EqualityOperandTypeMismatch { .. }
            ))
        ));
    }

    #[test]
    fn foundation_manifest_audits_all_20_axioms_and_4_rules() {
        let foundation = checked_foundation().expect("compiled foundation must audit cleanly");
        for tag in FoundationAxiomTag::ALL {
            let frozen = foundation.axiom_frozen(tag);
            assert_eq!(*frozen.core_type(), CoreType::Prop);
            assert_eq!(
                classify_frozen_core(frozen),
                *foundation.axiom_backend_class(tag),
                "backend class mismatch for {tag:?}"
            );
            assert_eq!(
                FoundationAxiomTag::from_code(tag.code()),
                Ok(tag),
                "roundtrip code for {tag:?}"
            );
        }
        for rule in KernelRuleTag::ALL {
            assert_eq!(*foundation.rule_signature(rule), rule.expected_signature());
            assert_eq!(KernelRuleTag::from_code(rule.code()), Ok(rule));
        }
        for tag in CoreIntrinsicTag::ALL {
            assert_eq!(CoreIntrinsicTag::from_code(tag.code()), Ok(tag));
        }
    }

    #[test]
    fn logical_selection_witness_checks_and_requires_th0() {
        let w = logical_selection_witness(CoreType::Set);
        assert_eq!(*w.core_type(), CoreType::Prop);
        assert!(matches!(
            classify_frozen_core(&w),
            FoundationBackendClass::RequiresTh0(_)
        ));
    }

    #[test]
    fn counted_identity_and_work_exhaustion_exact() {
        let t1 = CanonicalTerm::<u32>::imp(CanonicalTerm::Truth, CanonicalTerm::Falsum);
        let t2 = CanonicalTerm::<u32>::imp(CanonicalTerm::Truth, CanonicalTerm::Falsum);
        // Imp (1) + Truth (1) + Falsum (1) = 3 units
        let (res, rem) = counted_canonical_identity(3, &t1, &t2);
        assert_eq!(res, Ok(true));
        assert_eq!(rem, 0);

        let (res2, rem2) = counted_canonical_identity(2, &t1, &t2);
        assert_eq!(res2, Err(CountedCoreFailure::StructuralWorkExhausted));
        assert_eq!(rem2, 0);
    }

    #[test]
    fn occurrence_analysis_and_rebasing() {
        let gt = empty_global_typing();
        // Context: [Set, Set] (nearest = 0, outer = 1). Term: Bound(1) = Bound(1)
        let ctx = CoreContext::from_nearest_first(&[CoreType::Set, CoreType::Set]);
        let term = CanonicalTerm::eq_term(
            CoreType::Set,
            CanonicalTerm::Bound(1),
            CanonicalTerm::Bound(1),
        );
        let scoped = check_scoped_canonical_core(&gt, &ctx, &term).unwrap();
        let (occ_res, _) = counted_analyse_scoped_occurrences_under_binders(&gt, 1000, 1, &scoped);
        let occ = occ_res.unwrap();
        assert!(!occ.depends_on_binder_prefix());
        let (rebased_res, _) = counted_rebase_checked_occurrence(1000, &occ);
        let rebased = rebased_res.unwrap().unwrap();
        assert_eq!(rebased.context().len(), 1);
        assert_eq!(
            *rebased.term(),
            CanonicalTerm::eq_term(
                CoreType::Set,
                CanonicalTerm::Bound(0),
                CanonicalTerm::Bound(0),
            )
        );
    }

    #[test]
    fn scoped_prefix_instantiation_open_and_closed() {
        let gt = empty_global_typing();
        let ctx = CoreContext::from_nearest_first(&[CoreType::Set, CoreType::Set]);
        let body = check_scoped_canonical_core(
            &gt,
            &ctx,
            &CanonicalTerm::eq_term(
                CoreType::Set,
                CanonicalTerm::Bound(0),
                CanonicalTerm::Bound(1),
            ),
        )
        .unwrap();
        let empty_set = check_scoped_canonical_core(
            &gt,
            &CoreContext::empty(),
            &CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty),
        )
        .unwrap();

        let mut partial = BTreeMap::new();
        partial.insert(0, empty_set.clone());
        let (res_open, _) = counted_instantiate_scoped_prefix(1000, 2, &partial, &body);
        assert!(matches!(
            res_open,
            Ok(ScopedInstantiationResult::Open(ref s)) if s.contains(&1)
        ));

        partial.insert(1, empty_set);
        let (res_closed, _) = counted_instantiate_scoped_prefix(1000, 2, &partial, &body);
        assert!(matches!(
            res_closed,
            Ok(ScopedInstantiationResult::Closed(_))
        ));
    }

    #[test]
    fn occurrence_replacement_and_beta_normalization() {
        let gt = empty_global_typing();
        let empty = CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty);
        let singleton = CanonicalTerm::app(
            CanonicalTerm::app(
                CanonicalTerm::Intrinsic(CoreIntrinsicTag::PairSet),
                empty.clone(),
            ),
            empty.clone(),
        );
        let target = check_scoped_canonical_core(&gt, &CoreContext::empty(), &empty).unwrap();
        let repl = check_scoped_canonical_core(&gt, &CoreContext::empty(), &singleton).unwrap();
        let orig = check_scoped_canonical_core(
            &gt,
            &CoreContext::empty(),
            &CanonicalTerm::eq_term(CoreType::Set, empty.clone(), empty),
        )
        .unwrap();

        let rep = replace_scoped_core_occurrence(&target, &repl, &orig)
            .unwrap()
            .unwrap();
        assert_eq!(
            *rep.result().term(),
            CanonicalTerm::eq_term(CoreType::Set, singleton.clone(), singleton)
        );
    }

    #[test]
    fn decoder_budget_enforces_limits() {
        let mut budget = DecoderBudget::new(DecoderLimits::standard());
        budget.admit_input(1024).unwrap();
        let saved = budget.enter_nesting().unwrap();
        budget.charge_nodes(10).unwrap();
        budget.restore_nesting(saved);
        assert_eq!(budget.usage().used_nodes, 10);
        assert_eq!(budget.usage().peak_depth, 1);
    }

    #[test]
    fn counted_check_and_identity_handle_deep_nesting_without_stack_overflow() {
        // Match the CLI's 32 MiB stack and construct a 200,000-deep valid nested `Not`
        // term (the exact shape that previously overflowed the call stack in
        // `infer_canonical_core_counted` before exhausting its work budget).
        let handle = std::thread::Builder::new()
            .name("deep-counted-core-check".into())
            .stack_size(32 * 1024 * 1024)
            .spawn(|| {
                let depth = 200_000u64;
                let mut term = CanonicalTerm::Truth;
                for _ in 0..depth {
                    term = CanonicalTerm::not(term);
                }
                let gt = empty_global_typing();
                let ctx = CoreContext::empty();

                // Exhausting work budget must return `StructuralWorkExhausted` without crashing.
                let (limited, remaining) =
                    counted_check_scoped_canonical_core(&gt, 5_000, &ctx, &term);
                assert_eq!(limited, Err(CountedCoreFailure::StructuralWorkExhausted));
                assert_eq!(remaining, 0);

                // Sufficient budget must succeed and report exact work accounting
                // (each `Not` charges 1 node + 1 `Prop` type check, plus 1 for `Truth`).
                let check_budget = 2 * depth + 100;
                let (checked_res, remaining) =
                    counted_check_scoped_canonical_core(&gt, check_budget, &ctx, &term);
                let checked = checked_res.expect("valid deep term must type-check");
                assert_eq!(checked.core_type(), &CoreType::Prop);
                assert_eq!(remaining, check_budget - (2 * depth + 1));

                // Admission of an already-checked deep term must also stay iterative.
                let (admitted_res, _) =
                    counted_admit_scoped_checked_core(&gt, check_budget, &checked);
                assert!(admitted_res.is_ok());

                // Counted structural identity (equal and differing at the leaf) must stay iterative.
                let mut diff_term = CanonicalTerm::Falsum;
                for _ in 0..depth {
                    diff_term = CanonicalTerm::not(diff_term);
                }
                let (eq_res, _) = counted_canonical_identity(depth + 100, &term, &term);
                assert_eq!(eq_res, Ok(true));
                let (neq_res, _) =
                    counted_canonical_identity_detailed(depth + 100, &term, &diff_term);
                assert!(matches!(
                    neq_res,
                    Ok(CountedIdentityResult::Different(ref diff))
                        if diff.truncated && diff.path.len() == 12
                ));
            })
            .expect("spawn bounded-stack test thread");
        handle
            .join()
            .expect("deep counted core check must not overflow stack");
    }

    #[test]
    fn iterative_drop_handles_deep_terms_types_and_contexts_on_small_stack() {
        let handle = std::thread::Builder::new()
            .name("deep-iterative-drop".into())
            .stack_size(4 * 1024 * 1024)
            .spawn(|| {
                let mut term: CanonicalTerm<u32> = CanonicalTerm::Truth;
                for _ in 0..100_000 {
                    term = CanonicalTerm::not(term);
                }
                drop(term);

                let mut ty = CoreType::Prop;
                for _ in 0..50_000 {
                    ty = CoreType::arrow(CoreType::Set, ty);
                }
                drop(ty);

                let mut ctx = CoreContext::empty();
                for _ in 0..50_000 {
                    ctx = ctx.push(CoreType::Set);
                }
                drop(ctx);
            })
            .expect("spawn 4 MiB stack test thread");
        handle.join().expect(
            "dropping deep CanonicalTerm, CoreType, and CoreContext must not overflow stack",
        );
    }

    #[test]
    fn p2_5_decoder_budget_admit_input_is_cumulative() {
        let mut limits = DecoderLimits::standard();
        limits.maximum_input_bytes = 100;
        let mut budget = DecoderBudget::new(limits);
        assert!(budget.admit_input(60).is_ok());
        assert!(budget.admit_input(40).is_ok());
        let err = budget
            .admit_input(1)
            .expect_err("cumulative admit_input must reject total > maximum_input_bytes");
        assert_eq!(err.resource, DecoderResource::InputBytes);
        assert_eq!(err.requested, 101);
        assert_eq!(err.limit, 100);
        assert_eq!(budget.usage().largest_input_bytes, 60);
    }

    #[test]
    fn p3_tcb_counted_binder_at_and_iterative_traversals_on_small_stack() {
        use std::collections::hash_map::DefaultHasher;
        use std::collections::BTreeMap;
        use std::hash::{Hash, Hasher};

        fn hash_of<T: Hash>(v: &T) -> u64 {
            let mut h = DefaultHasher::new();
            v.hash(&mut h);
            h.finish()
        }

        // 1. `counted_binder_at` must return the original unbound index (5), not `index - ctx.len()` (3).
        let gt = GlobalTyping::from_lookup(|_: &u32| None);
        let ctx = CoreContext::empty()
            .push(CoreType::Set)
            .push(CoreType::Prop);
        let (res, _) =
            counted_check_scoped_canonical_core(&gt, 1_000, &ctx, &CanonicalTerm::Bound(5));
        assert_eq!(
            res,
            Err(CountedCoreFailure::OperationFailed(
                CoreCheckError::UnboundCoreIndex(5)
            ))
        );

        // 2. Small-stack (2 MiB) deep-AST and exponential-shared-DAG stress across all core operations.
        let handle = std::thread::Builder::new()
            .name("p3-tcb-deep-iterative".into())
            .stack_size(2 * 1024 * 1024)
            .spawn(move || {
                let gt = GlobalTyping::from_lookup(|g: &u32| match *g {
                    1 => Some(CoreType::Prop),
                    2 => Some(CoreType::Set),
                    _ => None,
                });

                // Deep 8,000-level CoreType chain
                let mut ty_a = CoreType::Prop;
                let mut ty_b = CoreType::Prop;
                let mut ty_c = CoreType::Set;
                for _ in 0..8_000 {
                    ty_a = CoreType::arrow(CoreType::Set, ty_a);
                    ty_b = CoreType::arrow(CoreType::Set, ty_b);
                    ty_c = CoreType::arrow(CoreType::Set, ty_c);
                }
                assert_eq!(ty_a, ty_b);
                assert_eq!(hash_of(&ty_a), hash_of(&ty_b));
                assert_eq!(ty_a.cmp(&ty_b), std::cmp::Ordering::Equal);
                assert_eq!(ty_a.cmp(&ty_c), std::cmp::Ordering::Less);

                // Shared 50-level exponential CoreType DAG (2^50 tree paths)
                let mut dag_ty_1 = CoreType::Prop;
                let mut dag_ty_2 = CoreType::Prop;
                for _ in 0..50 {
                    dag_ty_1 = CoreType::arrow(dag_ty_1.clone(), dag_ty_1);
                    dag_ty_2 = CoreType::arrow(dag_ty_2.clone(), dag_ty_2);
                }
                assert_eq!(dag_ty_1, dag_ty_2);
                assert_eq!(hash_of(&dag_ty_1), hash_of(&dag_ty_2));
                assert_eq!(dag_ty_1.cmp(&dag_ty_2), std::cmp::Ordering::Equal);

                // Deep 8,000-level CanonicalTerm chain
                let mut term_a: CanonicalTerm<u32> = CanonicalTerm::Global(1);
                let mut term_b: CanonicalTerm<u32> = CanonicalTerm::Global(1);
                let mut term_c: CanonicalTerm<u32> = CanonicalTerm::Falsum;
                for _ in 0..8_000 {
                    term_a = CanonicalTerm::not(term_a);
                    term_b = CanonicalTerm::not(term_b);
                    term_c = CanonicalTerm::not(term_c);
                }
                assert_eq!(term_a, term_b);
                assert_eq!(hash_of(&term_a), hash_of(&term_b));
                assert_eq!(term_a.cmp(&term_b), std::cmp::Ordering::Equal);
                assert_eq!(term_a.cmp(&term_c), std::cmp::Ordering::Less);
                assert_eq!(term_a.globals().into_iter().collect::<Vec<_>>(), vec![1]);
                let (cg, _) = counted_canonical_globals(100_000, &term_a);
                assert_eq!(cg.unwrap().into_iter().collect::<Vec<_>>(), vec![1]);
                let mapped = term_a.map_globals(&mut |g| g + 10);
                assert_eq!(mapped.globals().into_iter().collect::<Vec<_>>(), vec![11]);
                let shifted = shift_canonical(2, 0, &term_a);
                assert_eq!(shifted, term_a);
                let inst = instantiate_canonical(&CanonicalTerm::Truth, &term_a);
                assert_eq!(inst, term_a);
                assert!(canonical_closed_with::<_, std::convert::Infallible, _>(
                    &mut || Ok(()),
                    &term_a
                )
                .unwrap());
                assert_eq!(
                    compare_canonical_with::<_, std::convert::Infallible, _>(
                        &mut || Ok(()),
                        &term_a,
                        &term_c
                    )
                    .unwrap(),
                    std::cmp::Ordering::Less
                );
                let norm = beta_normalize_canonical(&term_a);
                assert_eq!(norm, term_a);

                // Occurrence analysis (uncounted & counted), rebasing, scoped prefix instantiation,
                // and occurrence replacement on deep 4,000-level terms + iterative CheckedOccurrence drop.
                let mut deep_bound: CanonicalTerm<u32> = CanonicalTerm::eq_term(
                    CoreType::Set,
                    CanonicalTerm::Bound(0),
                    CanonicalTerm::Global(2),
                );
                for _ in 0..4_000 {
                    deep_bound = CanonicalTerm::not(deep_bound);
                }
                let one_ctx = CoreContext::empty().push(CoreType::Set);
                let occ = analyse_canonical_occurrences(&gt, &one_ctx, &deep_bound).unwrap();
                assert_eq!(occ.core_type(), &CoreType::Prop);
                drop(occ);
                let (cocc, _) =
                    counted_analyse_canonical_occurrences(&gt, 1_000_000, &one_ctx, &deep_bound);
                let cocc = cocc.unwrap();
                assert_eq!(cocc.core_type(), &CoreType::Prop);
                drop(cocc);

                let scoped_body = check_scoped_canonical_core(&gt, &one_ctx, &deep_bound).unwrap();
                let repl_val = check_scoped_canonical_core(
                    &gt,
                    &CoreContext::empty(),
                    &CanonicalTerm::Global(2),
                )
                .unwrap();
                let mut repls = BTreeMap::new();
                repls.insert(0usize, repl_val.clone());
                let (inst_res, _) =
                    counted_instantiate_scoped_prefix(1_000_000, 1, &repls, &scoped_body);
                assert!(matches!(
                    inst_res.unwrap(),
                    ScopedInstantiationResult::Closed(_)
                ));

                // Occurrence replacement on deep 4,000-level term
                let mut deep_repl_target: CanonicalTerm<u32> = CanonicalTerm::Global(1);
                for _ in 0..4_000 {
                    deep_repl_target = CanonicalTerm::not(deep_repl_target);
                }
                let orig_sc =
                    check_scoped_canonical_core(&gt, &CoreContext::empty(), &deep_repl_target)
                        .unwrap();
                let g1_sc = check_scoped_canonical_core(
                    &gt,
                    &CoreContext::empty(),
                    &CanonicalTerm::Global(1),
                )
                .unwrap();
                let t_sc =
                    check_scoped_canonical_core(&gt, &CoreContext::empty(), &CanonicalTerm::Truth)
                        .unwrap();
                let (rep_res, _) =
                    counted_replace_scoped_core_occurrence(1_000_000, &g1_sc, &t_sc, &orig_sc);
                assert!(rep_res.unwrap().is_some());

                // Shared 50-level exponential CanonicalTerm DAG (2^50 paths)
                let mut dag_1: CanonicalTerm<u32> = CanonicalTerm::Global(1);
                let mut dag_2: CanonicalTerm<u32> = CanonicalTerm::Global(1);
                for _ in 0..50 {
                    dag_1 = CanonicalTerm::and(dag_1.clone(), dag_1);
                    dag_2 = CanonicalTerm::and(dag_2.clone(), dag_2);
                }
                assert_eq!(dag_1, dag_2);
                assert_eq!(hash_of(&dag_1), hash_of(&dag_2));
                assert_eq!(dag_1.cmp(&dag_2), std::cmp::Ordering::Equal);
                assert_eq!(dag_1.globals().len(), 1);
            })
            .expect("spawn 2 MiB stack thread");
        handle
            .join()
            .expect("iterative felix-core operations must not overflow 2 MiB stack");
    }

    #[test]
    fn r1_group1_core_dag_ops_overflow_and_builder_hardening() {
        use std::collections::BTreeMap;
        use std::convert::Infallible;

        // 1. G1-5: `counted_instantiate_scoped_prefix` with huge `binder_count = usize::MAX`
        //    must return StructuralWorkExhausted / PrefixTooLong, never OOM/panic!
        let gt = GlobalTyping::from_lookup(|_: &u32| None);
        let body =
            check_scoped_canonical_core(&gt, &CoreContext::empty(), &CanonicalTerm::Truth).unwrap();
        let (res, _) = counted_instantiate_scoped_prefix(0, usize::MAX, &BTreeMap::new(), &body);
        assert!(matches!(
            res,
            Err(CountedCoreFailure::StructuralWorkExhausted)
        ));
        let (res2, _) = counted_instantiate_scoped_prefix(10, usize::MAX, &BTreeMap::new(), &body);
        assert!(matches!(
            res2,
            Err(CountedCoreFailure::OperationFailed(
                ScopedInstantiationError::PrefixTooLong { .. }
            ))
        ));

        // 2. G1-6: de Bruijn arithmetic overflow guards (`arity = usize::MAX`, `Bound(usize::MAX)`).
        let lam_b1: CanonicalTerm<u32> = CanonicalTerm::lam(CoreType::Set, CanonicalTerm::Bound(1));
        let (slot_res, _) =
            counted_instantiate_canonical_slots(100, usize::MAX, &BTreeMap::new(), &lam_b1);
        assert_eq!(
            slot_res,
            Err(CountedCoreFailure::OperationFailed(0)),
            "depth + usize::MAX must never wrap around"
        );
        let (shift_res, _) =
            counted_shift_canonical(100, 1, 0, &CanonicalTerm::<u32>::Bound(usize::MAX));
        assert_eq!(
            shift_res.unwrap(),
            CanonicalTerm::Bound(usize::MAX),
            "shifting Bound(usize::MAX) must saturate rather than wrapping to Bound(0)"
        );

        // 3. G1-7a: `DecoderBudget::charge_elements` must saturate instead of panicking/wrapping.
        let mut budget = DecoderBudget::new(DecoderLimits::standard());
        budget.charge_elements(1).unwrap();
        let err = budget.charge_elements(u128::MAX).unwrap_err();
        assert_eq!(err.requested, u128::MAX);

        // 4. G1-2, G1-3, G1-4, G1-7b: 50-level shared diamond DAGs (2^50 paths) and 10k-deep
        //    chains across shift, instantiate, eliminate_void, foundation_axiom_dependencies,
        //    scoped_set_induction_instance, and run_closed_builder on a 2 MiB stack!
        let handle = std::thread::Builder::new()
            .name("r1-g1-core-dag-and-stack".into())
            .stack_size(2 * 1024 * 1024)
            .spawn(|| {
                let void_gt = GlobalTyping::from_lookup(|_: &Infallible| None);
                let mut dag_void: CanonicalTerm<Infallible> = CanonicalTerm::eq_term(
                    CoreType::Set,
                    CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty),
                    CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty),
                );
                for _ in 0..50 {
                    dag_void = CanonicalTerm::and(dag_void.clone(), dag_void);
                }
                let frozen_void = check_canonical_core(&void_gt, &dag_void).unwrap();
                let lifted: FrozenCheckedCore<u32> = frozen_void.eliminate_void();
                let shifted = shift_canonical(3, 0, lifted.term());
                let inst = instantiate_canonical(&CanonicalTerm::Truth, &shifted);
                let deps = foundation_axiom_dependencies(&inst);
                assert!(deps.contains(&FoundationAxiomTag::EmptyCharacteristic));

                // `scoped_set_induction_instance` on 50-level DAG over `Bound(0)`
                let u_gt = GlobalTyping::from_lookup(|_: &u32| None);
                let mut dag_b0: CanonicalTerm<u32> = CanonicalTerm::eq_term(
                    CoreType::Set,
                    CanonicalTerm::Bound(0),
                    CanonicalTerm::Bound(0),
                );
                for _ in 0..50 {
                    dag_b0 = CanonicalTerm::and(dag_b0.clone(), dag_b0);
                }
                let sc_b0 = check_scoped_canonical_core(
                    &u_gt,
                    &CoreContext::empty().push(CoreType::Set),
                    &dag_b0,
                )
                .unwrap();
                assert!(scoped_set_induction_instance(0, &sc_b0).is_some());

                // 10,000-deep chain on `foundation_axiom_dependencies` + `scoped_set_induction_instance`
                let mut deep_b0: CanonicalTerm<u32> = CanonicalTerm::eq_term(
                    CoreType::Set,
                    CanonicalTerm::Bound(0),
                    CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty),
                );
                for _ in 0..10_000 {
                    deep_b0 = CanonicalTerm::not(deep_b0);
                }
                assert!(foundation_axiom_dependencies(&deep_b0)
                    .contains(&FoundationAxiomTag::EmptyCharacteristic));
                let sc_deep = check_scoped_canonical_core(
                    &u_gt,
                    &CoreContext::empty().push(CoreType::Set),
                    &deep_b0,
                )
                .unwrap();
                assert!(scoped_set_induction_instance(0, &sc_deep).is_some());

                // `run_closed_builder` 50-level DAG and 10,000-deep chain (freeze_resolved + ResolvedTerm::Drop)
                let built_dag = run_closed_builder(u_gt.clone(), |b| {
                    let mut e = b.falsum()?;
                    for _ in 0..50 {
                        e = b.conjunction(e.clone(), e)?;
                    }
                    Ok(e)
                })
                .expect("50-level DAG in CoreBuilder must freeze in O(V)");
                assert_eq!(built_dag.core_type(), &CoreType::Prop);

                let built_deep = run_closed_builder(u_gt, |b| {
                    let mut e = b.falsum()?;
                    for _ in 0..10_000 {
                        e = b.negation(e)?;
                    }
                    Ok(e)
                })
                .expect("10k-deep chain in CoreBuilder must freeze & drop iteratively");
                assert_eq!(built_deep.core_type(), &CoreType::Prop);
            })
            .expect("spawn 2 MiB stack thread");
        handle.join().unwrap();
    }

    #[test]
    fn r2_group1_core_sealing_overflow_debug_and_dag_memo() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        use std::sync::Arc;

        // 1. R2-G1-1: Cross-snapshot global typing confusion is rejected by all combinators.
        let gt_fn = GlobalTyping::from_lookup(|g: &u32| match g {
            0 => Some(CoreType::arrow(CoreType::Set, CoreType::Prop)),
            1 => Some(CoreType::Set),
            _ => None,
        });
        let gt_prop = GlobalTyping::from_lookup(|g: &u32| match g {
            0 => Some(CoreType::Prop),
            1 => Some(CoreType::Set),
            _ => None,
        });
        let ctx = CoreContext::empty();
        let g0_fn = check_scoped_canonical_core(&gt_fn, &ctx, &CanonicalTerm::Global(0)).unwrap();
        let g1_set = check_scoped_canonical_core(&gt_fn, &ctx, &CanonicalTerm::Global(1)).unwrap();
        let g0_prop =
            check_scoped_canonical_core(&gt_prop, &ctx, &CanonicalTerm::Global(0)).unwrap();
        let g0_app_g1 = apply_scoped_core(&g0_fn, &g1_set).expect("same snapshot composes");
        assert!(imply_scoped_core(&g0_app_g1, &g0_prop).is_none());
        assert!(conjoin_exact_scoped_core(&g0_app_g1, &g0_prop).is_none());
        assert!(conjoin_scoped_core(&g0_app_g1, &g0_prop).is_none());
        assert!(disjoin_scoped_core(&g0_app_g1, &g0_prop).is_none());
        assert!(equal_scoped_core(&g0_app_g1, &g0_prop).is_none());
        let (counted_conj, _) = counted_conjoin_exact_scoped_core(1_000, &g0_app_g1, &g0_prop);
        assert!(matches!(
            counted_conj,
            Err(CountedCoreFailure::OperationFailed(
                ScopedConjunctionError::GlobalTypingMismatch { .. }
            ))
        ));
        let body_binder = check_scoped_canonical_core(
            &gt_fn,
            &ctx.push(CoreType::Prop),
            &CanonicalTerm::and(
                CanonicalTerm::app(CanonicalTerm::Global(0), CanonicalTerm::Global(1)),
                CanonicalTerm::Bound(0),
            ),
        )
        .unwrap();
        assert!(matches!(
            instantiate_scoped_core(&g0_prop, &body_binder),
            Err(ScopedInstantiationError::GlobalTypingMismatch { .. })
        ));
        let (counted_inst, _) = counted_instantiate_scoped_core(1_000, &g0_prop, &body_binder);
        assert!(matches!(
            counted_inst,
            Err(CountedCoreFailure::OperationFailed(
                ScopedInstantiationError::GlobalTypingMismatch { .. }
            ))
        ));
        assert!(matches!(
            replace_scoped_core_occurrence(&g0_app_g1, &g0_prop, &g0_app_g1),
            Err(ScopedOccurrenceReplacementError::GlobalTypingMismatch { .. })
        ));
        let (counted_repl, _) =
            counted_replace_scoped_core_occurrence(1_000, &g0_app_g1, &g0_prop, &g0_app_g1);
        assert!(matches!(
            counted_repl,
            Err(CountedCoreFailure::OperationFailed(
                ScopedOccurrenceReplacementError::GlobalTypingMismatch { .. }
            ))
        ));

        // Interior-mutable GlobalTyping closure flipping `Global(0)` mid-term is caught!
        let flips = Arc::new(AtomicUsize::new(0));
        let flips_c = Arc::clone(&flips);
        let gt_mut = GlobalTyping::from_lookup(move |g: &u32| {
            if *g == 0 {
                let n = flips_c.fetch_add(1, Ordering::SeqCst);
                if n.is_multiple_of(2) {
                    Some(CoreType::arrow(CoreType::Set, CoreType::Prop))
                } else {
                    Some(CoreType::Set)
                }
            } else {
                None
            }
        });
        let self_app_distinct =
            CanonicalTerm::app(CanonicalTerm::Global(0), CanonicalTerm::Global(0));
        assert!(matches!(
            check_canonical_core(&gt_mut, &self_app_distinct),
            Err(CoreCheckError::InconsistentGlobalTyping { .. })
        ));
        // Even with shared Arc child!
        flips.store(0, Ordering::SeqCst);
        let shared_g0 = Arc::new(CanonicalTerm::Global(0u32));
        let self_app_shared = CanonicalTerm::App(Arc::clone(&shared_g0), shared_g0);
        assert!(matches!(
            check_canonical_core(&gt_mut, &self_app_shared),
            Err(CoreCheckError::InconsistentGlobalTyping { .. })
        ));
        flips.store(0, Ordering::SeqCst);
        let (counted_mut, _) =
            counted_check_scoped_canonical_core(&gt_mut, 1_000, &ctx, &self_app_distinct);
        assert!(matches!(
            counted_mut,
            Err(CountedCoreFailure::OperationFailed(
                CoreCheckError::InconsistentGlobalTyping { .. }
            ))
        ));
        flips.store(0, Ordering::SeqCst);
        assert!(matches!(
            analyse_canonical_occurrences(&gt_mut, &ctx, &self_app_shared),
            Err(CoreCheckError::InconsistentGlobalTyping { .. })
        ));
        flips.store(0, Ordering::SeqCst);
        assert!(run_closed_builder(gt_mut, |b| {
            let f = b.use_global(0)?;
            let a = b.use_global(0)?;
            b.apply(f, a)
        })
        .is_err());

        // 2. R2-G1-4: De Bruijn boundary `usize::MAX` never saturates or captures!
        let max_bound: CanonicalTerm<u32> =
            CanonicalTerm::lam(CoreType::Set, CanonicalTerm::Bound(usize::MAX));
        assert_eq!(shift_canonical(1, usize::MAX, &max_bound), max_bound);
        assert_eq!(
            instantiate_canonical_at(usize::MAX, &CanonicalTerm::Truth, &max_bound),
            max_bound
        );

        // 3. R2-G1-5 & R2-G1-6 on a tight 512 KiB stack!
        let handle = std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                // Deep 20,000-level CoreType, CanonicalTerm, CheckedOccurrence `fmt::Debug`
                let mut deep_ty = CoreType::Set;
                for _ in 0..20_000 {
                    deep_ty = CoreType::arrow(CoreType::Set, deep_ty);
                }
                let ty_dbg = format!("{deep_ty:?}");
                assert!(ty_dbg.contains("<...>"));

                let mut deep_term: CanonicalTerm<u32> = CanonicalTerm::Truth;
                for _ in 0..20_000 {
                    deep_term = CanonicalTerm::not(deep_term);
                }
                let term_dbg = format!("{deep_term:?}");
                assert!(term_dbg.contains("<...>"));

                let empty_gt = GlobalTyping::from_lookup(|_: &u32| None);
                let deep_occ =
                    analyse_canonical_occurrences(&empty_gt, &CoreContext::empty(), &deep_term)
                        .unwrap();
                let occ_dbg = format!("{deep_occ:?}");
                assert!(occ_dbg.contains("<...>"));

                // 40-level shared DAG (`2^40` tree nodes): map_globals, beta_normalize, analyse_canonical_occurrences, abstract_canonical_occurrence
                let gt_p = GlobalTyping::from_lookup(|g: &u32| (*g == 7).then_some(CoreType::Prop));
                let mut dag: CanonicalTerm<u32> = CanonicalTerm::Global(7);
                for _ in 0..40 {
                    dag = CanonicalTerm::and(dag.clone(), dag);
                }
                let mapped = dag.map_globals(&mut |g| g + 1);
                assert!(mapped.globals().contains(&8));
                let norm = beta_normalize_canonical(&dag);
                assert_eq!(norm, dag);
                let occ =
                    analyse_canonical_occurrences(&gt_p, &CoreContext::empty(), &dag).unwrap();
                assert_eq!(occ.core_type(), &CoreType::Prop);
                let dag_sc =
                    check_scoped_canonical_core(&gt_p, &CoreContext::empty(), &dag).unwrap();
                let g7_sc = check_scoped_canonical_core(
                    &gt_p,
                    &CoreContext::empty(),
                    &CanonicalTerm::Global(7),
                )
                .unwrap();
                let truth_sc = check_scoped_canonical_core(
                    &gt_p,
                    &CoreContext::empty(),
                    &CanonicalTerm::Truth,
                )
                .unwrap();
                assert!(replace_scoped_core_occurrence(&g7_sc, &truth_sc, &dag_sc)
                    .unwrap()
                    .is_some());

                // Untyped omega `(λx. x x)(λx. x x)` terminates cleanly under `MAX_BETA_STEPS`.
                let self_app = CanonicalTerm::<u32>::lam(
                    CoreType::Set,
                    CanonicalTerm::app(CanonicalTerm::Bound(0), CanonicalTerm::Bound(0)),
                );
                let omega = CanonicalTerm::app(self_app.clone(), self_app);
                let _ = beta_normalize_canonical(&omega);
            })
            .expect("spawn 512 KiB stack thread");
        handle.join().unwrap();
    }

    #[test]
    fn r3_group1_core_freeze_capture_alternating_binders_and_occ_budget() {
        // 1. R3-G1-1: Shared `CheckedExpr` under distinct binders at the SAME depth
        //    must NOT mis-bind via `(ptr, depth)` memo collision!
        let gt_p = GlobalTyping::from_lookup(|g: &u32| match *g {
            1 => Some(CoreType::arrow(CoreType::Set, CoreType::Prop)),
            2 => Some(CoreType::Prop),
            _ => None,
        });
        let frozen_shared = run_closed_builder(gt_p.clone(), |b| {
            b.for_all(CoreType::Set, |b, x| {
                let g1 = b.use_global(1)?;
                let lx = b.use_local(&x)?;
                let px = b.apply(g1, lx)?;
                // Reuse the exact same `px` under two different same-depth binder extensions:
                // branch 1 binds `y: Set` (depth 2: `[x, y]` -> `x` is Bound(1))
                // branch 2 binds `z: Prop` (depth 2: `[x, z]` -> `x` is Bound(1), `z` is Bound(0))
                let br1 = b.for_all(CoreType::Set, |b, y| {
                    let g1_inner = b.use_global(1)?;
                    let ly = b.use_local(&y)?;
                    let py = b.apply(g1_inner, ly)?;
                    b.conjunction(px.clone(), py)
                })?;
                let br2 = b.for_all(CoreType::Prop, |b, z| {
                    let lz = b.use_local(&z)?;
                    b.imply(lz, px.clone())
                })?;
                b.conjunction(br1, br2)
            })
        })
        .expect("shared CheckedExpr across distinct same-depth binders must freeze cleanly");
        // Re-check under `gt_p` verifies exact de Bruijn indices (`x` has type `Set`, `z` has `Prop`).
        let admitted = frozen_shared
            .admit(&gt_p)
            .expect("frozen term must remain well-typed under gt_p");
        assert_eq!(admitted.core_type(), &CoreType::Prop);

        // 2. R3-G1-1: 40-level shared closed DAG inside `run_closed_builder` freezes in O(V)!
        let frozen_dag = run_closed_builder(gt_p.clone(), |b| {
            let mut cur = b.use_global(2)?;
            for _ in 0..40 {
                let f1 = b.for_all(CoreType::Set, |_b, _x| Ok(cur.clone()))?;
                let f2 = b.for_all(CoreType::Prop, |_b, _y| Ok(cur.clone()))?;
                cur = b.conjunction(f1, f2)?;
            }
            Ok(cur)
        })
        .expect("40-level alternating-binder closed DAG must freeze in O(V)");
        assert_eq!(frozen_dag.core_type(), &CoreType::Prop);

        // 3. R3-G1-2: 40-level alternating-binder closed DAG `f_40` (`2^40` binder contexts):
        //    `check_canonical_core` and `admit` succeed in O(V) milliseconds!
        let mut f40: CanonicalTerm<u32> = CanonicalTerm::Global(2);
        for _ in 0..40 {
            let a = CanonicalTerm::forall(CoreType::Set, f40.clone());
            let b = CanonicalTerm::forall(CoreType::Prop, f40);
            f40 = CanonicalTerm::and(a, b);
        }
        let checked_f40 = check_canonical_core(&gt_p, &f40)
            .expect("R3-G1-2: check_canonical_core on f_40 must succeed in O(V)");
        assert_eq!(checked_f40.admit(&gt_p).unwrap(), checked_f40);
        // `analyse_canonical_occurrences` fails closed with `StructuralLimitExceeded` instead of OOM/hang!
        let occ_err = analyse_canonical_occurrences(&gt_p, &CoreContext::empty(), &f40).expect_err(
            "R3-G1-2: analyse_canonical_occurrences on 2^40 distinct scopes must fail closed",
        );
        assert_eq!(occ_err, CoreCheckError::StructuralLimitExceeded);

        // 4. R3-G1-2: Budgeted admission fails closed on oversized terms.
        let mut chain: CanonicalTerm<std::convert::Infallible> = CanonicalTerm::Truth;
        for _ in 0..5_000 {
            chain = CanonicalTerm::not(chain);
        }
        let checked_chain = check_canonical_core(&empty_global_typing(), &chain).unwrap();
        let (res_tight, _) = checked_chain.admit_with_budget(&empty_global_typing(), 256);
        assert_eq!(res_tight, Err(CountedCoreFailure::StructuralWorkExhausted));

        // 5. R3-G1-3: 4,096 distinct globals in a balanced tree complete in O(N) without O(N^2) merge!
        let gt_many = GlobalTyping::from_lookup(|g: &u32| (*g < 4096).then_some(CoreType::Prop));
        let mut layer: Vec<CanonicalTerm<u32>> = (0..4096u32).map(CanonicalTerm::Global).collect();
        while layer.len() > 1 {
            let mut next = Vec::with_capacity(layer.len() / 2);
            for pair in layer.chunks_exact(2) {
                next.push(CanonicalTerm::and(pair[0].clone(), pair[1].clone()));
            }
            layer = next;
        }
        let wide_root = layer.pop().unwrap();
        let occ_uncounted =
            analyse_canonical_occurrences(&gt_many, &CoreContext::empty(), &wide_root)
                .expect("R3-G1-3: uncounted occurrence analysis over 4096 globals must be O(N)");
        assert_eq!(
            occ_uncounted.scoped_core().global_type_entries().len(),
            4096
        );
        let (occ_counted_res, _) = counted_analyse_canonical_occurrences(
            &gt_many,
            1_000_000,
            &CoreContext::empty(),
            &wide_root,
        );
        let occ_counted = occ_counted_res
            .expect("R3-G1-3: counted occurrence analysis over 4096 globals must be O(N)");
        assert_eq!(occ_counted.scoped_core().global_type_entries().len(), 4096);
    }

    #[test]
    fn r4_group1_core_bound_max_infer_cap_and_dag_shift_inst() {
        use std::convert::Infallible;

        // 1. R4-G1-1: `Bound(usize::MAX)` inside a non-leaf term must return
        //    `Err(UnboundCoreIndex(usize::MAX))`, never panic (overflow in debug / OOB in release).
        let bad = CanonicalTerm::<Infallible>::not(CanonicalTerm::Bound(usize::MAX));
        assert_eq!(
            check_canonical_core(&empty_global_typing(), &bad),
            Err(CoreCheckError::UnboundCoreIndex(usize::MAX))
        );
        let (bad_budgeted, _) = check_scoped_canonical_core_with_budget(
            &empty_global_typing(),
            100,
            &CoreContext::empty(),
            &bad,
        );
        assert_eq!(
            bad_budgeted,
            Err(CountedCoreFailure::OperationFailed(
                CoreCheckError::UnboundCoreIndex(usize::MAX)
            ))
        );
        // Variant: under a binder, `Bound(usize::MAX)` reports its exact site-local
        // de Bruijn index (`usize::MAX`), matching `counted_check_scoped_canonical_core`
        // and Haskell `Core.hs:2684` (`R13-G1-2`).
        let bad_under = CanonicalTerm::<Infallible>::forall(
            CoreType::Prop,
            CanonicalTerm::and(CanonicalTerm::Bound(0), CanonicalTerm::Bound(usize::MAX)),
        );
        assert_eq!(
            check_canonical_core(&empty_global_typing(), &bad_under),
            Err(CoreCheckError::UnboundCoreIndex(usize::MAX))
        );
        // `And` validates lhs operand type before inferring rhs (`Core.hs:2729-2734`, `R15-G1-P3-1`).
        let bad_lhs_first = CanonicalTerm::<Infallible>::forall(
            CoreType::Set,
            CanonicalTerm::and(CanonicalTerm::Bound(0), CanonicalTerm::Bound(usize::MAX)),
        );
        assert_eq!(
            check_canonical_core(&empty_global_typing(), &bad_lhs_first),
            Err(CoreCheckError::ExpectedCoreType {
                expected: CoreType::Prop,
                actual: CoreType::Set,
            })
        );

        // 2. R4-G1-2: Valid closed monomorphic HOL DAG with 2^40 distinct free-variable type
        //    assignments must fail closed with `StructuralLimitExceeded` in unbudgeted mode
        //    rather than hanging / OOMing.
        let n = 40usize;
        let mut leaf: CanonicalTerm<Infallible> = CanonicalTerm::Truth;
        for i in 0..n {
            let app =
                CanonicalTerm::app(CanonicalTerm::Bound(2 * i), CanonicalTerm::Bound(2 * i + 1));
            leaf = CanonicalTerm::and(app, leaf);
        }
        let mut cur = leaf;
        for _ in 0..n {
            let a = CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::forall(CoreType::arrow(CoreType::Set, CoreType::Prop), cur.clone()),
            );
            let b = CanonicalTerm::forall(
                CoreType::Prop,
                CanonicalTerm::forall(CoreType::arrow(CoreType::Prop, CoreType::Prop), cur),
            );
            cur = CanonicalTerm::and(a, b);
        }
        assert_eq!(
            check_canonical_core(&empty_global_typing(), &cur),
            Err(CoreCheckError::StructuralLimitExceeded),
            "R4-G1-2: 2^40-assignment shared DAG must fail closed cleanly"
        );

        // 3. R4-G1-4: `shift_canonical` and `instantiate_canonical` short-circuit closed subterms
        //    in O(V) without quadratic O(k^2) or O(L*M) allocation blowup.
        let mut tk: CanonicalTerm<Infallible> = CanonicalTerm::Truth;
        for _ in 0..5_000 {
            tk = CanonicalTerm::and(CanonicalTerm::forall(CoreType::Set, tk.clone()), tk);
        }
        let shifted_tk = shift_canonical(1, 0, &tk);
        assert_eq!(shifted_tk, tk);
        let (counted_shifted, rem_after) = counted_shift_canonical(20_000, 1, 0, &tk);
        assert_eq!(counted_shifted.unwrap(), tk);
        assert!(rem_after > 0);

        // Closed `arg = Not^2000(Truth)` substituted under 1500 binders completes in O(L + M).
        let mut body: CanonicalTerm<Infallible> = CanonicalTerm::Bound(1500);
        for d in (1..=1500).rev() {
            body = CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::and(CanonicalTerm::Bound(d), body),
            );
        }
        let mut arg: CanonicalTerm<Infallible> = CanonicalTerm::Truth;
        for _ in 0..2_000 {
            arg = CanonicalTerm::not(arg);
        }
        let (inst_res, _) = counted_instantiate_canonical(50_000, &arg, &body);
        assert!(inst_res.is_ok());

        // Positive: open argument shifting still shifts correctly at each binder depth.
        let open_body = CanonicalTerm::<Infallible>::forall(
            CoreType::Set,
            CanonicalTerm::and(CanonicalTerm::Bound(0), CanonicalTerm::Bound(1)),
        );
        let open_arg = CanonicalTerm::<Infallible>::Bound(0);
        let open_inst = instantiate_canonical(&open_arg, &open_body);
        let expected_open = CanonicalTerm::<Infallible>::forall(
            CoreType::Set,
            CanonicalTerm::and(CanonicalTerm::Bound(0), CanonicalTerm::Bound(1)),
        );
        assert_eq!(open_inst, expected_open);
    }

    #[test]
    fn r5_group1_sealed_globals_dag_types_free_sets_and_abstract() {
        use std::collections::hash_map::DefaultHasher;
        use std::convert::Infallible;
        use std::hash::{Hash, Hasher};

        // 1. R5-G1-1: Sealed `global_types` (including hidden globals not syntactically
        //    present in `term`) must be verified & preserved across all admission,
        //    weakening, and occurrence-analysis entry points!
        let gt_set = GlobalTyping::from_lookup(|g: &u32| match *g {
            0 => Some(CoreType::Set),
            1 => Some(CoreType::arrow(CoreType::Set, CoreType::Prop)),
            _ => None,
        });
        let gt_prop = GlobalTyping::from_lookup(|g: &u32| match *g {
            0 => Some(CoreType::Prop),
            1 => Some(CoreType::arrow(CoreType::Prop, CoreType::Prop)),
            _ => None,
        });
        let gt_empty = GlobalTyping::from_lookup(|_: &u32| None);

        let g0_set =
            check_scoped_canonical_core(&gt_set, &CoreContext::empty(), &CanonicalTerm::Global(0))
                .unwrap();
        let truth_clean =
            check_scoped_canonical_core(&gt_set, &CoreContext::empty(), &CanonicalTerm::Truth)
                .unwrap();
        let truth_with_g0 = scoped_with_merged_globals(&truth_clean, &[&g0_set]).unwrap();
        let frozen_with_g0 = truth_with_g0.close().unwrap();

        // Reject under mismatched `gt_prop` and unknown `gt_empty` on every entry point.
        for bad_gt in [&gt_prop, &gt_empty] {
            assert!(frozen_with_g0.admit(bad_gt).is_err());
            assert!(frozen_with_g0.admit_with_budget(bad_gt, 10_000).0.is_err());
            assert!(truth_with_g0.admit(bad_gt).is_err());
            assert!(truth_with_g0.admit_with_budget(bad_gt, 10_000).0.is_err());
            assert!(
                counted_admit_scoped_checked_core(bad_gt, 10_000, &truth_with_g0)
                    .0
                    .is_err()
            );
            assert!(weaken_scoped_core(bad_gt, CoreType::Set, &truth_with_g0).is_err());
            assert!(
                counted_weaken_scoped_core(bad_gt, 10_000, CoreType::Set, &truth_with_g0)
                    .0
                    .is_err()
            );
            assert!(counted_analyse_scoped_occurrences_under_binders(
                bad_gt,
                10_000,
                0,
                &truth_with_g0
            )
            .0
            .is_err());
        }

        // Same-root-type `App(Global(1), Global(0))` still Prop under `gt_prop`,
        // yet MUST be rejected because sealed `(0, Set)` conflicts with `gt_prop`!
        let app_set = check_scoped_canonical_core(
            &gt_set,
            &CoreContext::empty(),
            &CanonicalTerm::app(CanonicalTerm::Global(1), CanonicalTerm::Global(0)),
        )
        .unwrap();
        assert!(app_set.admit(&gt_prop).is_err());
        assert!(app_set.admit_with_budget(&gt_prop, 10_000).0.is_err());
        assert!(
            counted_admit_scoped_checked_core(&gt_prop, 10_000, &app_set)
                .0
                .is_err()
        );
        assert!(weaken_scoped_core(&gt_prop, CoreType::Set, &app_set).is_err());
        assert!(
            counted_weaken_scoped_core(&gt_prop, 10_000, CoreType::Set, &app_set)
                .0
                .is_err()
        );

        // Positive: admitting & weakening under compatible `gt_set` succeeds and preserves `(0, Set)`.
        assert_eq!(
            frozen_with_g0.admit(&gt_set).unwrap().global_type_entries(),
            &[(0, CoreType::Set)]
        );
        assert_eq!(
            truth_with_g0
                .admit_with_budget(&gt_set, 10_000)
                .0
                .unwrap()
                .global_type_entries(),
            &[(0, CoreType::Set)]
        );
        assert_eq!(
            counted_admit_scoped_checked_core(&gt_set, 10_000, &truth_with_g0)
                .0
                .unwrap()
                .global_type_entries(),
            &[(0, CoreType::Set)]
        );
        assert_eq!(
            weaken_scoped_core(&gt_set, CoreType::Set, &truth_with_g0)
                .unwrap()
                .global_type_entries(),
            &[(0, CoreType::Set)]
        );
        assert_eq!(
            counted_analyse_scoped_occurrences_under_binders(&gt_set, 10_000, 0, &truth_with_g0)
                .0
                .unwrap()
                .scoped_core()
                .global_type_entries(),
            &[(0, CoreType::Set)]
        );

        // 2. R5-G1-2: `compute_free_indices_dag` avoids O(V * F) cloning on subset unions
        //    and meters non-subset clones against budget.
        let width = 256usize;
        let wide_ctx = CoreContext::from_nearest_first(&vec![CoreType::Prop; width]);
        let mut layer: Vec<CanonicalTerm<Infallible>> =
            (0..width).map(CanonicalTerm::Bound).collect();
        while layer.len() > 1 {
            let mut next = Vec::with_capacity(layer.len() / 2);
            for pair in layer.chunks_exact(2) {
                next.push(CanonicalTerm::and(pair[0].clone(), pair[1].clone()));
            }
            layer = next;
        }
        let mut subset_chain = layer.pop().unwrap();
        for i in 0..256 {
            subset_chain = CanonicalTerm::and(subset_chain, CanonicalTerm::Bound(i % width));
        }
        let (ok_wide, _) = check_scoped_canonical_core_with_budget(
            &empty_global_typing(),
            200_000,
            &wide_ctx,
            &subset_chain,
        );
        assert!(ok_wide.is_ok());
        // Tight budget fails closed when cloning disjoint halves is too expensive.
        let mut half_a = CanonicalTerm::<Infallible>::Bound(0);
        for i in 1..200 {
            half_a = CanonicalTerm::and(half_a, CanonicalTerm::Bound(i));
        }
        let mut half_b = CanonicalTerm::<Infallible>::Bound(200);
        for i in 201..400 {
            half_b = CanonicalTerm::and(half_b, CanonicalTerm::Bound(i));
        }
        let mut merged_chain = CanonicalTerm::and(half_a.clone(), half_b);
        for _ in 0..20 {
            merged_chain = CanonicalTerm::and(merged_chain, half_a.clone());
        }
        let (tight_err, _) = check_scoped_canonical_core_with_budget(
            &empty_global_typing(),
            200,
            &wide_ctx,
            &merged_chain,
        );
        assert_eq!(tight_err, Err(CountedCoreFailure::StructuralWorkExhausted));

        // 3. R5-G1-3: 40-level diamond `CoreType` DAG (2^40 leaves!) completes in O(V)
        //    during `Hash`, `check_canonical_core`, `admit_with_budget`, and
        //    `analyse_canonical_occurrences`, and respects tight budgets!
        let mut t40 = CoreType::Prop;
        for _ in 0..40 {
            t40 = CoreType::arrow(t40.clone(), t40);
        }
        let term_t40 = CanonicalTerm::<Infallible>::forall(
            t40.clone(),
            CanonicalTerm::eq_term(
                t40.clone(),
                CanonicalTerm::Bound(0),
                CanonicalTerm::Bound(0),
            ),
        );
        let mut hasher = DefaultHasher::new();
        term_t40.hash(&mut hasher);
        let _ = hasher.finish();
        let checked_t40 = check_canonical_core(&empty_global_typing(), &term_t40)
            .expect("R5-G1-3: 40-level diamond CoreType DAG must type-check in O(V)");
        assert_eq!(
            checked_t40
                .admit_with_budget(&empty_global_typing(), 5_000)
                .0,
            Ok(checked_t40.clone())
        );
        assert_eq!(
            checked_t40.admit_with_budget(&empty_global_typing(), 10).0,
            Err(CountedCoreFailure::StructuralWorkExhausted)
        );
        assert!(analyse_canonical_occurrences(
            &empty_global_typing(),
            &CoreContext::empty(),
            &term_t40
        )
        .is_ok());

        // 4. R5-G1-5: `replace_scoped_core_occurrence` (`abstract_canonical_occurrence`)
        //    and `scoped_set_induction_instance` (`abstract_selected`) short-circuit closed
        //    subterms in O(V) on a 2,500-level alternating-binder DAG!
        let mut closed_dag: CanonicalTerm<Infallible> = CanonicalTerm::Truth;
        for _ in 0..2_500 {
            closed_dag = CanonicalTerm::and(
                CanonicalTerm::forall(CoreType::Set, closed_dag.clone()),
                closed_dag,
            );
        }
        let ctx_set = CoreContext::from_nearest_first(&[CoreType::Set]);
        let prop_term = CanonicalTerm::and(
            CanonicalTerm::eq_term(
                CoreType::Set,
                CanonicalTerm::Bound(0),
                CanonicalTerm::Bound(0),
            ),
            closed_dag.clone(),
        );
        let prop_sc =
            check_scoped_canonical_core(&empty_global_typing(), &ctx_set, &prop_term).unwrap();
        let (_, _, step, result) = scoped_set_induction_instance(0, &prop_sc)
            .expect("R5-G1-5: scoped_set_induction_instance on closed DAG must finish in O(V)");
        assert_eq!(step.core_type(), &CoreType::Prop);
        assert_eq!(result.core_type(), &CoreType::Prop);

        let eq_sc = check_scoped_canonical_core(
            &empty_global_typing(),
            &ctx_set,
            &CanonicalTerm::eq_term(
                CoreType::Set,
                CanonicalTerm::Bound(0),
                CanonicalTerm::Bound(0),
            ),
        )
        .unwrap();
        let target_sc =
            check_scoped_canonical_core(&empty_global_typing(), &ctx_set, &CanonicalTerm::Truth)
                .unwrap();
        let replaced = replace_scoped_core_occurrence(&eq_sc, &target_sc, &prop_sc)
            .expect("R5-G1-5: replace_scoped_core_occurrence on closed DAG must finish in O(V)")
            .expect("target occurs in prop_sc");
        assert_eq!(
            *replaced.result().term(),
            CanonicalTerm::and(CanonicalTerm::Truth, closed_dag)
        );
    }

    #[test]
    fn r8_group1_core_bound_walk_and_prealloc_budget() {
        // 1. R8-G1-1: `Bound(index)` leaf fast path must meter the `O(index)` context walk!
        let mut ctx = CoreContext::empty();
        for _ in 0..50_000 {
            ctx = ctx.push(CoreType::Prop);
        }
        let deep_bound: CanonicalTerm<usize> = CanonicalTerm::Bound(49_999);
        let gt_empty: GlobalTyping<usize> = GlobalTyping::from_lookup(|_| None);
        let (res, rem) = check_scoped_canonical_core_with_budget(&gt_empty, 100, &ctx, &deep_bound);
        assert!(
            matches!(res, Err(CountedCoreFailure::StructuralWorkExhausted)),
            "R8-G1-1: Bound(49_999) on budget 100 must hit StructuralWorkExhausted, got {res:?} (rem={rem})"
        );
        // Positive: `Bound(0)` succeeds on tiny budget, and `Bound(49_999)` succeeds on ample budget.
        let (ok0, _) =
            check_scoped_canonical_core_with_budget(&gt_empty, 4, &ctx, &CanonicalTerm::Bound(0));
        assert!(ok0.is_ok());
        let (ok_deep, _) =
            check_scoped_canonical_core_with_budget(&gt_empty, 60_000, &ctx, &deep_bound);
        assert!(ok_deep.is_ok());

        // 2. R8-G1-2: Pre-budget `Vec::with_capacity` in `infer_canonical_core_inner` and
        //    `counted_merge_global_types` must not allocate proportional to huge input on tiny budget.
        let not_truth: CanonicalTerm<usize> = CanonicalTerm::not(CanonicalTerm::Truth);
        let (res_nonleaf, _) =
            check_scoped_canonical_core_with_budget(&gt_empty, 5, &ctx, &not_truth);
        assert!(matches!(
            res_nonleaf,
            Err(CountedCoreFailure::StructuralWorkExhausted)
        ));

        let gt_all: GlobalTyping<usize> = GlobalTyping::from_lookup(|_| Some(CoreType::Set));
        let mut big_term: CanonicalTerm<usize> = CanonicalTerm::Truth;
        for g in 0..5_000 {
            big_term = CanonicalTerm::and(
                big_term,
                CanonicalTerm::eq_term(
                    CoreType::Set,
                    CanonicalTerm::Global(g),
                    CanonicalTerm::Global(g),
                ),
            );
        }
        let s1 = check_scoped_canonical_core(&gt_all, &CoreContext::empty(), &big_term).unwrap();
        let s2 = check_scoped_canonical_core(
            &gt_all,
            &CoreContext::empty(),
            &CanonicalTerm::Global(99_999),
        )
        .unwrap();
        let (merge_res, _) = counted_scoped_with_merged_globals(0, &s1, &[&s2]);
        assert!(matches!(
            merge_res,
            Err(CountedCoreFailure::StructuralWorkExhausted)
        ));
        let (merge_ok, _) = counted_scoped_with_merged_globals(20_000, &s1, &[&s2]);
        assert!(merge_ok.is_ok());
    }

    #[test]
    fn r9_group1_analyse_occurrences_charges_bound_context_walk() {
        // R9-G1-1: Deep context (`K = 10_000`) + `M = 300` distinct unshared `Bound(9_999)` leaves
        // would perform `3_000_000` uncharged `CoreContext::get` hops exceeding
        // `MAX_UNCOUNTED_OCCURRENCE_STATES = 2_000_000` while only visiting ~600 AST nodes.
        let mut ctx = CoreContext::empty();
        for _ in 0..10_000 {
            ctx = ctx.push(CoreType::Prop);
        }
        let mut term: CanonicalTerm<usize> = CanonicalTerm::Bound(9_999);
        for _ in 0..299 {
            term = CanonicalTerm::and(CanonicalTerm::Bound(9_999), term);
        }
        let gt_empty: GlobalTyping<usize> = GlobalTyping::from_lookup(|_| None);
        let t0 = std::time::Instant::now();
        let err = analyse_canonical_occurrences(&gt_empty, &ctx, &term).expect_err(
            "R9-G1-1: 300 distinct Bound(9_999) leaves must hit StructuralLimitExceeded",
        );
        assert_eq!(err, CoreCheckError::StructuralLimitExceeded);
        assert!(
            t0.elapsed() < std::time::Duration::from_secs(3),
            "R9-G1-1: metered Bound walk should fail quickly, took {:?}",
            t0.elapsed()
        );
        // Positive: small number of deep `Bound(9_999)` leaves within budget succeeds cleanly.
        let small = CanonicalTerm::and(CanonicalTerm::Bound(9_999), CanonicalTerm::Bound(0));
        let ok = analyse_canonical_occurrences(&gt_empty, &ctx, &small)
            .expect("R9-G1-1 positive: small bounded occurrence analysis must succeed");
        assert_eq!(ok.core_type(), &CoreType::Prop);
    }

    #[test]
    fn r11_group1_deep_core_context_and_iter_debug_no_stack_overflow() {
        // R11-G1-1: Formatting `CoreContext` and `CoreContextIter` on a 10,000-binder
        // context must be iterative & bounded so a 512 KiB thread stack never overflows.
        let handle = std::thread::Builder::new()
            .name("r11-g1-1-ctx-debug".into())
            .stack_size(512 * 1024)
            .spawn(|| {
                let mut ctx = CoreContext::empty();
                for _ in 0..10_000 {
                    ctx = ctx.push(CoreType::Set);
                }
                let iter_dbg = format!("{:?}", ctx.iter());
                assert!(
                    iter_dbg.contains("more"),
                    "R11-G1-1: CoreContextIter Debug should truncate at MAX_DEBUG_NODES, got len={}",
                    iter_dbg.len()
                );
                let ctx_dbg = format!("{ctx:?}");
                assert!(
                    ctx_dbg.contains("more"),
                    "R11-G1-1: CoreContext Debug should truncate at MAX_DEBUG_NODES, got len={}",
                    ctx_dbg.len()
                );
                // Positive: small context renders every binder without truncation.
                let small = CoreContext::empty().push(CoreType::Set).push(CoreType::Prop);
                let small_dbg = format!("{:?}", small.iter());
                assert!(small_dbg.contains("Prop") && small_dbg.contains("Set"));
                assert!(!small_dbg.contains("more"));
            })
            .expect("spawn 512 KiB thread");
        handle.join().unwrap();
    }

    #[test]
    fn counted_shift_charges_tree_even_with_external_references() {
        type T = CanonicalTerm<u32>;
        let input = T::and(T::Bound(0), T::forall(CoreType::Prop, T::Bound(1)));
        let external = input.clone();
        // Four nodes scanned, then four visited. The extra references held
        // outside the input neither add work nor allow a memo hit.
        let shift = |budget| counted_shift_canonical(budget, 1, 0, &input);
        assert!(matches!(
            shift(7),
            (Err(CountedCoreFailure::StructuralWorkExhausted), 0)
        ));
        let expected = T::and(T::Bound(1), T::forall(CoreType::Prop, T::Bound(2)));
        assert_eq!(shift(8), (Ok(expected.clone()), 0));
        assert_eq!(shift(9), (Ok(expected), 1));
        assert_eq!(external, input);
    }

    #[test]
    fn counted_shift_preserves_shared_ancestors_at_distinct_binder_depths() {
        use std::sync::Arc;
        type T = CanonicalTerm<u32>;

        // The children each have one incoming edge. Their parent occurs twice
        // at depth zero and twice at depth one. Only equal depths share output.
        let shared = Arc::new(T::and(T::Bound(0), T::Bound(1)));
        let input = T::and(
            T::And(shared.clone(), shared.clone()),
            T::forall(CoreType::Prop, T::And(shared.clone(), shared)),
        );
        // Seven unique nodes in the free-index scan, twelve charged visits
        // during the shift (including both memo hits and the bound leaf).
        let shift = |budget| counted_shift_canonical(budget, 2, 0, &input);
        assert!(matches!(
            shift(18),
            (Err(CountedCoreFailure::StructuralWorkExhausted), 0)
        ));
        let (result, remaining) = shift(19);
        assert_eq!(remaining, 0);
        let shifted = result.unwrap();
        let T::And(outer, binder) = &shifted else {
            panic!("expected conjunction")
        };
        let T::Forall(_, inner) = binder.as_ref() else {
            panic!("expected binder")
        };
        for (pair, left) in [(outer, 2), (inner, 0)] {
            let T::And(first, second) = pair.as_ref() else {
                panic!("expected shared pair")
            };
            assert!(Arc::ptr_eq(first, second));
            assert_eq!(first.as_ref(), &T::and(T::Bound(left), T::Bound(3)));
        }
        assert_eq!(shift(20), (Ok(shifted), 1));

        // Instantiation performs the same shift once plus a four-node body
        // scan and four body visits. The depth-zero copy needs no shift.
        let body = T::and(T::Bound(0), T::forall(CoreType::Prop, T::Bound(1)));
        let instantiate = |budget| counted_instantiate_canonical(budget, &input, &body);
        assert!(matches!(
            instantiate(26),
            (Err(CountedCoreFailure::StructuralWorkExhausted), 0)
        ));
        let expected = T::and(
            input.clone(),
            T::forall(CoreType::Prop, shift_canonical(1, 0, &input)),
        );
        assert_eq!(instantiate(27), (Ok(expected.clone()), 0));
        assert_eq!(instantiate(28), (Ok(expected), 1));
    }

    #[test]
    fn r12_group1_beta_normalize_budget_and_shared_debug_budget() {
        // 1. R12-G1-1: Open-argument duplication across binder depths (`3 * 2^k - 2` shifted nodes
        //    in just `k = 28` beta steps) must terminate quickly under `MAX_BETA_WORK` without OOM.
        let g: CanonicalTerm<u32> = CanonicalTerm::lam(
            CoreType::Prop,
            CanonicalTerm::and(
                CanonicalTerm::Bound(0),
                CanonicalTerm::forall(CoreType::Set, CanonicalTerm::Bound(1)),
            ),
        );
        let mut t: CanonicalTerm<u32> = CanonicalTerm::Bound(0);
        for _ in 0..28 {
            t = CanonicalTerm::app(g.clone(), t);
        }
        let root = CanonicalTerm::forall(CoreType::Prop, t);
        let t0 = std::time::Instant::now();
        let normed = beta_normalize_canonical(&root);
        assert!(
            t0.elapsed() < std::time::Duration::from_secs(5),
            "R12-G1-1: beta_normalize_canonical must bound shifted-node explosion, took {:?}",
            t0.elapsed()
        );
        // The work cap stops at the same redex even when shifting avoids
        // allocating memo entries for input trees.
        let CanonicalTerm::Forall(_, body) = &normed else {
            panic!("expected outer binder")
        };
        let mut residual = body.as_ref();
        for _ in 0..11 {
            let CanonicalTerm::App(f, argument) = residual else {
                panic!("expected residual application")
            };
            assert_eq!(f.as_ref(), &g);
            residual = argument.as_ref();
        }
        assert!(matches!(residual, CanonicalTerm::And(..)));
        // Typing is strictly preserved even when truncated mid-reduction.
        let gt_empty: GlobalTyping<u32> = GlobalTyping::from_lookup(|_| None);
        assert_eq!(
            check_canonical_core(&gt_empty, &normed)
                .expect("R12-G1-1: partially normalized term must remain well-typed")
                .core_type(),
            &CoreType::Prop
        );
        // Positive: normal small beta-redex still reduces completely.
        let small = CanonicalTerm::<u32>::app(
            CanonicalTerm::lam(CoreType::Prop, CanonicalTerm::not(CanonicalTerm::Bound(0))),
            CanonicalTerm::Truth,
        );
        assert_eq!(
            beta_normalize_canonical(&small),
            CanonicalTerm::not(CanonicalTerm::Truth)
        );

        // 2. R12-G1-2: Shared `MAX_DEBUG_NODES = 4096` prevents multiplicative `4096^2` / `4096^3`
        //    output blowup across `CoreContext`, `CanonicalTerm`, `ScopedCheckedCore`, and `CheckedExpr`.
        let mut ty12 = CoreType::Prop;
        for _ in 0..12 {
            ty12 = CoreType::arrow(ty12.clone(), ty12);
        }
        let mut v11: CanonicalTerm<u32> = CanonicalTerm::Truth;
        for _ in 0..11 {
            let w = CanonicalTerm::forall(ty12.clone(), v11);
            v11 = CanonicalTerm::and(w.clone(), w);
        }
        let v11_dbg = format!("{v11:?}");
        assert!(
            v11_dbg.len() < 256 * 1024,
            "R12-G1-2: CanonicalTerm Debug must stay bounded (was 48 MiB!), got {} bytes",
            v11_dbg.len()
        );
        assert!(v11_dbg.contains("<...>"));

        let mut deep_ctx = CoreContext::empty();
        for _ in 0..4096 {
            deep_ctx = deep_ctx.push(ty12.clone());
        }
        let ctx_dbg = format!("{deep_ctx:?}");
        assert!(
            ctx_dbg.len() < 256 * 1024,
            "R12-G1-2: CoreContext Debug must stay bounded (was 96 MiB!), got {} bytes",
            ctx_dbg.len()
        );

        let sc_v11 = check_scoped_canonical_core(&gt_empty, &CoreContext::empty(), &v11).unwrap();
        let sc_dbg = format!("{sc_v11:?}");
        assert!(
            sc_dbg.len() < 256 * 1024,
            "R12-G1-2: ScopedCheckedCore Debug must stay bounded, got {} bytes",
            sc_dbg.len()
        );
        let occ = analyse_canonical_occurrences(&gt_empty, &CoreContext::empty(), &v11).unwrap();
        let occ_dbg = format!("{occ:?}");
        assert!(
            occ_dbg.len() < 256 * 1024,
            "R12-G1-2: CheckedOccurrence Debug must stay bounded, got {} bytes",
            occ_dbg.len()
        );
        let frozen_v11 = sc_v11.close().unwrap();
        let _ = run_closed_builder(gt_empty, |b| {
            let mut e = b.embed_closed(&frozen_v11)?;
            for _ in 0..11 {
                e = b.conjunction(e.clone(), e)?;
            }
            let e_dbg = format!("{e:?}");
            assert!(
                e_dbg.len() < 256 * 1024,
                "R12-G1-2: CheckedExpr Debug must stay bounded (was 96 GiB!), got {} bytes",
                e_dbg.len()
            );
            Ok(e)
        })
        .unwrap();
    }

    #[test]
    fn r13_group1_drop_shared_dag_weak_and_site_local_unbound() {
        use std::collections::hash_map::DefaultHasher;
        use std::hash::{Hash, Hasher};
        use std::sync::{Arc, Weak};

        // 1. R13-G1-1: Shared diamond DAG, asymmetric sibling DAG, and `Weak`-referenced
        //    linear chain must all drop iteratively in O(1) stack on a 512 KiB Debug stack.
        let handle = std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                // Trigger A: plain shared diamond DAG (`strong_count == 2` on both arms).
                let mut d = Arc::new(CanonicalTerm::<()>::Truth);
                for _ in 0..10_000 {
                    d = Arc::new(CanonicalTerm::And(Arc::clone(&d), d));
                }
                drop(d);

                // Trigger C: asymmetric sibling sharing `And(x, Not(x))`.
                let mut x = Arc::new(CanonicalTerm::<()>::Truth);
                for _ in 0..10_000 {
                    let y = Arc::new(CanonicalTerm::Not(Arc::clone(&x)));
                    x = Arc::new(CanonicalTerm::And(x, y));
                }
                drop(x);

                // Trigger D: linear chain with live `Weak` references (`Arc::get_mut == None`).
                let mut chain = Arc::new(CanonicalTerm::<()>::Truth);
                let mut weaks: Vec<Weak<CanonicalTerm<()>>> = Vec::with_capacity(10_000);
                for _ in 0..10_000 {
                    chain = Arc::new(CanonicalTerm::Not(chain));
                    weaks.push(Arc::downgrade(&chain));
                }
                drop(chain);
                drop(weaks);
            })
            .expect("spawn 512 KiB drop test thread");
        handle
            .join()
            .expect("R13-G1-1: shared DAG / Weak drop overflowed stack");

        // 2. R13-G1-2: `infer_canonical_core_inner` reports site-local `UnboundCoreIndex`
        //    and preserves left-to-right error precedence for both small trees and large DAGs.
        let gt = empty_global_typing();
        let small_lam = CanonicalTerm::lam(CoreType::Prop, CanonicalTerm::Bound(5));
        assert_eq!(
            check_canonical_core(&gt, &small_lam),
            Err(CoreCheckError::UnboundCoreIndex(5))
        );
        let small_prec = CanonicalTerm::and(
            CanonicalTerm::app(CanonicalTerm::Truth, CanonicalTerm::Truth),
            CanonicalTerm::lam(CoreType::Prop, CanonicalTerm::Bound(1)),
        );
        assert_eq!(
            check_canonical_core(&gt, &small_prec),
            Err(CoreCheckError::AppliedNonFunction(CoreType::Prop))
        );
        // Large (>48 nodes) tree hitting full DAG-memoized path:
        let mut pad = CanonicalTerm::<std::convert::Infallible>::Truth;
        for _ in 0..60 {
            pad = CanonicalTerm::not(pad);
        }
        let big_lam = CanonicalTerm::lam(
            CoreType::Prop,
            CanonicalTerm::and(pad.clone(), CanonicalTerm::Bound(5)),
        );
        assert_eq!(
            check_canonical_core(&gt, &big_lam),
            Err(CoreCheckError::UnboundCoreIndex(5))
        );
        let big_prec = CanonicalTerm::and(
            CanonicalTerm::and(
                pad,
                CanonicalTerm::app(CanonicalTerm::Truth, CanonicalTerm::Truth),
            ),
            CanonicalTerm::lam(CoreType::Prop, CanonicalTerm::Bound(1)),
        );
        assert_eq!(
            check_canonical_core(&gt, &big_prec),
            Err(CoreCheckError::AppliedNonFunction(CoreType::Prop))
        );

        // 3. R13-G7-P2-8: inline `CoreType` hash/eq & `CanonicalTerm` hash stay consistent
        //    with full DAG-memoized fallback.
        let t_small = CoreType::arrow(
            CoreType::Set,
            CoreType::arrow(CoreType::Set, CoreType::Prop),
        );
        assert_eq!(t_small, t_small.clone());
        let mut h_memo = std::collections::HashMap::new();
        let full_h = t_small
            .structural_hash_with_memo(&mut h_memo, &mut || Ok::<(), std::convert::Infallible>(()))
            .unwrap();
        let mut dh = DefaultHasher::new();
        t_small.hash(&mut dh);
        let mut dh2 = DefaultHasher::new();
        dh2.write_u64(full_h);
        assert_eq!(dh.finish(), dh2.finish());
    }
}
