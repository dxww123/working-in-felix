use super::*;
use felix_kernel::{imported_proof, truth_introduction_proof, ImportIx};
use felix_solver::{SolveStats, SolvedProof};

fn solved(proof: BuiltProof<GlobalId>, ids: &[usize], proof_nodes: usize) -> SolvedProof<GlobalId> {
    SolvedProof {
        proof,
        used_premises: ids.to_vec(),
        engine: "admission-test",
        stats: SolveStats {
            proof_nodes,
            ..SolveStats::default()
        },
    }
}

#[test]
fn closed_and_scoped_obligations_reject_self_reported_statements_and_wrong_imports() {
    let driver = ModuleDriver::new();
    let ctx = ProofContext::root(driver.foundation.clone(), driver.closure.global_typing());
    let truth = truth_introduction_proof(&ctx).unwrap();
    let yes = truth.statement().close().unwrap();
    let no = falsum_scoped_core(CoreContext::empty()).close().unwrap();
    assert!(replay::closed(&ctx, &[], &truth, &yes).is_ok());
    assert!(replay::closed(&ctx, &[], &truth, &no).is_err());
    let forged = imported_proof(&ctx, ImportIx(0), &yes);
    assert!(replay::closed(&ctx, &[], &forged, &yes).is_err());
    let imports = std::slice::from_ref(&no);
    assert!(replay::closed(&ctx, imports, &forged, &yes).is_err());
    assert!(replay::closed(&ctx, imports, &forged, &no).is_err());

    let local = ctx.extend_binder(CoreType::Set);
    let hyp = local.scoped_term(&CanonicalTerm::Truth).unwrap();
    let with_hyp = local.extend_hypothesis(hyp.clone());
    let pf = hypothesis_proof(&with_hyp, HypothesisIx(0)).unwrap();
    assert!(replay::scoped(&with_hyp, &[], &pf, &hyp).is_ok());
    assert!(replay::scoped(&local, &[], &pf, &hyp).is_err());
    assert!(replay::scoped(&with_hyp, &[], &pf, truth.statement()).is_err());
    let other = local.extend_hypothesis(falsum_scoped_core(local.types().clone()));
    assert!(replay::scoped(&other, &[], &pf, &hyp).is_err());
}

/// Inflate a one-node derivation without changing its conclusion, sharing
/// each previous proof between both conjuncts of the next step.
fn proof_with_nodes(
    ctx: &ProofContext<GlobalId>,
    mut proof: BuiltProof<GlobalId>,
    count: usize,
) -> BuiltProof<GlobalId> {
    for _ in 0..(count - 1) / 2 {
        let pair = felix_kernel::conjunction_introduction_proof(proof.clone(), proof).unwrap();
        proof = felix_kernel::conjunction_left_proof(pair).unwrap();
    }
    if count.is_multiple_of(2) {
        let goal = proof.statement().clone();
        proof = felix_kernel::conversion_proof(ctx, proof, goal).unwrap();
    }
    assert_eq!(proof.derivation().dependencies_and_node_count().2, count);
    proof
}

#[test]
fn solver_admission_is_atomic_on_either_side_of_sealing_threshold() {
    let mut driver = ModuleDriver::new();
    let ctx = ProofContext::root(driver.foundation.clone(), driver.closure.global_typing());
    let proof = truth_introduction_proof(&ctx).unwrap();
    let goal = proof.statement().clone();
    let yes = goal.close().unwrap();
    let no = falsum_scoped_core(CoreContext::empty()).close().unwrap();
    let premises = [Premise::imported(("visible".into(), yes.clone()))];
    let mut imports = vec![yes.clone()];
    for (count, hint) in [(1, 1), (32, 32), (33, 33), (32, 1024), (33, 0)] {
        for (slot, indices, target) in [
            (0, vec![0], &goal), // A previous step's otherwise valid import.
            (1, vec![1], &goal), // Unknown premise index.
            (1, vec![usize::MAX], &goal),
            (2, vec![0], &goal), // Unbound slot.
            (1, vec![0], &no.embed_in_context(CoreContext::empty())),
        ] {
            let proof = proof_with_nodes(&ctx, imported_proof(&ctx, ImportIx(slot), &yes), count);
            let supplied = solved(proof, &indices, hint);
            let error = driver
                .admit_solver_proof(&ctx, target, &premises, &mut imports, &supplied.into())
                .unwrap_err();
            assert!(matches!(error, CheckingError::KernelReplayFailed(_)));
            assert_eq!(imports, std::slice::from_ref(&yes));
            assert!(!driver.has_pending_obligations());
            assert_eq!(driver.internal_solver_telemetry().proved, 0);
        }
    }
}

#[test]
fn solver_route_hints_are_speculative_and_do_not_consume_an_unrelated_slot() {
    use crate::proof_archive::{local, with_archive};

    let mut driver = ModuleDriver::new();
    driver.set_internal_solver_config(felix_solver::SolverConfig::enabled_default());
    let ctx = ProofContext::root(driver.foundation.clone(), driver.closure.global_typing());
    let goal = ctx.scoped_term(&CanonicalTerm::Truth).unwrap();
    let other = ctx.scoped_term(&CanonicalTerm::Falsum).unwrap();
    driver.configure_owned_proofs(Arc::default(), true, None);
    let (_, cold) = with_archive(Default::default(), None, || {
        assert!(!local::try_solver_first());
        driver
            .try_discharge_with_internal_solver(
                &ctx,
                &goal,
                &[],
                0,
                &mut vec![],
                Attempt::Search("truth"),
            )
            .unwrap()
            .unwrap()
    });
    let cold = cold.unwrap();
    let search = driver.take_proof_results().bytes.unwrap();
    driver.configure_owned_proofs(Arc::default(), true, Some(search));
    let (_, hot) = with_archive(Default::default(), Some(&cold.bytes), || {
        let mut imports = vec![];
        assert!(local::try_solver_first());
        let wrong = driver
            .try_discharge_with_internal_solver(
                &ctx,
                &other,
                &[],
                0,
                &mut imports,
                Attempt::CachedOnly,
            )
            .unwrap();
        assert!(wrong.is_none());
        assert!(imports.is_empty());
        assert!(local::try_solver_first());
        let before = felix_kernel::replay_counters().0;
        driver
            .try_discharge_with_internal_solver(
                &ctx,
                &goal,
                &[],
                0,
                &mut imports,
                Attempt::CachedOnly,
            )
            .unwrap()
            .unwrap();
        assert_eq!(felix_kernel::replay_counters().0 - before, 1);
        assert!(!local::try_solver_first());
    });
    assert!(hot.unwrap().hit);
    let result = driver.take_proof_results();
    assert_eq!(
        (result.complete_hit, result.hits, result.searches),
        (true, 1, 0)
    );

    // An authentic route marker without the corresponding proof is inert.
    driver.configure_owned_proofs(Arc::default(), true, None);
    let (_, fallback) = with_archive(Default::default(), Some(&cold.bytes), || {
        assert!(local::try_solver_first());
        assert!(driver
            .try_discharge_with_internal_solver(
                &ctx,
                &goal,
                &[],
                0,
                &mut vec![],
                Attempt::CachedOnly,
            )
            .unwrap()
            .is_none());
        driver
            .try_discharge_with_internal_solver(
                &ctx,
                &goal,
                &[],
                0,
                &mut vec![],
                Attempt::Search("truth"),
            )
            .unwrap()
            .unwrap();
    });
    assert_eq!(fallback.unwrap().bytes, cold.bytes);
    assert_eq!(driver.take_proof_results().searches, 1);
}

#[test]
fn auxiliary_proofs_replay_once_per_obligation_and_reject_spurious_alternatives() {
    use crate::proof_archive::{local, with_archive};
    let mut driver = ModuleDriver::new();
    let mut disabled = felix_solver::SolverConfig::enabled_default();
    disabled.enabled = false;
    driver.set_internal_solver_config(disabled);
    let ctx = ProofContext::root(driver.foundation.clone(), driver.closure.global_typing());
    // A disjunction has no direct Notion introduction. A forged alternative
    // marker cannot succeed without a child proof, unlike a literal Truth.
    let goal = ctx
        .scoped_term(&CanonicalTerm::or(
            CanonicalTerm::Falsum,
            CanonicalTerm::not(CanonicalTerm::Falsum),
        ))
        .unwrap();
    let unrelated = ctx
        .scoped_term(&CanonicalTerm::Falsum)
        .unwrap()
        .close()
        .unwrap();
    let mut run = |kind, bytes: Option<&[u8]>| {
        let mut imports = ProofImports::default();
        imports.push(unrelated.clone());
        let before = felix_kernel::replay_counters().0;
        let (proof, archive) = with_archive(Default::default(), bytes, || {
            driver.discharge_auxiliary("test", &ctx, &goal, &mut imports, kind)
        });
        assert_eq!(proof.unwrap().statement(), &goal);
        assert_eq!(felix_kernel::replay_counters().0 - before, 1);
        assert_eq!(&*imports, std::slice::from_ref(&unrelated));
        assert!(!driver.has_pending_obligations());
        archive.unwrap()
    };
    for kind in [local::Kind::Inductive, local::Kind::ReplacePred] {
        let cold = run(kind, None);
        assert_eq!((cold.obvious_hits, cold.obvious_searches), (0, 1));
        let hot = run(kind, Some(&cold.bytes));
        assert!(hot.hit);
        assert_eq!((hot.obvious_hits, hot.obvious_searches), (1, 0));
        let (_, fake) = with_archive(Default::default(), None, || local::record_alternative(kind));
        let fallback = run(kind, Some(&fake.unwrap().bytes));
        assert!(!fallback.hit);
        assert_eq!(fallback.bytes, cold.bytes);
        assert_eq!((fallback.obvious_hits, fallback.obvious_searches), (0, 1));
    }
}

#[test]
fn exact_obligation_receipts_avoid_duplicate_replay_and_cannot_be_named_by_a_solver() {
    let mut driver = ModuleDriver::new();
    driver.set_internal_solver_config(felix_solver::SolverConfig::enabled_default());
    let ctx = ProofContext::root(driver.foundation.clone(), driver.closure.global_typing());
    let goal = ctx.scoped_term(&CanonicalTerm::Truth).unwrap();
    let fact = goal.close().unwrap();
    let premises = [Premise::imported(("truth".into(), fact.clone()))];
    let run = |driver: &mut ModuleDriver, existing: Option<Vec<u8>>| {
        driver.configure_owned_proofs(Arc::default(), true, existing);
        let before = felix_kernel::replay_counters().0;
        driver
            .try_discharge_with_internal_solver(
                &ctx,
                &goal,
                &premises,
                1,
                &mut Vec::new(),
                Attempt::Search("truth"),
            )
            .unwrap()
            .unwrap();
        let replays = felix_kernel::replay_counters().0 - before;
        (driver.take_proof_results(), replays)
    };
    let (cold, _) = run(&mut driver, None);
    assert_eq!(cold.searches, 1);
    let (warm, replays) = run(&mut driver, Some(cold.bytes.unwrap()));
    assert!(warm.complete_hit);
    assert_eq!((warm.hits, warm.searches, replays), (1, 0, 1));
    let mut fake = solved(imported_proof(&ctx, ImportIx(0), &fact), &[], 0);
    fake.engine = "certificate";
    assert!(driver
        .admit_solver_proof(&ctx, &goal, &premises, &mut Vec::new(), &fake.into())
        .is_err());
}

#[test]
fn compression_closes_only_proved_local_dependencies() {
    let mut driver = ModuleDriver::new();
    let ctx = ProofContext::root(driver.foundation.clone(), driver.closure.global_typing())
        .extend_binder(CoreType::Set);
    let goal = ctx.scoped_term(&CanonicalTerm::Truth).unwrap();
    let ctx = ctx
        .extend_hypothesis(goal.clone())
        .extend_hypothesis(falsum_scoped_core(ctx.types().clone()));
    let mut imports = Vec::new();
    let proof = hypothesis_proof(&ctx, HypothesisIx(1)).unwrap();
    // A one-node proof stays inline even if the search telemetry is inflated.
    driver
        .admit_solver_proof(
            &ctx,
            &goal,
            &[],
            &mut imports,
            &solved(proof.clone(), &[], usize::MAX).into(),
        )
        .unwrap();
    assert!(imports.is_empty());
    let proof = proof_with_nodes(&ctx, proof, 33);
    let (checked, used) = driver
        .admit_solver_proof(
            &ctx,
            &goal,
            &[],
            &mut imports,
            &solved(proof, &[], 0).into(),
        )
        .unwrap();
    assert!(used.is_empty());
    assert_eq!(imports.len(), 1);
    let expected = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::imp(CanonicalTerm::Truth, CanonicalTerm::Truth),
    );
    assert_eq!(imports[0].term(), &expected);
    replay::scoped(&ctx, &imports, &checked, &goal).unwrap();
}

#[test]
fn selection_requires_the_exact_core_schema_and_foundation_does_not_take_an_import() {
    let driver = ModuleDriver::new();
    let ty = CoreType::arrow(CoreType::Set, CoreType::Set);
    let mut premise = Premise::selection(0, ty.clone());
    let witness = felix_core::logical_selection_witness(ty).eliminate_void();
    assert_eq!(premise.authorized_import().unwrap(), witness);
    premise.fact = felix_core::logical_selection_witness(CoreType::Set).eliminate_void();
    assert!(premise.authorized_import().is_err());
    let foundation = Premise::foundation(&driver.foundation, FoundationAxiomTag::SetExtensionality);
    assert!(foundation.authorized_import().is_err());
}

#[test]
fn fresh_and_cached_foundations_share_authority_across_sealing_threshold() {
    use felix_core::FoundationAxiomTag::*;
    use felix_solver::{SolverProblem, SolverTaskMode};
    for (tag, list) in [
        (SetExtensionality, false),
        (SetExtensionality, true),
        (PropositionalExtensionality, false),
        (DoubleNegationElim, false),
    ] {
        for size in [1usize, 32, 33] {
            let mut d = ModuleDriver::new();
            d.set_internal_solver_config(felix_solver::SolverConfig::enabled_default());
            let ctx = ProofContext::root(d.foundation.clone(), d.closure.global_typing());
            let proof = proof_with_nodes(&ctx, felix_kernel::foundation_proof(&ctx, tag), size);
            let goal = proof.statement().clone();
            let ps: Vec<_> = list
                .then(|| Premise::foundation(&d.foundation, tag))
                .into_iter()
                .collect();
            let spl: Vec<_> = ps.iter().map(Premise::as_solver_premise).collect();
            let supplied = solved(proof, &[], 1); // deliberately ignore the solver's node count
            let prob = SolverProblem {
                ctx: &ctx,
                goal: &goal,
                premises: &spl,
                import_base: 0,
                task_mode: SolverTaskMode::Theorem,
            };
            let framed = crate::certificates::test_frame(&prob, &supplied).unwrap();
            let mut imports = vec![];
            let fresh = d.admit_solver_proof(&ctx, &goal, &ps, &mut imports, &supplied.into());
            if let Ok((pf, _)) = &fresh {
                replay::scoped_solver(&ctx, &imports, pf, &goal).unwrap();
            }
            let sealed = !imports.is_empty();
            d.configure_owned_proofs(Arc::default(), true, Some(framed));
            let warm = d
                .try_discharge_with_internal_solver(
                    &ctx,
                    &goal,
                    &ps,
                    ps.len(),
                    &mut Vec::new(),
                    Attempt::CachedOnly,
                )
                .unwrap()
                .is_some();
            assert_eq!(fresh.is_ok(), warm);
            assert_eq!(sealed, warm && size > 32);
            assert_eq!(warm, list || tag != SetExtensionality);
        }
    }
}
#[test]
fn fresh_and_cached_slots_reject_duplicate_premises() {
    use felix_solver::{SolverProblem, SolverTaskMode};
    let mut d = ModuleDriver::new();
    let ctx = ProofContext::root(d.foundation.clone(), d.closure.global_typing());
    let goal = ctx.scoped_term(&CanonicalTerm::Truth).unwrap();
    let ps = vec![
        Premise::imported(("foo".into(), goal.close().unwrap())),
        Premise::imported((
            "other".into(),
            falsum_scoped_core(CoreContext::empty()).close().unwrap(),
        )),
    ];
    let spl: Vec<_> = ps.iter().map(Premise::as_solver_premise).collect();
    let supplied = solved(imported_proof(&ctx, ImportIx(1), &ps[0].fact), &[0, 0], 1);
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &spl,
        import_base: 0,
        task_mode: SolverTaskMode::Theorem,
    };
    let recordable = crate::certificates::test_frame(&prob, &supplied).is_ok();
    let mut imports = vec![];
    let fresh = d.admit_solver_proof(&ctx, &goal, &ps, &mut imports, &supplied.into());
    assert!(fresh.is_err());
    assert!(imports.is_empty());
    assert!(!recordable);
}

#[test]
fn balanced_local_proof_stays_inline_when_closure_would_enlarge_it() {
    let mut driver = ModuleDriver::new();
    let mut ctx = ProofContext::root(driver.foundation.clone(), driver.closure.global_typing());
    for _ in 0..32 {
        let t = ctx.scoped_term(&CanonicalTerm::Truth).unwrap();
        ctx = ctx.extend_hypothesis(t);
    }
    let mut level: Vec<_> = (0..32)
        .map(|i| hypothesis_proof(&ctx, HypothesisIx(i)).unwrap())
        .collect();
    while level.len() > 1 {
        level = level
            .chunks_exact(2)
            .map(|pair| {
                felix_kernel::conjunction_introduction_proof(pair[0].clone(), pair[1].clone())
                    .unwrap()
            })
            .collect();
    }
    let original = level.pop().unwrap();
    let goal = original.statement().clone();
    let mut imports = Vec::new();
    let (approved, _) = driver
        .admit_solver_proof(
            &ctx,
            &goal,
            &[],
            &mut imports,
            &solved(original, &[], usize::MAX).into(),
        )
        .unwrap();
    assert!(imports.is_empty());
    let (_, hypotheses, nodes) = approved.derivation().dependencies_and_node_count();
    assert_eq!((hypotheses.len(), nodes), (32, 63));
    replay::scoped_solver(&ctx, &imports, &approved, &goal).unwrap();
}
