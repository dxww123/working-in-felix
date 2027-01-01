use super::*;
use felix_core::{
    checked_foundation, CanonicalTerm as T, CoreType, FoundationAxiomTag, GlobalTyping,
};
use felix_kernel::certificate;
use felix_solver::{workload::observe, ProofReconstructor, RejectionReason, SolvedProof};

const AXIOM: FoundationAxiomTag = FoundationAxiomTag::SetExtensionality;

fn specimen(foundation_goal: bool, local: bool) -> Vec<u8> {
    let mut ctx = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(|_: &GlobalId| Some(CoreType::Prop)),
    );
    let fact = |id| {
        ctx.scoped_term(&T::Global(GlobalId(id)))
            .unwrap()
            .close()
            .unwrap()
    };
    let prefix = ctx.scoped_term(&T::Truth).unwrap().close().unwrap();
    let other = fact(6);
    let ordinary = fact(5);
    let axiom = ctx.foundation().axiom_frozen(AXIOM).eliminate_void();
    let target = if foundation_goal { &axiom } else { &ordinary };
    if local {
        ctx = ctx.extend_hypothesis(ctx.scoped_term(target.term()).unwrap());
    }
    let goal = ctx.scoped_term(target.term()).unwrap();
    let entries = [
        (&other, PremiseSource::Imported),
        (&ordinary, PremiseSource::Imported),
        (&axiom, PremiseSource::Foundation(AXIOM)),
        (&ordinary, PremiseSource::Imported),
        (&axiom, PremiseSource::Foundation(AXIOM)),
    ]
    .map(|(fact, source)| SolverPremise {
        name: "p",
        fact,
        source,
    });
    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &entries,
        import_base: 1,
        task_mode: SolverTaskMode::Theorem,
    };
    codec::encode(
        "test",
        "test.tex",
        &problem,
        1,
        &[prefix],
        &SolverConfig::enabled_default(),
        "",
    )
    .unwrap()
}

fn direct(slots: &[usize]) -> Config {
    Config {
        strategy: Strategy::Direct,
        slots: Some(slots.to_vec()),
        ..Default::default()
    }
}

#[test]
fn offline_check_rejects_damaged_bytes_and_wrong_environments() {
    let data = specimen(false, false);
    let m = run(&data, &direct(&[0, 3])).unwrap();
    let e = m.evidence.unwrap();
    let verify = |input: &[u8], proof: &[u8]| check(input, &m.slots, &e.used_premises, proof);
    let (usage, trace) = observe(|| verify(&data, &e.proof));
    let usage = usage.unwrap();
    assert_eq!(usage.dependencies.nodes, e.dependencies.nodes);
    assert_eq!(usage.dependencies.imports, e.dependencies.imports);
    assert_eq!(usage.premise_dependencies, [3]);
    let local = specimen(false, true);
    let local_proof = run(&local, &direct(&[])).unwrap().evidence.unwrap();
    let checked = check(&local, &[], &[], &local_proof.proof).unwrap();
    assert_eq!(
        checked.dependencies.hypotheses,
        local_proof.dependencies.hypotheses
    );
    assert!(checked.premise_dependencies.is_empty());
    assert!(trace.passes.is_empty());
    assert!(verify(&specimen(false, true), &e.proof).is_err());
    assert!(verify(&specimen(true, false), &e.proof).is_err());
    assert!(verify(&data[..data.len() - 1], &e.proof).is_err());
    assert!(verify(&data, &e.proof[..e.proof.len() - 1]).is_err());
    let mut damaged = e.proof;
    damaged.push(1);
    assert!(verify(&data, &damaged).is_err());
    damaged.pop();
    damaged[0] ^= 1;
    assert!(verify(&data, &damaged).is_err());
}

#[test]
fn offline_check_validates_membership_before_importing_equal_statements() {
    let data = specimen(false, false);
    let e = run(&data, &direct(&[0, 3])).unwrap().evidence.unwrap();
    let verify = |slots: &[usize], used: &[usize]| check(&data, slots, used, &e.proof);
    // Original slot one has the very same statement as three but was not selected.
    assert!(verify(&[0, 3], &[1]).is_err());
    assert!(verify(&[0, 3], &[0]).is_err());
    assert!(verify(&[0, 3], &[]).is_err());
    assert!(verify(&[0, 3], &[3, 3]).is_err());
    assert!(verify(&[3, 3], &[3]).is_err());
    assert!(verify(&[0, 3], &[usize::MAX]).is_err());
    assert!(verify(&[usize::MAX], &[3]).is_err());
    assert!(verify(&[0, 2], &[2]).is_err());
}

#[test]
fn offline_check_requires_current_authorization_for_foundation_leaves() {
    let data = specimen(true, false);
    let e = run(&data, &direct(&[4])).unwrap().evidence.unwrap();
    let usage = check(&data, &[4], &[], &e.proof).unwrap();
    assert_eq!(usage.dependencies.foundations, BTreeSet::from([AXIOM]));
    assert!(usage.dependencies.imports.is_empty());
    assert_eq!(usage.premise_dependencies, [4]);
    assert_eq!(
        check(&data, &[0], &[], &e.proof).unwrap_err(),
        "unauthorized foundation fact"
    );
}

#[test]
fn offline_check_rejects_an_otherwise_replayable_prefix_reference() {
    use felix_kernel::{imported_proof, ImportIx};
    let input = codec::decode(&specimen(false, false)).unwrap();
    let import = input.goal.clone().close().unwrap();
    let prefix = [import];
    let data = codec::encode("", "", &input.problem(&[]), 0, &prefix, &input.policy, "").unwrap();
    let candidate = SolvedProof {
        proof: imported_proof(&input.ctx, ImportIx(0), &prefix[0]),
        used_premises: vec![],
        engine: "test",
        stats: SolveStats::default(),
    };
    let proof = input.proof_bytes(&candidate, prefix.to_vec()).unwrap();
    assert_eq!(
        check(&data, &[], &[], &proof).unwrap_err(),
        "import outside the current obligation"
    );
}

#[test]
fn default_uses_the_recorded_call_and_keeps_the_legacy_proof_digest() {
    let data = specimen(false, false);
    let (_, legacy) = measure(&data).unwrap();
    let m = run(&data, &Config::default()).unwrap();
    assert_eq!(m.slots, [0, 1, 2, 3, 4]);
    assert_eq!(m.policy, codec::decode(&data).unwrap().policy);
    let e = m.evidence.unwrap();
    assert_eq!(legacy, Some(ContentHash::sha256(&e.proof)));
    assert_eq!(e.premise_dependencies, [1]);
}

#[test]
fn projected_import_is_recorded_in_original_coordinates_and_replays() {
    let data = specimen(false, false);
    let input = codec::decode(&data).unwrap();
    let m = run(&data, &direct(&[0, 3, 1])).unwrap();
    assert_eq!(m.slots, [0, 3, 1]);
    assert!(matches!(
        m.outcome,
        Outcome::Replayed {
            engine: "direct",
            dependencies: 1,
            ..
        }
    ));
    let e = m.evidence.unwrap();
    assert_eq!(e.used_premises, [3]);
    assert_eq!(e.premise_dependencies, [3]);
    assert_eq!(e.dependencies.imports.first().unwrap().0, 1);
    let mut candidates = certificate::decode(
        &e.proof,
        input.ctx.global_typing(),
        |id| Some(GlobalId(u64::from_le_bytes(id.try_into().ok()?))),
        LIMITS,
    )
    .unwrap();
    assert_eq!(candidates.len(), 1);
    let candidate = candidates.pop().unwrap();
    assert_eq!(
        candidate.inspect_dependencies().unwrap().imports,
        e.dependencies.imports
    );
    let replay = |slot: usize| {
        let mut imports = input.prefix.clone();
        imports.push(input.premises[slot].fact.clone());
        candidate.replay(
            input.ctx.foundation(),
            input.ctx.global_typing(),
            &imports,
            input.ctx.types(),
            input.ctx.hypotheses(),
            &input.goal,
        )
    };
    assert!(replay(3).is_ok());
    assert!(replay(0).is_err());
}

#[test]
fn local_and_foundation_leaves_are_distinct_from_imports() {
    let local = run(&specimen(false, true), &direct(&[]))
        .unwrap()
        .evidence
        .unwrap();
    assert!(local.premise_dependencies.is_empty());
    assert!(local.used_premises.is_empty());
    assert_eq!(local.dependencies.hypotheses.first().unwrap().0, 0);
    let data = specimen(true, false);
    let e = run(&data, &direct(&[4, 2])).unwrap().evidence.unwrap();
    assert!(e.used_premises.is_empty());
    assert!(e.dependencies.imports.is_empty());
    assert_eq!(e.dependencies.foundations, BTreeSet::from([AXIOM]));
    assert_eq!(e.premise_dependencies, [4]);
}

#[test]
fn a_projected_miss_never_retries_the_excluded_premises() {
    let data = specimen(false, false);
    for selection in [direct(&[]), direct(&[0])] {
        let (outcome, trace) = observe(|| run(&data, &selection));
        let m = outcome.unwrap();
        assert_eq!(trace.passes.len(), 1);
        assert!(matches!(m.outcome, Outcome::Incomplete { .. }));
        assert!(m.evidence.is_none());
        assert_eq!(m.replay, Duration::ZERO);
    }
}

#[test]
fn rejected_candidates_cannot_be_observed_as_successes() {
    let input = codec::decode(&specimen(true, false)).unwrap();
    let problem = input.problem(&[]);
    let mut rec = ProofReconstructor::new(&input.ctx, &[], problem.import_base, 4);
    let candidate = SolvedProof {
        proof: rec.use_foundation(AXIOM).unwrap(),
        used_premises: vec![],
        engine: "test",
        stats: SolveStats::default(),
    };
    let check = |outcome| {
        input.verify(&problem, outcome, |_, _, _, _| {
            panic!("unverified evidence")
        })
    };
    assert_eq!(
        check(SolveOutcome::Proved(candidate)).unwrap_err(),
        "unauthorized foundation fact"
    );
    let rejection = SolveOutcome::Incomplete {
        reason: IncompleteReason::Rejected(RejectionReason::Kernel),
        stats: SolveStats::default(),
    };
    assert!(check(rejection).unwrap_err().contains("Rejected(Kernel)"));
}

#[test]
fn assigned_but_unused_imports_do_not_become_dependencies() {
    let data = specimen(false, false);
    let input = codec::decode(&data).unwrap();
    let slots = [0, 3];
    let premises = slots.map(|index| input.premises[index].borrowed());
    let problem = input.problem(&premises);
    let mut rec = ProofReconstructor::new(&input.ctx, &premises, problem.import_base, 4);
    let _unused = rec.use_premise(0).unwrap();
    let candidate = SolvedProof {
        proof: rec.use_premise(1).unwrap(),
        used_premises: rec.into_used_premises(),
        engine: "test",
        stats: SolveStats::default(),
    };
    input
        .verify(
            &problem,
            SolveOutcome::Proved(candidate),
            |solved, imports, usage, _| {
                assert_eq!(solved.used_premises, [0, 1]);
                let proof = input.proof_bytes(solved, imports)?;
                let checked = check(&data, &slots, &slots, &proof)?;
                assert_eq!(checked.dependencies.imports, usage.imports);
                assert_eq!(checked.premise_dependencies, [3]);
                assert_eq!(
                    original_dependencies(&problem, &slots, &slots, &usage)?,
                    [3]
                );
                Ok(())
            },
        )
        .unwrap();
}

#[test]
fn selection_and_resource_limits_are_validated_before_dispatch() {
    let data = specimen(false, false);
    for cfg in [
        direct(&[0, 0]),
        direct(&[5]),
        direct(&[usize::MAX]),
        Config {
            max_work: Some((16 << 20) + 1),
            ..Default::default()
        },
        Config {
            max_work: Some(usize::MAX),
            ..direct(&[1])
        },
        Config {
            max_proof_nodes: Some((1 << 20) + 1),
            ..direct(&[1])
        },
        Config {
            max_clauses: Some((1 << 20) + 1),
            ..direct(&[1])
        },
        Config {
            disable_direct: true,
            ..direct(&[1])
        },
    ] {
        let (result, trace) = observe(|| run(&data, &cfg));
        assert!(result.is_err(), "{cfg:?}");
        assert!(trace.passes.is_empty());
    }
    let cfg = Config {
        max_work: Some(0),
        ..direct(&[1])
    };
    let m = run(&data, &cfg).unwrap();
    assert!(matches!(
        m.outcome,
        Outcome::Incomplete {
            reason: IncompleteReason::BudgetExhausted,
            ..
        }
    ));
    assert!(m.evidence.is_none());
    let cfg = Config {
        disable_direct: true,
        disable_congruence: true,
        disable_superposition: true,
        disable_tier2: true,
        max_work: Some(32 << 20),
        max_clauses: Some(40),
        max_proof_nodes: Some(44),
        ..Default::default()
    };
    let (result, trace) = observe(|| run(&data, &cfg));
    let m = result.unwrap();
    assert!(!m.policy.tier2.enabled);
    assert_eq!(m.policy.budget.max_work, 32 << 20);
    assert_eq!(m.policy.budget.max_clauses, 40);
    assert_eq!(m.policy.budget.max_proof_nodes, 44);
    assert!(trace.passes.iter().all(|p| p.engine == "prop_inst"));
    assert!(m.evidence.is_some());
}
