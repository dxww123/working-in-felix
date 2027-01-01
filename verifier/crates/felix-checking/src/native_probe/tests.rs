use super::*;
use felix_core::{checked_foundation, CanonicalTerm, CoreType, FoundationAxiomTag, GlobalTyping};

#[test]
fn producer_and_reader_share_native_resource_limits() {
    let ctx = ProofContext::<GlobalId>::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(|_| None),
    );
    let goal = ctx.scoped_term(&CanonicalTerm::Truth).unwrap();
    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &[],
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let encode = |config: &SolverConfig| codec::encode("", "", &problem, 0, &[], config, "");
    // Empty marker, location and reason leave three lengths after the magic.
    const POLICY: usize = 8 + 3 * 8 + 1 + 6;
    // The file format bounds the product of base work and the tier multiplier.
    // Exercise the previous policy, the current policy and the base-only limit.
    for (tier2, multiplier, maximum) in [
        (true, 8, 16 << 20),
        (true, 16, 8 << 20),
        (false, 16, 32 << 20),
    ] {
        let mut config = SolverConfig::enabled_default();
        config.tier2.enabled = tier2;
        config.tier2.work_multiplier = multiplier;
        config.budget.max_work = maximum;
        let bytes = encode(&config).unwrap();
        assert_eq!(codec::decode(&bytes).unwrap().policy, config);
        for excess in [maximum + 1, usize::MAX] {
            config.budget.max_work = excess;
            let error = encode(&config).unwrap_err();
            assert!(error.contains("resource limit"));
            let mut broken = bytes.clone();
            broken[POLICY..POLICY + 8].copy_from_slice(&(excess as u64).to_le_bytes());
            assert_eq!(codec::decode(&broken).err(), Some(error));
        }
    }
}

#[test]
fn native_cases_roundtrip_exact_inputs_and_only_report_replayed_proofs() {
    let id = GlobalId((17_u64 << 32) | 42);
    let typing = GlobalTyping::from_lookup(move |g| (*g == id).then_some(CoreType::Prop));
    let root = ProofContext::root(checked_foundation().unwrap(), typing);
    let prefix = root
        .scoped_term(&CanonicalTerm::Truth)
        .unwrap()
        .close()
        .unwrap();
    let imported = root
        .scoped_term(&CanonicalTerm::Global(id))
        .unwrap()
        .close()
        .unwrap();
    let tag = FoundationAxiomTag::PairSetCharacteristic;
    let foundation = root
        .foundation()
        .axiom_frozen(tag)
        .eliminate_void::<GlobalId>();
    let bound = root.extend_binder(CoreType::Set);
    let ctx = bound.extend_hypothesis(bound.scoped_term(&CanonicalTerm::Truth).unwrap());
    let goal = ctx.scoped_term(&CanonicalTerm::Global(id)).unwrap();
    let premises = [
        SolverPremise {
            name: "visible_term",
            fact: &imported,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "foundation",
            fact: &foundation,
            source: PremiseSource::Foundation(tag),
        },
    ];
    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &premises,
        task_mode: SolverTaskMode::Theorem,
        import_base: 1,
    };
    let mut policy = SolverConfig::enabled_default();
    policy.tier2.enabled = false;
    policy.budget.max_work = 1234;
    let bytes = codec::encode(
        "native_a",
        "test.tex:1:2",
        &problem,
        0,
        std::slice::from_ref(&prefix),
        &policy,
        IncompleteReason::BudgetExhausted.as_str(),
    )
    .unwrap();
    let probe = codec::decode(&bytes).unwrap();
    assert_eq!(probe.policy, policy);
    assert_eq!(probe.goal, goal);
    assert_eq!(probe.ctx.types(), ctx.types());
    assert_eq!(probe.ctx.hypotheses(), ctx.hypotheses());
    assert_eq!(probe.ctx.global_typing().lookup(&id), Some(CoreType::Prop));
    assert_eq!(probe.direct_count, 0);
    assert_eq!(probe.prefix, [prefix]);
    assert_eq!(probe.premises[0].fact, imported);
    assert_eq!(probe.premises[1].source, PremiseSource::Foundation(tag));
    assert_eq!(probe.premises[1].fact, foundation);
    assert!(matches!(
        probe.run(Selection::Direct, policy).unwrap(),
        Outcome::Incomplete { .. }
    ));
    let result = probe.run(Selection::Original, policy).unwrap();
    assert!(
        matches!(
            result,
            Outcome::Replayed {
                dependencies: 1,
                ..
            }
        ),
        "{result:?}"
    );
    assert!(
        felix_kernel::certificate::decode(&bytes, ctx.global_typing(), |_| None, LIMITS).is_err()
    );
    for end in [0, 1, 8, 16, bytes.len() - 1] {
        assert!(codec::decode(&bytes[..end]).is_err());
    }
    let mut oversized = bytes.clone();
    oversized[8..16].copy_from_slice(&u64::MAX.to_le_bytes());
    assert!(codec::decode(&oversized).is_err());
    let mut trailing = bytes;
    trailing.push(0);
    assert!(codec::decode(&trailing).is_err());
}
