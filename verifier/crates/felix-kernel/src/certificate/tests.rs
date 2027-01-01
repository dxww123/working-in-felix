use super::{wire as w, *};
use crate::{
    conjunction_introduction_proof, conjunction_left_proof, conversion_proof,
    derivation::DerivationNode, equality_reflexivity_proof, foundation_proof, hypothesis_proof,
    implication_introduction_proof, imported_proof, truth_introduction_proof, HypothesisIx,
    ImportIx, ProofContext,
};
use felix_core::{
    checked_foundation, scoped_with_merged_globals, CanonicalTerm, CoreIntrinsicTag, CoreType,
    FoundationAxiomTag, OpaqueInt,
};
use std::ptr;
use std::sync::Arc;

const LIMITS: DecoderLimits = DecoderLimits::standard();

#[test]
fn diagnostic_preserves_allocation_dag_without_changing_proof_canonicalization() {
    let ctx = context();
    let proof = truth_introduction_proof(&ctx).unwrap();
    let mut certificates = Vec::new();
    for shared in [true, false] {
        let first = Arc::new(CanonicalTerm::Truth);
        let other = if shared {
            first.clone()
        } else {
            Arc::new(CanonicalTerm::Truth)
        };
        let term = CanonicalTerm::And(first, other);
        let goal = ctx.scoped_term(&term).unwrap();
        let input = diagnostic::Input {
            context: ctx.types().clone(),
            hypotheses: Vec::new(),
            imports: Vec::new(),
            goal: goal.clone(),
        };
        let bytes = diagnostic::encode(&input, |_| None, LIMITS).unwrap();
        let (copy, _) = diagnostic::decode::<u32>(&bytes, |_| None, LIMITS).unwrap();
        let CanonicalTerm::And(a, b) = copy.goal.term() else {
            panic!("expected conjunction");
        };
        assert_eq!(Arc::ptr_eq(a, b), shared);
        let mut frame = record(&ctx, &proof);
        frame.imports.push(goal.close().unwrap());
        certificates.push(encoded(&[frame]));
    }
    assert_eq!(certificates[0], certificates[1]);
}

fn context() -> ProofContext<u32> {
    ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(|_: &u32| Some(CoreType::Prop)),
    )
}

fn record(ctx: &ProofContext<u32>, proof: &BuiltProof<u32>) -> ProofRecord<u32> {
    ProofRecord {
        derivation: proof.derivation().clone(),
        imports: vec![],
        context: ctx.types().clone(),
        hypotheses: ctx.hypotheses().to_vec(),
        goal: proof.statement().clone(),
    }
}

fn encoded(records: &[ProofRecord<u32>]) -> Vec<u8> {
    encode(records, |g| Some(g.to_le_bytes().to_vec()), LIMITS).unwrap()
}

fn decoded(data: &[u8], gt: &GlobalTyping<u32>) -> Result<Vec<ProofCandidate<u32>>> {
    decode(
        data,
        gt,
        |bytes| Some(u32::from_le_bytes(bytes.try_into().ok()?)),
        LIMITS,
    )
}

fn replay(
    candidate: &ProofCandidate<u32>,
    ctx: &ProofContext<u32>,
    record: &ProofRecord<u32>,
) -> Result<BuiltProof<u32>> {
    candidate.replay(
        ctx.foundation(),
        ctx.global_typing(),
        &record.imports,
        &record.context,
        &record.hypotheses,
        &record.goal,
    )
}

#[test]
fn replays_relocated_globals_with_current_imports_and_hypotheses() {
    let root = context();
    let make = |id| {
        let fact = root
            .scoped_term(&CanonicalTerm::Global(id))
            .unwrap()
            .close()
            .unwrap();
        let ctx = root
            .extend_binder(CoreType::Set)
            .extend_binder(CoreType::Prop);
        let hyp = ctx.scoped_term(&CanonicalTerm::Bound(0)).unwrap();
        let ctx = ctx.extend_hypothesis(hyp);
        let proof = conjunction_introduction_proof(
            imported_proof(&ctx, ImportIx(0), &fact),
            hypothesis_proof(&ctx, HypothesisIx(0)).unwrap(),
        )
        .unwrap();
        let mut rec = record(&ctx, &proof);
        rec.imports.push(fact);
        rec
    };
    let old = make(5);
    let bytes = encode(&[old], |g| (*g == 5).then(|| b"a::p".to_vec()), LIMITS).unwrap();
    let candidates = decode(
        &bytes,
        root.global_typing(),
        |s| (s == b"a::p").then_some(42),
        LIMITS,
    )
    .unwrap();
    let candidate = &candidates[0];
    assert_eq!(
        candidate.used_imports_and_external_hypotheses().unwrap(),
        (
            BTreeSet::from([ImportIx(0)]),
            BTreeSet::from([HypothesisIx(0)])
        )
    );
    let current = make(42);
    let proven = replay(candidate, &root, &current).unwrap();
    assert_eq!(proven.statement(), &current.goal);
    assert_eq!(candidate.context(), &current.context);
    assert_eq!(candidate.hypotheses(), current.hypotheses);
    assert_eq!(candidate.imports(), current.imports);
    let mut changed = current.clone();
    changed.imports = make(43).imports;
    assert_eq!(
        replay(candidate, &root, &changed),
        Err(CertificateError::EnvironmentMismatch)
    );
    changed = current.clone();
    changed.hypotheses.clear();
    assert!(replay(candidate, &root, &changed).is_err());
    changed = current;
    changed.context = CoreContext::empty();
    assert!(replay(candidate, &root, &changed).is_err());
    assert!(decode(&bytes, root.global_typing(), |_| None, LIMITS).is_err());
    let gt = GlobalTyping::from_lookup(|_: &u32| Some(CoreType::Set));
    assert!(decode(&bytes, &gt, |_| Some(42), LIMITS).is_err());
}

#[test]
fn embedding_a_replayed_proof_does_not_change_the_enclosing_certificate() {
    let ctx = context();
    let truth = truth_introduction_proof(&ctx).unwrap();
    let extra = ctx.scoped_term(&CanonicalTerm::Global(4)).unwrap();
    let first = crate::disjunction_left_proof(&ctx, truth, extra.clone()).unwrap();
    let proof = crate::disjunction_left_proof(&ctx, first, extra).unwrap();
    let mut original = record(&ctx, &proof);
    let before = encoded(std::slice::from_ref(&original));
    let candidate = decoded(&before, ctx.global_typing()).unwrap();
    let replayed = replay(&candidate[0], &ctx, &original).unwrap();
    original.derivation = replayed.derivation().clone();
    let after = encoded(&[original]);
    assert_eq!(before, after);
}

#[test]
fn global_order_is_stable_across_owner_renumbering() {
    let ctx = context();
    let make = |left: u32, right: u32| {
        let term = CanonicalTerm::Imp(
            Arc::new(CanonicalTerm::Global(left)),
            Arc::new(CanonicalTerm::Global(right)),
        );
        let proof = equality_reflexivity_proof(ctx.scoped_term(&term).unwrap()).unwrap();
        encode(
            &[record(&ctx, &proof)],
            |g| Some(vec![u8::from(*g != left)]),
            LIMITS,
        )
        .unwrap()
    };
    assert_eq!(make(1, 2), make(23, 1));
}

#[test]
fn restored_hidden_globals_are_checked_and_names_are_injective() {
    let ctx = context();
    let truth = truth_introduction_proof(&ctx).unwrap();
    let a = ctx.scoped_term(&CanonicalTerm::Global(1)).unwrap();
    let b = ctx.scoped_term(&CanonicalTerm::Global(2)).unwrap();
    let mut rec = record(&ctx, &truth);
    rec.goal = scoped_with_merged_globals(&rec.goal, &[&a, &b]).unwrap();
    let records = [rec];
    assert!(encode(&records, |_| Some(vec![0]), LIMITS).is_err());
    let bytes = encoded(&records);
    let restored = decoded(&bytes, ctx.global_typing()).unwrap();
    assert_eq!(
        restored[0].goal().global_type_entries(),
        records[0].goal.global_type_entries()
    );
    assert!(decode(&bytes, ctx.global_typing(), |_| Some(5), LIMITS).is_err());
    let missing = GlobalTyping::from_lookup(|g: &u32| (*g == 1).then_some(CoreType::Prop));
    assert!(decoded(&bytes, &missing).is_err());
}

#[test]
fn checked_terms_and_foundation_round_trip() {
    use CanonicalTerm::*;
    let ctx = context();
    let arrow = CoreType::Arrow(Arc::new(CoreType::Prop), Arc::new(CoreType::Prop));
    let terms = vec![
        App(
            Arc::new(Lam(CoreType::Prop, Arc::new(Bound(0)))),
            Arc::new(Truth),
        ),
        Forall(
            CoreType::Prop,
            Arc::new(Exists(CoreType::Set, Arc::new(Bound(1)))),
        ),
        Imp(
            Arc::new(Not(Arc::new(Falsum))),
            Arc::new(Or(Arc::new(Truth), Arc::new(Falsum))),
        ),
        LogicalSelect(arrow),
        Intrinsic(CoreIntrinsicTag::Member),
        OpaqueInteger(OpaqueInt(i128::MIN)),
        Eq(
            CoreType::Set,
            Arc::new(Intrinsic(CoreIntrinsicTag::Empty)),
            Arc::new(OpaqueInteger(OpaqueInt(0))),
        ),
    ];
    let mut records = terms
        .into_iter()
        .map(|t| {
            let proof = equality_reflexivity_proof(ctx.scoped_term(&t).unwrap()).unwrap();
            record(&ctx, &proof)
        })
        .collect::<Vec<_>>();
    records.push(record(
        &ctx,
        &foundation_proof(&ctx, FoundationAxiomTag::PairSetCharacteristic),
    ));
    let candidates = decoded(&encoded(&records), ctx.global_typing()).unwrap();
    for (candidate, rec) in candidates.iter().zip(records) {
        assert_eq!(
            replay(candidate, &ctx, &rec).unwrap().derivation(),
            &rec.derivation
        );
    }
}

#[test]
fn preserves_diamonds_between_roots_and_counts_depth_on_memo_hits() {
    let ctx = context();
    let mut proof = truth_introduction_proof(&ctx).unwrap();
    for _ in 0..70 {
        let pair = conjunction_introduction_proof(proof.clone(), proof).unwrap();
        proof = conjunction_left_proof(pair).unwrap();
    }
    let rec = record(&ctx, &proof);
    let bytes = encoded(&[rec.clone(), rec.clone()]);
    assert!(bytes.len() < 2048);
    let candidates = decoded(&bytes, ctx.global_typing()).unwrap();
    let first = replay(&candidates[0], &ctx, &rec).unwrap();
    let second = replay(&candidates[1], &ctx, &rec).unwrap();
    assert!(ptr::eq(
        first.derivation().node(),
        second.derivation().node()
    ));
    let DerivationNode::ConjunctionLeftElimination(child) = first.derivation().node() else {
        panic!()
    };
    let DerivationNode::ConjunctionIntroduction(a, b) = child.node() else {
        panic!()
    };
    assert!(ptr::eq(a.node(), b.node()));
    let shallow = DecoderLimits {
        maximum_depth: 140,
        ..LIMITS
    };
    assert!(encode(&[rec], |_| None, shallow).is_err());
    assert!(decode(&bytes, ctx.global_typing(), |_| None, shallow).is_err());
}

#[test]
fn closed_hypotheses_are_distinguished_from_out_of_range_premises() {
    let ctx = context();
    let premise = ctx.scoped_term(&CanonicalTerm::Truth).unwrap();
    let body = hypothesis_proof(&ctx.extend_hypothesis(premise.clone()), HypothesisIx(0)).unwrap();
    let closed = implication_introduction_proof(premise.clone(), body.clone()).unwrap();
    let rec = record(&ctx, &closed);
    let candidates = decoded(&encoded(std::slice::from_ref(&rec)), ctx.global_typing()).unwrap();
    assert_eq!(
        candidates[0]
            .used_imports_and_external_hypotheses()
            .unwrap(),
        (BTreeSet::new(), BTreeSet::new())
    );
    replay(&candidates[0], &ctx, &rec).unwrap();
    assert!(decoded(&encoded(&[record(&ctx, &body)]), ctx.global_typing()).is_err());
    let imported = imported_proof(&ctx, ImportIx(0), &premise.close().unwrap());
    assert!(decoded(&encoded(&[record(&ctx, &imported)]), ctx.global_typing()).is_err());
}

#[test]
fn replay_measurements_are_thread_local_and_include_failed_attempts() {
    let before = crate::replay_counters();
    std::thread::spawn(|| {
        let ctx = context();
        let leaf = truth_introduction_proof(&ctx).unwrap();
        let proof = conjunction_introduction_proof(leaf.clone(), leaf).unwrap();
        let rec = record(&ctx, &proof);
        let candidates =
            decoded(&encoded(std::slice::from_ref(&rec)), ctx.global_typing()).unwrap();
        assert_eq!(crate::replay_counters(), (0, 0));
        replay(&candidates[0], &ctx, &rec).unwrap();
        assert_eq!(crate::replay_counters(), (1, 3));
        assert!(crate::replay_derivation_with_limits(
            ctx.foundation(),
            ctx.global_typing(),
            &[],
            ctx.types(),
            &[],
            proof.derivation(),
            KernelReplayLimits::new(2, 10),
        )
        .is_err());
        assert_eq!(crate::replay_counters(), (2, 5));
    })
    .join()
    .unwrap();
    assert_eq!(crate::replay_counters(), before);
}

#[test]
fn forged_goal_or_conversion_cost_never_produces_a_built_proof() {
    let ctx = context();
    let truth = truth_introduction_proof(&ctx).unwrap();
    let mut forged = record(&ctx, &truth);
    forged.goal = ctx.scoped_term(&CanonicalTerm::Falsum).unwrap();
    let candidates = decoded(&encoded(std::slice::from_ref(&forged)), ctx.global_typing()).unwrap();
    assert!(replay(&candidates[0], &ctx, &forged).is_err());

    let converted = conversion_proof(&ctx, truth.clone(), truth.statement().clone()).unwrap();
    let rec = record(&ctx, &converted);
    let mut bytes = encoded(std::slice::from_ref(&rec));
    let candidates = decoded(&bytes, ctx.global_typing()).unwrap();
    replay(&candidates[0], &ctx, &rec).unwrap();
    // Last instruction before the fixed-size empty-environment root is Convert.
    let cost = bytes.len() - 1 - 21 - 4;
    assert_eq!(bytes[cost - 9], w::CONVERT_JUDGEMENT);
    bytes[cost] ^= 1;
    let forged = decoded(&bytes, ctx.global_typing()).unwrap();
    assert_eq!(
        replay(&forged[0], &ctx, &rec),
        Err(CertificateError::ReplayFailed)
    );
    bytes[cost..cost + 4].copy_from_slice(&u32::MAX.to_le_bytes());
    assert!(decoded(&bytes, ctx.global_typing()).is_err());
}

#[test]
fn rejects_malformed_frames_and_excessive_resources() {
    let ctx = context();
    let gt = ctx.global_typing();
    let rec = record(&ctx, &truth_introduction_proof(&ctx).unwrap());
    let bytes = encoded(&[rec]);
    for end in 0..bytes.len() {
        assert!(decoded(&bytes[..end], gt).is_err());
    }
    let mut trailing = bytes.clone();
    trailing.push(0);
    assert!(decoded(&trailing, gt).is_err());
    let mut wrong = bytes.clone();
    wrong[7] ^= 1;
    assert!(decoded(&wrong, gt).is_err());
    for payload in [
        vec![255],
        vec![w::NOT, 0, 0, 0, 0],
        vec![w::CONJUNCTION_LEFT_ELIMINATION, 0, 0, 0, 0],
        vec![w::USE_FOUNDATION_FACT, 255, 0, 0, 0],
        vec![w::INTRINSIC, 0, 1, 0, 0],
        vec![w::EVIDENCE, 255, 255, 255, 255],
    ] {
        let data = [w::MAGIC.as_slice(), &payload, &[w::END]].concat();
        assert!(decoded(&data, gt).is_err());
    }
    for limits in [
        DecoderLimits {
            maximum_nodes: 1,
            ..LIMITS
        },
        DecoderLimits {
            maximum_elements: 0,
            ..LIMITS
        },
        DecoderLimits {
            maximum_list_elements: 0,
            ..LIMITS
        },
        DecoderLimits {
            maximum_depth: 0,
            ..LIMITS
        },
        DecoderLimits {
            maximum_input_bytes: bytes.len() as u64 - 1,
            ..LIMITS
        },
    ] {
        assert!(matches!(
            decode(&bytes, gt, |_| None, limits),
            Err(CertificateError::Limit(_))
        ));
    }
}
