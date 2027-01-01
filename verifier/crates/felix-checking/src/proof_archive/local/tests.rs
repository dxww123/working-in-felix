use super::*;
use crate::obvious::{ObviousBudget, SearchPolicy};
use crate::proof_archive::{with_archive, Archive, HEADER};
use felix_core::{
    checked_foundation, CanonicalTerm, CoreType, FoundationAxiomTag, GlobalTyping,
    ScopedCheckedCore,
};
use felix_kernel::{
    foundation_proof, hypothesis_proof, imported_proof, replay_counters, truth_introduction_proof,
    ProofContext,
};
use std::collections::BTreeMap;

type Ctx = ProofContext<GlobalId>;
type Goal = ScopedCheckedCore<GlobalId>;

fn context() -> Ctx {
    Ctx::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(|_: &GlobalId| Some(CoreType::Prop)),
    )
}

fn atom(ctx: &Ctx, id: u64) -> Goal {
    ctx.scoped_term(&CanonicalTerm::Global(GlobalId((1 << 63) | id)))
        .unwrap()
}

fn request<'a>(
    ctx: &'a Ctx,
    goal: &'a Goal,
    imports: &'a [(ImportIx, Fact)],
    auto: &'a mut Vec<Fact>,
) -> ObviousRequest<'a> {
    ObviousRequest {
        ctx,
        imports,
        definition_map: None,
        definition_views: &[],
        local_def_outer_positions: &[],
        notions: None,
        auto_imports: Some(auto),
        goal,
        requirement: ProofRequirement::AnyObviousProof,
        budget: ObviousBudget::default(),
        policy: SearchPolicy::production(),
        max_depth: 8,
    }
}

/// Encode a well-typed DAG without consulting the source authorization policy.
/// This models an untrusted writer who can recompute every wire checksum.
fn forge(kind: Kind, req: &ObviousRequest<'_>, base: usize, proof: &Proof) -> Vec<u8> {
    let mut writer = Writer::new(Default::default(), None);
    writer.save_local(req, base, binding(req, kind, base).unwrap(), proof);
    writer.finish().unwrap().bytes
}

fn check(
    kind: Kind,
    req: ObviousRequest<'_>,
    existing: Option<&[u8]>,
) -> (ObviousRunReport, Archive) {
    let (report, archive) = with_archive(Default::default(), existing, || run(kind, req, None));
    (report.unwrap(), archive.unwrap())
}

#[test]
fn local_hit_replays_once_and_bad_frames_are_repaired_by_search() {
    let ctx = context();
    let goal = atom(&ctx, 1);
    let fact = goal.close().unwrap();
    let cited = [(ImportIx(0), fact.clone())];
    let attempt = |existing: Option<&[u8]>| {
        let mut auto = vec![fact.clone()];
        let n = replay_counters().0;
        let req = request(&ctx, &goal, &cited, &mut auto);
        let (report, archive) = check(Kind::Cited, req, existing);
        assert_eq!(report.result.unwrap().statement(), &goal);
        assert_eq!(replay_counters().0 - n, 1);
        assert_eq!(archive.records, 1);
        assert_eq!(auto, std::slice::from_ref(&fact));
        archive
    };
    let cold = attempt(None);
    assert_eq!((cold.obvious_hits, cold.obvious_searches), (0, 1));
    let hot = attempt(Some(&cold.bytes));
    assert!(hot.hit);
    assert_eq!((hot.obvious_hits, hot.obvious_searches), (1, 0));
    assert_eq!(hot.bytes, cold.bytes);

    let mut damaged = cold.bytes.clone();
    damaged.truncate(damaged.len() - 1);
    let mut invalid_slot = cold.bytes.clone();
    // Tag, frame length, kind, base and citation count precede the first slot.
    let first_slot = HEADER.len() + TAG.len() + 4 + 1 + 4 + 4;
    invalid_slot[first_slot..first_slot + 4].copy_from_slice(&u32::MAX.to_le_bytes());
    for bytes in [damaged, invalid_slot] {
        let repaired = attempt(Some(&bytes));
        assert!(!repaired.hit);
        assert_eq!((repaired.obvious_hits, repaired.obvious_searches), (0, 1));
        assert_eq!(repaired.bytes, cold.bytes);
    }
}

#[test]
fn alternative_subproofs_commit_only_with_a_complete_branch() {
    let ctx = context();
    let goal = atom(&ctx, 1);
    let fact = goal.close().unwrap();
    let cited = [(ImportIx(0), fact.clone())];
    let mut auto = vec![fact];
    let req = request(&ctx, &goal, &cited, &mut auto);
    let proof = imported_proof(&ctx, ImportIx(0), &cited[0].1);
    let mut bytes = forge(Kind::Cited, &req, 1, &proof);
    bytes.splice(
        HEADER.len()..HEADER.len(),
        ALTERNATIVE
            .iter()
            .copied()
            .chain([Kind::AutoStructure as u8]),
    );
    let (_, archive) = with_archive(Default::default(), Some(&bytes), || {
        // A later successful child alone is insufficient. A missing second
        // child aborts this trial without consuming the first child.
        let mut replay_child = || {
            let req = request(&ctx, &goal, &cited, &mut auto);
            run(Kind::Cited, req, None)?
                .result
                .map_err(|_| missing_candidate())
        };
        let aborted = try_alternative(Kind::AutoStructure, || {
            assert!(probing());
            replay_child().unwrap();
            replay_child()
        });
        assert!(aborted.unwrap().is_none());
        assert!(!probing());
        assert!(try_alternative(Kind::Cited, || Ok(())).unwrap().is_none());
        let rejected = try_alternative::<()>(Kind::AutoStructure, || {
            Err(CheckingError::KernelReplayFailed(
                "invalid reconstruction".into(),
            ))
        });
        assert!(matches!(
            rejected,
            Err(CheckingError::KernelReplayFailed(_))
        ));
        assert!(!probing());
        let proof = try_alternative(Kind::AutoStructure, replay_child)
            .unwrap()
            .unwrap();
        assert_eq!(proof.statement(), &goal);
        assert!(!probing());
    });
    let archive = archive.unwrap();
    assert!(archive.hit);
    assert_eq!(archive.bytes, bytes);
    assert_eq!(
        (
            archive.records,
            archive.obvious_hits,
            archive.obvious_searches
        ),
        (1, 1, 0)
    );
}

#[test]
fn nested_alternatives_keep_the_outer_proof_transaction_active() {
    let ctx = context();
    let goal = atom(&ctx, 1);
    let fact = goal.close().unwrap();
    let cited = [(ImportIx(0), fact.clone())];
    let mut auto = vec![fact];
    let req = request(&ctx, &goal, &cited, &mut auto);
    let proof = imported_proof(&ctx, ImportIx(0), &cited[0].1);
    let mut bytes = forge(Kind::Cited, &req, 1, &proof);
    for _ in 0..2 {
        bytes.splice(
            HEADER.len()..HEADER.len(),
            ALTERNATIVE.iter().copied().chain([Kind::AutoLocal as u8]),
        );
    }
    let (_, archive) = with_archive(Default::default(), Some(&bytes), || {
        let mut branch = || {
            let child = try_alternative(Kind::AutoLocal, || {
                let req = request(&ctx, &goal, &cited, &mut auto);
                run(Kind::Cited, req, None)?
                    .result
                    .map_err(|_| missing_candidate())
            })?;
            assert!(probing());
            child.ok_or_else(missing_candidate)
        };
        let aborted = try_alternative(Kind::AutoLocal, || {
            branch()?;
            branch()
        });
        assert!(aborted.unwrap().is_none());
        assert!(!probing());
        let before = replay_counters();
        let proof = try_alternative(Kind::AutoLocal, branch).unwrap().unwrap();
        assert_eq!(replay_counters().0 - before.0, 1);
        assert_eq!(proof.statement(), &goal);
        assert!(!probing());
    });
    let archive = archive.unwrap();
    assert!(archive.hit);
    assert_eq!(archive.bytes, bytes);
    assert_eq!((archive.obvious_hits, archive.obvious_searches), (1, 0));
}

#[test]
fn alternative_with_mismatched_journal_restores_search_and_the_cursor() {
    let ctx = context();
    let goal = atom(&ctx, 1);
    let fact = goal.close().unwrap();
    let cited = [(ImportIx(0), fact.clone())];
    let mut auto = vec![fact];
    let mut damaged = HEADER.to_vec();
    damaged.extend_from_slice(ALTERNATIVE);
    damaged.push(Kind::AutoLocal as u8);
    damaged.extend_from_slice(b"untrusted alternate path");
    let (report, archive) = with_archive(Default::default(), Some(&damaged), || {
        let wrong = try_alternative(Kind::AutoLocal, || {
            record_solver_route();
            Ok(())
        });
        assert!(wrong.unwrap().is_none());
        assert!(!probing());
        run(Kind::Cited, request(&ctx, &goal, &cited, &mut auto), None)
    });
    assert_eq!(report.unwrap().result.unwrap().statement(), &goal);
    let archive = archive.unwrap();
    assert!(!archive.hit);
    assert_eq!(
        (
            archive.records,
            archive.obvious_hits,
            archive.obvious_searches
        ),
        (1, 0, 1)
    );
    assert!(archive.bytes[HEADER.len()..].starts_with(TAG));
}

#[test]
fn an_uncited_prefix_fact_cannot_solve_a_later_step() {
    let ctx = context();
    let goal = atom(&ctx, 1);
    let earlier = goal.close().unwrap();
    let cited = [(ImportIx(1), atom(&ctx, 2).close().unwrap())];
    let mut auto = vec![earlier.clone(), cited[0].1.clone()];
    let original = auto.clone();
    let req = request(&ctx, &goal, &cited, &mut auto);
    let wrong = imported_proof(&ctx, ImportIx(0), &earlier);
    let bytes = forge(Kind::Cited, &req, 2, &wrong);
    let (report, archive) = check(Kind::Cited, req, Some(&bytes));
    assert!(report.result.is_err());
    assert_eq!((archive.obvious_hits, archive.obvious_searches), (0, 1));
    assert_eq!(auto, original);
}

#[test]
fn identical_slot_and_goal_do_not_override_the_current_scope() {
    let ctx = context();
    let goal = atom(&ctx, 1);
    let ctx_a = ctx.extend_hypothesis(goal.clone());
    let ctx_b = ctx.extend_hypothesis(atom(&ctx, 2));
    let mut imports = vec![];
    let req = request(&ctx_a, &goal, &[], &mut imports);
    let bytes = forge(
        Kind::Implicit,
        &req,
        0,
        &hypothesis_proof(&ctx_a, HypothesisIx(0)).unwrap(),
    );
    let req = request(&ctx_b, &goal, &[], &mut imports);
    let (report, archive) = check(Kind::Implicit, req, Some(&bytes));
    assert!(report.result.is_err());
    assert_eq!((archive.obvious_hits, archive.obvious_searches), (0, 1));
}

#[test]
fn a_citation_and_an_unused_definition_cannot_pass_definition_mode() {
    let ctx = context();
    let goal = atom(&ctx, 1);
    let fact = goal.close().unwrap();
    let cited = [(ImportIx(0), fact.clone())];
    let other = atom(&ctx, 2).close().unwrap();
    let views = BTreeMap::from([(GlobalId((1 << 63) | 2), vec![other.clone()])]);
    let proof = imported_proof(&ctx, ImportIx(0), &fact);
    for added in [false, true] {
        let mut imports = vec![fact.clone()];
        if added {
            imports.push(other.clone());
        }
        let mut req = request(&ctx, &goal, &cited, &mut imports);
        req.definition_map = Some(&views);
        req.requirement = ProofRequirement::MustUseCanonicalDefinition;
        let bytes = forge(Kind::Definition, &req, 1, &proof);
        imports.truncate(1);
        let mut req = request(&ctx, &goal, &cited, &mut imports);
        req.definition_map = Some(&views);
        req.requirement = ProofRequirement::MustUseCanonicalDefinition;
        let (report, archive) = check(Kind::Definition, req, Some(&bytes));
        assert!(report.result.is_err());
        assert_eq!((archive.obvious_hits, archive.obvious_searches), (0, 1));
        assert_eq!(imports, std::slice::from_ref(&fact));
    }
}

#[test]
fn definition_requires_a_used_canonical_origin_and_restores_only_current_views() {
    let ctx = context();
    let goal = atom(&ctx, 1);
    let fact = goal.close().unwrap();
    let head = GlobalId((1 << 63) | 1);
    let views = BTreeMap::from([(head, vec![fact.clone()])]);
    let mut auto = vec![fact.clone()];
    let mut req = request(&ctx, &goal, &[], &mut auto);
    req.definition_map = Some(&views);
    req.requirement = ProofRequirement::MustUseCanonicalDefinition;
    let proof = imported_proof(&ctx, ImportIx(0), &fact);
    let bytes = forge(Kind::Definition, &req, 0, &proof);
    auto.clear();
    let mut req = request(&ctx, &goal, &[], &mut auto);
    req.definition_map = Some(&views);
    req.requirement = ProofRequirement::MustUseCanonicalDefinition;
    let (report, archive) = check(Kind::Definition, req, Some(&bytes));
    assert_eq!(report.result.unwrap().statement(), &goal);
    assert_eq!((archive.obvious_hits, archive.obvious_searches), (1, 0));
    assert_eq!(auto, std::slice::from_ref(&fact));

    let wrong = BTreeMap::from([(head, vec![atom(&ctx, 2).close().unwrap()])]);
    auto.clear();
    let mut req = request(&ctx, &goal, &[], &mut auto);
    req.definition_map = Some(&wrong);
    req.requirement = ProofRequirement::MustUseCanonicalDefinition;
    let (report, archive) = check(Kind::Definition, req, Some(&bytes));
    assert!(report.result.is_err());
    assert_eq!((archive.obvious_hits, archive.obvious_searches), (0, 1));
    assert!(auto.is_empty());

    let trivial = truth_introduction_proof(&ctx).unwrap();
    let mut req = request(&ctx, trivial.statement(), &[], &mut auto);
    req.definition_map = Some(&views);
    req.requirement = ProofRequirement::MustUseCanonicalDefinition;
    let bytes = forge(Kind::Definition, &req, 0, &trivial);
    let (report, archive) = check(Kind::Definition, req, Some(&bytes));
    assert!(report.result.is_err());
    assert_eq!(archive.obvious_hits, 0);
}

#[test]
fn classical_refutations_reuse_the_kernels_double_negation_step() {
    let ctx = context();
    let goal = atom(&ctx, 1);
    let neg = CanonicalTerm::not(goal.term().clone());
    let scope = ctx.extend_hypothesis(ctx.scoped_term(&CanonicalTerm::not(neg)).unwrap());
    let premise = hypothesis_proof(&scope, HypothesisIx(0)).unwrap();
    let proof =
        felix_kernel::double_negation_elimination_proof(&scope, goal.clone(), premise).unwrap();
    let mut imports = vec![];
    let req = request(&scope, &goal, &[], &mut imports);
    let bytes = forge(Kind::Implicit, &req, 0, &proof);
    let (report, archive) = check(Kind::Implicit, req, Some(&bytes));
    assert_eq!(report.result.unwrap().statement(), &goal);
    assert_eq!((archive.obvious_hits, archive.obvious_searches), (1, 0));
}

#[test]
fn local_proofs_cannot_introduce_an_implicit_foundation_axiom() {
    let ctx = context();
    let proof = foundation_proof(&ctx, FoundationAxiomTag::SetExtensionality);
    let mut imports = vec![];
    let mut req = request(&ctx, proof.statement(), &[], &mut imports);
    req.budget.focused_work_limit = 0;
    let bytes = forge(Kind::Implicit, &req, 0, &proof);
    let (report, archive) = check(Kind::Implicit, req, Some(&bytes));
    assert!(report.result.is_err());
    assert_eq!((archive.obvious_hits, archive.obvious_searches), (0, 1));
}
