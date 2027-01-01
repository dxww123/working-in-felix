use super::*;
use crate::proof_archive::{self, local, with_owned_archive, BATCH};
use crate::{GlobalId, SolverConfig};
use felix_core::{checked_foundation, CoreType, GlobalTyping};
use felix_kernel::{replay_counters, truth_introduction_proof, ProofContext};
use felix_syntax::{scan_complete_verification_text, FelixParser, Lexicon, SourceDescriptor};

fn recording() -> ModuleDriver {
    let mut driver = ModuleDriver::new();
    driver.set_internal_solver_config(SolverConfig::enabled_default());
    driver.configure_owned_proofs(Arc::default(), true, None);
    driver
}

fn roots(count: usize) {
    let ctx = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(|_: &GlobalId| Some(CoreType::Prop)),
    );
    let proof = truth_introduction_proof(&ctx).unwrap();
    for _ in 0..count {
        proof_archive::record_scoped(&ctx, &[], &proof, proof.statement());
    }
}

#[test]
fn generated_batches_end_at_each_declaration_even_without_a_ledger() {
    let mut driver = recording();
    let ((empty, first), original) = with_owned_archive(Arc::default(), None, || {
        let empty = driver.proof_boundary().unwrap();
        roots(BATCH - 1);
        let first = driver.proof_boundary().unwrap();
        roots(2);
        (empty, first)
    });
    assert_eq!(empty, ProofBoundary::default());
    assert_eq!(first.generated_records as usize, BATCH - 1);
    assert_eq!(first.search_records, 0);
    let original = original.unwrap();
    let search = driver.take_proof_results().bytes.unwrap();
    // Replay-only callers need the same framing even without capturing
    // checkpoints, otherwise all later local hints become unreachable.
    let (_, check) = with_owned_archive(Arc::default(), Some(original.bytes.clone()), || {
        roots(BATCH - 1);
        proof_archive::start_declaration("second", 1, 0);
        roots(2);
    });
    assert!(check.unwrap().hit);
    let prefix = ProofPrefix::new(search, original.bytes, &[empty, first]).unwrap();
    let mut driver = recording();
    let (_, changed) = with_owned_archive(Arc::default(), None, || {
        driver.resume_proofs(prefix);
        roots(BATCH + 1);
    });
    let changed = changed.unwrap();
    assert_eq!(changed.records, 2 * BATCH);
    let (_, replay) = with_owned_archive(Arc::default(), Some(changed.bytes), || {
        roots(BATCH - 1);
        proof_archive::start_declaration("second", 1, 0);
        roots(BATCH + 1);
    });
    assert!(replay.unwrap().hit);
}

fn check(driver: &mut ModuleDriver, source: &str) -> ProofBoundary {
    let scan = scan_complete_verification_text(SourceDescriptor::new("test.tex"), source).unwrap();
    let parser = FelixParser::from_lexicon(&Lexicon::builtins());
    let blocks = scan
        .chunks
        .iter()
        .map(|chunk| parser.parse_block(chunk).unwrap())
        .collect::<Vec<_>>();
    driver.check_blocks(&blocks, false).unwrap();
    assert!(!driver.has_pending_obligations());
    driver.proof_boundary().unwrap()
}

const SEARCH: &str = r"\begin{theorem}\label{empty_set}
For all $x$ we have $x\not\in\emptyset$.
\end{theorem}
\begin{proof} Follows by \auto. \end{proof}";
const IMPLICIT: &str = r"\begin{theorem}\label{implicit}
For all $x$ we have $x=x$. \end{theorem}";

#[test]
fn truncation_then_resume_retains_both_streams_for_zero_search_replay() {
    ModuleDriver::prewarm_kernel_bases();
    let mut driver = recording();
    let ((first, second), original) = with_owned_archive(Arc::default(), None, || {
        let first = check(&mut driver, SEARCH);
        let second = check(&mut driver, IMPLICIT);
        // Even successful steps of a later failed declaration must go away.
        check(&mut driver, &SEARCH.replace("empty_set", "old_tail"));
        local::record_alternative(local::Kind::Cited);
        roots(2);
        (first, second)
    });
    let mut search = driver.take_proof_results().bytes.unwrap();
    let mut generated = original.unwrap().bytes;
    assert_eq!(first.search_records, 1);
    assert_eq!(second.search_records, 1);
    assert!(second.generated_records > first.generated_records);
    assert!(search.len() > second.search_bytes as usize);
    assert!(generated.len() > second.generated_bytes as usize);
    assert!(second.truncate(&mut search, &mut generated));
    let mut bad_search = search.clone();
    *bad_search.last_mut().unwrap() ^= 1;
    assert!(ProofPrefix::new(bad_search, generated.clone(), &[first, second]).is_none());
    let mut bad_count = second;
    bad_count.search_records += 1;
    assert!(ProofPrefix::new(search.clone(), generated.clone(), &[first, bad_count]).is_none());
    let before = replay_counters().0;
    let prefix = ProofPrefix::new(search, generated, &[first, second]).unwrap();
    let mut driver = recording();
    let new_tail = SEARCH.replace("empty_set", "new_tail");
    let (last, renewed) = with_owned_archive(Arc::default(), None, || {
        driver.resume_proofs(prefix);
        assert_eq!(replay_counters().0, before);
        assert_eq!(driver.proof_boundary(), Some(second));
        check(&mut driver, &new_tail)
    });
    let proofs = driver.take_proof_results();
    assert_eq!((proofs.hits, proofs.searches, proofs.admitted), (0, 1, 1));
    assert_eq!(last.search_records, 2);
    let mut driver = recording();
    driver.configure_owned_proofs(Arc::default(), true, Some(proofs.bytes.unwrap()));
    let (_, replay) = with_owned_archive(Arc::default(), Some(renewed.unwrap().bytes), || {
        assert_eq!(check(&mut driver, SEARCH), first);
        assert_eq!(check(&mut driver, IMPLICIT), second);
        assert_eq!(check(&mut driver, &new_tail), last);
    });
    let replay = replay.unwrap();
    let proofs = driver.take_proof_results();
    assert!(replay.hit && proofs.complete_hit);
    assert_eq!(replay.obvious_searches, 0);
    assert_eq!((proofs.hits, proofs.searches, proofs.admitted), (2, 0, 0));
}

#[test]
fn misaligned_or_damaged_stored_evidence_is_rejected_as_a_pair() {
    let mut driver = recording();
    let ((first, last), archive) = with_owned_archive(Arc::default(), None, || {
        roots(1);
        let first = driver.proof_boundary().unwrap();
        local::record_alternative(local::Kind::Implicit);
        let last = driver.proof_boundary().unwrap();
        (first, last)
    });
    let mut search = driver.take_proof_results().bytes.unwrap();
    let mut generated = archive.unwrap().bytes;
    let accepts = |rows: &[ProofBoundary]| {
        ProofPrefix::new(search.clone(), generated.clone(), rows).is_some()
    };
    assert!(accepts(&[first, last]));
    assert!(!accepts(&[last, first]));
    let mut wrong = first;
    wrong.generated_records += 1;
    assert!(!accepts(&[wrong, last]));
    let mut wrong = first;
    wrong.generated_bytes -= 1;
    assert!(!accepts(&[wrong, last]));
    let mut wrong = first;
    wrong.search_bytes = u32::MAX;
    assert!(!accepts(&[wrong, last]));
    generated.pop();
    assert!(ProofPrefix::new(search.clone(), generated.clone(), &[first, last]).is_none());
    assert!(ProofPrefix::new(search.clone(), generated.clone(), &[first]).is_some());
    generated[HEADER.len() + 4] ^= 1;
    let before = (search.clone(), generated.clone());
    assert!(!first.truncate(&mut search, &mut generated));
    assert_eq!((search, generated), before);
}
