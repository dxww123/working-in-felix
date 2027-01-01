use super::*;
use crate::certificates::GlobalNames;
use crate::proof_archive::{self, ProofPrefix};
use crate::SolverConfig;
use felix_syntax::{
    declaration_ranges, scan_complete_verification_text, Block, FelixParser, Lexicon,
};

const MIXED: &str = r"
\begin{definition}\label{good_def}
  Let $x$ be a set. $x$ is prefixgood iff $x=x$.
\end{definition}
\begin{abbreviation}\label{same}
  $\samevalue{x}=x$.
\end{abbreviation}
\begin{classification}\label{good_rule}
  Let $x$ be a set. Then $x$ is prefixgood.
\end{classification}
\begin{proof} Follows by \obv{good_def}. \end{proof}
\begin{theorem}\label{use_rule}
  Let $x$ be a set. Then $\samevalue{x}$ is prefixgood.
\end{theorem}
\begin{proof} Follows by notion. \end{proof}
\begin{theorem}\label{use_solver}
  For all $x$ we have $x\not\in\emptyset$.
\end{theorem}
\begin{proof} Follows by \auto. \end{proof}
\begin{theorem}\label{implicit} For all $x$ we have $x=x$. \end{theorem}";

fn parse(lexicon: &mut Lexicon, text: &str) -> Vec<Block> {
    let scan = scan_complete_verification_text(SourceDescriptor::new("fixture.tex"), text).unwrap();
    scan.chunks
        .iter()
        .enumerate()
        .map(|(i, chunk)| {
            felix_syntax::adapt::adapt_lexicon_for_chunk_with_fixity(
                lexicon,
                chunk,
                scan.chunk_fixities.get(i).copied().flatten(),
            )
            .unwrap();
            FelixParser::from_lexicon(lexicon)
                .parse_block(chunk)
                .unwrap()
        })
        .collect()
}

fn worker(owner: u32, imports: &[&ModuleArtifact]) -> (ModuleDriver, Arc<GlobalNames>) {
    ModuleDriver::prewarm_kernel_bases();
    let mut owners = vec![owner];
    owners.extend(imports.iter().map(|dep| dep.owner));
    let names = Arc::new(
        GlobalNames::new(
            owners
                .iter()
                .enumerate()
                .map(|(i, &owner)| (owner, [i as u8; 32])),
        )
        .unwrap(),
    );
    let mut driver =
        ModuleDriver::from_imports(owner, Arc::new(ModuleMask::from_ids(&owners)), imports)
            .unwrap();
    driver.set_discard_on_error(true);
    driver.set_internal_solver_config(SolverConfig::enabled_default());
    driver.configure_owned_proofs(names.clone(), true, None);
    (driver, names)
}

struct Recorded {
    journal: DeclarationJournal,
    search: Vec<u8>,
    generated: Vec<u8>,
}

fn record(blocks: &[Block], imports: &[&ModuleArtifact]) -> Recorded {
    let (mut driver, names) = worker(7, imports);
    let mut journal = DeclarationJournal::new(7, imports).unwrap();
    let (result, archive) = proof_archive::with_owned_archive(names, None, || {
        driver.check_blocks_journaled(blocks, false, Some(&mut journal))
    });
    result.unwrap();
    assert!(!journal.bytes().unwrap().is_empty());
    Recorded {
        journal,
        search: driver.take_proof_results().bytes.unwrap(),
        generated: archive.unwrap().bytes,
    }
}

fn same_state(actual: &ModuleDriver, fresh: &ModuleDriver) {
    assert_eq!(actual.closure.objects(), fresh.closure.objects());
    assert_eq!(
        actual.closure.by_name().entries,
        fresh.closure.by_name().entries
    );
    assert_eq!(actual.facts.entries, fresh.facts.entries);
    assert_eq!(actual.authorities.entries, fresh.authorities.entries);
    assert_eq!(actual.notions.rules, fresh.notions.rules);
    assert_eq!(actual.definition_facts, fresh.definition_facts);
    assert_eq!(actual.abbreviation_facts, fresh.abbreviation_facts);
    assert_eq!(actual.inline_abbreviations, fresh.inline_abbreviations);
    assert_eq!(actual.classifications, fresh.classifications);
    assert_eq!(
        actual.classifications_by_concl,
        fresh.classifications_by_concl
    );
    assert_eq!(actual.ground_classifications, fresh.ground_classifications);
    assert_eq!(actual.current_module_lemmas, fresh.current_module_lemmas);
    assert_eq!(
        actual.structures.schemas.entries,
        fresh.structures.schemas.entries
    );
    assert_eq!(
        actual.structures.field_resources,
        fresh.structures.field_resources
    );
    assert_eq!(
        actual.struct_construction_laws.entries,
        fresh.struct_construction_laws.entries
    );
    assert_eq!(
        actual.struct_construction_proj_laws,
        fresh.struct_construction_proj_laws
    );
    assert_eq!(actual.datatype_basis, fresh.datatype_basis);
    assert_eq!(actual.datatypes, fresh.datatypes);
    assert_eq!(
        actual.next_anonymous_authority_seq,
        fresh.next_anonymous_authority_seq
    );
}

/// The first process recorded module 7. Compare with sequential checking in
/// slot 23 at each cut, then continue the same source to catch stale ordinals
/// and omissions from the inference indices. A consumer sees only a final,
/// independently re-decodable export.
fn all_boundaries(source: &str) {
    let blocks = parse(&mut Lexicon::builtins(), source);
    let saved = record(&blocks, &[]);
    let ranges = declaration_ranges(&blocks).collect::<Vec<_>>();
    assert_eq!(ranges.len(), saved.journal.ends().len());
    let (mut fresh, _) = worker(23, &[]);
    let (mut complete, _) = worker(23, &[]);
    complete.check_blocks(&blocks, false).unwrap();
    for (i, range) in ranges.iter().enumerate() {
        fresh.check_blocks(&blocks[range.clone()], false).unwrap();
        let (mut driver, names) = worker(23, &[]);
        let ends = &saved.journal.ends()[..=i];
        let boundaries = ends.iter().map(|end| end.proofs).collect::<Vec<_>>();
        let before = (
            felix_kernel::replay_counters(),
            proof_archive::obvious_search_count(),
        );
        let prefix =
            ProofPrefix::new(saved.search.clone(), saved.generated.clone(), &boundaries).unwrap();
        let mut journal = DeclarationJournal::restore(
            &mut driver,
            &[],
            &saved.journal.bytes().unwrap()[..ends[i].state_end],
            ends.to_vec(),
            DecoderLimits::standard(),
        )
        .unwrap();
        assert_eq!(journal.reused(), i + 1);
        assert_eq!(
            journal.base_obligations(),
            fresh.internal_solver_telemetry().calls
        );
        assert_eq!(driver.internal_solver_telemetry().calls, 0);
        assert_eq!(
            (
                felix_kernel::replay_counters(),
                proof_archive::obvious_search_count()
            ),
            before
        );
        same_state(&driver, &fresh);
        let (result, archive) = proof_archive::with_owned_archive(names, None, || {
            driver.resume_proofs(prefix);
            driver.check_blocks_journaled(&blocks, false, Some(&mut journal))
        });
        result.unwrap();
        assert_eq!(journal.attempted(), ranges.len() - i - 1);
        assert_eq!(journal.ends().len(), ranges.len());
        assert_eq!(archive.unwrap().bytes, saved.generated);
        assert_eq!(driver.take_proof_results().bytes.unwrap(), saved.search);
        same_state(&driver, &complete);
        // The new sequence of deltas must itself be a valid next checkpoint,
        // including the transition between restored and newly checked rows.
        let (mut following, _) = worker(23, &[]);
        DeclarationJournal::restore(
            &mut following,
            &[],
            journal.bytes().unwrap(),
            journal.ends().to_vec(),
            DecoderLimits::standard(),
        )
        .unwrap();
        same_state(&following, &complete);
        let (artifact, _) = driver.finish_module_with_seed().unwrap();
        let bytes = artifact.encode_verified_exports(&[]).unwrap();
        let next =
            ModuleArtifact::restore_verified_exports(&bytes, 23, &[], DecoderLimits::standard())
                .unwrap();
        let (consumer, _) = worker(53, &[&next]);
        assert_eq!(consumer.facts.entries, complete.facts.entries);
        assert_eq!(consumer.authorities.entries, complete.authorities.entries);
    }
}

#[test]
fn definitions_abbreviations_and_classifications_match_at_every_boundary() {
    all_boundaries(MIXED);
}

#[test]
fn a_later_classification_cannot_discharge_an_earlier_notion_step() {
    let blocks = parse(&mut Lexicon::builtins(), MIXED);
    let saved = record(&blocks, &[]);
    let ends = &saved.journal.ends()[..2];
    let (mut driver, _) = worker(8, &[]);
    DeclarationJournal::restore(
        &mut driver,
        &[],
        &saved.journal.bytes().unwrap()[..ends[1].state_end],
        ends.to_vec(),
        DecoderLimits::standard(),
    )
    .unwrap();
    assert!(!driver.facts.contains_key("good_rule"));
    assert!(!driver
        .notions
        .rules
        .iter()
        .any(|rule| rule.theorem_name == "good_rule"));
    // Move the old consumer before the rule it needs.
    let consumer = declaration_ranges(&blocks).nth(3).unwrap();
    let (mut fresh, _) = worker(8, &[]);
    fresh.check_blocks(&blocks[..2], false).unwrap();
    let expected = fresh
        .check_blocks(&blocks[consumer.clone()], false)
        .unwrap_err();
    assert_eq!(driver.check_blocks(&blocks[consumer], false), Err(expected));
}

#[test]
fn an_implicit_proof_commits_before_its_successors_label_is_checked() {
    let blocks = parse(
        &mut Lexicon::builtins(),
        r"
        \begin{theorem}\label{prior} For all $x$ we have $x=x$. \end{theorem}
        \begin{theorem}\label{prior} For all $x$ we have $x=x$. \end{theorem}",
    );
    let (mut driver, names) = worker(7, &[]);
    let mut journal = DeclarationJournal::new(7, &[]).unwrap();
    let (result, archive) = proof_archive::with_owned_archive(names, None, || {
        driver.check_blocks_journaled(&blocks, false, Some(&mut journal))
    });
    assert!(matches!(
        result,
        Err(crate::CheckingError::ConflictingFactAlias { .. })
    ));
    assert_eq!(journal.ends().len(), 1);
    let end = journal.ends()[0];
    let mut generated = archive.unwrap().bytes;
    let mut search = driver.take_proof_results().bytes.unwrap();
    assert!(end.proofs.truncate(&mut search, &mut generated));
    assert!(driver.finish_module().is_err());
    let (mut clean, _) = worker(9, &[]);
    DeclarationJournal::restore(
        &mut clean,
        &[],
        journal.bytes().unwrap(),
        vec![end],
        DecoderLimits::standard(),
    )
    .unwrap();
    assert!(clean.facts.contains_key("prior"));
}

#[test]
fn structure_and_constructor_laws_survive_continuation_and_republication() {
    all_boundaries(
        r"
        \begin{struct}\label{box}
          A prefixbox $B$ is a record equipped with
          \begin{enumerate}\item a set $\prefixvalue[B]$;\end{enumerate}.
        \end{struct}
        \begin{construction}\label{make_box}
          Let $x$ be a set.
          The prefixbox $\makebox{x} = \structure{\prefixvalue = x}$.
        \end{construction}
        \begin{proof} Follows. \end{proof}",
    );
}

#[test]
fn datatype_resources_survive_continuation_and_republication() {
    all_boundaries(
        r"
        \begin{datatype}\label{unit_type}
          Define $\prefixunit$ inductively as follows.
          \begin{enumerate}\item[Zero] $\prefixzero \in \prefixunit$.\end{enumerate}
        \end{datatype}
        \begin{theorem}\label{same_unit} $\prefixzero=\prefixzero$. \end{theorem}",
    );
}

#[test]
fn corrupt_late_delta_does_not_commit_earlier_rows_to_the_live_driver() {
    let blocks = parse(&mut Lexicon::builtins(), MIXED);
    let saved = record(&blocks, &[]);
    let bytes = saved.journal.bytes().unwrap();
    let ends = saved.journal.ends();
    let (mut driver, _) = worker(5, &[]);
    let untouched = driver.clone();
    let mut reject = |bytes: &[u8], ends: &[DeclarationEnd]| {
        assert!(DeclarationJournal::restore(
            &mut driver,
            &[],
            bytes,
            ends.to_vec(),
            DecoderLimits::standard()
        )
        .is_err());
        same_state(&driver, &untouched);
    };
    reject(&bytes[..bytes.len() - 1], ends);
    reject(bytes, &ends[..ends.len() - 1]);
    let mut misplaced = ends.to_vec();
    misplaced[1].state_end += 1;
    reject(bytes, &misplaced);
    let mut damaged = bytes.to_vec();
    damaged[ends[ends.len() - 2].state_end] = 255;
    reject(&damaged, ends);
    // A full check after a failed admission must not see duplicate labels.
    driver.check_blocks(&blocks, false).unwrap();
    driver
        .finish_module()
        .unwrap()
        .encode_verified_exports(&[])
        .unwrap();
}

#[test]
fn restored_rows_rebind_to_the_live_dependency_and_cannot_expose_a_later_rule() {
    let mut lexicon = Lexicon::builtins();
    let base = parse(
        &mut lexicon,
        r"
        \begin{definition}\label{anchor_def} $\anchor = \emptyset$. \end{definition}",
    );
    let (mut dependency, _) = worker(2, &[]);
    dependency.check_blocks(&base, false).unwrap();
    let old = dependency.finish_module().unwrap();
    let local = parse(
        &mut lexicon,
        r"
        \begin{definition}\label{copy_def} $\copyanchor = \anchor$. \end{definition}
        \begin{theorem}\label{future} $\copyanchor=\anchor$. \end{theorem}
        \begin{proof} Follows by \obv{copy_def}. \end{proof}",
    );
    let saved = record(&local, &[&old]);
    let end = saved.journal.ends()[0];
    let bytes = &saved.journal.bytes().unwrap()[..end.state_end];
    let live = ModuleArtifact::restore_verified_exports(
        &old.encode_verified_exports(&[]).unwrap(),
        91,
        &[],
        DecoderLimits::standard(),
    )
    .unwrap();
    let (mut driver, names) = worker(3, &[&live]);
    let mut journal = DeclarationJournal::restore(
        &mut driver,
        &[&live],
        bytes,
        vec![end],
        DecoderLimits::standard(),
    )
    .unwrap();
    let (mut fresh, _) = worker(3, &[&live]);
    fresh.check_blocks(&local[..1], false).unwrap();
    same_state(&driver, &fresh);
    assert!(!driver.facts.contains_key("future"));
    let illegal = parse(
        &mut lexicon,
        r"
        \begin{theorem}\label{too_early} $\copyanchor=\anchor$. \end{theorem}
        \begin{proof} Follows by \obv{future}. \end{proof}",
    );
    let mut changed = driver.clone();
    assert!(
        matches!(changed.check_blocks(&illegal, false), Err(crate::CheckingError::UnknownReference(label)) if label == "future")
    );
    assert!(changed.finish_module().is_err());
    let prefix = ProofPrefix::new(saved.search, saved.generated, &[end.proofs]).unwrap();
    let (result, archive) = proof_archive::with_owned_archive(names, None, || {
        driver.resume_proofs(prefix);
        driver.check_blocks_journaled(&local, false, Some(&mut journal))
    });
    result.unwrap();
    archive.unwrap();
    assert!(driver.facts.contains_key("future"));
    let module = driver.finish_module().unwrap();
    module.encode_verified_exports(&[&live]).unwrap();
    assert!(module.encode_verified_exports(&[&old]).is_err());
    let other_publication = ModuleArtifact::restore_verified_exports(
        &old.encode_verified_exports(&[]).unwrap(),
        91,
        &[],
        DecoderLimits::standard(),
    )
    .unwrap();
    assert!(module
        .encode_verified_exports(&[&other_publication])
        .is_err());
}

#[test]
fn unchecked_authority_stops_the_journal_even_if_a_later_claim_succeeds() {
    for escaped in [
        r"\begin{axiom}\label{unchecked} For all $x$ we have $x=x$. \end{axiom}",
        r"\begin{theorem}\label{unchecked} For all $x$ we have $x=x$. \end{theorem}
          \begin{proof} Omitted. \end{proof}",
        r"\begin{theorem}\label{unchecked} For all $x$ we have $x\in\emptyset$. \end{theorem}
          \begin{proof} Follows by \auto. \end{proof}",
    ] {
        let source = format!(
            r"
            \begin{{theorem}}\label{{clean}} For all $x$ we have $x=x$. \end{{theorem}}
            {escaped}
            \begin{{theorem}}\label{{later}} For all $x$ we have $x=x$. \end{{theorem}}"
        );
        let saved = record(&parse(&mut Lexicon::builtins(), &source), &[]);
        assert_eq!(saved.journal.attempted(), 3);
        assert_eq!(saved.journal.ends().len(), 1);
        let (mut driver, _) = worker(3, &[]);
        DeclarationJournal::restore(
            &mut driver,
            &[],
            saved.journal.bytes().unwrap(),
            saved.journal.ends().to_vec(),
            DecoderLimits::standard(),
        )
        .unwrap();
        assert!(driver.facts.contains_key("clean"));
        assert!(!driver.facts.contains_key("unchecked"));
        assert!(!driver.facts.contains_key("later"));
    }
}
