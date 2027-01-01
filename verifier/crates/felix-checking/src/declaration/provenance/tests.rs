use super::*;
use crate::authority::{EscapeKind, EscapeKinds};
use crate::declaration::audit_tests::parse;

mod omissions;

fn check(driver: &mut ModuleDriver, tex: &str) {
    driver.check_blocks(&parse(tex), false).unwrap();
}

fn clean(driver: &ModuleDriver, name: &str) -> bool {
    driver.authorities().get(name).unwrap().safety.is_clean()
}

#[test]
fn typed_selection_distinguishes_an_identical_source_axiom_and_replays() {
    let mut driver = ModuleDriver::new();
    let fact = felix_core::logical_selection_witness(CoreType::Set).eliminate_void();
    let name = "selection_axiom";
    driver.insert_fact_alias(name.into(), fact.clone()).unwrap();
    driver.publish_authority(name.into(), FactAuthority::source_axiom(name));
    let mut imports = ProofImports::default();
    let source = imports.intern(driver.selected_fact(name, &fact));
    let selection = imports.selection(CoreType::Set).0;
    assert_eq!(selection, imports.selection(CoreType::Set).0);
    assert_ne!(source, selection);
    let anonymous = imports.intern_anonymous(&fact);
    assert_ne!(anonymous, selection);
    let wrong_ty = imports.selection(CoreType::Prop).0;
    let ctx = ProofContext::root(driver.foundation.clone(), driver.closure.global_typing());
    let wrong = felix_kernel::imported_proof(&ctx, wrong_ty, &fact);
    assert!(replay_checked_proof(&ctx, &imports, &wrong).is_err());
    for (slot, expected) in [
        (selection, EscapeKinds::EMPTY),
        (source, EscapeKinds::SOURCE_AXIOM),
        (anonymous, EscapeKinds::SOURCE_AXIOM),
    ] {
        driver.current_proof_requests = Some(SourceProofAudit::default());
        let proof = felix_kernel::imported_proof(&ctx, slot, &fact);
        replay_checked_proof(&ctx, &imports, &proof).unwrap();
        driver.note_used_imports_safety(&imports, proof.derivation());
        assert_eq!(
            driver.current_proof_requests.take().unwrap().escapes,
            expected
        );
    }
    imports.truncate(1);
    assert_eq!(imports.intern_anonymous(&fact), selection);
    assert_ne!(imports.selection(CoreType::Set).0, selection);
}

#[test]
fn same_statement_axiom_does_not_pollute_independent_proofs_in_either_order() {
    let ax = r"\begin{axiom}\label{unused} $\emptyset=\emptyset$. \end{axiom}";
    let a = r"\begin{theorem}\label{first} $\emptyset=\emptyset$. \end{theorem}";
    let b = r"\begin{theorem}\label{second} $\emptyset=\emptyset$. \end{theorem}";
    for input in [[ax, a, b], [a, ax, b], [a, b, ax]] {
        let mut driver = ModuleDriver::new();
        check(&mut driver, &input.join("\n"));
        assert!(clean(&driver, "first") && clean(&driver, "second"));
        assert!(!clean(&driver, "unused"));
        assert_eq!(driver.direct_escapes().len(), 1);
        assert_eq!(driver.direct_escapes()[0].0, EscapeKind::SourceAxiom);
        assert!(driver.has_visible_safety_escapes());
    }
}

#[test]
fn omitted_and_independent_proofs_keep_exact_safety_on_citation() {
    let omitted = r"
        \begin{theorem}\label{skipped} For all $x$ we have $x=x$. \end{theorem}
        \begin{proof} Omitted. \end{proof}";
    let proved = r"\begin{theorem}\label{proven} For all $x$ we have $x=x$. \end{theorem}";
    let citations = r"
        \begin{axiom}\label{unrelated} For all $x$ we have $x=x$. \end{axiom}
        \begin{theorem}\label{from_proven} For all $x$ we have $x=x$. \end{theorem}
        \begin{proof} Follows by \obv{proven}. \end{proof}
        \begin{theorem}\label{from_skipped} For all $x$ we have $x=x$. \end{theorem}
        \begin{proof} Follows by \obv{skipped}. \end{proof}";
    for declarations in [[omitted, proved], [proved, omitted]] {
        let mut driver = ModuleDriver::new();
        check(
            &mut driver,
            &[declarations[0], declarations[1], citations].join("\n"),
        );
        let goal = driver.facts.get("proven").unwrap();
        for (name, expected) in [
            ("proven", EscapeKinds::EMPTY),
            ("from_proven", EscapeKinds::EMPTY),
            ("skipped", EscapeKinds::OMITTED),
            ("from_skipped", EscapeKinds::OMITTED),
            ("unrelated", EscapeKinds::SOURCE_AXIOM),
        ] {
            assert_eq!(driver.facts.get(name), Some(goal));
            let authority = driver.authorities().get(name).unwrap();
            assert_eq!(authority.safety.escapes(), expected, "{name}");
            assert_eq!(
                matches!(
                    authority.authorization,
                    DirectAuthorization::OmittedAuthorization
                ),
                name == "skipped"
            );
        }
        assert_eq!(driver.local_direct_escapes().len(), 2);
    }
}

fn duplicates() -> ModuleDriver {
    let mut driver = ModuleDriver::new();
    driver.enter_module(1, &[1]).unwrap();
    check(
        &mut driver,
        r"
        \begin{theorem}\label{independent} For all $x$ we have $x=x$. \end{theorem}
        \begin{axiom}\label{axiomatic} For all $x$ we have $x=x$. \end{axiom}
    ",
    );
    driver
}

#[test]
fn cross_module_citations_select_the_actual_proof_through_artifact_and_seed() {
    let (source, seed) = duplicates().finish_module_with_seed().unwrap();
    let scope = Arc::new(ModuleMask::from_ids(&[1, 2]));
    for mut consumer in [
        ModuleDriver::from_imports(2, scope.clone(), &[&source]).unwrap(),
        ModuleDriver::from_seed_and_deltas(2, scope, Arc::new(seed), &[]).unwrap(),
    ] {
        consumer.set_internal_solver_config(felix_solver::SolverConfig::enabled_default());
        assert!(clean(&consumer, "independent"));
        assert!(!clean(&consumer, "axiomatic"));
        check(
            &mut consumer,
            r"
            \begin{theorem}\label{clean_auto} For all $x$ we have $x=x$. \end{theorem}
            \begin{proof} Follows by \auto{independent}. \end{proof}
            \begin{theorem}\label{uses_axiom} For all $x$ we have $x=x$. \end{theorem}
            \begin{proof} Follows by \auto{axiomatic}. \end{proof}
            \begin{theorem}\label{clean_obv} For all $x$ we have $x=x$. \end{theorem}
            \begin{proof} Follows by \obv{clean_auto}. \end{proof}
            \begin{theorem}\label{indirect_use} For all $x$ we have $x=x$. \end{theorem}
            \begin{proof} Follows by \obv{uses_axiom}. \end{proof}
        ",
        );
        assert!(clean(&consumer, "clean_auto") && clean(&consumer, "clean_obv"));
        assert!(!clean(&consumer, "uses_axiom") && !clean(&consumer, "indirect_use"));
        assert_eq!(consumer.direct_escapes().len(), 1);
        assert!(consumer.local_direct_escapes().is_empty());
        consumer.finish_module().unwrap();
    }
}

#[test]
fn used_slots_distinguish_equal_proofs_and_rollback_keeps_anonymous_imports_conservative() {
    let mut driver = duplicates();
    let fact = driver.facts.get("independent").unwrap().clone();
    let ctx = ProofContext::root(driver.foundation.clone(), driver.closure.global_typing());
    let mut imports = ProofImports::default();
    let clean_ix = imports.intern(driver.selected_fact("independent", &fact));
    let axiom_ix = imports.intern(driver.selected_fact("axiomatic", &fact));
    assert_ne!(clean_ix, axiom_ix);
    assert_eq!(
        imports.intern(driver.selected_fact("independent", &fact)),
        clean_ix
    );
    driver.current_proof_requests = Some(SourceProofAudit::default());
    let use_ix = |driver: &mut ModuleDriver, imports: &ProofImports, ix| {
        let proof = felix_kernel::imported_proof(&ctx, ix, &fact);
        replay_checked_proof(&ctx, imports, &proof).unwrap();
        driver.note_used_imports_safety(imports, proof.derivation());
        let audit = driver
            .current_proof_requests
            .replace(SourceProofAudit::default())
            .unwrap();
        audit.escapes
    };
    assert_eq!(use_ix(&mut driver, &imports, clean_ix), EscapeKinds::EMPTY);
    assert_eq!(
        use_ix(&mut driver, &imports, axiom_ix),
        EscapeKinds::SOURCE_AXIOM
    );
    // Trying a lazy definition or a formation rule must not alter the
    // earlier named citation, even before the unused suffix is rolled back.
    let saved = imports.len();
    let anonymous = imports.intern_anonymous(&fact);
    assert_eq!(anonymous, ImportIx(saved));
    assert_eq!(imports.intern_anonymous(&fact), anonymous);
    assert_eq!(use_ix(&mut driver, &imports, clean_ix), EscapeKinds::EMPTY);
    assert_eq!(
        use_ix(&mut driver, &imports, anonymous),
        EscapeKinds::SOURCE_AXIOM
    );
    imports.truncate(saved);
    assert_eq!(use_ix(&mut driver, &imports, clean_ix), EscapeKinds::EMPTY);
    imports.truncate(0);
    let anonymous = imports.intern_anonymous(&fact);
    assert_eq!(anonymous, clean_ix);
    assert_eq!(
        use_ix(&mut driver, &imports, anonymous),
        EscapeKinds::SOURCE_AXIOM
    );
}

#[test]
fn solver_and_certificate_replay_keep_the_current_premise_identity() {
    for (label, expected) in [
        ("independent", EscapeKinds::EMPTY),
        ("axiomatic", EscapeKinds::SOURCE_AXIOM),
    ] {
        let mut driver = duplicates();
        driver.set_internal_solver_config(felix_solver::SolverConfig::enabled_default());
        let ctx = ProofContext::root(driver.foundation.clone(), driver.closure.global_typing());
        let fact = driver.facts.get(label).unwrap().clone();
        let goal = ctx.scoped_term(fact.term()).unwrap();
        let premises = [solver::Premise::imported((label.into(), fact))];
        let mut cache = None;
        for attempt in [solver::Attempt::Search(label), solver::Attempt::CachedOnly] {
            let cached = cache.is_some();
            driver.configure_owned_proofs(Arc::default(), true, cache.take());
            driver.current_proof_requests = Some(SourceProofAudit::default());
            let mut imports = ProofImports::default();
            let (proof, _, used) = driver
                .try_discharge_with_internal_solver(
                    &ctx,
                    &goal,
                    &premises,
                    1,
                    imports.append_buffer(),
                    attempt,
                )
                .unwrap()
                .unwrap();
            assert_eq!(used.len(), 1);
            assert_eq!(used[0].slot, Some(ImportIx(0)));
            imports.bind_solver_slots(&used);
            driver.note_used_imports_safety(&imports, proof.derivation());
            let audit = driver.current_proof_requests.take().unwrap();
            assert_eq!(audit.escapes, expected);
            let result = driver.take_proof_results();
            assert_eq!(result.complete_hit, cached);
            assert_eq!(result.searches, usize::from(!cached));
            cache = Some(result.bytes.unwrap());
        }
    }
}

#[test]
fn replayed_kernel_construction_has_its_own_provenance_but_anonymous_input_is_conservative() {
    let mut driver = ModuleDriver::new();
    driver.enter_module(1, &[1]).unwrap();
    check(
        &mut driver,
        r"\begin{axiom}\label{prior} $\top$. \end{axiom}",
    );
    let ctx = ProofContext::root(driver.foundation.clone(), driver.closure.global_typing());
    let proof = felix_kernel::truth_introduction_proof(&ctx).unwrap();
    let descriptor = KernelConstructionDescriptor::CheckedDerivedConstruction;
    let fact = driver
        .commit_replayed_kernel_fact("kernel".into(), &[], &proof, descriptor)
        .unwrap();
    assert!(clean(&driver, "kernel"));
    assert_eq!(driver.facts.get("prior"), Some(&fact));
    let imported = felix_kernel::imported_proof(&ctx, ImportIx(0), &fact);
    driver
        .commit_replayed_kernel_fact("anonymous".into(), &[fact], &imported, descriptor)
        .unwrap();
    assert!(!clean(&driver, "anonymous"));
    assert!(!clean(&driver, "prior"));
    assert_eq!(driver.direct_escapes().len(), 1);
}

#[test]
fn anonymous_definition_cannot_take_a_named_or_solver_slot_during_search_or_replay() {
    use crate::proof_archive::{local, with_archive};
    let mut driver = ModuleDriver::new();
    check(
        &mut driver,
        r"
        \begin{definition}\label{defeq} $\slotconstant = \emptyset$. \end{definition}
        \begin{axiom}\label{same} $\slotconstant = \emptyset$. \end{axiom}
    ",
    );
    let fact = driver.facts.get("defeq").unwrap().clone();
    assert_eq!(driver.facts.get("same"), Some(&fact));
    assert!(clean(&driver, "defeq"));
    let ctx = ProofContext::root(driver.foundation.clone(), driver.closure.global_typing());
    let goal = ctx.scoped_term(fact.term()).unwrap();
    let views = driver.collect_canonical_definition_closure([fact.term()]);
    let names = Arc::new(crate::certificates::GlobalNames::new([(0, [7; 32])]).unwrap());
    let mut run = |origin: Option<SlotOrigin>, prior: Option<&[u8]>| {
        let mut imports = ProofImports::default();
        imports.push(fact.clone());
        let expected = usize::from(origin.is_some());
        if let Some(origin) = origin {
            imports.origins.push((ImportIx(0), origin));
        }
        let (report, archive) = with_archive(names.clone(), prior, || {
            local::run(
                local::Kind::Definition,
                ObviousRequest {
                    ctx: &ctx,
                    imports: &[],
                    definition_map: Some(&views.by_head),
                    definition_views: &[],
                    local_def_outer_positions: &[],
                    notions: None,
                    auto_imports: Some(&mut imports),
                    goal: &goal,
                    requirement: ProofRequirement::MustUseCanonicalDefinition,
                    budget: ObviousBudget::default(),
                    policy: SearchPolicy::production(),
                    max_depth: 8,
                },
                None,
            )
        });
        let proof = report.unwrap().result.unwrap();
        replay_checked_proof(&ctx, &imports, &proof).unwrap();
        let (used, _) = proof.derivation().used_imports_and_external_hypotheses();
        assert_eq!(used, BTreeSet::from([ImportIx(expected)]));
        assert_eq!(imports.len(), expected + 1);
        driver.current_proof_requests = Some(SourceProofAudit::default());
        driver.note_used_imports_safety(&imports, proof.derivation());
        assert_eq!(
            driver.current_proof_requests.take().unwrap().escapes,
            EscapeKinds::SOURCE_AXIOM
        );
        archive.unwrap()
    };
    let prefix = run(None, None);
    let named = || {
        Some(SlotOrigin::Declaration {
            owner: 0,
            marker: "defeq".into(),
        })
    };
    let fresh = run(named(), None);
    let repaired = run(named(), Some(&prefix.bytes));
    assert_eq!((repaired.obvious_hits, repaired.obvious_searches), (0, 1));
    assert_eq!(repaired.bytes, fresh.bytes);
    let hit = run(named(), Some(&fresh.bytes));
    assert!(hit.hit);
    assert_eq!((hit.obvious_hits, hit.obvious_searches), (1, 0));
    let solver = run(Some(SlotOrigin::AdmittedSolver), Some(&prefix.bytes));
    assert_eq!((solver.obvious_hits, solver.obvious_searches), (0, 1));
}

#[test]
fn anonymous_notion_rule_never_borrows_the_clean_theorem_slot() {
    let mut driver = ModuleDriver::new();
    check(
        &mut driver,
        r"
        \begin{definition}\label{base_p} Let $x$ be a set. $x$ is good iff $x=x$. \end{definition}
        \begin{theorem}\label{independent} Let $x$ be a set. Then $x$ is good. \end{theorem}
        \begin{proof} Follows by \obv{base_p}. \end{proof}
        \begin{axiom}\label{source} Let $x$ be a set. Then $x$ is good. \end{axiom}
        \begin{classification}\label{rule} Let $x$ be a set. Then $x$ is good. \end{classification}
        \begin{proof} Follows by \obv{source}. \end{proof}
        \begin{theorem}\label{consumer} Let $x$ be a set. Then $x$ is good. \end{theorem}
        \begin{proof}
            $x=x$ by \obv{independent}.
            Follows by notion.
        \end{proof}
    ",
    );
    let fact = driver.facts.get("independent").unwrap().clone();
    assert_eq!(driver.facts.get("rule"), Some(&fact));
    assert!(clean(&driver, "independent") && !clean(&driver, "rule"));
    assert!(!clean(&driver, "consumer"));
    let ctx = ProofContext::root(driver.foundation.clone(), driver.closure.global_typing());
    let goal = ctx.scoped_term(fact.term()).unwrap();
    let mut imports = ProofImports::default();
    imports.intern(driver.selected_fact("independent", &fact));
    let proof = prove_by_notion_auto_import(
        ctx.global_typing(),
        &driver.notions,
        &ctx,
        &mut imports,
        &goal,
        6,
    )
    .unwrap();
    replay_checked_proof(&ctx, &imports, &proof).unwrap();
    let (used, _) = proof.derivation().used_imports_and_external_hypotheses();
    assert_eq!(used, BTreeSet::from([ImportIx(1)]));
    driver.current_proof_requests = Some(SourceProofAudit::default());
    driver.note_used_imports_safety(&imports, proof.derivation());
    assert_eq!(
        driver.current_proof_requests.take().unwrap().escapes,
        EscapeKinds::SOURCE_AXIOM
    );
}

#[test]
fn missing_synthetic_alias_sources_cannot_suppress_the_anonymous_audit() {
    let mut driver = duplicates();
    let fact = driver.facts.get("independent").unwrap().clone();
    driver.current_proof_requests = Some(SourceProofAudit::default());
    driver.note_premise_used("\0__transparent_alias_111_222", &fact);
    assert_eq!(
        driver.current_proof_requests.unwrap().escapes,
        EscapeKinds::SOURCE_AXIOM
    );
}
