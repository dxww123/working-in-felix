use super::*;

fn prelude() -> Vec<Block> {
    let path = crate::test_support::library_root().join("prelude.tex");
    audit_tests::parse(&std::fs::read_to_string(path).unwrap())
}

#[test]
fn provisional_prelude_cannot_export_a_numeral_basis_even_after_drain() {
    let mut driver = ModuleDriver::new();
    driver.set_pipelined_atp(true);
    driver.set_internal_solver_config(felix_solver::SolverConfig::default());
    driver.check_blocks(&prelude(), true).unwrap();
    assert!(driver.has_pending_obligations());
    assert!(!driver.emitted_requests().is_empty());
    assert!(driver.final_prelude().is_none());
    assert!(driver.final_prelude_owner.is_none());
    assert!(!driver.builtin_structures_installed);
    assert!(driver.seal_final_prelude().is_err());
    let requests = driver.drain_emitted_requests();
    assert!(!requests.is_empty());
    assert!(driver.has_pending_obligations());
    assert!(matches!(
        driver.seal_final_prelude(),
        Err(CheckingError::FinalPrelude(
            FinalPreludeError::EscapeHatchInPrelude { .. }
        ))
    ));
    assert!(driver.clone().finish_module().is_err());
    assert!(driver.clone().finish_module_with_seed().is_err());
    assert!(driver.clone().finalize_leaf().is_err());
    assert!(driver.check_blocks(&[], false).is_err());
    assert!(driver.final_prelude().is_none());
}

#[test]
fn prelude_role_audit_rejects_pending_requests_even_with_clean_safety() {
    let (mut driver, _) = tests::boot_driver_with_prelude();
    let name = "universe_nested";
    let pending = crate::FactAuthority::source_proof(
        name,
        crate::AuthoritySafety::Clean,
        vec![crate::PreparedRequestId([1; 32])],
    );
    driver.authorities.insert(name.to_owned(), pending);
    let result = validate_final_prelude(
        &driver.foundation,
        &driver.closure,
        &driver.authorities,
        &driver.facts,
        &driver.definition_facts,
        &driver.abbreviation_facts,
    );
    assert!(
        matches!(result, Err(FinalPreludeError::EscapeHatchInPrelude { marker }) if marker == name)
    );
}

#[test]
fn prelude_fragments_seal_once_and_cannot_be_extended_after_publication() {
    let mut driver = ModuleDriver::new();
    let blocks = prelude();
    driver.check_blocks(&blocks[..6], true).unwrap();
    assert!(driver.final_prelude().is_none());
    assert!(matches!(
        driver.seal_final_prelude(),
        Err(CheckingError::FinalPrelude(
            FinalPreludeError::MissingSuccessorDefinition
        ))
    ));
    driver.check_blocks(&blocks[6..], true).unwrap();
    assert!(driver.final_prelude().is_some());
    assert!(driver.seal_final_prelude().is_ok());
    let artifact = driver.clone().finish_module().unwrap();
    let mut importer =
        ModuleDriver::from_imports(1, Arc::new(ModuleMask::from_ids(&[0, 1])), &[&artifact])
            .unwrap();
    assert!(matches!(
        importer.seal_final_prelude(),
        Err(CheckingError::FinalPrelude(
            FinalPreludeError::AlreadySealed
        ))
    ));
    assert_eq!(importer.final_prelude_owner, Some(0));
    let extra = audit_tests::parse(
        r"\begin{theorem}\label{extra_prelude}
        For all $x$ we have $x=x$.
        \end{theorem}\begin{proof} Follows. \end{proof}",
    );
    assert!(matches!(
        driver.check_blocks(&extra, true),
        Err(CheckingError::FinalPrelude(
            FinalPreludeError::AlreadySealed
        ))
    ));
    assert!(!driver.facts().contains_key("extra_prelude"));
    assert!(driver.finish_module().is_err());
}

#[test]
fn builtin_rows_from_independent_branches_survive_full_and_seeded_merges() {
    let mask = |ids: &[u32]| Arc::new(ModuleMask::from_ids(ids));
    let root = ModuleDriver::from_imports(1, mask(&[1]), &[])
        .unwrap()
        .finish_module()
        .unwrap();
    // Model two independent bundles contributing some overlapping builtin
    // index rows. Neither bundle alone represents all builtin resources.
    let branch = |owner, extra: &str| {
        let mut driver = ModuleDriver::from_imports(owner, mask(&[1, owner]), &[&root]).unwrap();
        driver.check_blocks(&[], false).unwrap();
        for name in ["shared", extra] {
            driver.current_module_lemmas.push((
                BUILTIN_MODULE_ID,
                name.into(),
                BTreeSet::new(),
                BTreeSet::new(),
            ));
        }
        driver.finish_module_with_seed().unwrap()
    };
    let (a, seed) = branch(2, "left");
    let (b, _) = branch(3, "right");
    let all = mask(&[1, 2, 3, 4]);
    let full = ModuleDriver::from_imports(4, all.clone(), &[&b, &root, &a, &root]).unwrap();
    let seeded = ModuleDriver::from_seed_and_deltas(4, all, Arc::new(seed), &[&b]).unwrap();
    for driver in [&full, &seeded] {
        for name in ["shared", "left", "right"] {
            assert_eq!(
                driver
                    .current_module_lemmas
                    .iter()
                    .filter(|(o, n, _, _)| *o == BUILTIN_MODULE_ID && n == name)
                    .count(),
                1,
                "{name}"
            );
        }
    }
    assert_eq!(full.current_module_lemmas, seeded.current_module_lemmas);
}
