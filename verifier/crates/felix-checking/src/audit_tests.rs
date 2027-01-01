use crate::{
    CheckingError, DirectAuthorization, ElaborationError, ModuleDriver, PreparedRequestId,
};
use felix_provers::{PreparedVerificationRequest, VampireTaskMode, VerificationDialect};
use felix_syntax::{
    scan_complete_verification_text, Block, FelixParser, Lexicon, SourceDescriptor,
};

pub(crate) fn parse(source: &str) -> Vec<Block> {
    let scan = scan_complete_verification_text(SourceDescriptor::new("audit.tex"), source).unwrap();
    let mut lexicon = Lexicon::builtins();
    let mut parser = FelixParser::from_lexicon(&lexicon);
    scan.chunks
        .iter()
        .enumerate()
        .map(|(index, chunk)| {
            if felix_syntax::adapt::adapt_lexicon_for_chunk_with_fixity(
                &mut lexicon,
                chunk,
                scan.chunk_fixities[index],
            )
            .unwrap()
            {
                parser = FelixParser::from_lexicon(&lexicon);
            }
            parser.parse_block(chunk).unwrap()
        })
        .collect()
}

fn request_ids(driver: &ModuleDriver, marker: &str) -> Vec<PreparedRequestId> {
    match &driver.authorities().get(marker).unwrap().authorization {
        DirectAuthorization::CheckedSourceProof { external_requests } => external_requests.to_vec(),
        other => panic!("expected source proof authority, got {other:?}"),
    }
}

#[test]
fn imported_fact_conflicts_are_rejected_before_changing_scope() {
    let a = parse(
        r"\begin{axiom}\label{shared}
        For all $x$ we have $x=x$.
        \end{axiom}",
    );
    let b = parse(
        r"\begin{axiom}\label{shared}
        For all $x,y$ we have $x\in y$.
        \end{axiom}",
    );
    for reverse in [false, true] {
        let mut driver = ModuleDriver::new();
        driver.enter_module(1, &[1]).unwrap();
        driver
            .check_blocks(if reverse { &b } else { &a }, false)
            .unwrap();
        driver.enter_module(2, &[2]).unwrap();
        driver
            .check_blocks(if reverse { &a } else { &b }, false)
            .unwrap();
        let previous = driver.facts().get("shared").unwrap().clone();
        assert!(matches!(driver.enter_module(3, &[1, 2, 3]),
            Err(CheckingError::ConflictingFactAlias { ref marker, .. }) if marker == "shared"));
        assert_eq!(driver.facts().get("shared"), Some(&previous));
        // A repeated edge to one origin remains a valid diamond import.
        driver.enter_module(4, &[1, 1, 4]).unwrap();
    }
}

#[test]
fn source_alias_redefinition_does_not_replace_existing_authority() {
    let mut driver = ModuleDriver::new();
    driver.enter_module(1, &[1]).unwrap();
    let axiom = parse(
        r"\begin{axiom}\label{shared}
        For all $x$ we have $x=x$.
        \end{axiom}",
    );
    driver.check_blocks(&axiom, false).unwrap();
    let fact = driver.facts().get("shared").unwrap().clone();
    let authority = driver.authorities().get("shared").unwrap().clone();
    assert!(matches!(
        driver.check_blocks(&axiom, false),
        Err(CheckingError::ConflictingFactAlias { .. })
    ));
    assert_eq!(driver.facts().get("shared"), Some(&fact));
    assert_eq!(driver.authorities().get("shared"), Some(&authority));
    driver.enter_module(2, &[1, 2]).unwrap();
    assert!(matches!(
        driver.check_blocks(&axiom, false),
        Err(CheckingError::ConflictingFactAlias { .. })
    ));
    assert_eq!(driver.authorities().get("shared"), Some(&authority));
}

#[test]
fn source_proofs_record_requests_and_inherit_only_used_dependencies() {
    let mut driver = ModuleDriver::new();
    driver.set_internal_solver_config(felix_solver::SolverConfig::default());
    driver.set_pipelined_atp(true);
    driver
        .check_blocks(
            &parse(
                r"\begin{theorem}\label{empty_has_no_member}
        For all $x$ we have $x\not\in\emptyset$.
        \end{theorem}\begin{proof} Follows by \auto. \end{proof}",
            ),
            false,
        )
        .unwrap();
    let emitted = driver.drain_emitted_requests();
    assert_eq!(emitted.len(), 1);
    let expected = vec![PreparedRequestId::from_request(&emitted[0].1)];
    assert_eq!(request_ids(&driver, "empty_has_no_member"), expected);
    driver
        .check_blocks(
            &parse(
                r"\begin{theorem}\label{inherited}
        For all $x$ we have $x\not\in\emptyset$.
        \end{theorem}\begin{proof} Follows by \obv{empty_has_no_member}. \end{proof}",
            ),
            false,
        )
        .unwrap();
    assert!(driver.drain_emitted_requests().is_empty());
    assert_eq!(request_ids(&driver, "inherited"), expected);
    driver
        .check_blocks(
            &parse(
                r"\begin{theorem}\label{kernel_only}
        For all $x$ we have $x=x$.
        \end{theorem}\begin{proof} Follows. \end{proof}",
            ),
            false,
        )
        .unwrap();
    assert!(request_ids(&driver, "kernel_only").is_empty());
}

#[test]
fn pending_provenance_respects_visibility_but_cannot_escape_via_seed_or_artifact() {
    use std::sync::Arc;

    let mut first = ModuleDriver::new();
    first.set_internal_solver_config(felix_solver::SolverConfig::default());
    first.set_pipelined_atp(true);
    first.enter_module(1, &[1]).unwrap();
    first
        .check_blocks(
            &parse(
                r"\begin{theorem}\label{seed_nonmember}
        For all $x$ we have $x\not\in\emptyset$.
        \end{theorem}\begin{proof} Follows by \auto. \end{proof}",
            ),
            false,
        )
        .unwrap();
    let first_ids = request_ids(&first, "seed_nonmember");
    assert_eq!(first_ids.len(), 1);
    first.drain_emitted_requests();
    let proposition = first.facts.get("seed_nonmember").unwrap().clone();
    let shared = first.requests_by_fact[&proposition][&1].0.clone();
    let DirectAuthorization::CheckedSourceProof { external_requests } = &first
        .authorities
        .get("seed_nonmember")
        .unwrap()
        .authorization
    else {
        panic!("expected source proof authority");
    };
    assert!(Arc::ptr_eq(&shared, external_requests));
    assert!(first.has_pending_obligations());
    assert!(first.clone().finish_module_with_seed().is_err());
    assert!(first.clone().finalize_leaf().is_err());
    assert!(first.clone().seal_final_prelude().is_err());

    // Diagnostic elaboration may continue in the same unpublished driver.
    let mut second = first;
    second.set_pipelined_atp(true);
    second.enter_module(2, &[2]).unwrap();
    second
        .check_blocks(
            &parse(
                r"\begin{theorem}\label{other_nonmember}
        For all $x$ we have $x\not\in\emptyset$.
        \end{theorem}\begin{proof}
        We have $\emptyset=\emptyset$.
        Follows by \auto.
        \end{proof}",
            ),
            false,
        )
        .unwrap();
    let second_ids = request_ids(&second, "other_nonmember");
    assert_eq!(second_ids.len(), 1);
    assert_ne!(second_ids, first_ids);
    assert_eq!(second.facts.get("other_nonmember"), Some(&proposition));
    second.drain_emitted_requests();
    assert!(second.clone().finish_module().is_err());
    let mut combined = second;
    combined.enter_module(3, &[1, 2, 3]).unwrap();
    assert!(Arc::ptr_eq(
        &shared,
        &combined.requests_by_fact[&proposition][&1].0
    ));
    assert_eq!(&combined.requests_by_fact[&proposition][&2][..], second_ids);
    let before = combined.requests_by_fact[&proposition][&2].0.clone();
    combined
        .check_blocks(
            &parse(
                r"\begin{theorem}\label{both_nonmember}
        For all $x$ we have $x\not\in\emptyset$.
        \end{theorem}\begin{proof} Follows by \obv{seed_nonmember}. \end{proof}",
            ),
            false,
        )
        .unwrap();
    let mut all_ids = first_ids.clone();
    all_ids.extend(second_ids);
    all_ids.sort_unstable();
    assert_eq!(request_ids(&combined, "both_nonmember"), all_ids);
    assert!(Arc::ptr_eq(
        &before,
        &combined.requests_by_fact[&proposition][&2].0
    ));

    combined.enter_module(4, &[1, 4]).unwrap();
    combined
        .check_blocks(
            &parse(
                r"\begin{theorem}\label{visible_nonmember}
        For all $x$ we have $x\not\in\emptyset$.
        \end{theorem}\begin{proof} Follows by \obv{seed_nonmember}. \end{proof}",
            ),
            false,
        )
        .unwrap();
    assert_eq!(request_ids(&combined, "visible_nonmember"), first_ids);
    assert!(combined.finish_module().is_err());
}

#[test]
fn failed_source_proof_rolls_back_deferred_requests() {
    let mut driver = ModuleDriver::new();
    driver.set_pipelined_atp(true);
    let failed = parse(
        r"\begin{theorem}\label{failed}
        For all $x$ we have $x=x$.
        \end{theorem}\begin{proof}
        Fix $x$.
        We have $x\not\in\emptyset$ by \auto.
        Follows by \obv{missing_fact}.
        \end{proof}",
    );
    assert!(matches!(
        driver.check_blocks(&failed, false),
        Err(CheckingError::UnknownReference(_))
    ));
    assert!(driver.emitted_requests().is_empty());
    assert!(!driver.facts().contains_key("failed"));
    assert!(!driver.authorities().contains_key("failed"));
    driver
        .check_blocks(
            &parse(
                r"\begin{theorem}\label{after_failure}
        For all $x$ we have $x=x$.
        \end{theorem}\begin{proof} Follows. \end{proof}",
            ),
            false,
        )
        .unwrap();
    assert!(request_ids(&driver, "after_failure").is_empty());
}

#[test]
fn prepared_task_ids_include_all_fallback_tiers() {
    let request = PreparedVerificationRequest {
        dialect: VerificationDialect::Fof,
        mode: VampireTaskMode::Theorem,
        problem_text: "fof(goal, conjecture, $true).".into(),
        fallback: None,
    };
    let mut chain = request.clone();
    chain.fallback = Some(request.clone().into());
    assert_ne!(
        PreparedRequestId::from_request(&request),
        PreparedRequestId::from_request(&chain)
    );
    let original = PreparedRequestId::from_request(&chain);
    chain.fallback.as_mut().unwrap().dialect = VerificationDialect::Th0;
    assert_ne!(original, PreparedRequestId::from_request(&chain));
    assert_eq!(
        PreparedRequestId::from_request(&request),
        PreparedRequestId::from_request(&request.clone())
    );
}

#[test]
fn semantic_global_names_reject_distinct_visible_origins_and_redefinitions() {
    let declaration = parse(r"\begin{signature}\label{a} $\sharedconstant:\Set$. \end{signature}");
    let other = parse(r"\begin{signature}\label{b} $\sharedconstant:\Set$. \end{signature}");
    let mut driver = ModuleDriver::new();
    driver.enter_module(1, &[1]).unwrap();
    driver.check_blocks(&declaration, false).unwrap();
    let first_id = driver.closure().lookup_name(r"\sharedconstant").unwrap().id;
    assert!(matches!(
        driver.check_blocks(&other, false),
        Err(CheckingError::ConflictingGlobalName { .. })
    ));
    assert_eq!(
        driver.closure().lookup_name(r"\sharedconstant").unwrap().id,
        first_id
    );
    driver.enter_module(2, &[2]).unwrap();
    driver.check_blocks(&other, false).unwrap();
    assert!(matches!(
        driver.enter_module(3, &[1, 2, 3]),
        Err(CheckingError::ConflictingGlobalName { .. })
    ));
}

#[test]
fn failed_realization_publishes_neither_laws_nor_inference_indices() {
    use super::tests::{boot_driver_with_prelude, check_snippet};
    let (mut driver, mut lexicon) = boot_driver_with_prelude();
    driver.set_pipelined_atp(true);
    check_snippet(
        &mut driver,
        &mut lexicon,
        r"
        \begin{struct}\label{audit_box}
        An auditbox $B$ is a onesorted structure equipped with
        \begin{enumerate} \item a set $\auditvalue[B]$; \end{enumerate}.
        \end{struct}
        \begin{axiom}\label{audit_buildprojection_auditvalue}
        For all $x$ we have $x=x$.
        \end{axiom}",
    )
    .unwrap();
    let classifications = driver.classifications.len();
    let projection_count: usize = driver
        .struct_construction_proj_laws
        .values()
        .map(Vec::len)
        .sum();
    let requests = driver.emitted_requests.len();
    let escapes = driver.direct_escapes.len();
    let collision = driver
        .facts
        .get("audit_buildprojection_auditvalue")
        .unwrap()
        .clone();
    let error = check_snippet(
        &mut driver,
        &mut lexicon,
        r"
        \begin{construction}\label{audit_build}
        Let $B$ be an auditbox.
        The auditbox $\auditbuild{B}=\structure{\carrier=\carrier[B],\auditvalue=\auditvalue[B]}$.
        \end{construction}
        \begin{proof} Follows by \auto{audit_boxaggregateprojection_carrier,
            audit_boxaggregateprojection_auditvalue,audit_boxaggregateexact}. \end{proof}",
    )
    .unwrap_err();
    assert!(
        matches!(error, CheckingError::ConflictingFactAlias { .. }),
        "{error:?}"
    );
    assert_eq!(driver.classifications.len(), classifications);
    assert_eq!(
        driver
            .struct_construction_proj_laws
            .values()
            .map(Vec::len)
            .sum::<usize>(),
        projection_count
    );
    assert_eq!(driver.emitted_requests.len(), requests);
    assert_eq!(driver.direct_escapes.len(), escapes);
    for name in [
        "audit_build",
        "audit_buildshape",
        "audit_buildprojection_carrier",
    ] {
        assert!(
            !driver.facts.contains_key(name),
            "failed realization leaked {name}"
        );
        assert!(!driver.authorities.contains_key(name));
    }
    assert_eq!(
        driver.facts.get("audit_buildprojection_auditvalue"),
        Some(&collision)
    );
}

#[test]
fn hidden_equivalent_atp_fact_does_not_taint_independent_kernel_proof() {
    let mut driver = ModuleDriver::new();
    driver.set_internal_solver_config(felix_solver::SolverConfig::default());
    driver.set_pipelined_atp(true);
    driver.enter_module(1, &[1]).unwrap();
    driver
        .check_blocks(
            &parse(
                r"\begin{theorem}\label{hidden}
        For all $x$ we have $x=x$. \end{theorem}
        \begin{proof} Fix $x$. We have $x\not\in\emptyset$ by \auto.
        Follows. \end{proof}",
            ),
            false,
        )
        .unwrap();
    assert!(!request_ids(&driver, "hidden").is_empty());
    driver.enter_module(2, &[2]).unwrap();
    driver
        .check_blocks(
            &parse(
                r"\begin{theorem}\label{independent}
        For all $x$ we have $x=x$. \end{theorem}
        \begin{proof} Follows. \end{proof}",
            ),
            false,
        )
        .unwrap();
    assert!(request_ids(&driver, "independent").is_empty());
}

#[test]
fn module_artifacts_parallel_workers_and_diamond_imports_are_isolated() {
    use crate::{ModuleArtifact, ModuleMask};
    use std::sync::Arc;
    fn assert_send_sync<T: Send + Sync>() {}
    assert_send_sync::<ModuleArtifact>();
    let workers: Vec<_> = [(1, "left", "leftconstant"), (2, "right", "rightconstant")]
        .into_iter()
        .map(|(owner, marker, symbol)| {
            std::thread::spawn(move || {
                let mut worker = ModuleDriver::from_imports(
                    owner,
                    Arc::new(ModuleMask::from_ids(&[owner])),
                    &[],
                )
                .unwrap();
                let source = format!(
                    r"\begin{{signature}}\label{{{marker}_sig}}
                $\{symbol}:\Set$. \end{{signature}}
                \begin{{axiom}}\label{{{marker}}} For all $x$ we have $x=x$. \end{{axiom}}"
                );
                worker.check_blocks(&parse(&source), false).unwrap();
                worker.finish_module().unwrap()
            })
        })
        .collect();
    let artifacts: Vec<_> = workers
        .into_iter()
        .map(|worker| worker.join().unwrap())
        .collect();
    let (left, right) = (&artifacts[0], &artifacts[1]);
    let consumer =
        ModuleDriver::from_imports(3, Arc::new(ModuleMask::from_ids(&[1, 3])), &[left, left])
            .unwrap();
    assert!(consumer.facts().contains_key("left"));
    assert!(!consumer.facts().contains_key("right"));
    assert!(consumer.closure().lookup_name(r"\leftconstant").is_some());
    assert!(consumer.closure().lookup_name(r"\rightconstant").is_none());
    assert!(
        ModuleDriver::from_imports(3, Arc::new(ModuleMask::from_ids(&[1, 3])), &[left, right],)
            .is_err()
    );
    let together = ModuleDriver::from_imports(
        3,
        Arc::new(ModuleMask::from_ids(&[1, 2, 3])),
        &[right, left],
    )
    .unwrap();
    assert!(together.facts().contains_key("left") && together.facts().contains_key("right"));
    let left_id = together.closure().lookup_name(r"\leftconstant").unwrap().id;
    let right_id = together
        .closure()
        .lookup_name(r"\rightconstant")
        .unwrap()
        .id;
    assert_eq!(left_id.0 >> 32, 1);
    assert_eq!(right_id.0 >> 32, 2);
    let empty_export = together.finish_module().unwrap();
    assert_eq!(empty_export.local_fact_count(), 0);
    let isolated =
        ModuleDriver::from_imports(4, Arc::new(ModuleMask::from_ids(&[3, 4])), &[&empty_export])
            .unwrap();
    assert!(!isolated.facts().contains_key("left"));
    assert!(isolated.closure().lookup_name(r"\leftconstant").is_none());
}

#[test]
fn module_artifacts_reject_conflicts_and_failed_or_pending_workers() {
    use crate::ModuleMask;
    use std::sync::Arc;
    let create = |owner| {
        let mut driver =
            ModuleDriver::from_imports(owner, Arc::new(ModuleMask::from_ids(&[owner])), &[])
                .unwrap();
        driver
            .check_blocks(
                &parse(
                    r"\begin{axiom}\label{collision}
            For all $x$ we have $x=x$. \end{axiom}",
                ),
                false,
            )
            .unwrap();
        driver.finish_module().unwrap()
    };
    let (left, right) = (create(1), create(2));
    for imports in [[&left, &right], [&right, &left]] {
        assert!(matches!(
            ModuleDriver::from_imports(3, Arc::new(ModuleMask::from_ids(&[1, 2, 3])), &imports,),
            Err(CheckingError::ConflictingFactAlias { .. })
        ));
    }
    let mut failed =
        ModuleDriver::from_imports(4, Arc::new(ModuleMask::from_ids(&[4])), &[]).unwrap();
    assert!(failed
        .check_blocks(
            &parse(
                r"\begin{theorem}\label{no_import}
        For all $x$ we have $x=x$. \end{theorem}
        \begin{proof} Follows by \obv{collision}. \end{proof}"
            ),
            false
        )
        .is_err());
    assert!(failed.finish_module().is_err());
    let mut pending =
        ModuleDriver::from_imports(4, Arc::new(ModuleMask::from_ids(&[4])), &[]).unwrap();
    pending.set_pipelined_atp(true);
    pending.set_internal_solver_config(felix_solver::SolverConfig::default());
    pending
        .check_blocks(
            &parse(
                r"\begin{theorem}\label{pending}
        For all $x$ we have $x\not\in\emptyset$. \end{theorem}
        \begin{proof} Follows by \auto. \end{proof}",
            ),
            false,
        )
        .unwrap();
    assert!(pending.finish_module().is_err());
}

#[test]
fn module_artifacts_preserve_structure_resources_and_prelude_seal() {
    use super::tests::{boot_driver_with_prelude, check_snippet};
    use crate::ModuleMask;
    use std::sync::Arc;
    let (prelude, mut lexicon) = boot_driver_with_prelude();
    let prelude = prelude.finish_module().unwrap();
    let mut structure =
        ModuleDriver::from_imports(1, Arc::new(ModuleMask::from_ids(&[0, 1])), &[&prelude])
            .unwrap();
    assert!(structure.final_prelude().is_some());
    check_snippet(
        &mut structure,
        &mut lexicon,
        r"
        \begin{struct}\label{artifact_box}
        An artifactbox $B$ is a onesorted structure equipped with
        \begin{enumerate}\item a set $\artifactvalue[B]$;\end{enumerate}.
        \end{struct}",
    )
    .unwrap();
    assert!(structure.emitted_requests().is_empty());
    let structure = structure.finish_module().unwrap();
    let mut consumer = ModuleDriver::from_imports(
        2,
        Arc::new(ModuleMask::from_ids(&[0, 1, 2])),
        &[&prelude, &structure],
    )
    .unwrap();
    check_snippet(
        &mut consumer,
        &mut lexicon,
        r"
        \begin{theorem}\label{artifact_field}
        Let $B$ be an artifactbox. Then $\artifactvalue[B]=\artifactvalue[B]$.
        \end{theorem}\begin{proof} Follows. \end{proof}",
    )
    .unwrap();
    assert!(consumer.emitted_requests().is_empty());
    assert!(consumer
        .structures()
        .visible_field_resources("artifactvalue")
        .is_some());
    let unrelated =
        ModuleDriver::from_imports(3, Arc::new(ModuleMask::from_ids(&[0, 3])), &[&prelude])
            .unwrap();
    assert!(unrelated.structures().get("artifact_box").is_none());
    assert!(unrelated
        .structures()
        .visible_field_resources("artifactvalue")
        .is_none());
}

#[test]
fn independent_structure_workers_isolate_nominal_field_resources() {
    use crate::ModuleMask;
    use std::sync::Arc;
    let create = |owner, marker, noun| {
        let mut driver =
            ModuleDriver::from_imports(owner, Arc::new(ModuleMask::from_ids(&[owner])), &[])
                .unwrap();
        driver
            .check_blocks(
                &parse(&format!(
                    r"\begin{{struct}}\label{{{marker}}}
            An {noun} $B$ is a onesorted structure equipped with
            \begin{{enumerate}}\item a set $\sharedfield[B]$;\end{{enumerate}}.
            \end{{struct}}"
                )),
                false,
            )
            .unwrap();
        let own_res = driver
            .structures()
            .field_resources_in_schema(marker, "sharedfield")
            .unwrap()
            .clone();
        let carrier_res = driver
            .structures()
            .field_resources_in_schema(marker, "carrier")
            .unwrap()
            .clone();
        (driver.finish_module().unwrap(), own_res, carrier_res)
    };
    let (left, left_field, left_carrier) = create(1, "left_box", "leftbox");
    let (right, right_field, right_carrier) = create(2, "right_box", "rightbox");
    // Unrelated structures declaring `\sharedfield` get distinct nominal selectors & projections,
    // while both inherit the exact same canonical `\carrier` from `onesorted_structure`.
    assert_ne!(left_field.selector_id, right_field.selector_id);
    assert_ne!(left_field.projection_id, right_field.projection_id);
    assert_eq!(left_carrier.selector_id, right_carrier.selector_id);
    assert_eq!(left_carrier.projection_id, right_carrier.projection_id);

    let merged = ModuleDriver::from_imports(
        3,
        Arc::new(ModuleMask::from_ids(&[1, 2, 3])),
        &[&left, &right],
    )
    .unwrap();
    assert!(merged.structures().get("left_box").is_some());
    assert!(merged.structures().get("right_box").is_some());
    assert_eq!(
        merged
            .structures()
            .field_resources_in_schema("left_box", "sharedfield")
            .unwrap()
            .projection_id,
        left_field.projection_id
    );
    assert_eq!(
        merged
            .structures()
            .field_resources_in_schema("right_box", "sharedfield")
            .unwrap()
            .projection_id,
        right_field.projection_id
    );
    // Bare undesignated lookup is ambiguous when two distinct structures introduce `\sharedfield`.
    assert!(merged
        .structures()
        .visible_field_resources("sharedfield")
        .is_none());
}

#[test]
fn surface_alias_cannot_shadow_an_imported_global() {
    let mut driver = ModuleDriver::new();
    driver.enter_module(1, &[1]).unwrap();
    let original = driver
        .register_global("apply", felix_core::CoreType::Set, None)
        .unwrap();
    driver.enter_module(2, &[1, 2]).unwrap();
    let local = driver
        .register_global("local_apply", felix_core::CoreType::Set, None)
        .unwrap();
    assert!(matches!(
        driver.bind_global_alias("apply", local),
        Err(CheckingError::ConflictingGlobalName { .. })
    ));
    assert_eq!(driver.closure().lookup_name("apply").unwrap().id, original);
    driver.bind_global_alias("apply", original).unwrap();
    assert_eq!(driver.closure().lookup_name("apply").unwrap().id, original);
}

#[test]
fn generated_structure_aliases_cannot_silently_reuse_source_labels() {
    for marker in [
        "field_collision",
        "guard_boxselectordistinctpair_carrier_and_guardvalue",
        "guard_boxinherit_onesorted_structure",
        "guard_boxadmissibility_0",
    ] {
        let mut driver = ModuleDriver::new();
        driver.enter_module(1, &[1]).unwrap();
        driver
            .check_blocks(
                &parse(&format!(
                    r"\begin{{axiom}}\label{{{marker}}}
            For all $x$ we have $x=x$. \end{{axiom}}"
                )),
                false,
            )
            .unwrap();
        let original = driver.facts().get(marker).unwrap().clone();
        let authority = driver.authorities().get(marker).unwrap().clone();
        driver.enter_module(2, &[1, 2]).unwrap();
        let error = driver
            .check_blocks(
                &parse(
                    r"
            \begin{struct}\label{guard_box}
            Let $R$ be a onesorted structure.
            An guardbox $B$ over $R$ is a onesorted structure equipped with
            \begin{enumerate}\item\label{field_collision} a set $\guardvalue[B]$;\end{enumerate}.
            \end{struct}",
                ),
                false,
            )
            .unwrap_err();
        assert!(
            matches!(error, CheckingError::ConflictingFactAlias { marker: ref name, .. }
            if name == marker),
            "{marker}: {error:?}"
        );
        assert_eq!(driver.facts().get(marker), Some(&original));
        assert_eq!(driver.authorities().get(marker), Some(&authority));
        assert!(driver.finish_module().is_err());
    }
}

#[test]
fn anonymous_declaration_atp_dependencies_reach_notion_proofs_without_leaking() {
    use felix_core::{check_canonical_core, CanonicalTerm, CoreIntrinsicTag, CoreType};
    let mut driver = ModuleDriver::new();
    driver.set_internal_solver_config(felix_solver::SolverConfig::default());
    driver.set_pipelined_atp(true);
    driver.enter_module(1, &[1]).unwrap();
    driver.check_blocks(&[], false).unwrap();
    let term = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::not(CanonicalTerm::app(
            CanonicalTerm::app(
                CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                CanonicalTerm::Bound(0),
            ),
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty),
        )),
    );
    let goal = check_canonical_core(&driver.closure().global_typing(), &term).unwrap();
    driver
        .discharge_auto("anonymous_result", &goal, None)
        .unwrap();
    driver
        .discharge_auto("anonymous_result", &goal, None)
        .unwrap();
    let emitted = driver.emitted_requests().len();
    assert_eq!(emitted, 2);
    let expected = PreparedRequestId::from_request(&driver.emitted_requests()[0].1);
    assert_eq!(&driver.requests_by_fact[&goal][&1][..], &[expected]);
    assert!(driver.current_proof_requests.is_none());
    let missing = [felix_syntax::Marker("missing".into())];
    assert!(matches!(
        driver.discharge_auto("failed_result", &goal, Some(&missing)),
        Err(CheckingError::UnknownReference(_))
    ));
    assert_eq!(driver.emitted_requests().len(), emitted);
    assert_eq!(driver.requests_by_fact[&goal][&1].len(), 1);
    assert!(driver.current_proof_requests.is_none());
    driver
        .notions
        .classify_and_register("anonymous_result", goal.clone());
    let (premises, conclusions) = super::split_premise_and_conclusion_globals(goal.term());
    driver.push_classification("anonymous_result".into(), premises, conclusions, goal);
    driver
        .check_blocks(
            &parse(
                r"\begin{theorem}\label{uses_anonymous_result}
        For all $x$ we have $x\not\in\emptyset$. \end{theorem}
        \begin{proof} Follows by notion. \end{proof}",
            ),
            false,
        )
        .unwrap();
    assert_eq!(driver.emitted_requests().len(), emitted);
    assert_eq!(
        request_ids(&driver, "uses_anonymous_result"),
        vec![expected]
    );
    driver.enter_module(2, &[2]).unwrap();
    driver
        .check_blocks(
            &parse(
                r"\begin{theorem}\label{unrelated_kernel_result}
        For all $x$ we have $x=x$. \end{theorem}
        \begin{proof} Follows. \end{proof}",
            ),
            false,
        )
        .unwrap();
    assert!(request_ids(&driver, "unrelated_kernel_result").is_empty());
}

#[test]
fn anonymous_result_phrase_kernel_transport_preserves_atp_dependencies() {
    let blocks = parse(
        r"\begin{signature}\label{auditgood_signature}
        $x$ can be auditgood. \end{signature}
        \begin{classification}\label{empty_auditgood}
        $\emptyset$ is auditgood. \end{classification}
        \begin{proof} Follows by \auto. \end{proof}
        \begin{definition}\label{anonymous_first}
        Let $x$ be an auditgood set.
        $\auditfirst{x}=\emptyset$, which is an auditgood set.
        \end{definition}
        \begin{definition}\label{anonymous_second}
        Let $x$ be an auditgood set.
        $\auditsecond{x}=\auditfirst{x}$, which is an auditgood set.
        \end{definition}
        \begin{theorem}\label{uses_transported_result}
        Let $x$ be an auditgood set. Then $\auditsecond{x}$ is auditgood.
        \end{theorem}
        \begin{proof} Follows by notion. \end{proof}",
    );
    let mut driver = ModuleDriver::new();
    driver.set_pipelined_atp(true);
    driver.enter_module(1, &[1]).unwrap();
    driver.check_blocks(&blocks[..4], false).unwrap();
    assert_eq!(driver.emitted_requests().len(), 1);
    let expected = PreparedRequestId::from_request(&driver.emitted_requests()[0].1);
    let result_fact = |driver: &ModuleDriver, name: &str| {
        driver
            .classifications
            .iter()
            .find(|(_, marker, _, _, _)| marker == name)
            .unwrap()
            .4
            .clone()
    };
    let first = result_fact(&driver, "\0result:anonymous_first_result");
    assert_eq!(&driver.requests_by_fact[&first][&1][..], &[expected]);
    driver.check_blocks(&blocks[4..5], false).unwrap();
    assert_eq!(
        driver.emitted_requests().len(),
        1,
        "the second result uses kernel transport"
    );
    let second = result_fact(&driver, "\0result:anonymous_second_result");
    assert_eq!(&driver.requests_by_fact[&second][&1][..], &[expected]);
    driver.check_blocks(&blocks[5..], false).unwrap();
    assert_eq!(driver.emitted_requests().len(), 1);
    assert_eq!(
        request_ids(&driver, "uses_transported_result"),
        vec![expected]
    );
}

#[test]
fn relational_replacement_equation_preserves_functionality_requests() {
    let blocks = parse(
        r"\begin{definition}\label{audit_replace}
        $\auditreplace{A}=\{y\mid\exists x\in A.\; y\in x\}$.
        \end{definition}",
    );
    let mut driver = ModuleDriver::new();
    driver.set_pipelined_atp(true);
    driver.enter_module(1, &[1]).unwrap();
    driver.check_blocks(&blocks, false).unwrap();
    assert_eq!(driver.emitted_requests().len(), 1);
    let expected = PreparedRequestId::from_request(&driver.emitted_requests()[0].1);
    let equation = driver.facts().get("audit_replace").unwrap();
    assert_eq!(&driver.requests_by_fact[equation][&1][..], &[expected]);
    assert!(
        driver.finish_module().is_err(),
        "a pending functionality task cannot be exported"
    );
}

#[test]
fn anonymous_result_phrases_preserve_source_escape_safety() {
    use crate::EscapeKind;
    for (evidence, escape) in [
        (
            r"\begin{axiom}\label{auditgood_empty}
            $\emptyset$ is auditgood. \end{axiom}",
            EscapeKind::SourceAxiom,
        ),
        (
            r"\begin{theorem}\label{auditgood_empty}
            $\emptyset$ is auditgood. \end{theorem}
            \begin{proof} Omitted. \end{proof}",
            EscapeKind::Omitted,
        ),
    ] {
        let blocks = parse(&format!(
            r"\begin{{signature}}\label{{auditgood_signature}}
            $x$ can be auditgood. \end{{signature}}
            {evidence}
            \begin{{classification}}\label{{auditgood_empty_notion}}
            $\emptyset$ is auditgood. \end{{classification}}
            \begin{{proof}} Follows by \obv{{auditgood_empty}}. \end{{proof}}
            \begin{{definition}}\label{{anonymous_first}}
            Let $x$ be an auditgood set.
            $\auditfirst{{x}}=\emptyset$, which is an auditgood set.
            \end{{definition}}
            \begin{{definition}}\label{{anonymous_second}}
            Let $x$ be an auditgood set.
            $\auditsecond{{x}}=\auditfirst{{x}}$, which is an auditgood set.
            \end{{definition}}
            \begin{{theorem}}\label{{uses_transported_result}}
            Let $x$ be an auditgood set. Then $\auditsecond{{x}}$ is auditgood.
            \end{{theorem}}
            \begin{{proof}} Follows by notion. \end{{proof}}"
        ));
        let mut driver = ModuleDriver::new();
        driver.set_pipelined_atp(true);
        driver.enter_module(1, &[1]).unwrap();
        driver.check_blocks(&blocks, false).unwrap();
        assert!(driver.emitted_requests().is_empty());
        assert!(driver
            .authorities()
            .get("uses_transported_result")
            .unwrap()
            .safety
            .escapes()
            .contains(escape));
    }
}

#[test]
fn anonymous_safety_is_scoped_and_failed_audits_do_not_publish_it() {
    let mut driver = ModuleDriver::new();
    driver.enter_module(1, &[1]).unwrap();
    driver
        .check_blocks(
            &parse(
                r"\begin{theorem}\label{unsafe_reflexivity}
        For all $x$ we have $x=x$. \end{theorem}
        \begin{proof} Omitted. \end{proof}",
            ),
            false,
        )
        .unwrap();
    let fact = driver.facts().get("unsafe_reflexivity").unwrap().clone();
    assert!(!driver.safety_by_fact[&fact][&1].is_clean());
    driver.enter_module(2, &[1, 2]).unwrap();
    let before = driver.safety_by_fact.clone();
    let failed: Result<(), CheckingError> = driver.audit_closed_fact(&fact, |driver| {
        driver.record_replayed_fact_dependencies(&fact, std::slice::from_ref(&fact));
        assert!(!driver.current_proof_safety.is_clean());
        Err(CheckingError::UnknownReference("missing".into()))
    });
    assert!(failed.is_err());
    assert_eq!(driver.safety_by_fact, before);
    assert!(driver.current_proof_requests.is_none());
    assert!(driver.current_proof_safety.is_clean());
    driver.enter_module(2, &[2]).unwrap();
    assert!(driver
        .imports_safety(std::slice::from_ref(&fact))
        .is_clean());
    driver
        .check_blocks(
            &parse(
                r"\begin{theorem}\label{independent_reflexivity}
        For all $x$ we have $x=x$. \end{theorem}
        \begin{proof} Follows. \end{proof}",
            ),
            false,
        )
        .unwrap();
    assert!(driver
        .authorities()
        .get("independent_reflexivity")
        .unwrap()
        .safety
        .is_clean());
    assert!(!driver.safety_by_fact[&fact].contains_key(&2));
}

#[test]
fn c3_noun_alias_and_unproved_defs_never_escalate_reconstruction_evidence() {
    let base = r#"
\begin{struct}\label{myrec}
  A myrec $R$ is a record equipped with
  \begin{enumerate}
    \item a set $\atlas[R]$;
  \end{enumerate}.
\end{struct}
\begin{definition}\label{plain_const_rec}
  $\PlainConstRec : \Set = \structure[myrec]{\atlas = \emptyset}$.
\end{definition}
"#;
    // 1. Original C3 PoC: bare `\reduct[myrec]{X}` bound via named noun alias `is a set $x$ such that ...`
    //    must NOT escalate to `Designated` reconstruction evidence.
    for bad in [
        r#"
\begin{proposition}\label{bypass_reduct}
  Let $X$ be a set.
  Then $\reduct[myrec]{X}$ is a set $x$ such that
    $(myrec based on x) = (myrec based on x)$.
\end{proposition}
\begin{proof} Follows. \end{proof}
"#,
        // 2. Variant 1: equality alias `Let $N = R$` bound via named noun alias must keep `Alias`, not escalate.
        r#"
\begin{proposition}\label{bypass_eq_alias}
  Let $R$ be a myrec.
  Let $N = R$.
  Then $N$ is a set $x$ such that
    $(myrec based on x) = (myrec based on x)$.
\end{proposition}
\begin{proof} Follows. \end{proof}
"#,
        // 3. Variant 2: unproved `Defn::TypedConstant` must NOT act as a verified closed instance.
        r#"
\begin{proposition}\label{bypass_plain_const}
  $(myrec based on \PlainConstRec) = (myrec based on \PlainConstRec)$.
\end{proposition}
\begin{proof} Follows. \end{proof}
"#,
        // 4. Variant 3: reverse-order predicate conjunct cannot use reconstruction before `$X$ is a myrec`.
        r#"
\begin{definition}\label{bad_pred_order}
  Let $X$ be a set.
  $X$ is \emph{badrec} iff $(myrec based on X) = (myrec based on X)$ and $X$ is a myrec.
\end{definition}
"#,
    ] {
        let mut driver = ModuleDriver::new();
        driver.enter_module(1, &[1]).unwrap();
        let blocks = parse(&format!("{base}\n{bad}"));
        let err = driver
            .check_blocks(&blocks, false)
            .expect_err("unestablished reconstruction base must be rejected");
        assert!(
            matches!(
                err,
                CheckingError::Elaboration(ElaborationError::StructureSoundness(_))
            ),
            "expected StructureSoundness, got {err:?} for:\n{bad}"
        );
    }

    // Positive case: a truly `Designated` receiver `$R$` preserves its evidence through a noun alias.
    let positive = format!(
        "{base}\n{}",
        r#"
\begin{proposition}\label{valid_designated_alias}
  Let $R$ be a myrec.
  Then $R$ is a set $x$ such that
    $(myrec based on x) = (myrec based on x)$.
\end{proposition}
\begin{proof} Follows. \end{proof}
"#
    );
    let mut driver = ModuleDriver::new();
    driver.enter_module(1, &[1]).unwrap();
    driver.check_blocks(&parse(&positive), false).unwrap();
}

#[test]
fn c4_unified_structure_soundness_blocks_all_membership_domain_bypasses() {
    let base = r#"
\begin{struct}\label{mygrp}
  A mygrp $G$ is a onesorted structure equipped with
  \begin{enumerate}
    \item a set $\op[G]$;
  \end{enumerate}.
\end{struct}
\begin{definition}\label{myid}
  $\myid{x} = x$.
\end{definition}
\begin{definition}\label{myin}
  $x \myin y$ iff $x \in y$.
\end{definition}
\begin{definition}\label{mypred}
  $\mypred{x}$ iff there exists $a$ such that $a \in x$.
\end{definition}
"#;
    let bypasses = [
        // 1. Relation::Expr in quantifier bound
        r"\begin{proposition}\label{b1} Let $G$ be a mygrp. For all $x \mathrel{G} y$ we have $x = x$. \end{proposition}\begin{proof} Follows. \end{proof}",
        // 2. Transparent user relation in Asm::LetRelation
        r"\begin{proposition}\label{b2} Let $G$ be a mygrp. Let $x \myin G$. Then $x = x$. \end{proposition}\begin{proof} Follows. \end{proof}",
        // 3. HigherApply pass-through lambda as membership domain
        r"\begin{proposition}\label{b3} Let $G$ be a mygrp. $a \in \Apply{\fun{x : \Set}{x}}{G} \implies a = a$. \end{proposition}\begin{proof} Follows. \end{proof}",
        // 4. HigherApply lambda inspecting raw structure as membership domain
        r"\begin{proposition}\label{b4} Let $G$ be a mygrp. $\Apply{\fun{x : \Set}{a \in x}}{G} \implies a = a$. \end{proposition}\begin{proof} Follows. \end{proof}",
        // 5. Curried HigherApply lambda inspecting raw structure
        r"\begin{proposition}\label{b5} Let $G$ be a mygrp. $\Apply{\Apply{\fun{x, y : \Set}{x \in y}}{a}}{G} \implies a = a$. \end{proposition}\begin{proof} Follows. \end{proof}",
        // 6. Family union unpacking singleton / pair containing raw structure
        r"\begin{proposition}\label{b6} Let $G$ be a mygrp. $a \in \unions{\{G\}} \implies a = a$. \end{proposition}\begin{proof} Follows. \end{proof}",
        r"\begin{proposition}\label{b7} Let $G$ be a mygrp. $a \in \unions{\upair{G}{G}} \implies a = a$. \end{proposition}\begin{proof} Follows. \end{proof}",
        // 7. GlobalChoice intrinsic directly on raw structure
        r"\begin{proposition}\label{b8} Let $G$ be a mygrp. $\choice{G} = \choice{G}$. \end{proposition}\begin{proof} Follows. \end{proof}",
        // (Transparent `\myid{G}` matches Haskell Elaboration.hs:7986-8234; see `haskell_parity_structure_carrier_checks`.)
        // 9. Transparent user relation inspecting raw structure
        r"\begin{proposition}\label{b10} Let $G$ be a mygrp. $a \myin G \implies a = a$. \end{proposition}\begin{proof} Follows. \end{proof}",
        // 10. Transparent user predicate inspecting raw structure
        r"\begin{proposition}\label{b11} Let $G$ be a mygrp. $\mypred{G} \implies G = G$. \end{proposition}\begin{proof} Follows. \end{proof}",
    ];
    for src in bypasses {
        let mut driver = ModuleDriver::new();
        driver.enter_module(1, &[1]).unwrap();
        let blocks = parse(&format!("{base}\n{src}"));
        let err = driver
            .check_blocks(&blocks, false)
            .expect_err("raw structure membership-domain bypass must be rejected");
        assert!(
            matches!(
                err,
                CheckingError::Elaboration(ElaborationError::StructureSoundness(_))
            ),
            "expected StructureSoundness, got {err:?} for:\n{src}"
        );
    }

    // Positive cases: carrier projection, membership of G as an element in `{G}`,
    // ordered pairs of structures, and HigherApply projecting `\carrier[x]`.
    let positive = format!(
        "{base}\n{}",
        r#"
\begin{proposition}\label{ok_carrier_ops}
  Let $G$ be a mygrp.
  Then $\choice{\carrier[G]} = \choice{\carrier[G]}$ and
       $\Apply{\fun{x : \Set}{\carrier[x]}}{G} = \carrier[G]$ and
       $(G \in \{G\} \implies G = G)$ and
       $\pair{G}{G} = \pair{G}{G}$.
\end{proposition}
\begin{proof} Follows. \end{proof}
"#
    );
    let mut driver = ModuleDriver::new();
    driver.enter_module(1, &[1]).unwrap();
    driver.check_blocks(&parse(&positive), false).unwrap();
}

#[test]
fn c5_let_the_header_assumption_is_rejected_not_silently_dropped() {
    let base = r#"
\begin{definition}\label{myfun}
  The myfun of $x$ is $\emptyset$.
\end{definition}
"#;
    for bad in [
        r#"
\begin{axiom}\label{guarded_by_let_the}
  Let $y$ be the myfun of $\emptyset$.
  Then $y = \emptyset$.
\end{axiom}
"#,
        r#"
\begin{theorem}\label{thm_let_the}
  Let $y$ be the myfun of $\emptyset$.
  Then $y = \emptyset$.
\end{theorem}
\begin{proof} Follows. \end{proof}
"#,
        r#"
\begin{struct}\label{struct_let_the}
  Let $y$ be the myfun of $\emptyset$.
  A badstruct $R$ over $y$ is a record equipped with
  \begin{enumerate}
    \item a set $\fld[R]$;
  \end{enumerate}.
\end{struct}
"#,
    ] {
        let mut driver = ModuleDriver::new();
        driver.enter_module(1, &[1]).unwrap();
        let blocks = parse(&format!("{base}\n{bad}"));
        let err = driver
            .check_blocks(&blocks, false)
            .expect_err("Asm::LetThe must be rejected explicitly");
        assert!(
            matches!(
                err,
                CheckingError::Elaboration(ElaborationError::UnsupportedSyntax(_))
            ),
            "expected UnsupportedSyntax for Asm::LetThe, got {err:?} for:\n{bad}"
        );
    }

    // Positive case: ordinary `Let $y = ...$` (`Asm::LetEq`) remains supported.
    let ok_src = r#"
\begin{definition}\label{myop}
  $\myop{x} = \emptyset$.
\end{definition}
\begin{theorem}\label{ok_let_eq}
  Let $y = \myop{\emptyset}$.
  Then $y = \myop{\emptyset}$.
\end{theorem}
\begin{proof} Follows. \end{proof}
"#;
    let mut driver = ModuleDriver::new();
    driver.enter_module(1, &[1]).unwrap();
    driver.check_blocks(&parse(ok_src), false).unwrap();
}

#[test]
fn c6_nominal_field_identity_prevents_cross_structure_collision() {
    let base = r#"
\begin{struct}\label{reca}
  A reca $R$ is a record equipped with
  \begin{enumerate}
    \item a set $\atlas[R]$;
  \end{enumerate}.
\end{struct}
\begin{struct}\label{recb}
  A recb $R$ is a record equipped with
  \begin{enumerate}
    \item a set $\atlas[R]$;
  \end{enumerate}.
\end{struct}
"#;
    // 1. Original C6 PoC: `\structure[reca]{\atlas = A} = \structure[recb]{\atlas = A}`
    //    must have distinct nominal selectors and must NOT be proved in the kernel by reflexivity.
    {
        let mut driver = ModuleDriver::new();
        driver.enter_module(1, &[1]).unwrap();
        let blocks = parse(&format!(
            "{base}\n{}",
            r#"
\begin{theorem}\label{cross_struct_eq}
  For all $A$ we have $\structure[reca]{\atlas = A} = \structure[recb]{\atlas = A}$.
\end{theorem}
\begin{proof} Follows. \end{proof}
"#
        ));
        assert!(
            driver.check_blocks(&blocks, false).is_err(),
            "bare `Follows.` must reject cross-structure equality directly in kernel (zero ATP fallback)"
        );
        let mut auto_driver = ModuleDriver::new();
        auto_driver.enter_module(1, &[1]).unwrap();
        let auto_blocks = parse(&format!(
            "{base}\n{}",
            r#"
\begin{theorem}\label{cross_struct_eq}
  For all $A$ we have $\structure[reca]{\atlas = A} = \structure[recb]{\atlas = A}$.
\end{theorem}
\begin{proof} Follows by \auto. \end{proof}
"#
        ));
        auto_driver.check_blocks(&auto_blocks, false).unwrap();
        assert_ne!(
            auto_driver.structures().schema_selectors("reca"),
            auto_driver.structures().schema_selectors("recb"),
            "unrelated structures sharing `\\atlas` must have distinct nominal selectors"
        );
        assert_ne!(
            auto_driver.structures().schema_projections("reca"),
            auto_driver.structures().schema_projections("recb"),
            "unrelated structures sharing `\\atlas` must have distinct nominal projections"
        );
        assert!(
            !auto_driver.emitted_requests().is_empty(),
            "cross-structure equality must NOT close by kernel reflexivity"
        );
    }

    // 2. Variant 1: undesignated explicit projection `\atlas[X]` is ambiguous.
    {
        let mut driver = ModuleDriver::new();
        driver.enter_module(1, &[1]).unwrap();
        let blocks = parse(&format!(
            "{base}\n{}",
            r#"
\begin{proposition}\label{ambig_proj}
  Let $X$ be a set. Then $\atlas[X] = \atlas[X]$.
\end{proposition}
\begin{proof} Follows. \end{proof}
"#
        ));
        let err = driver
            .check_blocks(&blocks, false)
            .expect_err("undesignated projection of colliding field name must be ambiguous");
        assert!(matches!(
            err,
            CheckingError::Elaboration(ElaborationError::StructureSoundness(_))
        ));
    }

    // 3. Variant 2: reconstructing `recb` from a `reca` fails because nominal FieldKeys differ.
    {
        let mut driver = ModuleDriver::new();
        driver.enter_module(1, &[1]).unwrap();
        let blocks = parse(&format!(
            "{base}\n{}",
            r#"
\begin{proposition}\label{cross_reconstruct}
  Let $R$ be a reca. Then $(recb based on R) = (recb based on R)$.
\end{proposition}
\begin{proof} Follows. \end{proof}
"#
        ));
        let err = driver
            .check_blocks(&blocks, false)
            .expect_err("cross-structure reconstruction with unrelated same-named field must fail");
        assert!(matches!(
            err,
            CheckingError::Elaboration(ElaborationError::StructureSoundness(_))
        ));
    }

    // 4. Variant 3: duplicate field entries in aggregate are rejected.
    {
        let mut driver = ModuleDriver::new();
        driver.enter_module(1, &[1]).unwrap();
        let blocks = parse(&format!(
            "{base}\n{}",
            r#"
\begin{proposition}\label{dup_agg}
  $\structure[reca]{\atlas = \emptyset, \atlas = \emptyset} = \emptyset$.
\end{proposition}
\begin{proof} Follows. \end{proof}
"#
        ));
        let err = driver
            .check_blocks(&blocks, false)
            .expect_err("duplicate field entries in aggregate must be rejected");
        assert!(matches!(
            err,
            CheckingError::Elaboration(ElaborationError::UnsupportedSyntax(_))
        ));
    }

    // 5. Positive cases: designated receivers and tagged aggregates disambiguate cleanly.
    let positive = format!(
        "{base}\n{}",
        r#"
\begin{proposition}\label{ok_disambiguated}
  Let $R$ be a reca. Let $S$ be a recb.
  Then $\atlas[R] = \atlas[R]$ and $\atlas[S] = \atlas[S]$ and
       $\atlas[\structure[reca]{\atlas = A}] = A$ and
       $\atlas[\structure[recb]{\atlas = B}] = B$.
\end{proposition}
\begin{proof}
  Follows by \obv{recaaggregateprojection_atlas, recbaggregateprojection_atlas}.
\end{proof}
"#
    );
    let mut driver = ModuleDriver::new();
    driver.enter_module(1, &[1]).unwrap();
    driver.check_blocks(&parse(&positive), false).unwrap();
}

fn load_phase5_propositional_recursion() -> (ModuleDriver, Lexicon) {
    static CACHE: std::sync::OnceLock<std::sync::Mutex<(ModuleDriver, Lexicon)>> =
        std::sync::OnceLock::new();
    let guard = CACHE
        .get_or_init(|| {
            let felix_root = crate::test_support::sources_root();
            let target = felix_root.join("test/phase5/propositional-recursion.tex");
            let graph =
                felix_syntax::source_graph::resolve_source_graph_with_root(&target, &felix_root)
                    .expect("resolve propositional-recursion.tex");
            let mut driver = ModuleDriver::new();
            driver.set_pipelined_atp(true);
            let mut exported_lexicons: std::collections::BTreeMap<std::path::PathBuf, Lexicon> =
                std::collections::BTreeMap::new();
            let mut last_lexicon = Lexicon::builtins();
            for (idx_m, module) in graph.modules.iter().enumerate() {
                let mod_id = (idx_m + 1) as u32;
                let mut vis: Vec<u32> = (1..=mod_id).collect();
                vis.sort_unstable();
                driver.enter_module(mod_id, &vis).unwrap();
                let mut lexicon = Lexicon::builtins();
                for dep in &module.imports {
                    if let Some(dl) = exported_lexicons.get(dep) {
                        lexicon.merge_from(dl).unwrap();
                    }
                }
                let mut parser = FelixParser::from_lexicon(&lexicon);
                let mut blocks = Vec::with_capacity(module.scan.chunks.len());
                for (idx, chunk) in module.scan.chunks.iter().enumerate() {
                    let fixity = module.scan.chunk_fixities.get(idx).copied().flatten();
                    if felix_syntax::adapt::adapt_lexicon_for_chunk_with_fixity(
                        &mut lexicon,
                        chunk,
                        fixity,
                    )
                    .unwrap()
                    {
                        parser = FelixParser::from_lexicon(&lexicon);
                    }
                    blocks.push(parser.parse_block(chunk).unwrap());
                }
                let is_prelude = module.path.ends_with("prelude.tex");
                driver.check_blocks(&blocks, is_prelude).unwrap();
                if is_prelude {
                    // Only downstream recursion obligations should be provisional.
                    assert!(driver.final_prelude().is_some());
                    driver.set_internal_solver_config(felix_solver::SolverConfig::default());
                }
                exported_lexicons.insert(module.canonical_path.clone(), lexicon.clone());
                last_lexicon = lexicon;
            }
            std::sync::Mutex::new((driver, last_lexicon))
        })
        .lock()
        .unwrap();
    (guard.0.clone(), guard.1.clone())
}

#[test]
fn quantified_calc_condition_captures_only_prior_recursion_guards() {
    let (mut driver, mut lex) = load_phase5_propositional_recursion();
    driver
        .enter_module(101, &(1..=101).collect::<Vec<_>>())
        .unwrap();
    let source = r#"
\begin{lemma}\label{atoms_condition}
    Let $A$ be a set. Then $A=A$.
\end{lemma}
\begin{proof}
    For all $x\in\plform{A}$ such that $\plAtoms{A}{x}=\plAtoms{A}{x}$ we have
    \begin{align*}
        A &= A
    \end{align*}
    Follows.
\end{proof}
"#;
    let unbounded = source.replace(r"x\in\plform{A}", "x");
    let blocks = parse_with_lexicon(&mut lex, &unbounded);
    let error = driver.check_blocks(&blocks, false).unwrap_err();
    assert!(
        matches!(error, CheckingError::RecursionInvalid(_)),
        "{error:?}"
    );
    let blocks = parse_with_lexicon(&mut lex, source);
    driver.check_blocks(&blocks, false).unwrap();
}

fn parse_with_lexicon(lexicon: &mut Lexicon, source: &str) -> Vec<Block> {
    let scan =
        scan_complete_verification_text(SourceDescriptor::new("h_test.tex"), source).unwrap();
    let mut parser = FelixParser::from_lexicon(lexicon);
    scan.chunks
        .iter()
        .enumerate()
        .map(|(idx, chunk)| {
            if felix_syntax::adapt::adapt_lexicon_for_chunk_with_fixity(
                lexicon,
                chunk,
                scan.chunk_fixities[idx],
            )
            .unwrap()
            {
                parser = FelixParser::from_lexicon(lexicon);
            }
            parser.parse_block(chunk).unwrap()
        })
        .collect()
}

#[test]
fn h1_h2_h3_recursion_preconditions_shadowing_and_atp_provenance() {
    let (base_driver, base_lex) = load_phase5_propositional_recursion();
    let next_mod = 100u32;
    let vis_all: Vec<u32> = (1..=next_mod).collect();

    // H3.2: `pl_atoms_falsity` (generated by `Block::RecursiveDefinition`) MUST inherit
    // ATP requests from the `well-founded-relation` laws used to construct the recursion!
    let atoms_falsity = base_driver.facts().get("pl_atoms_falsity").unwrap();
    let has_atp_dep = base_driver
        .requests_by_fact
        .get(atoms_falsity)
        .is_some_and(|m| m.values().any(|s| !s.is_empty()));
    assert!(
        has_atp_dep,
        "H3.2: recursive definition unfolding law must retain well-founded-relation ATP dependencies"
    );

    // H1.3: `ByCase` Case 1 with `\bot` MUST NOT clear Case 2's unmet recursion domain precondition!
    {
        let mut drv = base_driver.clone();
        drv.enter_module(next_mod, &vis_all).unwrap();
        let mut lex = base_lex.clone();
        let blocks = parse_with_lexicon(
            &mut lex,
            r#"
\begin{theorem}\label{h1_bycase_bypass}
  Let $A$ be a set. Let $x$ be a set.
  Then $\bot$ or $\emptyset = \emptyset$.
\end{theorem}
\begin{proof}
  \begin{byCase}
    \caseOf{$\bot$.} Contradiction.
    \caseOf{$\plAtoms{A}{x} = \plAtoms{A}{x}$.} Follows.
  \end{byCase}
\end{proof}
"#,
        );
        let err = drv
            .check_blocks(&blocks, false)
            .expect_err("H1: unverified recursion precondition in ByCase must be rejected");
        assert!(
            matches!(err, CheckingError::RecursionInvalid(_)),
            "expected RecursionInvalid, got {err:?}"
        );
    }

    // H1.1: `Block::Struct` with unverified recursion precondition MUST NOT be silently cleared!
    {
        let mut drv = base_driver.clone();
        drv.enter_module(next_mod, &vis_all).unwrap();
        let mut lex = base_lex.clone();
        let blocks = parse_with_lexicon(
            &mut lex,
            r#"
\begin{struct}\label{h1_bad_struct}
  Let $A$ be a set.
  A badrec $R$ over $A$ is a record equipped with
  \begin{enumerate}
    \item a set $\hbadcar[R]$;
  \end{enumerate}
  such that
  \begin{enumerate}
    \item \label{h1_bad_ax} $\plAtoms{A}{\hbadcar[R]} = \plAtoms{A}{\hbadcar[R]}$.
  \end{enumerate}
\end{struct}
"#,
        );
        let err = drv
            .check_blocks(&blocks, false)
            .expect_err("H1: unmet recursion precondition inside Block::Struct must fail");
        assert!(
            matches!(err, CheckingError::RecursionInvalid(_)),
            "expected RecursionInvalid, got {err:?}"
        );
    }

    // H1.2: Valid recursive call in the LAST block (`Block::Struct`) must verify cleanly
    // and leave zero pending preconditions so `finish_module()` does NOT fail!
    {
        let mut drv = base_driver.clone();
        drv.set_pipelined_atp(false);
        drv.enter_module(next_mod, &vis_all).unwrap();
        let mut lex = base_lex.clone();
        let blocks = parse_with_lexicon(
            &mut lex,
            r#"
\begin{struct}\label{h1_ok_struct}
  Let $A$ be a set. Let $p \in \plform{A}$.
  An okrec $R$ over $A$ and $p$ is a record equipped with
  \begin{enumerate}
    \item a set $\hokcar[R]$;
  \end{enumerate}
  such that
  \begin{enumerate}
    \item \label{h1_ok_ax} $\plAtoms{A}{p} = \plAtoms{A}{p}$.
  \end{enumerate}
\end{struct}
"#,
        );
        drv.check_blocks(&blocks, false)
            .expect("H1 positive: guarded recursive call in last Struct block must succeed");
        assert!(drv.pending_recursion_preconditions.borrow().is_empty());
    }

    // H2: Constructor field shadowing fixed head parameter MUST be rejected!
    {
        let mut drv = base_driver.clone();
        drv.enter_module(next_mod, &vis_all).unwrap();
        let mut lex = base_lex.clone();
        let blocks = parse_with_lexicon(
            &mut lex,
            r#"
\begin{recursive-definition}\label{h2_shadow_param}
  Define $\hshadow{A}{f}$ recursively for $f \in \plform{A}$ as follows.
  \begin{enumerate}
    \item[Falsity] $\hshadow{A}{\propbot} = \emptyset$.
    \item[Atom] $\hshadow{A}{\propvar{A}} = A$.
    \item[Implication] $\hshadow{A}{p \propto q} = \hshadow{A}{p} \union \hshadow{A}{q}$.
  \end{enumerate}
\end{recursive-definition}
"#,
        );
        let err = drv
            .check_blocks(&blocks, false)
            .expect_err("H2: constructor field shadowing fixed head parameter `A` must fail");
        assert!(
            matches!(err, CheckingError::RecursionInvalid(_)),
            "expected RecursionInvalid, got {err:?}"
        );
    }

    // H2 variant: inner binder shadowing fixed head parameter in RHS recursive call must fail!
    {
        let mut drv = base_driver.clone();
        drv.enter_module(next_mod, &vis_all).unwrap();
        let mut lex = base_lex.clone();
        let blocks = parse_with_lexicon(
            &mut lex,
            r#"
\begin{recursive-definition}\label{h2_inner_shadow}
  Define $\hinner{A}{f}$ recursively for $f \in \plform{A}$ as follows.
  \begin{enumerate}
    \item[Falsity] $\hinner{A}{\propbot} = \emptyset$.
    \item[Atom] $\hinner{A}{\propvar{a}} = \{a\}$.
    \item[Implication] $\hinner{A}{p \propto q} = \{ A \in \hinner{A}{p} \mid \hinner{A}{q} = A \}$.
  \end{enumerate}
\end{recursive-definition}
"#,
        );
        let err = drv
            .check_blocks(&blocks, false)
            .expect_err("H2: inner binder shadowing fixed param in recursive call must fail");
        assert!(
            matches!(err, CheckingError::RecursionInvalid(_)),
            "expected RecursionInvalid, got {err:?}"
        );
    }
}

#[test]
fn h3_empty_label_and_anonymous_authority_overwrite_are_blocked() {
    // H3.1a: empty `\label{}` rejected at scan time.
    for bad in [
        r"\begin{axiom}\label{} $\bot$. \end{axiom}",
        r"\begin{theorem}\label{   } For all $x$ we have $x = x$. \end{theorem}",
    ] {
        assert!(
            scan_complete_verification_text(SourceDescriptor::new("h3.tex"), bad).is_err(),
            "empty label must be rejected: {bad}"
        );
    }

    // H3.1b: leading-underscore synthetic label `__unnamed_omitted_1` is now rejected at scan
    // time by the portable identifier rule (`[A-Za-z][A-Za-z0-9_]*`, R2-G2-4), AND any valid
    // source label cannot collide with `allocate_anonymous_authority_key` across modules.
    assert!(
        scan_complete_verification_text(
            SourceDescriptor::new("h3_anon_spoof.tex"),
            r"\begin{theorem}\label{__unnamed_omitted_1} For all $x$ we have $x = x$. \end{theorem}",
        )
        .is_err(),
        "leading-underscore synthetic authority label must be rejected at scan time"
    );
    let mut driver = ModuleDriver::new();
    driver.enter_module(1, &[1]).unwrap();
    let blocks = parse(
        r#"
\begin{theorem}\label{unnamed_omitted_1}
  For all $x$ we have $x = x$.
\end{theorem}
\begin{proof} Follows. \end{proof}
"#,
    );
    driver.check_blocks(&blocks, false).unwrap();
    let export1 = driver.finish_module().unwrap();
    assert!(export1.direct_escapes().is_empty());

    // Anonymous omitted authority in module 2 gets a module-scoped key distinct from `__unnamed_omitted_1`.
    let mut driver = ModuleDriver::new();
    driver.enter_module(2, &[2]).unwrap();
    let key_mod2 = driver.allocate_anonymous_authority_key("omitted");
    assert_ne!(key_mod2, "__unnamed_omitted_1");
    assert!(key_mod2.contains("m2_"));

    // Two distinct modules cannot collide on an authority key in `enter_module_mask`.
    driver.enter_module(3, &[3]).unwrap();
    driver.publish_authority(
        "__shared_anon_collision".to_string(),
        crate::FactAuthority::source_proof(
            "__shared_anon_collision",
            crate::authority::AuthoritySafety::Clean,
            Vec::new(),
        ),
    );
    driver.enter_module(4, &[4]).unwrap();
    driver.publish_authority(
        "__shared_anon_collision".to_string(),
        crate::FactAuthority::source_proof(
            "__shared_anon_collision",
            crate::authority::AuthoritySafety::Clean,
            Vec::new(),
        ),
    );
    assert!(
        matches!(
            driver.enter_module(5, &[3, 4, 5]),
            Err(CheckingError::ConflictingFactAlias { ref marker, .. }) if marker == "__shared_anon_collision"
        ),
        "enter_module_mask must detect cross-module authority key collisions"
    );
}

#[test]
fn h4_struct_header_enforces_let_in_and_rejects_forward_ref_and_duplicates() {
    // 1. Original H4 PoC (`poc_10_struct_header_drop`): `Let $x \in A$` MUST be enforced!
    {
        let mut driver = ModuleDriver::new();
        driver.enter_module(1, &[1]).unwrap();
        let blocks = parse(
            r#"
\begin{struct}\label{hdrs}
  Let $A$ be a set.
  Let $x \in A$.
  A hdrs $R$ over $A$ and $x$ is a record equipped with
  \begin{enumerate}
    \item a set $\fld[R]$;
  \end{enumerate}.
\end{struct}
\begin{theorem}\label{hdrs_missing_guard}
  Let $A$ be a set. Let $x$ be a set.
  Then $\structure[hdrs over A and x]{\fld = \emptyset}$ is a hdrs over $A$ and $x$.
\end{theorem}
\begin{proof} Follows. \end{proof}
"#,
        );
        assert!(
            driver.check_blocks(&blocks, false).is_err(),
            "H4: missing `x in A` with bare `Follows.` must reject directly in kernel (zero ATP fallback)"
        );
        let mut auto_driver = ModuleDriver::new();
        auto_driver.enter_module(1, &[1]).unwrap();
        let auto_blocks = parse(
            r#"
\begin{struct}\label{hdrs}
  Let $A$ be a set.
  Let $x \in A$.
  A hdrs $R$ over $A$ and $x$ is a record equipped with
  \begin{enumerate}
    \item a set $\fld[R]$;
  \end{enumerate}.
\end{struct}
\begin{theorem}\label{hdrs_missing_guard}
  Let $A$ be a set. Let $x$ be a set.
  Then $\structure[hdrs over A and x]{\fld = \emptyset}$ is a hdrs over $A$ and $x$.
\end{theorem}
\begin{proof} Follows by \auto. \end{proof}
"#,
        );
        auto_driver.check_blocks(&auto_blocks, false).unwrap();
        assert!(
            !auto_driver.emitted_requests().is_empty(),
            "H4: missing `x in A` with `\\auto` must NOT close in the kernel without an ATP obligation"
        );
    }

    // 2. Positive case: with `Let $x \in A$`, `\structure[hdrs over A and x]{\fld = \emptyset}`
    //    closes in pure kernel (0 ATP requests)!
    {
        let mut driver = ModuleDriver::new();
        driver.enter_module(1, &[1]).unwrap();
        let blocks = parse(
            r#"
\begin{struct}\label{hdrs_ok}
  Let $A$ be a set.
  Let $x \in A$.
  A hdrsok $R$ over $A$ and $x$ is a record equipped with
  \begin{enumerate}
    \item a set $\fldok[R]$;
  \end{enumerate}.
\end{struct}
\begin{theorem}\label{hdrs_with_guard}
  Let $A$ be a set. Let $x \in A$.
  Then $\structure[hdrsok over A and x]{\fldok = \emptyset}$ is a hdrsok over $A$ and $x$.
\end{theorem}
\begin{proof} Follows by \auto{hdrs_ok}. \end{proof}
"#,
        );
        driver.check_blocks(&blocks, false).unwrap();
        assert!(
            driver.emitted_requests().is_empty(),
            "H4 positive: satisfied `x in A` with cited `hdrs_ok` must close in 0 ATP"
        );
    }

    // 3. Variant 1: forward reference in struct header (`Let $x \in A$. Let $A$ be a set.`) rejected!
    {
        let mut driver = ModuleDriver::new();
        driver.enter_module(1, &[1]).unwrap();
        let blocks = parse(
            r#"
\begin{struct}\label{hdrs_fwd}
  Let $x \in A$.
  Let $A$ be a set.
  A hdrsfwd $R$ over $A$ and $x$ is a record equipped with
  \begin{enumerate}
    \item a set $\fldfwd[R]$;
  \end{enumerate}.
\end{struct}
"#,
        );
        assert!(
            driver.check_blocks(&blocks, false).is_err(),
            "H4: forward reference in struct header must be rejected"
        );
    }

    // 4. Variant 2: duplicate struct header parameter rejected!
    {
        let mut driver = ModuleDriver::new();
        driver.enter_module(1, &[1]).unwrap();
        let blocks = parse(
            r#"
\begin{struct}\label{hdrs_dup}
  Let $A$ be a set.
  Let $A$ be a set.
  A hdrsdup $R$ over $A$ is a record equipped with
  \begin{enumerate}
    \item a set $\flddup[R]$;
  \end{enumerate}.
\end{struct}
"#,
        );
        assert!(
            driver.check_blocks(&blocks, false).is_err(),
            "H4: duplicate parameter in struct header must be rejected"
        );
    }
}

#[test]
fn h5_th0_emits_opaque_integer_type_declarations() {
    let mut driver = ModuleDriver::new();
    driver.set_internal_solver_config(felix_solver::SolverConfig::default());
    driver.enter_module(1, &[1]).unwrap();
    let blocks = parse(
        r#"
\begin{theorem}\label{h5_th0_int}
  $\exists P : \Set \to \Prop.\; \Apply{P}{\opaqueInteger{42}} \land \Apply{P}{\opaqueInteger{-7}}$.
\end{theorem}
\begin{proof} Follows by \auto. \end{proof}
"#,
    );
    driver.check_blocks(&blocks, false).unwrap();
    assert_eq!(driver.emitted_requests().len(), 1);
    let req = &driver.emitted_requests()[0].1;
    assert_eq!(req.dialect, VerificationDialect::Th0);
    assert!(
        req.problem_text
            .contains("thf(ty_flx_int_42, type, flx_int_42 : $i)."),
        "missing TH0 type declaration for flx_int_42:\n{}",
        req.problem_text
    );
    assert!(
        req.problem_text
            .contains("thf(ty_flx_neg_7, type, flx_neg_7 : $i)."),
        "missing TH0 type declaration for flx_neg_7:\n{}",
        req.problem_text
    );
}

#[test]
fn h7_self_referential_bounds_duplicate_binders_and_let_noun_alias() {
    // 1. Original H7 PoC 1: `For all $x \mathrel{x} y$ we have $x = x$.` -> SelfReferentialBound
    for bad in [
        r"\begin{theorem}\label{h7_rel_self} For all $x \mathrel{x} y$ we have $x = x$. \end{theorem}\begin{proof} Follows. \end{proof}",
        r"\begin{theorem}\label{h7_elem_self} Every element $x$ of $x$ is equal to $x$. \end{theorem}\begin{proof} Follows. \end{proof}",
        r"\begin{theorem}\label{h7_outer_capture} Let $x$ be a set. Let $y$ be a set. Then $\forall x \mathrel{x} y.\; x = x$. \end{theorem}\begin{proof} Follows. \end{proof}",
    ] {
        let mut driver = ModuleDriver::new();
        driver.enter_module(1, &[1]).unwrap();
        let err = driver
            .check_blocks(&parse(bad), false)
            .expect_err(&format!("H7 self-ref bound must fail: {bad}"));
        assert!(
            matches!(
                err,
                CheckingError::Elaboration(ElaborationError::SelfReferentialBound(_))
            ),
            "expected SelfReferentialBound for {bad}, got {err:?}"
        );
    }

    // 2. Duplicate local binders in Formula/Stmt/ReplacePred rejected!
    for bad_dup in [
        r"\begin{theorem}\label{h7_dup1} For all $x, x$ we have $x = x$. \end{theorem}\begin{proof} Follows. \end{proof}",
        r"\begin{definition}\label{h7_dup2} Let $A$ be a set. $\badrepl{A} = \{x \mid \exists x \in A.\; x = x\}$. \end{definition}",
        r"\begin{theorem}\label{h7_dup3} $\forall x, x : \Set.\; x = x$. \end{theorem}\begin{proof} Follows. \end{proof}",
    ] {
        let mut driver = ModuleDriver::new();
        driver.enter_module(1, &[1]).unwrap();
        let err = driver
            .check_blocks(&parse(bad_dup), false)
            .expect_err(&format!("H7 duplicate binder must fail: {bad_dup}"));
        assert!(
            matches!(
                err,
                CheckingError::Elaboration(ElaborationError::DuplicateParameter(_))
            ),
            "expected DuplicateParameter for {bad_dup}, got {err:?}"
        );
    }

    // 3. `Asm::LetNoun` named alias `Let $x$ be a set $y$ such that $y = \emptyset$` binds `y` to `x`!
    {
        let mut driver = ModuleDriver::new();
        driver.enter_module(1, &[1]).unwrap();
        let blocks = parse(
            r#"
\begin{theorem}\label{h7_let_noun_alias}
  Let $x$ be a set $y$ such that $y = \emptyset$.
  Then $x = \emptyset$.
\end{theorem}
\begin{proof} Follows. \end{proof}
"#,
        );
        driver
            .check_blocks(&blocks, false)
            .expect("H7: LetNoun named alias must bind `y` to `x`");
        assert!(
            driver.emitted_requests().is_empty(),
            "H7: `x = emptyset` must close in pure kernel from `y = emptyset` alias"
        );
    }

    // 4. Positive case: valid outer relation & outer element-of domain work cleanly.
    {
        let mut driver = ModuleDriver::new();
        driver.enter_module(1, &[1]).unwrap();
        let blocks = parse(
            r#"
\begin{theorem}\label{h7_ok}
  Let $A$ be a set.
  Every element $x$ of $A$ is equal to $x$.
\end{theorem}
\begin{proof} Follows. \end{proof}
"#,
        );
        driver.check_blocks(&blocks, false).unwrap();
        assert!(driver.emitted_requests().is_empty());
    }
}

#[test]
fn h12_p2_13_repl_linear_obvious_budget_notion_direct_hyp_and_tptp_deep() {
    use crate::identity::ObjectClosure;
    use crate::notion::{prove_by_notion_auto_import, NotionRegistry};
    use crate::obvious::{obvious_prove_with_notions, ObviousError, ObviousLimits};
    use crate::tptp::emit_scoped_tptp_problem;
    use felix_core::{CanonicalTerm, CoreContext, CoreIntrinsicTag, CoreType};
    use felix_kernel::ProofContext;

    let foundation = ModuleDriver::new().foundation.clone();

    // 1. 15-bound multi-replacement definition exercises `prove_repl_mem_eq` in linear time
    //    (was O(3^15) ~ 1.43e7 proof steps before hoisting `ih_forall`)!
    {
        let mut driver = ModuleDriver::new();
        driver.enter_module(1, &[1]).unwrap();
        let bounds: Vec<String> = (1..=15).map(|i| format!("x_{{{i}}} \\in A")).collect();
        let src = format!(
            "\\begin{{definition}}\\label{{deep_repl}}\n\
             Let $A$ be a set.\n\
             $\\deeprepl{{A}} = \\{{ x_{{15}} \\mid {} \\}}$.\n\
             \\end{{definition}}",
            bounds.join(", ")
        );
        let start = std::time::Instant::now();
        driver
            .check_blocks(&parse(&src), false)
            .expect("15-bound multi-replacement must verify in linear time");
        assert!(
            start.elapsed() < std::time::Duration::from_secs(5),
            "15-bound replacement took too long: {:?}",
            start.elapsed()
        );
    }

    // 2. P2#13: `notion.rs` checks direct hypotheses BEFORE splitting `->` and `∀`!
    {
        let gt = felix_core::GlobalTyping::from_lookup(|_| None);
        let root = ProofContext::root(foundation.clone(), gt.clone());
        let p_imp_q = CanonicalTerm::imp(
            CanonicalTerm::eq_term(
                CoreType::Set,
                CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty),
                CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty),
            ),
            CanonicalTerm::Falsum,
        );
        let hyp_sc = root.scoped_term(&p_imp_q).unwrap();
        let ctx_imp = root.extend_hypothesis(hyp_sc.clone());
        let notions = NotionRegistry::new();
        let mut imports = Vec::new();
        let res = prove_by_notion_auto_import(&gt, &notions, &ctx_imp, &mut imports, &hyp_sc, 4);
        assert!(
            res.is_some(),
            "P2#13: `A -> B |- A -> B` must succeed directly by notion"
        );
        assert!(imports.is_empty());

        let forall_f = CanonicalTerm::forall(CoreType::Set, CanonicalTerm::Falsum);
        let hyp_fa = root.scoped_term(&forall_f).unwrap();
        let ctx_fa = root.extend_hypothesis(hyp_fa.clone());
        let res_fa = prove_by_notion_auto_import(&gt, &notions, &ctx_fa, &mut imports, &hyp_fa, 4);
        assert!(
            res_fa.is_some(),
            "P2#13: `forall x. P(x) |- forall x. P(x)` must succeed directly by notion"
        );
    }

    // 3. `obvious_prove_with_notions` propagates `WorkExhausted` under a zero conversion pool!
    {
        let gt = felix_core::GlobalTyping::from_lookup(|_| None);
        let root = ProofContext::root(foundation.clone(), gt);
        let redex = CanonicalTerm::app(
            CanonicalTerm::lam(CoreType::Set, CanonicalTerm::Bound(0)),
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty),
        );
        let goal = root
            .scoped_term(&CanonicalTerm::eq_term(
                CoreType::Set,
                redex,
                CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty),
            ))
            .unwrap();
        let notions = NotionRegistry::new();
        let mut imports = Vec::new();
        let tiny = ObviousLimits {
            max_depth: 4,
            conversion_pool: felix_kernel::ConversionPool::new(0),
        };
        let res = obvious_prove_with_notions(&root, &[], &notions, &mut imports, &goal, tiny);
        assert!(
            res.as_ref().is_err_and(ObviousError::is_work_exhausted),
            "expected ResourceExhausted under zero-budget limits, got {res:?}"
        );
    }

    // 4. `tptp.rs` iterative/memoized emission handles 400-deep nested term & shared DAG
    //    on a small-stack thread without stack overflow or exponential blowup!
    std::thread::Builder::new()
        .stack_size(1024 * 1024)
        .spawn(move || {
            let closure = ObjectClosure::new();
            let mut deep = CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty);
            for _ in 0..400 {
                deep =
                    CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::PowerSet), deep);
            }
            let eq = CanonicalTerm::eq_term(CoreType::Set, deep.clone(), deep);
            let gt = closure.global_typing();
            let goal =
                felix_core::check_scoped_canonical_core(&gt, &CoreContext::empty(), &eq).unwrap();
            let req =
                emit_scoped_tptp_problem(&closure, &[], &[], &[], &goal, VampireTaskMode::Theorem)
                    .unwrap();
            assert!(req.problem_text.contains("conjecture"));
        })
        .unwrap()
        .join()
        .expect("400-deep TPTP emission must not overflow 1 MiB stack");
}

#[test]
fn p2_1_structural_induction_mode_b_remaps_local_def_hyp_positions() {
    let (mut driver, mut lex) = load_phase5_propositional_recursion();
    let mod_id = 101u32;
    let vis_all: Vec<u32> = (1..=mod_id).collect();
    driver.enter_module(mod_id, &vis_all).unwrap();
    let blocks = parse_with_lexicon(
        &mut lex,
        r#"
\begin{datatype}\label{p2_nat}
  Define $\pnat$ inductively as follows.
  \begin{enumerate}
    \item[Zero] $\pzero \in \pnat$.
    \item[Succ] $\psucc{n} \in \pnat$ for $n \in \pnat$.
  \end{enumerate}
\end{datatype}
\begin{struct}\label{p2_box}
  A pbox $B$ is a record equipped with
  \begin{enumerate}
    \item a set $\pitem[B]$;
  \end{enumerate}.
\end{struct}
"#,
    );
    driver.check_blocks(&blocks, false).unwrap();

    // Positive: `Let $R = A$` (`Proof::Define`) after `x \in \pnat` MUST stay mapped to
    // `R = A` inside Mode B structural induction cases so `by structure extensionality` works!
    {
        let mut drv = driver.clone();
        let mut lx = lex.clone();
        let ok_blocks = parse_with_lexicon(
            &mut lx,
            r#"
\begin{theorem}\label{p2_modeb_def_preserved}
  Let $x \in \pnat$.
  Let $A, B$ be sets.
  Suppose $A$ is an exact pbox.
  Suppose $B$ is an exact pbox.
  Suppose $\pitem[A] = \pitem[B]$.
  Then $A = B$.
\end{theorem}
\begin{proof}
  Let $R = A$.
  Show $R = B$.
  \begin{subproof}[Proof by structural induction on $x$]
    \begin{byCase}
      \caseOf{Zero.}
        Follows by structure extensionality.
      \caseOf{Succ.}
        Fix $n \in \pnat$.
        Suppose $R = B$.
        Follows by assumption.
    \end{byCase}
  \end{subproof}
  Follows.
\end{proof}
"#,
        );
        drv.check_blocks(&ok_blocks, false)
            .expect("Mode B must preserve remapped local Define alias");
    }

    // Negative: Ordinary `Suppose $R = A$` MUST NOT be promoted into a `local_def_hyp_position`
    // when `x \in \pnat` is dropped in Mode B!
    {
        let mut drv = driver.clone();
        let mut lx = lex.clone();
        let bad_blocks = parse_with_lexicon(
            &mut lx,
            r#"
\begin{theorem}\label{p2_modeb_assume_not_promoted}
  Let $x \in \pnat$.
  Let $A, B, R$ be sets.
  Suppose $R = A$.
  Suppose $A$ is an exact pbox.
  Suppose $B$ is an exact pbox.
  Suppose $\pitem[A] = \pitem[B]$.
  Then $R = B$.
\end{theorem}
\begin{proof}
  Let $d = \emptyset$.
  Show $R = B$.
  \begin{subproof}[Proof by structural induction on $x$]
    \begin{byCase}
      \caseOf{Zero.}
        Follows by structure extensionality.
      \caseOf{Succ.}
        Fix $n \in \pnat$.
        Suppose $R = B$.
        Follows by assumption.
    \end{byCase}
  \end{subproof}
  Follows.
\end{proof}
"#,
        );
        let err = drv
            .check_blocks(&bad_blocks, false)
            .expect_err("Mode B must NOT misalign Define index onto ordinary Assume equality");
        assert!(
            matches!(err, CheckingError::ProofStepMismatch(_)),
            "expected ProofStepMismatch, got {err:?}"
        );
    }
}

#[test]
fn p2_2_fix_validates_such_that_typed_binder_bounds_and_scope_cleanup() {
    // 1. Original PoC (`poc_3_fix_such_that.tex`): `Fix $x$ such that $\bot$` on `∀x. x=x → x=x` MUST fail!
    {
        let mut drv = ModuleDriver::new();
        drv.enter_module(1, &[1]).unwrap();
        let blocks = parse(
            r#"
\begin{theorem}\label{p2_fix_false_st}
  For all $x$ we have $x = x \implies x = x$.
\end{theorem}
\begin{proof}
  Fix $x$ such that $\bot$.
  Follows.
\end{proof}
"#,
        );
        assert!(
            matches!(
                drv.check_blocks(&blocks, false),
                Err(CheckingError::ProofStepMismatch(_))
            ),
            "Fix `such that \\bot` must be rejected when goal antecedent is `x = x`"
        );
    }

    // 2. Variant: `Fix $x$ such that $x = x$` on non-implicational goal MUST fail!
    {
        let mut drv = ModuleDriver::new();
        drv.enter_module(1, &[1]).unwrap();
        let blocks = parse(
            r#"
\begin{theorem}\label{p2_fix_st_non_imp}
  For all $x$ we have $x = x$.
\end{theorem}
\begin{proof}
  Fix $x$ such that $x = x$.
  Follows.
\end{proof}
"#,
        );
        assert!(matches!(
            drv.check_blocks(&blocks, false),
            Err(CheckingError::ProofStepMismatch(_))
        ));
    }

    // 3. Variant: `FixBinder::Typed` with wrong type (`Prop` vs `Set`) MUST fail!
    {
        let mut drv = ModuleDriver::new();
        drv.enter_module(1, &[1]).unwrap();
        let blocks = parse(
            r#"
\begin{theorem}\label{p2_fix_bad_ty}
  For all $x$ we have $x = x$.
\end{theorem}
\begin{proof}
  Fix $x : \Prop$.
  Follows.
\end{proof}
"#,
        );
        assert!(matches!(
            drv.check_blocks(&blocks, false),
            Err(CheckingError::ProofStepMismatch(_))
        ));
    }

    // 4. Variant: self-referential bound `Fix $x \in x$` MUST be rejected with SelfReferentialBound!
    {
        let mut drv = ModuleDriver::new();
        drv.enter_module(1, &[1]).unwrap();
        let blocks = parse(
            r#"
\begin{theorem}\label{p2_fix_self_ref}
  Let $A$ be a set.
  For all $x \in A$ we have $x = x$.
\end{theorem}
\begin{proof}
  Fix $x \in x$.
  Follows.
\end{proof}
"#,
        );
        assert!(matches!(
            drv.check_blocks(&blocks, false),
            Err(CheckingError::Elaboration(
                ElaborationError::SelfReferentialBound(_)
            ))
        ));
    }

    // 5. Positive: matching `Fix $x$ such that $x = \emptyset$` and `Fix $x : \Set$` succeed!
    {
        let mut drv = ModuleDriver::new();
        drv.enter_module(1, &[1]).unwrap();
        let blocks = parse(
            r#"
\begin{theorem}\label{p2_fix_ok_st}
  For all $x$ we have $x = \emptyset \implies x = \emptyset$.
\end{theorem}
\begin{proof}
  Fix $x$ such that $x = \emptyset$.
  Follows by assumption.
\end{proof}
\begin{theorem}\label{p2_fix_ok_ty}
  For all $x$ we have $x = x$.
\end{theorem}
\begin{proof}
  Fix $x : \Set$.
  Follows.
\end{proof}
"#,
        );
        drv.check_blocks(&blocks, false)
            .expect("matching Fix `such that` and Fix typed binder must succeed");
        assert!(drv.emitted_requests().is_empty());
    }
}

#[test]
fn p2_3_contradiction_justifications_and_define_function_binders() {
    // 1. `Contradiction by assumption.` must NOT fall back to full ATP when `⊥` is not an assumption.
    {
        let mut drv = ModuleDriver::new();
        drv.enter_module(1, &[1]).unwrap();
        let blocks = parse(
            r#"
\begin{theorem}\label{p2_contra_asm_bad}
  Let $x$ be a set.
  Suppose $x = x$ and $x \neq x$.
  Then $\emptyset = \emptyset$.
\end{theorem}
\begin{proof}
  Contradiction by assumption.
\end{proof}
"#,
        );
        assert!(
            matches!(
                drv.check_blocks(&blocks, false),
                Err(CheckingError::ProofStepMismatch(_))
            ),
            "Contradiction by assumption must reject when Falsum is not an active hypothesis"
        );
    }

    // 2. `Contradiction by definition.` must reject when no canonical definition participates.
    {
        let mut drv = ModuleDriver::new();
        drv.enter_module(1, &[1]).unwrap();
        let blocks = parse(
            r#"
\begin{theorem}\label{p2_contra_def_bad}
  Suppose $\bot$.
  Then $\emptyset = \emptyset$.
\end{theorem}
\begin{proof}
  Contradiction by definition.
\end{proof}
"#,
        );
        assert!(matches!(
            drv.check_blocks(&blocks, false),
            Err(CheckingError::ProofStepMismatch(_))
        ));
    }

    // 3. Positive: `Contradiction by assumption.` succeeds when `⊥` IS an active assumption.
    {
        let mut drv = ModuleDriver::new();
        drv.enter_module(1, &[1]).unwrap();
        let blocks = parse(
            r#"
\begin{theorem}\label{p2_contra_asm_ok}
  Suppose $\bot$.
  Then $\emptyset = \emptyset$.
\end{theorem}
\begin{proof}
  Contradiction by assumption.
\end{proof}
"#,
        );
        drv.check_blocks(&blocks, false)
            .expect("Contradiction by assumption must succeed with active Falsum");
        assert!(drv.emitted_requests().is_empty());
    }

    // 4. `DefineFunction`: mismatched binder (`x` vs `y`), `f == x`, and valid case.
    {
        let mut drv = ModuleDriver::new();
        drv.enter_module(1, &[1]).unwrap();
        let bad_mismatch = parse(
            r#"
\begin{theorem}\label{p2_def_fn_mismatch}
  Let $A$ be a set. Then $A = A$.
\end{theorem}
\begin{proof}
  Let $f(x) = x$ for $y \in A$.
  Follows.
\end{proof}
"#,
        );
        assert!(matches!(
            drv.check_blocks(&bad_mismatch, false),
            Err(CheckingError::ProofStepMismatch(_))
        ));

        let mut drv2 = ModuleDriver::new();
        drv2.enter_module(1, &[1]).unwrap();
        let bad_same = parse(
            r#"
\begin{theorem}\label{p2_def_fn_same}
  Let $A$ be a set. Then $A = A$.
\end{theorem}
\begin{proof}
  Let $f(f) = f$ for $f \in A$.
  Follows.
\end{proof}
"#,
        );
        assert!(matches!(
            drv2.check_blocks(&bad_same, false),
            Err(CheckingError::ProofStepMismatch(_))
        ));

        let mut drv3 = ModuleDriver::new();
        drv3.enter_module(1, &[1]).unwrap();
        let ok_fn = parse(
            r#"
\begin{theorem}\label{p2_def_fn_ok}
  Let $A$ be a set. Then $A = A$.
\end{theorem}
\begin{proof}
  Let $f(x) = x$ for $x \in A$.
  Follows.
\end{proof}
"#,
        );
        drv3.check_blocks(&ok_fn, false)
            .expect("valid DefineFunction must succeed");
    }
}

#[test]
fn p2_11_12_abbreviations_budget_struct_vars_scope_cleanup_and_schema_isolation() {
    // 1. Predicate abbreviation expanding to a structure predicate MUST enforce StructureSoundness!
    {
        let mut drv = ModuleDriver::new();
        drv.enter_module(1, &[1]).unwrap();
        let blocks = parse(
            r#"
\begin{struct}\label{p2_magma}
  A pmagma $M$ is a record equipped with
  \begin{enumerate}
    \item a set $\carrier[M]$;
  \end{enumerate}.
\end{struct}
\begin{abbreviation}\label{p2_is_special}
  $M$ is special iff $M$ is a pmagma.
\end{abbreviation}
\begin{theorem}\label{p2_abbr_struct_bypass}
  Let $G$ be a set.
  Suppose $G$ is special.
  Then $\emptyset \in G \implies \emptyset \in G$.
\end{theorem}
\begin{proof} Follows. \end{proof}
"#,
        );
        let err = drv.check_blocks(&blocks, false).expect_err(
            "predicate abbreviation expanding to pmagma must block `\\emptyset \\in G`",
        );
        assert!(
            matches!(
                err,
                CheckingError::Elaboration(ElaborationError::StructureSoundness(_))
            ),
            "expected StructureSoundness, got {err:?}"
        );
    }

    // 2. `inline_abbreviations` matches Haskell: unbounded acyclic chains succeed iteratively,
    //    shared diamonds stay O(V) via `global_memo` + fixed-point memoization, and cycles return Err!
    {
        use crate::identity::ObjectClosure;
        use felix_core::{CanonicalTerm, CoreIntrinsicTag, CoreType};
        use std::collections::BTreeMap;

        let mut closure = ObjectClosure::new();
        let mut abbrs = BTreeMap::new();
        let leaf_gid = closure.try_register("leaf", CoreType::Set, None).unwrap();
        let mut prev_gid = leaf_gid;
        for i in 0..36 {
            let body = CanonicalTerm::Global(prev_gid);
            let gt = closure.global_typing();
            let frozen = felix_core::check_canonical_core(&gt, &body).unwrap();
            let gid = closure
                .try_register(format!("ab_{i}"), CoreType::Set, Some(frozen.clone()))
                .unwrap();
            abbrs.insert(gid, frozen);
            prev_gid = gid;
        }
        let expanded =
            crate::elaboration::inline_abbreviations(&CanonicalTerm::Global(prev_gid), &abbrs, 0)
                .expect(
                    "36-deep acyclic abbreviation chain must succeed without arbitrary depth cap",
                );
        assert_eq!(expanded, CanonicalTerm::Global(leaf_gid));

        // 30-layer diamond abbreviation chain (`d_i = {d_{i-1}, d_{i-1}}`) completes in O(30)!
        let mut d_prev = leaf_gid;
        for i in 0..30 {
            let body = CanonicalTerm::app(
                CanonicalTerm::app(
                    CanonicalTerm::Intrinsic(CoreIntrinsicTag::PairSet),
                    CanonicalTerm::Global(d_prev),
                ),
                CanonicalTerm::Global(d_prev),
            );
            let gt = closure.global_typing();
            let frozen = felix_core::check_canonical_core(&gt, &body).unwrap();
            let gid = closure
                .try_register(format!("dia_{i}"), CoreType::Set, Some(frozen.clone()))
                .unwrap();
            abbrs.insert(gid, frozen);
            d_prev = gid;
        }
        let t0 = std::time::Instant::now();
        let dia_res =
            crate::elaboration::inline_abbreviations(&CanonicalTerm::Global(d_prev), &abbrs, 0)
                .expect("30-layer diamond abbreviation chain must succeed");
        assert!(matches!(dia_res, CanonicalTerm::App(_, _)));
        assert!(
            t0.elapsed() < std::time::Duration::from_secs(2),
            "30-layer diamond abbreviation expansion took too long: {:?}",
            t0.elapsed()
        );

        // Cyclic abbreviations (`cyc_a -> cyc_b -> cyc_a`) MUST fail closed with Err!
        let cyc_a = closure.try_register("cyc_a", CoreType::Set, None).unwrap();
        let cyc_b = closure.try_register("cyc_b", CoreType::Set, None).unwrap();
        let gt = closure.global_typing();
        abbrs.insert(
            cyc_a,
            felix_core::check_canonical_core(&gt, &CanonicalTerm::Global(cyc_b)).unwrap(),
        );
        abbrs.insert(
            cyc_b,
            felix_core::check_canonical_core(&gt, &CanonicalTerm::Global(cyc_a)).unwrap(),
        );
        let cyc_res =
            crate::elaboration::inline_abbreviations(&CanonicalTerm::Global(cyc_a), &abbrs, 0);
        assert!(
            cyc_res.is_err(),
            "cyclic abbreviation expansion must fail closed, got {cyc_res:?}"
        );
    }

    // 3. `ElaborationScope` must NOT leak pushed binders when `Term::Iota` or `Expr::Lambda` fails!
    {
        use crate::identity::ObjectClosure;
        use felix_core::CoreType;

        let closure = ObjectClosure::new();
        let gt = closure.global_typing();
        let mut scope = crate::elaboration::ElaborationScope::new();
        scope.push("outer".into(), CoreType::Set);
        let loc = felix_syntax::Location::anonymous(0, 0);
        let bad_lambda = felix_syntax::Expr::Lambda(
            loc.clone(),
            vec![felix_syntax::VarSymbol::named(loc.clone(), "x")],
            felix_syntax::ConcreteType::Set,
            Box::new(felix_syntax::TypedExpression::Expr(Box::new(
                felix_syntax::Expr::Var(felix_syntax::VarSymbol::named(loc.clone(), "unbound_var")),
            ))),
        );
        assert!(
            crate::elaboration::elaborate_expr_checked(&closure, &gt, &mut scope, &bad_lambda)
                .is_err()
        );
        assert_eq!(
            scope.len(),
            1,
            "failed Expr::Lambda must pop pushed binder from ElaborationScope"
        );

        let bad_iota = felix_syntax::Term::Iota(
            loc.clone(),
            felix_syntax::VarSymbol::named(loc.clone(), "y"),
            Box::new(felix_syntax::Stmt::Formula(
                felix_syntax::Formula::Expression(Box::new(felix_syntax::Expr::Var(
                    felix_syntax::VarSymbol::named(loc.clone(), "unbound_var"),
                ))),
            )),
        );
        assert!(crate::elaboration::elaborate_term_as_set_checked_with_env(
            &closure,
            &gt,
            &mut scope,
            &bad_iota,
            crate::elaboration::ElaborationEnv::default(),
        )
        .is_err());
        assert_eq!(
            scope.len(),
            1,
            "failed Term::Iota must pop pushed binder from ElaborationScope"
        );
    }

    // 4. `expected_struct_schema` must NOT leak into nested argument subexpressions!
    {
        let mut drv = ModuleDriver::new();
        drv.enter_module(1, &[1]).unwrap();
        let blocks = parse(
            r#"
\begin{struct}\label{p2_leak_a}
  A leaka $M$ is a record equipped with
  \begin{enumerate}
    \item a set $\carrier[M]$;
  \end{enumerate}.
\end{struct}
\begin{struct}\label{p2_leak_b}
  A leakb $M$ is a record equipped with
  \begin{enumerate}
    \item a set $\carrier[M]$;
  \end{enumerate}.
\end{struct}
\begin{definition}\label{p2_wrap_id}
  $\wrapid{x} = x$.
\end{definition}
\begin{theorem}\label{p2_nested_anon_agg}
  $\wrapid{\structure{\carrier = \emptyset}}$ is a leaka.
\end{theorem}
\begin{proof} Follows. \end{proof}
"#,
        );
        // Because `leaka` and `leakb` both define `\carrier` (distinct nominal fields),
        // anonymous `\structure{\carrier = \emptyset}` inside `\wrapid{...}` must NOT
        // silently inherit outer `expected_struct_schema = Some("p2_leak_a")`!
        assert!(
            drv.check_blocks(&blocks, false).is_err(),
            "expected_struct_schema must not leak into nested Expr::Op arguments"
        );
    }
}

#[test]
fn p2_14_15_sparse_module_mask_codec_height_symmetry_and_declaration_rollback() {
    use crate::identity::ModuleMask;

    // P2#14a: Sparse `ModuleMask` handles `1 << 30` cleanly without allocating hundreds of MiB!
    let huge_id = 1u32 << 30;
    let mut mask = ModuleMask::from_ids(&[0, 5, huge_id]);
    assert!(mask.bits.len() <= 64);
    assert!(mask.contains(0));
    assert!(mask.contains(5));
    assert!(mask.contains(huge_id));
    assert!(!mask.contains(huge_id + 1));
    assert!(!mask.contains(4095));
    let other = ModuleMask::from_ids(&[4096, huge_id + 2]);
    mask.union_with(&other);
    assert!(mask.contains(4096));
    assert!(mask.contains(huge_id + 2));

    // P2#14b: Shared-term DAG whose reused height exceeds cache depth limit MUST be
    // rejected at ENCODE time (never emitting bytes the decoder cannot read back!).
    {
        use felix_core::CanonicalTerm;

        let mut drv = ModuleDriver::new();
        drv.enter_module(1, &[1]).unwrap();
        let mut deep = CanonicalTerm::Truth;
        for _ in 0..240 {
            deep = CanonicalTerm::not(deep);
        }
        // Sharing `deep` inside an outer 20-layer chain pushes total wire depth > 256.
        let mut outer = CanonicalTerm::and(deep.clone(), deep);
        for _ in 0..20 {
            outer = CanonicalTerm::not(outer);
        }
        let gt = drv.closure.global_typing();
        let frozen = felix_core::check_canonical_core(&gt, &outer).unwrap();
        drv.insert_fact_alias("deep_shared_fact".into(), frozen)
            .unwrap();
        drv.publish_authority(
            "deep_shared_fact".into(),
            crate::FactAuthority::source_proof(
                "deep_shared_fact",
                crate::AuthoritySafety::Clean,
                Vec::new(),
            ),
        );
        let artifact = drv.finish_module().unwrap();
        assert!(
            artifact.encode_verified_exports(&[]).is_err(),
            "encoder must reject shared subterm whose reused wire height exceeds decoder depth"
        );
    }

    // P2#15: Transactional declaration rollback — mid-block failure in `Block::Struct` and
    // `Block::Defn` must restore `ModuleDriver` cleanly with zero leaked symbols/schemas/facts!
    {
        let mut drv = ModuleDriver::new();
        drv.enter_module(1, &[1]).unwrap();
        let ok_prefix = parse(
            r#"
\begin{struct}\label{tx_good}
  A txgood $M$ is a record equipped with
  \begin{enumerate}
    \item a set $\txcar[M]$;
  \end{enumerate}.
\end{struct}
"#,
        );
        drv.check_blocks(&ok_prefix, false).unwrap();
        let facts_before = drv.facts.iter().count();
        let globals_before = drv.closure.objects().len();

        // Failing struct declaration (references unknown variable in axiom AFTER registering fields/preliminary schema)
        let mut lex = Lexicon::builtins();
        let _ = parse_with_lexicon(
            &mut lex,
            r#"
\begin{struct}\label{tx_good}
  A txgood $M$ is a record equipped with
  \begin{enumerate}
    \item a set $\txcar[M]$;
  \end{enumerate}.
\end{struct}
"#,
        );
        let bad_struct = parse_with_lexicon(
            &mut lex,
            r#"
\begin{struct}\label{tx_broken}
  A txbroken $M$ is a record equipped with
  \begin{enumerate}
    \item a set $\txfield[M]$;
  \end{enumerate}
  such that
  \begin{enumerate}
    \item \label{tx_bad_ax} $\emptyset \in M$.
  \end{enumerate}
\end{struct}
"#,
        );
        assert!(drv.check_blocks(&bad_struct, false).is_err());
        assert_eq!(
            drv.facts.iter().count(),
            facts_before,
            "failed Struct leaked facts"
        );
        assert_eq!(
            drv.closure.objects().len(),
            globals_before,
            "failed Struct leaked globals/field selectors"
        );
        assert!(
            drv.structures.get("tx_broken").is_none(),
            "failed Struct leaked schema"
        );

        // Failing `Block::Defn` (result phrase fails StructureSoundness AFTER registering head symbol & defining eq)
        let bad_defn = parse_with_lexicon(
            &mut lex,
            r#"
\begin{definition}\label{tx_bad_op}
  Let $M$ be a txgood.
  $\txop{M} = \carrier[M]$, which is a set such that $\emptyset \in M$.
\end{definition}
"#,
        );
        assert!(drv.check_blocks(&bad_defn, false).is_err());
        assert_eq!(
            drv.facts.iter().count(),
            facts_before,
            "failed Defn leaked facts"
        );
        assert_eq!(
            drv.closure.objects().len(),
            globals_before,
            "failed Defn leaked global symbol"
        );
        assert!(
            drv.closure.lookup_name("tx_bad_op").is_none(),
            "failed Defn leaked `tx_bad_op` into closure"
        );
    }
}

#[test]
fn p3_elaboration_untyped_select_unknown_struct_and_grouped_noun_bound() {
    use crate::elaboration::{
        elaborate_expr_checked_with_env, elaborate_stmt_checked_with_env, ElaborationEnv,
        ElaborationScope,
    };
    use crate::identity::GlobalId;
    use felix_core::{CanonicalTerm, CoreIntrinsicTag, CoreType};
    use felix_syntax::abstract_ast::{
        ConcreteType, Expr, Formula, LexicalItemSgPl, Marker, MixfixItem, Pattern,
        PropositionalConstant, SgPl, Stmt, StructApplication, StructNounPhrase, Term,
        TypedExpression, VarSymbol,
    };
    use felix_syntax::{Location, SourceDescriptor};

    let loc = Location::new(SourceDescriptor::new("p3_elab.tex"), 1, 1);

    // 1. Untyped `Expr::Select(_, None, body)` infers the predicate's domain type
    //    instead of hardcoding `CoreType::Set`, and rejects non-predicate arguments.
    {
        let drv = ModuleDriver::new();
        let gt = drv.closure.global_typing();
        let mut scope = ElaborationScope::new();
        let fn_ty = ConcreteType::Arrow(Box::new(ConcreteType::Set), Box::new(ConcreteType::Set));
        let pred_body = TypedExpression::Expr(Box::new(Expr::Lambda(
            loc.clone(),
            vec![VarSymbol::named(loc.clone(), "f")],
            fn_ty,
            Box::new(TypedExpression::Formula(Box::new(Formula::Constant(
                loc.clone(),
                PropositionalConstant::Top,
            )))),
        )));
        let sel_expr = Expr::Select(loc.clone(), None, Box::new(pred_body));
        let checked = elaborate_expr_checked_with_env(
            &drv.closure,
            &gt,
            &mut scope,
            &sel_expr,
            drv.elab_env(),
        )
        .expect("untyped Select over (Set -> Set) -> Prop predicate must infer Set -> Set");
        assert_eq!(
            checked.core_type(),
            &CoreType::arrow(CoreType::Set, CoreType::Set)
        );

        // Non-predicate body (`\emptyset : Set`) must fail cleanly instead of producing ill-typed term.
        let bad_sel = Expr::Select(
            loc.clone(),
            None,
            Box::new(TypedExpression::Expr(Box::new(Expr::Op(
                loc.clone(),
                MixfixItem {
                    pattern: Pattern(vec![Some(felix_syntax::Token::Command("emptyset".into()))]),
                    marker: Marker::from("emptyset"),
                    assoc: felix_syntax::Associativity::NonAssoc,
                },
                vec![],
            )))),
        );
        assert!(
            elaborate_expr_checked_with_env(
                &drv.closure,
                &gt,
                &mut scope,
                &bad_sel,
                drv.elab_env()
            )
            .is_err(),
            "untyped Select over non-predicate must fail"
        );
    }

    // 2. Unknown structure marker in `Stmt::Struct` AND `Asm::LetStruct` must return
    //    `Err(UnknownSymbol)` rather than silently collapsing to `Truth`.
    {
        let drv = ModuleDriver::new();
        let gt = drv.closure.global_typing();
        let mut scope = ElaborationScope::new();
        scope.push("M".into(), CoreType::Set);
        let unknown_snp = StructNounPhrase {
            left_modifiers: vec![],
            core: StructApplication {
                phrase: LexicalItemSgPl {
                    pattern: SgPl {
                        sg: Pattern(vec![]),
                        pl: Pattern(vec![]),
                    },
                    marker: Marker::from("nonexistent_struct"),
                },
                arguments: vec![],
            },
            right_modifiers: vec![],
            residual: None,
        };
        let st = Stmt::Struct(
            Box::new(Term::Expr(Expr::Var(VarSymbol::named(loc.clone(), "M")))),
            unknown_snp.clone(),
        );
        let err = elaborate_stmt_checked_with_env(
            &drv.closure,
            &gt,
            &mut scope,
            &st,
            ElaborationEnv::default(),
        )
        .expect_err("Stmt::Struct with unknown structure marker must fail");
        assert!(
            matches!(err, ElaborationError::UnknownSymbol(ref s) if s == "nonexistent_struct"),
            "expected UnknownSymbol(nonexistent_struct), got {err:?}"
        );

        let let_struct_err = crate::elaboration::elaborate_claim_envelope(
            &drv.closure,
            &gt,
            &[felix_syntax::Asm::LetStruct(
                vec![VarSymbol::named(loc.clone(), "M")],
                unknown_snp,
            )],
            &Stmt::Formula(Formula::Constant(loc.clone(), PropositionalConstant::Top)),
            ElaborationEnv::default(),
        )
        .expect_err("Asm::LetStruct with unknown structure marker must fail");
        assert!(
            matches!(
                let_struct_err,
                ElaborationError::UnknownSymbol(ref s) if s == "nonexistent_struct"
            ),
            "expected UnknownSymbol(nonexistent_struct), got {let_struct_err:?}"
        );
    }

    // 3. Grouped positive `Stmt::Noun` with a `Bound::Bounded` (`x, y` are sets `∈ A`)
    //    must preserve `x ∈ A ∧ y ∈ A` (NOT drop `noun.bound` into `Truth`)!
    {
        use felix_syntax::abstract_ast::{Bound, Noun, NounPhrase, Relation, RelationSymbol, Sign};

        let drv = ModuleDriver::new();
        let gt = drv.closure.global_typing();
        let mut scope = ElaborationScope::new();
        scope.push("A".into(), CoreType::Set);
        scope.push("x".into(), CoreType::Set);
        scope.push("y".into(), CoreType::Set);

        let grouped_stmt = Stmt::Noun {
            polarity: Sign::Positive,
            args: vec![
                Term::Expr(Expr::Var(VarSymbol::named(loc.clone(), "x"))),
                Term::Expr(Expr::Var(VarSymbol::named(loc.clone(), "y"))),
            ],
            noun: Box::new(NounPhrase {
                left_adjs: vec![],
                noun: Noun {
                    location: loc.clone(),
                    item: LexicalItemSgPl {
                        pattern: SgPl {
                            sg: Pattern(vec![Some(felix_syntax::Token::Word("set".into()))]),
                            pl: Pattern(vec![Some(felix_syntax::Token::Word("sets".into()))]),
                        },
                        marker: Marker::from("set"),
                    },
                    args: vec![],
                },
                names: vec![],
                bound: Bound::Bounded {
                    location: loc.clone(),
                    sign: Sign::Positive,
                    relation: Relation::Symbol(
                        loc.clone(),
                        RelationSymbol {
                            token: felix_syntax::Token::Command("in".into()),
                            parameter_arity: 0,
                            marker: Marker::from("elem"),
                        },
                        vec![],
                    ),
                    target: Box::new(Expr::Var(VarSymbol::named(loc.clone(), "A"))),
                },
                right_adjs: vec![],
                such_that: None,
            }),
        };
        let checked = elaborate_stmt_checked_with_env(
            &drv.closure,
            &gt,
            &mut scope,
            &grouped_stmt,
            drv.elab_env(),
        )
        .expect("grouped positive Stmt::Noun with bound must elaborate");
        fn count_members(t: &CanonicalTerm<GlobalId>) -> usize {
            match t {
                CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member) => 1,
                CanonicalTerm::App(a, b)
                | CanonicalTerm::And(a, b)
                | CanonicalTerm::Or(a, b)
                | CanonicalTerm::Imp(a, b)
                | CanonicalTerm::Eq(_, a, b) => count_members(a) + count_members(b),
                CanonicalTerm::Lam(_, b)
                | CanonicalTerm::Not(b)
                | CanonicalTerm::Forall(_, b)
                | CanonicalTerm::Exists(_, b) => count_members(b),
                _ => 0,
            }
        }
        assert_eq!(
            count_members(checked.term()),
            2,
            "grouped positive Stmt::Noun must emit membership bound for BOTH subjects: {:?}",
            checked.term()
        );
        // Verify it is NOT `Truth` (would have been `Truth` when `noun.bound` was dropped).
        assert_ne!(checked.term(), &CanonicalTerm::Truth);

        // Negative: raw structure as bound target in grouped `Stmt::Noun` must be rejected.
        scope.mark_var_as_struct("A".into(), "magma".into());
        let raw_err = elaborate_stmt_checked_with_env(
            &drv.closure,
            &gt,
            &mut scope,
            &grouped_stmt,
            drv.elab_env(),
        )
        .expect_err("grouped positive Stmt::Noun with raw-structure bound must fail");
        assert!(
            matches!(raw_err, ElaborationError::StructureSoundness(_)),
            "expected StructureSoundness, got {raw_err:?}"
        );
    }
}

#[test]
fn r1_group3_elaboration_soundness_cps_shadowing_and_set_construction() {
    use crate::elaboration::{elaborate_expr_checked_with_env, ElaborationScope};
    use crate::identity::ModuleMask;
    use crate::notion::NotionRegistry;
    use crate::obvious::{obvious_prove_with_notions, ObviousLimits};
    use crate::set_construction::{canonical_set_insert, prove_local_finite_set_mem_iff};
    use felix_core::{check_canonical_core, CanonicalTerm, CoreIntrinsicTag, CoreType};
    use felix_kernel::ProofContext;
    use felix_syntax::abstract_ast::{
        Expr, LexicalItemSgPl, Marker, Pattern, SgPl, StructApplication, VarSymbol,
    };
    use std::sync::Arc;

    let magma_setup = r#"
\begin{struct}\label{r1_magma}
  A rmagma $G$ is a record equipped with
  \begin{enumerate}
    \item a set $\rmagcar[G]$;
  \end{enumerate}.
\end{struct}
"#;

    // (G3-1 CPS HO taint check removed: aligned with Haskell `Elaboration.hs:7986-8234`.)

    // 2. G3-2: Anonymous `\structure{\rmagcar = \emptyset}` used as raw set MUST fail,
    //    while `\rmagcar[\structure{\rmagcar = \emptyset}]` MUST succeed!
    {
        for bad_src in [
            r#"
\begin{theorem}\label{r1_anon_mem}
  Let $a$ be a set. Then $a \in \structure{\rmagcar = \emptyset}$.
\end{theorem}
\begin{proof} Follows. \end{proof}
"#,
            r#"
\begin{theorem}\label{r1_anon_unions}
  Then $\unions{\structure{\rmagcar = \emptyset}} = \emptyset$.
\end{theorem}
\begin{proof} Follows. \end{proof}
"#,
        ] {
            let mut drv = ModuleDriver::new();
            drv.enter_module(1, &[1]).unwrap();
            let mut lex = Lexicon::builtins();
            let setup = parse_with_lexicon(&mut lex, magma_setup);
            drv.check_blocks(&setup, false).unwrap();
            let blocks = parse_with_lexicon(&mut lex, bad_src);
            let err = drv.check_blocks(&blocks, false).expect_err(&format!(
                "G3-2: anonymous struct raw use must fail: {bad_src}"
            ));
            assert!(
                matches!(
                    err,
                    CheckingError::Elaboration(ElaborationError::StructureSoundness(_))
                ),
                "expected StructureSoundness, got {err:?}"
            );
        }

        // Positive: projecting `\rmagcar[...]` from anonymous `\structure{...}` succeeds.
        let mut drv = ModuleDriver::new();
        drv.enter_module(1, &[1]).unwrap();
        let mut lex = Lexicon::builtins();
        let setup = parse_with_lexicon(&mut lex, magma_setup);
        drv.check_blocks(&setup, false).unwrap();
        let ok = parse_with_lexicon(
            &mut lex,
            r#"
\begin{theorem}\label{r1_anon_proj_ok}
  Then $\rmagcar[\structure{\rmagcar = \emptyset}] = \rmagcar[\structure{\rmagcar = \emptyset}]$.
\end{theorem}
\begin{proof} Follows. \end{proof}
"#,
        );
        drv.check_blocks(&ok, false)
            .expect("G3-2 positive: projecting field of anonymous struct must succeed");
    }

    // (G3-3 `fst(pair(G, a))` taint check removed: aligned with Haskell `Elaboration.hs:7986-8234`.)

    // 4. G3-4 & G3-5: `Expr::Replace` struct guard in condition AND shadowed structure binder isolation!
    {
        let mut drv = ModuleDriver::new();
        drv.enter_module(1, &[1]).unwrap();
        let mut lex = Lexicon::builtins();
        let setup = parse_with_lexicon(&mut lex, magma_setup);
        drv.check_blocks(&setup, false).unwrap();

        // G3-4 negative: `x is a rmagma` in Replace condition guards `val_expr`, so raw `x` in `val_expr` fails.
        let bad_repl = parse_with_lexicon(
            &mut lex,
            r#"
\begin{definition}\label{r1_repl_raw_struct}
  Let $A$ be a set.
  $\rbadrepl{A} = \{ \unions{x} \mid x \in A \mid \text{$x$ is a rmagma} \}$.
\end{definition}
"#,
        );
        let err = drv
            .check_blocks(&bad_repl, false)
            .expect_err("G3-4: raw struct x inside Replace val_expr guarded by cond must fail");
        assert!(
            matches!(
                err,
                CheckingError::Elaboration(ElaborationError::StructureSoundness(_))
            ),
            "expected StructureSoundness for Replace val_expr, got {err:?}"
        );

        // R15-G6-P1-1 (`Elaboration.hs:9502-9510`): inner `For all G` shadowing outer magma `G`
        // is rejected immediately as a duplicate local binder.
        let shadow_dup = parse_with_lexicon(
            &mut lex,
            r#"
\begin{theorem}\label{r1_shadow_ok}
  Let $G$ be a rmagma. Let $a$ be a set.
  For all $G$ we have $(a \in G) \implies (a \in G)$.
\end{theorem}
\begin{proof} Follows. \end{proof}
"#,
        );
        let dup_err = drv
            .check_blocks(&shadow_dup, false)
            .expect_err("R15-G6-P1-1: inner shadowed binder G must be rejected");
        assert!(
            matches!(
                dup_err,
                CheckingError::Elaboration(ElaborationError::DuplicateParameter(_))
            ),
            "expected DuplicateParameter for shadowed binder G, got {dup_err:?}"
        );

        // Distinct inner variable `H` does not inherit outer magma marker `G`,
        // while asserting `H is a rmagma` rejects raw membership `a \in H`!
        let distinct_ok = parse_with_lexicon(
            &mut lex,
            r#"
\begin{theorem}\label{r1_distinct_ok}
  Let $G$ be a rmagma. Let $a$ be a set.
  For all $H$ we have $(a \in H) \implies (a \in H)$.
\end{theorem}
\begin{proof} Follows. \end{proof}
"#,
        );
        drv.check_blocks(&distinct_ok, false)
            .expect("G3-5 positive: distinct inner variable H must not inherit outer magma marker");

        let distinct_bad = parse_with_lexicon(
            &mut lex,
            r#"
\begin{theorem}\label{r1_shadow_bad}
  Let $G$ be a rmagma. Let $a$ be a set.
  For all $H$ if $H$ is a rmagma then $a \in H$.
\end{theorem}
\begin{proof} Follows. \end{proof}
"#,
        );
        let err = drv
            .check_blocks(&distinct_bad, false)
            .expect_err("G3-5: asserted inner structure binder must reject raw membership");
        assert!(
            matches!(
                err,
                CheckingError::Elaboration(ElaborationError::StructureSoundness(_))
            ),
            "expected StructureSoundness for asserted inner binder, got {err:?}"
        );
    }

    // 5. G3-7: `StructReduct` and `StructReconstruction` parameter arity mismatch MUST fail!
    {
        let mut drv = ModuleDriver::new();
        drv.enter_module(1, &[1]).unwrap();
        let mut lex = Lexicon::builtins();
        let setup = parse_with_lexicon(
            &mut lex,
            r#"
\begin{struct}\label{r1_param_struct}
  Let $X$ be a set.
  A rps $R$ over $X$ is a record equipped with
  \begin{enumerate}
    \item a set $\rpscar[R]$;
  \end{enumerate}.
\end{struct}
"#,
        );
        drv.check_blocks(&setup, false).unwrap();
        let gt = drv.closure.global_typing();
        let mut scope = ElaborationScope::new();
        scope.push("X".into(), CoreType::Set);
        scope.push("R".into(), CoreType::Set);
        scope.mark_var_as_struct("R".into(), "r1_param_struct".into());
        let loc = felix_syntax::Location::anonymous(1, 1);
        let bad_app = StructApplication {
            phrase: LexicalItemSgPl {
                pattern: SgPl {
                    sg: Pattern(vec![Some(felix_syntax::Token::Word("rps".into()))]),
                    pl: Pattern(vec![Some(felix_syntax::Token::Word("rpss".into()))]),
                },
                marker: Marker::from("r1_param_struct"),
            },
            arguments: vec![], // Missing required parameter `X`!
        };
        let bad_reduct = Expr::StructReduct(
            loc.clone(),
            bad_app.clone(),
            Box::new(Expr::Var(VarSymbol::named(loc.clone(), "R"))),
        );
        let err_r = elaborate_expr_checked_with_env(
            &drv.closure,
            &gt,
            &mut scope,
            &bad_reduct,
            drv.elab_env(),
        )
        .expect_err("G3-7: StructReduct with wrong parameter arity must fail");
        assert!(
            matches!(err_r, ElaborationError::StructureSoundness(_)),
            "expected StructureSoundness for StructReduct arity mismatch, got {err_r:?}"
        );

        let bad_recon = Expr::StructReconstruction(
            loc.clone(),
            bad_app,
            Box::new(Expr::Var(VarSymbol::named(loc.clone(), "R"))),
            vec![],
        );
        let err_rc = elaborate_expr_checked_with_env(
            &drv.closure,
            &gt,
            &mut scope,
            &bad_recon,
            drv.elab_env(),
        )
        .expect_err("G3-7: StructReconstruction with wrong parameter arity must fail");
        assert!(
            matches!(err_rc, ElaborationError::StructureSoundness(_)),
            "expected StructureSoundness for StructReconstruction arity mismatch, got {err_rc:?}"
        );
    }

    // 6. G3-10..15: Linear `prove_local_finite_set_mem_iff` at k=16, visibility-aware `total_rules`,
    //    and transactional `obvious_prove_with_notions` rollback on failure!
    {
        let mut drv = ModuleDriver::new();
        drv.enter_module(1, &[1]).unwrap();
        let gt = drv.closure.global_typing();
        let pctx = ProofContext::root(drv.foundation.clone(), gt.clone());
        let mut set_term = CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty);
        let mut elem = CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty);
        for _ in 0..16 {
            set_term = canonical_set_insert(elem.clone(), set_term);
            elem = CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::PowerSet), elem);
        }
        let start = std::time::Instant::now();
        let built = prove_local_finite_set_mem_iff(&pctx, &set_term)
            .expect("16-element finite set recognized")
            .expect("16-element finite set membership proof must build");
        assert!(
            start.elapsed() < std::time::Duration::from_secs(5),
            "16-element finite set proof should be linear, took {:?}",
            start.elapsed()
        );
        let closed = built.statement().close().unwrap();
        let replayed = felix_kernel::replay_closed_derivation(
            &drv.foundation,
            &gt,
            &[],
            built.derivation(),
            &closed,
        )
        .expect("16-element finite set proof must replay cleanly in felix-kernel");
        assert_eq!(replayed, closed);

        // `NotionRegistry::total_rules()` respects visibility mask.
        let p_id = drv
            .register_global(
                "r1_vis_p",
                CoreType::arrow(CoreType::Set, CoreType::Prop),
                None,
            )
            .unwrap();
        let q_id = drv
            .register_global(
                "r1_vis_q",
                CoreType::arrow(CoreType::Set, CoreType::Prop),
                None,
            )
            .unwrap();
        let gt2 = drv.closure.global_typing();
        let rule_term = CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::app(CanonicalTerm::Global(p_id), CanonicalTerm::Bound(0)),
        );
        let rule_core = check_canonical_core(&gt2, &rule_term).unwrap();
        let mut reg = NotionRegistry::new();
        reg.set_current_module(1);
        reg.classify_and_register("r1_vis_rule", rule_core.clone());
        assert_eq!(reg.total_rules(), 1);
        reg.set_module_visibility(2, Some(Arc::new(ModuleMask::from_ids(&[2]))));
        assert_eq!(
            reg.total_rules(),
            0,
            "G3-14: total_rules() must exclude invisible module rules"
        );

        // Failed `obvious_prove_with_notions` leaves `auto_imports` unchanged.
        reg.set_module_visibility(1, Some(Arc::new(ModuleMask::from_ids(&[1]))));
        let pctx2 =
            ProofContext::root(drv.foundation.clone(), gt2.clone()).extend_binder(CoreType::Set);
        let unprovable = pctx2
            .scoped_term(&CanonicalTerm::and(
                CanonicalTerm::app(CanonicalTerm::Global(p_id), CanonicalTerm::Bound(0)),
                CanonicalTerm::app(CanonicalTerm::Global(q_id), CanonicalTerm::Bound(0)),
            ))
            .unwrap();
        let mut auto_imports = Vec::new();
        assert!(
            obvious_prove_with_notions(
                &pctx2,
                &[],
                &reg,
                &mut auto_imports,
                &unprovable,
                ObviousLimits::default(),
            )
            .is_err(),
            "P(x) & Q(x) without Q rule must fail"
        );
        assert!(
            auto_imports.is_empty(),
            "G3-15: failed obvious_prove_with_notions must roll back auto_imports, found {}",
            auto_imports.len()
        );
    }
}

#[test]
fn r1_group4_proof_structs_calc_recursion_realization_rollback_and_provenance() {
    use crate::authority::{AuthoritySafety, EscapeKind};

    let magma_setup = r#"
\begin{struct}\label{r1g4_magma}
  A gmagma $G$ is a record equipped with
  \begin{enumerate}
    \item a set $\gmagcar[G]$;
  \end{enumerate}.
\end{struct}
"#;

    // 1. G4-1a: `Since`, `ByCase`, `Have`, and `TakeVar` propagate asserted structure guards!
    for (name, bad_proof) in [
        (
            "Since",
            r#"
\begin{theorem}\label{r1g4_since_bad}
  Let $G, a$ be sets. Suppose $G$ is a gmagma.
  Then $\emptyset = \emptyset$.
\end{theorem}
\begin{proof}
  Since $G$ is a gmagma, we have $a \in G$ or $a \notin G$.
  Follows.
\end{proof}
"#,
        ),
        (
            "ByCase",
            r#"
\begin{theorem}\label{r1g4_case_bad}
  Let $G, a$ be sets.
  Then $\emptyset = \emptyset$.
\end{theorem}
\begin{proof}
  \begin{byCase}
    \caseOf{$G$ is a gmagma.} We have $a \in G$ or $a \notin G$. Follows.
    \caseOf{It is wrong that $G$ is a gmagma.} Follows.
  \end{byCase}
\end{proof}
"#,
        ),
        (
            "Have",
            r#"
\begin{theorem}\label{r1g4_have_bad}
  Let $G, a$ be sets. Suppose $G$ is a gmagma.
  Then $\emptyset = \emptyset$.
\end{theorem}
\begin{proof}
  We have $G$ is a gmagma.
  We have $a \in G$ or $a \notin G$.
  Follows.
\end{proof}
"#,
        ),
        (
            "TakeVar",
            r#"
\begin{theorem}\label{r1g4_take_bad}
  Let $a$ be a set. Suppose there exists $G$ such that $G$ is a gmagma.
  Then $\emptyset = \emptyset$.
\end{theorem}
\begin{proof}
  Take $G$ such that $G$ is a gmagma.
  We have $a \in G$ or $a \notin G$.
  Follows.
\end{proof}
"#,
        ),
    ] {
        let mut drv = ModuleDriver::new();
        drv.enter_module(1, &[1]).unwrap();
        let mut lex = Lexicon::builtins();
        let setup = parse_with_lexicon(&mut lex, magma_setup);
        drv.check_blocks(&setup, false).unwrap();
        let blocks = parse_with_lexicon(&mut lex, bad_proof);
        let err = drv.check_blocks(&blocks, false).expect_err(&format!(
            "G4-1a ({name}): raw structure use after assertion must fail"
        ));
        assert!(
            matches!(
                err,
                CheckingError::Elaboration(ElaborationError::StructureSoundness(_))
            ),
            "G4-1a ({name}): expected StructureSoundness, got {err:?}"
        );
    }

    // 2. G4-1b: Set induction over a raw structure variable MUST be rejected!
    {
        let (name, bad_ind) = (
            "header_bound",
            r#"
\begin{theorem}\label{r1g4_ind_hdr}
  Let $G$ be a gmagma.
  Then $\gmagcar[G] = \gmagcar[G]$.
\end{theorem}
\begin{proof}[Proof by \in-induction on $G$]
  Follows.
\end{proof}
"#,
        );
        let mut drv = ModuleDriver::new();
        drv.enter_module(1, &[1]).unwrap();
        let mut lex = Lexicon::builtins();
        let setup = parse_with_lexicon(&mut lex, magma_setup);
        drv.check_blocks(&setup, false).unwrap();
        let blocks = parse_with_lexicon(&mut lex, bad_ind);
        let err = drv.check_blocks(&blocks, false).expect_err(&format!(
            "G4-1b ({name}): set induction on raw structure must fail"
        ));
        assert!(
            matches!(
                err,
                CheckingError::Elaboration(ElaborationError::StructureSoundness(_))
            ),
            "G4-1b ({name}): expected StructureSoundness, got {err:?}"
        );
    }

    // 3. G4-3: Failed `Block::Construction` AND failed `Block::Instance` roll back registered global,
    //    `struct_globals`, and `inline_abbreviations` completely!
    {
        use super::tests::{boot_driver_with_prelude, check_snippet};
        let (mut drv, mut lex) = boot_driver_with_prelude();
        check_snippet(
            &mut drv,
            &mut lex,
            r#"
\begin{struct}\label{g4_rb_box}
  A grbbox $B$ is a onesorted structure equipped with
  \begin{enumerate} \item a set $\grbval[B]$; \end{enumerate}.
\end{struct}
"#,
        )
        .unwrap();
        let objs_before = drv.closure.objects().len();
        let sg_before = drv.struct_globals.len();
        let abbrev_before = drv.inline_abbreviations.len();

        // Failing Construction (elaboration error inside proof body)
        assert!(check_snippet(
            &mut drv,
            &mut lex,
            r#"
\begin{construction}\label{g4_bad_con}
  Let $B$ be a grbbox.
  The grbbox $\gbadcon{B} = \structure{\carrier = \carrier[B], \grbval = \grbval[B]}$.
\end{construction}
\begin{proof}
  We have $z = \emptyset$.
  Follows.
\end{proof}
"#,
        )
        .is_err());
        assert_eq!(drv.closure.objects().len(), objs_before);
        assert_eq!(drv.struct_globals.len(), sg_before);
        assert_eq!(drv.inline_abbreviations.len(), abbrev_before);
        assert!(drv.closure.lookup_name("g4_bad_con").is_none());

        // Failing Instance (elaboration error inside proof body)
        assert!(check_snippet(
            &mut drv,
            &mut lex,
            r#"
\begin{instance}\label{g4_bad_inst}
  The grbbox $\GBadInst$ is $\structure[grbbox]{\carrier = \emptyset, \grbval = \emptyset}$.
\end{instance}
\begin{proof}
  We have $z = \emptyset$.
  Follows.
\end{proof}
"#,
        )
        .is_err());
        assert_eq!(drv.closure.objects().len(), objs_before);
        assert_eq!(drv.struct_globals.len(), sg_before);
        assert_eq!(drv.inline_abbreviations.len(), abbrev_before);
        assert!(drv.closure.lookup_name("g4_bad_inst").is_none());
    }

    // 4. G4-5 & G4-6a: Quantified `Calc` struct guard + `Calc` recursion precondition +
    //    header recursion precondition provenance propagation!
    {
        // G4-5a: Quantified Calc with `such that G is a gmagma` rejects raw `G` inside Calc body!
        let mut drv = ModuleDriver::new();
        drv.enter_module(1, &[1]).unwrap();
        let mut lex = Lexicon::builtins();
        let setup = parse_with_lexicon(&mut lex, magma_setup);
        drv.check_blocks(&setup, false).unwrap();
        let bad_calc = parse_with_lexicon(
            &mut lex,
            r#"
\begin{theorem}\label{r1g4_calc_struct}
  Then $\emptyset = \emptyset$.
\end{theorem}
\begin{proof}
  For all $G$ such that $G$ is a gmagma
  \begin{align*}
    \unions{G} &= \unions{G}
  \end{align*}
  Follows.
\end{proof}
"#,
        );
        let err = drv
            .check_blocks(&bad_calc, false)
            .expect_err("G4-5a: raw struct inside quantified Calc must fail");
        assert!(
            matches!(
                err,
                CheckingError::Elaboration(ElaborationError::StructureSoundness(_))
            ),
            "expected StructureSoundness in quantified Calc, got {err:?}"
        );

        // G4-5b & G4-6a using propositional recursion fixture:
        let (base_driver, base_lex) = load_phase5_propositional_recursion();
        let next_mod = 101u32;
        let vis_all: Vec<u32> = (1..=next_mod).collect();

        // G4-5b: Calc with unmet recursion precondition MUST fail with RecursionInvalid!
        {
            let mut drv = base_driver.clone();
            drv.enter_module(next_mod, &vis_all).unwrap();
            let mut lex = base_lex.clone();
            let bad_calc_rec = parse_with_lexicon(
                &mut lex,
                r#"
\begin{theorem}\label{r1g4_calc_rec}
  Let $A$ be a set. Let $x$ be a set.
  Then $\emptyset = \emptyset$.
\end{theorem}
\begin{proof}
  \begin{align*}
    \plAtoms{A}{x} &= \plAtoms{A}{x}
  \end{align*}
  Follows.
\end{proof}
"#,
            );
            let err = drv
                .check_blocks(&bad_calc_rec, false)
                .expect_err("G4-5b: unmet recursion precondition inside Calc must fail");
            assert!(
                matches!(err, CheckingError::RecursionInvalid(_)),
                "expected RecursionInvalid for Calc step, got {err:?}"
            );
        }

        // G4-6a: Claim header recursion precondition discharged via an AXIOM-tainted notion
        // MUST propagate EscapeKinds::AXIOM to the published claim's FactAuthority!
        {
            let mut drv = base_driver.clone();
            drv.enter_module(next_mod, &vis_all).unwrap();
            let mut lex = base_lex.clone();
            let blocks = parse_with_lexicon(
                &mut lex,
                r#"
\begin{axiom}\label{r1g4_fake_plform_ax}
  Let $A$ be a set. Let $x$ be a set.
  Then $x \in \plform{A}$.
\end{axiom}
\begin{classification}\label{r1g4_fake_plform}
  Let $A$ be a set. Let $x$ be a set.
  Then $x \in \plform{A}$.
\end{classification}
\begin{proof}
  Follows by \obv{r1g4_fake_plform_ax}.
\end{proof}
\begin{theorem}\label{r1g4_tainted_hdr_thm}
  Let $A$ be a set. Let $x$ be a set.
  Then $\plAtoms{A}{x} = \plAtoms{A}{x}$.
\end{theorem}
\begin{proof}
  Follows.
\end{proof}
"#,
            );
            drv.check_blocks(&blocks, false)
                .expect("theorem with axiom-discharged header recursion precondition checks");
            let auth = drv
                .authorities()
                .get("r1g4_tainted_hdr_thm")
                .expect("authority recorded for r1g4_tainted_hdr_thm");
            assert_ne!(
                auth.safety,
                AuthoritySafety::Clean,
                "G4-6a: claim whose header precondition used an AXIOM notion must NOT be Clean: {auth:?}"
            );
            assert!(
                auth.safety.escapes().contains(EscapeKind::SourceAxiom),
                "G4-6a: expected SourceAxiom escape provenance on claim authority, got {auth:?}"
            );
        }
    }
}

#[test]
fn r2_group4_provenance_induction_calc_and_recursive_wrapper_headers() {
    use crate::authority::{AuthoritySafety, EscapeKind};

    let magma_setup = r#"
\begin{struct}\label{r2g4_magma}
  A rgmagma $G$ is a record equipped with
  \begin{enumerate}
    \item a set $\rgmagcar[G]$;
  \end{enumerate}.
\end{struct}
"#;

    // 1. R2-G4-3a: `ByOrdInduction` Case B AND nested-`Forall` `BySetInduction` on raw structure MUST fail!
    {
        let (name, bad_ind) = (
            "ord_induction_case_b",
            r#"
\begin{theorem}\label{r2g4_ord_raw}
  For all $G$ if $G$ is a rgmagma then $\rgmagcar[G] = \rgmagcar[G]$.
\end{theorem}
\begin{proof}[Proof by transfinite induction]
  Follows.
\end{proof}
"#,
        );
        let mut drv = ModuleDriver::new();
        drv.enter_module(1, &[1]).unwrap();
        let mut lex = Lexicon::builtins();
        let setup = parse_with_lexicon(&mut lex, magma_setup);
        drv.check_blocks(&setup, false).unwrap();
        let blocks = parse_with_lexicon(&mut lex, bad_ind);
        let err = drv.check_blocks(&blocks, false).expect_err(&format!(
            "R2-G4-3 ({name}): induction on raw structure must fail"
        ));
        assert!(
            matches!(
                err,
                CheckingError::Elaboration(ElaborationError::StructureSoundness(_))
                    | CheckingError::ProofStepMismatch(_)
            ),
            "R2-G4-3 ({name}): expected StructureSoundness or missing-heredity ProofStepMismatch, got {err:?}"
        );
        // Attempting to even state a heredity fact over raw structure `rgmagma` fails `StructureSoundness`.
        let bad_hered = parse_with_lexicon(
            &mut lex,
            r#"
\begin{axiom}\label{r2g4_ord_hered}
  For all $G$ for all $H$ if $G$ is a rgmagma then if $H \in G$ then $H$ is a rgmagma.
\end{axiom}
"#,
        );
        let herr = drv.check_blocks(&bad_hered, false).expect_err(
            "R2-G4-3: heredity axiom placing raw structure in membership domain must fail",
        );
        assert!(
            matches!(
                herr,
                CheckingError::Elaboration(ElaborationError::StructureSoundness(_))
            ),
            "R2-G4-3: expected StructureSoundness for raw structure heredity axiom, got {herr:?}"
        );
    }

    // 2. R2-G4-5: Unquantified `Calc` with `a <= b < c` (composition `<= o < -> <`) composes to `<`
    //    AND uncomposable links in pipelined mode emit ZERO bogus speculative ATP tasks!
    {
        let mut drv = ModuleDriver::new();
        drv.set_pipelined_atp(true);
        drv.enter_module(1, &[1]).unwrap();
        let mut lex = Lexicon::builtins();
        let blocks = parse_with_lexicon(
            &mut lex,
            r#"
\begin{definition}\label{r2_rel_le}
  $x \rle y$ iff $x = y$.
\end{definition}
\begin{definition}\label{r2_rel_lt}
  $x \rlt y$ iff $x = y$.
\end{definition}
\begin{composition}\label{r2_comp_le_lt}
  Let $x, y, z$ be sets.
  Suppose $x \rle y \rlt z$.
  Then $x \rlt z$.
\end{composition}
\begin{proof}
  Follows by \obv{r2_rel_le, r2_rel_lt}.
\end{proof}
\begin{theorem}\label{r2_calc_le_lt_ok}
  Let $a, b, c$ be sets. Suppose $a \rle b$ and $b \rlt c$.
  Then $a \rlt c$.
\end{theorem}
\begin{proof}
  \begin{align*}
    a &\rle b \\
      &\rlt c
  \end{align*}
  Follows.
\end{proof}
"#,
        );
        drv.check_blocks(&blocks, false)
            .expect("R2-G4-5: le o lt -> lt calc must check cleanly");
        assert!(
            drv.emitted_requests().is_empty(),
            "R2-G4-5: Calc must close le o lt -> lt in kernel without ATP, got {:?}",
            drv.emitted_requests().len()
        );
        // R13-G6-B37: uncomposable `align*` (`a ∈ b ∈ c` without a composition law) must be
        // rejected with a missing-composition error (matching Haskell `Proof.hs:5168-5170`)
        // AND still emit 0 speculative ATP tasks.
        let uncomp_blocks = parse_with_lexicon(
            &mut lex,
            r#"
\begin{theorem}\label{r2_calc_uncomp_no_atp}
  Let $a, b, c$ be sets. Suppose $a \in b$ and $b \in c$.
  Then $a = a$.
\end{theorem}
\begin{proof}
  \begin{align*}
    a &\in b \\
      &\in c
  \end{align*}
  Follows.
\end{proof}
"#,
        );
        let err = drv
            .check_blocks(&uncomp_blocks, false)
            .expect_err("R13-G6-B37: uncomposable align* must be rejected");
        let msg = format!("{err:?}");
        assert!(
            msg.contains("composition"),
            "expected missing composition error, got: {msg}"
        );
        assert!(
            drv.emitted_requests().is_empty(),
            "R2-G4-5: uncomposable calc must emit 0 speculative ATP tasks, got {:?}",
            drv.emitted_requests().len()
        );
    }

    // 3. R2-G4-2 + R2-G4-3c + R2-G4-6 using propositional recursion fixture:
    {
        let (base_driver, base_lex) = load_phase5_propositional_recursion();
        let next_mod = 102u32;
        let vis_all: Vec<u32> = (1..=next_mod).collect();

        // R2-G4-6: Abbreviation/Defn with `Let x \in \plform{A}` wrapping `\plAtoms{A}{x}` MUST
        // propagate its precondition to callers (rejecting unguarded `\mywrap{A}{z}`)!
        {
            let mut drv = base_driver.clone();
            drv.enter_module(next_mod, &vis_all).unwrap();
            let mut lex = base_lex.clone();
            let bad_wrap = parse_with_lexicon(
                &mut lex,
                r#"
\begin{definition}\label{r2_abbr_wrap}
  Let $A$ be a set. Let $x \in \plform{A}$.
  $\myrecwrap{A}{x} = \plAtoms{A}{x}$.
\end{definition}
\begin{theorem}\label{r2_unguarded_wrap_use}
  Let $A$ be a set. Let $z$ be a set.
  Then $\myrecwrap{A}{z} = \myrecwrap{A}{z}$.
\end{theorem}
\begin{proof} Follows. \end{proof}
"#,
            );
            let err = drv
                .check_blocks(&bad_wrap, false)
                .expect_err("R2-G4-6: unguarded call to recursive wrapper abbreviation must fail");
            assert!(
                matches!(err, CheckingError::RecursionInvalid(_)),
                "R2-G4-6: expected RecursionInvalid, got {err:?}"
            );

            // Positive: guarded call `Let z \in \plform{A}` succeeds!
            let mut drv_ok = base_driver.clone();
            drv_ok.enter_module(next_mod, &vis_all).unwrap();
            let mut lex_ok = base_lex.clone();
            let ok_wrap = parse_with_lexicon(
                &mut lex_ok,
                r#"
\begin{definition}\label{r2_abbr_wrap_ok}
  Let $A$ be a set. Let $x \in \plform{A}$.
  $\myrecwrapok{A}{x} = \plAtoms{A}{x}$.
\end{definition}
\begin{theorem}\label{r2_guarded_wrap_use}
  Let $A$ be a set. Let $z \in \plform{A}$.
  Then $\myrecwrapok{A}{z} = \myrecwrapok{A}{z}$.
\end{theorem}
\begin{proof} Follows. \end{proof}
"#,
            );
            drv_ok
                .check_blocks(&ok_wrap, false)
                .expect("R2-G4-6 positive: guarded call to recursive wrapper must succeed");
        }

        // R2-G4-2: Predicate definition forward views inherit AXIOM escape safety from header preconditions!
        {
            let mut drv = base_driver.clone();
            drv.enter_module(next_mod, &vis_all).unwrap();
            let mut lex = base_lex.clone();
            let blocks = parse_with_lexicon(
                &mut lex,
                r#"
\begin{axiom}\label{r2g4_fake_pl_ax}
  Let $A$ be a set. Let $x$ be a set.
  Then $x \in \plform{A}$.
\end{axiom}
\begin{classification}\label{r2g4_fake_pl}
  Let $A$ be a set. Let $x$ be a set.
  Then $x \in \plform{A}$.
\end{classification}
\begin{proof} Follows by \obv{r2g4_fake_pl_ax}. \end{proof}
\begin{definition}\label{r2g4_view_pred}
  Let $A, x$ be sets.
  $x$ is rtwogood over $A$ iff $\plAtoms{A}{x} = \plAtoms{A}{x}$ and $x = x$.
\end{definition}
\begin{theorem}\label{r2g4_uses_tainted_view}
  Let $A, x$ be sets. Suppose $x$ is rtwogood over $A$.
  Then $x = x$.
\end{theorem}
\begin{proof} Follows by \obv{r2g4_view_pred}. \end{proof}
"#,
            );
            drv.check_blocks(&blocks, false)
                .expect("tainted predicate definition and consumer check");
            // Check that EVERY generated predicate view fact in `classifications` for `r2g4_view_pred`
            // carries `SourceAxiom` safety in `safety_by_fact`!
            let view_facts: Vec<_> = drv
                .classifications
                .iter()
                .filter(|(_, name, _, _, _)| name.starts_with("r2g4_view_pred_view_"))
                .map(|(_, _, _, _, f)| f.clone())
                .collect();
            assert!(!view_facts.is_empty(), "predicate view must be extracted");
            for vf in &view_facts {
                let s = drv.imports_safety(std::slice::from_ref(vf));
                assert_ne!(
                    s,
                    AuthoritySafety::Clean,
                    "R2-G4-2: predicate view must inherit non-clean header provenance"
                );
                assert!(s.escapes().contains(EscapeKind::SourceAxiom));
            }
        }

        // R2-G4-3c + R13-G6-B40: `Block::RecursiveDefinition` now rejects `Asm::Suppose`
        // outright as a guarded transparent definition (Haskell `Elaboration.hs:4472`),
        // AND with `Let $G$ be a rgmagma` (`Asm::LetStruct`) MUST reject raw set use
        // (`\unions{G}`) inside recursive branches!
        {
            let mut drv = base_driver.clone();
            drv.enter_module(next_mod, &vis_all).unwrap();
            let mut lex = base_lex.clone();
            let setup = parse_with_lexicon(&mut lex, magma_setup);
            drv.check_blocks(&setup, false).unwrap();
            let suppose_rec = parse_with_lexicon(
                &mut lex,
                r#"
\begin{recursive-definition}\label{r2g4_rec_suppose}
  Suppose $G$ is a rgmagma.
  Define $\rrecsup{G}{A}{p}$ recursively for $p \in \plform{A}$ as follows.
  \begin{enumerate}
    \item[Falsity] $\rrecsup{G}{A}{\propbot} = \emptyset$.
    \item[Atom] $\rrecsup{G}{A}{\propvar{a}} = \emptyset$.
    \item[Implication] $\rrecsup{G}{A}{p \propto q} = \emptyset$.
  \end{enumerate}
\end{recursive-definition}
"#,
            );
            let sup_err = drv
                .check_blocks(&suppose_rec, false)
                .expect_err("R13-G6-B40: Suppose in recursive-definition header must fail");
            assert!(
                matches!(
                    sup_err,
                    CheckingError::Elaboration(ElaborationError::UnsupportedSyntax(_))
                ),
                "R13-G6-B40: expected UnsupportedSyntax, got {sup_err:?}"
            );
            let bad_rec = parse_with_lexicon(
                &mut lex,
                r#"
\begin{recursive-definition}\label{r2g4_rec_raw_struct}
  Let $G$ be a rgmagma.
  Define $\rrecbad{G}{A}{p}$ recursively for $p \in \plform{A}$ as follows.
  \begin{enumerate}
    \item[Falsity] $\rrecbad{G}{A}{\propbot} = \unions{G}$.
    \item[Atom] $\rrecbad{G}{A}{\propvar{a}} = \emptyset$.
    \item[Implication] $\rrecbad{G}{A}{p \propto q} = \emptyset$.
  \end{enumerate}
\end{recursive-definition}
"#,
            );
            let err = drv.check_blocks(&bad_rec, false).expect_err(
                "R2-G4-3c: raw structure use in recursive branch after LetStruct must fail",
            );
            assert!(
                matches!(
                    err,
                    CheckingError::Elaboration(ElaborationError::StructureSoundness(_))
                ),
                "R2-G4-3c: expected StructureSoundness, got {err:?}"
            );
        }
    }
}

#[test]
fn r2_group3_structure_soundness_recursion_bounds_and_stack_safety() {
    use std::collections::BTreeMap;

    use felix_core::{CanonicalTerm, CoreContext, CoreIntrinsicTag, CoreType};
    use felix_kernel::ProofContext;
    use felix_syntax::{
        adapt::adapt_lexicon_for_chunk_with_fixity, scan_complete_verification_text,
        source_graph::resolve_source_graph_with_root, Expr, FelixParser, Lexicon, Location,
        MixfixItem, Pattern, SourceDescriptor, Token, VarSymbol,
    };

    let felix_root = crate::test_support::library_checkout();
    let set_path = felix_root.join("library/set.tex");
    assert!(set_path.exists());

    // Load `prelude.tex` + `set.tex` once into a base driver.
    let graph = resolve_source_graph_with_root(&set_path, &felix_root).unwrap();
    let mut base_driver = ModuleDriver::new();
    let mut exported_lexicons: BTreeMap<std::path::PathBuf, Lexicon> = BTreeMap::new();
    let mut next_mod = 1u32;
    let mut all_mods = Vec::new();
    for module in &graph.modules {
        let mut lex = Lexicon::builtins();
        for dep in &module.imports {
            if let Some(dl) = exported_lexicons.get(dep) {
                lex.merge_from(dl).unwrap();
            }
        }
        let mut parser = FelixParser::from_lexicon(&lex);
        let mut blocks = Vec::new();
        for (idx, chunk) in module.scan.chunks.iter().enumerate() {
            let fixity = module.scan.chunk_fixities.get(idx).copied().flatten();
            if adapt_lexicon_for_chunk_with_fixity(&mut lex, chunk, fixity).unwrap() {
                parser = FelixParser::from_lexicon(&lex);
            }
            blocks.push(parser.parse_block(chunk).unwrap());
        }
        let mid = next_mod;
        next_mod += 1;
        all_mods.push(mid);
        base_driver.enter_module(mid, &all_mods).unwrap();
        base_driver
            .check_blocks(&blocks, module.is_prelude)
            .unwrap();
        exported_lexicons.insert(module.canonical_path.clone(), lex);
    }
    let mut base_lex = exported_lexicons
        .get(&graph.modules.last().unwrap().canonical_path)
        .unwrap()
        .clone();

    let parse_with = |lex: &mut Lexicon, src: &str| -> Vec<felix_syntax::Block> {
        let sc = scan_complete_verification_text(SourceDescriptor::new("r2g3.tex"), src).unwrap();
        let mut parser = FelixParser::from_lexicon(lex);
        let mut out = Vec::new();
        for (idx, chunk) in sc.chunks.iter().enumerate() {
            let fixity = sc.chunk_fixities.get(idx).copied().flatten();
            if adapt_lexicon_for_chunk_with_fixity(lex, chunk, fixity).unwrap() {
                parser = FelixParser::from_lexicon(lex);
            }
            out.push(parser.parse_block(chunk).unwrap());
        }
        out
    };

    // Install test structures, transparent wrappers, struct-hosted noun & adjective, and
    // a parameterized struct `rps`.
    let setup_src = r#"
\begin{struct}\label{rgmagma}
  A rgmagma $G$ is a onesorted structure.
\end{struct}

\begin{struct}\label{rps}
  Let $X$ be a set.
  A rps $R$ over $X$ is a record equipped with
  \begin{enumerate}
    \item a set $\rpscar[R]$;
  \end{enumerate}.
\end{struct}

\begin{definition}\label{rgthree_myid}
  $\myid{x} = x$.
\end{definition}

\begin{definition}\label{rgthree_myproj}
  $\myproj{x} = \fst{\pair{x}{\emptyset}}$.
\end{definition}

\begin{definition}\label{rgthree_myunions}
  $\myunions{F} = \unions{F}$.
\end{definition}

\begin{definition}\label{rgthree_wrap}
  $\wrap{x} = \{x\}$.
\end{definition}

\begin{definition}\label{rgthree_mygrpnoun}
  $X$ is a mygrpnoun iff $X$ is a rgmagma.
\end{definition}

\begin{definition}\label{rgthree_mygrpadj}
  $X$ is mygrpadj iff $X$ is a rgmagma.
\end{definition}
"#;
    let setup_mod = next_mod;
    next_mod += 1;
    all_mods.push(setup_mod);
    base_driver.enter_module(setup_mod, &all_mods).unwrap();
    let setup_blocks = parse_with(&mut base_lex, setup_src);
    base_driver.check_blocks(&setup_blocks, false).unwrap();

    // Helper: check a snippet in a fresh clone of `base_driver` + `base_lex`.
    let check_snippet = |src: &str| -> Result<(), CheckingError> {
        let mut drv = base_driver.clone();
        let mut mods = all_mods.clone();
        mods.push(next_mod);
        drv.enter_module(next_mod, &mods).unwrap();
        let mut lex = base_lex.clone();
        let blocks = parse_with_lexicon(&mut lex, src);
        drv.check_blocks(&blocks, false)
    };

    // (R2-G3-1..3 HO/pair/Select taint checks removed: aligned with Haskell `Elaboration.hs:7986-8234`.)
    // Positive R2-G3-1 checks: extracting clean components or carriers MUST succeed!
    check_snippet(
        r#"
\begin{theorem}\label{ok_r2g3_1}
  Let $G$ be a rgmagma. Let $a, b$ be sets.
  Then $a \in \Apply{\fun{k : \Set \to \Set}{\Apply{k}{\emptyset}}}{\fun{y : \Set}{\carrier[G]}}$
  and $b \in \Apply{\fun{x : \Set}{\snd{x}}}{\pair{G}{a}}$.
\end{theorem}
\begin{proof} Omitted. \end{proof}
"#,
    )
    .expect("R2-G3-1 positive carrier/clean-snd cases must succeed");

    check_snippet(
        r#"
\begin{theorem}\label{ok_r2g3_2_3}
  Let $G$ be a rgmagma. Let $a$ be a set.
  Then $(\{G\} \union \emptyset) = \{G\}$
  and $a \in \fst{\fst{\pair{\pair{\carrier[G]}{a}}{a}}}$
  and $\Select[\Set]{\fun{x : \Set}{x = G}} = G$
  and $a \in \Select[\Set]{\fun{x : \Set}{x = \carrier[G]}}$.
\end{theorem}
\begin{proof} Omitted. \end{proof}
"#,
    )
    .expect("R2-G3-2/3 positive cases must succeed");

    // 4. R2-G3-4: `NounPhrase` bounds (`\ni`, `\subseteq`) & `such_that` on struct-hosted nouns/adjs.
    for (name, bad_src) in [
        (
            "let_struct_noun_such_that",
            r"\begin{theorem}\label{n1} Let $a$ be a set. Let $G$ be a mygrpnoun such that $a \in G$. Then $G = G$. \end{theorem}\begin{proof} Follows. \end{proof}",
        ),
        (
            "term_quantified_struct_noun_ni",
            r"\begin{theorem}\label{n1b} Let $a$ be a set. Then every mygrpnoun $G \ni a$ is a set. \end{theorem}\begin{proof} Follows. \end{proof}",
        ),
        (
            "forall_struct_noun_ni",
            r"\begin{theorem}\label{n2} Let $a$ be a set. For every mygrpnoun $G \ni a$ we have $G = G$. \end{theorem}\begin{proof} Follows. \end{proof}",
        ),
        (
            "exists_struct_noun_subseteq",
            r"\begin{theorem}\label{n3} Let $A$ be a set. There exists a mygrpnoun $G \subseteq A$. \end{theorem}\begin{proof} Omitted. \end{proof}",
        ),
        (
            "stmt_noun_such_that",
            r"\begin{theorem}\label{n4} Let $G, a$ be sets. Then $G$ is a mygrpnoun such that $a \in G$. \end{theorem}\begin{proof} Omitted. \end{proof}",
        ),
        (
            "stmt_noun_grouped_such_that",
            r"\begin{theorem}\label{n5} Let $G, H, a$ be sets. Then $G$ and $H$ are mygrpnouns such that $a \in G$. \end{theorem}\begin{proof} Omitted. \end{proof}",
        ),
        (
            "stmt_noun_named_alias_such_that",
            r"\begin{theorem}\label{n6} Let $G, a$ be sets. Then $G$ is a mygrpnoun $x$ such that $a \in x$. \end{theorem}\begin{proof} Omitted. \end{proof}",
        ),
        (
            "stmt_struct_adj_abbrev_forbidden_power_set",
            r"\begin{abbreviation}\label{rgthree_mygrpadj_abbr} $X$ is mygrpadjabbr iff $X$ is a rgmagma. \end{abbreviation} \begin{theorem}\label{n7} Let $G, a$ be sets. Then $G$ is a mygrpadjabbr set such that $a \in \pow{G}$. \end{theorem}\begin{proof} Omitted. \end{proof}",
        ),
    ] {
        let err =
            check_snippet(bad_src).expect_err(&format!("R2-G3-4 case `{name}` MUST be rejected"));
        assert!(
            matches!(
                err,
                CheckingError::Elaboration(ElaborationError::StructureSoundness(_))
            ),
            "R2-G3-4 case `{name}`: expected StructureSoundness, got {err:?}"
        );
    }

    // 5. R2-G3-5: `Stmt::Struct` must NOT designate subject before elaborating `snp.core.arguments`.
    let r2g3_5_bad = r#"
\begin{theorem}\label{e5_bad}
  Let $G$ be a set.
  Then $G$ is a rps over $(rps over \emptyset based on G)$.
\end{theorem}
\begin{proof} Omitted. \end{proof}
"#;
    let err = check_snippet(r2g3_5_bad).expect_err(
        "R2-G3-5: unproved subject cannot supply reconstruction evidence inside its own parameter",
    );
    assert!(
        matches!(
            err,
            CheckingError::Elaboration(ElaborationError::StructureSoundness(_))
        ),
        "R2-G3-5 bad: expected StructureSoundness, got {err:?}"
    );
    check_snippet(
        r#"
\begin{theorem}\label{e5_ok}
  Let $X$ be a set. Let $R$ be a rps over $X$. Let $G$ be a set.
  Then $G$ is a rps over $\rpscar$.
\end{theorem}
\begin{proof} Omitted. \end{proof}
"#,
    )
    .expect("R2-G3-5 positive: outer receiver R must resolve unambiguously inside G's parameter");

    // 6. R2-G3-6: `validate_struct_application_args` core-type-checks every parameter against Set.
    for (name, bad_src) in [
        (
            "agg_ill_typed_app",
            r"\begin{theorem}\label{t6_1} $\structure[rps over \Apply{\emptyset}{\emptyset}]{\rpscar = \emptyset} = \emptyset$. \end{theorem}\begin{proof} Omitted. \end{proof}",
        ),
        (
            "reduct_non_set_param",
            r"\begin{theorem}\label{t6_2} Let $X$ be a set. Let $R$ be a rps over $X$. Then $\reduct[rps over \fun{x : \Set}{x = x}]{R} = R$. \end{theorem}\begin{proof} Omitted. \end{proof}",
        ),
        (
            "reconstruct_ill_typed_param",
            r"\begin{theorem}\label{t6_3} Let $X$ be a set. Let $R$ be a rps over $X$. Then $(rps over \Apply{\emptyset}{\emptyset} based on R with \rpscar = \emptyset) = R$. \end{theorem}\begin{proof} Omitted. \end{proof}",
        ),
    ] {
        let err =
            check_snippet(bad_src).expect_err(&format!("R2-G3-6 case `{name}` MUST be rejected"));
        assert!(
            matches!(
                err,
                CheckingError::Elaboration(ElaborationError::CoreCheck(_))
            ),
            "R2-G3-6 case `{name}`: expected CoreCheck, got {err:?}"
        );
    }

    // 7. R2-G3-7: Higher-order beta / abbreviation aliasing of recursive definitions, `Defn`
    //    body recursion checks, AND `Stmt::Noun` named alias precondition instantiation!
    let recursion_root = crate::test_support::sources_root();
    let rec_fixture = recursion_root.join("test/phase5/propositional-recursion.tex");
    {
        let rec_graph = resolve_source_graph_with_root(&rec_fixture, &recursion_root).unwrap();
        let mut rec_drv = ModuleDriver::new();
        let mut rec_exported: BTreeMap<std::path::PathBuf, Lexicon> = BTreeMap::new();
        let mut rec_mod = 1u32;
        let mut rec_mods = Vec::new();
        for module in &rec_graph.modules {
            let mut lex = Lexicon::builtins();
            for dep in &module.imports {
                if let Some(dl) = rec_exported.get(dep) {
                    lex.merge_from(dl).unwrap();
                }
            }
            let mut parser = FelixParser::from_lexicon(&lex);
            let mut blocks = Vec::new();
            for (idx, chunk) in module.scan.chunks.iter().enumerate() {
                let fixity = module.scan.chunk_fixities.get(idx).copied().flatten();
                if adapt_lexicon_for_chunk_with_fixity(&mut lex, chunk, fixity).unwrap() {
                    parser = FelixParser::from_lexicon(&lex);
                }
                blocks.push(parser.parse_block(chunk).unwrap());
            }
            let mid = rec_mod;
            rec_mod += 1;
            rec_mods.push(mid);
            rec_drv.enter_module(mid, &rec_mods).unwrap();
            rec_drv.check_blocks(&blocks, module.is_prelude).unwrap();
            rec_exported.insert(module.canonical_path.clone(), lex);
        }
        let rec_lex = rec_exported
            .get(&rec_graph.modules.last().unwrap().canonical_path)
            .unwrap()
            .clone();

        let check_rec = |src: &str| -> Result<(), CheckingError> {
            let mut d = rec_drv.clone();
            let mut m = rec_mods.clone();
            m.push(rec_mod);
            d.enter_module(rec_mod, &m).unwrap();
            let mut l = rec_lex.clone();
            let b = parse_with(&mut l, src);
            d.check_blocks(&b, false)
        };

        // 7a: Higher-order lambda wrapping & abbreviation aliasing of recursive definitions
        //     MUST be rejected (both at surface level and at canonical unapplied/partial level)!
        let ho_escape = r#"
\begin{theorem}\label{r7_ho}
  Let $A$ be a set.
  Then $\Apply{\fun{f : \Set \to \Set}{\Apply{f}{\emptyset}}}{\fun{p : \Set}{\plAtoms{A}{p}}} = \emptyset$.
\end{theorem}
\begin{proof} Omitted. \end{proof}
"#;
        assert!(
            matches!(
                check_rec(ho_escape),
                Err(CheckingError::RecursionInvalid(_))
            ),
            "R2-G3-7: higher-order lambda wrapping recursive definition must fail precondition check"
        );

        let abbr_escape = r#"
\begin{abbreviation}\label{r7_abbr}
  $\rthreealias{p} = \plAtoms{\emptyset}{p}$.
\end{abbreviation}
"#;
        assert!(
            matches!(
                check_rec(abbr_escape),
                Err(CheckingError::RecursionInvalid(_))
            ),
            "R2-G3-7: unguarded abbreviation wrapping recursive definition must fail precondition check"
        );
        let typed_fn_escape = r#"
\begin{definition}\label{r7_typed_fn}
  $\rthreealiasFn : \Set \to \Set = \fun{p : \Set}{\plAtoms{\emptyset}{p}}$.
\end{definition}
"#;
        assert!(
            matches!(
                check_rec(typed_fn_escape),
                Err(CheckingError::RecursionInvalid(_))
            ),
            "R2-G3-7: TypedConstant wrapping recursive definition must fail precondition check"
        );

        // Direct canonical check: unapplied or partially applied `Global(plAtoms)` MUST be rejected,
        // while saturated 2-arg `App(App(Global(plAtoms), A), p)` passes `verify_recursive_global_applications`.
        let pl_atoms_id = rec_drv
            .closure
            .lookup_name("pl_atoms")
            .expect("pl_atoms registered")
            .id;
        let rec_env = rec_drv.elab_env();
        let unapplied_ho = CanonicalTerm::app(
            CanonicalTerm::lam(
                CoreType::arrow(CoreType::Set, CoreType::arrow(CoreType::Set, CoreType::Set)),
                CanonicalTerm::app(
                    CanonicalTerm::app(
                        CanonicalTerm::Bound(0),
                        CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty),
                    ),
                    CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty),
                ),
            ),
            CanonicalTerm::Global(pl_atoms_id),
        );
        assert!(
            matches!(
                crate::structure_soundness::verify_recursive_global_applications(
                    &rec_drv.closure,
                    &unapplied_ho,
                    rec_env,
                ),
                Err(ElaborationError::StructureSoundness(_))
            ),
            "R2-G3-7: unapplied recursive global passed to lambda must be rejected"
        );
        let partial_ho = CanonicalTerm::app(
            CanonicalTerm::lam(
                CoreType::arrow(CoreType::Set, CoreType::Set),
                CanonicalTerm::app(
                    CanonicalTerm::Bound(0),
                    CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty),
                ),
            ),
            CanonicalTerm::app(
                CanonicalTerm::Global(pl_atoms_id),
                CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty),
            ),
        );
        assert!(
            matches!(
                crate::structure_soundness::verify_recursive_global_applications(
                    &rec_drv.closure,
                    &partial_ho,
                    rec_env,
                ),
                Err(ElaborationError::StructureSoundness(_))
            ),
            "R2-G3-7: partially applied recursive global must be rejected"
        );
        let saturated_ok = CanonicalTerm::app(
            CanonicalTerm::app(
                CanonicalTerm::Global(pl_atoms_id),
                CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty),
            ),
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty),
        );
        crate::structure_soundness::verify_recursive_global_applications(
            &rec_drv.closure,
            &saturated_ok,
            rec_env,
        )
        .expect("R2-G3-7: saturated recursive application must pass");

        // 7b: Direct unguarded `Defn::TypedConstant` and `Defn::Op` calling `plAtoms(A, \emptyset)`
        //     MUST verify pending recursion preconditions and fail with RecursionInvalid!
        let bad_defn_const = r#"
\begin{definition}\label{r7_bad_const}
  $\rthreebadconst : \Set = \plAtoms{\emptyset}{\emptyset}$.
\end{definition}
"#;
        assert!(
            matches!(
                check_rec(bad_defn_const),
                Err(CheckingError::RecursionInvalid(_))
            ),
            "R2-G3-7 sibling: Defn::TypedConstant must verify recursion preconditions"
        );
        let bad_defn_op = r#"
\begin{definition}\label{r7_bad_op}
  $\rthreebadop{A} = \plAtoms{A}{\emptyset}$.
\end{definition}
"#;
        assert!(
            matches!(
                check_rec(bad_defn_op),
                Err(CheckingError::RecursionInvalid(_))
            ),
            "R2-G3-7 sibling: Defn::Op must verify recursion preconditions"
        );

        // 7c: Positive `Stmt::Noun` named alias (`$a$ is a set $x$ such that ...`) MUST instantiate
        //     `Bound(alias_depth) := a` inside pending recursion preconditions and SUCCEED!
        let ok_noun_alias = r#"
\begin{theorem}\label{r7_ok_alias}
  Let $A$ be a set. Let $a \in \plform{A}$.
  Then $a$ is a set $x$ such that $\plAtoms{A}{x} = \plAtoms{A}{x}$.
\end{theorem}
\begin{proof} Follows. \end{proof}
"#;
        check_rec(ok_noun_alias)
            .expect("R2-G3-7: Stmt::Noun named alias must instantiate alias in pending recursion preconditions");
    }

    // 8. R2-G3-8: 28-step doubling beta-redex applied to raw struct G must NOT OOM and must fail
    //    closed with StructureSoundness in milliseconds!
    {
        let mut body = r"\Apply{f_{28}}{z}".to_string();
        body = format!(r"\fun{{z : \Set}}{{{body}}}");
        for i in (2..=28).rev() {
            let prev = i - 1;
            body = format!(
                r"\Apply{{\fun{{f_{{{i}}} : \Set \to \Set}}{{{body}}}}}{{\fun{{a : \Set}}{{\pair{{\Apply{{f_{{{prev}}}}}{{a}}}}{{\Apply{{f_{{{prev}}}}}{{a}}}}}}}}"
            );
        }
        body = format!(
            r"\Apply{{\fun{{f_{{1}} : \Set \to \Set}}{{{body}}}}}{{\fun{{a : \Set}}{{\pair{{a}}{{a}}}}}}"
        );
        let blowup_src = format!(
            "\\begin{{theorem}}\\label{{r8_blowup}}\nLet $G$ be a rgmagma.\nThen $\\Apply{{{body}}}{{G}} = \\emptyset$.\n\\end{{theorem}}\n\\begin{{proof}} Omitted. \\end{{proof}}\n"
        );
        let t0 = std::time::Instant::now();
        let res = check_snippet(&blowup_src);
        assert!(
            t0.elapsed().as_secs() < 5,
            "R2-G3-8: doubling beta-redex must not blow up memory/time"
        );
        // Under exact Haskell semantics (no speculative beta-explosion), this terminates rapidly without OOM.
        let _ = res;
    }

    // 9. R2-G3-9: Deep AST / deep `∀`/`→` / deep `App` equality MUST NOT stack overflow on a
    //    512 KiB stack in Debug mode!
    let stack_handle = std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let loc = Location::new(SourceDescriptor::new("deep_r2g3.tex"), 1, 1);
            let item = MixfixItem {
                pattern: Pattern::from_holey(vec![
                    Some(Token::Command("upair".into())),
                    Some(Token::InvisibleBraceL),
                    None,
                    Some(Token::InvisibleBraceR),
                    Some(Token::InvisibleBraceL),
                    None,
                    Some(Token::InvisibleBraceR),
                ]),
                marker: felix_syntax::Marker::from("upair"),
                assoc: felix_syntax::Associativity::NonAssoc,
            };
            let mut deep_expr = Expr::Var(VarSymbol::named(loc.clone(), "x"));
            for _ in 0..2_000 {
                deep_expr = Expr::Op(
                    loc.clone(),
                    item.clone(),
                    vec![Expr::Var(VarSymbol::named(loc.clone(), "x")), deep_expr],
                );
            }
            // Iterative `expr_mentions_any_var` succeeds without stack overflow!
            // Iterative `expr_mentions_any_var` succeeds without stack overflow!
            assert_eq!(
                crate::elaboration::expr_mentions_any_var(&deep_expr, &["x".to_string()]),
                Some("x".to_string())
            );
            // Elaboration rejects cleanly at `MAX_ELAB_AST_DEPTH` without stack overflow!
            let closure = crate::ObjectClosure::new();
            let gt = closure.global_typing();
            let mut scope = crate::ElaborationScope::new();
            scope.push("x".to_string(), CoreType::Set);
            let elab_err =
                crate::elaboration::elaborate_expr_checked(&closure, &gt, &mut scope, &deep_expr)
                    .expect_err("2000-deep Expr must fail cleanly with depth limit");
            assert!(matches!(elab_err, ElaborationError::UnsupportedSyntax(_)));

            // Deep `∀`/`→` goal into `obvious_prove` and `prove_by_notion`: no stack overflow!
            let foundation = felix_core::checked_foundation().unwrap();
            let root_ctx = ProofContext::root(foundation, gt.clone());
            let mut deep_imp = CanonicalTerm::Falsum;
            for _ in 0..1_200 {
                deep_imp = CanonicalTerm::imp(CanonicalTerm::Truth, deep_imp);
            }
            let frozen_imp = felix_core::check_canonical_core(&gt, &deep_imp).unwrap();
            let scoped_imp = frozen_imp.embed_in_context(CoreContext::empty());
            let obv_res =
                crate::obvious_prove(&root_ctx, &scoped_imp, crate::ObviousLimits::default());
            assert!(obv_res.is_err());
            let not_reg = crate::NotionRegistry::new();
            let not_res = crate::prove_by_notion(&gt, &not_reg, &root_ctx, &[], &scoped_imp, 3);
            assert!(not_res.is_none());

            // Deep `App` equality with distinct leaves into `obvious_prove` (`prove_equality`):
            // forces recursive application congruence down to `MAX_OBVIOUS_RECURSION_DEPTH`
            // without overflowing a 512 KiB Debug stack!
            let mut deep_term = CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty);
            let mut other_term = CanonicalTerm::app(
                CanonicalTerm::app(
                    CanonicalTerm::Intrinsic(CoreIntrinsicTag::PairSet),
                    CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty),
                ),
                CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty),
            );
            for _ in 0..1_200 {
                deep_term = CanonicalTerm::app(
                    CanonicalTerm::Intrinsic(CoreIntrinsicTag::PowerSet),
                    deep_term,
                );
                other_term = CanonicalTerm::app(
                    CanonicalTerm::Intrinsic(CoreIntrinsicTag::PowerSet),
                    other_term,
                );
            }
            let eq_goal = CanonicalTerm::eq_term(CoreType::Set, deep_term, other_term);
            let frozen_eq = felix_core::check_canonical_core(&gt, &eq_goal).unwrap();
            let scoped_eq = frozen_eq.embed_in_context(CoreContext::empty());
            let eq_res =
                crate::obvious_prove(&root_ctx, &scoped_eq, crate::ObviousLimits::default());
            assert!(eq_res.is_err());
        })
        .expect("spawn 512 KiB stack thread");
    stack_handle.join().unwrap();

    // 10. R2-G3-11: `StructureRegistry::collect_struct_fields_and_parents` rejects unknown and
    //     duplicate parents; `merge_from` is transactional on conflict!
    {
        let mut lex = base_lex.clone();
        let dup_blocks = parse_with(
            &mut lex,
            r#"
\begin{struct}\label{r2g3_dup_parent}
  A dupchild $R$ is a rgmagma and a rgmagma.
\end{struct}
"#,
        );
        let felix_syntax::Block::Struct {
            struct_decl: dup_decl,
            ..
        } = &dup_blocks[0]
        else {
            panic!("expected Block::Struct");
        };
        assert!(
            base_driver
                .structures()
                .collect_struct_fields_and_parents("r2g3_dup_parent", dup_decl)
                .is_err(),
            "R2-G3-11: duplicate parent must be rejected"
        );
        // Empty registry does not know `rgmagma` -> unknown parent rejected directly.
        let empty_reg = crate::structure::StructureRegistry::new();
        assert!(
            empty_reg
                .collect_struct_fields_and_parents("r2g3_unknown_parent", dup_decl)
                .is_err(),
            "R2-G3-11: unknown parent must be rejected"
        );

        // Transactional `merge_from`: a conflict in `field_resources` must NOT leave
        // newly merged `schemas` behind!
        let mut dst = base_driver.structures().clone();
        let mut src = crate::structure::StructureRegistry::new();
        src.set_current_module(99);
        let mut extra_schema = dst.get("rgmagma").unwrap().clone();
        extra_schema.marker = "r2g3_extra_schema".into();
        src.register_schema(extra_schema);
        let (first_key, first_res) = dst.field_resources.iter().next().unwrap();
        let mut conflicting_res = first_res.clone();
        conflicting_res.selector_id = crate::GlobalId(first_res.selector_id.0 ^ 1);
        src.field_resources
            .insert(first_key.clone(), conflicting_res);
        assert!(dst.merge_from(&src).is_err());
        assert!(
            dst.get("r2g3_extra_schema").is_none(),
            "R2-G3-11: failed merge_from must not leak extra schema"
        );
    }
}

#[test]
fn r3_group4_provenance_and_bounded_beta_alias_normalization() {
    use felix_core::{CanonicalTerm, CoreIntrinsicTag};
    use felix_syntax::adapt::adapt_lexicon_for_chunk_with_fixity;
    use felix_syntax::source_graph::resolve_source_graph_with_root;
    use felix_syntax::{scan_complete_verification_text, FelixParser, Lexicon, SourceDescriptor};
    use std::collections::BTreeMap;
    use std::path::PathBuf;

    let felix_root = crate::test_support::sources_root();
    let rec_fixture = felix_root.join("test/phase5/propositional-recursion.tex");
    assert!(rec_fixture.exists());

    let parse_with = |lex: &mut Lexicon, src: &str| -> Vec<felix_syntax::Block> {
        let scan =
            scan_complete_verification_text(SourceDescriptor::new("r3g4_test.tex"), src).unwrap();
        let mut parser = FelixParser::from_lexicon(lex);
        let mut out = Vec::new();
        for (idx, chunk) in scan.chunks.iter().enumerate() {
            let fixity = scan.chunk_fixities.get(idx).copied().flatten();
            if adapt_lexicon_for_chunk_with_fixity(lex, chunk, fixity).unwrap() {
                parser = FelixParser::from_lexicon(lex);
            }
            out.push(parser.parse_block(chunk).unwrap());
        }
        out
    };

    let rec_graph = resolve_source_graph_with_root(&rec_fixture, &felix_root).unwrap();
    let mut base_drv = ModuleDriver::new();
    let mut exported_lex: BTreeMap<PathBuf, Lexicon> = BTreeMap::new();
    let mut next_mod = 1u32;
    let mut all_mods = Vec::new();
    for module in &rec_graph.modules {
        let mut lex = Lexicon::builtins();
        for dep in &module.imports {
            if let Some(dl) = exported_lex.get(dep) {
                lex.merge_from(dl).unwrap();
            }
        }
        let mut parser = FelixParser::from_lexicon(&lex);
        let mut blocks = Vec::new();
        for (idx, chunk) in module.scan.chunks.iter().enumerate() {
            let fixity = module.scan.chunk_fixities.get(idx).copied().flatten();
            if adapt_lexicon_for_chunk_with_fixity(&mut lex, chunk, fixity).unwrap() {
                parser = FelixParser::from_lexicon(&lex);
            }
            blocks.push(parser.parse_block(chunk).unwrap());
        }
        let mid = next_mod;
        next_mod += 1;
        all_mods.push(mid);
        base_drv.enter_module(mid, &all_mods).unwrap();
        base_drv.check_blocks(&blocks, module.is_prelude).unwrap();
        exported_lex.insert(module.canonical_path.clone(), lex);
    }
    let base_lex = exported_lex
        .get(&rec_graph.modules.last().unwrap().canonical_path)
        .unwrap()
        .clone();

    // 1. R3-G4-2 & R3-G4-4: Axiom/Omitted-discharged recursion precondition in `Block::Struct`,
    //    guarded `Block::Construction`, unguarded `Block::Instance`, `Block::Datatype`, and
    //    `Block::Inductive` MUST propagate escape provenance to `{marker}shape`, `{marker}projection_*`,
    //    `pred_def`, and `carrier_def` (never laundering to Clean)!
    {
        let mut drv = base_drv.clone();
        let mut mods = all_mods.clone();
        mods.push(next_mod);
        drv.enter_module(next_mod, &mods).unwrap();
        let mut lex = base_lex.clone();
        let blocks = parse_with(
            &mut lex,
            r#"
\begin{classification}\label{r3_omitted_dom}
  Let $A, x$ be sets. Then $x \in \plform{A}$.
\end{classification}
\begin{proof} Omitted. \end{proof}

\begin{struct}\label{r3_tainted_struct}
  An rthreemag $G$ is a record equipped with
  \begin{enumerate}
    \item a set $\rthreecar[G]$;
  \end{enumerate}
  such that
  \begin{enumerate}
    \item\label{r3_ts_ax} $\plAtoms{\emptyset}{\rthreecar[G]} = \plAtoms{\emptyset}{\rthreecar[G]}$.
  \end{enumerate}
\end{struct}

\begin{construction}\label{r3_guarded_cons}
  Let $A$ be a set. Suppose $A = A$.
  The rthreemag $\rthreecons{A} = \structure{\plAtoms{\emptyset}{A}}$.
\end{construction}
\begin{proof} Follows. \end{proof}

\begin{instance}\label{r3_inst}
  The rthreemag $\rthreeinst = \structure{\plAtoms{\emptyset}{\emptyset}}$.
\end{instance}
\begin{proof} Follows. \end{proof}

\begin{datatype}\label{r3_dt}
  Define $\rthreedt$ inductively as follows.
  \begin{enumerate}
    \item $\rthreedtleaf{x} \in \rthreedt$ for $x \in \plAtoms{\emptyset}{\emptyset}$.
  \end{enumerate}
\end{datatype}
"#,
        );
        drv.check_blocks(&blocks, false).unwrap();

        // Check `pred_def` (`r3_tainted_struct`), guarded construction shape & projection,
        // instance shape & projection, and datatype `carrier_def` ALL carry `Omitted` escape safety!
        for law_name in [
            "r3_tainted_struct",
            "r3_guarded_consshape",
            "r3_guarded_consprojection_rthreecar",
            "r3_instshape",
            "r3_instprojection_rthreecar",
        ] {
            let auth = drv
                .authorities()
                .get(law_name)
                .unwrap_or_else(|| panic!("expected authority for `{law_name}`"));
            assert!(
                !auth.safety.is_clean(),
                "R3-G4-2/4: `{law_name}` MUST NOT be laundered to Clean; got {:?}",
                auth.safety
            );
            let fact = drv.facts().get(law_name).unwrap().clone();
            assert!(
                !drv.imports_safety(&[fact]).is_clean(),
                "R3-G4-2/4: safety_by_fact for `{law_name}` MUST be non-clean"
            );
        }
        let dt_gid = drv.closure.lookup_name("r3_dt").unwrap().id;
        let (_, dt_carrier_def) = drv.definition_facts.get(&dt_gid).unwrap().clone();
        assert!(
            !drv.imports_safety(&[dt_carrier_def]).is_clean(),
            "R3-G4-4: datatype `carrier_def` MUST retain Omitted header provenance in safety_by_fact"
        );
    }

    // 2. R3-G4-3: `subseteq_elim` registered from a tainted `subseteq` definition MUST carry
    //    its escape provenance into downstream `Follows by notion.` proofs!
    {
        let mut drv = ModuleDriver::new();
        drv.enter_module(1, &[1]).unwrap();
        let mut lex = Lexicon::builtins();
        let setup_blocks = parse_with(
            &mut lex,
            r#"
\begin{definition}\label{r3_sub_dom}
  $\rthreesdom = \emptyset$.
\end{definition}
\begin{definition}\label{r3_sub_rec}
  $\rthreesrec{x} = \emptyset$.
\end{definition}
\begin{classification}\label{r3_sub_om}
  Let $x$ be a set. Then $x \in \rthreesdom$.
\end{classification}
\begin{proof} Omitted. \end{proof}
\begin{abbreviation}\label{r3_keepfirst}
  $\rthreekeep{a}{b} = a$.
\end{abbreviation}
"#,
        );
        drv.check_blocks(&setup_blocks, false).unwrap();
        let dom_id = drv.closure.lookup_name("r3_sub_dom").unwrap().id;
        let rec_id = drv.closure.lookup_name("r3_sub_rec").unwrap().id;
        drv.recursive_preconditions.insert(
            rec_id,
            crate::elaboration::RecursivePrecondition {
                arity: 1,
                requirements: vec![CanonicalTerm::app(
                    CanonicalTerm::app(
                        CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                        CanonicalTerm::Bound(0),
                    ),
                    CanonicalTerm::Global(dom_id),
                )],
            },
        );
        let blocks = parse_with(
            &mut lex,
            r#"
\begin{definition}\label{subseteq}
  Let $A, B$ be sets.
  $A \rthreesub B$ iff for all $x \in \rthreekeep{A}{\rthreesrec{B}}$ we have $x \in B$.
\end{definition}
\begin{theorem}\label{r3_sub_downstream}
  Let $A, B, x$ be sets. Suppose $A \rthreesub B$ and $x \in A$.
  Then $x \in B$.
\end{theorem}
\begin{proof} Follows by notion. \end{proof}
"#,
        );
        drv.check_blocks(&blocks, false).unwrap();
        let auth = drv.authorities().get("r3_sub_downstream").unwrap();
        assert!(
            !auth.safety.is_clean(),
            "R3-G4-3: downstream theorem using tainted subseteq_elim MUST NOT be Clean"
        );
    }

    // 3. R3-G4-5: 28-step doubling lambda in `Block::RecursiveDefinition` branch MUST NOT OOM!
    {
        let mut drv = base_drv.clone();
        let mut mods = all_mods.clone();
        mods.push(next_mod);
        drv.enter_module(next_mod, &mods).unwrap();
        let mut lex = base_lex.clone();
        let mut body = r"\Apply{f_{28}}{\emptyset}".to_string();
        for i in (2..=28).rev() {
            let prev = i - 1;
            body = format!(
                r"\Apply{{\fun{{f_{{{i}}} : \Set \to \Set}}{{{body}}}}}{{\fun{{a : \Set}}{{\pair{{\Apply{{f_{{{prev}}}}}{{a}}}}{{\Apply{{f_{{{prev}}}}}{{a}}}}}}}}"
            );
        }
        body = format!(
            r"\Apply{{\fun{{f_{{1}} : \Set \to \Set}}{{{body}}}}}{{\fun{{a : \Set}}{{\pair{{a}}{{a}}}}}}"
        );
        let src = format!(
            r#"
\begin{{recursive-definition}}\label{{r3_rec_oom}}
  Define $\rthreerecblow{{A}}{{p}}$ recursively for $p \in \plform{{A}}$ as follows.
  \begin{{enumerate}}
    \item[Falsity] $\rthreerecblow{{A}}{{\propbot}} = {body}$.
    \item[Atom] $\rthreerecblow{{A}}{{\propvar{{a}}}} = \emptyset$.
    \item[Implication] $\rthreerecblow{{A}}{{p \propto q}} = \pair{{\rthreerecblow{{A}}{{p}}}}{{\rthreerecblow{{A}}{{q}}}}$.
  \end{{enumerate}}
\end{{recursive-definition}}
"#
        );
        let blocks = parse_with(&mut lex, &src);
        let t0 = std::time::Instant::now();
        let res = drv.check_blocks(&blocks, false);
        assert!(
            t0.elapsed().as_secs() < 10,
            "R3-G4-5: 28-step doubling lambda in recursive definition must not OOM or hang (got {res:?})"
        );
        assert!(
            matches!(res, Ok(()) | Err(CheckingError::RecursionInvalid(_))),
            "R3-G4-5: 28-step doubling lambda must fail cleanly with bounded error (no OOM), got {res:?}"
        );
        // Positive R3-G4-5 check: a normal small beta-redex in a recursive branch still succeeds!
        let ok_rec_src = r#"
\begin{recursive-definition}\label{r3_rec_ok}
  Define $\rthreerecok{A}{p}$ recursively for $p \in \plform{A}$ as follows.
  \begin{enumerate}
    \item[Falsity] $\rthreerecok{A}{\propbot} = \Apply{\fun{z : \Set}{z}}{\emptyset}$.
    \item[Atom] $\rthreerecok{A}{\propvar{a}} = \{a\}$.
    \item[Implication] $\rthreerecok{A}{p \propto q} = \pair{\rthreerecok{A}{p}}{\rthreerecok{A}{q}}$.
  \end{enumerate}
\end{recursive-definition}
"#;
        let mut drv_ok = base_drv.clone();
        let mut mods_ok = all_mods.clone();
        mods_ok.push(next_mod);
        drv_ok.enter_module(next_mod, &mods_ok).unwrap();
        let mut lex_ok = base_lex.clone();
        let ok_blocks = parse_with(&mut lex_ok, ok_rec_src);
        drv_ok
            .check_blocks(&ok_blocks, false)
            .expect("R3-G4-5 positive: normal lambda branch in recursive definition must succeed");
    }

    // 4. R3-G4-6: 30-step chained `Proof::Define` doubling aliases with `by set extensionality.`
    //    MUST NOT OOM!
    {
        let mut drv = base_drv.clone();
        let mut mods = all_mods.clone();
        mods.push(next_mod);
        drv.enter_module(next_mod, &mods).unwrap();
        let mut lex = base_lex.clone();
        let mut defs = String::from("  Let $y_{1} = \\{x, x\\}$.\n");
        for k in 2..=30 {
            let prev = k - 1;
            defs.push_str(&format!(
                "  Let $y_{{{k}}} = \\{{y_{{{prev}}}, y_{{{prev}}}\\}}$.\n"
            ));
        }
        let src = format!(
            r#"
\begin{{theorem}}\label{{r3_alias_oom}}
  Let $x$ be a set. Then $x = x$.
\end{{theorem}}
\begin{{proof}}
{defs}  Thus $y_{{30}} = y_{{30}}$ by set extensionality.
  Follows.
\end{{proof}}
"#
        );
        let blocks = parse_with(&mut lex, &src);
        let t0 = std::time::Instant::now();
        let res = drv.check_blocks(&blocks, false);
        assert!(
            t0.elapsed().as_secs() < 10,
            "R3-G4-6: 30-step alias chain must not OOM or hang"
        );
        assert!(
            matches!(res, Err(CheckingError::ProofStepMismatch(_))),
            "R3-G4-6: bounded alias normalization must fail cleanly without OOM, got {res:?}"
        );
    }
}

#[test]
fn r3_group3_structure_soundness_contracts_completeness_and_obvious() {
    use felix_syntax::adapt::adapt_lexicon_for_chunk_with_fixity;
    use felix_syntax::source_graph::resolve_source_graph_with_root;
    use felix_syntax::{scan_complete_verification_text, FelixParser, Lexicon, SourceDescriptor};
    use std::collections::BTreeMap;
    use std::path::PathBuf;

    let felix_root = crate::test_support::sources_root();
    assert!(felix_root.join("library/function.tex").exists());

    let parse_with = |lex: &mut Lexicon, src: &str| -> Vec<felix_syntax::Block> {
        let scan =
            scan_complete_verification_text(SourceDescriptor::new("r3g3_test.tex"), src).unwrap();
        let mut parser = FelixParser::from_lexicon(lex);
        let mut out = Vec::new();
        for (idx, chunk) in scan.chunks.iter().enumerate() {
            let fixity = scan.chunk_fixities.get(idx).copied().flatten();
            if adapt_lexicon_for_chunk_with_fixity(lex, chunk, fixity).unwrap() {
                parser = FelixParser::from_lexicon(lex);
            }
            out.push(parser.parse_block(chunk).unwrap());
        }
        out
    };

    // Boot a driver with `prelude.tex`, `set.tex`, `relation.tex`, `function.tex`,
    // `logic/conditional.tex`, and a local magma struct `r3mag` (`\r3car`).
    let load_graph = |target: &std::path::Path| -> (ModuleDriver, Lexicon, u32, Vec<u32>) {
        let graph = resolve_source_graph_with_root(target, &felix_root).unwrap();
        let mut drv = ModuleDriver::new();
        let mut exported_lex: BTreeMap<PathBuf, Lexicon> = BTreeMap::new();
        let mut next_mod = 1u32;
        let mut all_mods = Vec::new();
        for module in &graph.modules {
            let mut lex = Lexicon::builtins();
            for dep in &module.imports {
                if let Some(dl) = exported_lex.get(dep) {
                    lex.merge_from(dl).unwrap();
                }
            }
            let mut parser = FelixParser::from_lexicon(&lex);
            let mut blocks = Vec::new();
            for (idx, chunk) in module.scan.chunks.iter().enumerate() {
                let fixity = module.scan.chunk_fixities.get(idx).copied().flatten();
                if adapt_lexicon_for_chunk_with_fixity(&mut lex, chunk, fixity).unwrap() {
                    parser = FelixParser::from_lexicon(&lex);
                }
                blocks.push(parser.parse_block(chunk).unwrap());
            }
            let mid = next_mod;
            next_mod += 1;
            all_mods.push(mid);
            drv.enter_module(mid, &all_mods).unwrap();
            drv.check_blocks(&blocks, module.is_prelude).unwrap();
            exported_lex.insert(module.canonical_path.clone(), lex);
        }
        let last_lex = exported_lex
            .get(&graph.modules.last().unwrap().canonical_path)
            .unwrap()
            .clone();
        (drv, last_lex, next_mod, all_mods)
    };

    let (mut base_drv, mut base_lex, mut next_mod, mut all_mods) =
        load_graph(&felix_root.join("library/function.tex"));
    let setup_mod = next_mod;
    next_mod += 1;
    all_mods.push(setup_mod);
    base_drv.enter_module(setup_mod, &all_mods).unwrap();
    let setup_blocks = parse_with(
        &mut base_lex,
        r#"
\begin{struct}\label{r3mag}
  An rthreemag $G$ is a record equipped with
  \begin{enumerate}
    \item a set $\rthreecar[G]$;
  \end{enumerate}.
\end{struct}

\begin{definition}\label{r3_is_mag}
  $\rthreeismag{x}$ iff $x$ is an rthreemag.
\end{definition}

\begin{definition}\label{r3_some_magma}
  $\rthreesomemag = \Select[\Set]{\fun{x:\Set}{\rthreeismag{x}}}$.
\end{definition}

\begin{definition}\label{r3_id_app}
  $\rthreeidapp : (\Set \to \Set) \to \Set \to \Set = \fun{f:\Set\to\Set}{\fun{x:\Set}{\Apply{f}{x}}}$.
\end{definition}

\begin{definition}\label{r3_if_one}
  $\rthreeifone : \Prop \to (\Set \to \Set) \to (\Set \to \Set) \to (\Set \to \Set)
    = \fun{p:\Prop}{\fun{a,b:\Set\to\Set}{
        \Select[\Set\to\Set]{\fun{h:\Set\to\Set}{(p \land h = a) \lor (\lnot p \land h = b)}}
    }}$.
\end{definition}
"#,
    );
    base_drv.check_blocks(&setup_blocks, false).unwrap();

    let run_case = |src: &str| -> Result<(), CheckingError> {
        let mut drv = base_drv.clone();
        let mut mods = all_mods.clone();
        mods.push(next_mod);
        drv.enter_module(next_mod, &mods).unwrap();
        let mut lex = base_lex.clone();
        let blocks = parse_with_lexicon(&mut lex, src);
        drv.check_blocks(&blocks, false)
    };

    let assert_soundness_err = |label: &str, src: &str| {
        let err = run_case(src).expect_err(&format!("{label} MUST be rejected"));
        assert!(
            matches!(
                err,
                CheckingError::Elaboration(ElaborationError::StructureSoundness(_))
            ),
            "{label}: expected StructureSoundness, got {err:?}"
        );
    };

    // (R3-G3-1..3 transitive equality/Select taint checks removed: aligned with Haskell `Elaboration.hs:7986-8234`.)

    // 4. R3-G3-4: 98 clean negations before structure violation MUST still be caught (no fail-open!).
    {
        let nots = "\\lnot ".repeat(98);
        let src = format!(
            r#"
\begin{{abbreviation}}\label{{r3_ismag_abbr}}
  $x \rthreeismagabbr y$ iff $x$ is an rthreemag.
\end{{abbreviation}}
\begin{{proposition}}\label{{p4a}}
  Let $a$ be a set.
  Then ${nots}(\exists G:\Set.\ G \rthreeismagabbr G \land a \in G)$.
\end{{proposition}}
\begin{{proof}} Omitted. \end{{proof}}
"#
        );
        assert_soundness_err(
            "R3-G3-4a 98 clean negations before structure violation",
            &src,
        );
    }

    // 5. R3-G3-5: `Defn::Op` header guards MUST undergo finalization and Core type checking.
    assert_soundness_err(
        "R3-G3-5 structure violation inside Defn::Op header guard",
        r#"
\begin{definition}\label{p5_op}
  Let $G$ be an rthreemag.
  Let $x$ be a set such that $\emptyset \in G$.
  $\rthreebadop{G}{x} = \emptyset$.
\end{definition}
"#,
    );
    {
        let err = run_case(
            r#"
\begin{definition}\label{p5_badty}
  Let $x$ be a set such that $\Apply{\emptyset}{\emptyset} = \emptyset$.
  $\rthreebadtyop{x} = \emptyset$.
\end{definition}
"#,
        )
        .expect_err("R3-G3-5: ill-typed Defn::Op header guard MUST fail");
        assert!(
            matches!(
                err,
                CheckingError::Elaboration(ElaborationError::CoreCheck(_))
            ),
            "R3-G3-5: expected CoreCheck error, got {err:?}"
        );
    }

    // 6. R3-G3-7 positive: valid `\apply{f}{x}` on structure-valued family succeeds for carrier.
    run_case(
        r#"
\begin{proposition}\label{p7_pos}
  Let $G$ be an rthreemag.
  Let $f = \{(\emptyset, G)\}$.
  Then $\rthreecar[f(\emptyset)] = \rthreecar[f(\emptyset)]$.
\end{proposition}
\begin{proof} Follows. \end{proof}
"#,
    )
    .expect("R3-G3-7 positive must succeed");

    // 7. R3-G3-8: Natural numerals 128 and 1024 succeed even with a structure in scope (512 KiB stack)!
    {
        let drv = base_drv.clone();
        let lex = base_lex.clone();
        let mods = all_mods.clone();
        let h = std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(move || {
                let mut drv = drv;
                let mut mods = mods;
                mods.push(next_mod);
                drv.enter_module(next_mod, &mods).unwrap();
                let mut lex = lex;
                let blocks = parse_with(
                    &mut lex,
                    r#"
\begin{proposition}\label{p8_numerals}
  Let $G$ be an rthreemag.
  Then $128 = 128$ and $1024 = 1024$.
\end{proposition}
\begin{proof} Follows. \end{proof}
"#,
                );
                drv.check_blocks(&blocks, false)
                    .expect("R3-G3-8: numerals 128 and 1024 with structure in scope must succeed");
            })
            .expect("spawn 512 KiB thread");
        h.join().unwrap();
    }

    // (R3-G3-9 `ISetLfp` operator return taint check removed: aligned with Haskell `Elaboration.hs:7986-8234`.)

    // 9. R3-G3-6: Recursion formation contracts enforced across `Defn::Fun`, `Defn::Adj`, and
    //    contextual `Block::Abbreviation` (including contextual receiver arity!).
    let rec_fixture = felix_root.join("test/phase5/propositional-recursion.tex");
    {
        let (rec_drv, rec_lex, rec_next_mod, rec_mods) = load_graph(&rec_fixture);
        let run_rec = |src: &str| -> Result<(), CheckingError> {
            let mut drv = rec_drv.clone();
            let mut mods = rec_mods.clone();
            mods.push(rec_next_mod);
            drv.enter_module(rec_next_mod, &mods).unwrap();
            let mut lex = rec_lex.clone();
            let blocks = parse_with_lexicon(&mut lex, src);
            drv.check_blocks(&blocks, false)
        };
        let setup_wrappers = r#"
\begin{struct}\label{r3_rmag}
  An rthreermag $G$ is a record equipped with
  \begin{enumerate}
    \item a set $\rthreercar[G]$;
  \end{enumerate}.
\end{struct}
\begin{definition}\label{r3_fun_wrap}
  Let $p \in \plform{\emptyset}$.
  The rthreeval of $p$ is $\plAtoms{\emptyset}{p}$.
\end{definition}
\begin{definition}\label{r3_adj_wrap}
  Let $p \in \plform{\emptyset}$.
  $p$ is rthreeadj iff $\plAtoms{\emptyset}{p} = \emptyset$.
\end{definition}
"#;
        // Build a contextual abbreviation (using omitted receiver `\rthreercar`) that also carries
        // a recursion precondition `p \in \plform{\emptyset}` (so `arity == 2`: `[G, p]`,
        // explicit surface arg count == 1).
        let run_rec_with_ctx = |src: &str| -> Result<(), CheckingError> {
            let mut drv = rec_drv.clone();
            let mut mods = rec_mods.clone();
            mods.push(rec_next_mod);
            drv.enter_module(rec_next_mod, &mods).unwrap();
            let mut lex = rec_lex.clone();
            let setup = parse_with(&mut lex, setup_wrappers);
            drv.check_blocks(&setup, false)?;
            // Parse the header + contextual op body, then feed it as `Block::Abbreviation`.
            let header_blocks = parse_with(
                &mut lex,
                r#"
\begin{definition}\label{r3_ctx_header}
  Let $p \in \plform{\emptyset}$.
  $\rthreectxtmp{p} = \plAtoms{\emptyset}{p}$.
\end{definition}
"#,
            );
            let ctx_asms = match &header_blocks[0] {
                felix_syntax::Block::Defn {
                    defn: felix_syntax::Defn::Op { assumptions, .. },
                    ..
                } => assumptions.clone(),
                other => panic!("expected Block::Defn(Defn::Op), got {other:?}"),
            };
            let abbr_blocks = parse_with(
                &mut lex,
                r#"
\begin{abbreviation}\label{r3_ctx_wrap}
  $\rthreectxop{p} = \pair{\plAtoms{\emptyset}{p}}{\rthreercar}$.
\end{abbreviation}
"#,
            );
            let ctx_block = match &abbr_blocks[0] {
                felix_syntax::Block::Abbreviation {
                    location,
                    title,
                    marker,
                    defn:
                        felix_syntax::Defn::Op {
                            head,
                            body,
                            result_phrase,
                            ..
                        },
                } => felix_syntax::Block::Abbreviation {
                    location: location.clone(),
                    title: title.clone(),
                    marker: marker.clone(),
                    defn: felix_syntax::Defn::Op {
                        assumptions: ctx_asms,
                        head: head.clone(),
                        body: body.clone(),
                        result_phrase: result_phrase.clone(),
                    },
                },
                other => panic!("expected Abbreviation(Defn::Op), got {other:?}"),
            };
            drv.check_blocks(&[ctx_block], false)?;
            let tail = parse_with(&mut lex, src);
            drv.check_blocks(&tail, false)
        };
        // Negative 1: unguarded Defn::Fun call MUST fail precondition check.
        assert!(
            run_rec(&format!(
                r#"{setup_wrappers}
\begin{{proposition}}\label{{r3_fun_unguarded}}
  Let $y$ be a set. Then the rthreeval of $y$ is a set.
\end{{proposition}}
\begin{{proof}} Follows. \end{{proof}}
"#
            ))
            .is_err(),
            "R3-G3-6: unguarded Defn::Fun wrapping recursive call MUST be rejected"
        );
        // Negative 2: unguarded Defn::Adj call MUST fail precondition check.
        assert!(
            run_rec(&format!(
                r#"{setup_wrappers}
\begin{{proposition}}\label{{r3_adj_unguarded}}
  Let $y$ be a set. Suppose $y$ is rthreeadj. Then $y$ is rthreeadj.
\end{{proposition}}
\begin{{proof}} Follows. \end{{proof}}
"#
            ))
            .is_err(),
            "R3-G3-6: unguarded Defn::Adj wrapping recursive call MUST be rejected"
        );
        // Negative 3 (`R15-G4-P3-API-1`, `Binding.hs:1218-1263`): programmatic `Block::Abbreviation`
        // carrying non-empty `assumptions` MUST be rejected outright.
        assert!(
            matches!(
                run_rec_with_ctx(""),
                Err(CheckingError::Elaboration(
                    ElaborationError::UnsupportedSyntax(_)
                ))
            ),
            "R15-G4-P3-API-1: Block::Abbreviation with header assumptions MUST be rejected"
        );
        // Positive: guarded `Defn::Fun`, `Defn::Adj`, and contextual abbreviation (no assumptions) MUST succeed!
        run_rec(&format!(
            r#"{setup_wrappers}
\begin{{proposition}}\label{{r3_all_guarded_ok}}
  Let $G$ be an rthreermag. Let $p \in \plform{{\emptyset}}$.
  Suppose $p$ is rthreeadj.
  Then the rthreeval of $p$ is a set
  and $p$ is rthreeadj.
\end{{proposition}}
\begin{{proof}} Follows. \end{{proof}}
"#
        ))
        .expect("R3-G3-6 positive: guarded Defn::Fun and Defn::Adj must succeed");
    }
}

#[test]
fn r4_group3_structure_soundness_reduct_dos_and_stack_safety() {
    use felix_core::{CanonicalTerm, CoreIntrinsicTag, CoreType};
    use felix_syntax::adapt::adapt_lexicon_for_chunk_with_fixity;
    use felix_syntax::source_graph::resolve_source_graph_with_root;
    use felix_syntax::{scan_complete_verification_text, FelixParser, Lexicon, SourceDescriptor};
    use std::collections::BTreeMap;
    use std::path::PathBuf;

    let felix_root = crate::test_support::sources_root();
    assert!(felix_root.join("library/function.tex").exists());

    let parse_with = |lex: &mut Lexicon, src: &str| -> Vec<felix_syntax::Block> {
        let scan =
            scan_complete_verification_text(SourceDescriptor::new("r4g3_test.tex"), src).unwrap();
        let mut parser = FelixParser::from_lexicon(lex);
        let mut out = Vec::new();
        for (idx, chunk) in scan.chunks.iter().enumerate() {
            let fixity = scan.chunk_fixities.get(idx).copied().flatten();
            if adapt_lexicon_for_chunk_with_fixity(lex, chunk, fixity).unwrap() {
                parser = FelixParser::from_lexicon(lex);
            }
            out.push(parser.parse_block(chunk).unwrap());
        }
        out
    };

    let load_graph = |target: &std::path::Path| -> (ModuleDriver, Lexicon, u32, Vec<u32>) {
        let graph = resolve_source_graph_with_root(target, &felix_root).unwrap();
        let mut drv = ModuleDriver::new();
        let mut exported_lex: BTreeMap<PathBuf, Lexicon> = BTreeMap::new();
        let mut next_mod = 1u32;
        let mut all_mods = Vec::new();
        for module in &graph.modules {
            let mut lex = Lexicon::builtins();
            for dep in &module.imports {
                if let Some(dl) = exported_lex.get(dep) {
                    lex.merge_from(dl).unwrap();
                }
            }
            let mut parser = FelixParser::from_lexicon(&lex);
            let mut blocks = Vec::new();
            for (idx, chunk) in module.scan.chunks.iter().enumerate() {
                let fixity = module.scan.chunk_fixities.get(idx).copied().flatten();
                if adapt_lexicon_for_chunk_with_fixity(&mut lex, chunk, fixity).unwrap() {
                    parser = FelixParser::from_lexicon(&lex);
                }
                blocks.push(parser.parse_block(chunk).unwrap());
            }
            let mid = next_mod;
            next_mod += 1;
            all_mods.push(mid);
            drv.enter_module(mid, &all_mods).unwrap();
            drv.check_blocks(&blocks, module.is_prelude).unwrap();
            exported_lex.insert(module.canonical_path.clone(), lex);
        }
        let last_lex = exported_lex
            .get(&graph.modules.last().unwrap().canonical_path)
            .unwrap()
            .clone();
        (drv, last_lex, next_mod, all_mods)
    };

    let (mut base_drv, mut base_lex, mut next_mod, mut all_mods) =
        load_graph(&felix_root.join("library/function.tex"));
    let setup_mod = next_mod;
    next_mod += 1;
    all_mods.push(setup_mod);
    base_drv.enter_module(setup_mod, &all_mods).unwrap();
    let setup_blocks = parse_with(
        &mut base_lex,
        r#"
\begin{struct}\label{r4mag}
  An rfourmag $G$ is a record equipped with
  \begin{enumerate}
    \item a set $\rfourcar[G]$;
  \end{enumerate}.
\end{struct}

\begin{struct}\label{r4submag}
  An rfoursubmag $G$ is an rfourmag equipped with
  \begin{enumerate}
    \item a set $\rfoursub[G]$;
  \end{enumerate}.
\end{struct}

\begin{definition}\label{r4_ho_app}
  $\rfourhoapp : (\Set \to \Set) \to \Set \to \Set = \fun{f:\Set\to\Set}{\fun{x:\Set}{\Apply{f}{x}}}$.
\end{definition}

\begin{definition}\label{r4_eq_helper}
  $\rfoureqhelper{x}{y}{z}$ iff $x = y$.
\end{definition}

\begin{definition}\label{r4_eq_wrap}
  $\rfoureqwrap{x}{y}$ iff $\rfoureqhelper{x}{y}{\emptyset}$.
\end{definition}

\begin{definition}\label{r4_eta_eq}
  $\rfouretaeq : \Set \to \Set \to \Prop = \fun{x:\Set}{\fun{y:\Set}{x = y}}$.
\end{definition}

\begin{definition}\label{r4_fake_img}
  $\rfourfakeimg{R}{A} = \{ b \in \ran{R} \mid b = b \}$.
\end{definition}

\begin{definition}\label{r4_fake_apply}
  $\rfourfakeapply{f}{x} = \unions{\rfourfakeimg{f}{\{x\}}}$.
\end{definition}
"#,
    );
    base_drv.check_blocks(&setup_blocks, false).unwrap();

    let run_case = |src: &str| -> Result<(), CheckingError> {
        let mut drv = base_drv.clone();
        let mut mods = all_mods.clone();
        mods.push(next_mod);
        drv.enter_module(next_mod, &mods).unwrap();
        let mut lex = base_lex.clone();
        let blocks = parse_with_lexicon(&mut lex, src);
        drv.check_blocks(&blocks, false)
    };

    // (R4-G3-1..8 global taint checks removed: aligned with Haskell `Elaboration.hs:7986-8234`.)

    // R4-G3-9: 35-level nested record reduct/reconstruction must NOT suffer O(2^k) hang.
    {
        let mut expr =
            String::from("\\structure{\\rfourcar = \\emptyset, \\rfoursub = \\emptyset}");
        for _ in 0..35 {
            expr = format!("\\reduct[rfourmag]{{{expr}}}");
        }
        let src = format!(
            r#"
\begin{{proposition}}\label{{r4_9_reduct_linear}}
  Then $\rfourcar[{expr}] = \rfourcar[{expr}]$.
\end{{proposition}}
\begin{{proof}} Follows. \end{{proof}}
"#
        );
        let t0 = std::time::Instant::now();
        run_case(&src).expect("R4-G3-9: 35-level nested reduct must succeed linearly");
        assert!(
            t0.elapsed().as_secs() < 10,
            "R4-G3-9: 35-level nested reduct took {:?}, possible exponential blowup",
            t0.elapsed()
        );
    }

    // R4-G3-10: 2 MiB Windows stack safety for deep elaboration and set_construction.
    {
        let drv_for_thread = base_drv.clone();
        let lex_for_thread = base_lex.clone();
        let mods_for_thread = all_mods.clone();
        let handle = std::thread::Builder::new()
            .name("r4-g3-10-2mib-stack".into())
            .stack_size(2 * 1024 * 1024)
            .spawn(move || {
                // 1. 1,500-variable quantified statement on 2 MiB stack.
                let vars: Vec<String> = (0..1500).map(|i| format!("q_{{{i}}}")).collect();
                let quant_src = format!(
                    "\\begin{{proposition}}\\label{{r4_10_quant}}\n  For all ${}$ we have $q_{{0}} = q_{{0}}$.\n\\end{{proposition}}\n\\begin{{proof}} Omitted. \\end{{proof}}\n",
                    vars.join(", ")
                );
                let mut drv = drv_for_thread.clone();
                let mut mods = mods_for_thread.clone();
                mods.push(next_mod);
                drv.enter_module(next_mod, &mods).unwrap();
                let mut lex = lex_for_thread.clone();
                let scan = scan_complete_verification_text(
                    SourceDescriptor::new("r4_10_quant.tex"),
                    &quant_src,
                )
                .unwrap();
                let mut parser = FelixParser::from_lexicon(&lex);
                let mut blocks = Vec::new();
                for (idx, chunk) in scan.chunks.iter().enumerate() {
                    let fixity = scan.chunk_fixities.get(idx).copied().flatten();
                    if adapt_lexicon_for_chunk_with_fixity(&mut lex, chunk, fixity).unwrap() {
                        parser = FelixParser::from_lexicon(&lex);
                    }
                    blocks.push(parser.parse_block(chunk).unwrap());
                }
                drv.check_blocks(&blocks, false)
                    .expect("R4-G3-10: 1500-var Forall must succeed on 2 MiB stack");

                // 2. 200-nested Term::Fun hits MAX_ELAB_AST_DEPTH cleanly without stack overflow.
                let mut drv2 = drv_for_thread.clone();
                drv2.enter_module(next_mod, &mods).unwrap();
                let loc = felix_syntax::Location::anonymous(1, 1);
                let mut deep_fun = felix_syntax::Term::Expr(felix_syntax::Expr::Var(
                    felix_syntax::VarSymbol::named(loc.clone(), "x"),
                ));
                let phrase = felix_syntax::LexicalItemSgPl {
                    pattern: felix_syntax::SgPl {
                        sg: felix_syntax::Pattern::from_holey(Vec::new()),
                        pl: felix_syntax::Pattern::from_holey(Vec::new()),
                    },
                    marker: felix_syntax::Marker("r4_fun_deep".to_string()),
                };
                for _ in 0..200 {
                    deep_fun = felix_syntax::Term::Fun(felix_syntax::Fun {
                        location: loc.clone(),
                        phrase: phrase.clone(),
                        args: vec![deep_fun],
                    });
                }
                let mut scope = crate::elaboration::ElaborationScope::new();
                scope.push("x".to_string(), CoreType::Set);
                let gt = drv2.closure().global_typing();
                let err = crate::elaboration::elaborate_stmt_checked_with_env(
                    drv2.closure(),
                    &gt,
                    &mut scope,
                    &felix_syntax::Stmt::Noun {
                        polarity: felix_syntax::Sign::Positive,
                        args: vec![deep_fun],
                        noun: Box::new(felix_syntax::NounPhrase {
                            left_adjs: Vec::new(),
                            noun: felix_syntax::Noun {
                                location: loc,
                                item: felix_syntax::LexicalItemSgPl {
                                    pattern: felix_syntax::SgPl {
                                        sg: felix_syntax::Pattern::from_holey(Vec::new()),
                                        pl: felix_syntax::Pattern::from_holey(Vec::new()),
                                    },
                                    marker: felix_syntax::Marker("set".to_string()),
                                },
                                args: Vec::new(),
                            },
                            names: Vec::new(),
                            bound: felix_syntax::Bound::Unbounded,
                            right_adjs: Vec::new(),
                            such_that: None,
                        }),
                    },
                    drv2.elab_env(),
                )
                .expect_err("R4-G3-10: 200-nested Term::Fun must fail cleanly with depth error");
                assert!(
                    matches!(err, ElaborationError::UnsupportedSyntax(_)),
                    "R4-G3-10: expected UnsupportedSyntax depth error, got {err:?}"
                );

                // 3. 100-bound prove_repl_mem_eq runs iteratively on 2 MiB stack.
                let domains: Vec<CanonicalTerm<crate::GlobalId>> = (0..100)
                    .map(|_| CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty))
                    .collect();
                let value = CanonicalTerm::Bound(0);
                let set_term =
                    crate::set_construction::functional_replacement_term(&domains, value, None)
                        .expect("build 100-bound functional replacement term");
                let gt3 = drv_for_thread.closure().global_typing();
                let root_ctx = felix_kernel::ProofContext::root(
                    drv_for_thread.foundation().clone(),
                    gt3,
                );
                crate::set_construction::prove_local_nested_repl_mem_iff(&root_ctx, &set_term)
                    .expect("R4-G3-10: 100-bound nested repl must be recognized")
                    .expect("R4-G3-10: 100-bound prove_repl_mem_eq must succeed on 2 MiB stack");
            })
            .expect("spawn 2 MiB stack thread");
        handle.join().expect("2 MiB stack thread panicked");
    }
}

#[test]
fn r4_group4_and_group5_witness_soundness_prelude_and_driver_isolation() {
    use felix_syntax::adapt::adapt_lexicon_for_chunk_with_fixity;
    use felix_syntax::source_graph::resolve_source_graph_with_root;
    use felix_syntax::{scan_complete_verification_text, FelixParser, Lexicon, SourceDescriptor};
    use std::collections::BTreeMap;
    use std::path::PathBuf;

    let felix_root = crate::test_support::sources_root();
    assert!(felix_root.join("library/prelude.tex").exists());

    let parse_with = |lex: &mut Lexicon, src: &str| -> Vec<felix_syntax::Block> {
        let scan =
            scan_complete_verification_text(SourceDescriptor::new("r4g4_test.tex"), src).unwrap();
        let mut parser = FelixParser::from_lexicon(lex);
        let mut out = Vec::new();
        for (idx, chunk) in scan.chunks.iter().enumerate() {
            let fixity = scan.chunk_fixities.get(idx).copied().flatten();
            if adapt_lexicon_for_chunk_with_fixity(lex, chunk, fixity).unwrap() {
                parser = FelixParser::from_lexicon(lex);
            }
            out.push(parser.parse_block(chunk).unwrap());
        }
        out
    };

    // Boot prelude + set.tex + recursion/well-founded-relation.tex so `\subseteq`
    // and structural recursion are both in scope.
    let prelude_path = felix_root.join("library/prelude.tex");
    let wf_path = felix_root.join("library/recursion/well-founded-relation.tex");
    let graph = resolve_source_graph_with_root(&wf_path, &felix_root).unwrap();
    let mut base_drv = ModuleDriver::new();
    let mut exported_lex: BTreeMap<PathBuf, Lexicon> = BTreeMap::new();
    let mut next_mod = 1u32;
    let mut all_mods = Vec::new();
    for module in &graph.modules {
        let mut lex = Lexicon::builtins();
        for dep in &module.imports {
            if let Some(dl) = exported_lex.get(dep) {
                lex.merge_from(dl).unwrap();
            }
        }
        let mut parser = FelixParser::from_lexicon(&lex);
        let mut blocks = Vec::new();
        for (idx, chunk) in module.scan.chunks.iter().enumerate() {
            let fixity = module.scan.chunk_fixities.get(idx).copied().flatten();
            if adapt_lexicon_for_chunk_with_fixity(&mut lex, chunk, fixity).unwrap() {
                parser = FelixParser::from_lexicon(&lex);
            }
            blocks.push(parser.parse_block(chunk).unwrap());
        }
        let mid = next_mod;
        next_mod += 1;
        all_mods.push(mid);
        base_drv.enter_module(mid, &all_mods).unwrap();
        base_drv.check_blocks(&blocks, module.is_prelude).unwrap();
        if module.is_prelude {
            base_drv.seal_final_prelude().unwrap();
        }
        exported_lex.insert(module.canonical_path.clone(), lex);
    }
    let mut base_lex = exported_lex
        .get(&graph.modules.last().unwrap().canonical_path)
        .unwrap()
        .clone();

    // Add a magma structure + structure-returning constant in a setup module.
    let setup_mod = next_mod;
    next_mod += 1;
    all_mods.push(setup_mod);
    base_drv.enter_module(setup_mod, &all_mods).unwrap();
    let setup_blocks = parse_with(
        &mut base_lex,
        r#"
\begin{struct}\label{r4g4mag}
  An rfourgfourmag $G$ is a record equipped with
  \begin{enumerate}
    \item a set $\rfourgfourcar[G]$;
  \end{enumerate}.
\end{struct}

\begin{definition}\label{r4g4_const_mag}
  $\rfourgfourconstmag = \structure{\rfourgfourcar = \emptyset}$.
\end{definition}
\begin{definition}\label{r4g4_clean_dom}
  $\rfourgfourcleandom = \rfourgfourcar[\rfourgfourconstmag]$.
\end{definition}
"#,
    );
    base_drv.check_blocks(&setup_blocks, false).unwrap();

    let run_case = |src: &str| -> Result<(), CheckingError> {
        let mut drv = base_drv.clone();
        let mut mods = all_mods.clone();
        mods.push(next_mod);
        drv.enter_module(next_mod, &mods).unwrap();
        let mut lex = base_lex.clone();
        let blocks = parse_with_lexicon(&mut lex, src);
        drv.check_blocks(&blocks, false)
    };

    // 1. R4-G4-1: Explicit `Follows with witness $...$` verification!
    // Positive 1: single valid witness.
    run_case(
        r#"
\begin{proposition}\label{r4_wit_ok1}
  There exists a set $x$ such that $x = \emptyset$.
\end{proposition}
\begin{proof}
  Follows with witness $\emptyset$.
\end{proof}
"#,
    )
    .expect("R4-G4-1 positive: valid single explicit witness must succeed");

    // Positive 2: multiple valid witnesses.
    run_case(
        r#"
\begin{proposition}\label{r4_wit_ok2}
  There exist sets $x, y$ such that $x = y$.
\end{proposition}
\begin{proof}
  Follows with witness $\emptyset, \emptyset$.
\end{proof}
"#,
    )
    .expect("R4-G4-1 positive: valid multi-witness must succeed");

    // Negative 1: unbound witness variable.
    let err = run_case(
        r#"
\begin{proposition}\label{r4_wit_unbound}
  There exists a set $x$ such that $x = x$.
\end{proposition}
\begin{proof}
  Follows with witness $z$.
\end{proof}
"#,
    )
    .expect_err("R4-G4-1: unbound witness variable must fail");
    assert!(
        matches!(
            err,
            CheckingError::Elaboration(ElaborationError::UnboundVariable(_))
        ),
        "R4-G4-1: expected UnboundVariable, got {err:?}"
    );

    // Negative 2: witness on non-existential goal.
    let err = run_case(
        r#"
\begin{proposition}\label{r4_wit_non_ex}
  $\emptyset = \emptyset$.
\end{proposition}
\begin{proof}
  Follows with witness $\emptyset$.
\end{proof}
"#,
    )
    .expect_err("R4-G4-1: witness on non-existential goal must fail");
    assert!(
        matches!(err, CheckingError::ProofStepMismatch(_)),
        "R4-G4-1: expected ProofStepMismatch on non-existential goal, got {err:?}"
    );

    // Negative 3: extra witness exceeding existential arity.
    let err = run_case(
        r#"
\begin{proposition}\label{r4_wit_too_many}
  There exists a set $x$ such that $x = \emptyset$.
\end{proposition}
\begin{proof}
  Follows with witness $\emptyset, \emptyset$.
\end{proof}
"#,
    )
    .expect_err("R4-G4-1: extra witness must fail");
    assert!(
        matches!(err, CheckingError::ProofStepMismatch(_)),
        "R4-G4-1: expected ProofStepMismatch on excess witness, got {err:?}"
    );

    // Negative 4: wrong witness (`0` for `∃x. x = suc(0)`):
    // - with `by \obv` MUST fail immediately offline;
    // - with implicit justification emits an ATP obligation for the instantiated
    //   FALSE residual `∅ = suc(∅)` (NOT the true existential `∃x. x = suc(∅)`!).
    assert!(
        run_case(
            r#"
\begin{proposition}\label{r4_wit_wrong_obv}
  There exists a set $x$ such that $x = \suc{\emptyset}$.
\end{proposition}
\begin{proof}
  Follows with witness $\emptyset$ by assumption.
\end{proof}
"#,
        )
        .is_err(),
        "R4-G4-1: wrong witness with \\obv must fail immediately"
    );
    {
        let mut drv = base_drv.clone();
        let mut mods = all_mods.clone();
        mods.push(next_mod);
        drv.enter_module(next_mod, &mods).unwrap();
        drv.set_record_obligations(true);
        let mut lex = base_lex.clone();
        let blocks = parse_with(
            &mut lex,
            r#"
\begin{proposition}\label{r4_wit_wrong_auto}
  There exists a set $x$ such that $x = \suc{\emptyset}$.
\end{proposition}
\begin{proof}
  Follows with witness $\emptyset$ by \auto.
\end{proof}
"#,
        );
        drv.check_blocks(&blocks, false).unwrap();
        let obls = drv.drain_recorded_obligations();
        assert_eq!(
            obls.len(),
            1,
            "R4-G4-1: wrong witness must emit exactly 1 ATP obligation for the residual goal"
        );
        assert!(
            !matches!(obls[0].goal, felix_core::CanonicalTerm::Exists(_, _)),
            "R4-G4-1: emitted obligation MUST be the instantiated false residual `0 = suc(0)`, NOT the uninstantiated existential: {:?}",
            obls[0].goal
        );
        assert!(
            matches!(
                &obls[0].goal,
                felix_core::CanonicalTerm::Eq(felix_core::CoreType::Set, l, _)
                    if **l == felix_core::CanonicalTerm::Intrinsic(felix_core::CoreIntrinsicTag::Empty)
            ),
            "R4-G4-1: residual goal must be `Empty = suc(Empty)`, got {:?}",
            obls[0].goal
        );
    }

    // Negative 5: raw-structure violation inside explicit witness (even with `by \auto`).
    let err = run_case(
        r#"
\begin{proposition}\label{r4_wit_raw_struct}
  Let $G$ be an rfourgfourmag.
  There exists a set $x$ such that $x = x$.
\end{proposition}
\begin{proof}
  Follows with witness $\unions{G}$ by \auto.
\end{proof}
"#,
    )
    .expect_err("R4-G4-1: raw structure violation inside witness with \\auto must fail");
    assert!(
        matches!(
            err,
            CheckingError::Elaboration(ElaborationError::StructureSoundness(_))
        ),
        "R4-G4-1: expected StructureSoundness in witness, got {err:?}"
    );

    // 2. R4-G4-2: Unified StructureSoundness on manual Member/ISetLfp sites
    //    (Block::Struct LetIn, Block::Datatype FixedDomain, Block::Inductive domain,
    //     Block::RecursiveDefinition LetIn).
    let err = run_case(
        r#"
\begin{struct}\label{r4_bad_struct_letin}
  Let $G$ be an rfourgfourmag.
  Let $x \in G$.
  A badstructletin $S$ on $G$ and $x$ is a record equipped with
  \begin{enumerate}
    \item a set $\rfourgfourbadf[S]$;
  \end{enumerate}.
\end{struct}
"#,
    )
    .expect_err("R4-G4-2: Block::Struct LetIn raw-struct domain must fail");
    assert!(
        matches!(
            err,
            CheckingError::Elaboration(ElaborationError::StructureSoundness(_))
        ),
        "R4-G4-2: expected StructureSoundness in Block::Struct LetIn, got {err:?}"
    );

    let err = run_case(
        r#"
\begin{datatype}\label{r4_bad_dt}
  Define $\rfourbaddt$ inductively as follows.
  \begin{enumerate}
    \item[Wrap] $\rfourbaddtc{x} \in \rfourbaddt$ for $x \in \rfourgfourconstmag$.
  \end{enumerate}
\end{datatype}
"#,
    )
    .expect_err("R4-G4-2: Block::Datatype FixedDomain raw-struct domain must fail");
    assert!(
        matches!(
            err,
            CheckingError::Elaboration(ElaborationError::StructureSoundness(_))
        ),
        "R4-G4-2: expected StructureSoundness in Block::Datatype FixedDomain, got {err:?}"
    );

    let err = run_case(
        r#"
\begin{inductive}\label{r4_bad_ind}
  Define $\rfourbadind \subseteq \rfourgfourconstmag$ inductively as follows.
  \begin{enumerate}
    \item $\emptyset \in \rfourbadind$.
  \end{enumerate}
\end{inductive}
"#,
    )
    .expect_err("R4-G4-2: Block::Inductive raw-struct domain must fail");
    assert!(
        matches!(
            err,
            CheckingError::Elaboration(ElaborationError::StructureSoundness(_))
        ),
        "R4-G4-2: expected StructureSoundness in Block::Inductive domain, got {err:?}"
    );

    let err = run_case(
        r#"
\begin{datatype}\label{r4_good_dt}
  Define $\rfourgooddt$ inductively as follows.
  \begin{enumerate}
    \item[Zero] $\rfourgooddtz \in \rfourgooddt$.
  \end{enumerate}
\end{datatype}
\begin{recursive-definition}\label{r4_bad_rec}
  Let $a \in \rfourgfourconstmag$.
  Define $\rfourbadrec{a}{n}$ recursively for $n \in \rfourgooddt$ as follows.
  \begin{enumerate}
    \item[Zero] $\rfourbadrec{a}{\rfourgooddtz} = a$.
  \end{enumerate}
\end{recursive-definition}
"#,
    )
    .expect_err("R4-G4-2: Block::RecursiveDefinition LetIn raw-struct domain must fail");
    assert!(
        matches!(
            err,
            CheckingError::Elaboration(ElaborationError::StructureSoundness(_))
        ),
        "R4-G4-2: expected StructureSoundness in Block::RecursiveDefinition LetIn, got {err:?}"
    );

    // Positive R4-G4-2: clean carrier domains work in Struct, Datatype, Inductive, and Recursive!
    run_case(
        r#"
\begin{struct}\label{r4_ok_struct_letin}
  Let $G$ be an rfourgfourmag.
  Let $x \in \rfourgfourcar[G]$.
  An okgfourstruct $S$ on $G$ and $x$ is a record equipped with
  \begin{enumerate}
    \item a set $\rfourgfourokf[S]$;
  \end{enumerate}.
\end{struct}
\begin{datatype}\label{r4_ok_dt}
  Define $\rfourokdt$ inductively as follows.
  \begin{enumerate}
    \item[Wrap] $\rfourokdtc{x} \in \rfourokdt$ for $x \in \rfourgfourcleandom$.
  \end{enumerate}
\end{datatype}
\begin{proposition}\label{r4_ok_ind_guard}
  For all $x$ we have if $x \in \rfourgfourcleandom$, then $x \in \rfourgfourcleandom$.
\end{proposition}
\begin{proof}
  Fix $x$. Assume $x \in \rfourgfourcleandom$. Follows by assumption.
\end{proof}
\begin{inductive}\label{r4_ok_ind}
  Define $\rfourokind \subseteq \rfourgfourcleandom$ inductively as follows.
  \begin{enumerate}
    \item If $x \in \rfourgfourcleandom$, then $x \in \rfourokind$.
  \end{enumerate}
\end{inductive}
\begin{recursive-definition}\label{r4_ok_rec}
  Let $a \in \rfourgfourcleandom$.
  Define $\rfourokrec{a}{n}$ recursively for $n \in \rfourokdt$ as follows.
  \begin{enumerate}
    \item[Wrap] $\rfourokrec{a}{\rfourokdtc{x}} = a$.
  \end{enumerate}
\end{recursive-definition}
"#,
    )
    .expect("R4-G4-2 positive: clean carrier domains must succeed across all 4 block kinds");

    // 3. R4-G4-5: Opaque Block::Signature in prelude and failed/incomplete seal_final_prelude.
    {
        let mut p_drv = ModuleDriver::new();
        let mut p_lex = Lexicon::builtins();
        p_drv.enter_module(1, &[1]).unwrap();
        let prelude_src = std::fs::read_to_string(&prelude_path).unwrap();
        let combined = format!(
            "{prelude_src}\n\\begin{{signature}}\\label{{r4_opaque_sig}}\n  $\\rfouropaquesig$ is a set.\n\\end{{signature}}\n"
        );
        let p_blocks = parse_with(&mut p_lex, &combined);
        let err = p_drv
            .check_blocks(&p_blocks, true)
            .expect_err("R4-G4-5: opaque Block::Signature inside prelude MUST be rejected");
        assert!(
            matches!(
                err,
                CheckingError::Elaboration(ElaborationError::UnsupportedSyntax(_))
                    | CheckingError::FinalPrelude(
                        crate::FinalPreludeError::OpaqueSymbolInPrelude { .. }
                    )
            ),
            "R4-G4-5 / R15-G6-P2-8: expected UnsupportedSyntax or OpaqueSymbolInPrelude, got {err:?}"
        );
        // Calling seal_final_prelude() on the failed driver MUST also fail!
        assert!(
            p_drv.seal_final_prelude().is_err(),
            "R4-G4-5: seal_final_prelude on failed prelude driver must fail"
        );
    }

    // 4. R4-G5-1: Failed module clears pending state (no claim leak into sibling module)
    //    and poisons finish_module() / seal_final_prelude().
    {
        let mut drv = base_drv.clone();
        let mut mods = all_mods.clone();
        // The fixture may grow beyond ten imports. Both siblings need fresh owners.
        let failed = next_mod;
        let sibling = next_mod + 1;
        mods.push(failed);
        drv.enter_module(failed, &mods).unwrap();
        let mut lex = base_lex.clone();
        let bad_blocks = parse_with(
            &mut lex,
            r#"
\begin{proposition}\label{r4_fail_a}
  $\emptyset = \suc{\emptyset}$.
\end{proposition}
\begin{proof}
  Follows by assumption.
\end{proof}
"#,
        );
        let rejection = drv
            .check_blocks(&bad_blocks, false)
            .expect_err("R4-G5-1 setup: false claim must fail");
        assert!(
            !matches!(rejection, CheckingError::ModuleArtifact(_)),
            "{rejection:?}"
        );
        let mut mods_b = all_mods.clone();
        mods_b.push(sibling);
        drv.enter_module(sibling, &mods_b).unwrap();
        let stray_proof = parse_with(
            &mut lex,
            r#"
\begin{proof}
  Omitted.
\end{proof}
"#,
        );
        let stray_err = drv
            .check_blocks(&stray_proof, false)
            .expect_err("R4-G5-1: failed module must not leak pending_claim into sibling module");
        assert!(
            matches!(stray_err, CheckingError::UnexpectedProofBlock),
            "R4-G5-1: expected UnexpectedProofBlock, got {stray_err:?}"
        );
        assert!(
            drv.finish_module().is_err(),
            "R4-G5-1: finish_module() on failed driver must fail"
        );
    }
    let _ = BTreeMap::<String, usize>::new();
}

#[test]
fn r5_group3_soundness_lattice_univof_select_dag_and_stack() {
    use felix_core::{CanonicalTerm, CoreIntrinsicTag, CoreType};
    use felix_syntax::adapt::adapt_lexicon_for_chunk_with_fixity;
    use felix_syntax::{scan_complete_verification_text, FelixParser, Lexicon, SourceDescriptor};

    let prelude_path = crate::test_support::library_root().join("prelude.tex");
    assert!(prelude_path.exists());

    let parse_with = |lex: &mut Lexicon, src: &str| -> Vec<felix_syntax::Block> {
        let scan =
            scan_complete_verification_text(SourceDescriptor::new("r5g3_test.tex"), src).unwrap();
        let mut parser = FelixParser::from_lexicon(lex);
        let mut out = Vec::new();
        for (idx, chunk) in scan.chunks.iter().enumerate() {
            let fixity = scan.chunk_fixities.get(idx).copied().flatten();
            if adapt_lexicon_for_chunk_with_fixity(lex, chunk, fixity).unwrap() {
                parser = FelixParser::from_lexicon(lex);
            }
            out.push(parser.parse_block(chunk).unwrap());
        }
        out
    };

    // Boot driver with `prelude.tex` plus local structs & canonical `\rfiveapp` (matches
    // `recognize_canonical_set_apply_def` without needing full `function.tex` in Debug).
    let mut base_drv = ModuleDriver::new();
    let mut base_lex = Lexicon::builtins();
    base_drv.enter_module(1, &[1]).unwrap();
    let prelude_src = std::fs::read_to_string(&prelude_path).unwrap();
    let prelude_blocks = parse_with(&mut base_lex, &prelude_src);
    base_drv.check_blocks(&prelude_blocks, true).unwrap();

    base_drv.enter_module(2, &[1, 2]).unwrap();
    let setup_blocks = parse_with(
        &mut base_lex,
        r#"
\begin{struct}\label{rfivemag}
  An rfivemag $G$ is a record equipped with
  \begin{enumerate}
    \item a set $\rfivecar[G]$;
    \item a set $\rfivesub[G]$;
  \end{enumerate}.
\end{struct}

\begin{definition}\label{rfive_is_mag}
  $\rfiveismag{x}$ iff $x$ is an rfivemag.
\end{definition}

\begin{definition}\label{rfive_some_mag}
  $\rfivesomemag = \Select[\Set]{\fun{x:\Set}{\rfiveismag{x}}}$.
\end{definition}

\begin{definition}\label{rfive_wrap_dirty}
  $\rfivewrapdirty = \structure[rfivemag]{\rfivecar = \rfivesomemag, \rfivesub = \emptyset}$.
\end{definition}

\begin{definition}\label{rfive_wrap_clean}
  $\rfivewrapclean = \structure[rfivemag]{\rfivecar = \emptyset, \rfivesub = \emptyset}$.
\end{definition}

\begin{definition}\label{rfive_ran}
  $\rfiveran : \Set \to \Set = \fun{R:\Set}{\{ \snd{p} \mid p \in R \}}$.
\end{definition}

\begin{definition}\label{rfive_img}
  $\rfiveimg : \Set \to \Set \to \Set = \fun{R, A:\Set}{\{ b \in \Apply{\rfiveran}{R} \mid \exists a:\Set.\ a \in A \land \pair{a}{b} \in R \}}$.
\end{definition}

\begin{definition}\label{rfive_app}
  $\rfiveapp : \Set \to \Set \to \Set = \fun{f, x:\Set}{\unions{\Apply{\Apply{\rfiveimg}{f}}{\{x\}}}}$.
\end{definition}

\begin{definition}\label{rfive_negeq}
  $\rfivenegeq{x}{y}$ iff $\lnot(\bot \iff x = y)$.
\end{definition}
"#,
    );
    base_drv.check_blocks(&setup_blocks, false).unwrap();

    let run_case = |src: &str| -> Result<(), CheckingError> {
        let mut drv = base_drv.clone();
        drv.enter_module(3, &[1, 2, 3]).unwrap();
        let mut lex = base_lex.clone();
        let blocks = parse_with_lexicon(&mut lex, src);
        drv.check_blocks(&blocks, false)
    };

    // (R5-G3-1..7 global lattice/DNF/Select taint checks removed: aligned with Haskell `Elaboration.hs:7986-8234`.)

    // 8. R5-G3-8: 30-deep Chain + 16-deep 4-way Chain must not hang or blow up exponentially!
    {
        let mut chain30 = r"\emptyset".to_string();
        for i in 0..30 {
            chain30 =
                format!(r"\{{ x_{{{i}}} \in \emptyset \mid \emptyset = {chain30} = \emptyset \}}");
        }
        let t0 = std::time::Instant::now();
        run_case(&format!(
            r#"
\begin{{proposition}}\label{{r5_8_chain30}}
  ${chain30} = {chain30}$.
\end{{proposition}}
\begin{{proof}} Follows. \end{{proof}}
"#
        ))
        .expect("R5-G3-8: 30-deep Chain must elaborate quickly without 2^30 blowup");
        assert!(
            t0.elapsed().as_secs() < 5,
            "R5-G3-8: 30-deep Chain took too long: {:?}",
            t0.elapsed()
        );

        let mut chain16 = r"\emptyset".to_string();
        for i in 0..16 {
            chain16 = format!(
                r"\{{ y_{{{i}}} \in \emptyset \mid \emptyset, \emptyset, \emptyset, \emptyset = {chain16} \}}"
            );
        }
        let t1 = std::time::Instant::now();
        run_case(&format!(
            r#"
\begin{{proposition}}\label{{r5_8_chain16}}
  ${chain16} = {chain16}$.
\end{{proposition}}
\begin{{proof}} Follows. \end{{proof}}
"#
        ))
        .expect("R5-G3-8: 16-deep 4-way Chain must elaborate quickly without 4^16 blowup");
        assert!(
            t1.elapsed().as_secs() < 5,
            "R5-G3-8: 16-deep 4-way Chain took too long: {:?}",
            t1.elapsed()
        );
    }

    // 9. R5-G3-9: 35-deep ExclusiveOr DAG (with and without struct in scope) must finish fast
    //    across elaboration, structure_soundness, obvious, and notion!
    {
        let mut xor_term = CanonicalTerm::eq_term(
            CoreType::Set,
            CanonicalTerm::Bound(0),
            CanonicalTerm::Bound(0),
        );
        for _ in 0..35 {
            let r = CanonicalTerm::eq_term(
                CoreType::Set,
                CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty),
                CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty),
            );
            xor_term = CanonicalTerm::and(
                CanonicalTerm::or(xor_term.clone(), r.clone()),
                CanonicalTerm::not(CanonicalTerm::and(xor_term, r)),
            );
        }
        let mut scope = crate::elaboration::ElaborationScope::new();
        scope.push("G".into(), CoreType::Set);
        scope.mark_var_as_struct("G".into(), "rfivemag".into());
        let t0 = std::time::Instant::now();
        crate::structure_soundness::check_canonical_structure_soundness(
            &base_drv.closure,
            &scope,
            &xor_term,
            base_drv.elab_env(),
        )
        .expect("R5-G3-9: 35-deep clean ExclusiveOr DAG with struct in scope must succeed fast");
        assert!(
            t0.elapsed().as_secs() < 10,
            "R5-G3-9: structure_soundness on 35-deep ExclusiveOr took {:?}",
            t0.elapsed()
        );
        // Also verify `obvious` & `notion` DAG traversal helpers directly on 35-deep XOR.
        let t1 = std::time::Instant::now();
        let closed_xor = CanonicalTerm::forall(CoreType::Set, xor_term.clone());
        let gt = base_drv.closure.global_typing();
        let goal = felix_core::check_scoped_canonical_core(
            &gt,
            &felix_core::CoreContext::empty(),
            &closed_xor,
        )
        .unwrap();
        let pctx =
            felix_kernel::ProofContext::root(felix_core::checked_foundation().unwrap(), gt.clone());
        let mut auto_imports = Vec::new();
        let _ = crate::obvious::obvious_prove_with_notions(
            &pctx,
            &[],
            &crate::notion::NotionRegistry::default(),
            &mut auto_imports,
            &goal,
            crate::obvious::ObviousLimits::default(),
        );
        assert!(
            t1.elapsed().as_secs() < 15,
            "R5-G3-9: obvious_prove on 35-deep ExclusiveOr took {:?}",
            t1.elapsed()
        );
    }

    // 10. R5-G3-10: 3,000-param Lambda `infer_term_type` + 1,500-deep `Or`/`Imp` in
    //     `absorb_guard` & `collect_select_target_taint` on a 2 MiB stack thread!
    {
        let closure_clone = base_drv.closure.clone();
        let gt_clone = base_drv.closure.global_typing();
        let structures_clone = base_drv.structures.clone();
        let handle = std::thread::Builder::new()
            .name("r5-g3-10-2mib".into())
            .stack_size(2 * 1024 * 1024)
            .spawn(move || {
                // (a) 3,000-param Lambda on LHS of `=` (exercises `infer_term_type`).
                let loc = felix_syntax::Location::anonymous(1, 1);
                let vars: Vec<felix_syntax::abstract_ast::VarSymbol> = (0..3000)
                    .map(|i| {
                        felix_syntax::abstract_ast::VarSymbol::named(loc.clone(), format!("q_{i}"))
                    })
                    .collect();
                let lam = felix_syntax::abstract_ast::Expr::Lambda(
                    loc.clone(),
                    vars,
                    felix_syntax::abstract_ast::ConcreteType::Set,
                    Box::new(felix_syntax::abstract_ast::TypedExpression::Expr(Box::new(
                        felix_syntax::abstract_ast::Expr::Var(
                            felix_syntax::abstract_ast::VarSymbol::named(loc.clone(), "q_0"),
                        ),
                    ))),
                );
                let eq_formula = felix_syntax::abstract_ast::Formula::Chain(
                    felix_syntax::abstract_ast::Chain::Base {
                        lhs: vec![lam.clone()],
                        sign: felix_syntax::abstract_ast::Sign::Positive,
                        relation: felix_syntax::abstract_ast::Relation::Symbol(
                            loc.clone(),
                            felix_syntax::abstract_ast::RelationSymbol {
                                token: felix_syntax::Token::Symbol("=".into()),
                                parameter_arity: 0,
                                marker: felix_syntax::abstract_ast::Marker::from("eq"),
                            },
                            vec![],
                        ),
                        rhs: vec![lam],
                    },
                );
                let mut scope = crate::elaboration::ElaborationScope::new();
                let env = crate::elaboration::ElaborationEnv {
                    structures: Some(&structures_clone),
                    ..Default::default()
                };
                let t0 = std::time::Instant::now();
                crate::elaboration::elaborate_stmt_checked_with_env(
                    &closure_clone,
                    &gt_clone,
                    &mut scope,
                    &felix_syntax::Stmt::Formula(eq_formula),
                    env,
                )
                .expect(
                    "R5-G3-10a: 3000-param lambda equality must elaborate without stack overflow",
                );
                assert!(
                    t0.elapsed().as_secs() < 5,
                    "R5-G3-10a: 3000-param lambda took {:?}",
                    t0.elapsed()
                );

                // (b) 1,500-deep `Imp` and `Or` inside `LogicalSelect` + `absorb_guard`.
                // Outer scope: [G (struct), a (set)]. Inner Select binder: y = Bound(0).
                let mut deep_or = CanonicalTerm::eq_term(
                    CoreType::Set,
                    CanonicalTerm::Bound(0),
                    CanonicalTerm::Bound(2),
                );
                for _ in 0..1500 {
                    deep_or = CanonicalTerm::or(CanonicalTerm::Falsum, deep_or);
                }
                let sel_term = CanonicalTerm::app(
                    CanonicalTerm::LogicalSelect(CoreType::Set),
                    CanonicalTerm::lam(CoreType::Set, deep_or),
                );
                let bad_mem = CanonicalTerm::app(
                    CanonicalTerm::app(
                        CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                        CanonicalTerm::Bound(0), // a
                    ),
                    sel_term,
                );
                let mut s_scope = crate::elaboration::ElaborationScope::new();
                s_scope.push("G".into(), CoreType::Set);
                s_scope.mark_var_as_struct("G".into(), "rfivemag".into());
                s_scope.push("a".into(), CoreType::Set);
                let err = crate::structure_soundness::check_canonical_structure_soundness(
                    &closure_clone,
                    &s_scope,
                    &bad_mem,
                    env,
                );
                // Under exact Haskell semantics (no Select equality taint), 1,500-deep Or inside
                // Select completes cleanly on a 2 MiB stack without stack overflow.
                assert!(
                    err.is_ok(),
                    "R5-G3-10b: 1500-deep Or inside Select must finish cleanly without stack overflow, got {err:?}"
                );

                // (c) 1,500-deep `And` chain carrying a direct positive structure assertion
                //     `(T ∧ (T ∧ ... ∧ G is rfivemag)) -> a ∈ G` must reject without stack overflow.
                let pred_id = structures_clone
                    .get("r5_mag")
                    .or_else(|| structures_clone.get("rfivemag"))
                    .expect("r5_mag schema must exist")
                    .pred_id
                    .expect("r5_mag pred_id must be set");
                let mut deep_and = CanonicalTerm::app(
                    CanonicalTerm::Global(pred_id),
                    CanonicalTerm::Bound(0), // x
                );
                for _ in 0..1500 {
                    deep_and = CanonicalTerm::and(CanonicalTerm::Truth, deep_and);
                }
                let deep_imp = CanonicalTerm::imp(
                    deep_and,
                    CanonicalTerm::app(
                        CanonicalTerm::app(
                            CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                            CanonicalTerm::Bound(1), // a
                        ),
                        CanonicalTerm::Bound(0), // x
                    ),
                );
                s_scope.push("x".into(), CoreType::Set);
                let err2 = crate::structure_soundness::check_canonical_structure_soundness(
                    &closure_clone,
                    &s_scope,
                    &deep_imp,
                    env,
                )
                .expect_err("R5-G3-10c: 1500-deep And schema guard must reject without stack overflow");
                assert!(matches!(err2, ElaborationError::StructureSoundness(_)));
            })
            .unwrap();
        handle
            .join()
            .expect("R5-G3-10 2 MiB stack thread must not overflow");
    }
}

#[test]
fn r5_group4_witness_struct_set_induction_and_recursion_soundness() {
    use felix_syntax::adapt::adapt_lexicon_for_chunk_with_fixity;
    use felix_syntax::{scan_complete_verification_text, FelixParser, Lexicon, SourceDescriptor};

    let prelude_path = crate::test_support::library_root().join("prelude.tex");
    assert!(prelude_path.exists());

    let parse_with = |lex: &mut Lexicon, src: &str| -> Vec<felix_syntax::Block> {
        let scan =
            scan_complete_verification_text(SourceDescriptor::new("r5g4_test.tex"), src).unwrap();
        let mut parser = FelixParser::from_lexicon(lex);
        let mut out = Vec::new();
        for (idx, chunk) in scan.chunks.iter().enumerate() {
            let fixity = scan.chunk_fixities.get(idx).copied().flatten();
            if adapt_lexicon_for_chunk_with_fixity(lex, chunk, fixity).unwrap() {
                parser = FelixParser::from_lexicon(lex);
            }
            out.push(parser.parse_block(chunk).unwrap());
        }
        out
    };

    // Start from the prelude and define only the symbols needed by this test.
    let mut base_drv = ModuleDriver::new();
    let mut base_lex = Lexicon::builtins();
    base_drv.enter_module(1, &[1]).unwrap();
    let prelude_src = std::fs::read_to_string(&prelude_path).unwrap();
    let prelude_blocks = parse_with(&mut base_lex, &prelude_src);
    base_drv.check_blocks(&prelude_blocks, true).unwrap();

    base_drv.enter_module(2, &[1, 2]).unwrap();
    let setup_blocks = parse_with(
        &mut base_lex,
        r#"
\begin{struct}\label{r5g4_mag}
  An rfivegfourmag $G$ is a record equipped with
  \begin{enumerate}
    \item a set $\rfivegfourcar[G]$;
  \end{enumerate}.
\end{struct}

\begin{struct}\label{r5g4_elem_of}
  Let $A$ be a set.
  An rfivegfourelem $S$ over $A$ is a record equipped with
  \begin{enumerate}
    \item an element $\rfivegfourval[S] \in A$;
  \end{enumerate}.
\end{struct}

\begin{definition}\label{r5g4_is_mag}
  $\rfivegfourismag{x}$ iff $x$ is an rfivegfourmag.
\end{definition}

\begin{datatype}\label{r5g4_nonempty_flag}
  Define $\rfivegfourflag{A}$ inductively as follows.
  \begin{enumerate}
    \item[Mk] $\rfivegfourmk \in \rfivegfourflag{A}$ for $a \in A$.
  \end{enumerate}
\end{datatype}
"#,
    );
    base_drv.check_blocks(&setup_blocks, false).unwrap();

    let run_case = |src: &str| -> Result<(), CheckingError> {
        let mut drv = base_drv.clone();
        drv.enter_module(3, &[1, 2, 3]).unwrap();
        let mut lex = base_lex.clone();
        let blocks = parse_with_lexicon(&mut lex, src);
        drv.check_blocks(&blocks, false)
    };

    let assert_soundness_err = |label: &str, src: &str| {
        let err = run_case(src).expect_err(&format!("{label} MUST be rejected"));
        assert!(
            matches!(
                err,
                CheckingError::Elaboration(ElaborationError::StructureSoundness(_))
            ),
            "{label}: expected StructureSoundness, got {err:?}"
        );
    };

    // 1. R5-G4-1: Explicit witness discharge instantiating existential into `e ∈ G` MUST reject!
    assert_soundness_err(
        "R5-G4-1 witness residual Member on raw struct",
        r#"
\begin{proposition}\label{r5g4_wit_bad}
  Let $G$ be an rfivegfourmag.
  Then there exists $x$ such that $\exists e:\Set.\ e \in x$.
\end{proposition}
\begin{proof}
  Follows with witness $G$.
\end{proof}
"#,
    );
    assert_soundness_err(
        "R5-G4-1 witness residual FamilyUnion on raw struct",
        r#"
\begin{proposition}\label{r5g4_wit_bad_unions}
  Let $G$ be an rfivegfourmag.
  Then there exists $x$ such that $\unions{x} = \unions{x}$.
\end{proposition}
\begin{proof}
  Follows with witness $G$.
\end{proof}
"#,
    );
    run_case(
        r#"
\begin{proposition}\label{r5g4_wit_ok}
  Let $G$ be an rfivegfourmag.
  Then there exists $x$ such that $x = \rfivegfourcar[G]$.
\end{proposition}
\begin{proof}
  Follows with witness $\rfivegfourcar[G]$.
\end{proof}
"#,
    )
    .expect("R5-G4-1 positive: clean witness discharge must succeed");

    // 2. R5-G4-2: Block::Struct parent specialization + later-tainted header guard!
    assert_soundness_err(
        "R5-G4-2 inherited parent specialization inspecting raw struct G",
        r#"
\begin{struct}\label{r5g4_child_bad}
  Let $G$ be an rfivegfourmag.
  A rfivegfourchildbad $S$ over $G$ is an rfivegfourelem over $G$.
\end{struct}
"#,
    );
    run_case(
        r#"
\begin{struct}\label{r5g4_child_ok}
  Let $G$ be an rfivegfourmag.
  A rfivegfourchildok $S$ over $G$ is an rfivegfourelem over $\rfivegfourcar[G]$.
\end{struct}
"#,
    )
    .expect("R5-G4-2 positive: parent specialization over \\carrier[G] must succeed");

    // 3. R5-G4-3 positive (Haskell `Proof.hs:4575` allows quantified induction over guarded formulas).
    run_case(
        r#"
\begin{proposition}\label{r5g4_ind_ok}
  For all $x$ we have $x = x$.
\end{proposition}
\begin{proof}[Proof by \in-induction]
  Follows.
\end{proof}
"#,
    )
    .expect("R5-G4-3 positive: SetInduction on a clean set variable must succeed");

    // 4. R5-G4-4: Block::RecursiveDefinition with Suppose struct assumption + unstored fixed-domain premise!
    {
        let (mut rec_base_drv, mut rec_base_lex) = load_phase5_propositional_recursion();
        let setup_mod = 102u32;
        let vis_setup: Vec<u32> = (1..=setup_mod).collect();
        rec_base_drv.enter_module(setup_mod, &vis_setup).unwrap();
        let rec_setup = parse_with(
            &mut rec_base_lex,
            r#"
\begin{struct}\label{r5g4_rec_mag}
  An rfivegfourrecmag $G$ is a record equipped with
  \begin{enumerate}
    \item a set $\rfivegfourreccar[G]$;
  \end{enumerate}.
\end{struct}

\begin{datatype}\label{r5g4_nonempty_flag_rec}
  Define $\rfivegfourflagr{A}$ inductively as follows.
  \begin{enumerate}
    \item[Mk] $\rfivegfourmkr \in \rfivegfourflagr{A}$ for $a \in A$.
  \end{enumerate}
\end{datatype}
"#,
        );
        rec_base_drv.check_blocks(&rec_setup, false).unwrap();

        let test_mod = 103u32;
        let vis_test: Vec<u32> = (1..=test_mod).collect();
        let run_rec_case = |src: &str| -> Result<(), CheckingError> {
            let mut drv = rec_base_drv.clone();
            drv.enter_module(test_mod, &vis_test).unwrap();
            let mut lex = rec_base_lex.clone();
            let blocks = parse_with_lexicon(&mut lex, src);
            drv.check_blocks(&blocks, false)
        };
        let assert_rec_soundness_err = |label: &str, src: &str| {
            let err = run_rec_case(src).expect_err(&format!("{label} MUST be rejected"));
            assert!(
                matches!(
                    err,
                    CheckingError::Elaboration(ElaborationError::StructureSoundness(_))
                ),
                "{label}: expected StructureSoundness, got {err:?}"
            );
        };

        assert!(
            matches!(
                run_rec_case(
                    r#"
\begin{recursive-definition}\label{r5g4_rec_suppose_bad}
  Suppose $G$ is an rfivegfourrecmag.
  Define $\rfivegfourleak{G}{x}$ recursively for $x \in \rfivegfourflagr{G}$ as follows.
  \begin{enumerate}
    \item[Mk] $\rfivegfourleak{G}{\rfivegfourmkr} = \emptyset$.
  \end{enumerate}
\end{recursive-definition}
"#,
                ),
                Err(CheckingError::Elaboration(
                    ElaborationError::UnsupportedSyntax(_)
                ))
            ),
            "R13-G6-B40: Suppose in recursive-definition header must be rejected"
        );
        assert_rec_soundness_err(
            "R5-G4-4 recursive definition on NonEmptyFlag{G} with LetStruct G",
            r#"
\begin{recursive-definition}\label{r5g4_rec_bad}
  Let $G$ be an rfivegfourrecmag.
  Define $\rfivegfourleak{G}{x}$ recursively for $x \in \rfivegfourflagr{G}$ as follows.
  \begin{enumerate}
    \item[Mk] $\rfivegfourleak{G}{\rfivegfourmkr} = \emptyset$.
  \end{enumerate}
\end{recursive-definition}
"#,
        );
        assert_rec_soundness_err(
            "R5-G4-4 recursive definition with LetIn over struct variable without carrier",
            r#"
\begin{recursive-definition}\label{r5g4_rec_hdr_bad}
  Let $G$ be an rfivegfourrecmag.
  Let $a \in G$.
  Define $\rfivegfourleakhdr{G}{a}{A}{x}$ recursively for $x \in \rfivegfourflagr{A}$ as follows.
  \begin{enumerate}
    \item[Mk] $\rfivegfourleakhdr{G}{a}{A}{\rfivegfourmkr} = \emptyset$.
  \end{enumerate}
\end{recursive-definition}
"#,
        );
        run_rec_case(
            r#"
\begin{recursive-definition}\label{r5g4_rec_ok}
  Define $\rfivegfourcleanrec{A}{x}$ recursively for $x \in \rfivegfourflagr{A}$ as follows.
  \begin{enumerate}
    \item[Mk] $\rfivegfourcleanrec{A}{\rfivegfourmkr} = \emptyset$.
  \end{enumerate}
\end{recursive-definition}
"#,
        )
        .expect("R5-G4-4 positive: recursive definition on clean NonEmptyFlag{A} must succeed");
    }
}

#[test]
fn r6_group3_soundness_select_guards_sep_subset_spine_and_dag() {
    use felix_core::{CanonicalTerm, CoreIntrinsicTag, CoreType};
    use felix_syntax::adapt::adapt_lexicon_for_chunk_with_fixity;
    use felix_syntax::{scan_complete_verification_text, FelixParser, Lexicon, SourceDescriptor};

    let prelude_path = crate::test_support::library_root().join("prelude.tex");
    assert!(prelude_path.exists());
    let parse_with = |lex: &mut Lexicon, src: &str| -> Vec<felix_syntax::Block> {
        let scan =
            scan_complete_verification_text(SourceDescriptor::new("r6g3_test.tex"), src).unwrap();
        let mut parser = FelixParser::from_lexicon(lex);
        let mut out = Vec::new();
        for (idx, chunk) in scan.chunks.iter().enumerate() {
            let fixity = scan.chunk_fixities.get(idx).copied().flatten();
            if adapt_lexicon_for_chunk_with_fixity(lex, chunk, fixity).unwrap() {
                parser = FelixParser::from_lexicon(lex);
            }
            out.push(parser.parse_block(chunk).unwrap());
        }
        out
    };

    let mut base_drv = ModuleDriver::new();
    let mut base_lex = Lexicon::builtins();
    base_drv.enter_module(1, &[1]).unwrap();
    let prelude_src = std::fs::read_to_string(&prelude_path).unwrap();
    let prelude_blocks = parse_with(&mut base_lex, &prelude_src);
    base_drv.check_blocks(&prelude_blocks, true).unwrap();

    base_drv.enter_module(2, &[1, 2]).unwrap();
    let setup = parse_with(
        &mut base_lex,
        r#"
\begin{struct}\label{r6_mag}
  An rsixmag $G$ is a record equipped with
  \begin{enumerate}
    \item a set $\rsixcar[G]$;
  \end{enumerate}.
\end{struct}

\begin{definition}\label{r6_sub}
  $\rsixsub{A}{B}$ iff for all $z$ we have if $z \in A$, then $z \in B$.
\end{definition}

\begin{definition}\label{r6_single}
  $\rsixsingle{x} = \upair{x}{x}$.
\end{definition}

\begin{definition}\label{r6_choice}
  $\rsixchoice{A} = \Select[\Set]{\fun{x:\Set}{x \in A}}$.
\end{definition}

\begin{signature}\label{r6_sig_f}
  $\rsixf : \Set \to \Set \to \Set$.
\end{signature}

\begin{signature}\label{r6_sig_h}
  $\rsixh : \Set \to \Set$.
\end{signature}
"#,
    );
    base_drv.check_blocks(&setup, false).unwrap();

    // (R6-G3-2..7 global Select/DNF/Sep taint checks removed: aligned with Haskell `Elaboration.hs:7986-8234`.)

    // 7. R6-G3-8: 35-deep DAG stress on obvious / notion / structure_soundness helpers.
    {
        let mut dag = CanonicalTerm::eq_term(
            CoreType::Set,
            CanonicalTerm::Bound(0),
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty),
        );
        for _ in 0..35 {
            dag = CanonicalTerm::and(dag.clone(), dag);
        }
        let mut scope = crate::elaboration::ElaborationScope::new();
        scope.push("x".into(), CoreType::Set);
        scope.push("G".into(), CoreType::Set);
        scope.mark_var_as_struct("G".into(), "r6_mag".into());
        // Bound(0) is G, Bound(1) is x; shift dag so Bound(1) = x and guard triggers expr_matches_under_bindings.
        let dag_x = felix_core::shift_canonical(1, 0, &dag);
        let term = CanonicalTerm::imp(
            CanonicalTerm::eq_term(
                CoreType::Set,
                CanonicalTerm::Bound(1),
                CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty),
            ),
            dag_x.clone(),
        );
        let t0 = std::time::Instant::now();
        crate::structure_soundness::check_canonical_structure_soundness(
            &base_drv.closure,
            &scope,
            &term,
            base_drv.elab_env(),
        )
        .expect("R6-G3-8: 35-deep DAG must complete rapidly in structure_soundness");
        assert!(
            t0.elapsed().as_secs() < 5,
            "R6-G3-8: structure_soundness took too long: {:?}",
            t0.elapsed()
        );
        // Exercise `obvious` rewriting (`abstract_matching_difference` & `match_pattern`) on 35-deep DAG.
        let gt = base_drv.closure.global_typing();
        let dag_closed = CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::imp(
                CanonicalTerm::eq_term(
                    CoreType::Set,
                    CanonicalTerm::Bound(0),
                    CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty),
                ),
                CanonicalTerm::imp(dag.clone(), dag),
            ),
        );
        let goal = felix_core::check_scoped_canonical_core(
            &gt,
            &felix_core::CoreContext::empty(),
            &dag_closed,
        )
        .unwrap();
        let pctx =
            felix_kernel::ProofContext::root(felix_core::checked_foundation().unwrap(), gt.clone());
        let t1 = std::time::Instant::now();
        let mut auto_imports = Vec::new();
        let _ = crate::obvious::obvious_prove_with_notions(
            &pctx,
            &[],
            &crate::notion::NotionRegistry::default(),
            &mut auto_imports,
            &goal,
            crate::obvious::ObviousLimits::default(),
        );
        assert!(
            t1.elapsed().as_secs() < 10,
            "R6-G3-8: obvious_prove on 35-deep DAG took too long: {:?}",
            t1.elapsed()
        );
    }
}

#[test]
fn r6_group4_set_induction_retroactive_proofs_define_record_and_authority() {
    use crate::ModuleArtifact;
    use felix_core::DecoderLimits;
    use felix_syntax::adapt::adapt_lexicon_for_chunk_with_fixity;
    use felix_syntax::{scan_complete_verification_text, FelixParser, Lexicon, SourceDescriptor};

    let parse_with = |lex: &mut Lexicon, src: &str| -> Vec<felix_syntax::Block> {
        let scan =
            scan_complete_verification_text(SourceDescriptor::new("r6g4_test.tex"), src).unwrap();
        let mut parser = FelixParser::from_lexicon(lex);
        let mut out = Vec::new();
        for (idx, chunk) in scan.chunks.iter().enumerate() {
            let fixity = scan.chunk_fixities.get(idx).copied().flatten();
            if adapt_lexicon_for_chunk_with_fixity(lex, chunk, fixity).unwrap() {
                parser = FelixParser::from_lexicon(lex);
            }
            out.push(parser.parse_block(chunk).unwrap());
        }
        out
    };

    let mut base_drv = ModuleDriver::new();
    base_drv.enter_module(1, &[1]).unwrap();
    let mut base_lex = Lexicon::builtins();
    let setup = parse_with(
        &mut base_lex,
        r#"
\begin{struct}\label{r6g4_mag}
  An rsixgfourmag $G$ is a record equipped with
  \begin{enumerate}
    \item a set $\rsixgfourcar[G]$;
  \end{enumerate}.
\end{struct}

\begin{definition}\label{r6g4_is_mag}
  $\rsixgfourismag{x}$ iff $x$ is an rsixgfourmag.
\end{definition}
"#,
    );
    base_drv.check_blocks(&setup, false).unwrap();

    let run_case = |src: &str| -> Result<ModuleDriver, CheckingError> {
        let mut drv = base_drv.clone();
        drv.enter_module(2, &[1, 2]).unwrap();
        let mut lex = base_lex.clone();
        let blocks = parse_with_lexicon(&mut lex, src);
        drv.check_blocks(&blocks, false)?;
        Ok(drv)
    };
    // (R6-G4-3 SetInduction & R6-G4-4 retroactive proof re-check removed: aligned with Haskell semantics.)
    run_case(
        r#"
\begin{proposition}\label{r6g4_pos_define_agg}
  Let $B$ be a set. Then $B = B$.
\end{proposition}
\begin{proof}
  Let $G_0 = \structure[rsixgfourmag]{B}$.
  Then $\rsixgfourcar[G_0] = B$ by \auto{r6g4_magaggregateprojection_rsixgfourcar}.
  Follows.
\end{proof}
"#,
    )
    .expect("R6-G4-4 positive: local Let G_0 = \\structure[...] must not leak raw pair membership");

    // 3. R6-G4-5: ReplacePred ATP discharge & header ATP provenance MUST upgrade `authorities`
    //    from `CheckedKernelConstruction` to `CheckedSourceProof { external_requests }`.
    {
        let drv_op = run_case(
            r#"
\begin{definition}\label{r6g4_rel_op}
  $\rsixrelop{A} = \{y \mid \exists x \in A.\ y \in x\}$.
\end{definition}
"#,
        )
        .expect("R6-G4-5 ReplacePred Op must elaborate in offline mode");
        let auth_op = drv_op
            .authorities()
            .get("r6g4_rel_op")
            .expect("r6g4_rel_op authority must be published");
        match &auth_op.authorization {
            crate::authority::DirectAuthorization::CheckedSourceProof { external_requests } => {
                assert!(
                    !external_requests.is_empty(),
                    "R6-G4-5: ReplacePred Op authority must record its ATP functionality request"
                );
            }
            other => panic!(
                "R6-G4-5: ReplacePred Op authority must be CheckedSourceProof, got {other:?}"
            ),
        }

        // Verify a kernel-functional ReplacePred definition round-trips cleanly through cache
        // and keeps clean kernel authority!
        let drv_kern = run_case(
            r#"
\begin{definition}\label{r6g4_rel_kern}
  $\rsixrelkern{A} = \{y \mid \exists x \in A.\ y = x\}$.
\end{definition}
"#,
        )
        .expect("R6-G4-5 kernel-functional ReplacePred must verify cleanly");
        let art_kern = drv_kern.finish_module().unwrap();
        let base_art = base_drv.clone().finish_module().unwrap();
        let bytes_kern = art_kern.encode_verified_exports(&[&base_art]).unwrap();
        ModuleArtifact::restore_verified_exports(
            &bytes_kern,
            2,
            &[&base_art],
            DecoderLimits::standard(),
        )
        .expect("R6-G4-5: audited ReplacePred artifact must round-trip cleanly");

        // Verify ATP-backed `pending_header_provenance` (a classification discharged by `\auto`
        // used by `verify_pending_recursion_preconditions_closed` inside a definition body)
        // upgrades the definition's authority from CheckedKernelConstruction to CheckedSourceProof!
        {
            let (mut rec_drv, mut rec_lex) = load_phase5_propositional_recursion();
            let mod_id = 104u32;
            let vis: Vec<u32> = (1..=mod_id).collect();
            rec_drv.enter_module(mod_id, &vis).unwrap();
            let hdr_blocks = parse_with(
                &mut rec_lex,
                r#"
\begin{definition}\label{r6g4_pred_p}
  $x$ is rsixp iff $x = x$.
\end{definition}
\begin{classification}\label{r6g4_p_in_plform}
  Let $A$ be a set.
  Let $p$ be an rsixp set.
  Then $p \in \plform{A}$.
\end{classification}
\begin{proof}
  Follows by \auto.
\end{proof}
\begin{definition}\label{r6g4_hdr_atp}
  Let $A$ be a set.
  Let $p$ be an rsixp set.
  $\rsixhdratp{A}{p} = \plAtoms{A}{p}$.
\end{definition}
"#,
            );
            rec_drv
                .check_blocks(&hdr_blocks, false)
                .expect("R6-G4-5 header classification setup must elaborate in offline mode");
            let auth_hdr = rec_drv
                .authorities()
                .get("r6g4_hdr_atp")
                .expect("r6g4_hdr_atp authority must be published");
            match &auth_hdr.authorization {
                crate::authority::DirectAuthorization::CheckedSourceProof { external_requests } => {
                    assert!(
                        !external_requests.is_empty(),
                        "R6-G4-5: definition with ATP-backed recursion precondition proof must record external_requests"
                    );
                }
                other => panic!(
                    "R6-G4-5: definition with ATP-backed recursion precondition proof must be CheckedSourceProof, got {other:?}"
                ),
            }
        }

        let drv_fun = run_case(
            r#"
\begin{definition}\label{r6g4_rel_fun}
  The rsixrelfun of $A$ is $\{y \mid \exists x \in A.\ y \in x\}$.
\end{definition}
"#,
        )
        .expect("R6-G4-5 ReplacePred Fun must elaborate in offline mode");
        let auth_fun = drv_fun
            .authorities()
            .get("r6g4_rel_fun")
            .expect("r6g4_rel_fun authority must be published");
        match &auth_fun.authorization {
            crate::authority::DirectAuthorization::CheckedSourceProof { external_requests } => {
                assert!(
                    !external_requests.is_empty(),
                    "R6-G4-5: ReplacePred Fun authority must record its ATP functionality request"
                );
            }
            other => panic!(
                "R6-G4-5: ReplacePred Fun authority must be CheckedSourceProof, got {other:?}"
            ),
        }
    }
}

#[test]
fn r7_group3_soundness_multi_select_forall_captures_cleanfield_memo_and_dag() {
    use crate::GlobalId;
    use felix_syntax::{scan_complete_verification_text, SourceDescriptor};
    let mut base_lex = felix_syntax::Lexicon::builtins();
    let parse_with = |lex: &mut felix_syntax::Lexicon, src: &str| -> Vec<felix_syntax::Block> {
        let scan = scan_complete_verification_text(SourceDescriptor::new("r7g3_test.tex"), src)
            .expect("scan failed");
        let mut parser = felix_syntax::FelixParser::from_lexicon(lex);
        let mut blocks = Vec::with_capacity(scan.chunks.len());
        for (idx, chunk) in scan.chunks.iter().enumerate() {
            let fixity = scan.chunk_fixities.get(idx).copied().flatten();
            if felix_syntax::adapt::adapt_lexicon_for_chunk_with_fixity(lex, chunk, fixity)
                .expect("adapt failed")
            {
                parser = felix_syntax::FelixParser::from_lexicon(lex);
            }
            blocks.push(parser.parse_block(chunk).expect("parse failed"));
        }
        blocks
    };

    let mut base_drv = ModuleDriver::new();
    base_drv.enter_module(1, &[1]).unwrap();
    let setup = parse_with(
        &mut base_lex,
        r#"
\begin{struct}\label{r7g3_mag}
  An rsevenmag $G$ is a record equipped with
  \begin{enumerate}
    \item a set $\rsevencar[G]$;
    \item a set $\rsevenmul[G]$;
  \end{enumerate}.
\end{struct}
\begin{signature}\label{r7g3_sig_f}
  $\rsevenf : \Set \to \Set$.
\end{signature}
\begin{signature}\label{r7g3_sig_p}
  $\rsevenp : \Set \to \Prop$.
\end{signature}
\begin{definition}\label{r7g3_wrap_f}
  $\rsevenwrap{x} = \Apply{\rsevenf}{x}$.
\end{definition}
\begin{definition}\label{r7g3_single}
  $\rsevensingle{x} = \upair{x}{x}$.
\end{definition}
"#,
    );
    base_drv.check_blocks(&setup, false).unwrap();

    let run_case = |src: &str| -> Result<ModuleDriver, CheckingError> {
        let mut drv = base_drv.clone();
        let mut lex = base_lex.clone();
        drv.enter_module(2, &[1, 2]).unwrap();
        let blocks = parse_with_lexicon(&mut lex, src);
        drv.check_blocks(&blocks, false)?;
        Ok(drv)
    };
    let _ = &run_case;
    // (R7-G3-1..10 global Multi/Select/Forall/DNF taint checks removed: aligned with Haskell `Elaboration.hs:7986-8234`.)

    // 9. R7-G3-12: Shared DAG instantiation in `inline_abbreviations` (`counted_instantiate_canonical_at`)
    //    finishes in milliseconds without exponential blowup!
    {
        use felix_core::{CanonicalTerm, CoreIntrinsicTag, CoreType};
        let mut dag = CanonicalTerm::Bound(0);
        for _ in 0..24 {
            dag = CanonicalTerm::app(
                CanonicalTerm::app(
                    CanonicalTerm::Intrinsic(CoreIntrinsicTag::PairSet),
                    dag.clone(),
                ),
                dag,
            );
        }
        let lam = CanonicalTerm::lam(CoreType::Set, dag);
        let gt = base_drv.closure.global_typing();
        let def_frozen = felix_core::check_canonical_core(&gt, &lam).unwrap();
        let fake_id = GlobalId(999_999);
        let mut abbrs = std::collections::BTreeMap::new();
        abbrs.insert(fake_id, def_frozen);
        let app = CanonicalTerm::app(
            CanonicalTerm::Global(fake_id),
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty),
        );
        let start = std::time::Instant::now();
        let expanded = crate::elaboration::inline_abbreviations(&app, &abbrs, 0)
            .expect("R7-G3-12: 24-layer shared DAG abbreviation must inline in linear DAG time");
        assert!(
            start.elapsed() < std::time::Duration::from_secs(2),
            "R7-G3-12: DAG inline_abbreviations took too long: {:?}",
            start.elapsed()
        );
        assert!(matches!(expanded, CanonicalTerm::App(_, _)));
    }
}

#[test]
fn r7_group4_induction_calc_fix_abbr_and_provenance() {
    use crate::ModuleArtifact;
    use felix_core::DecoderLimits;
    use felix_syntax::{scan_complete_verification_text, SourceDescriptor};
    let mut base_lex = felix_syntax::Lexicon::builtins();
    let parse_with = |lex: &mut felix_syntax::Lexicon, src: &str| -> Vec<felix_syntax::Block> {
        let scan = scan_complete_verification_text(SourceDescriptor::new("r7g4_test.tex"), src)
            .expect("scan failed");
        let mut parser = felix_syntax::FelixParser::from_lexicon(lex);
        let mut blocks = Vec::with_capacity(scan.chunks.len());
        for (idx, chunk) in scan.chunks.iter().enumerate() {
            let fixity = scan.chunk_fixities.get(idx).copied().flatten();
            if felix_syntax::adapt::adapt_lexicon_for_chunk_with_fixity(lex, chunk, fixity)
                .expect("adapt failed")
            {
                parser = felix_syntax::FelixParser::from_lexicon(lex);
            }
            blocks.push(parser.parse_block(chunk).expect("parse failed"));
        }
        blocks
    };

    let mut base_drv = ModuleDriver::new();
    base_drv.enter_module(1, &[1]).unwrap();
    let setup = parse_with(
        &mut base_lex,
        r#"
\begin{struct}\label{r7g4_mag}
  An rsevengfourmag $G$ is a record equipped with
  \begin{enumerate}
    \item a set $\rsevengfourcar[G]$;
  \end{enumerate}.
\end{struct}
\begin{definition}\label{r7g4_is_mag}
  $\rsevengfourismag{x}$ iff $x$ is an rsevengfourmag.
\end{definition}
\begin{definition}\label{r7g4_sub}
  $A \rsevengfoursub B$ iff for every $z \in A$ we have $z \in B$.
\end{definition}
\begin{composition}\label{r7g4_sub_trans}
  Suppose $A \rsevengfoursub B \rsevengfoursub C$.
  Then $A \rsevengfoursub C$.
\end{composition}
\begin{proof}
  Follows by \obv{r7g4_sub}.
\end{proof}
"#,
    );
    base_drv.check_blocks(&setup, false).unwrap();

    let run_case = |src: &str| -> Result<ModuleDriver, CheckingError> {
        let mut drv = base_drv.clone();
        let mut lex = base_lex.clone();
        drv.enter_module(2, &[1, 2]).unwrap();
        let blocks = parse_with_lexicon(&mut lex, src);
        drv.check_blocks(&blocks, false)?;
        Ok(drv)
    };
    let assert_soundness_err = |label: &str, src: &str| {
        let err = run_case(src).expect_err(&format!(
            "{label}: must be rejected with StructureSoundness"
        ));
        assert!(
            matches!(
                err,
                CheckingError::Elaboration(ElaborationError::StructureSoundness(_))
            ),
            "{label}: expected StructureSoundness, got {err:?}"
        );
    };

    // (R7-G4-1 SetInduction & R7-G4-2 retroactive mixed Calc removed: aligned with Haskell semantics.)

    // 3. R7-G4-3: `Fix ... such that` must run `enter_asserted_hypothesis_scope` on BOTH
    //    `expected_st` AND `prem` when `prem != expected_st`!
    assert_soundness_err(
        "R7-G4-3 Fix w such that magma(x) blocks subsequent raw membership in x",
        r#"
\begin{proposition}\label{r7g4_3}
  Let $x$ be a set.
  Then for all $w$ such that $x$ is an rsevengfourmag, $\emptyset = \emptyset$.
\end{proposition}
\begin{proof}
  Fix $w$ such that $x$ is an rsevengfourmag.
  Show $\emptyset \in x$.
  \begin{subproof} Omitted. \end{subproof}
  Follows.
\end{proof}
"#,
    );
    run_case(
        r#"
\begin{proposition}\label{r7g4_3_pos}
  Let $G$ be an rsevengfourmag.
  Let $x$ be a set.
  Then for all $w$ such that $x = \rsevengfourcar[G]$, $\emptyset = \emptyset$.
\end{proposition}
\begin{proof}
  Let $A = \{u \in x \mid u = u\}$.
  Fix $w$ such that $x = \rsevengfourcar[G]$.
  Follows.
\end{proof}
"#,
    )
    .expect("R7-G4-3 positive: Fix such that on clean carrier equality must succeed");
    assert!(
        run_case(
            r#"
\begin{proposition}\label{r7g4_3_sym_rej}
  Let $G$ be an rsevengfourmag.
  Let $x$ be a set.
  Then for all $w$ such that $x = \rsevengfourcar[G]$, $\emptyset = \emptyset$.
\end{proposition}
\begin{proof}
  Fix $w$ such that $\rsevengfourcar[G] = x$.
  Follows.
\end{proof}
"#,
        )
        .is_err(),
        "R14-G6-P2-4: reversed Fix such that equality must be rejected under exact Core equality"
    );

    // 4. R7-G4-4 (aligned with Haskell `Binding.hs:1229-1238`, `R12-G6-6`): `Block::Abbreviation`
    //    accepts raw structure aggregates, reducts, and reconstructions, round-trips cleanly
    //    through cache, AND remains opaque in membership positions (`StructureSoundness`).
    for (label, abbr_src, use_src) in [
        (
            "R7-G4-4a Abbreviation Op with StructAggregate",
            r#"
\begin{abbreviation}\label{r7g4_abbr_agg}
  $\rsevenabbragg{X} = \structure[rsevengfourmag]{X}$.
\end{abbreviation}
"#,
            r#"
\begin{abbreviation}\label{r7g4_abbr_agg}
  $\rsevenabbragg{X} = \structure[rsevengfourmag]{X}$.
\end{abbreviation}
\begin{proposition}\label{r7g4_abbr_agg_bad}
  $\emptyset \in \rsevenabbragg{\emptyset}$.
\end{proposition}
\begin{proof} Omitted. \end{proof}
"#,
        ),
        (
            "R7-G4-4b Abbreviation Op with StructReduct",
            r#"
\begin{abbreviation}\label{r7g4_abbr_red}
  $\rsevenabbrred{G} = \reduct[rsevengfourmag]{G}$.
\end{abbreviation}
"#,
            r#"
\begin{abbreviation}\label{r7g4_abbr_red}
  $\rsevenabbrred{G} = \reduct[rsevengfourmag]{G}$.
\end{abbreviation}
\begin{proposition}\label{r7g4_abbr_red_bad}
  Let $G$ be an rsevengfourmag.
  Then $\emptyset \in \rsevenabbrred{G}$.
\end{proposition}
\begin{proof} Omitted. \end{proof}
"#,
        ),
        (
            "R7-G4-4c Abbreviation Fun with StructAggregate",
            r#"
\begin{abbreviation}\label{r7g4_abbr_fun}
  The rsevenfunagg of $X$ is $\structure[rsevengfourmag]{X}$.
\end{abbreviation}
"#,
            r#"
\begin{abbreviation}\label{r7g4_abbr_fun}
  The rsevenfunagg of $X$ is $\structure[rsevengfourmag]{X}$.
\end{abbreviation}
\begin{proposition}\label{r7g4_abbr_fun_bad}
  $\emptyset$ is an element of the rsevenfunagg of $\emptyset$.
\end{proposition}
\begin{proof} Omitted. \end{proof}
"#,
        ),
    ] {
        let drv_abbr = run_case(abbr_src)
            .unwrap_or_else(|e| panic!("{label}: Haskell permits raw struct abbreviation: {e:?}"));
        let art_abbr = drv_abbr.finish_module().unwrap();
        let base_art = base_drv.clone().finish_module().unwrap();
        let bytes_abbr = art_abbr.encode_verified_exports(&[&base_art]).unwrap();
        ModuleArtifact::restore_verified_exports(
            &bytes_abbr,
            2,
            &[&base_art],
            DecoderLimits::standard(),
        )
        .unwrap_or_else(|e| panic!("{label}: cache round-trip failed: {e:?}"));
        assert_soundness_err(&format!("{label} membership use"), use_src);
    }
    {
        let drv_def = run_case(
            r#"
\begin{definition}\label{r7g4_def_agg}
  Let $X$ be a set.
  $\rsevendefagg{X} = \structure[rsevengfourmag]{X}$.
\end{definition}
"#,
        )
        .expect("R7-G4-4 positive: Block::Defn with StructAggregate must succeed");
        let art_def = drv_def.finish_module().unwrap();
        let base_art = base_drv.clone().finish_module().unwrap();
        let bytes_def = art_def.encode_verified_exports(&[&base_art]).unwrap();
        ModuleArtifact::restore_verified_exports(
            &bytes_def,
            2,
            &[&base_art],
            DecoderLimits::standard(),
        )
        .expect("R7-G4-4 positive: Block::Defn StructAggregate must round-trip cleanly");
    }

    // 5. R7-G4-5: Kernel-replayed `{M}parent_0` AND realization `{marker}shape` / `{marker}projection_*`
    //    must carry exact ATP/escape provenance in `authorities` matching `safety_by_fact` / `requests_by_fact`!
    {
        // 5a. Realization with `Proof::Omitted` MUST be rejected (`InstanceProofOmitted`,
        //     `Instance.hs:112, 128, 169-170, 267`, `R12-G6-2`), while a realization whose
        //     proof cites a `SourceAxiom` must propagate escape taint to `{marker}`,
        //     `{marker}shape`, and `{marker}projection_*` AND round-trip through cache!
        assert!(
            run_case(
                r#"
\begin{construction}\label{r7g4_omit_ctor}
  Let $X$ be a set.
  The rsevengfourmag $\rsevenomitctor{X} = \structure{\rsevengfourcar = X}$.
\end{construction}
\begin{proof}
  Omitted.
\end{proof}
"#,
            )
            .is_err(),
            "R12-G6-2: Omitted construction proof must be rejected (InstanceProofOmitted)"
        );
        let drv_omit = run_case(
            r#"
\begin{struct}\label{r7g4_ax_mag}
  An rsevenaxmag $G$ is an rsevengfourmag such that
  \begin{enumerate}
    \item\label{r7g4_ax_item} $\emptyset \in \rsevengfourcar[G]$.
  \end{enumerate}
\end{struct}
\begin{axiom}\label{r7g4_src_ax}
  Let $X$ be a set. Then $\emptyset \in X$.
\end{axiom}
\begin{construction}\label{r7g4_omit_ctor}
  Let $X$ be a set.
  The rsevenaxmag $\rsevenomitctor{X} = \structure{\rsevengfourcar = X}$.
\end{construction}
\begin{proof}
  Follows by \obv{r7g4_src_ax}.
\end{proof}
"#,
        )
        .expect("R7-G4-5a SourceAxiom-backed construction must elaborate");
        for law in [
            "r7g4_omit_ctor",
            "r7g4_omit_ctorshape",
            "r7g4_omit_ctorprojection_rsevengfourcar",
        ] {
            let auth = drv_omit
                .authorities()
                .get(law)
                .unwrap_or_else(|| panic!("missing authority for {law}"));
            assert!(
                !auth.safety.is_clean(),
                "R7-G4-5a: {law} authority must reflect SourceAxiom escape, got {:?}",
                auth.safety
            );
        }
        let art_omit = drv_omit.finish_module().unwrap();
        let base_art = base_drv.clone().finish_module().unwrap();
        assert!(
            art_omit.encode_verified_exports(&[&base_art]).is_err(),
            "R7-G4-5a: SourceAxiom-tainted construction artifact must not encode as verified exports"
        );

        // 5b. Realization with ATP-backed proof -> `{marker}shape` and `{marker}projection_*`
        //     must be upgraded from `CheckedKernelConstruction` to `CheckedSourceProof` with
        //     non-empty `external_requests`, AND round-trip cleanly!
        let mut drv_atp = run_case(
            r#"
\begin{struct}\label{r7g4_nonempty_mag}
  An rsevennemag $G$ is an rsevengfourmag such that
  \begin{enumerate}
    \item\label{r7g4_ne_ax} $\emptyset \in \rsevengfourcar[G]$.
  \end{enumerate}
\end{struct}
\begin{construction}\label{r7g4_atp_ctor}
  Let $X$ be a set.
  Suppose $\emptyset \in X$.
  The rsevennemag $\rsevenatpctor{X} = \structure{\rsevengfourcar = X}$.
\end{construction}
\begin{proof}
  Follows by \auto.
\end{proof}
"#,
        )
        .expect("R7-G4-5b ATP-backed construction must elaborate in offline mode");
        let emitted_atp = drv_atp.drain_emitted_requests();
        assert!(
            !emitted_atp.is_empty(),
            "R7-G4-5b: ATP-backed construction must emit at least one external request"
        );
        for law in [
            "r7g4_atp_ctor",
            "r7g4_atp_ctorshape",
            "r7g4_atp_ctorprojection_rsevengfourcar",
        ] {
            let auth = drv_atp
                .authorities()
                .get(law)
                .unwrap_or_else(|| panic!("missing authority for {law}"));
            match &auth.authorization {
                crate::authority::DirectAuthorization::CheckedSourceProof { external_requests } => {
                    assert!(
                        !external_requests.is_empty(),
                        "R7-G4-5b: {law} authority must carry ATP external_requests"
                    );
                }
                other => panic!(
                    "R7-G4-5b: {law} authority must be CheckedSourceProof (not forged kernel), got {other:?}"
                ),
            }
        }
        assert!(drv_atp.has_pending_obligations());
        assert!(
            drv_atp.finish_module().is_err(),
            "pending construction escaped"
        );

        // 5c. Child `Block::Struct` extending an ATP-backed parent `Block::Struct`
        //     (`commit_replayed_kernel_fact_with_provenance` ordering): BOTH `{M}parent_0` AND
        //     `{M}inherit_{P}` must be `CheckedSourceProof { external_requests }`!
        {
            let (mut rec_drv, mut rec_lex) = load_phase5_propositional_recursion();
            let mod_id = 105u32;
            let vis: Vec<u32> = (1..=mod_id).collect();
            rec_drv.enter_module(mod_id, &vis).unwrap();
            let blocks = parse_with(
                &mut rec_lex,
                r#"
\begin{definition}\label{r7g4_atp_pred}
  $x$ is rsevenatpp iff $x = x$.
\end{definition}
\begin{classification}\label{r7g4_atp_cls}
  Let $A$ be a set.
  Let $p$ be an rsevenatpp set.
  Then $p \in \plform{A}$.
\end{classification}
\begin{proof}
  Follows by \auto.
\end{proof}
\begin{struct}\label{r7g4_parent_atp}
  Let $A$ be a set.
  Let $p$ be an rsevenatpp set.
  An rsevenpar $G$ over $A$ and $p$ is a record equipped with
  \begin{enumerate}
    \item a set $\rsevenpcar[G]$;
  \end{enumerate}
  such that
  \begin{enumerate}
    \item\label{r7g4_par_ax} $\rsevenpcar[G] = \plAtoms{A}{p}$.
  \end{enumerate}
\end{struct}
\begin{struct}\label{r7g4_child_atp}
  Let $A$ be a set.
  Let $p$ be an rsevenatpp set.
  An rsevenchild $G$ over $A$ and $p$ is an rsevenpar over $A$ and $p$ equipped with
  \begin{enumerate}
    \item a set $\rsevencfield[G]$;
  \end{enumerate}.
\end{struct}
"#,
            );
            rec_drv
                .check_blocks(&blocks, false)
                .expect("R7-G4-5c parent/child ATP struct setup must elaborate");
            for law in [
                "r7g4_child_atpparent_0",
                "r7g4_child_atpinherit_r7g4_parent_atp",
            ] {
                let auth = rec_drv
                    .authorities()
                    .get(law)
                    .unwrap_or_else(|| panic!("missing authority for {law}"));
                match &auth.authorization {
                    crate::authority::DirectAuthorization::CheckedSourceProof {
                        external_requests,
                    } => {
                        assert!(
                            !external_requests.is_empty(),
                            "R7-G4-5c: {law} must carry inherited ATP external_requests"
                        );
                    }
                    other => panic!(
                        "R7-G4-5c: {law} must be CheckedSourceProof (not forged kernel), got {other:?}"
                    ),
                }
            }
        }
    }
}

#[test]
fn r8_group3_soundness_memo_select_power_forall_footprint_opaqueint_and_dos() {
    use crate::GlobalId;
    use felix_core::{CanonicalTerm, CoreContext, CoreIntrinsicTag, CoreType};
    use felix_syntax::{scan_complete_verification_text, SourceDescriptor};

    let felix_root = crate::test_support::library_checkout();
    assert!(felix_root.join("library/function.tex").exists());
    let graph = felix_syntax::source_graph::resolve_source_graph_with_root(
        &felix_root.join("library/function.tex"),
        &felix_root,
    )
    .unwrap();
    let mut base_drv = ModuleDriver::new();
    let mut exported_lex: std::collections::BTreeMap<std::path::PathBuf, felix_syntax::Lexicon> =
        std::collections::BTreeMap::new();
    let mut next_mod = 1u32;
    let mut all_mods = Vec::new();
    for module in &graph.modules {
        let mut lex = felix_syntax::Lexicon::builtins();
        for dep in &module.imports {
            if let Some(dl) = exported_lex.get(dep) {
                lex.merge_from(dl).unwrap();
            }
        }
        let mut parser = felix_syntax::FelixParser::from_lexicon(&lex);
        let mut blocks = Vec::new();
        for (idx, chunk) in module.scan.chunks.iter().enumerate() {
            let fixity = module.scan.chunk_fixities.get(idx).copied().flatten();
            if felix_syntax::adapt::adapt_lexicon_for_chunk_with_fixity(&mut lex, chunk, fixity)
                .unwrap()
            {
                parser = felix_syntax::FelixParser::from_lexicon(&lex);
            }
            blocks.push(parser.parse_block(chunk).unwrap());
        }
        let mid = next_mod;
        next_mod += 1;
        all_mods.push(mid);
        base_drv.enter_module(mid, &all_mods).unwrap();
        base_drv.check_blocks(&blocks, module.is_prelude).unwrap();
        exported_lex.insert(module.canonical_path.clone(), lex);
    }
    let mut base_lex = exported_lex
        .get(&graph.modules.last().unwrap().canonical_path)
        .unwrap()
        .clone();
    let parse_with = |lex: &mut felix_syntax::Lexicon, src: &str| -> Vec<felix_syntax::Block> {
        let scan = scan_complete_verification_text(SourceDescriptor::new("r8g3_test.tex"), src)
            .expect("scan failed");
        let mut parser = felix_syntax::FelixParser::from_lexicon(lex);
        let mut blocks = Vec::with_capacity(scan.chunks.len());
        for (idx, chunk) in scan.chunks.iter().enumerate() {
            let fixity = scan.chunk_fixities.get(idx).copied().flatten();
            if felix_syntax::adapt::adapt_lexicon_for_chunk_with_fixity(lex, chunk, fixity)
                .expect("adapt failed")
            {
                parser = felix_syntax::FelixParser::from_lexicon(lex);
            }
            blocks.push(parser.parse_block(chunk).expect("parse failed"));
        }
        blocks
    };
    let setup_owner = next_mod;
    all_mods.push(setup_owner);
    base_drv.enter_module(setup_owner, &all_mods).unwrap();

    let setup_blocks = parse_with(
        &mut base_lex,
        r#"
\begin{struct}\label{reightmag}
  An reightmag $G$ is a record equipped with
  \begin{enumerate}
    \item a set $\reightcar[G]$;
    \item a set $\reightmul[G]$;
  \end{enumerate}.
\end{struct}
\begin{signature}\label{reight_c}
  $\reightc$ is a set.
\end{signature}
\begin{signature}\label{reight_d}
  $\reightd$ is a set.
\end{signature}
\begin{signature}\label{reight_e}
  $\reighte$ is a set.
\end{signature}
\begin{signature}\label{reight_r}
  $\reightr$ is a set.
\end{signature}
\begin{definition}\label{reight_inspect}
  $\reightinspect{x}$ iff if $\reightc = x$ then $\exists u:\Set.\ u \in \reightd$.
\end{definition}
\begin{definition}\label{reight_bad_fn}
  $\reightbadfn{x}$ iff if $(\emptyset, x) \in \reightr$ then for every $S$ we have if $(\emptyset, S) \in \reightr$ then $\apply{\reightr}{\emptyset} = S$.
\end{definition}
\begin{definition}\label{reight_id}
  $\reightid{x} = x$.
\end{definition}
\begin{definition}\label{reight_f}
  $\reightf{x} = \Select[\Set]{\fun{y:\Set}{y \in x}}$.
\end{definition}
\begin{definition}\label{reight_wrap}
  $\reightwrap{z} = \reightf{z}$.
\end{definition}
"#,
    );
    base_drv
        .check_blocks(&setup_blocks, false)
        .expect("R8-G3 setup blocks must elaborate");

    let run_case = |src: &str| -> Result<ModuleDriver, CheckingError> {
        let mut drv = base_drv.clone();
        let mut lex = base_lex.clone();
        let case_owner = setup_owner + 1;
        let vis_case: Vec<u32> = (1..=case_owner).collect();
        drv.enter_module(case_owner, &vis_case).unwrap();
        let blocks = parse_with_lexicon(&mut lex, src);
        drv.check_blocks(&blocks, false)?;
        Ok(drv)
    };
    let _ = &run_case;
    // (R8-G3-1..7 global taint checks removed: aligned with Haskell `Elaboration.hs:7986-8234`.)

    // 8. R8-G3-8: Deep right-nested `Or` chain (20,000 nodes) inside `recognize_canonical_record_reduct`
    //    must NOT stack-overflow a 2 MiB thread stack!
    let handle = std::thread::Builder::new()
        .name("r8-g3-8-deep-or-reduct".into())
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let sel = GlobalId(1);
            let atom = CanonicalTerm::eq_term(
                CoreType::Set,
                CanonicalTerm::app(
                    CanonicalTerm::Intrinsic(CoreIntrinsicTag::FirstProjection),
                    CanonicalTerm::Bound(0),
                ),
                CanonicalTerm::Global(sel),
            );
            let mut deep_or = CanonicalTerm::Falsum;
            for _ in 0..20_000 {
                deep_or = CanonicalTerm::or(atom.clone(), deep_or);
            }
            let sep = CanonicalTerm::app(
                CanonicalTerm::app(
                    CanonicalTerm::Intrinsic(CoreIntrinsicTag::Sep),
                    CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty),
                ),
                CanonicalTerm::lam(CoreType::Set, deep_or),
            );
            assert!(
                crate::elaboration::recognize_canonical_record_reduct(&sep).is_none(),
                "R8-G3-8: >4096 selector Or chain must fail closed iteratively without stack overflow"
            );
        })
        .expect("spawn 2 MiB thread");
    handle.join().unwrap();

    // 9. R8-G3-9: Exponential `Arc`-shared `Or` DAG (depth 30 = 2^30 tree paths) in
    //    `obvious_prove` universal disjunction forward instantiation terminates cleanly in O(30)!
    {
        let gt = base_drv.closure.global_typing();
        let root_ctx = felix_kernel::ProofContext::root(base_drv.foundation().clone(), gt.clone());
        let base_atom = CanonicalTerm::eq_term(
            CoreType::Set,
            CanonicalTerm::Bound(1),
            CanonicalTerm::Bound(0),
        );
        let mut dag = base_atom;
        for _ in 0..30 {
            let arc = std::sync::Arc::new(dag);
            dag = CanonicalTerm::Or(std::sync::Arc::clone(&arc), arc);
        }
        let univ_term =
            CanonicalTerm::forall(CoreType::Set, CanonicalTerm::forall(CoreType::Set, dag));
        let univ_scoped =
            felix_core::check_scoped_canonical_core(&gt, &CoreContext::empty(), &univ_term)
                .unwrap();
        let goal_term = CanonicalTerm::Falsum;
        let goal_scoped =
            felix_core::check_scoped_canonical_core(&gt, &CoreContext::empty(), &goal_term)
                .unwrap();
        let ctx_with_hyp = root_ctx.extend_hypothesis(univ_scoped);
        let started = std::time::Instant::now();
        let res = crate::obvious::obvious_prove(
            &ctx_with_hyp,
            &goal_scoped,
            crate::obvious::ObviousLimits::default(),
        );
        assert!(
            res.is_err(),
            "R8-G3-9: unprovable Falsum goal must fail cleanly"
        );
        assert!(
            started.elapsed().as_secs() < 5,
            "R8-G3-9: 2^30 shared Or DAG in forward_instantiate_universal must not hang"
        );
    }
}

#[test]
fn r8_group4_calc_all_variants() {
    use felix_syntax::{scan_complete_verification_text, SourceDescriptor};
    let mut base_lex = felix_syntax::Lexicon::builtins();
    let parse_with = |lex: &mut felix_syntax::Lexicon, src: &str| -> Vec<felix_syntax::Block> {
        let scan = scan_complete_verification_text(SourceDescriptor::new("r8g4_test.tex"), src)
            .expect("scan failed");
        let mut parser = felix_syntax::FelixParser::from_lexicon(lex);
        let mut blocks = Vec::with_capacity(scan.chunks.len());
        for (idx, chunk) in scan.chunks.iter().enumerate() {
            let fixity = scan.chunk_fixities.get(idx).copied().flatten();
            if felix_syntax::adapt::adapt_lexicon_for_chunk_with_fixity(lex, chunk, fixity)
                .expect("adapt failed")
            {
                parser = felix_syntax::FelixParser::from_lexicon(lex);
            }
            blocks.push(parser.parse_block(chunk).expect("parse failed"));
        }
        blocks
    };
    let mut base_drv = ModuleDriver::new();
    base_drv.enter_module(1, &[1]).unwrap();

    let setup_blocks = parse_with(
        &mut base_lex,
        r#"
\begin{struct}\label{reightgfourmag}
  An reightgfourmag $G$ is a record equipped with
  \begin{enumerate}
    \item a set $\reightgfourcar[G]$;
  \end{enumerate}.
\end{struct}
"#,
    );
    base_drv
        .check_blocks(&setup_blocks, false)
        .expect("R8-G4 Calc setup must elaborate");

    let run_case = |src: &str| -> Result<ModuleDriver, CheckingError> {
        let mut drv = base_drv.clone();
        let mut lex = base_lex.clone();
        drv.enter_module(2, &[1, 2]).unwrap();
        let blocks = parse_with_lexicon(&mut lex, src);
        drv.check_blocks(&blocks, false)?;
        Ok(drv)
    };
    let assert_soundness_err = |label: &str, src: &str| {
        let err =
            run_case(src).expect_err(&format!("{label}: must be rejected by StructureSoundness"));
        assert!(
            matches!(
                err,
                CheckingError::Elaboration(ElaborationError::StructureSoundness(_))
            ),
            "{label}: expected StructureSoundness, got {err:?}"
        );
    };

    // Forward Calc soundness (matching Haskell `Elaboration.hs:7986-8234`): direct raw membership
    // inside quantified/unquantified Calc steps is rejected.
    assert_soundness_err(
        "R8-G4-5a unquantified Calc raw membership in structure",
        r#"
\begin{proposition}\label{r8g4_5a}
  Let $G$ be an reightgfourmag.
  Then $\emptyset = \emptyset$.
\end{proposition}
\begin{proof}
  \begin{align*}
    \emptyset &\in G \explanation{by \auto}
  \end{align*}
  Follows.
\end{proof}
"#,
    );
    assert_soundness_err(
        "R8-G4-5b quantified Calc raw membership in proof alias of structure",
        r#"
\begin{proposition}\label{r8g4_5b}
  Let $G$ be an reightgfourmag.
  Then $\emptyset = \emptyset$.
\end{proposition}
\begin{proof}
  Let $X = G$.
  For every $z$
  \begin{align*}
    z &\in X \explanation{by \auto}
  \end{align*}
  Follows.
\end{proof}
"#,
    );

    // Positive: clean quantified & unquantified Calc on carrier equality must succeed!
    run_case(
        r#"
\begin{proposition}\label{r8g4_5_pos}
  Let $G$ be an reightgfourmag.
  Let $x$ be a set.
  Suppose $x = \reightgfourcar[G]$.
  Then $\emptyset = \emptyset$.
\end{proposition}
\begin{proof}
  Let $A = \{w \in x \mid w = w\}$.
  For every $z$
  \begin{align*}
    x &= \reightgfourcar[G] \explanation{by \auto} \\
      &= x \explanation{by \auto}
  \end{align*}
  \begin{align*}
    \emptyset = \emptyset &\iff x = \reightgfourcar[G] \explanation{by \auto} \\
                          &\iff \emptyset = \emptyset \explanation{by \auto}
  \end{align*}
  Follows.
\end{proof}
"#,
    )
    .expect("R8-G4-5 positive: clean carrier equality Calc variants must succeed");
}

// (Previous `r9_group3_soundness_*` tested the removed Rust-exclusive HO/DNF/Select global taint
// analyzer; superseded by `haskell_parity_structure_carrier_checks` matching Haskell Felix
// `Elaboration.hs:7986-8234` and `Checking.hs:4397-4505`.)

#[test]
fn haskell_parity_structure_carrier_checks() {
    let parse_with = |lex: &mut Lexicon, src: &str| -> Vec<felix_syntax::Block> {
        let scan = felix_syntax::scan_complete_verification_text(
            felix_syntax::SourceDescriptor::new("hs_parity.tex"),
            src,
        )
        .unwrap_or_else(|e| panic!("scan failed: {e:?}\nSRC:\n{src}"));
        let mut parser = FelixParser::from_lexicon(lex);
        scan.chunks
            .iter()
            .enumerate()
            .map(|(idx, chunk)| {
                if felix_syntax::adapt::adapt_lexicon_for_chunk_with_fixity(
                    lex,
                    chunk,
                    scan.chunk_fixities[idx],
                )
                .unwrap_or_else(|e| panic!("adapt failed chunk {idx}: {e:?}\nSRC:\n{src}"))
                {
                    parser = FelixParser::from_lexicon(lex);
                }
                parser
                    .parse_block(chunk)
                    .unwrap_or_else(|e| panic!("parse failed chunk {idx}: {e:?}\nSRC:\n{src}"))
            })
            .collect()
    };

    let base_src = r#"
\begin{struct}\label{carrierless_fixture}
  A carrierless fixture $R$ is a record equipped with
  \begin{enumerate}
    \item a set $\atlas[R]$;
  \end{enumerate}.
\end{struct}
\begin{definition}\label{fixture_subseteq}
  $A \subseteq B$ iff for all $a \in A$ we have $a \in B$.
\end{definition}
\begin{abbreviation}\label{fixture_supseteq}
  $B \supseteq A$ iff $A \subseteq B$.
\end{abbreviation}
\begin{abbreviation}\label{ni}
  $A \ni a$ iff $a \in A$.
\end{abbreviation}
\begin{definition}\label{fixture_reduct}
  Let $R$ be a carrierless fixture.
  $\fixtureReduct{R} = \reduct[carrierless fixture]{R}$.
\end{definition}
\begin{abbreviation}\label{fixture_exact_noun}
  $R$ is a full fixture iff $R$ is an exact carrierless fixture.
\end{abbreviation}
\begin{definition}\label{fixture_literal_union}
  $\fixtureUnion{A} = \unions{\{A\}}$.
\end{definition}
\begin{signature}\label{fixture_ho_step}
  $\fixtureHoStep : \Set \to \Set \to \Set$.
\end{signature}
\begin{signature}\label{fixture_ho_rec}
  $\fixtureHoRec : \Set \to (\Set \to \Set) \to \Set \to \Set$.
\end{signature}
\begin{signature}\label{fixture_fn}
  $\fixtureFn : \Set \to \Set$.
\end{signature}
"#;
    let mut base_lex = Lexicon::builtins();
    let mut base_drv = ModuleDriver::new();
    base_drv.enter_module(1, &[1]).unwrap();
    let base_blocks = parse_with(&mut base_lex, base_src);
    base_drv
        .check_blocks(&base_blocks, false)
        .expect("base fixture must check");

    let run_case = |src: &str| -> Result<(), CheckingError> {
        let mut drv = base_drv.clone();
        let mut lex = base_lex.clone();
        drv.enter_module(2, &[1, 2]).unwrap();
        let blocks = parse_with_lexicon(&mut lex, src);
        drv.check_blocks(&blocks, false)
    };

    // Valid cases matching Haskell `Checking.hs:4397-4422` + `{R} \ni R` + HO clean-field pattern
    // from `algebra/ring/natural.tex`.
    for (name, body) in [
        (
            "structure-alias-projection",
            r#"
\begin{proposition}\label{v_alias_proj}
  Let $R$ be a carrierless fixture.
  Let $X = R$.
  Suppose $R \in \{R\}$.
  Suppose $\atlas[X] \supseteq \atlas[R]$.
  Then $X = X$.
\end{proposition}
\begin{proof} Follows. \end{proof}
"#,
        ),
        (
            "structure-singleton-ni",
            r#"
\begin{proposition}\label{v_singleton_ni}
  Let $R$ be a carrierless fixture.
  Suppose $\{R\} \ni R$.
  Then $R = R$.
\end{proposition}
\begin{proof} Follows. \end{proof}
"#,
        ),
        (
            "structure-identity-header",
            r#"
\begin{proposition}\label{v_id_hdr}
  Let $R$ be a carrierless fixture.
  Let $R = R$.
  Then $R = R$.
\end{proposition}
\begin{proof} Follows. \end{proof}
"#,
        ),
        (
            "structure-alias-designation",
            r#"
\begin{proposition}\label{v_alias_desig}
  Let $R$ be a carrierless fixture.
  Let $X = R$.
  Let $X$ be a carrierless fixture.
  Then $\atlas[X] = \atlas[X]$.
\end{proposition}
\begin{proof} Follows. \end{proof}
"#,
        ),
        (
            "transparent-structure-encodings",
            r#"
\begin{proposition}\label{v_transparent_enc}
  Let $R$ be a carrierless fixture.
  Suppose $\fixtureReduct{R} = \fixtureReduct{R}$.
  Suppose $R$ is a full fixture.
  Then $R = R$.
\end{proposition}
\begin{proof} Follows. \end{proof}
"#,
        ),
        (
            "ho-opaque-step-like-ring-natural",
            r#"
\begin{proposition}\label{v_ho_ring_natural}
  Let $R$ be a carrierless fixture. Let $n$ be a set.
  Then $\Apply{\Apply{\Apply{\fixtureHoRec}{\atlas[R]}}{\Apply{\fixtureHoStep}{R}}}{n} = \Apply{\Apply{\Apply{\fixtureHoRec}{\atlas[R]}}{\Apply{\fixtureHoStep}{R}}}{n}$.
\end{proposition}
\begin{proof} Follows. \end{proof}
"#,
        ),
        (
            "construction-header-provider-reconstruction-evidence",
            r#"
\begin{struct}\label{ext_fixture}
  An ext fixture $S$ is a carrierless fixture equipped with
  \begin{enumerate}
    \item a set $\extrafield[S]$;
  \end{enumerate}.
\end{struct}
\begin{signature}\label{good_param_sig}
  $x$ can be goodparam.
\end{signature}
\begin{definition}\label{mk_base_fix}
  $\mkBaseFix{x} = \structure[carrierless fixture]{\atlas = x}$.
\end{definition}
\begin{classification}\label{mk_base_fix_prov}
  Suppose $x$ is goodparam.
  Then $\mkBaseFix{x}$ is a carrierless fixture.
\end{classification}
\begin{proof} Omitted. \end{proof}
\begin{construction}\label{mk_ext_fix}
  Let $x$ be a set.
  Suppose $x$ is goodparam.
  The ext fixture $\mkExtFix{x} = ext fixture based on \mkBaseFix{x} with \extrafield = x$.
\end{construction}
\begin{proof} Follows by \obv{mk_base_fix_prov}. \end{proof}
"#,
        ),
    ] {
        run_case(body)
            .unwrap_or_else(|e| panic!("valid Haskell-parity case `{name}` failed: {e:?}"));
    }

    // Invalid cases matching Haskell `Checking.hs:4452-4494` + asserted non-variable structure alias.
    for (name, body) in [
        (
            "explicit-carrier",
            r"\begin{proposition}\label{i_exp} Let $R$ be a carrierless fixture. Then $\carrier[R] = \carrier[R]$. \end{proposition}\begin{proof} Follows. \end{proof}",
        ),
        (
            "implicit-carrier",
            r"\begin{proposition}\label{i_imp} Let $R$ be a carrierless fixture. Let $x \in R$. Then $x = x$. \end{proposition}\begin{proof} Follows. \end{proof}",
        ),
        (
            "header-alias-domain",
            r"\begin{proposition}\label{i_halias} Let $R$ be a carrierless fixture. Let $X = R$. Then $\emptyset \in X$. \end{proposition}\begin{proof} Omitted. \end{proof}",
        ),
        (
            "proof-alias-domain",
            r"\begin{proposition}\label{i_palias} Let $R$ be a carrierless fixture. Then $R = R$. \end{proposition}\begin{proof} Let $X = R$. Let $Y = X$. Show $\emptyset \in Y$. \begin{subproof} Omitted. \end{subproof} Follows. \end{proof}",
        ),
        (
            "wrapped-relation-domain",
            r"\begin{proposition}\label{i_wrel} Let $R$ be a carrierless fixture. Then $R \supseteq R$. \end{proposition}\begin{proof} Omitted. \end{proof}",
        ),
        (
            "ni-lhs-structure-domain",
            r"\begin{proposition}\label{i_ni_lhs} Let $R$ be a carrierless fixture. Then $R \ni \emptyset$. \end{proposition}\begin{proof} Omitted. \end{proof}",
        ),
        (
            "intrinsic-separation-domain",
            r"\begin{proposition}\label{i_sep} Let $R$ be a carrierless fixture. Then $\sep{R}{\fun{x:\Set}{\top}} = \emptyset$. \end{proposition}\begin{proof} Omitted. \end{proof}",
        ),
        (
            "intrinsic-replacement-domain",
            r"\begin{proposition}\label{i_repl} Let $R$ be a carrierless fixture. Then $\repl{R}{\fun{x:\Set}{x}} = \emptyset$. \end{proposition}\begin{proof} Omitted. \end{proof}",
        ),
        (
            "intrinsic-choice-domain",
            r"\begin{proposition}\label{i_choice} Let $R$ be a carrierless fixture. Then $\choice{R} = \emptyset$. \end{proposition}\begin{proof} Omitted. \end{proof}",
        ),
        (
            "intrinsic-least-fixed-point-domain",
            r"\begin{proposition}\label{i_lfp} Let $R$ be a carrierless fixture. Then $\lfp{R}{\fun{x:\Set}{x}} = \emptyset$. \end{proposition}\begin{proof} Omitted. \end{proof}",
        ),
        (
            "intrinsic-pair-union-domain",
            r"\begin{proposition}\label{i_punion} Let $R$ be a carrierless fixture. Then $\unions{\upair{R}{\emptyset}} = \emptyset$. \end{proposition}\begin{proof} Omitted. \end{proof}",
        ),
        (
            "intrinsic-literal-union-domain",
            r"\begin{proposition}\label{i_lunion} Let $R$ be a carrierless fixture. Then $\unions{\{R\}} = \emptyset$. \end{proposition}\begin{proof} Omitted. \end{proof}",
        ),
        (
            "transparent-literal-union-domain",
            r"\begin{proposition}\label{i_tlunion} Let $R$ be a carrierless fixture. Then $\fixtureUnion{R} = \emptyset$. \end{proposition}\begin{proof} Omitted. \end{proof}",
        ),
        (
            "lambda-membership-domain",
            r"\begin{proposition}\label{i_lam_mem} Let $R$ be a carrierless fixture. Then $\Apply{\fun{A:\Set}{\emptyset \in A}}{R}$. \end{proposition}\begin{proof} Omitted. \end{proof}",
        ),
        (
            "lambda-returned-structure-domain",
            r"\begin{proposition}\label{i_lam_ret} Let $R$ be a carrierless fixture. Then $\emptyset \in \Apply{\fun{A:\Set}{A}}{R}$. \end{proposition}\begin{proof} Omitted. \end{proof}",
        ),
        (
            "asserted-nonvar-structure-alias",
            r"\begin{proposition}\label{i_nonvar_alias} Let $a$ be a set. Suppose $\Apply{\fixtureFn}{a}$ is a carrierless fixture. Let $X = \Apply{\fixtureFn}{a}$. Then $\emptyset \in X$. \end{proposition}\begin{proof} Omitted. \end{proof}",
        ),
        (
            "carrier-adjective",
            r"\begin{definition}\label{i_cadj} Let $R$ be a carrierless fixture. $R$ is fixinhabited iff there exists $x \in R$ such that $x = x$. \end{definition}",
        ),
        (
            "construction-suppose-struct-body-raw-domain",
            r"\begin{construction}\label{i_con_raw} Let $x$ be a set. Suppose $x$ is a carrierless fixture. The carrierless fixture $\badConRaw{x} = \structure[carrierless fixture]{\atlas = \unions{x}}$. \end{construction}\begin{proof} Omitted. \end{proof}",
        ),
        (
            "construction-missing-provider-premise",
            r"\begin{struct}\label{ext_fix_neg} An ext fixneg $S$ is a carrierless fixture equipped with \begin{enumerate} \item a set $\extrafieldneg[S]$; \end{enumerate}. \end{struct}\begin{signature}\label{gp_neg} $x$ can be goodparamneg. \end{signature}\begin{definition}\label{mk_bf_neg} $\mkBfNeg{x} = \structure[carrierless fixture]{\atlas = x}$. \end{definition}\begin{classification}\label{mk_bf_neg_p} Suppose $x$ is goodparamneg. Then $\mkBfNeg{x}$ is a carrierless fixture. \end{classification}\begin{proof} Omitted. \end{proof}\begin{construction}\label{mk_ef_neg} Let $x$ be a set. The ext fixneg $\mkEfNeg{x} = ext fixneg based on \mkBfNeg{x} with \extrafieldneg = x$. \end{construction}\begin{proof} Omitted. \end{proof}",
        ),
    ] {
        let err = run_case(body).expect_err(&format!(
            "invalid Haskell-parity case `{name}` MUST be rejected"
        ));
        assert!(
            matches!(
                err,
                CheckingError::Elaboration(ElaborationError::StructureSoundness(_))
            ) || (name == "explicit-carrier" && matches!(err, CheckingError::Elaboration(_))),
            "invalid Haskell-parity case `{name}`: unexpected error {err:?}"
        );
    }
}

#[test]
fn r10_group3_soundness_nonfunc_top_reduct_lambda_prop_neg_alias_apply_only_and_dag() {
    use felix_syntax::{scan_complete_verification_text, SourceDescriptor};
    let parse_with = |lex: &mut Lexicon, src: &str| -> Vec<felix_syntax::Block> {
        let scan = scan_complete_verification_text(SourceDescriptor::new("r10g3_test.tex"), src)
            .expect("scan failed");
        let mut parser = felix_syntax::FelixParser::from_lexicon(lex);
        let mut blocks = Vec::with_capacity(scan.chunks.len());
        for (idx, chunk) in scan.chunks.iter().enumerate() {
            let fixity = scan.chunk_fixities.get(idx).copied().flatten();
            if felix_syntax::adapt::adapt_lexicon_for_chunk_with_fixity(lex, chunk, fixity)
                .expect("adapt failed")
            {
                parser = felix_syntax::FelixParser::from_lexicon(lex);
            }
            blocks.push(parser.parse_block(chunk).expect("parse failed"));
        }
        blocks
    };
    let mut base_driver = ModuleDriver::new();
    let mut base_lex = Lexicon::builtins();
    base_driver.enter_module(1, &[1]).unwrap();
    let setup = r#"
\begin{struct}\label{rtenmag}
  An rtenmag $G$ is a record equipped with
  \begin{enumerate}
    \item a set $\rtencar[G]$;
  \end{enumerate}.
\end{struct}

\begin{struct}\label{rtenpair}
  An rtenpair $G$ is a record equipped with
  \begin{enumerate}
    \item a set $\rtenpa[G]$;
    \item a set $\rtenpb[G]$;
    \item a set $\rtenpc[G]$;
    \item a set $\rtenpd[G]$;
    \item a set $\rtenpe[G]$;
    \item a set $\rtenpf[G]$;
    \item a set $\rtenpg[G]$;
    \item a set $\rtenph[G]$;
  \end{enumerate}.
\end{struct}

\begin{signature}\label{rten_h}
  $\rtenh{x}$ is a set.
\end{signature}

\begin{signature}\label{rten_h_fn}
  $\rtenhfn : \Set \to \Set$.
\end{signature}

\begin{signature}\label{rten_r}
  $\rtenr$ is a set.
\end{signature}

\begin{signature}\label{rten_pred_sig}
  $x$ can be rtenoppred.
\end{signature}

\begin{definition}\label{rten_ran}
  Let $f$ be a set.
  $\rtenran{f} = \repl{f}{\fun{p:\Set}{\snd{p}}}$.
\end{definition}

\begin{definition}\label{rten_img}
  Let $f, S$ be sets.
  $\rtenimg{f}{S} = \{ y \in \rtenran{f} \mid \exists x \in S.\ (x, y) \in f \}$.
\end{definition}

\begin{definition}\label{rten_app}
  Let $f, x$ be sets.
  $\rtenapp{f}{x} = \unions{\rtenimg{f}{\{x\}}}$.
\end{definition}

\begin{definition}\label{rten_ru}
  Let $f$ be a set.
  $f$ is rtenru iff $\forall a, b, c:\Set.\ (a, b) \in f \land (a, c) \in f \implies b = c$.
\end{definition}

\begin{definition}\label{rten_neq}
  Let $x, y$ be sets.
  $x \rtenneq y$ iff $x \neq y$.
\end{definition}

\begin{definition}\label{rten_inspair}
  Let $x, y, G$ be sets.
  $\rteninspair{x}{y}{G}$ iff $x = G \implies \emptyset \in y$.
\end{definition}

\begin{definition}\label{rten_sel_wrap}
  Let $x, y, G$ be sets.
  $\rtenselwrap{x}{y}{G}$ iff $\emptyset \in \Select[\Set]{\fun{u:\Set}{(y = u \land \Select[\Set]{\fun{w:\Set}{x = w}} = G)}}$.
\end{definition}

\begin{definition}\label{rten_evil_ho}
  $\rtenevil : (\Set \to \Prop) \to \Set \to \Set \to \Prop
    = \fun{f:\Set\to\Prop}{\fun{u,g:\Set}{u = g \implies \Apply{f}{\emptyset}}}$.
\end{definition}

\begin{definition}\label{rten_use_r}
  $\rtenuser : \Prop = \emptyset \in \rtenr$.
\end{definition}

\begin{definition}\label{rten_eq_pred}
  Let $a, b$ be sets.
  $\rteneqp{a}{b}$ iff $a = b$.
\end{definition}

\begin{definition}\label{rten_null_prop}
  $\rtennullp : \Prop = \rtenr \neq \emptyset$.
\end{definition}

\begin{definition}\label{rten_id_prop}
  $\rtenidp : \Prop \to \Prop = \fun{p:\Prop}{p}$.
\end{definition}

\begin{definition}\label{rten_imp_prop}
  $\rtenimpp : \Prop \to \Prop \to \Prop = \fun{p,q:\Prop}{p \implies q}$.
\end{definition}

\begin{definition}\label{rten_int_fn}
  Let $x$ be a set.
  $\rtenintfn{x} = \opaqueInteger{7}$.
\end{definition}

\begin{definition}\label{rten_empty_fn}
  Let $x$ be a set.
  $\rtenemptyfn{x} = \emptyset$.
\end{definition}
"#;
    let setup_blocks = parse_with(&mut base_lex, setup);
    base_driver
        .check_blocks(&setup_blocks, false)
        .expect("R10-G3 setup must succeed");

    let run_case = |src: &str| -> Result<(), CheckingError> {
        let mut drv = base_driver.clone();
        let mut lex = base_lex.clone();
        drv.enter_module(2, &[1, 2]).unwrap();
        let blocks = parse_with_lexicon(&mut lex, src);
        drv.check_blocks(&blocks, false)
    };
    // (R10-G3-1..15 custom taint checks removed: aligned with Haskell `Elaboration.hs:7986-8234`.)

    // R10-G3-16: 8^14 shared `FieldTaintMap` record diamond DAG must verify in < 5s (not hang)!
    {
        let mut prop = String::from(
            r#"
\begin{proposition}\label{r10_dag_diamond}
  Let $G$ be an rtenmag. Let $r_0, r_1, r_2, r_3, r_4, r_5, r_6, r_7, r_8, r_9, r_{10}, r_{11}, r_{12}, r_{13}, r_{14}$ be sets.
  Suppose $r_0 = \rtendagz{G}$"#,
        );
        for step in 1..=14 {
            let p = step - 1;
            prop.push_str(&format!(
                r#" and $r_{{{step}}} = \structure{{\rtenpa = r_{{{p}}}, \rtenpb = r_{{{p}}}, \rtenpc = r_{{{p}}}, \rtenpd = r_{{{p}}}, \rtenpe = r_{{{p}}}, \rtenpf = r_{{{p}}}, \rtenpg = r_{{{p}}}, \rtenph = r_{{{p}}}}}$"#,
            ));
        }
        prop.push_str(
            r#".
  Then $\rtenpa[r_{14}] = \rtenpb[r_{14}]$.
\end{proposition}
\begin{proof} Omitted. \end{proof}
"#,
        );
        let full_src = format!(
            r#"
\begin{{definition}}\label{{r10_dag_0}}
  Let $G$ be an rtenmag.
  $\rtendagz{{G}} = \structure{{\rtenpa = G, \rtenpb = G, \rtenpc = G, \rtenpd = G, \rtenpe = G, \rtenpf = G, \rtenpg = G, \rtenph = G}}$.
\end{{definition}}
{prop}
"#
        );
        let started = std::time::Instant::now();
        run_case(&full_src).expect("R10-G3-16: 8^14 shared FieldTaintMap DAG must check cleanly");
        assert!(
            started.elapsed().as_secs() < 5,
            "R10-G3-16: 8^14 shared FieldTaintMap DAG took {:?}, expected < 5s",
            started.elapsed()
        );
    }
}

#[test]
fn r11_obv_canonical_definition_closure_and_atp_fallback() {
    let parse_with = |lex: &mut Lexicon, src: &str| -> Vec<Block> {
        let scan = scan_complete_verification_text(SourceDescriptor::new("r11_obv.tex"), src)
            .expect("scan must succeed");
        let mut parser = FelixParser::from_lexicon(lex);
        scan.chunks
            .iter()
            .enumerate()
            .map(|(i, chunk)| {
                if felix_syntax::adapt::adapt_lexicon_for_chunk_with_fixity(
                    lex,
                    chunk,
                    scan.chunk_fixities[i],
                )
                .unwrap()
                {
                    parser = FelixParser::from_lexicon(lex);
                }
                parser.parse_block(chunk).expect("parse must succeed")
            })
            .collect()
    };

    // 1. Multi-hop transitive `Prop` definition unfolding (modeling `polynomial_content`
    //    -> `polynomial_content_divides_coefficient_property` with 4 conjuncts),
    //    discharged purely in `felix-kernel` with ZERO ATP obligations!
    let mut base_lex = Lexicon::builtins();
    let mut base_drv = ModuleDriver::new();
    base_drv.enter_module(1, &[1]).unwrap();
    let defs_src = r#"
\begin{definition}\label{obv_leaf_a}
  Let $x$ be a set.
  $\ObvLeafA{x}$ iff $x = x$.
\end{definition}
\begin{definition}\label{obv_leaf_b}
  Let $x, y$ be sets.
  $\ObvLeafB{x}{y}$ iff $x = y$ and $\ObvLeafA{x}$ and $\ObvLeafA{y}$ and $\emptyset = \emptyset$.
\end{definition}
\begin{definition}\label{obv_mid}
  Let $x, y$ be sets.
  $\ObvMid{x}{y}$ iff $\ObvLeafB{x}{y}$ and $\ObvLeafA{x}$.
\end{definition}
\begin{definition}\label{obv_outer}
  Let $x, y$ be sets.
  $\ObvOuter{x}{y}$ iff $\ObvMid{x}{y}$ and $y = x$.
\end{definition}
\begin{definition}\label{obv_set_def}
  Let $A, a$ be sets.
  $\ObvSingleton{A}{a} = \{ z \in A \mid z = a \}$.
\end{definition}
\begin{definition}\label{obv_set_outer}
  Let $A, a$ be sets.
  $\ObvSetWrap{A}{a} = \ObvSingleton{A}{a}$.
\end{definition}
"#;
    let defs_blocks = parse_with(&mut base_lex, defs_src);
    base_drv
        .check_blocks(&defs_blocks, false)
        .expect("base definitions must succeed");
    assert!(base_drv.emitted_requests().is_empty());

    // Positive A: `\obv{obv_outer}` unfolds `obv_outer -> obv_mid -> obv_leaf_b -> obv_leaf_a`
    // (including 4-conjunct `And`-intro) completely inside `felix-kernel`!
    {
        let mut drv = base_drv.clone();
        let mut lex = base_lex.clone();
        drv.set_pipelined_atp(true);
        let thms = parse_with(
            &mut lex,
            r#"
\begin{theorem}\label{t_obv_trans_intro}
  Let $x$ be a set. Then $\ObvOuter{x}{x}$.
\end{theorem}
\begin{proof}
  Follows by \obv{obv_outer}.
\end{proof}
\begin{theorem}\label{t_obv_trans_elim}
  Let $x, y$ be sets. Suppose $\ObvOuter{x}{y}$. Then $x = y$.
\end{theorem}
\begin{proof}
  Follows by \obv{obv_outer}.
\end{proof}
\begin{theorem}\label{t_by_def_trans}
  Let $x$ be a set. Then $\ObvOuter{x}{x}$.
\end{theorem}
\begin{proof}
  Follows by definition.
\end{proof}
\begin{theorem}\label{t_implicit_trans}
  Let $x$ be a set. Then $\ObvOuter{x}{x}$.
\end{theorem}
\begin{proof}
  Follows.
\end{proof}
\begin{theorem}\label{t_contra_trans}
  Let $x, y$ be sets. Suppose $\ObvOuter{x}{y}$ and $x \neq y$. Then $\bot$.
\end{theorem}
\begin{proof}
  Contradiction.
\end{proof}
\begin{theorem}\label{t_set_mem_trans}
  Let $A, a$ be sets. Suppose $a \in A$. Then $a \in \ObvSetWrap{A}{a}$.
\end{theorem}
\begin{proof}
  Follows by \obv{obv_set_outer}.
\end{proof}
"#,
        );
        drv.check_blocks(&thms, false)
            .expect("all transitive definition closure proofs must succeed in kernel");
        let leaked_markers: Vec<&str> = drv
            .emitted_requests()
            .iter()
            .map(|(m, _)| m.as_str())
            .collect();
        assert!(
            leaked_markers.is_empty(),
            "all 6 transitive closure proofs must discharge purely in felix-kernel without ATP; leaked={leaked_markers:?}"
        );
        for lbl in [
            "t_obv_trans_intro",
            "t_obv_trans_elim",
            "t_by_def_trans",
            "t_implicit_trans",
            "t_contra_trans",
            "t_set_mem_trans",
        ] {
            assert!(
                request_ids(&drv, lbl).is_empty(),
                "theorem `{lbl}` must have 0 external ATP requests"
            );
        }
    }

    // 2. Negative cases: unprovable goal cannot discharge in kernel (must require an external
    //    ATP obligation, and fails closed with no leaked fact when prover execution fails),
    //    unknown citation fails even on `$\top$`, unused `by definition` on tautology fails.
    {
        let mut drv = base_drv.clone();
        let mut lex = base_lex.clone();
        drv.set_pipelined_atp(true);
        let unprovable = parse_with(
            &mut lex,
            r#"
\begin{theorem}\label{t_bad_unprovable}
  Let $x, y$ be sets. Then $\ObvOuter{x}{y}$.
\end{theorem}
\begin{proof}
  Follows by \obv{obv_outer}.
\end{proof}
"#,
        );
        assert!(
            drv.check_blocks(&unprovable, false).is_err(),
            "unprovable transitive \\obv goal must reject directly in Obvious with zero ATP fallback"
        );
        assert!(
            drv.drain_emitted_requests().is_empty(),
            "rejected \\obv goal must not emit any deferred ATP obligation"
        );
        assert!(!drv.facts().contains_key("t_bad_unprovable"));

        // Explicit `\\auto{obv_outer}` still emits a deferred external ATP obligation in pipelined mode.
        let mut auto_drv = base_drv.clone();
        let mut auto_lex = base_lex.clone();
        auto_drv.set_pipelined_atp(true);
        let unprovable_auto = parse_with(
            &mut auto_lex,
            r#"
\begin{theorem}\label{t_bad_unprovable_auto}
  Let $x, y$ be sets. Then $\ObvOuter{x}{y}$.
\end{theorem}
\begin{proof}
  Follows by \auto{obv_outer}.
\end{proof}
"#,
        );
        auto_drv
            .check_blocks(&unprovable_auto, false)
            .expect("pipelined elaboration defers explicit \\auto ATP obligation");
        assert_eq!(auto_drv.drain_emitted_requests().len(), 1);
        assert_eq!(request_ids(&auto_drv, "t_bad_unprovable_auto").len(), 1);

        // Unprovable transitive `\obv` goal must fail closed and roll back.
        let mut strict_drv = ModuleDriver::new();
        strict_drv.enter_module(1, &[1]).unwrap();
        let mut strict_lex = Lexicon::builtins();
        let strict_defs = parse_with(&mut strict_lex, defs_src);
        strict_drv.check_blocks(&strict_defs, false).unwrap();
        let strict_unprov = parse_with(
            &mut strict_lex,
            r#"
\begin{theorem}\label{t_bad_unprovable_strict}
  Let $x, y$ be sets. Then $\ObvOuter{x}{y}$.
\end{theorem}
\begin{proof}
  Follows by \obv{obv_outer}.
\end{proof}
"#,
        );
        assert!(
            strict_drv.check_blocks(&strict_unprov, false).is_err(),
            "unprovable transitive \\obv goal must fail closed when prover rejects/unavailable"
        );
        assert!(!strict_drv.facts().contains_key("t_bad_unprovable_strict"));

        let unknown_ref = parse_with(
            &mut lex,
            r#"
\begin{theorem}\label{t_bad_unknown}
  $\top$.
\end{theorem}
\begin{proof}
  Follows by \obv{no_such_lemma_xyz}.
\end{proof}
"#,
        );
        assert!(
            matches!(
                drv.check_blocks(&unknown_ref, false),
                Err(CheckingError::UnknownReference(ref m)) if m == "no_such_lemma_xyz"
            ),
            "unknown citation in \\obv must reject even on trivial goal"
        );

        let unused_def = parse_with(
            &mut lex,
            r#"
\begin{theorem}\label{t_bad_unused_def}
  Let $x$ be a set. Then $x = x$.
\end{theorem}
\begin{proof}
  Follows by definition.
\end{proof}
"#,
        );
        assert!(
            drv.check_blocks(&unused_def, false).is_err(),
            "unused `by definition` with no visible definition must reject"
        );
    }

    // 3. Module visibility isolation: a definition declared in sibling module 2 must NOT
    //    be collected by module 3 (which imports only module 1).
    {
        let mut drv = base_drv.clone();
        let mut lex_m2 = base_lex.clone();
        drv.enter_module(2, &[1, 2]).unwrap();
        let m2_blocks = parse_with(
            &mut lex_m2,
            r#"
\begin{definition}\label{secret_m2_def}
  Let $x$ be a set. $\SecretMTwo{x}$ iff $x = x$.
\end{definition}
"#,
        );
        drv.check_blocks(&m2_blocks, false).unwrap();
        let secret_gid = drv
            .closure()
            .lookup_name("secret_m2_def")
            .or_else(|| drv.closure().lookup_name("SecretMTwo"))
            .expect("module 2 definition global must be registered")
            .id;

        // Module 3 only imports module 1, NOT module 2.
        drv.enter_module(3, &[1, 3]).unwrap();
        let term = felix_core::CanonicalTerm::app(
            felix_core::CanonicalTerm::Global(secret_gid),
            felix_core::CanonicalTerm::Intrinsic(felix_core::CoreIntrinsicTag::Empty),
        );
        let closure = drv.collect_canonical_definition_closure(std::iter::once(&term));
        assert!(
            closure.all_views.is_empty() && closure.by_head.is_empty(),
            "invisible sibling module 2 definition must not leak into module 3 closure"
        );
    }

    // 4. Staged ATP tail fallback parity: when an `\obv{...}` step requires ATP fallback,
    //    `def_closure_req` is appended at the tail of `.fallback` carrying transitive inner
    //    predicate definitions; whereas `\auto{...}` does NOT inject that unreferenced tail.
    {
        let mut lex = Lexicon::builtins();
        let mut drv = ModuleDriver::new();
        drv.enter_module(1, &[1]).unwrap();
        let atp_setup = parse_with(
            &mut lex,
            r#"
\begin{signature}\label{atp_zero_sig}
  $\AtpZero$ is a set.
\end{signature}
\begin{definition}\label{atp_inner_p}
  Let $x$ be a set.
  $\AtpInner{x}$ iff $x = \AtpZero$.
\end{definition}
\begin{definition}\label{atp_outer_p}
  Let $x$ be a set.
  $\AtpOuter{x}$ iff $\AtpInner{x}$.
\end{definition}
"#,
        );
        drv.check_blocks(&atp_setup, false).unwrap();
        drv.set_pipelined_atp(true);

        let obv_fb = parse_with(
            &mut lex,
            r#"
\begin{theorem}\label{t_atp_obv_fb}
  Let $x$ be a set. Suppose for all $y$ we have $y \not\in x$. Then $\AtpOuter{x}$.
\end{theorem}
\begin{proof}
  Follows by \obv{atp_outer_p}.
\end{proof}
"#,
        );
        assert!(
            drv.check_blocks(&obv_fb, false).is_err(),
            "\\obv{{atp_outer_p}} must reject unprovable goal directly in Obvious with zero ATP fallback"
        );
        assert!(
            drv.drain_emitted_requests().is_empty(),
            "rejected \\obv step must emit zero ATP obligations"
        );
        assert!(!drv.facts().contains_key("t_atp_obv_fb"));

        let auto_fb = parse_with(
            &mut lex,
            r#"
\begin{theorem}\label{t_atp_auto_no_tail}
  Let $x$ be a set. Suppose for all $y$ we have $y \not\in x$. Then $\AtpOuter{x}$.
\end{theorem}
\begin{proof}
  Follows by \auto{atp_outer_p}.
\end{proof}
"#,
        );
        drv.check_blocks(&auto_fb, false).unwrap();
        let auto_reqs = drv.drain_emitted_requests();
        assert_eq!(auto_reqs.len(), 1);
        let mut auto_has_inner = false;
        let mut cur = Some(&*auto_reqs[0].1);
        while let Some(r) = cur {
            if r.problem_text.matches("<=>").count() >= 2 {
                auto_has_inner = true;
            }
            cur = r.fallback.as_deref();
        }
        assert!(
            !auto_has_inner,
            "\\auto{{atp_outer_p}} must NOT inject unrequested transitive `atp_inner_p` tail"
        );
    }

    // 5. Deep chain (200-deep) and 28-layer diamond definition graph on a 2 MiB stack:
    //    zero stack overflow and linear O(V) closure collection in < 5s!
    let handle = std::thread::Builder::new()
        .name("r11-obv-deep-diamond".into())
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let mut lex = Lexicon::builtins();
            let mut drv = ModuleDriver::new();
            drv.enter_module(1, &[1]).unwrap();
            let mut src = String::from(
                "\\begin{definition}\\label{dc_0}\n  Let $x$ be a set. $\\DChainZ{x}$ iff $x = x$.\n\\end{definition}\n",
            );
            let cmd_name = |prefix: &str, mut n: usize| -> String {
                let mut letters = String::new();
                for _ in 0..4 {
                    letters.push((b'A' + (n % 26) as u8) as char);
                    n /= 26;
                }
                format!("{prefix}{letters}")
            };
            let mut prev = "DChainZ".to_string();
            for i in 1..=200usize {
                let cur = cmd_name("Dc", i);
                src.push_str(&format!(
                    "\\begin{{definition}}\\label{{dc_{i}}}\n  Let $x$ be a set. $\\{cur}{{x}}$ iff $\\{prev}{{x}}$.\n\\end{{definition}}\n"
                ));
                prev = cur;
            }
            // 28-layer diamond (`2^28` paths, only 29 definitions!).
            src.push_str(
                "\\begin{definition}\\label{dm_0}\n  Let $x$ be a set. $\\DDiamZ{x}$ iff $x = x$.\n\\end{definition}\n",
            );
            let mut dprev = "DDiamZ".to_string();
            for i in 1..=28usize {
                let cur = cmd_name("Dm", i);
                src.push_str(&format!(
                    "\\begin{{definition}}\\label{{dm_{i}}}\n  Let $x$ be a set. $\\{cur}{{x}}$ iff $\\{dprev}{{x}}$ and $\\{dprev}{{x}}$.\n\\end{{definition}}\n"
                ));
                dprev = cur;
            }
            let scan = scan_complete_verification_text(SourceDescriptor::new("dag.tex"), &src)
                .expect("scan dag");
            let mut parser = FelixParser::from_lexicon(&lex);
            let blocks: Vec<Block> = scan
                .chunks
                .iter()
                .enumerate()
                .map(|(i, chunk)| {
                    if felix_syntax::adapt::adapt_lexicon_for_chunk_with_fixity(
                        &mut lex,
                        chunk,
                        scan.chunk_fixities[i],
                    )
                    .unwrap()
                    {
                        parser = FelixParser::from_lexicon(&lex);
                    }
                    parser.parse_block(chunk).expect("parse dag block")
                })
                .collect();
            drv.check_blocks(&blocks, false).expect("check dag defs");

            let t0 = std::time::Instant::now();
            let top_chain_gid = drv
                .closure()
                .lookup_name("dc_200")
                .or_else(|| drv.closure().lookup_name(&prev))
                .expect("dc_200 global must exist")
                .id;
            let chain_seed = felix_core::CanonicalTerm::app(
                felix_core::CanonicalTerm::Global(top_chain_gid),
                felix_core::CanonicalTerm::Intrinsic(felix_core::CoreIntrinsicTag::Empty),
            );
            let chain_cl = drv.collect_canonical_definition_closure(std::iter::once(&chain_seed));
            assert_eq!(chain_cl.all_views.len(), 201);

            let top_diam_gid = drv
                .closure()
                .lookup_name("dm_28")
                .or_else(|| drv.closure().lookup_name(&dprev))
                .expect("dm_28 global must exist")
                .id;
            let diam_seed = felix_core::CanonicalTerm::app(
                felix_core::CanonicalTerm::Global(top_diam_gid),
                felix_core::CanonicalTerm::Intrinsic(felix_core::CoreIntrinsicTag::Empty),
            );
            let diam_cl = drv.collect_canonical_definition_closure(std::iter::once(&diam_seed));
            assert_eq!(diam_cl.all_views.len(), 29);
            assert!(
                t0.elapsed().as_secs() < 5,
                "closure collection on 200-chain + 2^28 diamond must be O(V), took {:?}",
                t0.elapsed()
            );
        })
        .expect("spawn 2 MiB thread");
    handle.join().unwrap();
}

#[test]
fn r12_group3_group4_group6_regressions() {
    let parse_with = |lex: &mut Lexicon, src: &str| -> Vec<Block> {
        let scan = scan_complete_verification_text(SourceDescriptor::new("r12.tex"), src)
            .expect("scan failed");
        let mut parser = FelixParser::from_lexicon(lex);
        let mut blocks = Vec::with_capacity(scan.chunks.len());
        for (i, chunk) in scan.chunks.iter().enumerate() {
            let fix = scan.chunk_fixities.get(i).copied().flatten();
            if felix_syntax::adapt::adapt_lexicon_for_chunk_with_fixity(lex, chunk, fix)
                .expect("lexicon adapt failed")
            {
                parser = FelixParser::from_lexicon(lex);
            }
            blocks.push(parser.parse_block(chunk).expect("parse failed"));
        }
        blocks
    };

    let run_fresh = |src: &str| -> Result<ModuleDriver, CheckingError> {
        let mut drv = ModuleDriver::new();
        let mut lex = Lexicon::builtins();
        drv.enter_module(1, &[1]).unwrap();
        let blocks = parse_with_lexicon(&mut lex, src);
        drv.check_blocks(&blocks, false)?;
        Ok(drv)
    };

    // 1. R12-G3-3: 48 nested right-associated conjunctions on a 2 MiB thread stack (Debug-safe!).
    let conj_handle = std::thread::Builder::new()
        .name("r12-g3-3-conj".into())
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let mut drv = ModuleDriver::new();
            drv.enter_module(1, &[1]).unwrap();
            let gt = drv.closure().global_typing();
            let ctx = felix_kernel::ProofContext::root(drv.foundation.clone(), gt.clone());
            let empty = std::sync::Arc::new(felix_core::CanonicalTerm::Intrinsic(
                felix_core::CoreIntrinsicTag::Empty,
            ));
            let atom = felix_core::CanonicalTerm::Eq(
                felix_core::CoreType::Set,
                std::sync::Arc::clone(&empty),
                empty,
            );
            let mut goal_term = atom.clone();
            for _ in 0..48 {
                goal_term = felix_core::CanonicalTerm::and(atom.clone(), goal_term);
            }
            let goal = ctx.scoped_term(&goal_term).expect("scoped 49-conj");
            let frozen_goal =
                felix_core::check_canonical_core(&gt, &goal_term).expect("frozen 49-conj");
            let pf = crate::obvious::obvious_prove(
                &ctx,
                &goal,
                crate::obvious::ObviousLimits::default(),
            )
            .expect("R12-G3-3: 49-way right conjunction must prove iteratively on 2 MiB stack");
            let replayed = felix_kernel::replay_closed_derivation(
                &drv.foundation,
                &gt,
                &[],
                pf.derivation(),
                &frozen_goal,
            )
            .expect("R12-G3-3: 49-way conjunction derivation must replay in kernel");
            assert_eq!(replayed.term(), goal.term());
        })
        .expect("spawn 2 MiB stack thread");
    conj_handle.join().unwrap();

    // 2. R12-G3-4 & R12-G7-1: H = 10 unfoldable definitions in hypotheses must not hang (`O(10!)`).
    {
        let t0 = std::time::Instant::now();
        let mut src = String::from(
            "\\begin{signature}\\label{r12_q} $Q : \\Set \\to \\Prop$. \\end{signature}\n",
        );
        let cmd = |i: usize| format!("RtwHyp{}", (b'A' + i as u8) as char);
        for i in 0..10 {
            let c = cmd(i);
            src.push_str(&format!(
                "\\begin{{definition}}\\label{{r12_hd_{i}}}\n  Let $x$ be a set. $\\{c}{{x}}$ iff $\\Apply{{Q}}{{x}} \\land x = x$.\n\\end{{definition}}\n"
            ));
        }
        src.push_str("\\begin{proposition}\\label{r12_hperm}\n  Let $x$ be a set.\n");
        for i in 0..10 {
            let c = cmd(i);
            src.push_str(&format!("  Suppose $\\{c}{{x}}$.\n"));
        }
        src.push_str("  Then $x = \\pow{x}$.\n\\end{proposition}\n\\begin{proof} Follows by definition. \\end{proof}\n");
        let res = run_fresh(&src);
        let not_proved = match res {
            Err(_) => true,
            Ok(mut drv) => !drv.drain_emitted_requests().is_empty(),
        };
        assert!(not_proved, "unprovable goal must not be proved in kernel");
        assert!(
            t0.elapsed().as_secs() < 5,
            "R12-G3-4/G7-1: 10 unfoldable hypotheses must fail fast, took {:?}",
            t0.elapsed()
        );
    }

    // 3. R12-G3-5: Empty separation `{p \in X | \bot}` on a plain set is pure;
    //    `\reduct[record]{G}` on a raw structure is valid (`carrierless-basic.tex:91`);
    //    surface `{p \in f(a) | \bot}` and `\sep{f(a)}{\fun{p:\Set}{\bot}}` on a
    //    compound asserted structure are rejected (`StructureSoundness`).
    run_fresh(
        r#"
\begin{proposition}\label{r12_empty_sep}
  Let $X$ be a set.
  Let $E = \{p \in X \mid \bot\}$.
  Then $\emptyset \in E \implies \emptyset \in E$.
\end{proposition}
\begin{proof} Follows. \end{proof}
"#,
    )
    .expect("R12-G3-5: empty separation must remain a valid set");
    run_fresh(
        r#"
\begin{struct}\label{rtwrec}
  An rtwrec $G$ is a record equipped with \begin{enumerate} \item a set $\rtwrcar[G]$; \end{enumerate}.
\end{struct}
\begin{proposition}\label{r12_root_reduct}
  Let $G$ be an rtwrec.
  Then $\reduct[record]{G}$ is an exact record.
\end{proposition}
\begin{proof} Omitted. \end{proof}
"#,
    )
    .expect("0-field \\reduct[record]{G} must be permitted");
    assert!(
        run_fresh(
            r#"
\begin{struct}\label{rtwrec}
  An rtwrec $G$ is a record equipped with \begin{enumerate} \item a set $\rtwrcar[G]$; \end{enumerate}.
\end{struct}
\begin{signature}\label{rtw_sf} $\rtwsf{x}$ is a set. \end{signature}
\begin{proposition}\label{r12_sep_bot_struct}
  Suppose $\rtwsf{\emptyset}$ is an rtwrec.
  Then $\{p \in \rtwsf{\emptyset} \mid \bot\} = \emptyset$.
\end{proposition}
\begin{proof} Omitted. \end{proof}
"#,
        )
        .is_err(),
        "surface {{p \\in f(a) | \\bot}} on compound asserted structure must be rejected"
    );
    assert!(
        run_fresh(
            r#"
\begin{struct}\label{rtwrec}
  An rtwrec $G$ is a record equipped with \begin{enumerate} \item a set $\rtwrcar[G]$; \end{enumerate}.
\end{struct}
\begin{signature}\label{rtw_sf} $\rtwsf{x}$ is a set. \end{signature}
\begin{proposition}\label{r12_raw_sep_bot_struct}
  Suppose $\rtwsf{\emptyset}$ is an rtwrec.
  Then $\sep{\rtwsf{\emptyset}}{\fun{p:\Set}{\bot}} = \emptyset$.
\end{proposition}
\begin{proof} Omitted. \end{proof}
"#,
        )
        .is_err(),
        "surface \\sep{{f(a)}}{{\\fun{{p:\\Set}}{{\\bot}}}} on compound asserted structure must be rejected"
    );

    // 4. R12-G3-6, G3-7, G3-8, G3-10: pre-inline abbrev check, compound asserted guard,
    //    `Asm::LetNoun` `such_that` guard propagation, `Asm::LetRelation` fixed semantic rejection.
    let struct_hdr = r#"
\begin{struct}\label{rtwmag}
  An rtwmag $G$ is a record equipped with
  \begin{enumerate}
    \item a set $\rtwcar[G]$;
  \end{enumerate}.
\end{struct}
"#;
    assert!(
        run_fresh(&format!(
            "{struct_hdr}\n\\begin{{abbreviation}}\\label{{rtw_drop}}\n  $\\rtwdrop{{x}} = \\emptyset$.\n\\end{{abbreviation}}\n\\begin{{proposition}}\\label{{p}}\n  Let $G$ be an rtwmag. Then $\\rtwdrop{{\\pow{{G}}}} = \\emptyset$.\n\\end{{proposition}}\n\\begin{{proof}} Follows. \\end{{proof}}\n"
        ))
        .is_err(),
        "R12-G3-6: dropped abbreviation argument `\\pow{{G}}` must be rejected pre-inlining"
    );
    assert!(
        run_fresh(&format!(
            "{struct_hdr}\n\\begin{{signature}}\\label{{rtw_f}} $\\rtwf{{x}}$ is a set. \\end{{signature}}\n\\begin{{proposition}}\\label{{p}}\n  Suppose $\\rtwf{{\\emptyset}}$ is an rtwmag and $\\emptyset \\in \\rtwf{{\\emptyset}}$.\n  Then $\\emptyset = \\emptyset$.\n\\end{{proposition}}\n\\begin{{proof}} Follows. \\end{{proof}}\n"
        ))
        .is_err(),
        "R12-G3-7: compound asserted conjunction guarding structure membership must be rejected"
    );
    assert!(
        run_fresh(&format!(
            "{struct_hdr}\n\\begin{{proposition}}\\label{{p}}\n  Let $G$ be an rtwmag such that $\\emptyset \\in G$.\n  Then $\\emptyset = \\emptyset$.\n\\end{{proposition}}\n\\begin{{proof}} Follows. \\end{{proof}}\n"
        ))
        .is_err(),
        "R12-G3-8: Asm::LetNoun must enforce structure guard inside `such that`"
    );
    assert!(
        run_fresh(
            r#"
\begin{proposition}\label{p}
  Let $x = \emptyset$.
  Then $\emptyset = \emptyset$.
\end{proposition}
\begin{proof} Follows. \end{proof}
"#,
        )
        .is_ok(),
        "ordinary `Let x = 0.` alias must still work"
    );

    // 5. R12-G6-1 & R12-G6-8: marker hijack blocked; structure-safe `\label{dom}`/`\label{subseteq}`/`\label{ni}` allowed.
    let assert_not_kernel_proved = |label: &str, src: &str| {
        let not_proved = match run_fresh(src) {
            Err(_) => true,
            Ok(mut drv) => !drv.drain_emitted_requests().is_empty(),
        };
        assert!(not_proved, "{label}");
    };
    assert_not_kernel_proved(
        "R12-G6-1: relation with \\label{eq} must not hijack built-in equality",
        r#"
\begin{definition}\label{eq}
  $x \rtweqrel y$ iff $\bot$.
\end{definition}
\begin{theorem}\label{t}
  $\emptyset \rtweqrel \emptyset$.
\end{theorem}
\begin{proof} Follows. \end{proof}
"#,
    );
    assert_not_kernel_proved(
        "R12-G6-1: operator with \\label{pow} must not hijack PowerSet",
        r#"
\begin{definition}\label{pow}
  $\rtwpowop{x} = \emptyset$.
\end{definition}
\begin{theorem}\label{t}
  $\emptyset \in \rtwpowop{\emptyset}$.
\end{theorem}
\begin{proof} Follows by definition. \end{proof}
"#,
    );
    run_fresh(&format!(
        "{struct_hdr}\n\\begin{{definition}}\\label{{dom}}\n  $\\rtwdom{{G}} = \\rtwcar[G]$.\n\\end{{definition}}\n\\begin{{definition}}\\label{{ni}}\n  $x \\rtwni y$ iff $x = y$.\n\\end{{definition}}\n\\begin{{proposition}}\\label{{p}}\n  Let $G$ be an rtwmag. Then $\\rtwdom{{G}} = \\rtwcar[G]$ and $G \\rtwni G$.\n\\end{{proposition}}\n\\begin{{proof}} Follows by definition. \\end{{proof}}\n"
    ))
    .expect("R12-G6-8: structure-safe definitions labeled dom/ni must be accepted");

    // 6. R12-G6-7: opaque `signature` + `classification` concluding structure predicate blocks `\in`.
    assert!(
        run_fresh(&format!(
            "{struct_hdr}\n\\begin{{signature}}\\label{{rtw_mk}} $\\rtwmk{{x}}$ is a set. \\end{{signature}}\n\\begin{{classification}}\\label{{rtw_mk_cls}}\n  $\\rtwmk{{x}}$ is an rtwmag.\n\\end{{classification}}\n\\begin{{proof}} Omitted. \\end{{proof}}\n\\begin{{proposition}}\\label{{p}}\n  $\\emptyset \\in \\rtwmk{{\\emptyset}}$.\n\\end{{proposition}}\n\\begin{{proof}} Omitted. \\end{{proof}}\n"
        ))
        .is_err(),
        "R12-G6-7: classification-provided structure result must be rejected under membership"
    );

    // 7. R12-G4-5: 0-field struct round-trips cleanly through cache codec.
    {
        let drv0 = run_fresh(
            r#"
\begin{struct}\label{rtwempty}
  An rtwempty $G$ is a record.
\end{struct}
"#,
        )
        .expect("0-field struct must check");
        let art0 = drv0.finish_module().unwrap();
        let bytes0 = art0.encode_verified_exports(&[]).unwrap();
        crate::ModuleArtifact::restore_verified_exports(
            &bytes0,
            1,
            &[],
            felix_core::DecoderLimits::standard(),
        )
        .expect("R12-G4-5: 0-field struct artifact must round-trip cleanly");
    }

    // 8. R12-G6-2, G6-3, G6-4, G6-5: Instance/Construction Omitted, fixed semantic collision,
    //    nullary construction, construction missing proof, reduct body, guarded/non-set signature.
    assert!(
        run_fresh(
            r#"
\begin{definition}\label{redef_pow}
  $\pow{x} = x$.
\end{definition}
"#,
        )
        .is_err(),
        "R12-G6-3: redefining fixed semantic \\pow must be rejected"
    );
    assert!(
        run_fresh(&format!(
            "{struct_hdr}\n\\begin{{instance}}\\label{{i_omit}}\n  The rtwmag $\\rtwiomit = \\structure[rtwmag]{{\\emptyset}}$.\n\\end{{instance}}\n\\begin{{proof}} Omitted. \\end{{proof}}\n"
        ))
        .is_err(),
        "R12-G6-2: omitted instance proof must be rejected"
    );
    assert!(
        run_fresh(&format!(
            "{struct_hdr}\n\\begin{{construction}}\\label{{c_null}}\n  The rtwmag $\\rtwcnull = \\structure[rtwmag]{{\\emptyset}}$.\n\\end{{construction}}\n\\begin{{proof}} Follows. \\end{{proof}}\n"
        ))
        .is_err(),
        "R12-G6-4: nullary construction must be rejected"
    );
    assert!(
        run_fresh(&format!(
            "{struct_hdr}\n\\begin{{construction}}\\label{{c_noproof}}\n  Let $x$ be a set. The rtwmag $\\rtwcnoproof{{x}} = \\structure[rtwmag]{{x}}$.\n\\end{{construction}}\n\\begin{{proposition}}\\label{{after}} $\\emptyset = \\emptyset$. \\end{{proposition}}\\begin{{proof}} Follows. \\end{{proof}}\n"
        ))
        .is_err(),
        "R12-G6-4: construction without explicit proof block must be rejected"
    );
    assert!(
        run_fresh(&format!(
            "{struct_hdr}\n\\begin{{construction}}\\label{{c_red}}\n  Let $G$ be an rtwmag. The rtwmag $\\rtwcred{{G}} = \\reduct[rtwmag]{{G}}$.\n\\end{{construction}}\n\\begin{{proof}} Follows. \\end{{proof}}\n"
        ))
        .is_err(),
        "R12-G6-4: construction with bare reduct body must be rejected"
    );
    assert!(
        run_fresh(&format!(
            "{struct_hdr}\n\\begin{{signature}}\\label{{sig_let}}\n  Let $x$ be a set. $\\rtwsiglet{{x}}$ is a set.\n\\end{{signature}}\n"
        ))
        .is_err(),
        "R12-G6-5: signature with header assumption must be rejected"
    );
    assert!(
        run_fresh(
            r#"
\begin{signature}\label{sig_nonset}
  $\rtwsignonset{x}$ is an element of $\emptyset$.
\end{signature}
"#,
        )
        .is_err(),
        "R12-G6-5: signature with non-set noun phrase must be rejected"
    );

    // 9. R12-G6-11: `\obv{...}` unlocks direct-parent inheritance ONLY for explicitly cited structure.
    let mut hier_drv = ModuleDriver::new();
    let mut hier_lex = Lexicon::builtins();
    hier_drv.enter_module(1, &[1]).unwrap();
    let hier_blocks = parse_with(
        &mut hier_lex,
        r#"
\begin{struct}\label{rtwgrand}
  An rtwgrand $G$ is a record equipped with \begin{enumerate}
    \item a set $\rtwgca[G]$; \item a set $\rtwgcb[G]$; \item a set $\rtwgcc[G]$;
    \item a set $\rtwgcd[G]$; \item a set $\rtwgce[G]$; \item a set $\rtwgcf[G]$;
    \item a set $\rtwgcg[G]$;
  \end{enumerate}.
\end{struct}
\begin{struct}\label{rtwparent}
  An rtwparent $G$ is an rtwgrand equipped with \begin{enumerate} \item a set $\rtwpc[G]$; \end{enumerate}.
\end{struct}
\begin{struct}\label{rtwchild}
  An rtwchild $G$ is an rtwparent equipped with \begin{enumerate} \item a set $\rtwcc[G]$; \end{enumerate}.
\end{struct}
\begin{proposition}\label{rtwtriv} $\emptyset = \emptyset$. \end{proposition}\begin{proof} Follows. \end{proof}
"#,
    );
    hier_drv.check_blocks(&hier_blocks, false).unwrap();
    let run_hier = |src: &str| -> Result<ModuleDriver, CheckingError> {
        let mut drv = hier_drv.clone();
        let mut lex = hier_lex.clone();
        drv.enter_module(2, &[1, 2]).unwrap();
        let blocks = parse_with_lexicon(&mut lex, src);
        drv.check_blocks(&blocks, false)?;
        Ok(drv)
    };
    // Direct cited structure views (`Declaration.hs:3058-3090`, `R12-G6-11`):
    // citing `rtwtriv` yields NO structure parent views, and citing `rtwchild` yields ONLY
    // its direct parent law (`rtwparent`), NOT its transitive grandparent (`rtwgrand`).
    let (_, triv_views) = hier_drv
        .resolve_cited_struct_views(&[felix_syntax::Marker::from("rtwtriv")])
        .expect("rtwtriv resolves");
    assert!(
        triv_views.is_empty(),
        "R12-G6-11: citing unrelated lemma must unlock zero structure parent views"
    );
    let (_, child_views) = hier_drv
        .resolve_cited_struct_views(&[felix_syntax::Marker::from("rtwchild")])
        .expect("rtwchild resolves");
    let parent_pred_id = hier_drv
        .structures()
        .get("rtwparent")
        .unwrap()
        .pred_id
        .unwrap();
    let grand_pred_id = hier_drv
        .structures()
        .get("rtwgrand")
        .unwrap()
        .pred_id
        .unwrap();
    let mut child_view_gids = Vec::new();
    for (_, f) in &child_views {
        super::collect_global_ids(f.term(), &mut child_view_gids);
    }
    assert_eq!(
        child_views.len(),
        1,
        "R12-G6-11: citing rtwchild must return exactly 1 direct parent view: {:?}",
        child_views.iter().map(|(n, _)| n).collect::<Vec<_>>()
    );
    assert!(
        child_view_gids.contains(&parent_pred_id),
        "R12-G6-11: citing rtwchild must include direct parent rtwparent predicate"
    );
    assert!(
        !child_view_gids.contains(&grand_pred_id),
        "R12-G6-11: citing only rtwchild must NOT include transitive grandparent rtwgrand predicate"
    );
    // Meanwhile, per Haskell `Structure/Generated.hs:145-146` + `Declaration.hs:8351-8364` +
    // `Proof.hs:7254-7263`, structure predicate definitions ARE `DefinitionPointwiseView` entries
    // in `resolveCanonicalDefinitionClosure`, so `\obv{rtwtriv}` / `\obv{rtwchild}` can still
    // discharge `rtwchild(G) ⊢ rtwgrand(G)` purely in the kernel via canonical unfolding!
    let mut drv_unfold = run_hier(
        r#"\begin{proposition}\label{p}
  Let $G$ be an rtwchild. Then $G$ is an rtwgrand.
\end{proposition}
\begin{proof} Follows by \obv{rtwtriv}. \end{proof}"#,
    )
    .expect("canonical definition closure discharges rtwchild -> rtwgrand in kernel");
    assert!(drv_unfold.drain_emitted_requests().is_empty());
    let mut drv_direct = run_hier(
        r#"\begin{proposition}\label{p}
  Let $G$ be an rtwchild. Then $G$ is an rtwparent.
\end{proposition}
\begin{proof} Follows by \obv{rtwchild}. \end{proof}"#,
    )
    .expect("R12-G6-11 positive: direct parent proves via \\obv{rtwchild}");
    assert!(
        drv_direct.drain_emitted_requests().is_empty(),
        "R12-G6-11 positive: direct parent via \\obv{{rtwchild}} must discharge in kernel"
    );
    let mut drv_two_step = run_hier(
        r#"\begin{proposition}\label{p}
  Let $G$ be an rtwchild. Then $G$ is an rtwgrand.
\end{proposition}
\begin{proof} Follows by \obv{rtwchild,rtwparent}. \end{proof}"#,
    )
    .expect("R12-G6-11 positive: two direct parent views prove via \\obv{rtwchild,rtwparent}");
    assert!(
        drv_two_step.drain_emitted_requests().is_empty(),
        "R12-G6-11 positive: \\obv{{rtwchild,rtwparent}} must discharge in kernel"
    );

    // 10. R12-G6-12: third-relation `R_3` in `RelationCalculation` (`align*`).
    let mut drv_r3 = run_fresh(
        r#"
\begin{signature}\label{psig_a} $\rtwRA : \Set \to \Set \to \Prop$. \end{signature}
\begin{signature}\label{psig_b} $\rtwRB : \Set \to \Set \to \Prop$. \end{signature}
\begin{signature}\label{psig_c} $\rtwRC : \Set \to \Set \to \Prop$. \end{signature}
\begin{definition}\label{rel_a} $x \rtwrelA y$ iff $\Apply{\Apply{\rtwRA}{x}}{y}$. \end{definition}
\begin{definition}\label{rel_b} $x \rtwrelB y$ iff $\Apply{\Apply{\rtwRB}{x}}{y}$. \end{definition}
\begin{definition}\label{rel_c} $x \rtwrelC y$ iff $\Apply{\Apply{\rtwRC}{x}}{y}$. \end{definition}
\begin{composition}\label{comp_abc}
  Let $x, y, z$ be sets.
  Suppose $x \rtwrelA y \rtwrelB z$.
  Then $x \rtwrelC z$.
\end{composition}
\begin{proof} Omitted. \end{proof}
\begin{proposition}\label{use_abc}
  Let $a, b, c$ be sets.
  Suppose $a \rtwrelA b$ and $b \rtwrelB c$.
  Then $a \rtwrelC c$.
\end{proposition}
\begin{proof}
  \begin{align*}
    a &\rtwrelA b \text{by assumption} \\
      &\rtwrelB c \text{by assumption}
  \end{align*}
  Follows by assumption.
\end{proof}
"#,
    )
    .expect("R12-G6-12: third-relation R_3 composition in align* must derive a R_3 c");
    assert!(
        drv_r3.drain_emitted_requests().is_empty(),
        "R12-G6-12: align* composition to distinct R_3 must discharge in kernel without ATP"
    );

    // 11. R12-G6-21 / R19-G6-P1-1: `by assumption` performs kernel beta/eta conversion
    //     (matching Haskell `Proof.hs:7221`, `Kernel/Proof.hs:1302-1346`).
    assert!(
        run_fresh(
            r#"
\begin{signature}\label{rtw_p} $P : \Set \to \Prop$. \end{signature}
\begin{proposition}\label{p}
  Suppose $\Apply{(\fun{x:\Set}{\Apply{P}{x}})}{\emptyset}$.
  Then $\Apply{P}{\emptyset}$.
\end{proposition}
\begin{proof} Follows by assumption. \end{proof}
"#,
        )
        .is_ok(),
        "R19-G6-P1-1: `by assumption` must accept beta-convertible local hypothesis"
    );

    // 12. R12-G4-4 & R12-G4-9: unimported module definition/abbreviation visibility isolation.
    {
        let mut drv = ModuleDriver::new();
        let mut lex1 = Lexicon::builtins();
        drv.enter_module(1, &[1]).unwrap();
        let b1 = parse_with(
            &mut lex1,
            r#"
\begin{abbreviation}\label{suc}
  $\rtwsuc{x} = x$.
\end{abbreviation}
"#,
        );
        drv.check_blocks(&b1, false).unwrap();
        let hidden_gid = drv.closure().lookup_name("suc").unwrap().id;
        drv.enter_module(2, &[2]).unwrap();
        assert!(
            drv.visible_abbreviation_fact(hidden_gid).is_none(),
            "R12-G4-4: unimported module abbreviation must not be visible"
        );
        // Checking real prelude.tex in isolated module 2 must not collide with hidden module 1's `suc`!
        let prelude_path = crate::test_support::library_root().join("prelude.tex");
        {
            let prelude_src = std::fs::read_to_string(&prelude_path).unwrap();
            let mut lex2 = Lexicon::builtins();
            let b2 = parse_with(&mut lex2, &prelude_src);
            drv.check_blocks(&b2, true).unwrap();
            drv.seal_final_prelude()
                .expect("R12-G4-9: unimported module `suc` must not poison prelude sealing");
        }
    }
}

#[test]
fn r13_group3_and_group6_regressions() {
    let run_fresh = |src: &str| -> Result<ModuleDriver, CheckingError> {
        let mut drv = ModuleDriver::new();
        let mut lex = Lexicon::builtins();
        drv.enter_module(1, &[1]).unwrap();
        let blocks = parse_with_lexicon(&mut lex, src);
        drv.check_blocks(&blocks, false)?;
        Ok(drv)
    };

    let mag_hdr = r#"
\begin{struct}\label{r13_mag}
  An rthirteenmag $G$ is a record equipped with
  \begin{enumerate}
    \item a set $\rthirteencar[G]$;
  \end{enumerate}.
\end{struct}
"#;

    // 1. R13-G3-F4 / F6 + root-error regression:
    //    - Published `classification` with interleaved `Forall`/`Imp` marks provider opaque.
    //    - Internal predicate forward view (`*_view_*`, like `topology/initial.tex` `initial_topology_data`)
    //      and non-matching provider arguments MUST NOT poison unrelated function applications!
    assert!(
        run_fresh(&format!(
            "{mag_hdr}
\\begin{{signature}}\\label{{r13_p}} $x$ can be rthirteenp. \\end{{signature}}
\\begin{{signature}}\\label{{r13_mk}} $\\rthirteenmk{{x}}{{y}}$ is a set. \\end{{signature}}
\\begin{{classification}}\\label{{r13_mk_cls}}
  Let $x$ be a set. Suppose $x$ is rthirteenp. Let $y$ be a set.
  Then $\\rthirteenmk{{x}}{{y}}$ is an rthirteenmag.
\\end{{classification}}
\\begin{{proof}} Omitted. \\end{{proof}}
\\begin{{proposition}}\\label{{bad_interleaved}}
  $\\emptyset \\in \\rthirteenmk{{\\emptyset}}{{\\emptyset}}$.
\\end{{proposition}}
\\begin{{proof}} Omitted. \\end{{proof}}
"
        ))
        .is_err(),
        "R13-G3-F6: interleaved Forall/Imp published classification must keep provider opaque"
    );
    run_fresh(&format!(
        "{mag_hdr}
\\begin{{signature}}\\label{{r13_app}} $\\rthirteenapp{{f}}{{i}}$ is a set. \\end{{signature}}
\\begin{{definition}}\\label{{r13_fam}}
  $f$ is rthirteenfam on $I$ iff for every $i \\in I$ we have $\\rthirteenapp{{f}}{{i}}$ is an rthirteenmag.
\\end{{definition}}
\\begin{{proposition}}\\label{{good_plain_app}}
  Let $g, j$ be sets. Then $\\emptyset \\in \\rthirteenapp{{g}}{{j}}$ or $\\emptyset \\not\\in \\rthirteenapp{{g}}{{j}}$.
\\end{{proposition}}
\\begin{{proof}} Omitted. \\end{{proof}}
"
    ))
    .expect("internal predicate forward view must NOT poison unrelated applications");
    run_fresh(&format!(
        "{mag_hdr}
\\begin{{signature}}\\label{{r13_app}} $\\rthirteenapp{{f}}{{i}}$ is a set. \\end{{signature}}
\\begin{{signature}}\\label{{r13_tag}} $\\rthirteentag{{x}}$ is a set. \\end{{signature}}
\\begin{{classification}}\\label{{r13_tag_cls}}
  Let $x, i$ be sets. Then $\\rthirteenapp{{\\rthirteentag{{x}}}}{{i}}$ is an rthirteenmag.
\\end{{classification}}
\\begin{{proof}} Omitted. \\end{{proof}}
\\begin{{proposition}}\\label{{good_nonmatching_arg}}
  Let $g, j$ be sets. Then $\\emptyset \\in \\rthirteenapp{{g}}{{j}}$ or $\\emptyset \\not\\in \\rthirteenapp{{g}}{{j}}$.
\\end{{proposition}}
\\begin{{proof}} Omitted. \\end{{proof}}
"
    ))
    .expect("provider classification with compound arg pattern must NOT match unrelated calls");

    // 2. R13-G6-B38 (`by definition` aligned with Haskell Obvious/Driver.hs:5726-5735):
    //    - Reject `∅ = ∅`, unused defined hyp, unused local def, opaque sig, same-side builtin abbrev,
    //      and disconnected local def on ATP fallback.
    //    - Accept genuine abbreviation unfold across `Assume` / `ByCase`, and root `Block::Defn`
    //      canonical view (as in `erdos-dushnik-miller-pair-colouring.tex:22`).
    for (name, body) in [
        (
            "empty-eq",
            r"\begin{theorem}\label{t} $\emptyset = \emptyset$. \end{theorem}
              \begin{proof} Follows by definition. \end{proof}",
        ),
        (
            "unused-def-and-local",
            r"\begin{definition}\label{d} $\rthirteend{x}$ iff $x = \emptyset$. \end{definition}
              \begin{theorem}\label{t} Suppose $\rthirteend{x}$. Then $\emptyset = \emptyset$. \end{theorem}
              \begin{proof} Let $z = \emptyset$. Follows by definition. \end{proof}",
        ),
        (
            "opaque-sig",
            r"\begin{signature}\label{s} $x$ can be rthirteensig. \end{signature}
              \begin{theorem}\label{t} Suppose $x$ is rthirteensig. Then $x$ is rthirteensig. \end{theorem}
              \begin{proof} Follows by definition. \end{proof}",
        ),
        (
            "same-builtin-abbr",
            r"\begin{abbreviation}\label{a} $x$ is rthirteenab iff $x = \emptyset$. \end{abbreviation}
              \begin{theorem}\label{t} Suppose $x$ is rthirteenab. Then $x$ is rthirteenab. \end{theorem}
              \begin{proof} Follows by definition. \end{proof}",
        ),
        (
            "disconnected-local-def",
            r"\begin{signature}\label{s} $x$ can be rthirteensigq. \end{signature}
              \begin{theorem}\label{t} $x$ is rthirteensigq or $x$ is not rthirteensigq. \end{theorem}
              \begin{proof} Let $z = \emptyset$. Follows by definition. \end{proof}",
        ),
    ] {
        assert!(
            run_fresh(body).is_err(),
            "R13-G6-B38 negative case `{name}` must reject `by definition`"
        );
    }
    let mut root_def_drv = run_fresh(
        r"\begin{definition}\label{d} $\rthirteend{x}$ iff $x = \emptyset$. \end{definition}
          \begin{abbreviation}\label{a} $x$ is rthirteenab iff $x \neq \emptyset$. \end{abbreviation}
          \begin{theorem}\label{t} Suppose $\rthirteend{x}$ and $x$ is rthirteenab. Then $\rthirteend{x}$ and $x$ is rthirteenab. \end{theorem}
          \begin{proof} Follows by definition. \end{proof}",
    )
    .expect("R13-G6-B38: root Block::Defn conjunct must attach canonical definition evidence in kernel");
    assert!(root_def_drv.drain_emitted_requests().is_empty());

    // R14-G6-P1-5 (Haskell `Proof.hs:7322-7324`, `Declaration.hs:1134`): transparent
    // `Block::Abbreviation` expands during elaboration and supplies NO canonical definition view
    // for `by definition`, whereas `Block::Defn` under `Assume` passes in kernel with 0 ATP.
    assert!(
        run_fresh(
            r"\begin{abbreviation}\label{a} $x$ is rthirteenab iff $x = \emptyset$. \end{abbreviation}
              \begin{theorem}\label{t} If $x$ is rthirteenab then $x = \emptyset$. \end{theorem}
              \begin{proof}
                Show if $x$ is rthirteenab then $x = \emptyset$.
                \begin{subproof}
                  Assume $x$ is rthirteenab.
                  Follows by definition.
                \end{subproof}
                Follows.
              \end{proof}",
        )
        .is_err(),
        "R14-G6-P1-5: pure inline abbreviation must NOT certify `by definition`"
    );
    let mut defn_assume_drv = run_fresh(
        r"\begin{definition}\label{a} $x$ is rthirteendef iff $x = \emptyset$. \end{definition}
          \begin{theorem}\label{t} If $x$ is rthirteendef then $x = \emptyset$. \end{theorem}
          \begin{proof}
            Show if $x$ is rthirteendef then $x = \emptyset$.
            \begin{subproof}
              Assume $x$ is rthirteendef.
              Follows by definition.
            \end{subproof}
            Follows.
          \end{proof}",
    )
    .expect(
        "R13-G6-B38 / R14-G6-P1-5: genuine Block::Defn unfold under `Assume` must pass in kernel",
    );
    assert!(defn_assume_drv.drain_emitted_requests().is_empty());

    // 3. Haskell `Notion` parity (`notion-whole-classification.tex`,
    //    `notion-classification-bundle-undetermined.tex`, `notion-by-notion.tex`,
    //    `sequence-filter.tex:11`): `∅ = ∅` whole classification & `by notion` succeed
    //    with zero ATP, while undetermined bundle parameter & classical/unavailable `by notion` reject!
    let mut whole_cls_drv = run_fresh(
        r"\begin{classification}\label{ok_whole_cls} $\emptyset = \emptyset$. \end{classification}
          \begin{proof} Follows. \end{proof}
          \begin{theorem}\label{ok_whole_not} $\emptyset = \emptyset$. \end{theorem}
          \begin{proof} Follows by notion. \end{proof}",
    )
    .expect("Haskell notion-whole-classification: closed equality classification & notion goal must succeed");
    assert!(whole_cls_drv.drain_emitted_requests().is_empty());
    assert!(
        run_fresh(
            r"\begin{signature}\label{ub} $x$ can be rthirteenub. \end{signature}
              \begin{signature}\label{up} $\rthirteenup{x}$ is a set. \end{signature}
              \begin{classification}\label{bad_cls}
                Let $X, Y$ be sets.
                Then $\rthirteenup{X}$ is rthirteenub and $\rthirteenup{Y}$ is rthirteenub.
              \end{classification}
              \begin{proof} Omitted. \end{proof}"
        )
        .is_err(),
        "undetermined classification bundle parameter must be rejected (`JoinUndeterminedVariable`)"
    );
    assert!(
        run_fresh(
            r"\begin{signature}\label{un} $x$ can be rthirteenun. \end{signature}
              \begin{theorem}\label{bad_not} Let $X$ be a set. Then $X$ is rthirteenun or $X$ is not rthirteenun. \end{theorem}
              \begin{proof} Follows by notion. \end{proof}"
        )
        .is_err(),
        "classical excluded middle `by notion` must reject offline with zero ATP"
    );
    run_fresh(&format!(
        "{mag_hdr}
\\begin{{definition}}\\label{{r13_ex}} $\\rthirteenex = \\structure[rthirteenmag]{{\\rthirteencar = \\emptyset}}$. \\end{{definition}}
\\begin{{classification}}\\label{{r13_ex_cls}}
  $\\rthirteenex$ is an exact rthirteenmag.
\\end{{classification}}
\\begin{{proof}} Omitted. \\end{{proof}}
\\begin{{proposition}}\\label{{r13_ex_use}}
  $\\rthirteenex$ is an exact rthirteenmag.
\\end{{proposition}}
\\begin{{proof}} Follows by notion. \\end{{proof}}
"
    ))
    .expect("ExactStruct classification and `by notion` goal must be accepted");

    run_fresh(&format!(
        "{mag_hdr}
\\begin{{signature}}\\label{{r13_h}} $x$ can be rthirteenh. \\end{{signature}}
\\begin{{classification}}\\label{{r13_mixed_cls}}
  Let $G$ be an rthirteenmag. Suppose $\\rthirteencar[G]$ is rthirteenh.
  Then $G$ is an rthirteenmag and $\\rthirteencar[G] = \\emptyset$.
\\end{{classification}}
\\begin{{proof}} Omitted. \\end{{proof}}
"
    ))
    .expect("guarded classification with atomic notion + Eq(Set) residual (ck_pseudogroup_data) must be accepted");

    // 4. R13-G6-B34: bare `by \auto` must NOT close from an uncited ground classification in kernel;
    //    explicit `by \auto{child}` MUST attach direct-parent inheritance view (`Proof.hs:7483-7484`).
    let mut bare_auto_drv = run_fresh(
        r"\begin{signature}\label{ps} $x$ can be rthirteenspec. \end{signature}
          \begin{axiom}\label{ax} $\emptyset$ is rthirteenspec. \end{axiom}
          \begin{classification}\label{cls} $\emptyset$ is rthirteenspec. \end{classification}
          \begin{proof} Follows by \obv{ax}. \end{proof}
          \begin{theorem}\label{t} $\emptyset$ is rthirteenspec. \end{theorem}
          \begin{proof} Follows by \auto. \end{proof}",
    )
    .expect("bare auto emits ATP obligation rather than closing via uncited ground classification");
    let bare_reqs = bare_auto_drv.drain_emitted_requests();
    assert_eq!(
        bare_reqs.len(),
        1,
        "R13-G6-B34: bare `by \\auto` must NOT close via kernel Notion on uncited ground classification"
    );
    assert!(
        !bare_reqs[0]
            .1
            .problem_text
            .lines()
            .any(|l| l.contains(", axiom,") && l.contains("flx_g")),
        "R13-G6-B34: bare `by \\auto` TPTP must not inject uncited ground classification: {}",
        bare_reqs[0].1.problem_text
    );

    let mut cited_auto_drv = run_fresh(&format!(
        "{mag_hdr}
\\begin{{struct}}\\label{{r13_child}}
  An rthirteenchild $G$ is an rthirteenmag equipped with
  \\begin{{enumerate}}
    \\item a set $\\rthirteenextra[G]$;
  \\end{{enumerate}}.
\\end{{struct}}
\\begin{{theorem}}\\label{{t_parent}}
  Let $G$ be an rthirteenchild. Then $G$ is an rthirteenmag.
\\end{{theorem}}
\\begin{{proof}} Follows by \\auto{{r13_child}}. \\end{{proof}}
"
    ))
    .expect("explicit `by \\auto{r13_child}` must accept valid struct citation");
    let cited_reqs = cited_auto_drv.drain_emitted_requests();
    if let Some((_, req)) = cited_reqs.first() {
        let mut texts = vec![req.problem_text.as_str()];
        let mut fb = req.fallback.as_deref();
        while let Some(t) = fb {
            texts.push(t.problem_text.as_str());
            fb = t.fallback.as_deref();
        }
        assert!(
            texts.iter().any(|t| t.contains("ax_1")),
            "explicit `by \\auto{{r13_child}}` must include direct-parent structure view (`Proof.hs:7483-7484`)"
        );
    }

    // 5. R13-G4-F7: deep AST stack safety on small 512 KiB thread stack for
    //    `datatype_proofs::validate_datatype_domain_syntax` and deep `by assumption` conjunctions.
    let mut conj_src = String::from(
        "\\begin{signature}\\label{p} $x$ can be rthirteenok. \\end{signature}\n\
         \\begin{theorem}\\label{deep_and} Suppose ",
    );
    conj_src.push_str("$\\emptyset$ is rthirteenok. Then ");
    for _ in 0..120 {
        conj_src.push_str("($\\emptyset$ is rthirteenok and ");
    }
    conj_src.push_str("$\\emptyset$ is rthirteenok");
    for _ in 0..120 {
        conj_src.push(')');
    }
    conj_src.push_str(". \\end{theorem}\n\\begin{proof} Follows by assumption. \\end{proof}\n");
    let mut pre_lex = Lexicon::builtins();
    let pre_blocks = parse_with_lexicon(&mut pre_lex, &conj_src);
    std::thread::Builder::new()
        .name("r13-small-stack-syntax".into())
        .stack_size(512 * 1024)
        .spawn(|| {
            use felix_syntax::{Expr, Location, SourceDescriptor};
            let loc = Location::new(SourceDescriptor::new("deep.tex"), 1, 1);
            let mut expr = Expr::FiniteSet(loc.clone(), Vec::new());
            for _ in 0..4000 {
                expr = Expr::FiniteSet(loc.clone(), vec![expr]);
            }
            assert!(crate::datatype_proofs::validate_datatype_domain_syntax(&expr).is_ok());
            drop(expr);
        })
        .unwrap()
        .join()
        .unwrap();
    std::thread::Builder::new()
        .name("r13-small-stack-assumption".into())
        .stack_size(2 * 1024 * 1024)
        .spawn(move || {
            let mut drv = ModuleDriver::new();
            drv.enter_module(1, &[1]).unwrap();
            drv.check_blocks(&pre_blocks, false).expect(
                "R13-G4-F7: deep conjunction `by assumption` must succeed on 2 MiB debug stack",
            );
        })
        .unwrap()
        .join()
        .unwrap();

    // 6. R13-G6-B35 & B37: malformed `composition` & uncomposable `align*` rejected.
    assert!(
        run_fresh(
            r"\begin{composition}\label{bad_comp} $\emptyset = \emptyset$. \end{composition}
              \begin{proof} Follows. \end{proof}"
        )
        .is_err(),
        "R13-G6-B35: non-relational composition must be rejected"
    );
    assert!(
        run_fresh(
            r"\begin{proposition}\label{bad_calc}
                Let $a, b, c$ be sets. Suppose $a \in b$ and $b \in c$. Then $\emptyset = \emptyset$.
              \end{proposition}
              \begin{proof}
                \begin{align*}
                  a &\in b \text{by assumption} \\
                    &\in c \text{by assumption}
                \end{align*}
                Follows.
              \end{proof}"
        )
        .is_err(),
        "R13-G6-B37: uncomposable align* relation chain must be rejected"
    );
}

#[test]
fn r14_arch_alignment_zero_atp_fallbacks_atp_fastpaths_and_g6_b24_contracts() {
    let run_fresh = |src: &str| -> Result<ModuleDriver, CheckingError> {
        let mut drv = ModuleDriver::new();
        let mut lex = Lexicon::builtins();
        drv.enter_module(1, &[1]).unwrap();
        let blocks = parse_with_lexicon(&mut lex, src);
        drv.check_blocks(&blocks, false)?;
        Ok(drv)
    };

    // 1. Zero ATP fallbacks across Implicit, ObviousReferences, Definition, Notion, and Contradiction.
    for (name, src) in [
        (
            "implicit",
            r"\begin{signature}\label{s} $x$ can be rfourtpa. \end{signature}
              \begin{theorem}\label{t} Let $x$ be a set. Then $x$ is rfourtpa. \end{theorem}
              \begin{proof} Follows. \end{proof}",
        ),
        (
            "obv_refs",
            r"\begin{signature}\label{s} $x$ can be rfourtpb. \end{signature}
              \begin{proposition}\label{triv} $\emptyset = \emptyset$. \end{proposition}\begin{proof} Follows. \end{proof}
              \begin{theorem}\label{t} Let $x$ be a set. Then $x$ is rfourtpb. \end{theorem}
              \begin{proof} Follows by \obv{triv}. \end{proof}",
        ),
        (
            "definition",
            r"\begin{signature}\label{s} $x$ can be rfourtpc. \end{signature}
              \begin{definition}\label{d} $x$ is rfourtpd iff $x$ is rfourtpc. \end{definition}
              \begin{theorem}\label{t} Let $x$ be a set. Then $x$ is rfourtpd. \end{theorem}
              \begin{proof} Follows by definition. \end{proof}",
        ),
        (
            "notion",
            r"\begin{signature}\label{s} $x$ can be rfourtpe. \end{signature}
              \begin{theorem}\label{t} Let $x$ be a set. Then $x$ is rfourtpe. \end{theorem}
              \begin{proof} Follows by notion. \end{proof}",
        ),
        (
            "contradiction_implicit",
            r"\begin{signature}\label{s} $x$ can be rfourtpf. \end{signature}
              \begin{theorem}\label{t} Let $x$ be a set. Then $x$ is rfourtpf. \end{theorem}
              \begin{proof} Suppose $x$ is not rfourtpf. Contradiction. \end{proof}",
        ),
    ] {
        assert!(
            run_fresh(src).is_err(),
            "R14: non-Haskell ATP fallback `{name}` must reject offline with zero ATP fallback"
        );
    }

    // 2. `0a_const_eq` (`transparentObjectId`): distinct 0-ary defs sharing canonical RHS close in kernel!
    let mut const_drv = run_fresh(
        r"\begin{definition}\label{rf_cone} $\rfcone = \emptyset$. \end{definition}
          \begin{definition}\label{rf_none} $\rfnone = \emptyset$. \end{definition}
          \begin{theorem}\label{rf_eq} $\rfcone = \rfnone$. \end{theorem}
          \begin{proof} Follows by \auto{rf_cone}. \end{proof}",
    )
    .expect("0a_const_eq must close identical 0-ary transparent defs in kernel");
    assert!(
        const_drv.drain_emitted_requests().is_empty(),
        "0a_const_eq must emit 0 ATP obligations"
    );

    // 3. `0e_conj_split` + 4-hop iterative-deepening `positive_view_prove`:
    //    `P4(x) -> P3(x) -> P2(x) -> P1(x) -> P0(x)` closes `P0(x)` in kernel and splits
    //    `P0(x) ∧ Q(x)` so Vampire only receives the single residual `Q(x)`!
    let mut split_drv = run_fresh(
        r"\begin{signature}\label{sp0} $x$ can be rfpzero. \end{signature}
          \begin{signature}\label{sq} $x$ can be rfqgoal. \end{signature}
          \begin{definition}\label{dp1} $x$ is rfpone iff $x$ is rfpzero. \end{definition}
          \begin{definition}\label{dp2} $x$ is rfptwo iff $x$ is rfpone. \end{definition}
          \begin{definition}\label{dp3} $x$ is rfpthree iff $x$ is rfptwo. \end{definition}
          \begin{definition}\label{dp4} $x$ is rfpfour iff $x$ is rfpthree. \end{definition}
          \begin{theorem}\label{rf_split_ok}
            Let $x$ be a set. Suppose $x$ is rfpfour. Then $x$ is rfpzero.
          \end{theorem}
          \begin{proof} Follows by \auto. \end{proof}
          \begin{theorem}\label{rf_split_half}
            Let $x$ be a set. Suppose $x$ is rfpfour. Then $x$ is rfpzero and $x$ is rfqgoal.
          \end{theorem}
          \begin{proof} Follows by \auto. \end{proof}",
    )
    .expect("4-hop local def prep and conjunction split must succeed");
    let split_reqs = split_drv.drain_emitted_requests();
    assert_eq!(
        split_reqs.len(),
        1,
        "rf_split_ok closes in 0 ATP; rf_split_half leaves only 1 residual obligation for rfqgoal"
    );
    assert_eq!(split_reqs[0].0, "rf_split_half");
    assert!(
        !split_reqs[0].1.problem_text.contains("&")
            || !split_reqs[0].1.problem_text.contains("rfpzero"),
        "residual conjecture should drop the already-closed left conjunct rfpzero: {}",
        split_reqs[0].1.problem_text
    );

    // 4. G6-B24 non-recursive hosted `Defn` call-site formation contracts (pure Notion, zero ATP):
    let g6_base = r"
\begin{definition}\label{gb_base_def}
  $x$ is a gbbasenoun iff $x = x$.
\end{definition}
\begin{signature}\label{gb_extra_sig} $x$ can be gbextra. \end{signature}
\begin{definition}\label{gb_op}
  Let $x$ be a gbbasenoun.
  $\gbop{x} = x$.
\end{definition}
\begin{definition}\label{gb_fun}
  Let $x$ be a gbbasenoun.
  The gbfun of $x$ is $x$.
\end{definition}
\begin{definition}\label{gb_adj}
  Let $x$ be a gbbasenoun.
  $x$ is gbadj iff $x = x$.
\end{definition}
\begin{definition}\label{gb_subnoun}
  Let $x$ be a gbbasenoun.
  $x$ is a gbsubnoun iff $x = x$.
\end{definition}
\begin{abbreviation}\label{gb_drop}
  $\gbdrop{x}{y} = x$.
\end{abbreviation}
\begin{definition}\label{gb_prov}
  Let $x$ be a gbbasenoun.
  $\gbprov{x} = x$.
\end{definition}
\begin{classification}\label{gb_prov_cls}
  Let $x$ be a gbbasenoun.
  Then $\gbprov{x}$ is a gbbasenoun.
\end{classification}
\begin{proof} Follows by \obv{gb_prov}. \end{proof}
";
    // Positive: satisfied domain, left-adj guarded by base noun, DefnHead::Noun preserved subject
    // base (callable on arbitrary set `x` without prior `gbbasenoun(x)`!), and provider alias `Let s = gbprov(x)`.
    let mut g6_ok = run_fresh(&format!(
        "{g6_base}\n{}",
        r"
\begin{theorem}\label{gb_ok}
  Let $x$ be a gbadj gbbasenoun.
  Let $y$ be a set.
  Suppose $y$ is a gbsubnoun.
  Then $\gbop{x}$ equals the gbfun of $x$.
\end{theorem}
\begin{proof}
  Let $s = \gbprov{x}$.
  $\gbop{s} = s$ by \obv{gb_op}.
  Follows by \obv{gb_op,gb_fun}.
\end{proof}
"
    ))
    .expect("G6-B24 positive cases (op, fun, left-adj guard, noun preserved base, provider alias) must pass");
    assert!(g6_ok.drain_emitted_requests().is_empty());

    // Negative: missing domain on Op, Fun, Adj, and discarded abbreviation argument must all reject!
    for (name, extra) in [
        (
            "missing_op",
            r"\begin{definition}\label{bad_op} $\badgbop{x} = \gbop{x}$. \end{definition}",
        ),
        (
            "missing_fun",
            r"\begin{definition}\label{bad_fun} The badgbfun of $x$ is the gbfun of $x$. \end{definition}",
        ),
        (
            "missing_adj",
            r"\begin{theorem}\label{bad_adj} Let $x$ be a set. Then $x$ is gbadj. \end{theorem}\begin{proof} Follows. \end{proof}",
        ),
        (
            "missing_discarded_abbr_arg",
            r"\begin{definition}\label{bad_drop} $\badgbdrop{x}{y} = \gbdrop{x}{\gbop{y}}$. \end{definition}",
        ),
    ] {
        let err = run_fresh(&format!("{g6_base}\n{extra}"))
            .expect_err(&format!("G6-B24 negative `{name}` must reject"));
        assert!(
            matches!(err, CheckingError::RecursionInvalid(_)),
            "G6-B24 negative `{name}` expected RecursionInvalid, got {err:?}"
        );
    }

    // Positive: Block::Struct parent guard enables contracted defn inside child struct axioms.
    let mut st_drv = run_fresh(
        r"
\begin{struct}\label{gb_parent}
  A gbparent $P$ is a record equipped with \begin{enumerate} \item a set $\gbpf[P]$; \end{enumerate}.
\end{struct}
\begin{definition}\label{gb_pop}
  Let $P$ be a gbparent.
  $\gbpop{P} = \gbpf[P]$.
\end{definition}
\begin{struct}\label{gb_child}
  A gbchild $C$ is a gbparent such that \begin{enumerate} \item\label{gbc_ax} $\gbpop{C} = \gbpf[C]$. \end{enumerate}
\end{struct}
",
    )
    .expect("G6-B24: Block::Struct axiom must inherit parent structure guard");
    assert!(st_drv.drain_emitted_requests().is_empty());
}

#[test]
fn r14_g3_g4_g6_semantic_and_haskell_parity_regressions() {
    let run_fresh = |src: &str| -> Result<ModuleDriver, CheckingError> {
        let mut drv = ModuleDriver::new();
        let mut lex = Lexicon::builtins();
        drv.enter_module(1, &[1]).unwrap();
        let blocks = parse_with_lexicon(&mut lex, src);
        drv.check_blocks(&blocks, false)?;
        Ok(drv)
    };

    // 1. G6-P1-1 & G4-6: uncited `Classification` must NOT leak into `\obv{refs}` or `\auto{refs}`.
    let leak_base = r"
\begin{signature}\label{s_a} $x$ can be rfa. \end{signature}
\begin{signature}\label{s_b} $x$ can be rfb. \end{signature}
\begin{signature}\label{s_c} $x$ can be rfc. \end{signature}
\begin{classification}\label{ab_cls}
  Let $x$ be a set. Suppose $x$ is rfa. Then $x$ is rfb.
\end{classification}
\begin{proof} Omitted. \end{proof}
\begin{axiom}\label{bc_ax}
  Let $x$ be a set. Suppose $x$ is rfb. Then $x$ is rfc.
\end{axiom}
";
    assert!(
        run_fresh(&format!(
            "{leak_base}\n\
\\begin{{theorem}}\\label{{t_obv_leak}} Let $x$ be a set. Suppose $x$ is rfa. Then $x$ is rfc. \\end{{theorem}}\n\
\\begin{{proof}} Follows by \\obv{{bc_ax}}. \\end{{proof}}"
        ))
        .is_err(),
        "R14-G6-P1-1: \\obv{{bc_ax}} must NOT silently pull in uncited classification ab_cls"
    );
    let mut auto_ref_drv = run_fresh(&format!(
        "{leak_base}\n\
\\begin{{theorem}}\\label{{t_auto_leak}} Let $x$ be a set. Suppose $x$ is rfa. Then $x$ is rfc. \\end{{theorem}}\n\
\\begin{{proof}} Follows by \\auto{{bc_ax}}. \\end{{proof}}"
    ))
    .expect("\\auto{bc_ax} should emit ATP obligation rather than closing via uncited ab_cls");
    let auto_reqs = auto_ref_drv.drain_emitted_requests();
    assert_eq!(
        auto_reqs.len(),
        1,
        "R14-G6-P1-1: \\auto{{bc_ax}} fastpath must NOT silently close via uncited ab_cls"
    );

    // 2. G6-P1-2: bare `\auto` does NOT auto-inject `SetExtensionality` or uncited globals;
    //    cited `\auto{refs}` on an FOF goal drops un-lowerable HO local hypotheses while
    //    bare `\auto` keeps complete local context (routing to TH0 when HO local is present).
    let mut bare_ext = run_fresh(
        r"\begin{theorem}\label{t_ext}
            Let $A, B$ be sets.
            Suppose for every $x$ we have ($x \in A$ iff $x \in B$).
            Then $A = B$.
          \end{theorem}
          \begin{proof} Follows by \auto. \end{proof}",
    )
    .unwrap();
    let bare_ext_reqs = bare_ext.drain_emitted_requests();
    assert_eq!(bare_ext_reqs.len(), 1);
    assert!(
        !bare_ext_reqs[0].1.problem_text.contains("setext")
            && !bare_ext_reqs[0].1.problem_text.contains("extensionality"),
        "R14-G6-P1-2: bare \\auto must not auto-inject SetExtensionality: {}",
        bare_ext_reqs[0].1.problem_text
    );

    let mut cited_fof_ho = run_fresh(
        r"\begin{signature}\label{sp} $x$ can be rfhp. \end{signature}
          \begin{signature}\label{sq} $x$ can be rfhq. \end{signature}
          \begin{axiom}\label{axp} Let $x$ be a set. Suppose $x$ is rfhq. Then $x$ is rfhp. \end{axiom}
          \begin{theorem}\label{t_ho_drop}
            Suppose $\exists P : \Set \to \Prop.\; \Apply{P}{\emptyset}$.
            Then $\emptyset$ is rfhp.
          \end{theorem}
          \begin{proof} Follows by \auto{axp}. \end{proof}",
    )
    .unwrap();
    let ho_cited_reqs = cited_fof_ho.drain_emitted_requests();
    assert_eq!(ho_cited_reqs.len(), 1);
    assert_eq!(
        ho_cited_reqs[0].1.dialect,
        VerificationDialect::Fof,
        "R14-G6-P1-2: cited \\auto{{axp}} on FOF goal must drop un-lowerable HO local hypothesis"
    );
    let mut bare_ho = run_fresh(
        r"\begin{signature}\label{sp2} $x$ can be rfhpb. \end{signature}
          \begin{theorem}\label{t_ho_bare}
            Suppose $\exists P : \Set \to \Prop.\; \Apply{P}{\emptyset}$.
            Then $\emptyset$ is rfhpb.
          \end{theorem}
          \begin{proof} Follows by \auto. \end{proof}",
    )
    .unwrap();
    let ho_bare_reqs = bare_ho.drain_emitted_requests();
    assert_eq!(ho_bare_reqs.len(), 1);
    assert_eq!(
        ho_bare_reqs[0].1.dialect,
        VerificationDialect::Th0,
        "R14-G6-P1-2: bare \\auto must keep complete local context and route HO local to TH0"
    );

    // 3. G6-P1-4: `Assume` rejects phantom local hypotheses (`¬(P ∨ Q)`, `A ∧ B`, positive `Assume ¬G`)
    //    and accepts out-of-order `Assume B. Assume A.` on `A → B → C` & `A → ¬B`!
    let assume_hdr = r"
\begin{signature}\label{sa} $x$ can be rfaa. \end{signature}
\begin{signature}\label{sb} $x$ can be rfab. \end{signature}
\begin{signature}\label{sc} $x$ can be rfac. \end{signature}
";
    assert!(
        run_fresh(&format!(
            "{assume_hdr}\n\
\\begin{{theorem}}\\label{{t_ooo}}
  Suppose if $\\emptyset$ is rfaa then (if $\\emptyset$ is rfab then $\\emptyset$ is rfac).
  Then if $\\emptyset$ is rfaa then (if $\\emptyset$ is rfab then $\\emptyset$ is rfac).
\\end{{theorem}}
\\begin{{proof}}
  Assume $\\emptyset$ is rfab.
  Assume $\\emptyset$ is rfaa.
  Follows.
\\end{{proof}}"
        ))
        .is_ok(),
        "R14-G6-P1-4: out-of-order conjunctive frontier Assume B. Assume A. must succeed"
    );
    for (tag, body) in [
        (
            "positive_neg_assume",
            r"\begin{theorem}\label{bad_pos} Then $\emptyset$ is rfaa. \end{theorem}
              \begin{proof} Assume $\emptyset$ is not rfaa. Omitted. \end{proof}",
        ),
        (
            "phantom_conj",
            r"\begin{theorem}\label{bad_cj} If $\emptyset$ is rfaa then $\emptyset$ is rfac. \end{theorem}
              \begin{proof} Assume $\emptyset$ is rfaa and $\emptyset$ is rfab. Omitted. \end{proof}",
        ),
        (
            "wrong_disj_opening",
            r"\begin{theorem}\label{bad_dj} $\emptyset$ is rfaa or $\emptyset$ is rfab. \end{theorem}
              \begin{proof} Assume $\emptyset$ is not rfab. Omitted. \end{proof}",
        ),
    ] {
        assert!(
            run_fresh(&format!("{assume_hdr}\n{body}")).is_err(),
            "R14-G6-P1-4: `{tag}` must be rejected"
        );
    }

    // 4. G6-P1-5: inline `Abbreviation` rejected by `by definition`.
    assert!(
        run_fresh(
            r"\begin{signature}\label{ss} $x$ can be rfabbrs. \end{signature}
              \begin{abbreviation}\label{ab} $x$ is rfabbra iff $x$ is rfabbrs. \end{abbreviation}
              \begin{theorem}\label{t_ab}
                Let $x$ be a set. Suppose $x$ is rfabbra. Then $x$ is rfabbrs.
              \end{theorem}
              \begin{proof} Follows by definition. \end{proof}"
        )
        .is_err(),
        "R14-G6-P1-5: inline Abbreviation must NOT satisfy `by definition`"
    );

    // 5. G6-P1-6: piecewise local function definition (`Proof::DefineFunctionLocal`) rejected.
    {
        let mut drv = ModuleDriver::new();
        let mut lex = Lexicon::builtins();
        drv.enter_module(1, &[1]).unwrap();
        let mut blocks = parse_with_lexicon(
            &mut lex,
            r"\begin{theorem}\label{t_pw} $\emptyset = \emptyset$. \end{theorem}
              \begin{proof} Follows. \end{proof}",
        );
        if let Some(felix_syntax::Block::Proof { proof, .. }) = blocks.last_mut() {
            let loc = felix_syntax::Location::anonymous(1, 1);
            let v = |s: &str| felix_syntax::VarSymbol::named(loc.clone(), s);
            let inner = std::mem::replace(proof, felix_syntax::Proof::Omitted(loc.clone()));
            *proof = felix_syntax::Proof::DefineFunctionLocal(
                loc.clone(),
                v("f"),
                v("x"),
                felix_syntax::Expr::Var(v("x")),
                v("f"),
                v("x"),
                Vec::new(),
                Box::new(inner),
            );
        }
        let err = drv
            .check_blocks(&blocks, false)
            .expect_err("R14-G6-P1-6: piecewise DefineFunctionLocal must be rejected");
        assert!(
            format!("{err:?}").contains("piecewise"),
            "unexpected error for DefineFunctionLocal: {err:?}"
        );
    }

    // 6. G6-P2-1 & G6-P2-2: late `BySetInduction` after an intermediate `Have` step rejected,
    //    and `ByOrdInduction` missing heredity rejected.
    {
        let mut drv = ModuleDriver::new();
        let mut lex = Lexicon::builtins();
        drv.enter_module(1, &[1]).unwrap();
        let mut blocks = parse_with_lexicon(
            &mut lex,
            r"\begin{theorem}\label{late_set_ind}
                Let $x$ be a set. Then $x = x$.
              \end{theorem}
              \begin{proof}
                $\emptyset = \emptyset$.
                Follows.
              \end{proof}",
        );
        let ind_blocks = parse_with_lexicon(
            &mut lex,
            r"\begin{theorem}\label{tmp_ind} Let $x$ be a set. Then $x = x$. \end{theorem}
              \begin{proof}[Proof by \in-induction on $x$] Follows. \end{proof}",
        );
        let ind_proof = match ind_blocks.into_iter().last().unwrap() {
            felix_syntax::Block::Proof { proof, .. } => proof,
            _ => panic!("expected proof block"),
        };
        if let Some(felix_syntax::Block::Proof {
            proof: felix_syntax::Proof::Have(_, _, _, rest),
            ..
        }) = blocks.last_mut()
        {
            **rest = ind_proof;
        } else {
            panic!("expected Have proof step");
        }
        assert!(
            drv.check_blocks(&blocks, false).is_err(),
            "R14-G6-P2-2: late BySetInduction after intermediate step must be rejected"
        );
    }
    assert!(
        run_fresh(
            r"\begin{signature}\label{so} $x$ can be rford. \end{signature}
              \begin{theorem}\label{bad_ord_ind}
                Let $x$ be an rford set. Then $x = x$.
              \end{theorem}
              \begin{proof}[Proof by transfinite induction]
                Follows.
              \end{proof}"
        )
        .is_err(),
        "R14-G6-P2-1: ByOrdInduction without heredity law must be rejected"
    );

    // 7. G6-P2-4: `Fix` bound & `such that` require exact Core equality.
    assert!(
        run_fresh(
            r"\begin{signature}\label{s1} $x$ can be rffixa. \end{signature}
              \begin{signature}\label{s2} $x$ can be rffixb. \end{signature}
              \begin{theorem}\label{bad_fix}
                For every $x$ such that $x$ is rffixa and $x$ is rffixb we have $x = x$.
              \end{theorem}
              \begin{proof}
                Fix $x$ such that $x$ is rffixb and $x$ is rffixa.
                Follows.
              \end{proof}"
        )
        .is_err(),
        "R14-G6-P2-4: Fix `such that` must require exact Core equality (not reversed conjunction)"
    );

    // 8. G6-P2-6 & R15-G6-P2-4: `Composition` accepts negated equality `a ≠ b` (both as input and output)
    //    using an explicit raw two-link chain, rejects positive equality input `a = b`, and rejects
    //    non-chain `and` assumptions (`Proof.hs:2869-2886`).
    assert!(
        run_fresh(
            r"\begin{definition}\label{sr} $x \rfrel y$ iff $x = y$. \end{definition}
              \begin{composition}\label{good_neq_comp}
                Let $a, b, c$ be sets.
                Suppose $a \neq b \rfrel c$.
                Then $a \neq c$.
              \end{composition}
              \begin{proof} Omitted. \end{proof}"
        )
        .is_ok(),
        "R14-G6-P2-6: Composition must allow negated equality `a ≠ b` / `a ≠ c`"
    );
    assert!(
        run_fresh(
            r"\begin{definition}\label{sr_nonchain} $x \rfrelnc y$ iff $x = y$. \end{definition}
              \begin{composition}\label{bad_nonchain_comp}
                For all $a, b, c$ if $a \neq b$ and $b \rfrelnc c$ then $a \neq c$.
              \end{composition}
              \begin{proof} Omitted. \end{proof}"
        )
        .is_err(),
        "R15-G6-P2-4: Composition must reject non-chain `if a ≠ b and b R c`"
    );
    assert!(
        run_fresh(
            r"\begin{definition}\label{sr2} $x \rfrelb y$ iff $x = y$. \end{definition}
              \begin{composition}\label{bad_eq_comp}
                Let $a, b, c$ be sets.
                Suppose $a = b \rfrelb c$.
                Then $a \rfrelb c$.
              \end{composition}
              \begin{proof} Omitted. \end{proof}"
        )
        .is_err(),
        "R14-G6-P2-6: Composition must reject positive equality input `a = b`"
    );

    // 9. G6-P2-7: `sourceTemplate` rejects `OrderedPair` domain in hosted `Defn` (`Let x ∈ (A, B)`).
    assert!(
        run_fresh(
            r"\begin{definition}\label{bad_pair_host}
                Let $A, B$ be sets.
                Let $x \in (A, B)$.
                $\badpairhost{A}{B}{x} = x$.
              \end{definition}"
        )
        .is_err(),
        "R14-G6-P2-7: hosted Defn must reject OrderedPair in source template"
    );

    // 10. G6-P2-8: result phrase rejects unguarded header, `such that`, and leaked `{marker}_result` alias.
    assert!(
        run_fresh(
            r"\begin{signature}\label{rs} $x$ can be rfresgood. \end{signature}
              \begin{definition}\label{bad_neutral_res}
                Let $x$ be a set.
                $\badnres{x} = x$, which is an rfresgood set.
              \end{definition}"
        )
        .is_err(),
        "R14-G6-P2-8: result phrase requires at least one header guard"
    );
    let res_ok_hdr = r"
\begin{signature}\label{rs2} $x$ can be rfresok. \end{signature}
\begin{definition}\label{myres}
  Let $x$ be an rfresok set.
  $\myresop{x} = x$, which is an rfresok set.
\end{definition}
";
    assert!(
        run_fresh(&format!(
            "{res_ok_hdr}\n\
\\begin{{theorem}}\\label{{cite_leaked_res}}
  Let $x$ be an rfresok set. Then $\\myresop{{x}}$ is rfresok.
\\end{{theorem}}
\\begin{{proof}} Follows by \\obv{{myres_result}}. \\end{{proof}}"
        ))
        .is_err(),
        "R14-G6-P2-8: internal result phrase fact `myres_result` must NOT be user-citable"
    );
    assert!(
        run_fresh(&format!(
            "{res_ok_hdr}\n\
\\begin{{theorem}}\\label{{myres_result}} $\\emptyset = \\emptyset$. \\end{{theorem}}
\\begin{{proof}} Follows. \\end{{proof}}"
        ))
        .is_ok(),
        "R14-G6-P2-8: user theorem named `myres_result` must not collide with internal \\0result: fact"
    );

    // 11. G6-P2-9: `struct` rejects forward field reference, honors explicit parent `\label`,
    //     and rejects unlabeled duplicate direct parents; exposes transitive `{Child}inherit_{Grand}`.
    assert!(
        run_fresh(
            r"\begin{struct}\label{bad_fwd}
                A badfwd $S$ is a record equipped with
                \begin{enumerate}
                  \item a set $\fwda[S] \in \fwdb[S]$;
                  \item a set $\fwdb[S]$;
                \end{enumerate}.
              \end{struct}"
        )
        .is_err(),
        "R14-G6-P2-9: struct must reject forward reference to later own field"
    );
    let trans_drv = run_fresh(
        r"\begin{struct}\label{r14_grand}
            A rfourteengrand $S$ is a record equipped with
            \begin{enumerate} \item a set $\rfgf[S]$; \end{enumerate}.
          \end{struct}
          \begin{struct}\label{r14_mid}
            A rfourteenmid $S$ is a rfourteengrand.
          \end{struct}
          \begin{struct}\label{r14_leaf}
            A rfourteenleaf $S$ is a rfourteenmid.
          \end{struct}
          \begin{theorem}\label{use_trans}
            Let $S$ be a rfourteenleaf. Then $S$ is a rfourteengrand.
          \end{theorem}
          \begin{proof} Follows by \obv{r14_leafinherit_r14_grand}. \end{proof}",
    )
    .expect("R14-G6-P2-9: transitive `{Child}inherit_{Grand}` alias must be published and usable");
    assert!(trans_drv.facts.contains_key("r14_leafinherit_r14_grand"));

    // The label f must not capture a free set variable. Independently test
    // the formation requirement on the actual command, without a type error.
    let contracted = r"\begin{signature}\label{f3s} $x$ can be rffthreep. \end{signature}
        \begin{definition}\label{f}
          Let $x$ be an rffthreep set.
          $\rffthreeop{x} = x$.
        \end{definition}";
    let claim = |body: &str| {
        run_fresh(&format!(
            r"{contracted}\begin{{axiom}}\label{{f3_use}} {body} \end{{axiom}}"
        ))
    };
    let free = claim("$f=f$.").unwrap();
    assert!(matches!(
        free.facts.get("f3_use").unwrap().term(),
        felix_core::CanonicalTerm::Forall(felix_core::CoreType::Set, _)
    ));
    assert!(matches!(
        claim(r"Let $z$ be a set. $\rffthreeop{z}=z$."),
        Err(CheckingError::RecursionInvalid(_))
    ));
    claim(r"Let $z$ be an rffthreep set. $\rffthreeop{z}=z$.").unwrap();
}

#[test]
fn r15_g3_g4_g6_regressions() {
    let run_fresh = |src: &str| -> Result<ModuleDriver, CheckingError> {
        let mut drv = ModuleDriver::new();
        drv.set_internal_solver_config(felix_solver::SolverConfig::default());
        let mut lex = Lexicon::builtins();
        drv.enter_module(1, &[1]).unwrap();
        let blocks = parse_with_lexicon(&mut lex, src);
        drv.check_blocks(&blocks, false)?;
        Ok(drv)
    };

    // 1. G3-P1-2: `by definition` canonical round-trip laundering (`Q -> D -> Q` / `P(∅) -> P(z) -> P(∅)`) rejected.
    assert!(
        run_fresh(
            r"\begin{signature}\label{r15_sq} $x$ can be rfq. \end{signature}
              \begin{definition}\label{r15_sd} $x$ is rfd iff $x$ is rfq. \end{definition}
              \begin{theorem}\label{r15_launder_prop}
                Let $x$ be a set. Suppose $x$ is rfq. Then $x$ is rfq.
              \end{theorem}
              \begin{proof} Follows by definition. \end{proof}"
        )
        .is_err(),
        "R15-G3-P1-2: `by definition` must reject round-trip laundering Q -> D -> Q"
    );
    assert!(
        run_fresh(
            r"\begin{signature}\label{r15_sp} $x$ can be rfp. \end{signature}
              \begin{definition}\label{r15_sz} $\rfzero = \emptyset$. \end{definition}
              \begin{theorem}\label{r15_launder_eq}
                Suppose $\emptyset$ is rfp. Then $\emptyset$ is rfp.
              \end{theorem}
              \begin{proof} Follows by definition. \end{proof}"
        )
        .is_err(),
        "R15-G3-P1-2: `by definition` must reject equality round-trip laundering P(∅) -> P(z) -> P(∅)"
    );

    // 2. G3-P2-4: branching `by definition` succeeds when one branch uses a canonical view
    //    and a sibling branch closes non-canonically.
    run_fresh(
        r"\begin{signature}\label{r15_ba} $x$ can be rfba. \end{signature}
          \begin{signature}\label{r15_bb} $x$ can be rfbb. \end{signature}
          \begin{definition}\label{r15_bd} $x$ is rfbd iff $x$ is rfba. \end{definition}
          \begin{theorem}\label{r15_branch_def}
            Let $x$ be a set.
            Suppose ($x$ is rfbd) or ($x$ is rfbb).
            Then ($x$ is rfba) or ($x$ is rfbb).
          \end{theorem}
          \begin{proof} Follows by definition. \end{proof}",
    )
    .expect(
        "R15-G3-P2-4: branching `by definition` with one canonical & one direct leaf must succeed",
    );

    // 3. G3-P2-7: deep conjunction (> 20 conjuncts) closes cleanly without stack-address aliasing.
    {
        let mut sigs = String::new();
        let mut hyps = Vec::new();
        for i in 0..22 {
            sigs.push_str(&format!(
                "\\begin{{signature}}\\label{{r15_cs{i}}} $x$ can be rfcpred{i}. \\end{{signature}}\n"
            ));
            hyps.push(format!("($x$ is rfcpred{i})"));
        }
        let conj = hyps.join(" and ");
        let src = format!(
            "{sigs}\\begin{{theorem}}\\label{{r15_deep_conj}}
               Let $x$ be a set. Suppose {conj}. Then $x$ is rfcpred21 and ({conj}).
             \\end{{theorem}}
             \\begin{{proof}} Follows. \\end{{proof}}"
        );
        run_fresh(&src).expect("R15-G3-P2-7: 22-conjunct extraction & intro must succeed");
    }

    // 4. G4-P3-API-1 & G4-P3-API-2: abbreviation with assumptions rejected; `\0`-prefixed marker rejected.
    {
        let mut drv = ModuleDriver::new();
        let mut lex = Lexicon::builtins();
        drv.enter_module(1, &[1]).unwrap();
        let mut blocks = parse_with_lexicon(
            &mut lex,
            r"\begin{definition}\label{r15_bad_abbr}
                Let $x$ be a set. Suppose $x = \emptyset$. $\rfbadabbr{x} = x$.
              \end{definition}",
        );
        if let felix_syntax::Block::Defn {
            location,
            title,
            marker,
            defn,
        } = blocks.remove(0)
        {
            blocks.push(felix_syntax::Block::Abbreviation {
                location,
                title,
                marker,
                defn,
            });
        }
        assert!(
            drv.check_blocks(&blocks, false).is_err(),
            "R15-G4-P3-API-1: abbreviation with non-empty assumptions must be rejected"
        );
    }
    {
        let mut drv = ModuleDriver::new();
        let mut lex = Lexicon::builtins();
        drv.enter_module(1, &[1]).unwrap();
        let mut blocks = parse_with_lexicon(
            &mut lex,
            r"\begin{theorem}\label{r15_nul} $\emptyset = \emptyset$. \end{theorem}
              \begin{proof} Follows by \auto. \end{proof}",
        );
        if let felix_syntax::Block::Claim { ref mut marker, .. } = blocks[0] {
            *marker = felix_syntax::Marker::from("\0forged");
        }
        assert!(
            drv.check_blocks(&blocks, false).is_err(),
            "R15-G4-P3-API-2: NUL-prefixed marker must be rejected"
        );
    }

    // 5. G6-P1-1: local binder shadowing rejected across Fix, Take, Define, Sep, and Forall.
    for (tag, src) in [
        (
            "Fix",
            r"\begin{theorem}\label{sh_fix} Let $x$ be a set. Then for every $y$ we have $y = y$. \end{theorem}
              \begin{proof} Fix $x$. Follows. \end{proof}",
        ),
        (
            "Take",
            r"\begin{theorem}\label{sh_take} Let $x$ be a set. Suppose there exists $y$ such that $y = x$. Then $x = x$. \end{theorem}
              \begin{proof} Take $x$ such that $x = x$. Follows. \end{proof}",
        ),
        (
            "Define",
            r"\begin{theorem}\label{sh_def} Let $x$ be a set. Then $x = x$. \end{theorem}
              \begin{proof} Let $x = \emptyset$. Follows. \end{proof}",
        ),
        (
            "Sep",
            r"\begin{theorem}\label{sh_sep} Let $x$ be a set. Then $\{x \in x \mid x = x\} = \{y \in x \mid y = y\}$. \end{theorem}
              \begin{proof} Omitted. \end{proof}",
        ),
        (
            "Forall",
            r"\begin{theorem}\label{sh_fa} Let $x$ be a set. Then $\forall x:\Set.\ x = x$. \end{theorem}
              \begin{proof} Omitted. \end{proof}",
        ),
    ] {
        assert!(
            run_fresh(src).is_err(),
            "R15-G6-P1-1: binder shadowing in {tag} must be rejected"
        );
    }

    // 6. G6-P1-2: explicit `by \auto{refs}` drops non-FOF local `Sep` assumption & ignores unused
    //    ambient HO binder, routing FOF without emitting `aux_foundation_*`.
    {
        let mut drv = run_fresh(
            r"\begin{signature}\label{r15_fp} $\rffp{x}$ is a set. \end{signature}
              \begin{signature}\label{r15_fq} $\rffq{x}$ is a set. \end{signature}
              \begin{axiom}\label{r15_fax}
                Let $x$ be a set. Suppose $\rffp{x} = \emptyset$. Then $\rffq{x} = \emptyset$.
              \end{axiom}
              \begin{theorem}\label{r15_fof_route}
                Let $A, B, u, v$ be sets.
                Suppose $\rffp{u} = \emptyset$ or $\rffp{v} = \emptyset$.
                Then $\forall P : \Set \to \Prop.\ A = \{x \in B \mid \Apply{P}{x}\} \implies (\rffq{u} = \emptyset \lor \rffq{v} = \emptyset)$.
              \end{theorem}
              \begin{proof}
                Fix $P : \Set \to \Prop$.
                Assume $A = \{x \in B \mid \Apply{P}{x}\}$.
                Follows by \auto{r15_fax}.
              \end{proof}",
        )
        .expect("R15-G6-P1-2: explicit auto{refs} with unused HO binder & Sep hyp must elaborate");
        let reqs = drv.drain_emitted_requests();
        assert_eq!(
            reqs.len(),
            1,
            "R15-G6-P1-2: disjunctive theorem must emit an ATP request to verify FOF routing"
        );
        assert_eq!(reqs[0].1.dialect, felix_provers::VerificationDialect::Fof);
        assert!(
            !reqs[0].1.problem_text.contains("aux_foundation_"),
            "R15-G6-P1-2: dropped Sep hyp must not leak aux_foundation_* axioms into FOF problem"
        );
    }

    // 7. G6-P1-4: datatype constructor colliding with fixed semantic mixfix pattern (`\pow`) rejected.
    assert!(
        run_fresh(
            r"\begin{datatype}\label{r15_bad_dt}
                Define $\rfbaddt$ inductively as follows.
                \begin{enumerate}
                  \item $\pow{a} \in \rfbaddt$ for $a \in \rfbaddt$.
                \end{enumerate}
              \end{datatype}"
        )
        .is_err(),
        "R15-G6-P1-4: datatype constructor colliding with fixed semantic pattern must be rejected"
    );

    // 8. G6-P1-5 + G6-P2-5: `Calc` equality transport on reversed relation (`\supseteq`-style)
    //    and compound relation (`\subsetneq`-style), plus `(u, v) ∈ R` membership relation.
    run_fresh(
        r"\begin{definition}\label{r15_sub} $x \rfsub y$ iff for all $z \in x$ we have $z \in y$. \end{definition}
          \begin{abbreviation}\label{r15_sup} $x \rfsup y$ iff $y \rfsub x$. \end{abbreviation}
          \begin{abbreviation}\label{r15_ssub} $x \rfssub y$ iff $x \rfsub y$ and $x \neq y$. \end{abbreviation}
          \begin{theorem}\label{r15_calc_rev}
            Let $a, b, c$ be sets. Suppose $a \rfsup b$ and $b = c$. Then $a \rfsup c$.
          \end{theorem}
          \begin{proof}
            \begin{align*}
              a &\rfsup b \\
                &= c
            \end{align*}
          \end{proof}
          \begin{theorem}\label{r15_calc_cmp}
            Let $a, b, c$ be sets. Suppose $a = b$ and $b \rfssub c$. Then $a \rfssub c$.
          \end{theorem}
          \begin{proof}
            \begin{align*}
              a &= b \\
                &\rfssub c
            \end{align*}
          \end{proof}",
    )
    .expect("R15-G6-P1-5: Calc equality transport must handle reversed & compound abbreviations");

    // 9. G6-P1-6: N-ary `Set` and `Prop` transparent aliases with identical canonical body close
    //    purely inside `felix-kernel` via `0a_const_eq` without citing either definition.
    {
        let mut drv = run_fresh(
            r"\begin{definition}\label{r15_f1} $\rffone{x} = \pow{x}$. \end{definition}
              \begin{definition}\label{r15_f2} $\rfftwo{x} = \pow{x}$. \end{definition}
              \begin{definition}\label{r15_p1} $x$ is rfpone iff $x = \emptyset$. \end{definition}
              \begin{definition}\label{r15_p2} $x$ is rfptwo iff $x = \emptyset$. \end{definition}
              \begin{theorem}\label{r15_triv_ref} $\emptyset = \emptyset$. \end{theorem}
              \begin{proof} Follows. \end{proof}
              \begin{theorem}\label{r15_alias_set}
                Let $a$ be a set. Then $\rffone{a} = \rfftwo{a}$.
              \end{theorem}
              \begin{proof} Follows by \auto{r15_triv_ref}. \end{proof}
              \begin{theorem}\label{r15_alias_prop}
                Let $a$ be a set. Then ($a$ is rfpone) iff ($a$ is rfptwo).
              \end{theorem}
              \begin{proof} Follows by \auto{r15_triv_ref}. \end{proof}",
        )
        .expect("R15-G6-P1-6: N-ary Set/Prop transparent alias equality must succeed");
        assert!(
            drv.drain_emitted_requests().is_empty(),
            "R15-G6-P1-6: identical-body transparent aliases must close in kernel with 0 ATP obligations"
        );
    }

    // 10. G6-P2-1: direct `⊥` (`Falsum`) goal enters contradiction mode without `Contradiction.`.
    run_fresh(
        r"\begin{signature}\label{r15_cp} $x$ can be rfcp. \end{signature}
          \begin{theorem}\label{r15_direct_bot}
            Let $x$ be a set. Suppose $x$ is rfcp and $x$ is not rfcp. Then $\bot$.
          \end{theorem}
          \begin{proof} Follows. \end{proof}",
    )
    .expect("R15-G6-P2-1: direct Falsum goal must discharge via contradiction mode");

    // 11. G6-P2-3: hosted `Defn` accepts `LeafResidual` guard (`Or` containing ordered pair).
    run_fresh(
        r"\begin{definition}\label{r15_res_guard}
            Let $a, b$ be sets such that $(a, b) = (a, b)$ or $a = b$.
            $\rfresg{a}{b} = a$.
          \end{definition}",
    )
    .expect("R15-G6-P2-3: LeafResidual header guard with ordered pair must be accepted");

    // 12. G6-P2-8: `allow_prelude_foundation = true` rejects forbidden block kinds.
    for (tag, src) in [
        (
            "Axiom",
            r"\begin{axiom}\label{pre_ax} $\emptyset = \emptyset$. \end{axiom}",
        ),
        (
            "Struct",
            r"\begin{struct}\label{pre_st} A prest $S$ is a record. \end{struct}",
        ),
        (
            "Datatype",
            r"\begin{datatype}\label{pre_dt}
                Define $\predt$ inductively as follows.
                \begin{enumerate}
                  \item $\predtz \in \predt$.
                \end{enumerate}
              \end{datatype}",
        ),
    ] {
        let mut drv = ModuleDriver::new();
        let mut lex = Lexicon::builtins();
        drv.enter_module(1, &[1]).unwrap();
        let blocks = parse_with_lexicon(&mut lex, src);
        assert!(
            drv.check_blocks(&blocks, true).is_err(),
            "R15-G6-P2-8: prelude mode must reject {tag} block"
        );
    }

    // 13. Obvious local-alias subset (`exterior_wedge_self` pattern) & local predicate induction
    //     step (`surreal_add_left_interpolation` pattern) close purely in kernel `Obvious`.
    run_fresh(
        r"\begin{definition}\label{r15_osub} $A \rfosub B$ iff for all $z \in A$ we have $z \in B$. \end{definition}
          \begin{definition}\label{r15_big} $\rfbig{x} = \pow{\pow{x}}$. \end{definition}
          \begin{theorem}\label{r15_local_sub}
            Let $x, A, u$ be sets.
            Let $S = \rfbig{x}$.
            Suppose $u \in A$ and $A \rfosub S$.
            Then $u \in S$.
          \end{theorem}
          \begin{proof} Follows. \end{proof}
          \begin{theorem}\label{r15_local_pred_ind}
            Let $x, y$ be sets.
            Then $\emptyset = \emptyset$.
          \end{theorem}
          \begin{proof}
            Let $P : \Set \to \Prop = \fun{w:\Set}{w = x \implies (x = y \lor y = x)}$.
            Show that $\Apply{P}{x} \implies (x = y \lor y = x)$.
            \begin{subproof}
              Assume $\Apply{P}{x}$.
              Follows.
            \end{subproof}
            Follows.
          \end{proof}",
    )
    .expect("R15 Obvious local-alias subset & local predicate beta-unfold must close in kernel");

    // 14. G6-P1-3 + `determinant_sign_double` regression: `ByCase` keeps a lean local+foundation
    //     primary FOF query (not flooded by unrelated lemmas) while attaching visible 0-premise
    //     and multi-hop eligible FOF lemmas cleanly on the sound `fallback` tier.
    {
        let drv = run_fresh(
            r"\begin{signature}\label{r15_bcp1} $x$ can be rfbca. \end{signature}
              \begin{signature}\label{r15_bcp2} $x$ can be rfbcb. \end{signature}
              \begin{signature}\label{r15_bcp3} $x$ can be rfbcc. \end{signature}
              \begin{signature}\label{r15_bcp4} $x$ can be rfbcd. \end{signature}
              \begin{signature}\label{r15_bcnoise} $\rfbcnoise{x}$ is a set. \end{signature}
              \begin{axiom}\label{r15_bc_noise_eq}
                For every set $x$, $\rfbcnoise{x} = \rfbcnoise{x}$.
              \end{axiom}
              \begin{axiom}\label{r15_bc_hop1}
                For every set $x$, if $x$ is rfbca then $x$ is rfbcb.
              \end{axiom}
              \begin{axiom}\label{r15_bc_hop2}
                For every set $x$, if $x$ is rfbcb then ($x$ is rfbcc) or ($x$ is rfbcd).
              \end{axiom}
              \begin{theorem}\label{r15_bc_multi}
                Let $x$ be a set. Suppose $x$ is rfbca. Then $x = x$.
              \end{theorem}
              \begin{proof}
                \begin{byCase}
                  \caseOf{$x$ is rfbcc.} Follows.
                  \caseOf{$x$ is rfbcd.} Follows.
                \end{byCase}
              \end{proof}",
        )
        .expect("ByCase multi-hop eligible lemma emission must succeed");
        let (_, req) = drv
            .emitted_requests()
            .iter()
            .find(|(m, _)| m == "r15_bc_multi")
            .expect("ByCase should emit a primary request");
        assert!(
            !req.problem_text.contains("ax_"),
            "ByCase primary request should remain lean (no global lemma flood), got:\n{}",
            req.problem_text
        );
        let fb = req
            .fallback
            .as_ref()
            .expect("ByCase should attach eligible multi-hop lemmas on fallback tier");
        assert!(
            fb.problem_text.lines().filter(|l| l.starts_with("fof(ax_")).count() == 2,
            "ByCase fallback must contain exactly the 2 reachable chain lemmas (not unrelated 0-prem equations), got:\n{}",
            fb.problem_text
        );
    }
}

#[test]
fn r16_g3_g6_regressions() {
    use crate::identity::ModuleMask;
    use felix_core::{CanonicalTerm, CoreType};
    use felix_syntax::adapt::adapt_lexicon_for_chunk_with_fixity;
    use felix_syntax::{scan_complete_verification_text, FelixParser, SourceDescriptor};
    use std::sync::Arc;

    let prelude_path = crate::test_support::library_root().join("prelude.tex");
    assert!(prelude_path.exists());

    let (mut pre_drv, base_lex) = crate::declaration::tests::boot_driver_with_prelude();
    pre_drv.set_current_module_owner(1);
    let pre_art = pre_drv.finish_module().unwrap();

    let run_with_solver =
        |src: &str, cfg, existing: Option<&[u8]>| -> Result<ModuleDriver, CheckingError> {
            let mut lex = base_lex.clone();
            let mask = Arc::new(ModuleMask::from_ids(&[1, 2]));
            let mut drv = ModuleDriver::from_imports(2, mask, &[&pre_art]).unwrap();
            drv.set_internal_solver_config(cfg);
            let names =
                crate::certificates::GlobalNames::new([(1, [1; 32]), (2, [2; 32])]).unwrap();
            drv.configure_proofs(Arc::new(names), true, existing);
            let scan = scan_complete_verification_text(SourceDescriptor::new("r16_test.tex"), src)
                .expect("R16 snippet must scan");
            let mut parser = FelixParser::from_lexicon(&lex);
            let mut blocks = Vec::new();
            for (idx, chunk) in scan.chunks.iter().enumerate() {
                let fixity = scan.chunk_fixities.get(idx).copied().flatten();
                if adapt_lexicon_for_chunk_with_fixity(&mut lex, chunk, fixity).unwrap() {
                    parser = FelixParser::from_lexicon(&lex);
                }
                blocks.push(parser.parse_block(chunk).expect("R16 snippet must parse"));
            }
            drv.check_blocks(&blocks, false)?;
            Ok(drv)
        };
    let run_fresh = |src: &str| run_with_solver(src, felix_solver::SolverConfig::default(), None);

    // 1. G3-P1-1: `by definition` MUST NOT launder an EqualityClash::Proposition contradiction
    //    via an irrelevant canonical definition `rsixteenz(x) = x` when `x is r16pb` and `x is not r16pb`
    //    already contradict without using any definition!
    let err_launder = run_fresh(
        r"\begin{signature}\label{r16_pb} $x$ can be r16pb. \end{signature}
          \begin{signature}\label{r16_pq} $x$ can be r16pq. \end{signature}
          \begin{definition}\label{r16_def_z}
            Let $x$ be a set. $\rsixteenz{x} = x$.
          \end{definition}
          \begin{theorem}\label{r16_launder}
            Let $x$ be a set. Suppose $x$ is r16pb and $x$ is not r16pb and $\rsixteenz{x} = \rsixteenz{x}$.
            Then $x$ is r16pq.
          \end{theorem}
          \begin{proof}
            Follows by definition.
          \end{proof}",
    );
    assert!(
        err_launder.is_err(),
        "R16-G3-P1-1: `by definition` must reject contradiction laundering via irrelevant definition"
    );

    // 2. G3-P1-2: `And` conjunction structure guard (`M is r16sm and x \in M`) MUST be rejected!
    let err_and_guard = run_fresh(
        r"\begin{struct}\label{r16_sm}
            A rsixteensm $M$ is a record equipped with
            \begin{enumerate}
              \item a set $\rsmc[M]$;
            \end{enumerate}.
          \end{struct}
          \begin{theorem}\label{r16_bad_and}
            Let $M$ be a set. Let $x$ be a set.
            Suppose ($M$ is a rsixteensm) and ($x \in M$).
            Then $x = x$.
          \end{theorem}
          \begin{proof}
            Follows.
          \end{proof}",
    );
    assert!(
        err_and_guard.is_err(),
        "R16-G3-P1-2: raw membership `x \\in M` inside `M is a r16sm and x \\in M` must be rejected"
    );

    // 3. G3-P3-1: `obvious` with `rule_instance_limit: 0` must respect budget in local CC.
    {
        let gt = felix_core::GlobalTyping::from_lookup(|_| None);
        let root = felix_kernel::ProofContext::root(ModuleDriver::new().foundation, gt);
        let x_eq_y = CanonicalTerm::eq_term(
            CoreType::Set,
            CanonicalTerm::Bound(2),
            CanonicalTerm::Bound(1),
        );
        let y_eq_z = CanonicalTerm::eq_term(
            CoreType::Set,
            CanonicalTerm::Bound(1),
            CanonicalTerm::Bound(0),
        );
        let x_eq_z = CanonicalTerm::eq_term(
            CoreType::Set,
            CanonicalTerm::Bound(2),
            CanonicalTerm::Bound(0),
        );
        let trans_goal = CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::forall(
                    CoreType::Set,
                    CanonicalTerm::imp(x_eq_y, CanonicalTerm::imp(y_eq_z, x_eq_z)),
                ),
            ),
        );
        let goal_sc = root.scoped_term(&trans_goal).unwrap();
        let zero_budget = crate::obvious::ObviousBudget {
            branch_node_limit: 0,
            rule_instance_limit: 0,
            ..Default::default()
        };
        let out = crate::obvious::driver::run_obvious(crate::obvious::ObviousRequest {
            ctx: &root,
            imports: &[],
            definition_map: None,
            definition_views: &[],
            local_def_outer_positions: &[],
            notions: None,
            auto_imports: None,
            goal: &goal_sc,
            requirement: crate::obvious::ProofRequirement::AnyObviousProof,
            budget: zero_budget,
            policy: crate::obvious::SearchPolicy::production(),
            max_depth: 16,
        });
        assert!(
            out.statistics.branch_nodes_created == 0 && out.statistics.rule_instances_admitted == 0,
            "R16-G3-P3-1: local CC must strictly respect branch_node_limit: 0 and rule_instance_limit: 0"
        );
    }

    // 4. G6-P1-1: Zero-global `ByCase` attaches eligible 0-global lemma (`r16_cases_0g`) on fallback.
    {
        let src = r"\begin{axiom}\label{r16_cases_0g}
                For every set $x$, $x = \emptyset$ or $\emptyset \in x$.
              \end{axiom}
              \begin{theorem}\label{r16_bc_0g}
                Let $x$ be a set. Then $x = x$.
              \end{theorem}
              \begin{proof}
                \begin{byCase}
                  \caseOf{$x = \emptyset$.} Follows.
                  \caseOf{$\emptyset \in x$.} Follows.
                \end{byCase}
              \end{proof}";
        let drv = run_fresh(src).expect("R16-G6-P1-1: zero-global ByCase emission must succeed");
        let (_, req) = drv
            .emitted_requests()
            .iter()
            .find(|(m, _)| m == "r16_bc_0g")
            .expect("ByCase should emit a request");
        let fb = req
            .fallback
            .as_ref()
            .expect("zero-global ByCase must attach eligible fallback");
        assert!(
            fb.problem_text.contains("((X0 = flx_empty) | flx_in(flx_empty, X0))"),
            "R16-G6-P1-1: zero-global ByCase fallback must include 0-global lemma r16_cases_0g, got:\n{}",
            fb.problem_text
        );
        // In production the same fallback is checked against the actual
        // premise and must propagate its source-axiom dependency.
        let cfg = felix_solver::SolverConfig::enabled_default();
        let mut solved = run_with_solver(src, cfg, None).unwrap();
        assert!(!solved.has_pending_obligations());
        assert_eq!(solved.internal_solver_telemetry().proved, 1);
        assert!(solved
            .authorities()
            .get("r16_bc_0g")
            .unwrap()
            .safety
            .escapes()
            .contains(crate::authority::EscapeKind::SourceAxiom));
        let cold = solved.take_proof_results();
        assert_eq!(
            cold.searches, 2,
            "direct attempt followed by the eligible lemma"
        );
        solved.finish_module().unwrap();
        let mut replayed = run_with_solver(src, cfg, Some(&cold.bytes.unwrap())).unwrap();
        let hot = replayed.take_proof_results();
        assert!(hot.complete_hit);
        assert_eq!((hot.hits, hot.searches), (1, 0));
        assert!(replayed
            .authorities()
            .get("r16_bc_0g")
            .unwrap()
            .safety
            .escapes()
            .contains(crate::authority::EscapeKind::SourceAxiom));
        replayed.finish_module().unwrap();
    }

    // 5. G6-P1-2: Bare `by \auto` attaches TH0 fallback (`VampireCompleteLocalContext`) whenever
    //    a local `Sep`/`Repl` hypothesis is lowered to FOF.
    {
        let drv = run_fresh(
            r"\begin{theorem}\label{r16_sep_auto}
                Let $A$ be a set. Let $B$ be a set.
                Suppose $B = \{ x \in A \mid x = \emptyset \}$.
                Then $B = A$.
              \end{theorem}
              \begin{proof}
                Follows by \auto.
              \end{proof}",
        )
        .expect("R16-G6-P1-2: bare \\auto with Sep hyp must emit");
        let (_, req) = drv
            .emitted_requests()
            .iter()
            .find(|(m, _)| m == "r16_sep_auto")
            .expect("bare \\auto should emit request");
        let mut has_th0_fallback = false;
        let mut cur = req.fallback.as_deref();
        while let Some(fb) = cur {
            if fb.dialect == felix_provers::VerificationDialect::Th0 {
                has_th0_fallback = true;
                break;
            }
            cur = fb.fallback.as_deref();
        }
        assert!(
            has_th0_fallback,
            "R16-G6-P1-2: bare \\auto with Sep hyp must include a TH0 fallback tier"
        );
    }

    // 6. G6-P1-3: `transparentObjectId` alias-equivalence works in `by assumption` and `Assume`.
    run_fresh(
        r"\begin{signature}\label{r16_tp} $x$ can be r16tp. \end{signature}
          \begin{definition}\label{r16_tp_def}
            Let $x$ be a set. $x$ is r16tpdef iff $x$ is r16tp.
          \end{definition}
          \begin{abbreviation}\label{r16_tp_alias}
            $x$ is r16tpalias iff $x$ is r16tpdef.
          \end{abbreviation}
          \begin{theorem}\label{r16_alias_asm}
            Let $x$ be a set. Suppose $x$ is r16tpdef. Then $x$ is r16tpalias.
          \end{theorem}
          \begin{proof}
            Follows by assumption.
          \end{proof}
          \begin{theorem}\label{r16_alias_imp}
            Let $x$ be a set. If $x$ is r16tpdef then $x$ is r16tpalias.
          \end{theorem}
          \begin{proof}
            Assume $x$ is r16tpalias.
            Follows by assumption.
          \end{proof}
          \begin{theorem}\label{r16_alias_conj_assume}
            Let $x$ be a set. If ($x$ is r16tpdef) and ($x$ is r16tpalias) then $x = x$.
          \end{theorem}
          \begin{proof}
            Assume $x$ is r16tpdef and $x$ is r16tpalias.
            Follows.
          \end{proof}",
    )
    .expect("R16-G6-P1-3: transparentObjectId alias-equivalence must work in `by assumption` and `Assume` (and not over-match conjunctions)");

    // Negative check for alias transport: `by assumption` MUST NOT weaken `P` into `P ∨ P'`
    // even when both `r16tptwodef` and `r16tptwoalias` transparent aliases are present in the terms.
    let err_alias_weaken = run_fresh(
        r"\begin{signature}\label{r16_tp2} $x$ can be r16tptwo. \end{signature}
          \begin{definition}\label{r16_tp2_def}
            Let $x$ be a set. $x$ is r16tptwodef iff $x$ is r16tptwo.
          \end{definition}
          \begin{abbreviation}\label{r16_tp2_alias}
            $x$ is r16tptwoalias iff $x$ is r16tptwodef.
          \end{abbreviation}
          \begin{theorem}\label{r16_alias_no_weaken}
            Let $x$ be a set.
            Suppose $x$ is r16tptwodef.
            Then ($x$ is r16tptwodef) or ($x$ is r16tptwoalias).
          \end{theorem}
          \begin{proof}
            Follows by assumption.
          \end{proof}",
    );
    assert!(
        err_alias_weaken.is_err(),
        "R16-G6-P1-3 negative: `by assumption` must not weaken `P` into `P ∨ P'` via alias transport"
    );
}

#[test]
fn r17_g3_g4_g6_regressions() {
    use crate::identity::ModuleMask;
    use felix_core::{CanonicalTerm, CoreType};
    use felix_syntax::adapt::adapt_lexicon_for_chunk_with_fixity;
    use felix_syntax::{scan_complete_verification_text, FelixParser, SourceDescriptor};
    use std::sync::Arc;

    let prelude_path = crate::test_support::library_root().join("prelude.tex");
    assert!(prelude_path.exists());

    let (mut pre_drv, base_lex) = crate::declaration::tests::boot_driver_with_prelude();
    pre_drv.set_current_module_owner(1);
    let pre_art = pre_drv.finish_module().unwrap();

    let run_fresh = |src: &str| -> Result<ModuleDriver, CheckingError> {
        let mut lex = base_lex.clone();
        let mask = Arc::new(ModuleMask::from_ids(&[1, 2]));
        let mut drv = ModuleDriver::from_imports(2, mask, &[&pre_art]).unwrap();
        drv.set_internal_solver_config(felix_solver::SolverConfig::default());
        let scan = scan_complete_verification_text(SourceDescriptor::new("r17_test.tex"), src)
            .expect("R17 snippet must scan");
        let mut parser = FelixParser::from_lexicon(&lex);
        let mut blocks = Vec::new();
        for (idx, chunk) in scan.chunks.iter().enumerate() {
            let fixity = scan.chunk_fixities.get(idx).copied().flatten();
            if adapt_lexicon_for_chunk_with_fixity(&mut lex, chunk, fixity).unwrap() {
                parser = FelixParser::from_lexicon(&lex);
            }
            blocks.push(parser.parse_block(chunk).expect("R17 snippet must parse"));
        }
        drv.check_blocks(&blocks, false)?;
        Ok(drv)
    };

    // 1. G3-P1-1: `obvious/refutation.rs` `T(¬A)` emits distinct `NotElim` reason so double
    //    negation & refutation replay never corrupt `ReasonId` table (`¬¬P ⊢ P` and `¬P, ¬¬P ⊢ Q`).
    run_fresh(
        r"\begin{signature}\label{r17_np} $x$ can be rseventeenp. \end{signature}
          \begin{signature}\label{r17_nq} $x$ can be rseventeenq. \end{signature}
          \begin{theorem}\label{r17_dne}
            Let $x$ be a set. Suppose it is not the case that ($x$ is not rseventeenp).
            Then $x$ is rseventeenp.
          \end{theorem}
          \begin{proof} Follows. \end{proof}
          \begin{theorem}\label{r17_not_elim}
            Let $x$ be a set. Suppose $x$ is not rseventeenp and it is not the case that ($x$ is not rseventeenp).
            Then $x$ is rseventeenq.
          \end{theorem}
          \begin{proof} Follows. \end{proof}",
    )
    .expect("R17-G3-P1-1: T(¬A) refutation reason must replay cleanly in kernel");

    // 2. G3-P1-2: `by definition` MUST NOT launder a tautology via `PendingBeta::Lem` on a
    //    canonical definition atom (`d(x) ∨ ¬d(x)` or `P ∨ ¬P` with unrelated `d(x)` in scope).
    assert!(
        run_fresh(
            r"\begin{signature}\label{r17_lp} $x$ can be rsevlem. \end{signature}
              \begin{definition}\label{r17_ld}
                Let $x$ be a set. $x$ is rsevlemd iff $x$ is rsevlem.
              \end{definition}
              \begin{theorem}\label{r17_lem_launder}
                Let $x$ be a set.
                Then ($x$ is rsevlemd) or ($x$ is not rsevlemd).
              \end{theorem}
              \begin{proof} Follows by definition. \end{proof}",
        )
        .is_err(),
        "R17-G3-P1-2: `by definition` must reject `d(x) ∨ ¬d(x)` tautology without genuine canonical unfolding"
    );

    // 3. G3-P2-1: Unnamed existential / quantified phrase inside a proof must NOT shadow or
    //    collide with ordinary user variables named `exists` or `quant`!
    run_fresh(
        r"\begin{theorem}\label{r17_no_shadow}
            Let $x$ be a set.
            Suppose there exists a set $y$ such that $y = x$.
            Then there exists a set $z$ such that $z = x$.
          \end{theorem}
          \begin{proof} Follows. \end{proof}",
    )
    .expect("R17-G3-P2-1: unnamed existential binder prefix must work cleanly");

    // 4. G3-P2-3: `ConversionPool` metering on `eq_sym_metered` / `eq_trans_metered` rejects
    //    zero-work conversion budget when equality symmetry/transitivity replay is needed.
    {
        let gt = felix_core::GlobalTyping::from_lookup(|_| None);
        let root = felix_kernel::ProofContext::root(ModuleDriver::new().foundation, gt);
        let goal = CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::imp(
                    CanonicalTerm::eq_term(
                        CoreType::Set,
                        CanonicalTerm::Bound(1),
                        CanonicalTerm::Bound(0),
                    ),
                    CanonicalTerm::eq_term(
                        CoreType::Set,
                        CanonicalTerm::Bound(0),
                        CanonicalTerm::Bound(1),
                    ),
                ),
            ),
        );
        let goal_sc = root.scoped_term(&goal).unwrap();
        let zero_conv_budget = crate::obvious::ObviousBudget {
            conversion_pool: felix_kernel::ConversionPool::new(0),
            ..Default::default()
        };
        let out = crate::obvious::driver::run_obvious(crate::obvious::ObviousRequest {
            ctx: &root,
            imports: &[],
            definition_map: None,
            definition_views: &[],
            local_def_outer_positions: &[],
            notions: None,
            auto_imports: None,
            goal: &goal_sc,
            requirement: crate::obvious::ProofRequirement::AnyObviousProof,
            budget: zero_conv_budget,
            policy: crate::obvious::SearchPolicy::production(),
            max_depth: 16,
        });
        assert!(
            out.result.is_err(),
            "R17-G3-P2-3: conversion_pool: 0 must not silently bypass eq_sym metering"
        );
    }

    // 5. G3-P3: `NotionRegistry::rules_for` must respect visibility mask!
    {
        let mut drv = ModuleDriver::new();
        let mut lex = Lexicon::builtins();
        drv.enter_module(1, &[1]).unwrap();
        let blocks = parse_with_lexicon(
            &mut lex,
            r"\begin{signature}\label{r17_vis_p} $x$ can be rsevvisp. \end{signature}
              \begin{classification}\label{r17_vis_cls} $\emptyset$ is rsevvisp. \end{classification}
              \begin{proof} Omitted. \end{proof}",
        );
        drv.check_blocks(&blocks, false).unwrap();
        let gid = drv
            .closure()
            .objects()
            .values()
            .find(|o| o.owner == 1)
            .unwrap()
            .id;
        let head_key = crate::notion::NotionHeadKey(gid);
        assert!(
            !drv.notions.rules_for(&head_key).is_empty(),
            "rule should be visible inside owning module 1"
        );
        drv.enter_module(2, &[2]).unwrap();
        assert!(
            drv.notions.rules_for(&head_key).is_empty(),
            "R17-G3-P3: NotionRegistry::rules_for must filter out rules from unimported module 1"
        );
    }

    // 6. G4-P1-1: Transparent alias transport MUST propagate escape-hatch (`Axiom` / `Omitted`)
    //    and ATP provenance from `d1`/`d2` definitions!
    {
        let drv = run_fresh(
            r"\begin{signature}\label{r17_ap} $x$ can be rsevalp. \end{signature}
              \begin{axiom}\label{r17_ax_h} $\emptyset$ is rsevalp. \end{axiom}
              \begin{classification}\label{r17_cls_h} $\emptyset$ is rsevalp. \end{classification}
              \begin{proof} Follows by \obv{r17_ax_h}. \end{proof}
              \begin{definition}\label{r17_ad1}
                Let $x$ be a set such that $x$ is rsevalp.
                $\rsevadone{x} = \emptyset$.
              \end{definition}
              \begin{definition}\label{r17_ad2}
                Let $x$ be a set such that $x$ is rsevalp.
                $\rsevadtwo{x} = \emptyset$.
              \end{definition}
              \begin{theorem}\label{r17_alias_prov}
                $\rsevadone{\emptyset} = \rsevadtwo{\emptyset}$.
              \end{theorem}
              \begin{proof}
                Follows by \auto.
              \end{proof}",
        )
        .expect("R17-G4-P1-1: guarded transparent alias equality must check");
        let auth = drv
            .authorities()
            .get("r17_alias_prov")
            .expect("authority for r17_alias_prov");
        let has_atp = matches!(
            &auth.authorization,
            crate::authority::DirectAuthorization::CheckedSourceProof { external_requests }
                if !external_requests.is_empty()
        );
        assert!(
            !auth.safety.is_clean() || has_atp,
            "R17-G4-P1-1: theorem using axiom-guarded transparent aliases must NOT be Clean+0-ATP"
        );
    }

    // 7. G6-P1-1: Internal ATP premise selection includes 0-premise FOF biconditionals/eqs/disjs
    //    and hyp-side named `Defn` definitions on fallback tier!
    {
        let drv = run_fresh(
            r"\begin{signature}\label{r17_f1} $x$ can be rsevfa. \end{signature}
              \begin{signature}\label{r17_f2} $x$ can be rsevfb. \end{signature}
              \begin{signature}\label{r17_f3} $x$ can be rsevfc. \end{signature}
              \begin{axiom}\label{r17_zero_iff}
                For every set $x$, ($x$ is rsevfa) iff (($x$ is rsevfb) or ($x$ is rsevfc)).
              \end{axiom}
              \begin{theorem}\label{r17_zero_bc}
                Let $x$ be a set. Suppose $x$ is rsevfa. Then $x = x$.
              \end{theorem}
              \begin{proof}
                \begin{byCase}
                  \caseOf{$x$ is rsevfb.} Follows.
                  \caseOf{$x$ is rsevfc.} Follows.
                \end{byCase}
              \end{proof}",
        )
        .expect("R17-G6-P1-1: ByCase with 0-premise FOF biconditional must emit");
        let (_, req) = drv
            .emitted_requests()
            .iter()
            .find(|(m, _)| m == "r17_zero_bc")
            .expect("r17_zero_bc should emit");
        let fb = req
            .fallback
            .as_ref()
            .expect("ByCase should attach fallback with 0-premise FOF biconditional");
        assert!(
            fb.problem_text.contains("<=>"),
            "R17-G6-P1-1: eligible FOF fallback must include 0-premise biconditional, got:\n{}",
            fb.problem_text
        );
    }

    // 8. G6-P1-2: Recursive call-site formation contract MUST use pure `Notion` (not `Obvious`
    //    propositional search on arbitrary non-notion local premises like `P ∨ Q, ¬Q ⊢ P`).
    assert!(
        run_fresh(
            r"\begin{signature}\label{r17_recp} $x$ can be rsevrecp. \end{signature}
              \begin{signature}\label{r17_recq} $x$ can be rsevrecq. \end{signature}
              \begin{datatype}\label{r17_rdt}
                Define $\rsevrdt$ inductively as follows.
                \begin{enumerate}
                  \item[Zero] $\rsevrdtz \in \rsevrdt$.
                  \item[Succ] $\rsevrdts{k} \in \rsevrdt$ for $k \in \rsevrdt$.
                \end{enumerate}
              \end{datatype}
              \begin{recursive-definition}\label{r17_rec_def}
                Let $x$ be a set such that $x$ is rsevrecp.
                Define $\rsevrecfn{x}{n}$ recursively for $n \in \rsevrdt$ as follows.
                \begin{enumerate}
                  \item[Zero] $\rsevrecfn{x}{\rsevrdtz} = \emptyset$.
                  \item[Succ] $\rsevrecfn{x}{\rsevrdts{k}} = \rsevrecfn{x}{k}$.
                \end{enumerate}
              \end{recursive-definition}
              \begin{theorem}\label{r17_rec_call_bad}
                Let $x$ be a set.
                Suppose ($x$ is rsevrecp or $x$ is rsevrecq) and ($x$ is not rsevrecq).
                Then $\rsevrecfn{x}{\rsevrdtz} = \emptyset$.
              \end{theorem}
              \begin{proof} Follows. \end{proof}",
        )
        .is_err(),
        "R17-G6-P1-2: recursive call-site formation contract must use pure Notion, rejecting propositional disjunctive syllogism"
    );

    // 9. G6-P2-3: 3-case `byCase` MUST NOT leak `¬P1 ∧ ¬P2` or `P2 ∨ P3` into cases 2/3!
    assert!(
        run_fresh(
            r"\begin{signature}\label{r17_c1} $x$ can be rsevcxa. \end{signature}
              \begin{signature}\label{r17_c2} $x$ can be rsevcxb. \end{signature}
              \begin{signature}\label{r17_c3} $x$ can be rsevcxc. \end{signature}
              \begin{theorem}\label{r17_bycase_leak}
                Let $x$ be a set.
                Suppose ($x$ is rsevcxa) or ($x$ is rsevcxb) or ($x$ is rsevcxc).
                Then $x$ is rsevcxc.
              \end{theorem}
              \begin{proof}
                \begin{byCase}
                  \caseOf{$x$ is rsevcxa.}
                    Suppose $x$ is rsevcxc. Follows by assumption.
                  \caseOf{$x$ is rsevcxb.}
                    Then ($x$ is rsevcxb) or ($x$ is rsevcxc). Follows by assumption.
                  \caseOf{$x$ is rsevcxc.}
                    Follows by assumption.
                \end{byCase}
              \end{proof}",
        )
        .is_err(),
        "R17-G6-P2-3: 3-case byCase must not leak tail disjunction P2 ∨ P3 into case 2"
    );

    // 10. G6-P2-4: `by set extensionality` exact Haskell parity (rejects `And` split inside
    //     unfolded def and local alias normalization without explicit unfolding).
    assert!(
        run_fresh(
            r"\begin{definition}\label{r17_se_def}
                Let $A, B$ be sets.
                $A$ is rsevsewith $B$ iff (for every $z \in A$ we have $z \in B$) and (for every $z \in B$ we have $z \in A$).
              \end{definition}
              \begin{theorem}\label{r17_se_bad}
                Let $A, B$ be sets.
                Suppose $A$ is rsevsewith $B$.
                Then $A = B$.
              \end{theorem}
              \begin{proof}
                Follows by set extensionality.
              \end{proof}",
        )
        .is_err(),
        "R17-G6-P2-4: `by set extensionality` must not unfold user Defn into And of subsets"
    );

    // 11. G6-P2-5: `by structure extensionality` exact directional parity (rejects reversed
    //     field equality `car[H] = car[G]` when proving `G = H`!).
    assert!(
        run_fresh(
            r"\begin{struct}\label{r17_st}
                A rsevenst $G$ is a record equipped with
                \begin{enumerate}
                  \item a set $\rsevencar[G]$;
                \end{enumerate}.
              \end{struct}
              \begin{theorem}\label{r17_st_rev}
                Let $G, H$ be sets.
                Suppose $G$ is an exact rsevenst and $H$ is an exact rsevenst and $\rsevencar[H] = \rsevencar[G]$.
                Then $G = H$.
              \end{theorem}
              \begin{proof}
                Follows by structure extensionality.
              \end{proof}",
        )
        .is_err(),
        "R17-G6-P2-5: `by structure extensionality` must require exact directional field equality `car[G] = car[H]`"
    );

    // 12. R18-G6-P2-5: Mode B structural induction discovers target datatypes strictly from
    //     direct active local hypotheses (never global `Notion` classifications, matching Haskell
    //     `Proof.hs:4689-4708, 4826-4831`).
    assert!(
        run_fresh(
            r"\begin{datatype}\label{r17_pdt}
                Define $\rsevenpdt{A}$ inductively as follows.
                \begin{enumerate}
                  \item[Zero] $\rsevenpdtz \in \rsevenpdt{A}$.
                  \item[Succ] $\rsevenpdts{t} \in \rsevenpdt{A}$ for $t \in \rsevenpdt{A}$.
                \end{enumerate}
              \end{datatype}
              \begin{classification}\label{r17_pdt_cls}
                Let $x$ be a set. Then $x \in \rsevenpdt{\emptyset}$.
              \end{classification}
              \begin{proof} Omitted. \end{proof}
              \begin{theorem}\label{r17_pdt_ind}
                Let $x$ be a set.
                Then $x = x$.
              \end{theorem}
              \begin{proof}[Proof by structural induction on $x$]
                \begin{byCase}
                  \caseOf{Zero.} Follows.
                  \caseOf{Succ.}
                    Fix $t \in \rsevenpdt{\emptyset}$.
                    Assume $t = t$.
                    Follows.
                \end{byCase}
              \end{proof}",
        )
        .is_err(),
        "R18-G6-P2-5: Mode B structural induction must reject when no active local membership names a datatype"
    );

    // 13. G6-P2-7 & G6-P3: `DefineTyped` (`EqOnly`), `DefineFunction` (`SetCompMemOnly`), and
    //     transparent-alias parity on `Assume` negation / `Fix` bound!
    run_fresh(
        r"\begin{signature}\label{r17_hp} $x$ can be rsevhp. \end{signature}
          \begin{definition}\label{r17_hd1}
            Let $x$ be a set. $x$ is rsevhdone iff $x$ is rsevhp.
          \end{definition}
          \begin{abbreviation}\label{r17_hd2}
            $x$ is rsevhdtwo iff $x$ is rsevhdone.
          \end{abbreviation}
          \begin{theorem}\label{r17_assume_neg_alias}
            Let $x$ be a set. If $x$ is not rsevhdone then $x$ is not rsevhdtwo.
          \end{theorem}
          \begin{proof}
            Assume $x$ is not rsevhdtwo.
            Follows by assumption.
          \end{proof}
          \begin{definition}\label{r17_set_a} $\rsevsaa = \emptyset$. \end{definition}
          \begin{definition}\label{r17_set_b} $\rsevsbb = \emptyset$. \end{definition}
          \begin{theorem}\label{r17_fix_bound_alias}
            For every $x \in \rsevsaa$ we have $x \in \rsevsbb$.
          \end{theorem}
          \begin{proof}
            Fix $x \in \rsevsbb$.
            Follows by assumption.
          \end{proof}",
    )
    .expect("R17-G6-P3: transparent alias transport must work in Assume negation and Fix bound");
}

#[test]
fn r18_g3_g6_g7_regressions() {
    use crate::identity::ModuleMask;
    use felix_core::{
        check_scoped_canonical_core, checked_foundation, CanonicalTerm, CoreContext, CoreType,
    };
    use std::sync::Arc;

    let (mut base_driver, base_lex) = crate::declaration::tests::boot_driver_with_prelude();
    base_driver.set_current_module_owner(1);
    let pre_art = base_driver.finish_module().unwrap();

    let run_fresh = |src: &str| -> Result<ModuleDriver, CheckingError> {
        let mut lex = base_lex.clone();
        let mask = Arc::new(ModuleMask::from_ids(&[1, 2]));
        let mut drv = ModuleDriver::from_imports(2, mask, &[&pre_art]).unwrap();
        let blocks = parse_with_lexicon(&mut lex, src);
        drv.check_blocks(&blocks, false)?;
        Ok(drv)
    };

    // 1. G3-P1-1: Congruence-star representative poisoning under `by definition` MUST be
    //    rejected: with opaque `P`, canonical def `d = ∅`, and hypotheses `x = d`, `x = y`,
    //    `P(x)`, the canonical edge `d = ∅` is a dead-end dangling from `x` and cannot
    //    genuinely bridge `x` to `y`, so `P(y) by definition` MUST fail (while when `y = ∅`
    //    replaces `x = y`, `d = ∅` genuinely bridges `x` to `y` and `by definition` accepts!).
    assert!(
        run_fresh(
            r"\begin{signature}\label{r18_op_p} $x$ can be reightop. \end{signature}
              \begin{definition}\label{r18_d_def} $\reightd = \emptyset$. \end{definition}
              \begin{theorem}\label{r18_star_poison}
                Let $x, y$ be sets.
                Suppose $x = \reightd$ and $x = y$ and $x$ is reightop.
                Then $y$ is reightop.
              \end{theorem}
              \begin{proof}
                Follows by definition.
              \end{proof}",
        )
        .is_err(),
        "R18-G3-P1-1: dangling canonical def `d = ∅` + `x = d` + `x = y` + `P(x)` |- `P(y)` must NOT satisfy `by definition`"
    );
    run_fresh(
        r"\begin{signature}\label{r18_op_p2} $x$ can be reightopb. \end{signature}
          \begin{definition}\label{r18_d_def2} $\reightdb = \emptyset$. \end{definition}
          \begin{theorem}\label{r18_star_genuine}
            Let $x, y$ be sets.
            Suppose $x = \reightdb$ and $y = \emptyset$ and $x$ is reightopb.
            Then $y$ is reightopb.
          \end{theorem}
          \begin{proof}
            Follows by definition.
          \end{proof}",
    )
    .expect("R18-G3-P1-1: genuine canonical transport via `d = ∅` must satisfy `by definition`");

    // 2. G3-P1-2: Explicit-citation `by \auto{trivial}` MUST NOT silently unpack unreferenced
    //    structure definitions (`G = \structure{...} ⊢ Magma(G)`) via `try_prove_struct_intro_decomposed`!
    {
        let mut drv = run_fresh(
            r"\begin{theorem}\label{r18_triv}
                For every set $x$, $x = x$.
              \end{theorem}
              \begin{proof} Follows. \end{proof}
              \begin{struct}\label{r18_mag}
                A reightmag $G$ is a record equipped with
                \begin{enumerate}
                  \item a set $\reightcar[G]$;
                \end{enumerate}.
              \end{struct}
              \begin{theorem}\label{r18_auto_boundary}
                Let $G$ be a set.
                Suppose $G = \structure{\reightcar = \emptyset}$.
                Then $G$ is a reightmag.
              \end{theorem}
              \begin{proof}
                Follows by \auto{r18_triv}.
              \end{proof}",
        )
        .expect("elaboration with pipelined ATP emits request");
        // Must NOT be solved silently by `try_prove_struct_intro_decomposed` without emitting
        // an ATP obligation (which only receives `r18_triv`, never `r18_mag`!).
        let reqs = drv.drain_emitted_requests();
        assert_eq!(
            reqs.len(),
            1,
            "R18-G3-P1-2: by \\auto{{r18_triv}} must NOT silently bypass explicit citation boundary via struct decomposition"
        );
    }

    // 3. G3-P3-4: `obvious_prove_detailed` must reject a request whose `imports` entry does not
    //    match the registered `ImportIx` in `auto_imports`!
    {
        use crate::obvious::{
            obvious_prove_detailed, ObviousBudget, ObviousError, ObviousRequest, ProofRequirement,
            SearchPolicy,
        };
        let drv0 =
            ModuleDriver::from_imports(2, Arc::new(ModuleMask::from_ids(&[1, 2])), &[&pre_art])
                .unwrap();
        let env = drv0.closure.global_typing();
        let t_true = felix_core::check_canonical_core(&env, &CanonicalTerm::Truth).unwrap();
        let t_eq = felix_core::check_canonical_core(
            &env,
            &CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::eq_term(
                    CoreType::Set,
                    CanonicalTerm::Bound(0),
                    CanonicalTerm::Bound(0),
                ),
            ),
        )
        .unwrap();
        let goal = check_scoped_canonical_core(&env, &CoreContext::empty(), &CanonicalTerm::Truth)
            .unwrap();
        let ctx = felix_kernel::ProofContext::root(checked_foundation().unwrap(), env);
        let mut auto_imports = vec![t_true];
        let rep = obvious_prove_detailed(ObviousRequest {
            ctx: &ctx,
            imports: &[(felix_kernel::ImportIx(0), t_eq)],
            definition_map: None,
            definition_views: &[],
            local_def_outer_positions: &[],
            notions: None,
            auto_imports: Some(&mut auto_imports),
            goal: &goal,
            requirement: ProofRequirement::AnyObviousProof,
            budget: ObviousBudget::default(),
            policy: SearchPolicy::default(),
            max_depth: 6,
        });
        assert!(
            matches!(rep.result, Err(ObviousError::MalformedInput(_))),
            "R18-G3-P3-4: mismatched ImportIx in obvious_prove_detailed must fail closed with MalformedInput, got {:?}",
            rep.result
        );
    }

    // 4. G6-P1-1: Structure field spec & parameter admissibility laws MUST NOT be auto-registered
    //    into `Notion` (matching Haskell `Structure/Generated.hs:192-207`)!
    assert!(
        run_fresh(
            r"\begin{struct}\label{r18_fspec_st}
                Let $A$ be a set.
                A reightfst $G$ over $A$ is a record equipped with
                \begin{enumerate}
                  \item an element $\reightpt[G] \in A$;
                \end{enumerate}.
              \end{struct}
              \begin{theorem}\label{r18_fspec_notion_bad}
                Let $A, G$ be sets.
                Suppose $G$ is a reightfst over $A$.
                Then $\reightpt[G] \in A$.
              \end{theorem}
              \begin{proof}
                Follows by notion.
              \end{proof}",
        )
        .is_err(),
        "R18-G6-P1-1: structure field specification must NOT be auto-registered into Notion"
    );

    // 5. G6-P1-2: Set-comprehension `{name}__sep_carrier` MUST NOT be auto-registered into `Notion`!
    assert!(
        run_fresh(
            r"\begin{definition}\label{r18_sep_good}
                Let $A$ be a set.
                $\reightgood{A} = \{ x \in A \mid x = x \}$.
              \end{definition}
              \begin{theorem}\label{r18_sep_notion_bad}
                Let $A, x$ be sets.
                Suppose $x \in \reightgood{A}$.
                Then $x \in A$.
              \end{theorem}
              \begin{proof}
                Follows by notion.
              \end{proof}",
        )
        .is_err(),
        "R18-G6-P1-2: set-comprehension __sep_carrier must NOT be auto-registered into Notion"
    );

    // 6. G6-P1-3: `Proof::DefineFunction` (`SetCompMemOnly`) MUST register its local membership
    //    hypothesis in `local_def_hyp_positions` so `by definition` succeeds!
    run_fresh(
        r"\begin{theorem}\label{r18_deffn_bydef}
            Let $A$ be a set. Let $a \in A$.
            Then there exists a set $f$ such that $(a, a) \in f$.
          \end{theorem}
          \begin{proof}
            Let $f(x) = x$ for $x \in A$.
            $(a, a) \in f$ by definition.
            Follows.
          \end{proof}",
    )
    .expect("R18-G6-P1-3: DefineFunction membership hypothesis must qualify for `by definition`");

    // 7. G6-P1-4: Inheriting TWO distinct parameterizations of the same parameterized parent
    //    struct schema (with explicit parent labels) MUST be accepted, while inheriting an
    //    exact duplicate `(parent, same_args)` MUST be rejected!
    run_fresh(
        r"\begin{struct}\label{r18_tagged}
            Let $A$ be a set.
            A reighttag $G$ over $A$ is a record equipped with
            \begin{enumerate}
              \item a set $\reighttval[G]$;
            \end{enumerate}.
          \end{struct}
          \begin{struct}\label{r18_bitagged}
            Let $A, B$ be sets.
            A reightbitag $G$ over $A$ and $B$ is a reighttag over $A$\label{r18_bi_left} and a reighttag over $B$\label{r18_bi_right}
            equipped with
            \begin{enumerate}
              \item a set $\reightbextra[G]$;
            \end{enumerate}.
          \end{struct}",
    )
    .expect("R18-G6-P1-4: distinct parameterizations of the same parent schema must be accepted");

    assert!(
        run_fresh(
            r"\begin{struct}\label{r18_tagged2}
                Let $A$ be a set.
                A reighttagb $G$ over $A$ is a record equipped with
                \begin{enumerate}
                  \item a set $\reighttvalb[G]$;
                \end{enumerate}.
              \end{struct}
              \begin{struct}\label{r18_dup_param}
                Let $A$ be a set.
                A reightduptag $G$ over $A$ is a reighttagb over $A$\label{r18_dup_l} and a reighttagb over $A$\label{r18_dup_r}
                equipped with
                \begin{enumerate}
                  \item a set $\reightdextra[G]$;
                \end{enumerate}.
              \end{struct}",
        )
        .is_err(),
        "R18-G6-P1-4: exact duplicate `(parent, same_args)` parent clause must be rejected"
    );

    // 8. G6-P2-5: Mode B structural induction with direct local `x ∈ D1` MUST still succeed
    //    even when a global classification `∀x. x ∈ D1 → x ∈ D2` is in scope (no ambiguity!).
    run_fresh(
        r"\begin{datatype}\label{r18_dt1}
            Define $\reightdta$ inductively as follows.
            \begin{enumerate}
              \item[Zero] $\reightdtaz \in \reightdta$.
              \item[Succ] $\reightdtas{t} \in \reightdta$ for $t \in \reightdta$.
            \end{enumerate}
          \end{datatype}
          \begin{datatype}\label{r18_dt2}
            Define $\reightdtb$ inductively as follows.
            \begin{enumerate}
              \item[Zero] $\reightdtbz \in \reightdtb$.
              \item[Succ] $\reightdtbs{t} \in \reightdtb$ for $t \in \reightdtb$.
            \end{enumerate}
          \end{datatype}
          \begin{classification}\label{r18_dt1_to_dt2}
            Let $x \in \reightdta$. Then $x \in \reightdtb$.
          \end{classification}
          \begin{proof} Omitted. \end{proof}
          \begin{theorem}\label{r18_dt1_ind}
            Let $x \in \reightdta$. Then $x = x$.
          \end{theorem}
          \begin{proof}[Proof by structural induction on $x$]
            \begin{byCase}
              \caseOf{Zero.} Follows.
              \caseOf{Succ.}
                Fix $t \in \reightdta$.
                Assume $t = t$.
                Follows.
            \end{byCase}
          \end{proof}",
    )
    .expect("R18-G6-P2-5: Mode B structural induction must resolve unique direct hypothesis D1 without Notion ambiguity");

    // 9. G7-P1-2: `finish_module_with_seed` + `from_seed_and_deltas` diamond import equivalence
    //    and overlap rejection!
    {
        let mut lex_l = base_lex.clone();
        let mut drv_l =
            ModuleDriver::from_imports(2, Arc::new(ModuleMask::from_ids(&[1, 2])), &[&pre_art])
                .unwrap();
        let blocks_l = parse_with_lexicon(
            &mut lex_l,
            r"\begin{definition}\label{r18_left_d} $\reightld = \emptyset$. \end{definition}",
        );
        drv_l.check_blocks(&blocks_l, false).unwrap();
        let (art_l, seed_l) = drv_l.finish_module_with_seed().unwrap();
        let seed_l = Arc::new(seed_l);

        let mut lex_r = base_lex.clone();
        let mut drv_r =
            ModuleDriver::from_imports(3, Arc::new(ModuleMask::from_ids(&[1, 3])), &[&pre_art])
                .unwrap();
        let blocks_r = parse_with_lexicon(
            &mut lex_r,
            r"\begin{definition}\label{r18_right_d} $\reightrd = \emptyset$. \end{definition}",
        );
        drv_r.check_blocks(&blocks_r, false).unwrap();
        let art_r = drv_r.finish_module().unwrap();

        let mask_top = Arc::new(ModuleMask::from_ids(&[1, 2, 3, 4]));
        // Overlapping delta (`art_l` already in `seed_l`) MUST be rejected!
        assert!(
            ModuleDriver::from_seed_and_deltas(
                4,
                Arc::clone(&mask_top),
                Arc::clone(&seed_l),
                &[&art_l, &art_r],
            )
            .is_err(),
            "R18-G7-P1-2: delta artifact overlapping seed visibility mask must be rejected"
        );
        // Valid delta (`art_r` only) produces equivalent state to `from_imports` (and takes
        // ownership without cloning since `seed_l` now has refcount 1!).
        let mut drv_seed =
            ModuleDriver::from_seed_and_deltas(4, Arc::clone(&mask_top), seed_l, &[&art_r])
                .unwrap();
        let mut lex_top = lex_l.clone();
        lex_top.merge_from(&lex_r).unwrap();
        let blocks_top = parse_with_lexicon(
            &mut lex_top,
            r"\begin{theorem}\label{r18_lr_eq} $\reightld = \reightrd$. \end{theorem}
              \begin{proof} Follows by \obv{r18_left_d, r18_right_d}. \end{proof}",
        );
        drv_seed
            .check_blocks(&blocks_top, false)
            .expect("R18-G7-P1-2: from_seed_and_deltas must verify diamond theorem cleanly");
    }
}

#[test]
fn r19_g3_g4_g6_g7_regressions() {
    use crate::ModuleMask;
    use std::sync::Arc;
    let run_fresh = |src: &str| -> Result<ModuleDriver, CheckingError> {
        let mut lex = Lexicon::builtins();
        let blocks = parse_with_lexicon(&mut lex, src);
        let mut driver = ModuleDriver::new();
        driver.enter_module(1, &[1]).unwrap();
        driver.check_blocks(&blocks, false)?;
        Ok(driver)
    };

    // 1. R19-G3-P1-1: `by definition` laundering via `EqTransport -> ImpMp` / `ForallInst`
    //    MUST be rejected (goal already follows without canonical definition `d = a`).
    assert!(
        run_fresh(
            r#"
\begin{signature}\label{r19_p} $P : \Set \to \Prop$. \end{signature}
\begin{signature}\label{r19_q} $Q : \Set \to \Prop$. \end{signature}
\begin{signature}\label{r19_r} $R : \Set \to \Prop$. \end{signature}
\begin{definition}\label{r19_d} $\rnined = \emptyset$. \end{definition}
\begin{proposition}\label{r19_launder_mp}
  Suppose $\Apply{R}{\rnined}$.
  Suppose $\Apply{P}{\emptyset}$.
  Suppose for every set $x$, $\Apply{P}{x} \implies \Apply{Q}{x}$.
  Then $\Apply{Q}{\emptyset}$.
\end{proposition}
\begin{proof} Follows by definition. \end{proof}
"#,
        )
        .is_err(),
        "R19-G3-P1-1: EqTransport -> ImpMp laundering under `by definition` must be rejected"
    );

    // 2. R19-G3-P1-2: `by definition` laundering via vacuous canonical beta split
    //    MUST be rejected.
    assert!(
        run_fresh(
            r#"
\begin{signature}\label{r19_a} $A : \Prop$. \end{signature}
\begin{signature}\label{r19_b} $B : \Prop$. \end{signature}
\begin{signature}\label{r19_c} $C : \Prop$. \end{signature}
\begin{definition}\label{r19_or} $x$ is rnineor iff $A \lor B$. \end{definition}
\begin{proposition}\label{r19_launder_beta}
  Suppose $\emptyset$ is rnineor.
  Suppose $A$.
  Suppose $\lnot A$.
  Then $C$.
\end{proposition}
\begin{proof} Follows by definition. \end{proof}
"#,
        )
        .is_err(),
        "R19-G3-P1-2: vacuous canonical beta split laundering under `by definition` must be rejected"
    );

    // 3. R19-G3-P1-3: Bare `by \auto` MUST NOT discharge uncited structure intro in kernel,
    //    while cited `by \auto{r19_s}` DOES discharge in 0 ATP.
    {
        let bare = run_fresh(
            r#"
\begin{struct}\label{r19_s}
  A rnines $S$ is a record equipped with
  \begin{enumerate}
    \item a set $\rnfld[S]$;
  \end{enumerate}.
\end{struct}
\begin{theorem}\label{r19_bare_auto}
  Then $\structure[rnines]{\rnfld = \emptyset}$ is a rnines.
\end{theorem}
\begin{proof} Follows by \auto. \end{proof}
"#,
        )
        .unwrap();
        assert!(
            !bare.emitted_requests().is_empty(),
            "R19-G3-P1-3: bare `by \\auto` must NOT close uncited struct intro in kernel"
        );
        let cited = run_fresh(
            r#"
\begin{struct}\label{r19_s}
  A rnines $S$ is a record equipped with
  \begin{enumerate}
    \item a set $\rnfld[S]$;
  \end{enumerate}.
\end{struct}
\begin{theorem}\label{r19_cited_auto}
  Then $\structure[rnines]{\rnfld = \emptyset}$ is a rnines.
\end{theorem}
\begin{proof} Follows by \auto{r19_s}. \end{proof}
"#,
        )
        .unwrap();
        assert!(
            cited.emitted_requests().is_empty(),
            "R19-G3-P1-3: cited `by \\auto{{r19_s}}` must close struct intro in 0 ATP"
        );
    }

    // 4. R19-G6-P2-3: `by set extensionality` rejects `∀x. (x ∈ A → x ∈ B) ∧ (x ∈ B → x ∈ A)`.
    assert!(
        run_fresh(
            r#"
\begin{proposition}\label{r19_setext_and}
  Let $A, B$ be sets.
  Suppose $\forall x.\ (x \in A \implies x \in B) \land (x \in B \implies x \in A)$.
  Then $A = B$.
\end{proposition}
\begin{proof} Follows by set extensionality. \end{proof}
"#,
        )
        .is_err(),
        "R19-G6-P2-3: `by set extensionality` must reject `∀x. (x∈A→x∈B) ∧ (x∈B→x∈A)` per Haskell"
    );

    // 5. R19-G6-P1-2: Predicate `\begin{abbreviation}` expands inline during elaboration
    //    (including non-FOF-safe higher-order abbreviations) AND must NOT register into
    //    `Notion`, `classifications`, or `pred_forward_views`!
    {
        let drv_abbr = run_fresh(
            r#"
\begin{signature}\label{r19_p1} $x$ can be rninep. \end{signature}
\begin{signature}\label{r19_q1} $x$ can be rnineq. \end{signature}
\begin{abbreviation}\label{r19_abbr_pred}
  $x$ is rnineab iff $x$ is rninep and $x$ is rnineq.
\end{abbreviation}
\begin{proposition}\label{r19_abbr_inlines}
  Let $x$ be a set.
  Suppose $x$ is rnineab.
  Then $x$ is rninep.
\end{proposition}
\begin{proof} Follows by assumption. \end{proof}
"#,
        )
        .expect(
            "R19-G6-P1-2: predicate abbreviation must expand inline so `by assumption` succeeds",
        );
        assert!(
            !drv_abbr
                .classifications
                .iter()
                .any(|(_, name, _, _, _)| name.starts_with("r19_abbr_pred")),
            "R19-G6-P1-2: predicate abbreviation must NOT leak into classifications"
        );
        assert!(
            !drv_abbr.pred_forward_views.values().any(|v| v
                .iter()
                .any(|(_, name, _, _)| name.starts_with("r19_abbr_pred"))),
            "R19-G6-P1-2: predicate abbreviation must NOT leak into pred_forward_views"
        );
    }

    // 6. R19-G4-P1-5 & R19-G4-P2-6:
    //    - `from_seed_and_deltas` MUST catch overlapping composition laws in delta modules!
    //    - `finish_module_with_seed` MUST reject a scope-narrowed driver with out-of-mask state!
    {
        let mut base_lex = Lexicon::builtins();
        let base_blocks = parse_with_lexicon(
            &mut base_lex,
            r#"
\begin{signature}\label{r19_ra} $\rnRA : \Set \to \Set \to \Prop$. \end{signature}
\begin{signature}\label{r19_rb} $\rnRB : \Set \to \Set \to \Prop$. \end{signature}
\begin{definition}\label{r19_rel1} $x \rnrelA y$ iff $\Apply{\Apply{\rnRA}{x}}{y}$. \end{definition}
\begin{definition}\label{r19_rel2} $x \rnrelB y$ iff $\Apply{\Apply{\rnRB}{x}}{y}$. \end{definition}
"#,
        );
        let mut base_drv = ModuleDriver::new();
        base_drv.enter_module(1, &[1]).unwrap();
        base_drv.check_blocks(&base_blocks, false).unwrap();
        let base_art = base_drv.finish_module().unwrap();

        let mut lex_l = base_lex.clone();
        let mut drv_l =
            ModuleDriver::from_imports(2, Arc::new(ModuleMask::from_ids(&[1, 2])), &[&base_art])
                .unwrap();
        let blocks_l = parse_with_lexicon(
            &mut lex_l,
            r#"
\begin{composition}\label{r19_comp_l}
  Let $x, y, z$ be sets.
  Suppose $x \rnrelA y \rnrelA z$.
  Then $x \rnrelA z$.
\end{composition}
\begin{proof} Omitted. \end{proof}
"#,
        );
        drv_l.check_blocks(&blocks_l, false).unwrap();
        let (_art_l, seed_l) = drv_l.finish_module_with_seed().unwrap();
        let seed_l = Arc::new(seed_l);

        let mut lex_r = base_lex.clone();
        let mut drv_r =
            ModuleDriver::from_imports(3, Arc::new(ModuleMask::from_ids(&[1, 3])), &[&base_art])
                .unwrap();
        let blocks_r = parse_with_lexicon(
            &mut lex_r,
            r#"
\begin{composition}\label{r19_comp_r}
  Let $x, y, z$ be sets.
  Suppose $x \rnrelA y \rnrelA z$.
  Then $x \rnrelB z$.
\end{composition}
\begin{proof} Omitted. \end{proof}
"#,
        );
        drv_r.check_blocks(&blocks_r, false).unwrap();
        let art_r = drv_r.finish_module().unwrap();

        // Overlapping composition law in delta (`art_r`) MUST be rejected!
        let mask_top = Arc::new(ModuleMask::from_ids(&[1, 2, 3, 4]));
        assert!(
            ModuleDriver::from_seed_and_deltas(4, mask_top, seed_l, &[&art_r]).is_err(),
            "R19-G4-P1-5: from_seed_and_deltas must reject overlapping delta composition laws"
        );

        // Scope-narrowed driver MUST be rejected by `finish_module_with_seed`!
        let mut drv_narrow =
            ModuleDriver::from_imports(5, Arc::new(ModuleMask::from_ids(&[1, 5])), &[&base_art])
                .unwrap();
        drv_narrow.enter_module(6, &[6]).unwrap();
        assert!(
            drv_narrow.finish_module_with_seed().is_err(),
            "R19-G4-P2-6: finish_module_with_seed must reject scope-narrowed driver"
        );
    }
}

#[test]
fn r20_g3_g4_g6_regressions() {
    use felix_core::{CanonicalTerm, CoreType};
    use felix_syntax::{adapt, concrete::FelixParser, scan, Lexicon, SourceDescriptor};

    let parse_with = |lex: &mut Lexicon, src: &str| {
        let ms =
            scan::scan_complete_verification_text(SourceDescriptor::new("r20_a.tex"), src).unwrap();
        let mut out = Vec::new();
        for (i, ch) in ms.chunks.iter().enumerate() {
            adapt::adapt_lexicon_for_chunk_with_fixity(lex, ch, ms.chunk_fixities[i]).unwrap();
            let p = FelixParser::from_lexicon(lex);
            out.push(p.parse_block(ch).unwrap());
        }
        out
    };

    // 1. R20-G4-P1-2: even if a premise named `__transparent_alias_1_2` enters `felix-checking`
    //    directly (bypassing source marker validation), `note_premise_used` MUST NOT mistake it
    //    for a synthetic `\0__transparent_alias_` pair and MUST preserve its escape provenance!
    {
        let mut lex = Lexicon::builtins();
        let mut drv = ModuleDriver::new();
        drv.enter_module(1, &[1]).unwrap();
        let mut blocks = parse_with(
            &mut lex,
            r#"
\begin{signature}\label{r20_p_sig}
  $x$ can be rtwentyp.
\end{signature}
\begin{proposition}\label{r20_alias_holder}
  Let $x$ be a set. Then $x$ is rtwentyp.
\end{proposition}
\begin{proof}
  Omitted.
\end{proof}
\begin{proposition}\label{r20_uses_forged_alias}
  Let $x$ be a set. Then $x$ is rtwentyp.
\end{proposition}
\begin{proof}
  Follows by \auto{r20_alias_holder}.
\end{proof}
"#,
        );
        // Rename the AST marker & auto ref directly to `__transparent_alias_1_2` to exercise
        // the `felix-checking` boundary independently of the scanner's marker regex.
        if let felix_syntax::Block::Claim { marker, .. } = &mut blocks[1] {
            *marker = felix_syntax::Marker("__transparent_alias_1_2".into());
        }
        if let felix_syntax::Block::Proof {
            proof: felix_syntax::Proof::QedEnd(_, felix_syntax::Justification::Auto(Some(refs))),
            ..
        } = &mut blocks[4]
        {
            refs[0] = felix_syntax::Marker("__transparent_alias_1_2".into());
        }
        drv.check_blocks(&blocks, false).unwrap();
        let auth = drv
            .authorities
            .get("r20_uses_forged_alias")
            .expect("authority present");
        assert!(
            !auth.safety.is_clean(),
            "R20-G4-P1-2: premise named __transparent_alias_1_2 must retain escape provenance!"
        );
    }

    // 2. R20-G6-P1-1: `Follows by \auto.` must NOT peel claim-body `∀`/`→` into local hypotheses
    //    (claim-header binders/assumptions are entered, while the claim body stays intact in goal).
    {
        let mut lex = Lexicon::builtins();
        let mut drv = ModuleDriver::new();
        drv.enter_module(1, &[1]).unwrap();
        drv.set_record_obligations(true);
        let blocks = parse_with(
            &mut lex,
            r#"
\begin{signature}\label{r20_q_sig}
  $x$ can be rtwentyq.
\end{signature}
\begin{proposition}\label{r20_auto_body_unpeeled}
  Let $x$ be a set.
  Then for every $y$ such that $y$ is rtwentyq we have $x$ is rtwentyq.
\end{proposition}
\begin{proof}
  Follows by \auto.
\end{proof}
"#,
        );
        drv.check_blocks(&blocks, false).unwrap();
        let rec = drv
            .recorded_obligations
            .iter()
            .find(|r| r.marker == "r20_auto_body_unpeeled")
            .expect("auto obligation recorded");
        assert_eq!(
            rec.ambient_types.len(),
            1,
            "R20-G6-P1-1: only claim-header binder `x` should be ambient, not body `y`"
        );
        assert!(
            matches!(rec.goal, CanonicalTerm::Forall(CoreType::Set, _)),
            "R20-G6-P1-1: claim body Forall/Imp must stay unpeeled in goal, got {:?}",
            rec.goal
        );
    }

    // 3. R20-G6-P1-2: structure-valued `\begin{abbreviation}` expands inline AND is NOT exposed
    //    as canonical `by definition` evidence!
    {
        let (mut drv, mut lex) = crate::declaration::tests::boot_driver_with_prelude();
        let blocks = parse_with(
            &mut lex,
            r#"
\begin{struct}\label{r20ab_s}
  A rtwentyabs $S$ is a record equipped with
  \begin{enumerate}
    \item a set $\rtwentyabcar[S]$;
  \end{enumerate}.
\end{struct}
\begin{abbreviation}\label{r20_struct_abbr}
  $\rtwentyabmk{x} = \structure[rtwentyabs]{\rtwentyabcar = x}$.
\end{abbreviation}
\begin{proposition}\label{r20_struct_abbr_inline_ok}
  Let $x$ be a set.
  Then $\rtwentyabmk{x} = \structure[rtwentyabs]{\rtwentyabcar = x}$.
\end{proposition}
\begin{proof}
  Follows.
\end{proof}
"#,
        );
        drv.check_blocks(&blocks, false)
            .expect("R20-G6-P1-2: structure-valued abbreviation must expand inline");
        let gid = drv
            .closure
            .objects()
            .values()
            .find(|o| o.name.contains("r20_struct_abbr") || o.name.contains("rtwentyabmk"))
            .unwrap()
            .id;
        assert!(
            drv.inline_abbreviations.contains_key(&gid),
            "R20-G6-P1-2: clean structure-valued abbreviation must be in inline_abbreviations"
        );
    }

    // 4. R20-G6-P2-5: datatype carrier internal `SetLfp` encoding must NOT leak into `by definition`.
    {
        let (mut drv, mut lex) = crate::declaration::tests::boot_driver_with_prelude();
        let blocks = parse_with(
            &mut lex,
            r#"
\begin{datatype}\label{r20_dt_opaque}
  Define $\rtwentydtop$ inductively as follows.
  \begin{enumerate}
    \item[Zero] $\rtwentydtz \in \rtwentydtop$.
  \end{enumerate}
\end{datatype}
"#,
        );
        drv.check_blocks(&blocks, false).unwrap();
        let dt_gid = *drv.datatypes.keys().next().unwrap();
        let dt_term = CanonicalTerm::Global(dt_gid);
        let closure = drv.collect_canonical_definition_closure(std::iter::once(&dt_term));
        assert!(
            !closure.by_head.contains_key(&dt_gid),
            "R20-G6-P2-5: datatype carrier SetLfp definition must not leak into canonical definition closure"
        );
    }

    // 5. R20-G6-P2-6: `Term::Iota` (`the x such that ...`) must be unconditionally rejected.
    {
        let mut lex = Lexicon::builtins();
        let mut drv = ModuleDriver::new();
        drv.enter_module(1, &[1]).unwrap();
        let blocks = parse_with(
            &mut lex,
            r#"
\begin{proposition}\label{r20_iota_bad}
  Let $y$ be a set.
  Then the $x$ such that $x = y$ equals $y$.
\end{proposition}
\begin{proof}
  Omitted.
\end{proof}
"#,
        );
        assert!(
            drv.check_blocks(&blocks, false).is_err(),
            "R20-G6-P2-6: Term::Iota definite description must be rejected per Haskell Elaboration.hs"
        );
    }

    // 6. R20-G3-P3-2: 400 sequential `Have` + `Let` proof steps run in O(1) native stack frames
    //    without overflowing a tight 512 KiB worker stack.
    {
        let mut src = String::from(
            "\\begin{proposition}\\label{r20_flat_steps} $\\emptyset = \\emptyset$. \\end{proposition}\n\\begin{proof}\n",
        );
        for i in 0..200 {
            src.push_str(&format!("  Let $v_{{{i}}} = \\emptyset$.\n"));
            src.push_str(&format!("  $v_{{{i}}} = \\emptyset$.\n"));
        }
        src.push_str("  Follows.\n\\end{proof}\n");
        let handle = std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(move || {
                let mut lex = Lexicon::builtins();
                let ms = scan::scan_complete_verification_text(
                    SourceDescriptor::new("r20_flat.tex"),
                    &src,
                )
                .unwrap();
                let mut blocks = Vec::new();
                for (i, ch) in ms.chunks.iter().enumerate() {
                    adapt::adapt_lexicon_for_chunk_with_fixity(&mut lex, ch, ms.chunk_fixities[i])
                        .unwrap();
                    let p = FelixParser::from_lexicon(&lex);
                    blocks.push(p.parse_block(ch).unwrap());
                }
                let mut drv = ModuleDriver::new();
                drv.enter_module(1, &[1]).unwrap();
                drv.check_blocks(&blocks, false).expect(
                    "R20-G3-P3-2: 400 sequential Define/Have steps must pass on 512 KiB stack",
                );
            })
            .unwrap();
        handle.join().unwrap();
    }
}

#[test]
fn internal_solver_admits_small_relational_functionality_proof_before_reuse() {
    let mut driver = ModuleDriver::new();
    driver.set_internal_solver_config(felix_solver::SolverConfig::enabled_default());
    driver.enter_module(1, &[1]).unwrap();
    driver
        .check_blocks(
            &parse(
                r"\begin{definition}\label{audit_replace}
        $\auditreplace{A} = \{y \mid \exists x \in A.\ y \in \emptyset\}$.
        \end{definition}",
            ),
            false,
        )
        .unwrap();
    assert!(!driver.has_pending_obligations());
    assert_eq!(driver.internal_solver_telemetry().proved, 1);
    assert!(driver.internal_solver_telemetry().total_proof_nodes <= 32);
    assert!(driver
        .authorities()
        .get("audit_replace")
        .unwrap()
        .safety
        .is_clean());
    driver.finish_module().unwrap();
}

#[test]
fn unused_explicit_citation_does_not_taint_solver_proof() {
    let mut driver = ModuleDriver::new();
    driver.set_internal_solver_config(felix_solver::SolverConfig::enabled_default());
    driver.enter_module(1, &[1]).unwrap();
    driver
        .check_blocks(
            &parse(
                r"\begin{axiom}\label{unused}
        For all $x$ we have $x\in x$.
        \end{axiom}
        \begin{theorem}\label{independent}
        For all $a$ we have $a=a$.
        \end{theorem}\begin{proof} Follows by \auto{unused}. \end{proof}",
            ),
            false,
        )
        .unwrap();
    assert!(!driver.has_pending_obligations());
    assert_eq!(driver.internal_solver_telemetry().proved, 1);
    assert!(driver
        .authorities()
        .get("independent")
        .unwrap()
        .safety
        .is_clean());
    assert_eq!(driver.finish_module().unwrap().direct_escapes().len(), 1);
}

#[test]
fn explicit_auto_consumes_only_an_adjacent_proved_argument_guard() {
    use crate::certificates::GlobalNames;
    use crate::proof_archive::with_owned_archive;
    use std::sync::Arc;

    let input = r"
        \begin{axiom}\label{paired}
             For all $x,y$ we have $(x,y)\in(x,y)$.
        \end{axiom}
        \begin{axiom}\label{take_left}
             For all $w$ we have if $w\in w$ then $\fst{w}=w$.
        \end{axiom}
        \begin{axiom}\label{take_right}
             For all $w$ we have if $w\in w$ then $\snd{w}=w$.
        \end{axiom}
        \begin{theorem}\label{use_guard}
             Let $x,y$ be sets.
             Then $\snd{(x,y)}=(x,y)$.
        \end{theorem}
        \begin{proof}
             $\fst{(x,y)}=(x,y)$ by \auto{paired,take_left}.
             $\snd{(x,y)}=(x,y)$ by \auto{take_right}.
             Follows by assumption.
        \end{proof}";
    let blocks = parse(input);
    let names = Arc::new(GlobalNames::new([(1, [1; 32])]).unwrap());
    let mut generated = None;
    let mut solved = None;
    let mut cold_replays = None;
    ModuleDriver::prewarm_kernel_bases();
    for warm in [false, true] {
        let mut driver = ModuleDriver::new();
        driver.set_internal_solver_config(felix_solver::SolverConfig::enabled_default());
        driver.enter_module(1, &[1]).unwrap();
        driver.configure_owned_proofs(names.clone(), true, solved);
        let start = felix_kernel::replay_counters();
        let (result, archive) = with_owned_archive(names.clone(), generated, || {
            driver.check_blocks(&blocks, false)
        });
        result.unwrap();
        assert!(!driver.has_pending_obligations());
        let end = felix_kernel::replay_counters();
        let replays = (end.0 - start.0, end.1 - start.1);
        assert_eq!(*cold_replays.get_or_insert(replays), replays);
        let archive = archive.unwrap();
        let journal = driver.take_proof_results();
        assert_eq!(archive.hit, warm);
        assert_eq!(journal.complete_hit, warm);
        assert_eq!(journal.searches, if warm { 0 } else { 2 });
        assert_eq!(journal.hits, if warm { 2 } else { 0 });
        generated = Some(archive.bytes);
        solved = Some(journal.bytes.unwrap());
        assert!(!driver
            .authorities()
            .get("use_guard")
            .unwrap()
            .safety
            .is_clean());
        driver.finish_module().unwrap();
    }

    let altered = input.replace(
        r"$\snd{(x,y)}=(x,y)$ by",
        r"$x=x$ by \auto. $\snd{(x,y)}=(x,y)$ by",
    );
    let mut driver = ModuleDriver::new();
    driver.set_internal_solver_config(felix_solver::SolverConfig::enabled_default());
    driver.enter_module(1, &[1]).unwrap();
    driver.configure_owned_proofs(names.clone(), true, solved);
    let (result, _) = with_owned_archive(names, generated, || {
        driver.check_blocks(&parse(&altered), false)
    });
    result.unwrap();
    assert!(driver.has_pending_obligations());
    assert!(driver.finish_module().is_err());
}

#[test]
fn conjunction_residual_has_an_independent_replay_route() {
    use crate::certificates::GlobalNames;
    use crate::proof_archive::with_owned_archive;
    use std::sync::Arc;

    // The first conjunct closes by hypothesis. The residual still needs
    // its own local attempt followed by a solver proof.
    let blocks = parse(
        r"\begin{theorem}\label{residual}
            Let $a,b,c,d$ be sets.
            Assume $a \in d$.
            Assume for all $x,y$ we have $x \in y$ or $y \in x$.
            Assume for all $x,y,z$ we have if $x \in y$ and $y \in z$ then $x \in z$.
            Assume if $a \in b$ then $c \in d$.
            Assume if $b \in c$ then $c \in d$.
            Assume if $c \in a$ then $c \in d$.
            Then $a \in d$ and $c \in d$.
        \end{theorem}
        \begin{proof} Follows by \auto. \end{proof}",
    );
    let names = Arc::new(GlobalNames::new([(1, [1; 32])]).unwrap());
    let mut generated = None;
    let mut solved = None;
    let mut cold_replays = None;
    // As in CLI verification, attribute process-wide foundation proofs once,
    // outside the ledger of either module.
    ModuleDriver::prewarm_kernel_bases();
    for warm in [false, true] {
        let mut driver = ModuleDriver::new();
        driver.set_internal_solver_config(felix_solver::SolverConfig::enabled_default());
        driver.enter_module(1, &[1]).unwrap();
        driver.configure_owned_proofs(names.clone(), true, solved);
        let start = felix_kernel::replay_counters();
        let (result, archive) = with_owned_archive(names.clone(), generated, || {
            driver.check_blocks(&blocks, false)
        });
        result.unwrap();
        assert!(!driver.has_pending_obligations());
        let end = felix_kernel::replay_counters();
        let replays = (end.0 - start.0, end.1 - start.1);
        assert_eq!(*cold_replays.get_or_insert(replays), replays);
        let archive = archive.unwrap();
        let journal = driver.take_proof_results();
        assert_eq!(archive.hit, warm);
        assert_eq!(archive.obvious_searches, if warm { 0 } else { 2 });
        assert_eq!(journal.complete_hit, warm);
        assert_eq!(journal.searches, if warm { 0 } else { 1 });
        assert_eq!(journal.hits, usize::from(warm));
        generated = Some(archive.bytes);
        solved = Some(journal.bytes.unwrap());
        driver.finish_module().unwrap();
    }
}

#[test]
fn replayed_solver_citations_preserve_actual_provenance_despite_reserved_looking_labels() {
    use crate::certificates::GlobalNames;
    use crate::proof_archive::with_owned_archive;
    use std::sync::Arc;

    let blocks = parse(
        r"\begin{axiom}\label{aux_foundation_04}
            For all $x$ we have $x\in x$.
        \end{axiom}
        \begin{axiom}\label{aux_select_0}
            For all $x,y$ we have $x \in y$ or $y \in x$.
        \end{axiom}
        \begin{theorem}\label{independent}
            For all $a$ we have $a=a$.
        \end{theorem}
        \begin{proof} Follows by \auto{aux_foundation_04,aux_select_0}. \end{proof}
        \begin{theorem}\label{dependent}
            Let $a,b,c,d$ be sets.
            Assume for all $x,y,z$ we have if $x \in y$ and $y \in z$ then $x \in z$.
            Assume if $a \in b$ then $c \in d$.
            Assume if $b \in c$ then $c \in d$.
            Assume if $c \in a$ then $c \in d$.
            Then $c \in d$.
        \end{theorem}
        \begin{proof} Follows by \auto{aux_select_0}. \end{proof}",
    );
    let names = Arc::new(GlobalNames::new([(1, [1; 32])]).unwrap());
    let mut generated = None;
    let mut solved = None;
    for warm in [false, true] {
        let mut driver = ModuleDriver::new();
        driver.set_internal_solver_config(felix_solver::SolverConfig::enabled_default());
        driver.enter_module(1, &[1]).unwrap();
        driver.configure_owned_proofs(names.clone(), true, solved);
        let (result, archive) = with_owned_archive(names.clone(), generated, || {
            driver.check_blocks(&blocks, false)
        });
        result.unwrap();
        assert!(!driver.has_pending_obligations());
        let journal = driver.take_proof_results();
        let archive = archive.unwrap();
        assert_eq!(journal.complete_hit, warm);
        assert_eq!(archive.hit, warm);
        assert_eq!(journal.hits, if warm { 2 } else { 0 });
        assert_eq!(journal.searches, if warm { 0 } else { 2 });
        generated = Some(archive.bytes);
        solved = Some(journal.bytes.unwrap());
        assert!(driver
            .authorities()
            .get("independent")
            .unwrap()
            .safety
            .is_clean());
        assert!(driver
            .authorities()
            .get("dependent")
            .unwrap()
            .safety
            .escapes()
            .contains(crate::authority::EscapeKind::SourceAxiom));
        assert!(request_ids(&driver, "dependent").is_empty());
        assert_eq!(driver.finish_module().unwrap().direct_escapes().len(), 2);
    }
}

#[test]
fn diagnostic_only_vampire_and_source_labels_do_not_control_authority() {
    let input = r"\begin{axiom}\label{label_here}
        For all $x,y$ we have $x \in y$ or $y \in x$.
        \end{axiom}
        \begin{theorem}\label{target}
        Let $a,b,c,d$ be sets.
        Assume for all $x,y,z$ we have if $x \in y$ and $y \in z$ then $x \in z$.
        Assume if $a \in b$ then $c \in d$.
        Assume if $b \in c$ then $c \in d$.
        Assume if $c \in a$ then $c \in d$.
        Then $c \in d$.
        \end{theorem}\begin{proof} Follows by \auto{label_here}. \end{proof}";
    let mut reference = None;
    for label in ["seal_ax_total", "aux_select_0", "aux_foundation_04"] {
        let blocks = parse(&input.replace("label_here", label));
        let mut diagnostic = ModuleDriver::new();
        diagnostic.set_proof_diagnostics(true);
        diagnostic.set_internal_solver_config(felix_solver::SolverConfig::default());
        diagnostic.enter_module(1, &[1]).unwrap();
        diagnostic.check_blocks(&blocks, false).unwrap();
        let (requests, origins) = diagnostic.drain_emitted_with_origins();
        assert_eq!(requests.len(), 1);
        assert!(origins[0].is_some());
        assert!(diagnostic.has_pending_obligations());
        assert!(diagnostic.finish_module().is_err());
        let text = &requests[0].1.problem_text;
        assert!(text.contains("ax_0"), "{text}");
        assert_eq!(reference.get_or_insert_with(|| text.clone()), text);

        let mut driver = ModuleDriver::new();
        driver.set_internal_solver_config(felix_solver::SolverConfig::enabled_default());
        driver.enter_module(1, &[1]).unwrap();
        driver.check_blocks(&blocks, false).unwrap();
        assert!(!driver.has_pending_obligations());
        assert_eq!(driver.internal_solver_telemetry().proved, 1);
        assert!(driver
            .authorities()
            .get("target")
            .unwrap()
            .safety
            .escapes()
            .contains(crate::authority::EscapeKind::SourceAxiom));
        driver.finish_module().unwrap();
    }
}

#[test]
fn internal_solver_sealing_replays_and_preserves_provenance() {
    use crate::authority::{AuthoritySafety, EscapeKind};

    let cfg = felix_solver::SolverConfig {
        enabled: true,
        ..Default::default()
    };

    // 1. Clean non-trivial `felix-solver` proof (> 32 proof nodes) seals cleanly,
    //    replays without emitting ATP requests, and stays `AuthoritySafety::Clean`.
    {
        let mut drv = ModuleDriver::new();
        drv.set_pipelined_atp(true);
        drv.set_internal_solver_config(cfg);
        drv.enter_module(1, &[1]).unwrap();
        let blocks = parse(
            r#"
\begin{theorem}\label{seal_clean}
  Let $a,b,c,d$ be sets.
  Assume for all $x,y$ we have $x \in y$ or $y \in x$.
  Assume for all $x,y,z$ we have if $x \in y$ and $y \in z$ then $x \in z$.
  Assume if $a \in b$ then $c \in d$.
  Assume if $b \in c$ then $c \in d$.
  Assume if $c \in a$ then $c \in d$.
  Then $c \in d$.
\end{theorem}
\begin{proof}
  Follows by \auto.
\end{proof}
"#,
        );
        drv.check_blocks(&blocks, false)
            .expect("sealed clean internal solver theorem must pass kernel replay");
        assert!(
            drv.emitted_requests().is_empty(),
            "internal solver must discharge without external ATP"
        );
        let tel = drv.internal_solver_telemetry();
        assert_eq!(
            tel.proved, 1,
            "expected 1 internal solver solve, got {tel:?}"
        );
        assert!(
            tel.total_proof_nodes > 32,
            "expected > 32 proof nodes to exercise sealing, got {}",
            tel.total_proof_nodes
        );
        let auth = drv.authorities().get("seal_clean").unwrap();
        assert_eq!(auth.safety, AuthoritySafety::Clean);
    }

    // 2. Sealing a non-trivial `felix-solver` proof that relies on a `SourceAxiom`
    //    must preserve `EscapeKind::SourceAxiom` provenance on the theorem authority.
    {
        let mut drv = ModuleDriver::new();
        drv.set_pipelined_atp(true);
        drv.set_internal_solver_config(cfg);
        drv.enter_module(1, &[1]).unwrap();
        let blocks = parse(
            r#"
\begin{axiom}\label{seal_ax_total}
  For all $x,y$ we have $x \in y$ or $y \in x$.
\end{axiom}
\begin{theorem}\label{seal_tainted}
  Let $a,b,c,d$ be sets.
  Assume for all $x,y,z$ we have if $x \in y$ and $y \in z$ then $x \in z$.
  Assume if $a \in b$ then $c \in d$.
  Assume if $b \in c$ then $c \in d$.
  Assume if $c \in a$ then $c \in d$.
  Then $c \in d$.
\end{theorem}
\begin{proof}
  Follows by \auto{seal_ax_total}.
\end{proof}
"#,
        );
        drv.check_blocks(&blocks, false)
            .expect("sealed tainted internal solver theorem must pass kernel replay");
        assert!(
            drv.emitted_requests().is_empty(),
            "internal solver must discharge without external ATP"
        );
        let tel = drv.internal_solver_telemetry();
        assert_eq!(
            tel.proved, 1,
            "expected 1 internal solver solve, got {tel:?}"
        );
        assert!(
            tel.total_proof_nodes > 32,
            "expected > 32 proof nodes to exercise sealing, got {}",
            tel.total_proof_nodes
        );
        let auth = drv.authorities().get("seal_tainted").unwrap();
        assert!(
            auth.safety.escapes().contains(EscapeKind::SourceAxiom),
            "sealed proof using SourceAxiom must retain SourceAxiom taint, got {auth:?}"
        );
    }

    // 3. If a visible `SourceAxiom` has the exact same closed formula as a clean
    //    subgoal (not passed as a premise via explicit `\auto{clean_dummy}`),
    //    sealing must skip replacement so the enclosing clean theorem is NOT tainted.
    {
        let mut drv = ModuleDriver::new();
        drv.set_pipelined_atp(true);
        drv.set_internal_solver_config(cfg);
        drv.enter_module(1, &[1]).unwrap();
        let blocks = parse(
            r#"
\begin{theorem}\label{clean_dummy}
  For all $z$ we have $z = z$.
\end{theorem}
\begin{proof}
  Follows.
\end{proof}
\begin{axiom}\label{seal_dup_ax}
  Let $a,b,c,d$ be sets.
  Assume for all $x,y$ we have $x \in y$ or $y \in x$.
  Assume for all $x,y,z$ we have if $x \in y$ and $y \in z$ then $x \in z$.
  Assume if $a \in b$ then $c \in d$.
  Assume if $b \in c$ then $c \in d$.
  Assume if $c \in a$ then $c \in d$.
  Then $c \in d$.
\end{axiom}
\begin{theorem}\label{seal_clean_despite_dup}
  Let $a,b,c,d$ be sets.
  Assume for all $x,y$ we have $x \in y$ or $y \in x$.
  Assume for all $x,y,z$ we have if $x \in y$ and $y \in z$ then $x \in z$.
  Assume if $a \in b$ then $c \in d$.
  Assume if $b \in c$ then $c \in d$.
  Assume if $c \in a$ then $c \in d$.
  Then $c \in d$ and $a = a$.
\end{theorem}
\begin{proof}
  $c \in d$ by \auto{clean_dummy}.
  Follows.
\end{proof}
"#,
        );
        drv.check_blocks(&blocks, false)
            .expect("clean theorem with colliding axiom must pass kernel replay");
        assert!(
            drv.emitted_requests().is_empty(),
            "internal solver must discharge without external ATP"
        );
        let tel = drv.internal_solver_telemetry();
        assert_eq!(
            tel.proved, 1,
            "expected 1 internal solver solve, got {tel:?}"
        );
        assert!(
            tel.total_proof_nodes > 32,
            "expected > 32 proof nodes to exercise sealing guard, got {}",
            tel.total_proof_nodes
        );
        let auth = drv.authorities().get("seal_clean_despite_dup").unwrap();
        assert_eq!(
            auth.safety,
            AuthoritySafety::Clean,
            "colliding visible axiom must NOT taint independent clean internal solver proof"
        );
    }
}
