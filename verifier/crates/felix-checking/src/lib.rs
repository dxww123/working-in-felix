//! Felix semantic checking: Identity, Notion, Elaboration, Obvious internal
//! theorem prover, Declaration pipeline, and TPTP FOF/TH0 backend.

pub mod authority;
pub mod certificates;
pub mod datatype_proofs;
pub mod declaration;
pub mod elaboration;
pub mod final_prelude;
pub mod identity;
pub mod inductive;
pub mod inductive_proofs;
pub mod kernel_helpers;
pub mod native_probe;
pub mod notion;
pub mod obvious;
mod policy;
pub mod proof_archive;
pub mod record_proofs;
pub mod recursion_proofs;
pub mod set_construction;
pub mod structure;
pub(crate) mod structure_soundness;
pub mod tptp;

#[cfg(feature = "workload")]
mod workload;

pub use authority::{
    AuthoritySafety, DirectAuthorization, EscapeKind, EscapeKinds, FactAuthority,
    KernelConstructionDescriptor, PreparedRequestId,
};
pub use declaration::{
    AmbiguousInductionReason, CheckingError, HereditaryGuardCount, InductionKind, LimitCounter,
    ModuleArtifact, ModuleDriver, ProofDiagnostic, RecordedObligation, SolverIncompleteDetail,
    SolverIncompleteReason, VerifiedFact,
};
pub use elaboration::{elaborate_stmt_checked, ElaborationError, ElaborationScope};
#[cfg(feature = "guidance")]
pub use felix_solver::guidance;
pub use felix_solver::{IncompleteReason, SolveStats, SolverBudget, SolverConfig, SolverTelemetry};
pub use final_prelude::{
    validate_final_prelude, FinalPreludeError, SealedFinalPrelude, PRELUDE_PUBLIC_ROLES,
};
pub use identity::{
    GlobalId, GlobalObjectInfo, IdentityMergeError, ModuleMask, ObjectClosure, ScopedSet,
    ScopedTable, BUILTIN_MODULE_ID,
};
pub use inductive::{
    build_inductive_lfp_term, build_inductive_step_body, graph_lookup_term, tagged_constructor_term,
};
pub use notion::{
    notion_head_of, prove_by_notion, FormationRule, FormationSearchLimits, NotionHeadKey,
    NotionRegistrationFamily, NotionRegistry, DEFAULT_FORMATION_PROOF_CONVERSION_POOL,
};
pub use obvious::{obvious_prove, ObviousError, ObviousLimits, DEFAULT_OBVIOUS_CONVERSION_POOL};
pub use policy::VerificationPolicy;
pub use set_construction::{
    canonical_set_insert, finite_set_term, fixed_semantic_command, functional_replacement_term,
    natural_numeral_term, relational_replacement_terms, FixedSemanticMeaning, NaturalNumeralBasis,
    MAX_NATURAL_NUMERAL,
};
pub use structure::{FieldKey, StructureRegistry, StructureSchema};
pub use tptp::emit_tptp_problem;

#[cfg(test)]
#[path = "../../test_support.rs"]
mod test_support;

#[cfg(test)]
mod tests {
    use super::*;
    use felix_core::{CoreType, FoundationAxiomTag};
    use felix_provers::{VampireTaskMode, VerificationDialect};
    use felix_syntax::{scan_complete_verification_text, FelixParser, Lexicon, SourceDescriptor};

    #[test]
    fn real_prelude_foundation_axioms_elaborate_and_match_compiled_foundation() {
        let prelude_path = crate::test_support::library_root().join("prelude.tex");
        let text = std::fs::read_to_string(&prelude_path).unwrap();
        let scan =
            scan_complete_verification_text(SourceDescriptor::new("library/prelude.tex"), &text)
                .unwrap();
        let parser = FelixParser::from_lexicon(&Lexicon::builtins());
        let mut driver = ModuleDriver::new();

        // Chunks 0..6 are the 6 universe foundation axioms in prelude.tex!
        let mut blocks = Vec::new();
        for chunk in scan.chunks.iter().take(6) {
            blocks.push(parser.parse_block(chunk).unwrap());
        }
        driver
            .check_blocks(&blocks, true)
            .expect("All 6 universe prelude axioms must elaborate and match CheckedFoundation");

        assert_eq!(driver.facts().len(), 6);
        let uc = driver.facts().get("universe_contains").unwrap();
        assert_eq!(
            driver.match_foundation_axiom(uc),
            Some(FoundationAxiomTag::UnivOfContains)
        );
        let um = driver.facts().get("universe_minimal").unwrap();
        assert_eq!(
            driver.match_foundation_axiom(um),
            Some(FoundationAxiomTag::UnivOfMinimal)
        );

        // Emit TPTP for `universe_nested` (chunk 6) using the 5 cited universe axioms!
        let nested_blk = parser.parse_block(&scan.chunks[6]).unwrap();
        let felix_syntax::Block::Claim { claim, .. } = nested_blk else {
            panic!("expected Claim");
        };
        let gt = driver.closure().global_typing();
        let mut scope = ElaborationScope::new();
        let nested_goal =
            elaborate_stmt_checked(driver.closure(), &gt, &mut scope, &claim.statement)
                .unwrap()
                .close()
                .unwrap();

        // Check TH0 emission when higher-order `universe_minimal` is included
        let premises: Vec<(String, _)> = [
            "universe_transitive",
            "universe_union_closed",
            "universe_power_closed",
            "universe_replacement_closed",
            "universe_minimal",
        ]
        .iter()
        .map(|k| ((*k).to_string(), driver.facts().get(*k).unwrap().clone()))
        .collect();
        let req = emit_tptp_problem(
            driver.closure(),
            &premises,
            &nested_goal,
            VampireTaskMode::Theorem,
        )
        .unwrap();
        assert_eq!(req.dialect, VerificationDialect::Th0);
        assert!(req.problem_text.contains("thf(goal, conjecture,"));

        // Check FOF emission when only FOF-projectable axioms are included
        let fof_premises = vec![(
            "universe_contains".to_string(),
            driver.facts().get("universe_contains").unwrap().clone(),
        )];
        let fof_req = emit_tptp_problem(
            driver.closure(),
            &fof_premises,
            &nested_goal,
            VampireTaskMode::Theorem,
        )
        .unwrap();
        assert_eq!(fof_req.dialect, VerificationDialect::Fof);
        assert!(fof_req.problem_text.contains("fof(goal, conjecture,"));
    }

    #[test]
    fn obvious_proves_tautology_and_replays_in_kernel() {
        let driver = ModuleDriver::new();
        let gt = driver.closure().global_typing();
        let ctx = felix_kernel::ProofContext::root(driver.foundation().clone(), gt.clone());
        // Prove: forall x:Set. (x = x) -> (x = x)
        let term = felix_core::CanonicalTerm::forall(
            CoreType::Set,
            felix_core::CanonicalTerm::imp(
                felix_core::CanonicalTerm::eq_term(
                    CoreType::Set,
                    felix_core::CanonicalTerm::Bound(0),
                    felix_core::CanonicalTerm::Bound(0),
                ),
                felix_core::CanonicalTerm::eq_term(
                    CoreType::Set,
                    felix_core::CanonicalTerm::Bound(0),
                    felix_core::CanonicalTerm::Bound(0),
                ),
            ),
        );
        let scoped =
            felix_core::check_scoped_canonical_core(&gt, &felix_core::CoreContext::empty(), &term)
                .unwrap();
        let built = obvious_prove(&ctx, &scoped, ObviousLimits::default()).unwrap();
        let closed = scoped.close().unwrap();
        let replayed = felix_kernel::replay_closed_derivation(
            driver.foundation(),
            &gt,
            &[],
            built.derivation(),
            &closed,
        )
        .unwrap();
        assert_eq!(replayed, closed);
    }

    #[test]
    fn verify_real_contrapositive_imp_pure_rust_kernel_replay() {
        let path = crate::test_support::library_root().join("logic/contrapositive.tex");
        let text = std::fs::read_to_string(&path).unwrap();
        let scan = scan_complete_verification_text(
            SourceDescriptor::new("library/logic/contrapositive.tex"),
            &text,
        )
        .unwrap();
        let parser = FelixParser::from_lexicon(&Lexicon::builtins());
        // ALL 4 chunks of contrapositive.tex (`imp_contrapositive` + `iff_contrapositive`)!
        let blocks: Vec<_> = scan
            .chunks
            .iter()
            .map(|c| parser.parse_block(c).unwrap())
            .collect();
        let mut driver = ModuleDriver::new();
        driver.check_blocks(&blocks, false).expect(
            "ALL of contrapositive.tex must verify via Rust Obvious + kernel replay + TPTP",
        );
        assert!(driver.facts().contains_key("imp_contrapositive"));
        assert!(driver.facts().contains_key("iff_contrapositive"));
        // All 4 blocks (including both `by \auto{imp_contrapositive}` steps in
        // `iff_contrapositive`) now close purely inside `felix-kernel` via
        // `try_prove_by_selected_import` with zero external ATP obligations!
        assert_eq!(driver.emitted_requests().len(), 0);
    }

    #[test]
    fn verify_all_52_blocks_of_real_prelude_elaboration_foundation_setlfp_and_tptp() {
        let prelude_path = crate::test_support::library_root().join("prelude.tex");
        let text = std::fs::read_to_string(&prelude_path).unwrap();
        let scan =
            scan_complete_verification_text(SourceDescriptor::new("library/prelude.tex"), &text)
                .unwrap();
        let mut lexicon = Lexicon::builtins();
        let mut parser = FelixParser::from_lexicon(&lexicon);
        let mut blocks = Vec::with_capacity(scan.chunks.len());
        for chunk in &scan.chunks {
            if felix_syntax::adapt_lexicon_for_chunk(&mut lexicon, chunk).unwrap() {
                parser = FelixParser::from_lexicon(&lexicon);
            }
            blocks.push(parser.parse_block(chunk).unwrap());
        }
        assert_eq!(blocks.len(), 52);

        let mut driver = ModuleDriver::new();
        driver.set_internal_solver_config(felix_solver::SolverConfig::default());
        driver
            .check_blocks(&blocks, true)
            .expect("ALL 52 blocks of library/prelude.tex must elaborate, verify foundation/SetLfp, register definitions, and emit TPTP");

        // 12 `\auto` proofs in prelude.tex emit valid TPTP requests; `omega_minimal`
        // (`Follows by \auto{omega}`) is now proved purely in `felix_kernel` via selected-import replay.
        assert_eq!(driver.emitted_requests().len(), 12);
        assert!(driver.clone().finish_module().is_err());
        let mut checked = ModuleDriver::new();
        checked.set_internal_solver_config(felix_solver::SolverConfig::enabled_default());
        checked.check_blocks(&blocks, true).unwrap();
        assert!(!checked.has_pending_obligations());
        assert_eq!(checked.internal_solver_telemetry().proved, 12);
        checked.finish_module().unwrap();
        assert!(driver.facts().contains_key("omega_minimal"));
        assert!(driver.facts().contains_key("lfp_bound"));
        assert!(driver.facts().contains_key("lfp_least"));
        assert!(driver.facts().contains_key("lfp_fixed"));
        assert!(driver.facts().contains_key("lfp_induct"));
        assert!(driver.facts().contains_key("omega"));
        assert!(driver
            .closure()
            .lookup_name("noun:natural_number")
            .is_some());
        assert!(
            !driver.facts().contains_key("natural_number"),
            "abbreviations must not be registered as citable named facts"
        );
    }

    #[test]
    fn obvious_proves_prop_iff_split_and_prop_extensionality_with_kernel_replay() {
        let driver = ModuleDriver::new();
        let gt = driver.closure().global_typing();
        let ctx = felix_kernel::ProofContext::root(driver.foundation().clone(), gt.clone());
        // Prove: forall p,q:Prop. (p = q) -> ((p -> q) /\ (q -> p))
        let p = felix_core::CanonicalTerm::Bound(1);
        let q = felix_core::CanonicalTerm::Bound(0);
        let term = felix_core::CanonicalTerm::forall(
            CoreType::Prop,
            felix_core::CanonicalTerm::forall(
                CoreType::Prop,
                felix_core::CanonicalTerm::imp(
                    felix_core::CanonicalTerm::eq_term(CoreType::Prop, p.clone(), q.clone()),
                    felix_core::CanonicalTerm::and(
                        felix_core::CanonicalTerm::imp(p.clone(), q.clone()),
                        felix_core::CanonicalTerm::imp(q, p),
                    ),
                ),
            ),
        );
        let scoped =
            felix_core::check_scoped_canonical_core(&gt, &felix_core::CoreContext::empty(), &term)
                .unwrap();
        let built = obvious_prove(&ctx, &scoped, ObviousLimits::default()).unwrap();
        let closed = scoped.close().unwrap();
        let replayed = felix_kernel::replay_closed_derivation(
            driver.foundation(),
            &gt,
            &[],
            built.derivation(),
            &closed,
        )
        .unwrap();
        assert_eq!(replayed, closed);
    }

    #[test]
    fn verify_all_273_blocks_of_real_set_tex_with_final_prelude_and_tptp() {
        let prelude_path = crate::test_support::library_root().join("prelude.tex");
        let set_path = crate::test_support::library_root().join("set.tex");

        let mut lexicon = Lexicon::builtins();
        let mut parser = FelixParser::from_lexicon(&lexicon);
        let mut parse_file = |path: &std::path::Path, label: &str| {
            let text = std::fs::read_to_string(path).unwrap();
            let scan =
                scan_complete_verification_text(SourceDescriptor::new(label), &text).unwrap();
            let mut blocks = Vec::with_capacity(scan.chunks.len());
            for (idx, chunk) in scan.chunks.iter().enumerate() {
                let fixity = scan.chunk_fixities.get(idx).copied().flatten();
                if felix_syntax::adapt::adapt_lexicon_for_chunk_with_fixity(
                    &mut lexicon,
                    chunk,
                    fixity,
                )
                .expect("fixture syntax must be unambiguous")
                {
                    parser = FelixParser::from_lexicon(&lexicon);
                }
                blocks.push(
                    parser
                        .parse_block(chunk)
                        .unwrap_or_else(|e| panic!("parse failed in {label} block #{idx}: {e:?}")),
                );
            }
            blocks
        };

        let prelude_blocks = parse_file(&prelude_path, "library/prelude.tex");
        let set_blocks = parse_file(&set_path, "library/set.tex");
        assert_eq!(prelude_blocks.len(), 52);
        assert_eq!(set_blocks.len(), 273);

        let mut driver = ModuleDriver::new();
        driver
            .check_blocks(&prelude_blocks, true)
            .expect("prelude.tex must verify");
        assert!(
            driver.final_prelude().is_some(),
            "FinalPrelude must validate NaturalNumeralBasis for suc"
        );
        driver.set_internal_solver_config(felix_solver::SolverConfig::default());
        driver
            .check_blocks(&set_blocks, false)
            .expect("ALL 273 blocks of library/set.tex must elaborate, verify, and emit TPTP");
        assert!(driver.facts().contains_key("subseteq"));
        assert!(driver.facts().contains_key("disjoint"));
        assert!(driver.facts().contains_key("cons"));
        // The old cumulative lower bound included 12 prelude diagnostics.
        let set_requests = driver.emitted_requests().len();
        assert!(set_requests > 88, "set.tex emitted {set_requests} requests");
        assert!(driver.finish_module().is_err());
    }

    #[test]
    fn verify_urysohn_spike_35_modules_elaboration_and_tptp() {
        let chain_path = crate::test_support::library_root().join("topology/urysohn/chain.tex");
        let graph = felix_syntax::resolve_source_graph(&chain_path).unwrap();
        let mut exported_lexicons: std::collections::HashMap<std::path::PathBuf, Lexicon> =
            std::collections::HashMap::new();
        let mut driver = ModuleDriver::new();
        for module in &graph.modules {
            let mut lexicon = Lexicon::builtins();
            for dep in &module.imports {
                if let Some(dl) = exported_lexicons.get(dep) {
                    lexicon
                        .merge_from(dl)
                        .expect("fixture syntax must be unambiguous");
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
                .expect("fixture syntax must be unambiguous")
                {
                    parser = FelixParser::from_lexicon(&lexicon);
                }
                blocks.push(parser.parse_block(chunk).unwrap_or_else(|e| {
                    panic!(
                        "parse failed in {} block #{idx}: {e:?}",
                        module.path.display()
                    )
                }));
            }
            exported_lexicons.insert(module.canonical_path.clone(), lexicon);
            let is_prelude =
                module.path.file_name().and_then(|s| s.to_str()) == Some("prelude.tex");
            driver
                .check_blocks(&blocks, is_prelude)
                .unwrap_or_else(|e| panic!("checking failed in {}: {e:?}", module.path.display()));
            if is_prelude {
                assert!(driver.final_prelude().is_some());
                driver.set_internal_solver_config(felix_solver::SolverConfig::default());
            }
        }
        assert!(driver.facts().len() > 500);
    }
}
