use super::*;
use felix_core::{classify_frozen_core, FoundationBackendClass};
use felix_syntax::{scan_complete_verification_text, FelixParser, Lexicon, SourceDescriptor};

#[test]
fn prelude_omega_emits_real_fof_membership_theorem() {
    let prelude_path = crate::test_support::library_root().join("prelude.tex");
    let text = std::fs::read_to_string(&prelude_path).unwrap();
    let scan = scan_complete_verification_text(SourceDescriptor::new("library/prelude.tex"), &text)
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
    let mut driver = ModuleDriver::new();
    driver.check_blocks(&blocks, true).unwrap();

    let omega = driver.facts().get("omega").expect("omega fact must exist");
    assert_ne!(*omega.term(), CanonicalTerm::Truth);
    // Must be `∀x. (x ∈ naturals ↔ (x ∈ omegaUniverse ∧ ...))` and pure FOF!
    assert!(matches!(
        omega.term(),
        CanonicalTerm::Forall(CoreType::Set, _)
    ));
    assert_eq!(
        classify_frozen_core(omega),
        FoundationBackendClass::FofProjectable
    );
}

#[test]
fn real_datatype_propositional_emits_non_truth_laws() {
    let prop_path = crate::test_support::library_root().join("logic/propositional.tex");
    let graph = felix_syntax::resolve_source_graph(&prop_path).unwrap();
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
            if felix_syntax::adapt::adapt_lexicon_for_chunk_with_fixity(&mut lexicon, chunk, fixity)
                .expect("fixture syntax must be unambiguous")
            {
                parser = FelixParser::from_lexicon(&lexicon);
            }
            blocks.push(parser.parse_block(chunk).unwrap());
        }
        let is_prelude = module.path.ends_with("prelude.tex");
        driver.check_blocks(&blocks, is_prelude).unwrap();
        exported_lexicons.insert(module.path.clone(), lexicon);
    }
    for key in [
        "propform_induct",
        "propform_predicate_induct",
        "propform_cases",
        "propform_propbot_intro",
        "propform_propvar_intro",
        "propform_propto_intro",
        "propform_propvar_injective",
        "propform_propto_injective",
        "propform_propbot_propvar_distinct",
        "propform_propbot_propto_distinct",
        "propform_propvar_propto_distinct",
    ] {
        let fact = driver
            .facts()
            .get(key)
            .unwrap_or_else(|| panic!("missing datatype fact {key}"));
        assert_ne!(
            *fact.term(),
            CanonicalTerm::Truth,
            "datatype fact {key} must not be Truth"
        );
        assert!(
            driver
                .authorities()
                .get(key)
                .is_some_and(|a| a.safety == crate::authority::AuthoritySafety::Clean),
            "datatype fact {key} must have sound kernel authority"
        );
    }
}

#[test]
fn real_phase5_datatype_and_structural_induction_positive_and_negative() {
    let felix_root = crate::test_support::sources_root();
    let phase5_dir = felix_root.join("test/phase5");
    assert!(phase5_dir.exists());
    let run_module = |rel: &str| -> Result<ModuleDriver, CheckingError> {
        let target = felix_root.join(rel);
        let graph =
            felix_syntax::source_graph::resolve_source_graph_with_root(&target, &felix_root)
                .unwrap_or_else(|e| panic!("resolve_source_graph failed for {rel}: {e:?}"));
        let mut driver = ModuleDriver::new();
        let mut exported_lexicons: std::collections::BTreeMap<
            std::path::PathBuf,
            felix_syntax::Lexicon,
        > = std::collections::BTreeMap::new();
        for module in &graph.modules {
            let mut lexicon = felix_syntax::Lexicon::builtins();
            for dep in &module.imports {
                if let Some(dep_lex) = exported_lexicons.get(dep) {
                    lexicon
                        .merge_from(dep_lex)
                        .expect("fixture syntax must be unambiguous");
                }
            }
            let mut parser = felix_syntax::FelixParser::from_lexicon(&lexicon);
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
                    parser = felix_syntax::FelixParser::from_lexicon(&lexicon);
                }
                blocks.push(
                    parser
                        .parse_block(chunk)
                        .unwrap_or_else(|e| panic!("parse failed in {rel}: {e:?}")),
                );
            }
            let is_prelude = module.is_prelude;
            driver.check_blocks(&blocks, is_prelude)?;
            if is_prelude {
                driver.drain_emitted_requests();
            }
            exported_lexicons.insert(module.canonical_path.clone(), lexicon);
        }
        Ok(driver)
    };

    // Positive phase5 fixtures: all must succeed cleanly through kernel replay!
    for rel in [
        "test/phase5/propositional-induction.tex",
        "test/phase5/datatype-family-induction.tex",
        "test/phase5/datatype-witness-induction.tex",
        "test/phase5/datatype-formation-import.tex",
    ] {
        let drv = run_module(rel)
            .unwrap_or_else(|e| panic!("positive datatype fixture {rel} failed: {e:?}"));
        assert!(
            drv.emitted_requests().is_empty(),
            "positive datatype fixture {rel} should not emit ATP obligations, emitted {}",
            drv.emitted_requests().len()
        );
    }

    // Negative datatype soundness probes: MUST be rejected!
    for rel in [
        "test/phase5/datatype-nested.tex",
        "test/phase5/datatype-higher-order.tex",
    ] {
        let err =
            run_module(rel).expect_err(&format!("invalid datatype fixture {rel} MUST be rejected"));
        assert!(
            matches!(err, CheckingError::DatatypeInvalid(_)),
            "expected DatatypeInvalid for {rel}, got {err:?}"
        );
    }

    // Negative structural induction probes: missing case, false case proof, and dependent active hyp!
    let base_dt = std::fs::read_to_string(phase5_dir.join("propositional.tex")).unwrap();
    let check_inline = |extra: &str| -> Result<ModuleDriver, CheckingError> {
        let src = format!("{base_dt}\n{extra}");
        let scan = felix_syntax::scan_complete_verification_text(
            felix_syntax::SourceDescriptor::new("struct-ind-probe"),
            &src,
        )
        .unwrap();
        let mut lexicon = felix_syntax::Lexicon::builtins();
        let mut parser = felix_syntax::FelixParser::from_lexicon(&lexicon);
        let mut blocks = Vec::new();
        for (idx, chunk) in scan.chunks.iter().enumerate() {
            let fixity = scan.chunk_fixities.get(idx).copied().flatten();
            if felix_syntax::adapt::adapt_lexicon_for_chunk_with_fixity(&mut lexicon, chunk, fixity)
                .expect("fixture syntax must be unambiguous")
            {
                parser = felix_syntax::FelixParser::from_lexicon(&lexicon);
            }
            blocks.push(parser.parse_block(chunk).unwrap());
        }
        let mut driver = ModuleDriver::new();
        driver.check_blocks(&blocks, false)?;
        Ok(driver)
    };

    // 1. Missing case (omits Implication)
    let missing_case = r#"
\begin{proposition}\label{bad_missing_case}
For every $p\in\plform{A}$ we have $p=p$.
\end{proposition}
\begin{proof}[Proof by structural induction on $p$]
\begin{byCase}
    \caseOf{Falsity.} Follows.
    \caseOf{Atom.} Fix $a\in A$. Follows.
\end{byCase}
\end{proof}
"#;
    assert!(
        check_inline(missing_case).is_err(),
        "structural induction missing a constructor case MUST fail"
    );

    // 2a. Bogus case step inside a branch (`Fix $x$` on non-universal Falsity goal): MUST fail!
    let bogus_case_step = r#"
\begin{proposition}\label{bad_bogus_case_step}
For every $p\in\plform{A}$ we have $p = p$.
\end{proposition}
\begin{proof}[Proof by structural induction on $p$]
\begin{byCase}
    \caseOf{Falsity.} Fix $x$. Follows.
    \caseOf{Atom.} Fix $a\in A$. Follows.
    \caseOf{Implication.} Fix $q,r\in\plform{A}$. Suppose $q=q$ and $r=r$. Follows.
\end{byCase}
\end{proof}
"#;
    assert!(
        check_inline(bogus_case_step).is_err(),
        "structural induction with invalid step inside Falsity branch MUST fail"
    );

    // 2b. Bogus case proof with false goal `A = B`:
    //     - bare `Follows.` (`Justification::Implicit`) rejects strictly in kernel (zero ATP fallback);
    //     - explicit `Follows by \auto.` emits ATP obligations for both unproved Falsity & Atom branches!
    let bogus_case_implicit = r#"
\begin{proposition}\label{bad_bogus_case_implicit}
For every $p\in\plform{A}$ we have $A = B$.
\end{proposition}
\begin{proof}[Proof by structural induction on $p$]
\begin{byCase}
    \caseOf{Falsity.} Follows.
    \caseOf{Atom.} Fix $a\in A$. Follows.
    \caseOf{Implication.} Fix $q,r\in\plform{A}$. Suppose $A=B$ and $A=B$. Follows.
\end{byCase}
\end{proof}
"#;
    assert!(
        check_inline(bogus_case_implicit).is_err(),
        "unprovable bare `Follows.` inside structural induction must reject without ATP fallback"
    );
    let bogus_case_auto = r#"
\begin{proposition}\label{bad_bogus_case_auto}
For every $p\in\plform{A}$ we have $A = B$.
\end{proposition}
\begin{proof}[Proof by structural induction on $p$]
\begin{byCase}
    \caseOf{Falsity.} Follows by \auto.
    \caseOf{Atom.} Fix $a\in A$. Follows by \auto.
    \caseOf{Implication.} Fix $q,r\in\plform{A}$. Suppose $A=B$ and $A=B$. Follows.
\end{byCase}
\end{proof}
"#;
    let drv_bogus = check_inline(bogus_case_auto).unwrap();
    assert_eq!(
        drv_bogus.emitted_requests().len(),
        2,
        "structural induction must check each branch individually and emit ATP obligations for unproved Falsity and Atom branches"
    );

    // 3. Active hypothesis depends on induction variable `p`
    let dep_hyp = r#"
\begin{proposition}\label{bad_dep_hyp}
Suppose $p\in\plform{A}$ and $p\in C$.
Then $p=p$.
\end{proposition}
\begin{proof}[Proof by structural induction on $p$]
\begin{byCase}
    \caseOf{Falsity.} Follows.
    \caseOf{Atom.} Fix $a\in A$. Follows.
    \caseOf{Implication.} Fix $q,r\in\plform{A}$. Suppose $q=q$ and $r=r$. Follows.
\end{byCase}
\end{proof}
"#;
    assert!(
        check_inline(dep_hyp).is_err(),
        "structural induction with active hypothesis mentioning induction variable MUST fail"
    );
}

#[test]
fn real_phase5_inductive_positive_and_negative() {
    let felix_root = crate::test_support::sources_root();
    let phase5_dir = felix_root.join("test/phase5");
    assert!(phase5_dir.exists());
    let run_file = |rel: &str| -> Result<ModuleDriver, CheckingError> {
        let target = felix_root.join(rel);
        let graph =
            felix_syntax::source_graph::resolve_source_graph_with_root(&target, &felix_root)
                .unwrap_or_else(|e| panic!("resolve_source_graph failed for {rel}: {e:?}"));
        let mut driver = ModuleDriver::new();
        let mut exported_lexicons: std::collections::BTreeMap<
            std::path::PathBuf,
            felix_syntax::Lexicon,
        > = std::collections::BTreeMap::new();
        for module in &graph.modules {
            let mut lexicon = felix_syntax::Lexicon::builtins();
            for dep in &module.imports {
                if let Some(dep_lex) = exported_lexicons.get(dep) {
                    lexicon
                        .merge_from(dep_lex)
                        .expect("fixture syntax must be unambiguous");
                }
            }
            let mut parser = felix_syntax::FelixParser::from_lexicon(&lexicon);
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
                    parser = felix_syntax::FelixParser::from_lexicon(&lexicon);
                }
                blocks.push(
                    parser
                        .parse_block(chunk)
                        .unwrap_or_else(|e| panic!("parse failed in {rel}: {e:?}")),
                );
            }
            let is_prelude = module.is_prelude;
            driver.check_blocks(&blocks, is_prelude)?;
            if is_prelude {
                driver.drain_emitted_requests();
            }
            exported_lexicons.insert(module.canonical_path.clone(), lexicon);
        }
        Ok(driver)
    };

    // Positive phase5 inductive fixtures (including direct, recursive, nested pow(S), and wrapper):
    for (rel, label) in [
        ("test/phase5/exact-inductive.tex", "phase5_fin"),
        (
            "test/phase5/exact-inductive-recursive.tex",
            "phase5_recursive",
        ),
        ("test/phase5/exact-inductive-nested.tex", "phase5_nested"),
        (
            "test/phase5/exact-inductive-wrapper.tex",
            "phase5_nested_wrapper_inductive",
        ),
        ("test/examples/inductive.tex", "fin"),
    ] {
        let drv = run_file(rel)
            .unwrap_or_else(|e| panic!("positive inductive fixture {rel} failed: {e:?}"));
        for suffix in ["", "_dom_subset", "_intro_1", "_cases", "_induct"] {
            let key = format!("{label}{suffix}");
            assert!(
                drv.facts().contains_key(&key),
                "missing kernel-replayed inductive law {key} for {rel}"
            );
        }
    }

    // Negative phase5 inductive soundness probes: ALL MUST fail with `InductiveInvalid`!
    for rel in [
        "test/phase5/exact-inductive-outside-membership.tex",
        "test/phase5/exact-inductive-recursive-domain.tex",
        "test/phase5/exact-inductive-recursive-element.tex",
        "test/phase5/exact-inductive-recursive-result.tex",
        "test/phase5/exact-inductive-unsupported-context.tex",
        "test/phase5/exact-inductive-wrong-arguments.tex",
    ] {
        let err =
            run_file(rel).expect_err(&format!("invalid inductive fixture {rel} MUST be rejected"));
        assert!(
            matches!(err, CheckingError::InductiveInvalid(_)),
            "expected InductiveInvalid for {rel}, got {err:?}"
        );
    }

    // Inline negative probes: unguarded inductive & non-monotone nested carrier context!
    let check_inline = |src: &str| -> Result<ModuleDriver, CheckingError> {
        let scan = felix_syntax::scan_complete_verification_text(
            felix_syntax::SourceDescriptor::new("ind-probe"),
            src,
        )
        .unwrap();
        let mut lexicon = felix_syntax::Lexicon::builtins();
        let mut parser = felix_syntax::FelixParser::from_lexicon(&lexicon);
        let mut blocks = Vec::new();
        for (idx, chunk) in scan.chunks.iter().enumerate() {
            let fixity = scan.chunk_fixities.get(idx).copied().flatten();
            if felix_syntax::adapt::adapt_lexicon_for_chunk_with_fixity(&mut lexicon, chunk, fixity)
                .expect("fixture syntax must be unambiguous")
            {
                parser = felix_syntax::FelixParser::from_lexicon(&lexicon);
            }
            blocks.push(parser.parse_block(chunk).unwrap());
        }
        let mut driver = ModuleDriver::new();
        driver.check_blocks(&blocks, false)?;
        Ok(driver)
    };

    // 1. Missing domain guard (`x ∈ A` with no fact proving `A ∈ ∅`)
    let unguarded = r#"
\begin{inductive}\label{bad_unguarded}
Define $\badunguarded{A}\subseteq\emptyset$ inductively as follows.
\begin{enumerate}
    \item $A\in\badunguarded{A}$.
\end{enumerate}
\end{inductive}
"#;
    assert!(
        matches!(
            check_inline(unguarded),
            Err(CheckingError::InductiveInvalid(_))
        ),
        "inductive without verified domain guard MUST be rejected"
    );

    // 2. Non-monotone nested context (`{S}` singleton is NOT monotone in `S`!)
    let non_monotone = r#"
\begin{axiom}\label{bad_nm_guard}
For all $A, x$ we have if $x\in\{\cumul{A}\}$, then $A\in\cumul{A}$.
\end{axiom}
\begin{inductive}\label{bad_non_monotone}
Define $\badnm{A}\subseteq\cumul{A}$ inductively as follows.
\begin{enumerate}
    \item If $x\in\{\badnm{A}\}$, then $A\in\badnm{A}$.
\end{enumerate}
\end{inductive}
"#;
    assert!(
        matches!(
            check_inline(non_monotone),
            Err(CheckingError::InductiveInvalid(_))
        ),
        "inductive with non-monotone nested carrier context {{S}} MUST be rejected"
    );
}

#[test]
fn real_phase5_recursion_positive_and_negative() {
    let felix_root = crate::test_support::sources_root();
    let lib_dir = felix_root.join("library");
    let phase5_dir = felix_root.join("test/phase5");
    assert!(phase5_dir.is_dir() && lib_dir.is_dir());
    let run_file = |rel: &str| -> Result<ModuleDriver, CheckingError> {
        let target = felix_root.join(rel);
        let graph =
            felix_syntax::source_graph::resolve_source_graph_with_root(&target, &felix_root)
                .unwrap_or_else(|e| panic!("resolve_source_graph failed for {rel}: {e:?}"));
        let mut driver = ModuleDriver::new();
        let mut exported_lexicons: std::collections::BTreeMap<
            std::path::PathBuf,
            felix_syntax::Lexicon,
        > = std::collections::BTreeMap::new();
        for module in &graph.modules {
            let mut lexicon = felix_syntax::Lexicon::builtins();
            for dep in &module.imports {
                if let Some(dep_lex) = exported_lexicons.get(dep) {
                    lexicon
                        .merge_from(dep_lex)
                        .expect("fixture syntax must be unambiguous");
                }
            }
            let mut parser = felix_syntax::FelixParser::from_lexicon(&lexicon);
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
                    parser = felix_syntax::FelixParser::from_lexicon(&lexicon);
                }
                blocks.push(
                    parser
                        .parse_block(chunk)
                        .unwrap_or_else(|e| panic!("parse failed in {rel}: {e:?}")),
                );
            }
            let is_prelude = module.is_prelude;
            driver.check_blocks(&blocks, is_prelude)?;
            if is_prelude {
                driver.drain_emitted_requests();
            }
            exported_lexicons.insert(module.canonical_path.clone(), lexicon);
        }
        Ok(driver)
    };

    // Positive phase5 recursion fixtures (Set recursion, Prop recursion, headers, witnesses, uses):
    let drv = run_file("test/phase5/propositional-recursion-use.tex")
        .unwrap_or_else(|e| panic!("propositional-recursion-use.tex failed: {e:?}"));
    for key in [
        "pl_atoms_falsity",
        "pl_atoms_atom",
        "pl_atoms_implication",
        "pl_rebuild_falsity",
        "pl_rebuild_atom",
        "pl_rebuild_implication",
        "pl_constant_falsity",
        "pl_constant_atom",
        "pl_constant_implication",
        "pl_satisfaction_falsity",
        "pl_satisfaction_atom",
        "pl_satisfaction_implication",
    ] {
        assert!(
            drv.facts().contains_key(key),
            "missing kernel-replayed recursion law {key}"
        );
    }

    let drv_hdr = run_file("test/phase5/recursion-headers.tex")
        .unwrap_or_else(|e| panic!("recursion-headers.tex failed: {e:?}"));
    for key in [
        "guarded_constant_falsity",
        "guarded_predicate_implication",
        "previous_recursion_implication",
        "binder_recursion_implication",
    ] {
        assert!(
            drv_hdr.facts().contains_key(key),
            "missing kernel-replayed recursion law {key}"
        );
    }

    let drv_wit = run_file("test/phase5/recursion-witnesses.tex")
        .unwrap_or_else(|e| panic!("recursion-witnesses.tex failed: {e:?}"));
    assert!(drv_wit.facts().contains_key("witness_copy_leaf"));
    assert!(drv_wit.facts().contains_key("witness_copy_node"));

    // Negative recursion soundness probes:
    // Build a base driver with `propositional.tex` + `recursion/well-founded-relation.tex` loaded.
    let mut base_lex = felix_syntax::Lexicon::builtins();
    let mut base_driver = ModuleDriver::new();
    {
        let target = felix_root.join("test/phase5/propositional-recursion.tex");
        let graph =
            felix_syntax::source_graph::resolve_source_graph_with_root(&target, &felix_root)
                .unwrap();
        let mut exported: std::collections::BTreeMap<std::path::PathBuf, felix_syntax::Lexicon> =
            std::collections::BTreeMap::new();
        for module in &graph.modules {
            if module.path.ends_with("propositional-recursion.tex") {
                for dep in &module.imports {
                    if let Some(dl) = exported.get(dep) {
                        base_lex
                            .merge_from(dl)
                            .expect("fixture syntax must be unambiguous");
                    }
                }
                break;
            }
            let mut lexicon = felix_syntax::Lexicon::builtins();
            for dep in &module.imports {
                if let Some(dl) = exported.get(dep) {
                    lexicon
                        .merge_from(dl)
                        .expect("fixture syntax must be unambiguous");
                }
            }
            let mut parser = felix_syntax::FelixParser::from_lexicon(&lexicon);
            let mut blocks = Vec::new();
            for (idx, chunk) in module.scan.chunks.iter().enumerate() {
                let fixity = module.scan.chunk_fixities.get(idx).copied().flatten();
                if felix_syntax::adapt::adapt_lexicon_for_chunk_with_fixity(
                    &mut lexicon,
                    chunk,
                    fixity,
                )
                .expect("fixture syntax must be unambiguous")
                {
                    parser = felix_syntax::FelixParser::from_lexicon(&lexicon);
                }
                blocks.push(parser.parse_block(chunk).unwrap());
            }
            let is_prelude = module.path.ends_with("prelude.tex");
            base_driver.check_blocks(&blocks, is_prelude).unwrap();
            exported.insert(module.canonical_path.clone(), lexicon);
        }
    }
    let mut check_bad_rec = |src: &str| -> Result<(), CheckingError> {
        let scan = felix_syntax::scan_complete_verification_text(
            felix_syntax::SourceDescriptor::new("rec-probe"),
            src,
        )
        .unwrap();
        let mut lex = base_lex.clone();
        let mut parser = felix_syntax::FelixParser::from_lexicon(&lex);
        let mut blocks = Vec::new();
        for (idx, chunk) in scan.chunks.iter().enumerate() {
            let fixity = scan.chunk_fixities.get(idx).copied().flatten();
            if felix_syntax::adapt::adapt_lexicon_for_chunk_with_fixity(&mut lex, chunk, fixity)
                .expect("fixture syntax must be unambiguous")
            {
                parser = felix_syntax::FelixParser::from_lexicon(&lex);
            }
            blocks.push(parser.parse_block(chunk).unwrap());
        }
        base_driver.check_blocks(&blocks, false)
    };

    // 1. Ill-founded non-structural self-call `badLoop(A, p ∝ q) = badLoop(A, p ∝ q)`
    let ill_founded = r#"
\begin{recursive-definition}\label{bad_loop}
Define $\badLoop{A}{p}$ recursively for $p\in\plform{A}$ as follows.
\begin{enumerate}
    \item[Falsity] $\badLoop{A}{\propbot}=\emptyset$.
    \item[Atom] $\badLoop{A}{\propvar{a}}=\emptyset$.
    \item[Implication] $\badLoop{A}{p\propto q}=\badLoop{A}{p\propto q}$.
\end{enumerate}
\end{recursive-definition}
"#;
    assert!(
        matches!(
            check_bad_rec(ill_founded),
            Err(CheckingError::RecursionInvalid(_))
        ),
        "ill-founded non-structural recursive call MUST be rejected"
    );

    // 2. Missing constructor case (omits Implication)
    let missing_ctor = r#"
\begin{recursive-definition}\label{bad_missing_ctor}
Define $\badMissing{A}{p}$ recursively for $p\in\plform{A}$ as follows.
\begin{enumerate}
    \item[Falsity] $\badMissing{A}{\propbot}=\emptyset$.
    \item[Atom] $\badMissing{A}{\propvar{a}}=\emptyset$.
\end{enumerate}
\end{recursive-definition}
"#;
    assert!(
        matches!(
            check_bad_rec(missing_ctor),
            Err(CheckingError::RecursionInvalid(_))
        ),
        "non-exhaustive recursive definition missing a constructor MUST be rejected"
    );

    // 3. Recursive call on non-recursive field `a`
    let bad_nonrec_arg = r#"
\begin{recursive-definition}\label{bad_nonrec_arg}
Define $\badNonRec{A}{p}$ recursively for $p\in\plform{A}$ as follows.
\begin{enumerate}
    \item[Falsity] $\badNonRec{A}{\propbot}=\emptyset$.
    \item[Atom] $\badNonRec{A}{\propvar{a}}=\badNonRec{A}{a}$.
    \item[Implication] $\badNonRec{A}{p\propto q}=\emptyset$.
\end{enumerate}
\end{recursive-definition}
"#;
    assert!(
        matches!(
            check_bad_rec(bad_nonrec_arg),
            Err(CheckingError::RecursionInvalid(_))
        ),
        "recursive call on non-recursive field MUST be rejected"
    );
}

#[test]
fn kernel_replayed_define_bycase_calc_and_take_steps() {
    let src = r#"
\begin{proposition}\label{test_define_and_calc}
For all $a$ we have $a = a$.
\end{proposition}
\begin{proof}
Fix $a$.
Let $b = a$.
\begin{align*}
    a &= b \\
      &= a
\end{align*}
Follows.
\end{proof}

\begin{proposition}\label{test_bycase}
For all $a, b$ we have if $a = b$ or $b = a$, then $a = b$.
\end{proposition}
\begin{proof}
Fix $a, b$.
Assume $a = b$ or $b = a$.
\begin{byCase}
    \caseOf{$a = b$.}
        Follows.
    \caseOf{$b = a$.}
        Follows.
\end{byCase}
\end{proof}

\begin{proposition}\label{test_take}
For all $A$ we have if there exists $x$ such that $x \in A$, then there exists $y$ such that $y \in A$.
\end{proposition}
\begin{proof}
Fix $A$.
Assume there exists $x$ such that $x \in A$.
Take $x$ such that $x \in A$.
Follows.
\end{proof}
"#;
    let scan = scan_complete_verification_text(SourceDescriptor::new("inline.tex"), src).unwrap();
    let parser = FelixParser::from_lexicon(&Lexicon::builtins());
    let blocks: Vec<_> = scan
        .chunks
        .iter()
        .map(|c| parser.parse_block(c).unwrap())
        .collect();
    let mut driver = ModuleDriver::new();
    driver
        .check_blocks(&blocks, false)
        .expect("Define, Calc, ByCase, and TakeVar must replay cleanly in felix-kernel");
    // All 3 proofs must be discharged purely via Obvious + kernel replay (0 Vampire requests)!
    assert_eq!(driver.emitted_requests().len(), 0);
    assert!(driver.facts().contains_key("test_define_and_calc"));
    assert!(driver.facts().contains_key("test_bycase"));
    assert!(driver.facts().contains_key("test_take"));
}

#[test]
fn magma_verifies_and_structure_probes_cannot_publish_false_results() {
    let lib_dir = crate::test_support::sources_root().join("library");
    let magma_path = lib_dir.join("algebra/magma.tex");
    assert!(magma_path.exists());
    let check_target = |path: &std::path::Path| -> Result<ModuleDriver, CheckingError> {
        let graph = felix_syntax::resolve_source_graph(path).unwrap();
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
                blocks.push(parser.parse_block(chunk).unwrap());
            }
            exported_lexicons.insert(module.canonical_path.clone(), lexicon);
            let is_prelude =
                module.path.file_name().and_then(|s| s.to_str()) == Some("prelude.tex");
            driver.check_blocks(&blocks, is_prelude)?;
        }
        Ok(driver)
    };

    check_target(&magma_path).expect("algebra/magma.tex must elaborate and check cleanly");

    let upstream = lib_dir.join("probe");
    let local = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../felix-cli/tests/fixtures/structure-guards");
    // These claims now elaborate over the carrier. Their attempted proofs
    // leave genuine obligations which the command-line regressions check.
    for probe in ["carrier_cast_bypass.tex", "separation_carrier_mismatch.tex"] {
        let driver = check_target(&upstream.join(probe)).expect("well-formed carrier claim");
        assert!(
            driver.has_pending_obligations(),
            "unexpected proof of {probe}"
        );
        assert!(driver.finish_module().is_err(), "published {probe}");
    }
    for (dir, rel) in [
        (&upstream, "ni_carrier_mismatch.tex"),
        (&upstream, "structure_adjective_raw_record.tex"),
        (&local, "structure_set_relation_bypass.tex"),
        (&local, "structure_alias_bypass.tex"),
        (&local, "structure_attributive_adjective.tex"),
        (&local, "structure_inline_term_bypass.tex"),
    ] {
        let p = dir.join(rel);
        let err = check_target(&p)
            .expect_err(&format!("probe {rel} MUST be rejected by soundness guard"));
        assert!(
            matches!(
                err,
                CheckingError::Elaboration(ElaborationError::StructureSoundness(_))
            ),
            "probe {rel} must fail with StructureSoundness (not UnsupportedSyntax), got {err:?}"
        );
    }

    let self_ref = lib_dir.join("probe/self_referential_bound.tex");
    {
        let err = check_target(&self_ref).expect_err("self_referential_bound.tex MUST be rejected");
        assert!(
            matches!(
                err,
                CheckingError::Elaboration(ElaborationError::SelfReferentialBound(_))
            ),
            "self_referential_bound.tex must fail with SelfReferentialBound, got {err:?}"
        );
    }
}

pub(super) fn boot_driver_with_prelude() -> (ModuleDriver, felix_syntax::Lexicon) {
    let prelude_path = crate::test_support::library_root().join("prelude.tex");
    let text = std::fs::read_to_string(&prelude_path).expect("read prelude.tex");
    let scan = felix_syntax::scan_complete_verification_text(
        felix_syntax::SourceDescriptor::new(prelude_path.display().to_string()),
        &text,
    )
    .unwrap();
    let mut lexicon = felix_syntax::Lexicon::builtins();
    let mut parser = felix_syntax::FelixParser::from_lexicon(&lexicon);
    let mut blocks = Vec::with_capacity(scan.chunks.len());
    for (idx, chunk) in scan.chunks.iter().enumerate() {
        let fixity = scan.chunk_fixities.get(idx).copied().flatten();
        if felix_syntax::adapt::adapt_lexicon_for_chunk_with_fixity(&mut lexicon, chunk, fixity)
            .expect("fixture syntax must be unambiguous")
        {
            parser = felix_syntax::FelixParser::from_lexicon(&lexicon);
        }
        blocks.push(parser.parse_block(chunk).unwrap());
    }
    let mut driver = ModuleDriver::new();
    driver.check_blocks(&blocks, true).expect("prelude checks");
    driver.drain_emitted_requests();
    (driver, lexicon)
}

pub(super) fn check_snippet(
    driver: &mut ModuleDriver,
    lexicon: &mut felix_syntax::Lexicon,
    tex: &str,
) -> Result<(), CheckingError> {
    let scan = felix_syntax::scan_complete_verification_text(
        felix_syntax::SourceDescriptor::new("snippet.tex"),
        tex,
    )
    .expect("scan snippet");
    let mut trial_lexicon = lexicon.clone();
    let mut parser = felix_syntax::FelixParser::from_lexicon(&trial_lexicon);
    let mut blocks = Vec::with_capacity(scan.chunks.len());
    for (idx, chunk) in scan.chunks.iter().enumerate() {
        let fixity = scan.chunk_fixities.get(idx).copied().flatten();
        if felix_syntax::adapt::adapt_lexicon_for_chunk_with_fixity(
            &mut trial_lexicon,
            chunk,
            fixity,
        )
        .expect("fixture syntax must be unambiguous")
        {
            parser = felix_syntax::FelixParser::from_lexicon(&trial_lexicon);
        }
        blocks.push(parser.parse_block(chunk).expect("parse snippet"));
    }
    driver.check_blocks(&blocks, false)?;
    *lexicon = trial_lexicon;
    Ok(())
}

#[test]
fn review_regression_proof_step_parity_and_induction_eligibility() {
    let cases: &[(&str, &str)] = &[
        (
            "mismatched Assume on implication",
            r#"
\begin{proposition}\label{p1}
For all $x$ we have if $x = x$, then $x = x$.
\end{proposition}
\begin{proof}
Fix $x$.
Assume $x = \emptyset$.
Follows by assumption.
\end{proof}
"#,
        ),
        (
            "mismatched Fix bound",
            r#"
\begin{proposition}\label{p2}
For every $x\in\emptyset$ we have $x = x$.
\end{proposition}
\begin{proof}
Fix $x\in\naturals$.
Follows.
\end{proof}
"#,
        ),
        (
            "Assume positive disjunct instead of negated disjunct",
            r#"
\begin{proposition}\label{p3}
For all $x$ we have $x = \emptyset$ or $x = x$.
\end{proposition}
\begin{proof}
Fix $x$.
Assume $x = \emptyset$.
Follows.
\end{proof}
"#,
        ),
        (
            "Justification::Assumption rejects non-assumed tautology",
            r#"
\begin{proposition}\label{p4}
For all $x$ we have $x = x$.
\end{proposition}
\begin{proof}
Fix $x$.
Follows by assumption.
\end{proof}
"#,
        ),
        (
            "ambiguous unnamed set induction",
            r#"
\begin{proposition}\label{p5}
Let $A,B$ be sets.
Then $A=A$.
\end{proposition}
\begin{proof}[Proof by \in-induction]
Follows.
\end{proof}
"#,
        ),
        (
            "set induction on Fix-bound variable",
            r#"
\begin{proposition}\label{p6}
For all sets $x$ we have $x=x$.
\end{proposition}
\begin{proof}
Fix $x$.
Show $x=x$.
\begin{subproof}[Proof by \in-induction on $x$]
    Follows.
\end{subproof}
Follows by assumption.
\end{proof}
"#,
        ),
    ];
    for (label, tex) in cases {
        let (mut d, mut lex) = boot_driver_with_prelude();
        let err = check_snippet(&mut d, &mut lex, tex)
            .expect_err(&format!("case `{label}` MUST be rejected"));
        if *label == "ambiguous unnamed set induction" {
            assert_eq!(
                err,
                CheckingError::AmbiguousInduction {
                    kind: InductionKind::Set,
                    reason: AmbiguousInductionReason::MultipleBinders(vec!["A".into(), "B".into()]),
                },
                "case `{label}` expected typed AmbiguousInduction"
            );
        } else {
            assert!(
                matches!(err, CheckingError::ProofStepMismatch(_)),
                "case `{label}` expected ProofStepMismatch, got {err:?}"
            );
        }
    }
}

#[test]
fn review_regression_guarded_decl_and_combined_alias_rejected() {
    let guarded_sig = r#"
\begin{signature}\label{s1}
Suppose $X = X$.
Then $\mybadop{X}$ is a set.
\end{signature}
"#;
    let guarded_fun = r#"
\begin{definition}\label{d1}
Suppose $\top$.
The guarded value of $X$ is $X$.
\end{definition}
"#;
    let combined_alias = r#"
\begin{definition}\label{d2}
The combined value of $X$, $\suc{X}$, is $X$.
\end{definition}
"#;
    for (label, tex) in [
        ("guarded signature", guarded_sig),
        ("guarded defn", guarded_fun),
        ("combined alias", combined_alias),
    ] {
        let (mut d, mut lex) = boot_driver_with_prelude();
        let err =
            check_snippet(&mut d, &mut lex, tex).expect_err(&format!("{label} MUST be rejected"));
        assert!(
            matches!(
                err,
                CheckingError::Elaboration(ElaborationError::UnsupportedSyntax(_))
            ),
            "{label} expected UnsupportedSyntax, got {err:?}"
        );
    }
}

#[test]
fn nested_proofs_share_a_depth_budget_and_release_it_on_return() {
    use super::proofs::MAX_PROOF_DEPTH;

    fn subclaims(nesting: usize) -> String {
        format!(
            "\\begin{{proposition}}\\label{{nested}} $\\emptyset = \\emptyset$. \\end{{proposition}}\n\
             \\begin{{proof}}\n{}Follows.\n{}\\end{{proof}}\n",
            "Show $\\emptyset = \\emptyset$.\n\\begin{subproof}\n".repeat(nesting),
            "\\end{subproof}\nFollows by assumption.\n".repeat(nesting),
        )
    }

    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let mut driver = ModuleDriver::new();
            let mut lex = Lexicon::builtins();
            // The outermost proof consumes one frame.
            for nesting in [MAX_PROOF_DEPTH, 4 * MAX_PROOF_DEPTH] {
                assert_eq!(
                    check_snippet(&mut driver, &mut lex, &subclaims(nesting)),
                    Err(CheckingError::ProofDepthLimitExceeded {
                        limit: MAX_PROOF_DEPTH,
                    })
                );
                assert_eq!(driver.proof_depth, 0);
                assert!(driver.facts().get("nested").is_none());
            }
            check_snippet(&mut driver, &mut lex, &subclaims(MAX_PROOF_DEPTH - 1))
                .expect("a complete proof at the depth limit must still replay");

            let siblings = format!(
                "\\begin{{proposition}}\\label{{siblings}} $\\emptyset = \\emptyset$. \\end{{proposition}}\n\
                 \\begin{{proof}}\n{}Follows by assumption.\n\\end{{proof}}\n",
                "Show $\\emptyset = \\emptyset$.\n\\begin{subproof} Follows. \\end{subproof}\n"
                    .repeat(2 * MAX_PROOF_DEPTH),
            );
            check_snippet(&mut driver, &mut lex, &siblings)
                .expect("sibling subproofs must reuse the same frame budget");
            assert_eq!(driver.proof_depth, 0);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn review_regression_nested_omitted_escape_taint_and_rollback() {
    let (mut driver, mut lex) = boot_driver_with_prelude();
    // 1. Failing proof containing a nested `Omitted.` must roll back `direct_escapes`.
    let failing_with_omitted = r#"
\begin{proposition}\label{fail_omitted}
For all $x$ we have $x = x$ and $x = \emptyset$.
\end{proposition}
\begin{proof}
Fix $x$.
Show $x = x$.
\begin{subproof}
    Omitted.
\end{subproof}
Follows by assumption.
\end{proof}
"#;
    assert!(check_snippet(&mut driver, &mut lex, failing_with_omitted).is_err());
    assert!(
        driver.direct_escapes().is_empty(),
        "failed proof must roll back nested Proof::Omitted escapes"
    );

    // 2. Succeeding proof with nested `Omitted.` records the escape and taints downstream users.
    let nested_omitted = r#"
\begin{proposition}\label{ok_omitted}
For all $x$ we have $x = \emptyset$.
\end{proposition}
\begin{proof}
Fix $x$.
Show $x = \emptyset$.
\begin{subproof}
    Omitted.
\end{subproof}
Follows by assumption.
\end{proof}

\begin{proposition}\label{uses_omitted}
For all $x$ we have $x = \emptyset$.
\end{proposition}
\begin{proof}
Follows by \auto{ok_omitted}.
\end{proof}
"#;
    check_snippet(&mut driver, &mut lex, nested_omitted).expect("nested omitted checks");
    assert_eq!(driver.direct_escapes().len(), 1);
    assert_eq!(
        driver.direct_escapes()[0].0,
        crate::authority::EscapeKind::Omitted
    );
    let auth1 = driver
        .authorities()
        .get("ok_omitted")
        .expect("ok_omitted auth");
    assert!(
        !auth1.safety.is_clean(),
        "ok_omitted must be tainted by nested Proof::Omitted"
    );
    let auth2 = driver
        .authorities()
        .get("uses_omitted")
        .expect("uses_omitted auth");
    assert!(
        !auth2.safety.is_clean(),
        "uses_omitted must inherit transitive AuthoritySafety taint from ok_omitted"
    );
}

#[test]
fn review_regression_relational_replacement_functionality_obligations() {
    let (mut driver, mut lex) = boot_driver_with_prelude();
    // Functional relational replacement `{ y | ∃x ∈ A. y = x }` closes purely in kernel (0 ATP requests).
    let functional = r#"
\begin{definition}\label{rel_ok}
$\relok{A} = \{ y \mid \exists x\in A. y = x \}$.
\end{definition}
"#;
    check_snippet(&mut driver, &mut lex, functional).expect("functional relational replacement");
    assert_eq!(
        driver.drain_emitted_requests().len(),
        0,
        "trivial functional relational replacement should close purely in kernel"
    );

    // Non-functional relational replacement `{ y | ∃x ∈ A. y = y }` MUST emit a functionality obligation!
    let nonfunctional = r#"
\begin{definition}\label{rel_bad}
$\relbad{A} = \{ y \mid \exists x\in A. y = y \}$.
\end{definition}
"#;
    check_snippet(&mut driver, &mut lex, nonfunctional)
        .expect("dry-run emits ATP obligation for nonfunctional relational replacement");
    let reqs = driver.drain_emitted_requests();
    assert_eq!(
        reqs.len(),
        1,
        "non-functional relational replacement MUST NOT be silently accepted without ATP obligation"
    );
    assert!(
        reqs[0].0.contains("relational_replacement"),
        "obligation marker should identify relational replacement, got {}",
        reqs[0].0
    );
}

#[test]
fn review_regression_local_finite_set_mem_iff_replays_in_kernel() {
    let (driver, _) = boot_driver_with_prelude();
    let gt = driver.closure().global_typing();
    let root = ProofContext::root(driver.foundation().clone(), gt.clone());
    let ctx = root
        .extend_binder(CoreType::Set)
        .extend_binder(CoreType::Set)
        .extend_binder(CoreType::Set);
    let a = CanonicalTerm::Bound(2);
    let b = CanonicalTerm::Bound(1);
    let c = CanonicalTerm::Bound(0);
    let empty = CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty);
    let ins = |x: CanonicalTerm<GlobalId>, s: CanonicalTerm<GlobalId>| {
        let pair_xx = CanonicalTerm::app(
            CanonicalTerm::app(
                CanonicalTerm::Intrinsic(CoreIntrinsicTag::PairSet),
                x.clone(),
            ),
            x,
        );
        let pair_ps = CanonicalTerm::app(
            CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::PairSet), pair_xx),
            s,
        );
        CanonicalTerm::app(
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::FamilyUnion),
            pair_ps,
        )
    };
    let set_abc = ins(a, ins(b, ins(c, empty)));
    let pf = crate::set_construction::prove_local_finite_set_mem_iff(&ctx, &set_abc)
        .expect("must recognize 3-element finite set literal")
        .expect("kernel proof must succeed");
    let closed_pf = forall_introduction_proof(
        &root,
        CoreType::Set,
        forall_introduction_proof(
            &root.extend_binder(CoreType::Set),
            CoreType::Set,
            forall_introduction_proof(
                &root
                    .extend_binder(CoreType::Set)
                    .extend_binder(CoreType::Set),
                CoreType::Set,
                pf,
            )
            .unwrap(),
        )
        .unwrap(),
    )
    .unwrap();
    let target_closed = closed_pf.statement().close().unwrap();
    replay_closed_derivation(
        driver.foundation(),
        &gt,
        &[],
        closed_pf.derivation(),
        &target_closed,
    )
    .expect(
        "finite set literal membership biconditional must independently replay in felix-kernel",
    );
}

#[test]
fn review_regression_open_local_exists_and_quantified_selected_import() {
    let (mut driver, mut lex) = boot_driver_with_prelude();
    let src = r#"
\begin{axiom}\label{all_three_sets}
For every $A, P, Q$ we have for every $x\in A$ we have
    $x\in P$ and $x\in Q$ and $x=x$.
\end{axiom}
\begin{proposition}\label{proj_two_under_forall}
For every $x\in A$ we have $x\in P$ and $x\in Q$.
\end{proposition}
\begin{proof}
Follows by \obv{all_three_sets}.
\end{proof}
\begin{proposition}\label{open_exists_package}
Suppose $s\in A$ and $t\in B$.
Suppose for every $x\in A$ we have $t\in B$ and $x=x$.
Then $s\in A$ and there exist $u,v$ such that $u\in A$ and $v\in B$ and
    for every $x\in A$ there exists $y\in B$ such that $x=x$.
\end{proposition}
\begin{proof}
Follows by \auto.
\end{proof}
"#;
    check_snippet(&mut driver, &mut lex, src)
        .expect("both propositions must replay in felix-kernel");
    let reqs = driver.drain_emitted_requests();
    assert!(
        reqs.is_empty(),
        "both open_exists_package and proj_two_under_forall must close with 0 ATP requests, got {:?}",
        reqs.iter().map(|(m, _)| m).collect::<Vec<_>>()
    );
}

#[test]
fn local_definition_prep_unfolds_struct_hyp_modulo_alias_and_validates_refs() {
    let (mut driver, mut lex) = boot_driver_with_prelude();
    let src = r#"
\begin{struct}\label{toy_space}
A semigroup $M$ is a onesorted structure such that
\begin{enumerate}
    \item\label{toy_sym}
        for all $x,y\in\carrier[M]$ we have if $x \in y$, then $y \in x$.
    \item\label{toy_refl}
        for every $x\in\carrier[M]$ we have $x \in x$.
\end{enumerate}
\end{struct}
\begin{proposition}\label{toy_local_def_with_alias}
Let $M$ be a semigroup.
Let $u,v\in\carrier[M]$.
Suppose $u \in v$.
Let $w = u$.
Then $v \in w$.
\end{proposition}
\begin{proof}
Follows by \auto{toy_refl}.
\end{proof}
"#;
    check_snippet(&mut driver, &mut lex, src).expect(
        "local definition preparation must unfold toy_space and replay purely in felix-kernel",
    );
    let reqs = driver.drain_emitted_requests();
    assert!(
        reqs.is_empty(),
        "toy_local_def_with_alias must close purely in felix-kernel with 0 ATP requests, got {:?}",
        reqs.iter().map(|(m, _)| m).collect::<Vec<_>>()
    );
    // Unknown reference labels must still be rejected even when local definition prep would apply.
    let bad = r#"
\begin{proposition}\label{toy_unknown_ref}
Let $M$ be a semigroup.
Let $u\in\carrier[M]$.
Then $u \in u$.
\end{proposition}
\begin{proof}
Follows by \auto{definitely_nonexistent_lemma}.
\end{proof}
"#;
    let err =
        check_snippet(&mut driver, &mut lex, bad).expect_err("unknown citation must be rejected");
    assert!(
        matches!(err, CheckingError::UnknownReference(ref r) if r == "definitely_nonexistent_lemma"),
        "expected UnknownReference, got {err:?}"
    );
}

#[test]
fn review_round2_obvious_ref_validation_and_multi_hop_symmetric_local_def_prep() {
    let (mut driver, mut lex) = boot_driver_with_prelude();
    // 1. `Justification::ObviousReferences` must reject unknown citations even when
    //    the goal is locally provable by `Obvious` from active assumptions.
    let bad_obv = r#"
\begin{proposition}\label{obv_unknown_ref}
Let $A$ be a set.
Suppose $A = A$.
Then $A = A$.
\end{proposition}
\begin{proof}
Follows by \obv{missing_obvious_citation}.
\end{proof}
"#;
    let err = check_snippet(&mut driver, &mut lex, bad_obv)
        .expect_err("unknown citation in \\obv{...} must be rejected");
    assert!(
        matches!(err, CheckingError::UnknownReference(ref r) if r == "missing_obvious_citation"),
        "expected UnknownReference for \\obv, got {err:?}"
    );

    // 2. Two-hop non-struct predicate chain `P(x) <-> Q(x)`, `Q(x) <-> R(x)`,
    //    `R(x) <-> (x = \emptyset)` with symmetric goal `\emptyset = a` must close
    //    purely inside `felix-kernel` via `try_prove_by_local_definition_prep`.
    let chain_src = r#"
\begin{definition}\label{pred_r}
$x$ is rgood iff $x = \emptyset$.
\end{definition}
\begin{definition}\label{pred_q}
$x$ is qgood iff $x$ is rgood.
\end{definition}
\begin{definition}\label{pred_p}
$x$ is pgood iff $x$ is qgood.
\end{definition}
\begin{proposition}\label{two_hop_sym_eq}
Let $a$ be a set.
Suppose $a$ is pgood.
Then $\emptyset = a$.
\end{proposition}
\begin{proof}
Follows by \auto{pred_r}.
\end{proof}
"#;
    check_snippet(&mut driver, &mut lex, chain_src)
        .expect("2-hop predicate chain + symmetric equality must replay in felix-kernel");
    let reqs = driver.drain_emitted_requests();
    assert!(
        reqs.is_empty(),
        "two_hop_sym_eq must close purely in felix-kernel with 0 ATP requests, got {:?}",
        reqs.iter().map(|(m, _)| m).collect::<Vec<_>>()
    );

    // 3. `Proof::DefineTyped` type mismatch and `Proof::ByOrdInduction` on empty scope
    //    must be rejected strictly instead of silently succeeding.
    let bad_typed_def = r#"
\begin{proposition}\label{bad_typed_def_prop}
Let $A$ be a set.
Then $A = A$.
\end{proposition}
\begin{proof}
Let $f : \Set\to\Set = A$.
Follows.
\end{proof}
"#;
    let err_td = check_snippet(&mut driver, &mut lex, bad_typed_def)
        .expect_err("mistyped DefineTyped must be rejected");
    assert!(
        matches!(err_td, CheckingError::ProofStepMismatch(_)),
        "expected ProofStepMismatch for mistyped DefineTyped, got {err_td:?}"
    );

    let bad_ord_ind = r#"
\begin{proposition}\label{bad_ord_ind_prop}
$\emptyset = \emptyset$.
\end{proposition}
\begin{proof}[Proof by transfinite induction]
Omitted.
\end{proof}
"#;
    let err_ord = check_snippet(&mut driver, &mut lex, bad_ord_ind)
        .expect_err("ByOrdInduction without variable or universal goal must be rejected");
    assert!(
        matches!(err_ord, CheckingError::ProofStepMismatch(_)),
        "expected ProofStepMismatch for invalid ByOrdInduction, got {err_ord:?}"
    );

    // 4. Conjunctive predicate definition asserting `$X$ is a <struct> and $X$ is <set_adj>`
    //    must reject the raw set adjective on `X` (`StructureSoundness`), blocking the bypass.
    let bad_conj_struct = r#"
\begin{struct}\label{toy_magma}
A toymagma $M$ is a onesorted structure.
\end{struct}
\begin{definition}\label{plain_nonempty_adj}
$X$ is plainnonempty iff there exists $x$ such that $x \in X$.
\end{definition}
\begin{definition}\label{bypass_raw_magma_adj}
$X$ is rawbypass iff $X$ is a toymagma and $X$ is plainnonempty.
\end{definition}
"#;
    let err_cs = check_snippet(&mut driver, &mut lex, bad_conj_struct)
        .expect_err("conjunctive definition applying plain set adjective to struct var must fail");
    assert!(
        matches!(
            err_cs,
            CheckingError::Elaboration(ElaborationError::StructureSoundness(_))
        ),
        "expected StructureSoundness, got {err_cs:?}"
    );
}

fn run_phase5_fixture(rel: &str) -> Result<ModuleDriver, CheckingError> {
    let felix_root = crate::test_support::sources_root();
    let target = felix_root.join(rel);
    let graph = felix_syntax::resolve_source_graph(&target)
        .unwrap_or_else(|e| panic!("resolve_source_graph failed for {rel}: {e:?}"));
    let mut driver = ModuleDriver::new();
    let mut exported_lexicons: std::collections::BTreeMap<
        std::path::PathBuf,
        felix_syntax::Lexicon,
    > = std::collections::BTreeMap::new();
    let total = graph.modules.len();
    for (mod_idx, module) in graph.modules.iter().enumerate() {
        if mod_idx + 1 == total {
            // Keep only ATP obligations emitted by the target fixture itself.
            let _ = driver.drain_emitted_requests();
        }
        let mut lexicon = felix_syntax::Lexicon::builtins();
        for dep in &module.imports {
            if let Some(dep_lex) = exported_lexicons.get(dep) {
                lexicon
                    .merge_from(dep_lex)
                    .expect("fixture syntax must be unambiguous");
            }
        }
        let mut parser = felix_syntax::FelixParser::from_lexicon(&lexicon);
        let mut blocks = Vec::with_capacity(module.scan.chunks.len());
        for (idx, chunk) in module.scan.chunks.iter().enumerate() {
            let fixity = module.scan.chunk_fixities.get(idx).copied().flatten();
            if felix_syntax::adapt::adapt_lexicon_for_chunk_with_fixity(&mut lexicon, chunk, fixity)
                .expect("fixture syntax must be unambiguous")
            {
                parser = felix_syntax::FelixParser::from_lexicon(&lexicon);
            }
            blocks.push(
                parser
                    .parse_block(chunk)
                    .unwrap_or_else(|e| panic!("parse failed in {rel}: {e:?}")),
            );
        }
        let is_prelude = module.path.ends_with("prelude.tex");
        driver.check_blocks(&blocks, is_prelude)?;
        exported_lexicons.insert(module.canonical_path.clone(), lexicon);
    }
    Ok(driver)
}

#[test]
fn phase5_contextual_abbreviations_apply_and_anti_hijack() {
    let felix_root = crate::test_support::sources_root();
    assert!(felix_root.join("test/phase5").exists());
    // 1. Positive contextual abbreviation & multi-structure receiver resolution fixtures
    for rel in [
        "test/phase5/exact-contextual-abbreviation.tex",
        "test/phase5/exact-contextual-abbreviation-consumer.tex",
        "test/phase5/grouped-structure-assumption.tex",
        "test/phase5/structure-receiver-filtered.tex",
    ] {
        let drv = run_phase5_fixture(rel)
            .unwrap_or_else(|e| panic!("positive contextual fixture {rel} failed: {e:?}"));
        assert!(
            drv.emitted_requests().is_empty(),
            "positive contextual fixture {rel} should replay cleanly without ATP, emitted {:?}",
            drv.emitted_requests()
                .iter()
                .map(|(m, _)| m)
                .collect::<Vec<_>>()
        );
    }

    // 2. Negative ambiguity, missing receiver, and duplicate structure binder fixtures
    for rel in [
        "test/phase5/exact-contextual-abbreviation-missing.tex",
        "test/phase5/exact-contextual-abbreviation-ambiguous.tex",
        "test/phase5/contextual-receiver-ambiguous.tex",
        "test/phase5/grouped-structure-duplicate.tex",
        "test/phase5/grouped-structure-receiver-ambiguous.tex",
        "test/phase5/structure-receiver-ambiguous.tex",
    ] {
        let err = run_phase5_fixture(rel)
            .expect_err(&format!("negative contextual fixture {rel} must fail"));
        assert!(
            matches!(
                err,
                CheckingError::Elaboration(ElaborationError::StructureSoundness(_))
            ),
            "expected StructureSoundness for {rel}, got {err:?}"
        );
    }

    // 3. Standalone `\begin{signature}` declaring `\apply` and `exact-application*.tex`
    let (mut driver, mut lex) = boot_driver_with_prelude();
    let sig_apply_src = r#"
\begin{signature}\label{my_apply_sig}
$\apply{f}{x}$ is a set.
\end{signature}
\begin{proposition}\label{sig_apply_surface_eq}
$f(x) = \apply{f}{x}$.
\end{proposition}
\begin{proof}
Follows.
\end{proof}
"#;
    check_snippet(&mut driver, &mut lex, sig_apply_src)
        .expect("standalone \\begin{signature} declaring \\apply must resolve f(x)");
    assert!(
        driver.drain_emitted_requests().is_empty(),
        "f(x) = \\apply{{f}}{{x}} must close purely in kernel by reflexivity"
    );
    let apply_drv = run_phase5_fixture("test/phase5/exact-application.tex")
        .expect("exact-application.tex must elaborate cleanly in offline mode");
    let surface = apply_drv
        .facts()
        .get("phase5_application_surface")
        .expect("phase5_application_surface");
    let explicit = apply_drv
        .facts()
        .get("phase5_application_explicit")
        .expect("phase5_application_explicit");
    assert_eq!(
        surface.term(),
        explicit.term(),
        "surface f(x) and explicit \\apply{{f}}{{x}} must lower identically"
    );
    let missing_err = run_phase5_fixture("test/phase5/exact-application-missing.tex")
        .expect_err("exact-application-missing.tex must reject undeclared apply");
    assert!(
        matches!(
            missing_err,
            CheckingError::Elaboration(ElaborationError::UnknownSymbol(ref s)) if s == "apply"
        ),
        "expected UnknownSymbol(\"apply\"), got {missing_err:?}"
    );

    // 4. Anti-hijack regression (`library/probe/contextual_hijack.tex`):
    //    `attack_impossible_magma` must bind `a \cdot b` to the SAME receiver `G` as `\mul(a, b)`
    //    (so `a \cdot b != \mul(a, b)` is self-contradictory, never hijacked to a separate receiver).
    let hijack_drv = run_phase5_fixture("library/probe/contextual_hijack.tex")
        .expect("contextual_hijack.tex elaborates to an unprovable obligation in offline mode");
    let hijack_reqs = hijack_drv.emitted_requests();
    assert!(
        hijack_reqs
            .iter()
            .any(|(m, _)| m == "attack_impossible_magma_exists"),
        "contextual_hijack must NOT prove attack_impossible_magma_exists in kernel"
    );
    let attack_fact = hijack_drv
        .facts()
        .get("attack_impossible_magma_exists")
        .expect("attack_impossible_magma_exists fact");
    // Both sides of the inequality inside `∃G. magma(G) ∧ ∃a,b ∈ carrier[G]. lhs ≠ rhs`
    // must be syntactically identical (`mul(G, a, b) == mul(G, a, b)`), proving zero hijack!
    fn contains_self_ineq(t: &CanonicalTerm<GlobalId>) -> bool {
        match t {
            CanonicalTerm::Not(inner) => match inner.as_ref() {
                CanonicalTerm::Eq(CoreType::Set, l, r) if l == r => true,
                other => contains_self_ineq(other),
            },
            CanonicalTerm::And(a, b)
            | CanonicalTerm::Or(a, b)
            | CanonicalTerm::Imp(a, b)
            | CanonicalTerm::App(a, b)
            | CanonicalTerm::Eq(_, a, b) => contains_self_ineq(a) || contains_self_ineq(b),
            CanonicalTerm::Forall(_, b)
            | CanonicalTerm::Exists(_, b)
            | CanonicalTerm::Lam(_, b) => contains_self_ineq(b),
            _ => false,
        }
    }
    assert!(
        contains_self_ineq(attack_fact.term()),
        "contextual_hijack must resolve `a \\cdot b` to the same `G` as `\\mul(a, b)`, got {:?}",
        attack_fact.term()
    );
}

#[test]
fn phase5_quantified_calc_and_embedded_quantifiers() {
    let felix_root = crate::test_support::sources_root();
    assert!(felix_root.join("test/phase5").exists());
    // 1. Quantified `align*` chained derivation block (`exact-proof-local-reasoning.tex`)
    let calc_drv = run_phase5_fixture("test/phase5/exact-proof-local-reasoning.tex")
        .expect("exact-proof-local-reasoning.tex (quantified align*) must pass");
    assert!(
        calc_drv
            .facts()
            .contains_key("calculation_quantified_exact"),
        "calculation_quantified_exact fact must be recorded"
    );

    // 2. Non-subject embedded natural-language quantified terms (`exact-quantified-proposition-terms.tex`
    //    and `datatype-rich-domain.tex`)
    let qprop_drv = run_phase5_fixture("test/phase5/exact-quantified-proposition-terms.tex")
        .expect("exact-quantified-proposition-terms.tex must pass");
    assert!(
        qprop_drv.emitted_requests().is_empty(),
        "exact-quantified-proposition-terms.tex should replay purely in kernel"
    );
    let rich_drv = run_phase5_fixture("test/phase5/datatype-rich-domain.tex")
        .expect("datatype-rich-domain.tex must pass");
    assert!(
        rich_drv.emitted_requests().is_empty(),
        "datatype-rich-domain.tex should replay purely in kernel"
    );

    // 3. `Defn::Fun` with `Term::Quantified` body must error explicitly (never silent `Ok(())`)
    let qterm_err = run_phase5_fixture("test/phase5/exact-quantified-term-valued.tex")
        .expect_err("exact-quantified-term-valued.tex must be rejected");
    assert!(
        matches!(
            qterm_err,
            CheckingError::Elaboration(ElaborationError::UnsupportedSyntax(ref msg))
                if msg.contains("quantified term requires a containing proposition")
        ),
        "expected quantified-term-in-fun rejection, got {qterm_err:?}"
    );
}

#[test]
fn phase5_implicit_proofs_and_canonical_definition_evidence() {
    let felix_root = crate::test_support::sources_root();
    assert!(felix_root.join("test/phase5").exists());
    // 1. Claims without explicit `\begin{proof}...\end{proof}` are checked via implicit proof
    let imp_drv = run_phase5_fixture("test/phase5/exact-first-order-implicit.tex")
        .expect("exact-first-order-implicit.tex must pass");
    assert!(
        imp_drv.facts().contains_key("subseteq_refl"),
        "subseteq_refl must be recorded by implicit proof discharge"
    );
    run_phase5_fixture("test/phase5/exact-proofs.tex")
        .expect("exact-proofs.tex (mixed implicit & explicit proofs) must pass");

    // Positive trivial implicit claim closes purely in kernel (0 ATP requests),
    // while a false claim without `\begin{proof}` MUST emit an ATP obligation (never silently accepted).
    let (mut driver, mut lex) = boot_driver_with_prelude();
    let trivial_implicit = r#"
\begin{proposition}\label{trivial_no_proof}
Let $A$ be a set.
Then $A = A$.
\end{proposition}
"#;
    check_snippet(&mut driver, &mut lex, trivial_implicit)
        .expect("trivial implicit claim must replay cleanly");
    assert!(
        driver.drain_emitted_requests().is_empty(),
        "trivial implicit claim `A = A` must close purely in kernel with 0 ATP obligations"
    );
    let false_implicit = r#"
\begin{proposition}\label{false_no_proof}
Let $A, B$ be sets.
Then $A = B$.
\end{proposition}
"#;
    assert!(
        check_snippet(&mut driver, &mut lex, false_implicit).is_err(),
        "false claim without proof block must reject directly in Obvious with zero ATP fallback"
    );
    assert!(
        driver.drain_emitted_requests().is_empty(),
        "rejected implicit claim must not leak any deferred ATP obligations"
    );
    assert!(
        !driver.facts().contains_key("false_no_proof"),
        "rejected implicit claim must not publish a fact"
    );

    // 2. `by definition` without canonical definition evidence must be rejected
    let unused_def_err = run_phase5_fixture("test/phase5/exact-obvious-unused-definition.tex")
        .expect_err("exact-obvious-unused-definition.tex must be rejected");
    assert!(
        matches!(
            unused_def_err,
            CheckingError::ProofStepMismatch(ref msg) if msg.contains("canonical definition")
        ),
        "expected canonical definition evidence error, got {unused_def_err:?}"
    );
}

#[test]
fn phase5_structure_laws_extensionality_and_nested_induction() {
    let felix_root = crate::test_support::sources_root();
    assert!(felix_root.join("test/phase5").exists());
    // 1. Structure internal generated laws (`selectordistinctpair_*_and_*`, `inherit_*`)
    let inh_drv = run_phase5_fixture("test/phase5/exact-structure-inheritance.tex")
        .expect("exact-structure-inheritance.tex must pass");
    for law in [
        "matrix_leftselectordistinctpair_carrier_and_matrixPoint",
        "matrix_leftinherit_matrix_base",
        "matrix_diamondinherit_matrix_left",
        "matrix_diamondinherit_matrix_right",
    ] {
        let fact = inh_drv
            .facts()
            .get(law)
            .unwrap_or_else(|| panic!("missing generated structure law {law}"));
        assert_ne!(*fact.term(), CanonicalTerm::Truth);
        assert!(
            inh_drv
                .authorities()
                .get(law)
                .is_some_and(|a| a.safety == crate::authority::AuthoritySafety::Clean),
            "generated structure law {law} must have clean kernel authority"
        );
    }
    run_phase5_fixture("test/phase5/exact-structure-reduct.tex")
        .expect("exact-structure-reduct.tex must pass");
    run_phase5_fixture("test/phase5/exact-structure-aggregate-syntax.tex")
        .expect("exact-structure-aggregate-syntax.tex must pass");

    // 2. Pure-kernel StructureExt, SetExt, and local alias normalization
    for (rel, expected_fact) in [
        (
            "test/phase5/exact-record-extensionality.tex",
            "matrix_left_record_extensionality",
        ),
        (
            "test/phase5/exact-record-alias-normalization.tex",
            "matrix_left_record_alias_normalization",
        ),
        (
            "test/phase5/definition-set-extensionality.tex",
            "chained_definition_set_extensionality",
        ),
    ] {
        let drv = run_phase5_fixture(rel)
            .unwrap_or_else(|e| panic!("pure-kernel extensionality fixture {rel} failed: {e:?}"));
        assert!(
            drv.emitted_requests().is_empty(),
            "pure-kernel extensionality fixture {rel} must emit 0 ATP requests, got {:?}",
            drv.emitted_requests()
                .iter()
                .map(|(m, _)| m)
                .collect::<Vec<_>>()
        );
        assert!(
            drv.facts().contains_key(expected_fact) || !drv.facts().is_empty(),
            "expected checked facts in {rel}"
        );
    }
    for rel in [
        "test/phase5/exact-record-extensionality-incomplete.tex",
        "test/phase5/exact-record-theorem-equality-no-alias.tex",
        "test/phase5/exact-set-extensionality-mismatch.tex",
    ] {
        let err = run_phase5_fixture(rel)
            .expect_err(&format!("negative extensionality fixture {rel} must fail"));
        assert!(
            matches!(err, CheckingError::ProofStepMismatch(_)),
            "expected ProofStepMismatch for {rel}, got {err:?}"
        );
    }

    // 3. Nested set induction + uncurried conjunction assumption
    let ind_drv = run_phase5_fixture("test/phase5/exact-induction-nested.tex")
        .expect("exact-induction-nested.tex must pass");
    assert!(
        ind_drv.facts().contains_key("phase5_nested_set_induction"),
        "phase5_nested_set_induction fact must exist"
    );
}

#[test]
fn review_audit_regression_soundness_verbnot_calc_and_struct_rollback() {
    // 1. Binder-shadowing must NOT pop outer structure annotation (`shadow_bypass_taut`)
    {
        let (mut driver, mut lex) = boot_driver_with_prelude();
        let err = check_snippet(
            &mut driver,
            &mut lex,
            r#"
\begin{struct}\label{rev_magma}
A rev magma $A$ is a onesorted structure equipped with
\begin{enumerate}
    \item $\revop$;
\end{enumerate}
such that
\begin{enumerate}
    \item\label{rev_refl} $A = A$.
\end{enumerate}
\end{struct}
\begin{proposition}\label{shadow_bypass_taut}
Let $G$ be a rev magma.
Suppose for all $G \in \emptyset$ we have $G = G$.
Then $\pow{G} = \pow{G}$.
\end{proposition}
\begin{proof}
Follows by \auto.
\end{proof}
"#,
        )
        .expect_err("inner shadowed quantifier must be rejected as duplicate local binder");
        assert!(
            matches!(
                err,
                CheckingError::Elaboration(ElaborationError::DuplicateParameter(_))
            ),
            "expected DuplicateParameter for shadowed quantifier (Elaboration.hs:9502-9510), got {err:?}"
        );
        // A non-shadowing quantifier cannot make the record a powerset operand.
        let (mut driver_d, mut lex_d) = boot_driver_with_prelude();
        let err_distinct = check_snippet(
            &mut driver_d,
            &mut lex_d,
            r#"
\begin{struct}\label{rev_magma_d}
A rev magma d $A$ is a onesorted structure equipped with
\begin{enumerate}
    \item $\revopd$;
\end{enumerate}
such that
\begin{enumerate}
    \item\label{rev_refld} $A = A$.
\end{enumerate}
\end{struct}
\begin{proposition}\label{distinct_binder_taut}
Let $G$ be a rev magma d.
Suppose for all $x \in \emptyset$ we have $x = x$.
Then $\pow{G} = \pow{G}$.
\end{proposition}
\begin{proof}
Follows by \auto.
\end{proof}
"#,
        )
        .expect_err("inner quantifier must not strip outer structure soundness");
        assert!(
            matches!(
                err_distinct,
                CheckingError::Elaboration(ElaborationError::StructureSoundness(_))
            ),
            "expected StructureSoundness after distinct quantifier, got {err_distinct:?}"
        );
    }

    // 2. Shadowed quantifier `for every G` is rejected per Haskell `Elaboration.hs:9502-9510`,
    //    while a distinct variable `x` preserves omitted `\carrier` resolution to outer magma `G`.
    {
        let (mut driver, mut lex) = boot_driver_with_prelude();
        let err_shadow = check_snippet(
            &mut driver,
            &mut lex,
            r#"
\begin{struct}\label{rev_magma2}
A rev magma two $A$ is a onesorted structure equipped with
\begin{enumerate}
    \item $\revoptwo$;
\end{enumerate}
such that
\begin{enumerate}
    \item\label{rev_refl2} $A = A$.
\end{enumerate}
\end{struct}
\begin{proposition}\label{shadow_receiver_bad}
Let $G$ be a rev magma two.
Let $S$ be a set.
Suppose $S = \carrier[G]$.
Then for every $G \in S$ we have $G \in \carrier$.
\end{proposition}
\begin{proof}
Fix $G \in S$.
Follows.
\end{proof}
"#,
        )
        .expect_err("shadowed quantifier `for every G` must be rejected");
        assert!(matches!(
            err_shadow,
            CheckingError::Elaboration(ElaborationError::DuplicateParameter(_))
        ));
        let (mut driver_r, mut lex_r) = boot_driver_with_prelude();
        check_snippet(
            &mut driver_r,
            &mut lex_r,
            r#"
\begin{struct}\label{rev_magma2_d}
A rev magma two d $A$ is a onesorted structure equipped with
\begin{enumerate}
    \item $\revoptwod$;
\end{enumerate}
such that
\begin{enumerate}
    \item\label{rev_refl2d} $A = A$.
\end{enumerate}
\end{struct}
\begin{proposition}\label{distinct_receiver_ok}
Let $G$ be a rev magma two d.
Let $S$ be a set.
Suppose $S = \carrier[G]$.
Then for every $x \in S$ we have $x \in \carrier$.
\end{proposition}
\begin{proof}
Fix $x \in S$.
Follows.
\end{proof}
"#,
        )
        .expect("omitted \\carrier inside quantifier must resolve to outer magma G");
        assert!(
            driver_r.drain_emitted_requests().is_empty(),
            "distinct_receiver_ok must close purely in kernel via S = carrier[G_outer]"
        );
    }

    // 3. Structure soundness must be enforced inside proofs after header `Suppose` AND `Proof::Assume`
    {
        let (mut driver, mut lex) = boot_driver_with_prelude();
        check_snippet(
            &mut driver,
            &mut lex,
            r#"
\begin{struct}\label{rev_magma3}
A rev magma three $A$ is a onesorted structure equipped with
\begin{enumerate}
    \item $\revopthree$;
\end{enumerate}
such that
\begin{enumerate}
    \item\label{rev_refl3} $A = A$.
\end{enumerate}
\end{struct}
"#,
        )
        .expect("register rev_magma3");

        let err_suppose = check_snippet(
            &mut driver,
            &mut lex,
            r#"
\begin{proposition}\label{suppose_proof_bypass}
Suppose $G$ is a rev magma three.
Then $\carrier[G] = \carrier[G]$.
\end{proposition}
\begin{proof}
$\pow{G} = \pow{G}$ by \auto.
Follows.
\end{proof}
"#,
        )
        .expect_err("header Suppose struct must enforce StructureSoundness inside proof body");
        assert!(
            matches!(
                err_suppose,
                CheckingError::Elaboration(ElaborationError::StructureSoundness(_))
            ),
            "expected StructureSoundness in proof after Suppose, got {err_suppose:?}"
        );

        let err_assume = check_snippet(
            &mut driver,
            &mut lex,
            r#"
\begin{proposition}\label{assume_proof_bypass}
For every set $G$, if $G$ is a rev magma three then $\carrier[G] = \carrier[G]$.
\end{proposition}
\begin{proof}
Fix $G$.
Assume $G$ is a rev magma three.
$\pow{G} = \pow{G}$ by \auto.
Follows.
\end{proof}
"#,
        )
        .expect_err("Proof::Assume struct must enforce StructureSoundness in proof tail");
        assert!(
            matches!(
                err_assume,
                CheckingError::Elaboration(ElaborationError::StructureSoundness(_))
            ),
            "expected StructureSoundness after Proof::Assume, got {err_assume:?}"
        );
    }

    // 4. `VerbPhrase::VerbNot` with embedded `Term::Quantified` must negate OUTSIDE the quantifier
    //    (`¬∃y. hits(∅, y)`, NOT `∃y. ¬hits(∅, y)`)
    {
        let (mut driver, mut lex) = boot_driver_with_prelude();
        check_snippet(
            &mut driver,
            &mut lex,
            r#"
\begin{definition}\label{rev_hits}
$x$ revhits $y$ iff $x = y$.
\end{definition}
\begin{proposition}\label{rev_verbnot_quant}
Suppose $\emptyset$ does not revhit some set $y$.
Then $\bot$.
\end{proposition}
\begin{proof}
Follows by \auto{rev_hits}.
\end{proof}
"#,
        )
        .expect("elaborate VerbNot with embedded quantified term");
        let fact = driver
            .facts()
            .get("rev_verbnot_quant")
            .expect("rev_verbnot_quant fact");
        // Statement must be `(¬∃y. rev_hits(∅, y)) → ⊥` (`Not(Exists(..))`, never `Exists(Not(..))`).
        match fact.term() {
            CanonicalTerm::Imp(prem, concl) => {
                assert_eq!(**concl, CanonicalTerm::Falsum);
                assert!(
                    matches!(prem.as_ref(), CanonicalTerm::Not(inner) if matches!(inner.as_ref(), CanonicalTerm::Exists(CoreType::Set, _))),
                    "VerbNot must negate OUTSIDE embedded quantifier (`¬∃y. P`), got {prem:?}"
                );
            }
            other => panic!("expected Imp(Not(Exists(..)), Falsum), got {other:?}"),
        }
    }

    // 5. Quantified `align*`: self-referential bound rejected, mixed-relation composition works,
    //    and missing composition theorem is explicitly rejected
    {
        let (mut driver, mut lex) = boot_driver_with_prelude();
        let err_selfref = check_snippet(
            &mut driver,
            &mut lex,
            r#"
\begin{proposition}\label{calc_selfref_err}
$\emptyset = \emptyset$.
\end{proposition}
\begin{proof}
For all $x \in x$
\begin{align*}
    x &= x
\end{align*}
Follows.
\end{proof}
"#,
        )
        .expect_err("self-referential bound in quantified align* must be rejected");
        assert!(
            matches!(
                err_selfref,
                CheckingError::Elaboration(ElaborationError::SelfReferentialBound(_))
            ),
            "expected SelfReferentialBound in quantified align*, got {err_selfref:?}"
        );

        check_snippet(
            &mut driver,
            &mut lex,
            r#"
\begin{definition}\label{rev_le}
$A \revle B$ iff for every $x \in A$ we have $x \in B$.
\end{definition}
\begin{definition}\label{rev_lt}
$A \revlt B$ iff $A \revle B$ and $A \neq B$.
\end{definition}
\begin{composition}\label{rev_le_lt_comp}
Suppose $A \revle B \revlt C$.
Then $A \revlt C$.
\end{composition}
\begin{proof}
Follows by \auto{rev_le,rev_lt,setext}.
\end{proof}
\begin{proposition}\label{calc_mixed_quant_ok}
Suppose for all $x \in A$ we have $x \revle B$ and $B \revlt C$.
Then for all $x \in A$ we have $x \revlt C$.
\end{proposition}
\begin{proof}
For all $x \in A$
\begin{align*}
    x &\revle B \\
      &\revlt C
\end{align*}
Follows by assumption.
\end{proof}
"#,
        )
        .expect("mixed-relation quantified align* must compose via registered composition law");
        let reqs = driver.drain_emitted_requests();
        assert!(
            !reqs.iter().any(|(m, _)| m == "calc_mixed_quant_ok"),
            "calc_mixed_quant_ok must close purely in kernel, emitted {reqs:?}"
        );

        let err_bad_comp = check_snippet(
            &mut driver,
            &mut lex,
            r#"
\begin{definition}\label{rev_p}
$x \revrelp y$ iff $x = y$.
\end{definition}
\begin{definition}\label{rev_q}
$x \revrelq y$ iff $x = y$.
\end{definition}
\begin{proposition}\label{calc_bad_comp_err}
For all $x$ we have $x \revrelq x$.
\end{proposition}
\begin{proof}
For all $x$
\begin{align*}
    x &\revrelp x \text{ by definition} \\
      &\revrelq x \text{ by definition}
\end{align*}
Follows by \auto{rev_q}.
\end{proof}
"#,
        )
        .expect_err("uncomposable quantified align* links must fail explicitly");
        assert!(
            matches!(err_bad_comp, CheckingError::ProofStepMismatch(ref msg) if msg.contains("composition")),
            "expected missing composition error, got {err_bad_comp:?}"
        );
    }

    // 6. Non-abbreviation `Defn::Op` must NOT inject unmentioned `LetStruct` as hidden parameter
    {
        let (mut driver, mut lex) = boot_driver_with_prelude();
        let err = check_snippet(
            &mut driver,
            &mut lex,
            r#"
\begin{struct}\label{rev_magma6}
A rev magma six $A$ is a onesorted structure equipped with
\begin{enumerate}
    \item $\revopsix$;
\end{enumerate}
such that
\begin{enumerate}
    \item\label{rev_refl6} $A = A$.
\end{enumerate}
\end{struct}
\begin{definition}\label{bad_hidden_struct_def}
Let $G$ be a rev magma six.
$\revmcar = \carrier$.
\end{definition}
"#,
        )
        .expect_err("non-abbreviation Defn::Op must not inject omitted LetStruct parameter");
        assert!(
            matches!(
                err,
                CheckingError::Elaboration(ElaborationError::UnboundVariable(ref v)) if v == "G"
            ),
            "expected UnboundVariable(\"G\") for stray LetStruct header on non-contextual Defn::Op, got {err:?}"
        );
        let err_no_receiver = check_snippet(
            &mut driver,
            &mut lex,
            r#"
\begin{definition}\label{bad_missing_receiver_def}
$\revmcar = \carrier$.
\end{definition}
"#,
        )
        .expect_err("non-abbreviation Defn::Op without active receiver must fail");
        assert!(
            matches!(
                err_no_receiver,
                CheckingError::Elaboration(ElaborationError::StructureSoundness(_))
            ),
            "expected StructureSoundness for omitted field in non-abbreviation Defn::Op, got {err_no_receiver:?}"
        );
    }

    // 7. Failed `Block::Struct` must roll back its preliminary schema cleanly
    {
        let (mut driver, mut lex) = boot_driver_with_prelude();
        let err = check_snippet(
            &mut driver,
            &mut lex,
            r#"
\begin{struct}\label{rev_broken_struct}
A rev broken struct $X$ is a onesorted structure such that
\begin{enumerate}
    \item\label{rev_broken_ax} $\emptyset \in \pow{X}$.
\end{enumerate}
\end{struct}
"#,
        )
        .expect_err("broken structure with raw-structure powerset axiom must fail");
        assert!(
            matches!(
                err,
                CheckingError::Elaboration(ElaborationError::StructureSoundness(_))
            ),
            "expected StructureSoundness, got {err:?}"
        );
        assert!(
            driver.structures.get("rev_broken_struct").is_none(),
            "preliminary schema must be rolled back after Block::Struct failure"
        );
    }
}

#[test]
fn differential_elaboration_parity_regressions() {
    // 1. Defn::Predicate header Let assumptions conjoined into body + soundness checks
    {
        let (mut driver, mut lex) = boot_driver_with_prelude();
        check_snippet(
            &mut driver,
            &mut lex,
            r#"
\begin{struct}\label{diff_box}
A diff box $M$ is a onesorted structure equipped with
\begin{enumerate}
    \item $\diffpt$;
\end{enumerate}
such that
\begin{enumerate}
    \item\label{diff_box_pt} $\diffpt \in \carrier$.
\end{enumerate}
\end{struct}
\begin{definition}\label{diff_hits_def}
Let $M$ be a diff box.
Let $x \in \carrier[M]$.
$x$ diff-hits $M$ iff $x = \diffpt[M]$.
\end{definition}
"#,
        )
        .expect("Defn::Predicate with LetStruct + LetIn headers must succeed");
        let fact = driver
            .facts
            .get("diff_hits_def")
            .expect("diff_hits_def must be committed");
        // ∀x, M. diff_hits(x, M) = (diff_box(M) ∧ (x ∈ carrier(M) ∧ x = diffpt(M)))
        let CanonicalTerm::Forall(CoreType::Set, f1) = fact.term() else {
            panic!("expected outer Forall, got {:?}", fact.term());
        };
        let CanonicalTerm::Forall(CoreType::Set, f2) = f1.as_ref() else {
            panic!("expected second Forall, got {:?}", f1);
        };
        let CanonicalTerm::Eq(CoreType::Prop, _lhs, rhs) = f2.as_ref() else {
            panic!("expected Prop Eq, got {:?}", f2);
        };
        let CanonicalTerm::And(h_struct, rest) = rhs.as_ref() else {
            panic!(
                "expected header LetStruct conjoined into predicate body, got {:?}",
                rhs
            );
        };
        let CanonicalTerm::And(h_mem, body_eq) = rest.as_ref() else {
            panic!(
                "expected header LetIn conjoined into predicate body, got {:?}",
                rest
            );
        };
        assert!(
            matches!(h_struct.as_ref(), CanonicalTerm::App(_, b) if **b == CanonicalTerm::Bound(0)),
            "expected diff_box(M) as first conjunct, got {:?}",
            h_struct
        );
        assert!(
            matches!(
                h_mem.as_ref(),
                CanonicalTerm::App(m_x, _)
                    if matches!(
                        m_x.as_ref(),
                        CanonicalTerm::App(tag, x)
                            if **tag == CanonicalTerm::Intrinsic(felix_core::CoreIntrinsicTag::Member)
                                && **x == CanonicalTerm::Bound(1)
                    )
            ),
            "expected x ∈ carrier(M) as second conjunct, got {:?}",
            h_mem
        );
        assert!(
            matches!(body_eq.as_ref(), CanonicalTerm::Eq(CoreType::Set, l, _) if **l == CanonicalTerm::Bound(1)),
            "expected x = diffpt(M) as trailing conjunct, got {:?}",
            body_eq
        );

        // General set operations in a Defn::Predicate header must still reject records.
        let err_raw = check_snippet(
            &mut driver,
            &mut lex,
            r#"
\begin{definition}\label{diff_raw_mem_bad}
Let $M$ be a diff box.
Let $x \in \pow{M}$.
$x$ diff-bad-hits $M$ iff $x = x$.
\end{definition}
"#,
        )
        .expect_err("powerset of a record inside Defn::Predicate must fail");
        assert!(
            matches!(
                err_raw,
                CheckingError::Elaboration(ElaborationError::StructureSoundness(_))
            ),
            "expected StructureSoundness, got {err_raw:?}"
        );

        // Duplicate LetStruct in Defn::Predicate header must be rejected
        let err_dup = check_snippet(
            &mut driver,
            &mut lex,
            r#"
\begin{definition}\label{diff_dup_struct_bad}
Let $M$ be a diff box.
Let $M$ be a diff box.
$M$ is diff-dup iff $\diffpt[M] = \diffpt[M]$.
\end{definition}
"#,
        )
        .expect_err("duplicate LetStruct inside Defn::Predicate must fail");
        assert!(
            matches!(
                err_dup,
                CheckingError::Elaboration(ElaborationError::StructureSoundness(_))
            ),
            "expected StructureSoundness, got {err_dup:?}"
        );
    }

    // 2. Defn::Op with Expr::ReplacePred publishes kernel-replayed FOF membership extensionality
    {
        let (mut driver, mut lex) = boot_driver_with_prelude();
        check_snippet(
            &mut driver,
            &mut lex,
            r#"
\begin{definition}\label{diff_rel_repl_def}
$\diffrelrepl{A} = \{ y \mid \exists x \in A. y = \{x\} \}$.
\end{definition}
"#,
        )
        .expect(
            "relational replacement definition must prove and replay FOF membership extensionality",
        );
        let fact = driver
            .facts
            .get("diff_rel_repl_def")
            .expect("diff_rel_repl_def must be committed");
        // ∀A, w. (w ∈ diffrelrepl(A)) = (∃x. x ∈ A ∧ w = {x})
        let CanonicalTerm::Forall(CoreType::Set, f1) = fact.term() else {
            panic!("expected outer Forall A, got {:?}", fact.term());
        };
        let CanonicalTerm::Forall(CoreType::Set, f2) = f1.as_ref() else {
            panic!("expected inner Forall w, got {:?}", f1);
        };
        let CanonicalTerm::Eq(CoreType::Prop, lhs, rhs) = f2.as_ref() else {
            panic!("expected Prop Eq membership extensionality, got {:?}", f2);
        };
        assert!(
            matches!(
                lhs.as_ref(),
                CanonicalTerm::App(m_w, _)
                    if matches!(
                        m_w.as_ref(),
                        CanonicalTerm::App(tag, w)
                            if **tag == CanonicalTerm::Intrinsic(felix_core::CoreIntrinsicTag::Member)
                                && **w == CanonicalTerm::Bound(0)
                    )
            ),
            "expected (w ∈ diffrelrepl(A)) on LHS, got {:?}",
            lhs
        );
        assert!(
            matches!(
                rhs.as_ref(),
                CanonicalTerm::Exists(CoreType::Set, body)
                    if matches!(body.as_ref(), CanonicalTerm::And(_, _))
            ),
            "expected (∃x. x ∈ A ∧ w = {{x}}) on RHS, got {:?}",
            rhs
        );
        assert_eq!(
            driver
                .authorities
                .get("diff_rel_repl_def")
                .map(|a| &a.authorization),
            Some(
                &crate::authority::DirectAuthorization::CheckedKernelConstruction(
                    KernelConstructionDescriptor::CheckedSetConstructionExtensionality,
                )
            )
        );
    }

    // 3. Multi-var Nonexistentially (noun, symbolic, typed), multi-var Existentially, and Xor
    {
        let (mut driver, mut lex) = boot_driver_with_prelude();
        check_snippet(
            &mut driver,
            &mut lex,
            r#"
\begin{axiom}\label{diff_xor_ax}
Let $x$ be a set.
Either $x = \emptyset$ or $x = \{\emptyset\}$.
\end{axiom}
\begin{axiom}\label{diff_nonexist_sym_ax}
Let $A$ be a set.
There exists no $x, y \in A$ such that $x = y$.
\end{axiom}
\begin{axiom}\label{diff_nonexist_noun_ax}
Let $A$ be a set.
For no elements $x, y$ of $A$ we have $x = y$.
\end{axiom}
\begin{axiom}\label{diff_exist_multi_ax}
Let $A$ be a set.
There exist $x, y \in A$ such that $x = y$ and $x \in A$.
\end{axiom}
"#,
        )
        .expect("connective and multi-var quantifier axioms must elaborate");
        // Xor = (P ∨ Q) ∧ ¬(P ∧ Q)
        let xor = driver.facts.get("diff_xor_ax").unwrap().term();
        assert!(
            matches!(
                xor,
                CanonicalTerm::Forall(CoreType::Set, b)
                    if matches!(
                        b.as_ref(),
                        CanonicalTerm::And(or_part, not_and)
                            if matches!(or_part.as_ref(), CanonicalTerm::Or(_, _))
                                && matches!(not_and.as_ref(), CanonicalTerm::Not(a) if matches!(a.as_ref(), CanonicalTerm::And(_, _)))
                    )
            ),
            "Xor must elaborate to (P ∨ Q) ∧ ¬(P ∧ Q), got {:?}",
            xor
        );
        // Multi-var Nonexistentially = ONE outer Not around Exists(Set, Exists(Set, ...))
        for label in ["diff_nonexist_sym_ax", "diff_nonexist_noun_ax"] {
            let t = driver.facts.get(label).unwrap().term();
            assert!(
                matches!(
                    t,
                    CanonicalTerm::Forall(CoreType::Set, b)
                        if matches!(
                            b.as_ref(),
                            CanonicalTerm::Not(ex1)
                                if matches!(
                                    ex1.as_ref(),
                                    CanonicalTerm::Exists(CoreType::Set, ex2)
                                        if matches!(ex2.as_ref(), CanonicalTerm::Exists(CoreType::Set, inner) if matches!(inner.as_ref(), CanonicalTerm::And(_, _)))
                                )
                        )
                ),
                "{label} must have ONE outer Not around Exists^2, got {:?}",
                t
            );
        }
        // Multi-var Existentially = Exists(Set, Exists(Set, And(And(x ∈ A, y ∈ A), ...)))
        let ex_m = driver.facts.get("diff_exist_multi_ax").unwrap().term();
        assert!(
            matches!(
                ex_m,
                CanonicalTerm::Forall(CoreType::Set, b)
                    if matches!(
                        b.as_ref(),
                        CanonicalTerm::Exists(CoreType::Set, ex2)
                            if matches!(ex2.as_ref(), CanonicalTerm::Exists(CoreType::Set, inner) if matches!(inner.as_ref(), CanonicalTerm::And(_, _)))
                    )
            ),
            "multi-var Existentially must bind both Exists outside combined constraints, got {:?}",
            ex_m
        );

        // TypedQuantified Nonexistentially with 2 variables must also have ONE outer Not
        let loc = felix_syntax::Location::anonymous(0, 0);
        let typed_nonex = felix_syntax::Stmt::Formula(felix_syntax::Formula::TypedQuantified(
            loc.clone(),
            felix_syntax::Quantifier::Nonexistentially,
            vec![
                felix_syntax::VarSymbol::named(loc.clone(), "P"),
                felix_syntax::VarSymbol::named(loc.clone(), "Q"),
            ],
            felix_syntax::ConcreteType::Prop,
            Box::new(felix_syntax::Formula::Connected(
                loc.clone(),
                felix_syntax::Connective::Conjunction,
                Box::new(felix_syntax::Formula::Expression(Box::new(
                    felix_syntax::Expr::Var(felix_syntax::VarSymbol::named(loc.clone(), "P")),
                ))),
                Box::new(felix_syntax::Formula::Expression(Box::new(
                    felix_syntax::Expr::Var(felix_syntax::VarSymbol::named(loc, "Q")),
                ))),
            )),
        ));
        let gt = driver.closure.global_typing();
        let mut scope = ElaborationScope::new();
        let checked_typed = elaborate_stmt_checked_with_env(
            &driver.closure,
            &gt,
            &mut scope,
            &typed_nonex,
            driver.elab_env(),
        )
        .expect("TypedQuantified Nonexistentially must elaborate");
        assert!(
            matches!(
                checked_typed.term(),
                CanonicalTerm::Not(ex1)
                    if matches!(
                        ex1.as_ref(),
                        CanonicalTerm::Exists(CoreType::Prop, ex2)
                            if matches!(ex2.as_ref(), CanonicalTerm::Exists(CoreType::Prop, inner) if matches!(inner.as_ref(), CanonicalTerm::And(_, _)))
                    )
            ),
            "TypedQuantified Nonexistentially must wrap ONE outer Not around Exists^2, got {:?}",
            checked_typed.term()
        );
    }

    // 4. Prenex claim envelope, split such_that/residual, parameterized LetStruct, FiniteSet & plural Noun order
    {
        let (mut driver, mut lex) = boot_driver_with_prelude();
        check_snippet(
            &mut driver,
            &mut lex,
            r#"
\begin{signature}\label{diff_good_sig}
$x$ can be diff good.
\end{signature}
\begin{struct}\label{diff_param_box}
Let $B$ be a set.
A diff pbox $X$ over $B$ is a onesorted structure equipped with
\begin{enumerate}
    \item $\diffpval$;
\end{enumerate}
such that
\begin{enumerate}
    \item\label{diff_pbox_ax} $\diffpval \in B$.
\end{enumerate}
\end{struct}
\begin{axiom}\label{diff_letnoun_split}
Let $x, y$ be diff good sets such that $x = y$.
Then $y = x$.
\end{axiom}
\begin{axiom}\label{diff_letstruct_param_order}
Let $X$ be a diff pbox over $B$ such that $\diffpval = \diffpval$.
Then $\diffpval \in B$.
\end{axiom}
\begin{axiom}\label{diff_finiteset_order}
$c \in \{a, b\}$ iff $a = c$ or $b = c$.
\end{axiom}
\begin{axiom}\label{diff_plural_noun_order}
Suppose $a$ and $b$ are elements of $X$.
Then $a \in X$.
\end{axiom}
"#,
        )
        .expect("prenex / header / discovery-order axioms must elaborate");

        // Let $x, y$ be diff good sets such that $x = y$. Then $y = x$.
        // -> ∀x, y. good(x) → good(y) → (x = y) → (y = x) (3 separate Imps, x = y once!)
        let ln = driver.facts.get("diff_letnoun_split").unwrap().term();
        assert!(
            matches!(
                ln,
                CanonicalTerm::Forall(CoreType::Set, f1)
                    if matches!(
                        f1.as_ref(),
                        CanonicalTerm::Forall(CoreType::Set, f2)
                            if matches!(
                                f2.as_ref(),
                                CanonicalTerm::Imp(g1, r1)
                                    if matches!(g1.as_ref(), CanonicalTerm::App(_, x) if **x == CanonicalTerm::Bound(1))
                                        && matches!(
                                            r1.as_ref(),
                                            CanonicalTerm::Imp(g2, r2)
                                                if matches!(g2.as_ref(), CanonicalTerm::App(_, y) if **y == CanonicalTerm::Bound(0))
                                                    && matches!(
                                                        r2.as_ref(),
                                                        CanonicalTerm::Imp(st, concl)
                                                            if *st.as_ref() == CanonicalTerm::eq_term(CoreType::Set, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0))
                                                                && *concl.as_ref() == CanonicalTerm::eq_term(CoreType::Set, CanonicalTerm::Bound(0), CanonicalTerm::Bound(1))
                                                    )
                                        )
                            )
                    )
            ),
            "LetNoun with such_that must emit separate Imps without duplicating such_that, got {:?}",
            ln
        );

        // Parameterized LetStruct discovers B before X: ∀B, X. pbox(X, B) → (val(X) = val(X)) → (val(X) ∈ B)
        let ls = driver
            .facts
            .get("diff_letstruct_param_order")
            .unwrap()
            .term();
        assert!(
            matches!(
                ls,
                CanonicalTerm::Forall(CoreType::Set, f1)
                    if matches!(
                        f1.as_ref(),
                        CanonicalTerm::Forall(CoreType::Set, f2)
                            if matches!(
                                f2.as_ref(),
                                CanonicalTerm::Imp(pbox, r1)
                                    if matches!(
                                        pbox.as_ref(),
                                        CanonicalTerm::App(head_x, b_arg)
                                            if **b_arg == CanonicalTerm::Bound(1)
                                                && matches!(head_x.as_ref(), CanonicalTerm::App(_, x_arg) if **x_arg == CanonicalTerm::Bound(0))
                                    ) && matches!(r1.as_ref(), CanonicalTerm::Imp(_, _))
                            )
                    )
            ),
            "parameterized LetStruct must discover B (Bound 1) before X (Bound 0) and split residual, got {:?}",
            ls
        );

        // FiniteSet {a, b}: c=B(2), a=B(1), b=B(0), so RHS is (B(1) = B(2)) ∨ (B(0) = B(2))
        let fs = driver.facts.get("diff_finiteset_order").unwrap().term();
        assert!(
            matches!(
                fs,
                CanonicalTerm::Forall(CoreType::Set, f1)
                    if matches!(
                        f1.as_ref(),
                        CanonicalTerm::Forall(CoreType::Set, f2)
                            if matches!(
                                f2.as_ref(),
                                CanonicalTerm::Forall(CoreType::Set, f3)
                                    if matches!(
                                        f3.as_ref(),
                                        CanonicalTerm::Eq(CoreType::Prop, _, rhs)
                                            if *rhs.as_ref() == CanonicalTerm::or(
                                                CanonicalTerm::eq_term(CoreType::Set, CanonicalTerm::Bound(1), CanonicalTerm::Bound(2)),
                                                CanonicalTerm::eq_term(CoreType::Set, CanonicalTerm::Bound(0), CanonicalTerm::Bound(2)),
                                            )
                                    )
                            )
                    )
            ),
            "Expr::FiniteSet must discover elements left-to-right (c, a, b), got {:?}",
            fs
        );

        // Plural Stmt::Noun: a=B(2), b=B(1), X=B(0), so concl is B(2) ∈ B(0)
        let pn = driver.facts.get("diff_plural_noun_order").unwrap().term();
        assert!(
            matches!(
                pn,
                CanonicalTerm::Forall(CoreType::Set, f1)
                    if matches!(
                        f1.as_ref(),
                        CanonicalTerm::Forall(CoreType::Set, f2)
                            if matches!(
                                f2.as_ref(),
                                CanonicalTerm::Forall(CoreType::Set, f3)
                                    if matches!(
                                        f3.as_ref(),
                                        CanonicalTerm::Imp(_, concl)
                                            if matches!(
                                                concl.as_ref(),
                                                CanonicalTerm::App(m_a, x_var)
                                                    if **x_var == CanonicalTerm::Bound(0)
                                                        && matches!(m_a.as_ref(), CanonicalTerm::App(_, a_var) if **a_var == CanonicalTerm::Bound(2))
                                            )
                                    )
                            )
                    )
            ),
            "plural Stmt::Noun must discover all subjects (a, b) before noun phrase (X), got {:?}",
            pn
        );
    }

    // 5. Quantified align* single-conjunction guard shape matches Haskell Proof.hs:5060-5115
    {
        let (mut driver, mut lex) = boot_driver_with_prelude();
        // Fails under bare `Follows by assumption.` against curried SymbolicQuantified
        let err_asm = check_snippet(
            &mut driver,
            &mut lex,
            r#"
\begin{proposition}\label{diff_qcalc_by_asm_reject}
Let $A$ be a set.
For all $x \in A$ such that $x = x$ we have $x = x$.
\end{proposition}
\begin{proof}
For all $x \in A$ such that $x = x$, we have
\begin{align*}
    x &= x
\end{align*}
Follows by assumption.
\end{proof}
"#,
        )
        .expect_err(
            "quantified align* produces conjunctive guard (x ∈ A ∧ x = x) → x = x, not curried",
        );
        assert!(
            matches!(err_asm, CheckingError::ProofStepMismatch(_)),
            "expected ProofStepMismatch, got {err_asm:?}"
        );
        // Succeeds under `Follows.` (Obvious curries the conjunctive guard)
        check_snippet(
            &mut driver,
            &mut lex,
            r#"
\begin{proposition}\label{diff_qcalc_follows_ok}
Let $A$ be a set.
For all $x, y \in A$ such that $x = y$ we have $x = y$.
\end{proposition}
\begin{proof}
For all $x, y \in A$ such that $x = y$, we have
\begin{align*}
    x &= y \\
      &= y
\end{align*}
Follows.
\end{proof}
"#,
        )
        .expect("quantified align* with Follows. must succeed via Obvious");
    }
}

/// Permanent regressions for all 6 bugs found during skeptical adversarial
/// differential testing of elaboration ASTs, TPTP encodings, and Obvious parity.
#[test]
fn review_adversarial_elaboration_and_tptp_regressions() {
    let felix_root = crate::test_support::sources_root();
    let lib_dir = felix_root.join("library");
    assert!(lib_dir.exists());

    // 1. Bug #1: Local `Expr::ReplacePred` inside proof emits pure-FOF membership hyp
    //    with zero uninterpreted `flx_ho_*` symbols in emitted TPTP.
    {
        let (mut driver, mut lex) = boot_driver_with_prelude();
        driver.drain_emitted_requests();
        check_snippet(
            &mut driver,
            &mut lex,
            r#"
\begin{proposition}\label{adv_local_replace_pred_fof}
Let $A$ be a set.
Let $z \in A$.
Then there exists a set $B$ such that $\{z\} \in B$ and for all $w \in B$ there exists $x \in A$ such that $w = \{x\}$.
\end{proposition}
\begin{proof}
Let $B = \{ y \mid \exists x \in A.\; y = \{x\} \}$.
$\{z\} \in B$ by \auto.
For all $w \in B$ there exists $x \in A$ such that $w = \{x\}$ by \auto.
Follows.
\end{proof}
"#,
        )
        .expect("local ReplacePred must derive pure-FOF membership hyp and replay in kernel");
        let reqs = driver.drain_emitted_requests();
        for (_, req) in &reqs {
            let tptp = &req.problem_text;
            assert!(
                !tptp.contains("flx_ho_"),
                "local ReplacePred TPTP must not leak uninterpreted Select/flx_ho_ symbol:\n{tptp}"
            );
        }
    }

    // 2. Bug #2: `Expr::ReplacePred` rejected inside proposition statements and nested exprs.
    {
        let (mut driver, mut lex) = boot_driver_with_prelude();
        let err_claim = check_snippet(
            &mut driver,
            &mut lex,
            r#"
\begin{proposition}\label{adv_replace_pred_in_claim}
Let $A$ be a set.
Then $\{ y \mid \exists x \in A.\; y = x \} = A$.
\end{proposition}
\begin{proof}
Follows by \auto.
\end{proof}
"#,
        )
        .expect_err("ReplacePred inside proposition claim must be rejected");
        assert!(
            matches!(
                err_claim,
                CheckingError::Elaboration(ElaborationError::UnsupportedSyntax(_))
            ),
            "expected UnsupportedSyntax for ReplacePred in claim, got {err_claim:?}"
        );

        let err_nested = check_snippet(
            &mut driver,
            &mut lex,
            r#"
\begin{definition}\label{adv_nested_replace_pred}
$\advnestedrp{A} = \unions{\{ y \mid \exists x \in A.\; y = \{x\} \}}$.
\end{definition}
"#,
        )
        .expect_err("nested ReplacePred inside Defn::Op must be rejected");
        assert!(
            matches!(
                err_nested,
                CheckingError::Elaboration(ElaborationError::UnsupportedSyntax(_))
            ),
            "expected UnsupportedSyntax for nested ReplacePred, got {err_nested:?}"
        );
    }

    // 3. Bug #3: `Block::Abbreviation` labels (ordinary and contextual) are NOT citable facts.
    {
        let (mut driver, mut lex) = boot_driver_with_prelude();
        check_snippet(
            &mut driver,
            &mut lex,
            r#"
\begin{abbreviation}\label{adv_ord_abbr}
$\advordabbr{x} = \{x\}$.
\end{abbreviation}
\begin{struct}\label{adv_ctx_box}
An advctxbox $M$ is a onesorted structure equipped with
\begin{enumerate}
    \item a set $\advboxval[M]$;
\end{enumerate}.
\end{struct}
\begin{abbreviation}\label{adv_ctx_abbr}
$\advctxabbr = \advboxval$.
\end{abbreviation}
"#,
        )
        .expect("abbreviations must register cleanly");
        assert!(
            !driver.facts.contains_key("adv_ord_abbr"),
            "ordinary abbreviation label must not be registered in facts"
        );
        assert!(
            !driver.facts.contains_key("adv_ctx_abbr"),
            "contextual abbreviation label must not be registered in facts"
        );
        let err_obv = check_snippet(
            &mut driver,
            &mut lex,
            r#"
\begin{proposition}\label{adv_cite_ord_abbr}
$\advordabbr{x} = \{x\}$.
\end{proposition}
\begin{proof}
Follows by \obv{adv_ord_abbr}.
\end{proof}
"#,
        )
        .expect_err("citing ordinary abbreviation in \\obv must fail");
        assert!(
            matches!(err_obv, CheckingError::UnknownReference(ref r) if r == "adv_ord_abbr"),
            "expected UnknownReference(adv_ord_abbr), got {err_obv:?}"
        );
        let err_auto = check_snippet(
            &mut driver,
            &mut lex,
            r#"
\begin{proposition}\label{adv_cite_ctx_abbr}
Let $M$ be an advctxbox.
Then $\advctxabbr = \advboxval[M]$.
\end{proposition}
\begin{proof}
Follows by \auto{adv_ctx_abbr}.
\end{proof}
"#,
        )
        .expect_err("citing contextual abbreviation in \\auto must fail");
        assert!(
            matches!(err_auto, CheckingError::UnknownReference(ref r) if r == "adv_ctx_abbr"),
            "expected UnknownReference(adv_ctx_abbr), got {err_auto:?}"
        );
    }

    // 4. Bug #6: Top-level `\unions{\{ f(x) \mid x \in D \}}` retains its defining equation
    //    (`Eq(Set, F(A), FamilyUnion(Repl(...)))`), matching `pointwise_subset_powers`.
    {
        let (mut driver, mut lex) = boot_driver_with_prelude();
        check_snippet(
            &mut driver,
            &mut lex,
            r#"
\begin{definition}\label{adv_family_union_repl}
$\advfamun{A} = \unions{\{ \{x\} \mid x \in A \}}$.
\end{definition}
"#,
        )
        .expect("family union over replacement definition must succeed");
        let fact = driver
            .facts
            .get("adv_family_union_repl")
            .expect("adv_family_union_repl fact must exist")
            .term();
        assert!(
            matches!(
                fact,
                CanonicalTerm::Forall(CoreType::Set, body)
                    if matches!(
                        body.as_ref(),
                        CanonicalTerm::Eq(CoreType::Set, _, rhs)
                            if matches!(
                                rhs.as_ref(),
                                CanonicalTerm::App(fu, _)
                                    if matches!(
                                        fu.as_ref(),
                                        CanonicalTerm::Intrinsic(CoreIntrinsicTag::FamilyUnion)
                                    )
                            )
                    )
            ),
            "top-level \\unions{{\\{{...\\}}}} must keep defining equation Eq(Set, ..., FamilyUnion(...)), got {:?}",
            fact
        );
    }

    // 5. Bug #4 & Bug #5: Recursion formation contracts + zero-ATP Obvious parity
    //    on phase5 fixtures.
    let run_phase5_leaf_obligations =
        |rel: &str| -> Result<(ModuleDriver, Vec<String>), CheckingError> {
            let target = felix_root.join(rel);
            let graph =
                felix_syntax::source_graph::resolve_source_graph_with_root(&target, &felix_root)
                    .unwrap_or_else(|e| panic!("resolve_source_graph failed for {rel}: {e:?}"));
            let mut driver = ModuleDriver::new();
            let mut exported_lexicons: std::collections::BTreeMap<
                std::path::PathBuf,
                felix_syntax::Lexicon,
            > = std::collections::BTreeMap::new();
            let last_idx = graph.modules.len() - 1;
            let mut leaf_obls = Vec::new();
            for (mi, module) in graph.modules.iter().enumerate() {
                let mut lexicon = felix_syntax::Lexicon::builtins();
                for dep in &module.imports {
                    if let Some(dep_lex) = exported_lexicons.get(dep) {
                        lexicon
                            .merge_from(dep_lex)
                            .expect("fixture syntax must be unambiguous");
                    }
                }
                let mut parser = felix_syntax::FelixParser::from_lexicon(&lexicon);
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
                        parser = felix_syntax::FelixParser::from_lexicon(&lexicon);
                    }
                    blocks.push(
                        parser
                            .parse_block(chunk)
                            .unwrap_or_else(|e| panic!("parse failed in {rel}: {e:?}")),
                    );
                }
                if mi == last_idx {
                    driver.drain_emitted_requests();
                    driver.set_record_obligations(true);
                }
                let is_prelude = module.path.ends_with("prelude.tex");
                driver.check_blocks(&blocks, is_prelude)?;
                if mi == last_idx {
                    for obl in driver.drain_recorded_obligations() {
                        leaf_obls.push(format!("{}:{:?}", obl.marker, obl.dialect));
                    }
                }
                exported_lexicons.insert(module.canonical_path.clone(), lexicon);
            }
            Ok((driver, leaf_obls))
        };

    for rel in [
        "test/phase5/obvious-premise-queries.tex",
        "test/phase5/obvious-universal-instances.tex",
        "test/phase5/exact-obvious.tex",
        "test/phase5/exact-first-order-implicit.tex",
        "test/phase5/exact-equivalent-definition-view-consumer.tex",
        "test/phase5/propositional-recursion-use.tex",
        "test/phase5/recursion-headers.tex",
        "test/phase5/recursion-witnesses.tex",
    ] {
        let (_, obls) =
            run_phase5_leaf_obligations(rel).unwrap_or_else(|e| panic!("{rel} failed: {e:?}"));
        assert!(
            obls.is_empty(),
            "expected 0 leaf ATP obligations for {rel}, got {obls:?}"
        );
    }

    // Bug #4 negative recursion formation contract probes (on top of `recursion-headers.tex`).
    {
        let target = felix_root.join("test/phase5/recursion-headers.tex");
        let graph =
            felix_syntax::source_graph::resolve_source_graph_with_root(&target, &felix_root)
                .unwrap();
        let mut driver = ModuleDriver::new();
        let mut exported: std::collections::BTreeMap<std::path::PathBuf, felix_syntax::Lexicon> =
            std::collections::BTreeMap::new();
        let mut final_lex = felix_syntax::Lexicon::builtins();
        for module in &graph.modules {
            let mut lex = felix_syntax::Lexicon::builtins();
            for dep in &module.imports {
                if let Some(dl) = exported.get(dep) {
                    lex.merge_from(dl)
                        .expect("fixture syntax must be unambiguous");
                }
            }
            let mut parser = felix_syntax::FelixParser::from_lexicon(&lex);
            let mut blocks = Vec::new();
            for (idx, chunk) in module.scan.chunks.iter().enumerate() {
                let fixity = module.scan.chunk_fixities.get(idx).copied().flatten();
                if felix_syntax::adapt::adapt_lexicon_for_chunk_with_fixity(&mut lex, chunk, fixity)
                    .expect("fixture syntax must be unambiguous")
                {
                    parser = felix_syntax::FelixParser::from_lexicon(&lex);
                }
                blocks.push(parser.parse_block(chunk).unwrap());
            }
            driver
                .check_blocks(&blocks, module.path.ends_with("prelude.tex"))
                .unwrap();
            final_lex = lex.clone();
            exported.insert(module.canonical_path.clone(), lex);
        }

        // 4a. Unguarded variable call (`synth_33` pattern)
        let err_unguarded = check_snippet(
            &mut driver,
            &mut final_lex.clone(),
            r#"
\begin{proposition}\label{adv_neg_rec_unguarded_var}
Let $A, p$ be sets.
$\plAtoms{A}{p} = \plAtoms{A}{p}$.
\end{proposition}
\begin{proof}
Follows.
\end{proof}
"#,
        )
        .expect_err("unguarded call to recursive function must be rejected");
        assert!(
            matches!(err_unguarded, CheckingError::RecursionInvalid(_)),
            "expected RecursionInvalid, got {err_unguarded:?}"
        );

        // 4b. Ill-formed constructor argument (`a ∈ A` missing)
        let err_ctor = check_snippet(
            &mut driver,
            &mut final_lex.clone(),
            r#"
\begin{proposition}\label{adv_neg_rec_bad_ctor}
$\plAtoms{A}{\propvar{a}} = \{a\}$.
\end{proposition}
\begin{proof}
Follows by definition.
\end{proof}
"#,
        )
        .expect_err("ill-formed constructor argument to recursive call must be rejected");
        assert!(
            matches!(err_ctor, CheckingError::RecursionInvalid(_)),
            "expected RecursionInvalid, got {err_ctor:?}"
        );

        // 4c. Missing recursive header assumption (`X ∈ B` missing)
        let err_hdr = check_snippet(
            &mut driver,
            &mut final_lex.clone(),
            r#"
\begin{proposition}\label{adv_neg_rec_missing_header}
$\guardedConstant{B}{A}{X}{\propbot} = X$.
\end{proposition}
\begin{proof}
Follows by definition.
\end{proof}
"#,
        )
        .expect_err("missing recursive header assumption must be rejected");
        assert!(
            matches!(err_hdr, CheckingError::RecursionInvalid(_)),
            "expected RecursionInvalid, got {err_hdr:?}"
        );
    }

    // 6. Bug #7: `Block::Construction` with header assumptions wraps `{marker}shape`
    //    and `{marker}projection_*` in the construction's header implications
    //    (`Instance.hs:887-905`), matching `topology/full-pseudogroup.tex` & friends.
    {
        let (mut driver, mut lex) = boot_driver_with_prelude();
        check_snippet(
            &mut driver,
            &mut lex,
            r#"
\begin{struct}\label{adv_cbox}
An advcbox $B$ is a onesorted structure equipped with
\begin{enumerate}
    \item a set $\advcval[B]$;
\end{enumerate}.
\end{struct}
\begin{construction}\label{adv_build_cbox}
Let $B$ be an advcbox.
The advcbox $\advbuildcbox{B} = \structure{\carrier = \carrier[B], \advcval = \advcval[B]}$.
\end{construction}
\begin{proof}
Follows by \auto{adv_cboxaggregateprojection_carrier, adv_cboxaggregateprojection_advcval, adv_cboxaggregateexact}.
\end{proof}
"#,
        )
        .expect("header-guarded Block::Construction must replay in kernel");
        for key in [
            "adv_build_cboxshape",
            "adv_build_cboxprojection_carrier",
            "adv_build_cboxprojection_advcval",
        ] {
            let fact = driver
                .facts
                .get(key)
                .unwrap_or_else(|| panic!("missing realization law {key}"))
                .term();
            assert!(
                matches!(
                    fact,
                    CanonicalTerm::Forall(CoreType::Set, body)
                        if matches!(body.as_ref(), CanonicalTerm::Imp(_, _))
                ),
                "{key} must wrap header assumption guard `∀B. adv_cbox(B) -> ...`, got {:?}",
                fact
            );
        }
    }
}

#[test]
fn take_uses_selected_proof_for_grouped_witness_clauses() {
    let source = r#"
\begin{lemma}\label{grouped_bound_values}
    Let $u\in A$ and $v\in B$.
    Then there exist $x,y$ such that
        \begin{enumerate}
            \item $x\in A$
            \item $y\in B$ and $v=y$
            \item for every $z\in A$ we have
                \begin{itemize}
                    \item $z\in A$
                    \item $x\in A$ and $v\in B$
                \end{itemize}
        \end{enumerate}.
\end{lemma}
\begin{proof}
    Follows with witnesses $u,v$.
\end{proof}

\begin{theorem}\label{witness_consumer}
    Let $u\in A$ and $v\in B$.
    Then there exists $z\in B$ such that $v=z$.
\end{theorem}
\begin{proof}
    Take $x,y$ such that $x\in A$ and $y\in B$ and $v=y$ and
        for every $w\in A$ we have $w\in A$ and $x\in A$ and $v\in B$
        by \obv{grouped_bound_values}.
    Follows with witness $y$.
\end{proof}
"#;
    for (citation, route) in [
        (r"\obv", "kernel:ObviousReferences:selected"),
        (r"\auto", ":0d_selected"),
    ] {
        let mut driver = ModuleDriver::new();
        driver.set_record_obligations(true);
        let text = source.replace(r"\obv", citation);
        check_snippet(&mut driver, &mut Lexicon::builtins(), &text)
            .expect("the list and the prose restatement bind the same witnesses");
        // Check that the citation itself sufficed even when search could
        // also solve this small example.
        let counts = driver.drain_recorded_step_counts();
        assert!(counts.keys().any(|key| key.ends_with(route)), "{counts:?}");
        assert!(driver.drain_emitted_requests().is_empty());
    }
}

#[test]
fn selected_exists_reassociates_lists_without_moving_witnesses() {
    use CanonicalTerm::{Bound, Global};
    type Term = CanonicalTerm<GlobalId>;
    let (and, app, exists, forall, imp) =
        (Term::and, Term::app, Term::exists, Term::forall, Term::imp);
    use CoreType::{Prop, Set};
    let mut driver = ModuleDriver::new();
    let mut pred = |name: &str| {
        Global(
            driver
                .closure
                .register(name, CoreType::arrow(Set, Prop), None),
        )
    };
    let p = pred("p");
    let q = pred("q");
    let r = pred("r");
    let s = pred("s");
    let ctx = ProofContext::root(driver.foundation.clone(), driver.closure.global_typing());
    // The two existential variables are distinct. Under the universal
    // quantifier their indices are 2 and 1, and the new variable is 0.
    let list = |a, b, c| Term::and(a, Term::and(b, c));
    let prose = |a, b, c| Term::and(Term::and(a, b), c);
    let body = |group: fn(Term, Term, Term) -> Term, witness, guarded: bool| {
        let guard = group(
            app(p.clone(), Bound(0)),
            app(q.clone(), Bound(0)),
            app(r.clone(), Bound(2)),
        );
        let result = group(
            app(q.clone(), Bound(witness)),
            app(s.clone(), Bound(0)),
            app(r.clone(), Bound(2)),
        );
        let inner = forall(Set, if guarded { imp(guard, result) } else { result });
        exists(
            Set,
            exists(
                Set,
                group(app(p.clone(), Bound(1)), app(s.clone(), Bound(0)), inner),
            ),
        )
    };
    let rule = body(list, 1, true);
    let fact = felix_core::check_canonical_core(ctx.global_typing(), &rule).unwrap();
    let mut imports = ProofImports::default();
    let apply = |target: &CanonicalTerm<GlobalId>, imports: &mut ProofImports| {
        let goal = ctx.scoped_term(target).unwrap();
        driver.try_apply_selected_fact(
            &ctx,
            &goal,
            driver.selected_fact("list", &fact),
            &driver.notions,
            imports,
        )
    };
    // A different witness, a missing guard, or an extra assertion cannot
    // be justified by changing parentheses.
    assert!(apply(&body(prose, 2, true), &mut imports).is_none());
    assert!(apply(&body(prose, 1, false), &mut imports).is_none());
    let target = body(prose, 1, true);
    let CanonicalTerm::Exists(_, first) = &target else {
        unreachable!()
    };
    let strengthened = exists(Set, and((**first).clone(), CanonicalTerm::Falsum));
    assert!(apply(&strengthened, &mut imports).is_none());
    assert!(imports.is_empty());
    let proof = apply(&target, &mut imports).expect("match all three differently grouped lists");
    assert_eq!(imports.len(), 1);
    let replayed = felix_kernel::replay_derivation(
        &driver.foundation,
        ctx.global_typing(),
        &imports,
        ctx.types(),
        ctx.hypotheses(),
        proof.derivation(),
    )
    .unwrap();
    assert_eq!(replayed.term(), &target);
    assert!(felix_kernel::replay_derivation(
        &driver.foundation,
        ctx.global_typing(),
        &[],
        ctx.types(),
        ctx.hypotheses(),
        proof.derivation()
    )
    .is_err());
}

#[test]
fn selected_existential_uses_a_unique_alias_match_after_an_ambiguous_guard() {
    use CanonicalTerm::{Bound, Global};
    let app = CanonicalTerm::app;
    use CoreType::{Prop, Set};
    let mut driver = ModuleDriver::new();
    let mut symbol = |name: &str, ty| Global(driver.closure.register(name.to_owned(), ty, None));
    let good = symbol("good", Set);
    let other = symbol("other", Set);
    let domain = symbol("domain", Set);
    let guard = symbol("guard", CoreType::arrow(Set, Prop));
    let claim = symbol("claim", CoreType::arrow(Set, Prop));
    let rel = symbol("rel", CoreType::arrow(Set, CoreType::arrow(Set, Prop)));
    let goal = CanonicalTerm::exists(Set, app(claim, Bound(0)));
    // Both candidates satisfy the guard, but only one satisfies the second
    // premise after transport along the equality for the local domain.
    let theorem = CanonicalTerm::forall(
        Set,
        CanonicalTerm::imp(
            app(guard.clone(), Bound(0)),
            CanonicalTerm::imp(
                app(app(rel.clone(), Bound(0)), domain.clone()),
                goal.clone(),
            ),
        ),
    );
    let root = ProofContext::root(driver.foundation.clone(), driver.closure.global_typing())
        .extend_binder(Set);
    let fact = felix_core::check_canonical_core(root.global_typing(), &theorem).unwrap();
    let goal = root.scoped_term(&goal).unwrap();
    let ctx = [
        app(app(rel, good.clone()), Bound(0)),
        app(guard.clone(), good),
        app(guard, other),
    ]
    .into_iter()
    .fold(root, |ctx, term| {
        ctx.extend_hypothesis(ctx.scoped_term(&term).unwrap())
    });
    let mut imports = ProofImports::default();
    let apply = |ctx: &ProofContext<GlobalId>, imports: &mut ProofImports| {
        driver.try_apply_selected_fact(
            ctx,
            &goal,
            driver.selected_fact("test", &fact),
            &driver.notions,
            imports,
        )
    };
    assert!(apply(&ctx, &mut imports).is_none());
    assert!(imports.is_empty());
    let alias = CanonicalTerm::eq_term(Set, Bound(0), domain);
    let with_alias = ctx.extend_hypothesis(ctx.scoped_term(&alias).unwrap());
    let proof = apply(&with_alias, &mut imports).expect("the relation determines the argument");
    assert_eq!(imports.len(), 1);
    let replay = |c: &ProofContext<GlobalId>| {
        felix_kernel::replay_derivation(
            &driver.foundation,
            c.global_typing(),
            &imports,
            c.types(),
            c.hypotheses(),
            proof.derivation(),
        )
    };
    assert_eq!(replay(&with_alias).unwrap(), goal);
    assert!(replay(&ctx).is_err());
}

#[test]
fn selected_premise_rewrites_a_nested_local_domain() {
    use CanonicalTerm::{Bound, Global};
    use CoreType::{Prop, Set};
    let app = CanonicalTerm::app;
    let eq = |x, y| CanonicalTerm::eq_term(Set, x, y);
    let mut driver = ModuleDriver::new();
    let mut symbol = |name: &str, ty| Global(driver.closure.register(name.to_owned(), ty, None));
    let base = symbol("base", Set);
    let inner = symbol("inner", CoreType::arrow(Set, Set));
    let outer = symbol("outer", CoreType::arrow(Set, Set));
    let pred = symbol("pred", CoreType::arrow(Set, Prop));
    let claim = symbol("claim", Prop);
    let domain = app(outer.clone(), app(inner.clone(), base.clone()));
    let rule = CanonicalTerm::imp(app(pred.clone(), domain), claim.clone());
    let root = ProofContext::root(driver.foundation.clone(), driver.closure.global_typing())
        .extend_binder(Set)
        .extend_binder(Set)
        .extend_binder(Set);
    let ctx = [
        eq(Bound(2), base),
        eq(Bound(1), app(inner, Bound(2))),
        app(pred, Bound(0)),
    ]
    .into_iter()
    .fold(root, |ctx, term| {
        ctx.extend_hypothesis(ctx.scoped_term(&term).unwrap())
    });
    let goal = ctx.scoped_term(&claim).unwrap();
    let fact = felix_core::check_canonical_core(ctx.global_typing(), &rule).unwrap();
    let mut imports = ProofImports::default();
    let apply = |ctx: &ProofContext<GlobalId>, imports: &mut ProofImports| {
        driver.try_apply_selected_fact(
            ctx,
            &goal,
            driver.selected_fact("test", &fact),
            &driver.notions,
            imports,
        )
    };
    assert!(apply(&ctx, &mut imports).is_none());
    assert!(imports.is_empty());
    let last = eq(Bound(0), app(outer, Bound(1)));
    let ctx = ctx.extend_hypothesis(ctx.scoped_term(&last).unwrap());
    let proof = apply(&ctx, &mut imports).expect("the local domain unfolds to the cited one");
    let replayed = felix_kernel::replay_derivation(
        &driver.foundation,
        ctx.global_typing(),
        &imports,
        ctx.types(),
        ctx.hypotheses(),
        proof.derivation(),
    )
    .unwrap();
    assert_eq!(replayed, goal);
}

#[test]
fn selected_import_infers_a_compound_domain_from_its_local_equality() {
    let mut driver = ModuleDriver::new();
    let mut register =
        |name: &str, ty| CanonicalTerm::Global(driver.closure.register(name.to_owned(), ty, None));
    let cover = register("cover", CoreType::Set);
    let coefficients = register("coefficients", CoreType::Set);
    let function = register("function", CoreType::Set);
    let index = register("index", CoreType::Set);
    let narrow_codomain = register("narrow_codomain", CoreType::Set);
    let common_codomain = register("common_codomain", CoreType::Set);
    let union_of_range = register(
        "union_of_range",
        CoreType::arrow(CoreType::Set, CoreType::Set),
    );
    let carrier = register("carrier", CoreType::arrow(CoreType::Set, CoreType::Set));
    let function_type = register(
        "function_type",
        CoreType::arrow(
            CoreType::Set,
            CoreType::arrow(
                CoreType::Set,
                CoreType::arrow(CoreType::Set, CoreType::Prop),
            ),
        ),
    );
    let claim = register("claim", CoreType::Prop);
    let typed_function = |function, domain, codomain| {
        CanonicalTerm::app(
            CanonicalTerm::app(CanonicalTerm::app(function_type.clone(), function), domain),
            codomain,
        )
    };
    let union_of_cover = CanonicalTerm::app(union_of_range, cover.clone());
    let actual_domain = CanonicalTerm::app(carrier, cover.clone());
    let ctx = ProofContext::root(driver.foundation.clone(), driver.closure.global_typing());
    let goal = ctx.scoped_term(&claim).unwrap();
    let hypotheses = [
        typed_function(coefficients.clone(), index.clone(), common_codomain.clone()),
        typed_function(coefficients.clone(), index.clone(), narrow_codomain),
        typed_function(function.clone(), actual_domain.clone(), common_codomain),
        typed_function(cover.clone(), index, actual_domain.clone()),
        CanonicalTerm::eq_term(CoreType::Set, union_of_cover.clone(), actual_domain),
    ];
    let ctx = hypotheses.into_iter().fold(ctx, |ctx, term| {
        ctx.extend_hypothesis(ctx.scoped_term(&term).unwrap())
    });
    let premises = [
        typed_function(cover, CanonicalTerm::Bound(1), CanonicalTerm::Bound(2)),
        typed_function(
            coefficients,
            CanonicalTerm::Bound(1),
            CanonicalTerm::Bound(0),
        ),
        typed_function(function, CanonicalTerm::Bound(2), CanonicalTerm::Bound(0)),
        CanonicalTerm::eq_term(CoreType::Set, union_of_cover, CanonicalTerm::Bound(2)),
    ];
    let theorem = premises
        .into_iter()
        .rev()
        .fold(claim, |body, premise| CanonicalTerm::imp(premise, body));
    let theorem = (0..3).fold(theorem, |body, _| {
        CanonicalTerm::forall(CoreType::Set, body)
    });
    let cited = felix_core::check_canonical_core(ctx.global_typing(), &theorem).unwrap();
    let mut imports = ProofImports::default();
    let proof = driver
        .try_apply_selected_fact(
            &ctx,
            &goal,
            driver.selected_fact("test", &cited),
            &driver.notions,
            &mut imports,
        )
        .expect("the complete citation is applicable with the local carrier equality");
    let replayed = felix_kernel::replay_derivation(
        &driver.foundation,
        ctx.global_typing(),
        &imports,
        &CoreContext::empty(),
        ctx.hypotheses(),
        proof.derivation(),
    )
    .unwrap();
    assert_eq!(replayed.term(), goal.term());
}

#[test]
fn explicit_auto_projects_higher_order_local_premises_for_first_order_goals() {
    let mut driver = ModuleDriver::new();
    driver.set_internal_solver_config(felix_solver::SolverConfig::default());
    let context = ProofContext::root(driver.foundation.clone(), driver.closure.global_typing())
        .extend_binder(CoreType::Prop);
    let proposition_local = context.scoped_term(&CanonicalTerm::Bound(0)).unwrap();
    let context = context.extend_hypothesis(proposition_local.clone());
    let falsum = context.scoped_term(&CanonicalTerm::Falsum).unwrap();

    driver
        .discharge_scoped_auto_full(
            "first_order",
            &context,
            &falsum,
            Some(&[]),
            false,
            false,
            &mut ProofImports::default(),
        )
        .unwrap();
    driver
        .discharge_scoped_auto_full(
            "higher_order",
            &context,
            &proposition_local,
            Some(&[]),
            false,
            false,
            &mut ProofImports::default(),
        )
        .unwrap();

    let requests = driver.drain_emitted_requests();
    assert_eq!(requests.len(), 2);
    let first_order = &requests[0].1;
    assert_eq!(first_order.dialect, felix_provers::VerificationDialect::Fof);
    assert_eq!(first_order.problem_text, "fof(goal, conjecture, $false).\n");
    let higher_order = &requests[1].1;
    assert_eq!(
        higher_order.dialect,
        felix_provers::VerificationDialect::Th0
    );
    assert!(higher_order
        .problem_text
        .contains("thf(local_0, axiom, flx_c0)."));
}

#[test]
fn minimal_atp_dead_binder_pruning_and_focused_eq_tier() {
    let mut driver = ModuleDriver::new();
    let p_id = driver.closure.register(
        "pred_p".to_string(),
        CoreType::arrow(CoreType::Set, CoreType::Prop),
        None,
    );
    let f_id = driver.closure.register(
        "fn_f".to_string(),
        CoreType::arrow(CoreType::Set, CoreType::Set),
        None,
    );
    let foreign_id = driver.closure.register(
        "foreign_q".to_string(),
        CoreType::arrow(CoreType::Set, CoreType::Prop),
        None,
    );
    let gt = driver.closure.global_typing();
    // Ambient context: 3 binders (outermost b2 = a, middle b1 = u, innermost b0 = dead D).
    let ctx_types = CoreContext::empty()
        .push(CoreType::Set)
        .push(CoreType::Set)
        .push(CoreType::Set);
    let ctx = ProofContext::scoped(driver.foundation.clone(), gt, ctx_types, Vec::new());
    let b_d = CanonicalTerm::Bound(0);
    let b_u = CanonicalTerm::Bound(1);
    let b_a = CanonicalTerm::Bound(2);
    let fa = CanonicalTerm::app(CanonicalTerm::Global(f_id), b_a.clone());

    // Dead binder D = Sep(a, λx. p(x)) and ∀x. (x ∈ D) <=> (x ∈ a ∧ p(x))
    let sep_d = CanonicalTerm::app(
        CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::Sep), b_a.clone()),
        CanonicalTerm::lam(
            CoreType::Set,
            CanonicalTerm::app(CanonicalTerm::Global(p_id), CanonicalTerm::Bound(0)),
        ),
    );
    let hyp_d_eq = ctx
        .scoped_term(&CanonicalTerm::eq_term(CoreType::Set, b_d.clone(), sep_d))
        .unwrap();
    let hyp_d_mem = ctx
        .scoped_term(&CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::eq_term(
                CoreType::Prop,
                CanonicalTerm::app(
                    CanonicalTerm::app(
                        CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                        CanonicalTerm::Bound(0),
                    ),
                    CanonicalTerm::Bound(1),
                ),
                CanonicalTerm::and(
                    CanonicalTerm::app(
                        CanonicalTerm::app(
                            CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                            CanonicalTerm::Bound(0),
                        ),
                        CanonicalTerm::Bound(3),
                    ),
                    CanonicalTerm::app(CanonicalTerm::Global(p_id), CanonicalTerm::Bound(0)),
                ),
            ),
        ))
        .unwrap();
    let hyp_u_eq = ctx
        .scoped_term(&CanonicalTerm::eq_term(
            CoreType::Set,
            b_u.clone(),
            fa.clone(),
        ))
        .unwrap();
    let goal_eq = ctx
        .scoped_term(&CanonicalTerm::eq_term(
            CoreType::Set,
            b_u.clone(),
            fa.clone(),
        ))
        .unwrap();

    // 1. Dead non-FOF definitional binder D (`Sep(...)`) must be pruned while live alias u = f(a) is kept.
    let hyps = vec![&hyp_d_eq, &hyp_d_mem, &hyp_u_eq];
    let pruned = prune_dead_non_fof_definitional_binders(&driver.closure, goal_eq.term(), &hyps);
    assert_eq!(pruned.len(), 1);
    assert_eq!(pruned[0].term(), hyp_u_eq.term());

    // 2. If D is mentioned in goal (`D = a`), D's 2 hypotheses AND pure-FOF `u = f(a)` are all preserved.
    let goal_with_d = ctx
        .scoped_term(&CanonicalTerm::eq_term(CoreType::Set, b_d, b_a.clone()))
        .unwrap();
    let kept_all =
        prune_dead_non_fof_definitional_binders(&driver.closure, goal_with_d.term(), &hyps);
    assert_eq!(kept_all.len(), 3);

    // 3. Focused equality tier filters 12+ unrelated foreign-global locals and inlines `u := f(a)`.
    let mut many_hyps_owned = vec![hyp_u_eq.clone()];
    for _ in 0..12 {
        // Distinct foreign-global propositions using nested `f` applications.
        let mut arg = b_a.clone();
        for _ in 0..many_hyps_owned.len() {
            arg = CanonicalTerm::app(CanonicalTerm::Global(f_id), arg);
        }
        let fh = ctx
            .scoped_term(&CanonicalTerm::app(CanonicalTerm::Global(foreign_id), arg))
            .unwrap();
        many_hyps_owned.push(fh);
    }
    let many_refs: Vec<&ScopedCheckedCore<GlobalId>> = many_hyps_owned.iter().collect();
    let focused = driver
        .try_build_focused_eq_minimal_request(
            &ctx,
            &[CoreType::Set, CoreType::Set, CoreType::Set],
            &many_refs,
            &[],
            &goal_eq,
            VampireTaskMode::Theorem,
        )
        .expect("focused equality request should trigger with 12+ irrelevant foreign locals");
    assert!(
        !focused
            .problem_text
            .contains(&format!("flx_g{}", foreign_id.0)),
        "focused request must drop unrelated foreign-global locals:\n{}",
        focused.problem_text
    );
    // `u` (`flx_c1`) was inlined into `f(a)` (`flx_g...(flx_c0)`), turning goal into `f(a) = f(a)`!
    assert!(
        !focused.problem_text.contains("flx_c1"),
        "focused request should inline goal LetEq alias `u`:\n{}",
        focused.problem_text
    );

    let context = many_hyps_owned
        .into_iter()
        .fold(ctx, |context, hypothesis| {
            context.extend_hypothesis(hypothesis)
        });
    let goal = context
        .scoped_term(&CanonicalTerm::eq_term(
            CoreType::Set,
            b_u,
            CanonicalTerm::app(CanonicalTerm::Global(f_id), fa),
        ))
        .unwrap();
    driver
        .discharge_scoped_auto_full(
            "focus_before_complete",
            &context,
            &goal,
            Some(&[]),
            false,
            false,
            &mut ProofImports::default(),
        )
        .unwrap();
    let requests = driver.drain_emitted_requests();
    let [(_, primary)] = requests.as_slice() else {
        panic!("expected a single ATP obligation");
    };
    let foreign_symbol = format!("flx_g{}", foreign_id.0);
    assert!(!primary.problem_text.contains(&foreign_symbol));
    assert!(primary
        .fallback
        .as_ref()
        .expect("the complete tier decides failed speculative attempts")
        .problem_text
        .contains(&foreign_symbol));
}

#[test]
fn minimal_atp_nested_quantifier_alias_inlining_and_set_intrinsic_guards() {
    let mut driver = ModuleDriver::new();
    let f_id = driver.closure.register(
        "fn_f".to_string(),
        CoreType::arrow(CoreType::Set, CoreType::Set),
        None,
    );
    let rel_id = driver.closure.register(
        "rel3".to_string(),
        CoreType::arrow(
            CoreType::Set,
            CoreType::arrow(
                CoreType::Set,
                CoreType::arrow(CoreType::Set, CoreType::Prop),
            ),
        ),
        None,
    );
    let foreign_id = driver.closure.register(
        "foreign_q".to_string(),
        CoreType::arrow(CoreType::Set, CoreType::Prop),
        None,
    );
    let times_id = driver.closure.register(
        "times".to_string(),
        CoreType::arrow(CoreType::Set, CoreType::arrow(CoreType::Set, CoreType::Set)),
        None,
    );
    let suc_id = driver.closure.register(
        "suc".to_string(),
        CoreType::arrow(CoreType::Set, CoreType::Set),
        None,
    );
    let sub_id = driver.closure.register(
        "subseteq".to_string(),
        CoreType::arrow(
            CoreType::Set,
            CoreType::arrow(CoreType::Set, CoreType::Prop),
        ),
        None,
    );
    let gt = driver.closure.global_typing();

    // 1. Nested quantifier de Bruijn shifting during `try_build_focused_eq_minimal_request`:
    // Outer-first binders: [a (flx_c0 = Bound(1)), u (flx_c1 = Bound(0))].
    let ctx_types = CoreContext::empty().push(CoreType::Set).push(CoreType::Set);
    let ctx = ProofContext::scoped(driver.foundation.clone(), gt.clone(), ctx_types, Vec::new());
    let b_u = CanonicalTerm::Bound(0);
    let b_a = CanonicalTerm::Bound(1);
    let fa = CanonicalTerm::app(CanonicalTerm::Global(f_id), b_a.clone());
    let hyp_u_eq = ctx
        .scoped_term(&CanonicalTerm::eq_term(
            CoreType::Set,
            b_u.clone(),
            fa.clone(),
        ))
        .unwrap();
    // Quantified hyp referencing `u` (Bound(2) under ∀x ∃y), `x` (Bound(1)), `y` (Bound(0)):
    // ∀x. ∃y. rel3(u, x, y)
    let hyp_nested = ctx
        .scoped_term(&CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::exists(
                CoreType::Set,
                CanonicalTerm::app(
                    CanonicalTerm::app(
                        CanonicalTerm::app(CanonicalTerm::Global(rel_id), CanonicalTerm::Bound(2)),
                        CanonicalTerm::Bound(1),
                    ),
                    CanonicalTerm::Bound(0),
                ),
            ),
        ))
        .unwrap();
    // Reference `rel3` in a dummy cited premise so `rel3` is in `allowed_globals`.
    let rel_prem = felix_core::check_canonical_core(
        &gt,
        &CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::imp(
                CanonicalTerm::app(
                    CanonicalTerm::app(
                        CanonicalTerm::app(CanonicalTerm::Global(rel_id), CanonicalTerm::Bound(0)),
                        CanonicalTerm::Bound(0),
                    ),
                    CanonicalTerm::Bound(0),
                ),
                CanonicalTerm::Truth,
            ),
        ),
    )
    .unwrap();
    let goal_eq = ctx
        .scoped_term(&CanonicalTerm::eq_term(
            CoreType::Set,
            b_u.clone(),
            fa.clone(),
        ))
        .unwrap();
    let mut hyps_owned = vec![hyp_u_eq, hyp_nested];
    for k in 0..12 {
        let mut arg = b_a.clone();
        for _ in 0..=k {
            arg = CanonicalTerm::app(CanonicalTerm::Global(f_id), arg);
        }
        hyps_owned.push(
            ctx.scoped_term(&CanonicalTerm::app(CanonicalTerm::Global(foreign_id), arg))
                .unwrap(),
        );
    }
    let hyp_refs: Vec<&ScopedCheckedCore<GlobalId>> = hyps_owned.iter().collect();
    let focused = driver
        .try_build_focused_eq_minimal_request(
            &ctx,
            &[CoreType::Set, CoreType::Set],
            &hyp_refs,
            &[("rel_prem".to_string(), rel_prem)],
            &goal_eq,
            VampireTaskMode::Theorem,
        )
        .expect("focused eq request must succeed with nested quantified hyp");
    let expected_nested = format!("flx_g{}(flx_g{}(flx_c0), X0, X1)", rel_id.0, f_id.0);
    assert!(
        focused.problem_text.contains(&expected_nested)
            && !focused.problem_text.contains("flx_c1"),
        "expected nested quantified hyp to substitute u -> f(a) cleanly as `{expected_nested}`:\n{}",
        focused.problem_text
    );

    // 2. Premise-triggered `OrderedPairInjective` is omitted under active `SetExtensionality`
    //    when `OrderedPair` does not appear in goal/locals (`measurable_rectangles_form_pi_system`).
    let setext_ax = driver
        .foundation
        .axiom_frozen(FoundationAxiomTag::SetExtensionality)
        .eliminate_void::<GlobalId>();
    driver.facts.insert("setext".to_string(), setext_ax);
    let times_intro = felix_core::check_canonical_core(
        &gt,
        &CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::app(
                    CanonicalTerm::app(
                        CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                        CanonicalTerm::app(
                            CanonicalTerm::app(
                                CanonicalTerm::Intrinsic(CoreIntrinsicTag::OrderedPair),
                                CanonicalTerm::Bound(1),
                            ),
                            CanonicalTerm::Bound(0),
                        ),
                    ),
                    CanonicalTerm::app(
                        CanonicalTerm::app(
                            CanonicalTerm::Global(times_id),
                            CanonicalTerm::Bound(1),
                        ),
                        CanonicalTerm::Bound(0),
                    ),
                ),
            ),
        ),
    )
    .unwrap();
    driver.facts.insert("times_intro".to_string(), times_intro);
    let times_goal = CanonicalTerm::eq_term(
        CoreType::Set,
        CanonicalTerm::app(
            CanonicalTerm::app(CanonicalTerm::Global(times_id), b_a.clone()),
            b_u.clone(),
        ),
        b_a.clone(),
    );
    let min_times = driver.collect_minimal_atp_premises(
        &[
            felix_syntax::Marker("setext".to_string()),
            felix_syntax::Marker("times_intro".to_string()),
        ],
        std::iter::once(&times_goal),
        &[],
        true,
    );
    let opair_inj_name = crate::tptp::aux_foundation_name(FoundationAxiomTag::OrderedPairInjective);
    assert!(
        !min_times.iter().any(|(n, _)| n == &opair_inj_name),
        "premise-triggered OrderedPairInjective must be omitted under active setext: {:?}",
        min_times
            .iter()
            .map(|(n, _)| n.as_str())
            .collect::<Vec<_>>()
    );

    // 3. Cited `definition_facts` for a goal global (`suc(x) = unions(pairset(pairset(x,x), x))`)
    //    preserves `PairSet` and `FamilyUnion` under active `setext` (`502_finite_cons`).
    let suc_def = felix_core::check_canonical_core(
        &gt,
        &CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::eq_term(
                CoreType::Set,
                CanonicalTerm::app(CanonicalTerm::Global(suc_id), CanonicalTerm::Bound(0)),
                CanonicalTerm::app(
                    CanonicalTerm::Intrinsic(CoreIntrinsicTag::FamilyUnion),
                    CanonicalTerm::app(
                        CanonicalTerm::app(
                            CanonicalTerm::Intrinsic(CoreIntrinsicTag::PairSet),
                            CanonicalTerm::app(
                                CanonicalTerm::app(
                                    CanonicalTerm::Intrinsic(CoreIntrinsicTag::PairSet),
                                    CanonicalTerm::Bound(0),
                                ),
                                CanonicalTerm::Bound(0),
                            ),
                        ),
                        CanonicalTerm::Bound(0),
                    ),
                ),
            ),
        ),
    )
    .unwrap();
    driver.facts.insert("suc".to_string(), suc_def.clone());
    driver
        .definition_facts
        .insert(suc_id, ("suc".to_string(), suc_def));
    let suc_goal = CanonicalTerm::eq_term(
        CoreType::Set,
        b_a.clone(),
        CanonicalTerm::app(CanonicalTerm::Global(suc_id), b_a.clone()),
    );
    let min_suc = driver.collect_minimal_atp_premises(
        &[
            felix_syntax::Marker("setext".to_string()),
            felix_syntax::Marker("suc".to_string()),
        ],
        std::iter::once(&suc_goal),
        &[],
        true,
    );
    let pairset_name = crate::tptp::aux_foundation_name(FoundationAxiomTag::PairSetCharacteristic);
    let unions_name =
        crate::tptp::aux_foundation_name(FoundationAxiomTag::FamilyUnionCharacteristic);
    assert!(
        min_suc.iter().any(|(n, _)| n == &pairset_name)
            && min_suc.iter().any(|(n, _)| n == &unions_name),
        "cited definition_facts for goal global `suc` must preserve PairSet & FamilyUnion under setext: {:?}",
        min_suc.iter().map(|(n, _)| n.as_str()).collect::<Vec<_>>()
    );

    // 4. Cited predicate goal (`subseteq(u, a)`) preserves `Empty`/`PairSet` when used in a
    //    local `LetEq` for goal binder `u`, while omitting unrelated local-only `Empty`!
    let sub_def = felix_core::check_canonical_core(
        &gt,
        &CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::eq_term(
                    CoreType::Prop,
                    CanonicalTerm::app(
                        CanonicalTerm::app(CanonicalTerm::Global(sub_id), CanonicalTerm::Bound(1)),
                        CanonicalTerm::Bound(0),
                    ),
                    CanonicalTerm::Truth,
                ),
            ),
        ),
    )
    .unwrap();
    driver.facts.insert("subseteq".to_string(), sub_def.clone());
    driver
        .definition_facts
        .insert(sub_id, ("subseteq".to_string(), sub_def));
    let sub_goal = CanonicalTerm::app(
        CanonicalTerm::app(CanonicalTerm::Global(sub_id), b_u.clone()),
        b_a.clone(),
    );
    let let_u_empty = CanonicalTerm::eq_term(
        CoreType::Set,
        b_u,
        CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty),
    );
    let unrelated_empty = CanonicalTerm::app(
        CanonicalTerm::Global(foreign_id),
        CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty),
    );
    let empty_name = crate::tptp::aux_foundation_name(FoundationAxiomTag::EmptyCharacteristic);
    let min_with_let = driver.collect_minimal_atp_premises(
        &[felix_syntax::Marker("subseteq".to_string())],
        [&sub_goal, &let_u_empty].into_iter(),
        &[],
        true,
    );
    assert!(
        min_with_let.iter().any(|(n, _)| n == &empty_name),
        "local LetEq for goal binder must preserve EmptyCharacteristic"
    );
    let min_without_let = driver.collect_minimal_atp_premises(
        &[felix_syntax::Marker("subseteq".to_string())],
        [&sub_goal, &unrelated_empty].into_iter(),
        &[],
        true,
    );
    assert!(
        !min_without_let.iter().any(|(n, _)| n == &empty_name),
        "unrelated local Empty mention must be omitted on cited predicate goal"
    );
}

#[test]
fn per_module_visibility_isolates_facts_symbols_structures_and_notions() {
    let parse_with = |lex: &mut felix_syntax::Lexicon, src: &str, name: &str| {
        let scan = felix_syntax::scan_complete_verification_text(
            felix_syntax::SourceDescriptor::new(name),
            src,
        )
        .expect("scan must succeed");
        let mut parser = felix_syntax::FelixParser::from_lexicon(lex);
        let mut blocks = Vec::with_capacity(scan.chunks.len());
        for (idx, chunk) in scan.chunks.iter().enumerate() {
            let fixity = scan.chunk_fixities.get(idx).copied().flatten();
            if felix_syntax::adapt::adapt_lexicon_for_chunk_with_fixity(lex, chunk, fixity)
                .expect("fixture syntax must be unambiguous")
            {
                parser = felix_syntax::FelixParser::from_lexicon(lex);
            }
            blocks.push(parser.parse_block(chunk).expect("parse must succeed"));
        }
        blocks
    };

    let mut base_lex = felix_syntax::Lexicon::builtins();
    let base_src = r#"
\begin{definition}\label{base_p}
  Let $x$ be a set.
  $x$ is good iff $x = x$.
\end{definition}
"#;
    let base_blocks = parse_with(&mut base_lex, base_src, "base.tex");

    let mut lex_a = base_lex.clone();
    let mod_a_src = r#"
\begin{definition}\label{onlya}
  Let $x$ be a set.
  $\onlya{x} = x$.
\end{definition}

\begin{definition}\label{sharedop}
  Let $x$ be a set.
  $\sharedop{x} = x$.
\end{definition}

\begin{theorem}\label{only_in_a}
  Let $x$ be a set.
  Then $x = x$.
\end{theorem}
\begin{proof}
  Follows.
\end{proof}

\begin{classification}\label{cls_only_a}
  Let $x$ be a set.
  Then $x$ is good.
\end{classification}
\begin{proof}
  Follows by \obv{base_p}.
\end{proof}

\begin{struct}\label{struct_only_a}
  A boxa $X$ is a onesorted structure equipped with
  \begin{enumerate}
\item\label{boxa_field} a tag $\fielda[X] = \carrier[X]$;
  \end{enumerate}.
\end{struct}
"#;
    let mod_a_blocks = parse_with(&mut lex_a, mod_a_src, "a.tex");

    let mut lex_b = base_lex.clone();
    let mod_b_cite_a_src = r#"
\begin{theorem}\label{b_cites_a}
  Let $x$ be a set.
  Then $x = x$.
\end{theorem}
\begin{proof}
  Follows by \obv{only_in_a}.
\end{proof}
"#;
    let mod_b_cite_a_blocks = parse_with(&mut lex_b, mod_b_cite_a_src, "b_cite_a.tex");

    let mut lex_b_own = base_lex.clone();
    let mod_b_own_src = r#"
\begin{definition}\label{sharedop}
  Let $x$ be a set.
  $\sharedop{x} = \emptyset$.
\end{definition}

\begin{struct}\label{struct_only_b}
  A boxb $X$ is a onesorted structure equipped with
  \begin{enumerate}
\item\label{boxb_field} a tag $\fielda[X] = \carrier[X]$;
  \end{enumerate}.
\end{struct}

\begin{theorem}\label{only_in_b}
  Let $x$ be a set.
  Then $x = x$.
\end{theorem}
\begin{proof}
  Follows.
\end{proof}
"#;
    let mod_b_own_blocks = parse_with(&mut lex_b_own, mod_b_own_src, "b_own.tex");

    let mut driver = ModuleDriver::new();
    // Module 0: base
    driver.enter_module(0, &[0]).unwrap();
    driver.check_blocks(&base_blocks, false).unwrap();

    // Module 1: A (imports base)
    driver.enter_module(1, &[0, 1]).unwrap();
    driver.check_blocks(&mod_a_blocks, false).unwrap();
    let only_a_gid = driver
        .closure()
        .lookup_name("onlya")
        .expect("onlya must be visible in A")
        .id;
    let shared_a_gid = driver
        .closure()
        .lookup_name("sharedop")
        .expect("sharedop must be visible in A")
        .id;
    assert!(driver.facts().contains_key("only_in_a"));
    assert!(driver.structures().get("struct_only_a").is_some());
    assert!(driver
        .structures()
        .visible_field_resources("fielda")
        .is_some());

    // Module 2: B (imports ONLY base, NOT A)
    driver.enter_module(2, &[0, 2]).unwrap();
    assert!(
        driver.facts().get("only_in_a").is_none(),
        "fact from unimported sibling A must be invisible in B"
    );
    assert!(
        driver.closure().lookup_name("onlya").is_none(),
        "symbol from unimported sibling A must be invisible in B"
    );
    assert!(
        driver
            .closure()
            .global_typing()
            .lookup(&only_a_gid)
            .is_none(),
        "TCB GlobalTyping must reject GlobalId owned by unimported sibling A"
    );
    assert!(
        driver.structures().get("struct_only_a").is_none(),
        "structure schema from unimported sibling A must be invisible in B"
    );
    assert!(
        driver
            .structures()
            .visible_field_resources("fielda")
            .is_none(),
        "field declared only in unimported sibling A must be invisible in B"
    );
    assert!(
        driver
            .structures()
            .resolve_unique_field_key("fielda")
            .is_err(),
        "resolve_unique_field_key must not see unimported sibling A's field"
    );
    // Citing A's theorem in B must fail with UnknownReference.
    let cite_err = driver
        .check_blocks(&mod_b_cite_a_blocks, false)
        .expect_err("B must not be able to cite A's theorem without importing A");
    assert!(
        matches!(cite_err, CheckingError::UnknownReference(ref name) if name == "only_in_a"),
        "expected UnknownReference(only_in_a), got {cite_err:?}"
    );
    // Notion search in B must NOT use A's classification `cls_only_a` (`∀x. good(x)`).
    {
        let gt_b = driver.closure().global_typing();
        let good_id = driver
            .closure()
            .lookup_name("adj:good")
            .expect("base adj:good visible in B")
            .id;
        let pctx_b = ProofContext::root(driver.foundation().clone(), gt_b.clone());
        let pctx_x = pctx_b.extend_binder(CoreType::Set);
        let goal_good = pctx_x
            .scoped_term(&CanonicalTerm::app(
                CanonicalTerm::Global(good_id),
                CanonicalTerm::Bound(0),
            ))
            .unwrap();
        let mut auto_imports = Vec::new();
        let notion_in_b = crate::notion::prove_by_notion_auto_import(
            &gt_b,
            driver.notions(),
            &pctx_x,
            &mut auto_imports,
            &goal_good,
            4,
        );
        assert!(
            notion_in_b.is_none(),
            "unimported sibling A's classification must not be usable by notion search in B"
        );
    }

    // B can define its own `sharedop` and reuse field name `\fielda` cleanly without colliding with A.
    driver.check_blocks(&mod_b_own_blocks, false).unwrap();
    let shared_b_gid = driver
        .closure()
        .lookup_name("sharedop")
        .expect("B's own sharedop must be visible in B")
        .id;
    assert_ne!(
        shared_a_gid, shared_b_gid,
        "sibling modules defining the same symbol name must get distinct GlobalIds"
    );
    assert!(driver.structures().get("struct_only_b").is_some());
    assert!(driver
        .structures()
        .visible_field_resources("fielda")
        .is_some());

    // Module 3: C (imports ONLY A) sees A's `sharedop` and `struct_only_a`, NOT B's.
    driver.enter_module(3, &[0, 1, 3]).unwrap();
    assert_eq!(
        driver.closure().lookup_name("sharedop").map(|i| i.id),
        Some(shared_a_gid)
    );
    assert!(driver.facts().contains_key("only_in_a"));
    assert!(!driver.facts().contains_key("only_in_b"));
    assert!(driver.structures().get("struct_only_a").is_some());
    assert!(driver.structures().get("struct_only_b").is_none());

    // Module 4: D (imports ONLY B) sees B's `sharedop` and `struct_only_b`, NOT A's.
    driver.enter_module(4, &[0, 2, 4]).unwrap();
    assert_eq!(
        driver.closure().lookup_name("sharedop").map(|i| i.id),
        Some(shared_b_gid)
    );
    assert!(!driver.facts().contains_key("only_in_a"));
    assert!(driver.facts().contains_key("only_in_b"));
    assert!(driver.structures().get("struct_only_a").is_none());
    assert!(driver.structures().get("struct_only_b").is_some());
}

#[test]
fn audit_regression_function_type_collision_and_subscript_var_collision() {
    // 1. False theorem asserting 5 distinct Set->Set maps implies 5 distinct Prop->Prop maps
    //    must NEVER collapse premise and goal into identical FOF terms.
    let collision_tex = r#"
\begin{proposition}\label{function_type_collision}
For all $A,x$ we have if $x\in \{z\in A\mid \exists f,g,h,i,j:\Set\to\Set.\ ((g\neq f)\land (h\neq f)\land (h\neq g)\land (i\neq f)\land (i\neq g)\land (i\neq h)\land (j\neq f)\land (j\neq g)\land (j\neq h)\land (j\neq i))\}$, then $x\in \{z\in A\mid \exists f,g,h,i,j:\Prop\to\Prop.\ ((g\neq f)\land (h\neq f)\land (h\neq g)\land (i\neq f)\land (i\neq g)\land (i\neq h)\land (j\neq f)\land (j\neq g)\land (j\neq h)\land (j\neq i))\}$.
\end{proposition}
\begin{proof}
Fix $A,x$.
Assume $x\in \{z\in A\mid \exists f,g,h,i,j:\Set\to\Set.\ ((g\neq f)\land (h\neq f)\land (h\neq g)\land (i\neq f)\land (i\neq g)\land (i\neq h)\land (j\neq f)\land (j\neq g)\land (j\neq h)\land (j\neq i))\}$.
Follows by \auto.
\end{proof}
"#;
    let scan = felix_syntax::scan_complete_verification_text(
        felix_syntax::SourceDescriptor::new("collision.tex"),
        collision_tex,
    )
    .unwrap();
    let lex = felix_syntax::Lexicon::builtins();
    let parser = felix_syntax::FelixParser::from_lexicon(&lex);
    let blocks: Vec<_> = scan
        .chunks
        .iter()
        .map(|c| parser.parse_block(c).unwrap())
        .collect();
    let mut driver = ModuleDriver::new();
    driver.check_blocks(&blocks, false).unwrap();
    let reqs = driver.drain_emitted_requests();
    assert_eq!(
        reqs.len(),
        1,
        "false higher-order theorem must emit an unprovable ATP obligation (never close by Obvious)"
    );
    let req = &reqs[0].1;
    assert_eq!(
        req.dialect,
        felix_provers::VerificationDialect::Th0,
        "distinct arrow-type separations must route to TH0 rather than colliding in FOF:\n{}",
        req.problem_text
    );
    assert!(
        req.problem_text.contains("$i > $i") && req.problem_text.contains("$o > $o"),
        "TH0 obligation must preserve both Set->Set and Prop->Prop domains:\n{}",
        req.problem_text
    );
    assert!(
        !req.problem_text.contains("flx_ho_"),
        "uninterpreted flx_ho_* must not appear:\n{}",
        req.problem_text
    );

    // 2. False theorem quantifying both $a_{lpha}$ and $\alpha$ and asserting $a_{lpha}=\alpha$
    //    must NOT close by reflexivity / Obvious; it must emit an unprovable conjecture
    //    relating two distinct Skolem constants.
    let var_collision_tex = r#"
\begin{proposition}\label{var_name_collision}
For all $a_{lpha},\alpha$ we have $a_{lpha}=\alpha$.
\end{proposition}
\begin{proof}
Fix $a_{lpha},\alpha$.
Follows by \auto.
\end{proof}
"#;
    let scan2 = felix_syntax::scan_complete_verification_text(
        felix_syntax::SourceDescriptor::new("var_collision.tex"),
        var_collision_tex,
    )
    .unwrap();
    let blocks2: Vec<_> = scan2
        .chunks
        .iter()
        .map(|c| parser.parse_block(c).unwrap())
        .collect();
    let mut driver2 = ModuleDriver::new();
    driver2.check_blocks(&blocks2, false).unwrap();
    let reqs2 = driver2.drain_emitted_requests();
    assert_eq!(
        reqs2.len(),
        1,
        "For all a_{{lpha}}, alpha: a_{{lpha}} = alpha must NOT close without ATP"
    );
    assert!(
        reqs2[0].1.problem_text.contains("flx_c0 = flx_c1")
            || reqs2[0].1.problem_text.contains("flx_c1 = flx_c0"),
        "conjecture must compare two distinct variables, got:\n{}",
        reqs2[0].1.problem_text
    );
}

#[test]
fn audit2_duplicate_params_english_elem_of_and_compound_self_ref_bound() {
    let (base_driver, base_lexicon) = boot_driver_with_prelude();

    // 1. Duplicate formal parameters must be rejected across Defn::Op,
    //    Defn::Predicate, Defn::Fun, Block::Signature, and Expr::Lambda.
    for (label, snippet) in [
        (
            "Defn::Op",
            r#"
\begin{definition}\label{dup_op}
  $\dupOp{x}{x} = x$.
\end{definition}
"#,
        ),
        (
            "Defn::Predicate",
            r#"
\begin{definition}\label{dup_pred}
  $x$ is dup-related to $x$ iff $x = x$.
\end{definition}
"#,
        ),
        (
            "Defn::Fun",
            r#"
\begin{definition}\label{dup_fun}
  The dup-value of $x$ and $x$ is $x$.
\end{definition}
"#,
        ),
        (
            "Block::Signature",
            r#"
\begin{signature}\label{dup_sig}
  $\dupSig{x}{x}$ is a set.
\end{signature}
"#,
        ),
        (
            "Expr::Lambda",
            r#"
\begin{proposition}\label{dup_lam}
  $\fun{x, x : \Set}{x} = \fun{y, z : \Set}{z}$.
\end{proposition}
"#,
        ),
    ] {
        let mut driver = base_driver.clone();
        let mut lexicon = base_lexicon.clone();
        let err = check_snippet(&mut driver, &mut lexicon, snippet).expect_err(&format!(
            "{label} with duplicate formal parameters must be rejected"
        ));
        assert!(
            matches!(
                err,
                CheckingError::Elaboration(ElaborationError::DuplicateParameter(_))
            ),
            "{label}: expected DuplicateParameter, got {err:?}"
        );
    }

    // 2. English `element of` must enforce the same structure-membership check
    //    as symbolic `\in`.
    let magma_struct = r#"
\begin{struct}\label{test_magma}
  A test magma $G$ is a onesorted structure.
\end{struct}
"#;
    let mut struct_driver = base_driver.clone();
    let mut struct_lexicon = base_lexicon.clone();
    check_snippet(&mut struct_driver, &mut struct_lexicon, magma_struct)
        .expect("magma struct definition must check");

    for (label, english) in [
        (
            "predicate `is an element of G`",
            r#"
\begin{proposition}\label{eng_elem_pred}
  Let $G$ be a test magma.
  For all $x$ we have if $x$ is an element of $G$, then $x = x$.
\end{proposition}
\begin{proof}
  Follows.
\end{proof}
"#,
        ),
        (
            "quantified `every element x of G`",
            r#"
\begin{proposition}\label{eng_elem_quant}
  Let $G$ be a test magma.
  For every element $x$ of $G$ we have $x = x$.
\end{proposition}
\begin{proof}
  Follows.
\end{proof}
"#,
        ),
    ] {
        let mut d = struct_driver.clone();
        let mut l = struct_lexicon.clone();
        check_snippet(&mut d, &mut l, english).unwrap_or_else(|e| panic!("{label}: {e:?}"));
        let explicit = english.replace("of $G$", r"of $\carrier[G]$");
        let mut other = struct_driver.clone();
        check_snippet(&mut other, &mut struct_lexicon.clone(), &explicit).unwrap();
        let marker = if english.contains("eng_elem_pred") {
            "eng_elem_pred"
        } else {
            "eng_elem_quant"
        };
        assert_eq!(
            d.facts().get(marker).unwrap().term(),
            other.facts().get(marker).unwrap().term()
        );
    }

    // Using `\carrier[G]` explicitly with English `element of` must still succeed.
    {
        let mut d = struct_driver.clone();
        let mut l = struct_lexicon.clone();
        check_snippet(
            &mut d,
            &mut l,
            r#"
\begin{proposition}\label{eng_elem_carrier_ok}
  Let $G$ be a test magma.
  For every element $x$ of $\carrier[G]$ we have $x = x$.
\end{proposition}
\begin{proof}
  Follows.
\end{proof}
"#,
        )
        .expect("English `element of \\carrier[G]` must be accepted");
    }

    // 3. Compound quantifier domains must catch free self-references inside
    //    separation predicates, replacement bodies/guards, and `element of`.
    for (label, self_ref_tex) in [
        (
            "separation predicate self-ref",
            r#"
\begin{proposition}\label{sep_self_ref}
  For all $A$ we have for all $x \in \{y \in A \mid y = x\}$ we have $x = x$.
\end{proposition}
\begin{proof}
  Follows.
\end{proof}
"#,
        ),
        (
            "replacement body self-ref",
            r#"
\begin{proposition}\label{repl_self_ref}
  For all $A$ we have for all $x \in \{x \mid y \in A\}$ we have $x = x$.
\end{proposition}
\begin{proof}
  Follows.
\end{proof}
"#,
        ),
        (
            "English element-of separation self-ref",
            r#"
\begin{proposition}\label{eng_sep_self_ref}
  For all $A$ we have for every element $x$ of $\{y \in A \mid y = x\}$ we have $x = x$.
\end{proposition}
\begin{proof}
  Follows.
\end{proof}
"#,
        ),
    ] {
        let mut d = base_driver.clone();
        let mut l = base_lexicon.clone();
        let err = check_snippet(&mut d, &mut l, self_ref_tex)
            .expect_err(&format!("{label} must fail with SelfReferentialBound"));
        assert!(
            matches!(
                err,
                CheckingError::Elaboration(ElaborationError::SelfReferentialBound(_))
            ),
            "{label}: expected SelfReferentialBound, got {err:?}"
        );
    }

    // Non-self-referential separation domain (including shadowed inner binder `x`) must pass.
    {
        let mut d = base_driver.clone();
        let mut l = base_lexicon.clone();
        check_snippet(
            &mut d,
            &mut l,
            r#"
\begin{proposition}\label{sep_shadow_ok}
  For all $A$ we have for all $x \in \{x \in A \mid x = x\}$ we have $x = x$.
\end{proposition}
\begin{proof}
  Follows.
\end{proof}
"#,
        )
        .expect("shadowed inner binder inside separation predicate is not a self-reference");
    }
}

#[test]
fn audit2_final_prelude_rejects_tampered_role_body_and_kind() {
    let prelude_path = crate::test_support::library_root().join("prelude.tex");
    let original = std::fs::read_to_string(&prelude_path)
        .expect("read prelude.tex")
        .replace("\r\n", "\n");

    let check_prelude_text = |text: &str| -> Result<(), CheckingError> {
        let scan = felix_syntax::scan_complete_verification_text(
            felix_syntax::SourceDescriptor::new("tampered_prelude.tex"),
            text,
        )
        .unwrap();
        let mut lexicon = felix_syntax::Lexicon::builtins();
        let mut parser = felix_syntax::FelixParser::from_lexicon(&lexicon);
        let mut blocks = Vec::with_capacity(scan.chunks.len());
        for (idx, chunk) in scan.chunks.iter().enumerate() {
            let fixity = scan.chunk_fixities.get(idx).copied().flatten();
            if felix_syntax::adapt::adapt_lexicon_for_chunk_with_fixity(&mut lexicon, chunk, fixity)
                .unwrap()
            {
                parser = felix_syntax::FelixParser::from_lexicon(&lexicon);
            }
            blocks.push(parser.parse_block(chunk).unwrap());
        }
        let mut driver = ModuleDriver::new();
        driver.check_blocks(&blocks, true)
    };

    // 1. Replacing `omega_minimal` body with tautology `For all $x$ we have $x=x$.`
    //    must be rejected with `RoleContentMismatch { role: "omega_minimal" }`.
    let tampered_body = original.replace(
        "\\begin{proposition}[Inductive-set minimality]\\label{omega_minimal}\n    For all $A$ we have if $A$ is an inductive set, then\n    for all $x$ if $x\\in\\naturals$, then $x\\in A$.\n\\end{proposition}\n\\begin{proof}\n    Follows by \\auto{omega}.\n\\end{proof}",
        "\\begin{proposition}[Inductive-set minimality]\\label{omega_minimal}\n    For all $x$ we have $x=x$.\n\\end{proposition}\n\\begin{proof}\n    Follows.\n\\end{proof}",
    );
    assert!(
        tampered_body != original,
        "replacement pattern must match prelude.tex"
    );
    let err_body = check_prelude_text(&tampered_body)
        .expect_err("tampered omega_minimal body must fail FinalPrelude validation");
    assert_eq!(
        err_body,
        CheckingError::FinalPrelude(FinalPreludeError::RoleContentMismatch {
            role: "omega_minimal".to_string(),
        })
    );

    // 2. Changing `natural_number` from `\begin{abbreviation}` to `\begin{definition}`
    //    must be rejected with `RoleKindMismatch { role: "natural_number" }`.
    let tampered_kind = original
        .replace(
            "\\begin{abbreviation}[Natural numbers]\\label{natural_number}",
            "\\begin{definition}[Natural numbers]\\label{natural_number}",
        )
        .replace("\\end{abbreviation}", "\\end{definition}");
    assert_ne!(tampered_kind, original);
    let err_kind = check_prelude_text(&tampered_kind)
        .expect_err("natural_number as definition instead of abbreviation must fail FinalPrelude");
    assert_eq!(
        err_kind,
        CheckingError::FinalPrelude(FinalPreludeError::RoleKindMismatch {
            role: "natural_number".to_string(),
        })
    );
}

#[test]
fn audit4_setmap_requires_funs_and_enforces_structure_soundness() {
    let check_src = |src: &str| {
        let scan = felix_syntax::scan_complete_verification_text(
            felix_syntax::SourceDescriptor::new("audit4_setmap.tex"),
            src,
        )
        .unwrap();
        let mut lexicon = felix_syntax::Lexicon::builtins();
        let mut parser = felix_syntax::FelixParser::from_lexicon(&lexicon);
        let mut blocks = Vec::new();
        for (idx, chunk) in scan.chunks.iter().enumerate() {
            let fixity = scan.chunk_fixities.get(idx).copied().flatten();
            if felix_syntax::adapt::adapt_lexicon_for_chunk_with_fixity(&mut lexicon, chunk, fixity)
                .unwrap()
            {
                parser = felix_syntax::FelixParser::from_lexicon(&lexicon);
            }
            blocks.push(parser.parse_block(chunk).unwrap());
        }
        let mut driver = ModuleDriver::new();
        driver.check_blocks(&blocks, false)
    };

    // 1. Without `funs` in scope, `f : A \to B` must NEVER fall back to `f \in \pair{A}{B}`.
    let err_missing_funs = check_src(
        r#"
\begin{proposition}\label{bogus_map_fallback}
  For all $f, A, B$ if $f \in \pair{A}{B}$, then $f : A \to B$.
\end{proposition}
\begin{proof}
  Follows.
\end{proof}
"#,
    )
    .expect_err("SetMap without `funs` must fail instead of falling back to OrderedPair");
    assert!(
        matches!(
            err_missing_funs,
            CheckingError::Elaboration(ElaborationError::UnknownSymbol(ref sym)) if sym == "funs"
        ),
        "expected UnknownSymbol(funs), got {err_missing_funs:?}"
    );

    // 2. With `funs` declared and a structure `carrier_struct`, raw structure `G` in domain or
    //    codomain of `f : ... \to ...` must fail with `StructureSoundness`, matching
    //    `f \in \funs{G}{G}`, while `\carrier[G]` is accepted.
    let struct_preamble = r#"
\begin{definition}\label{funs}
  $\funs{A}{B} = \upair{\pow{A}}{\pow{B}}$.
\end{definition}
\begin{struct}\label{carrier_struct}
  A carrier structure $G$ is a onesorted structure.
\end{struct}
"#;
    for (label, formula) in [
        ("both_raw", "$f : G \\to G$"),
        ("dom_raw", "$f : G \\to A$"),
        ("cod_raw", "$f : A \\to G$"),
    ] {
        let src = format!(
            "{struct_preamble}\n\
             \\begin{{proposition}}\\label{{{label}}}\n\
               Let $G$ be a carrier structure.\n\
               For all $f, A$ if {formula}, then {formula}.\n\
             \\end{{proposition}}\n\
             \\begin{{proof}}\n\
               Follows.\n\
             \\end{{proof}}\n"
        );
        let err = check_src(&src).expect_err(&format!(
            "raw structure in SetMap ({label}) must fail StructureSoundness"
        ));
        assert!(
            matches!(
                err,
                CheckingError::Elaboration(ElaborationError::StructureSoundness(_))
            ),
            "expected StructureSoundness for {label}, got {err:?}"
        );
    }

    // Using explicit `\carrier[G]` in `f : \carrier[G] \to \carrier[G]` must succeed.
    let ok_src = format!(
        "{struct_preamble}\n\
         \\begin{{proposition}}\\label{{carrier_map_ok}}\n\
           Let $G$ be a carrier structure.\n\
           For all $f$ if $f : \\carrier[G] \\to \\carrier[G]$, then $f : \\carrier[G] \\to \\carrier[G]$.\n\
         \\end{{proposition}}\n\
         \\begin{{proof}}\n\
           Follows.\n\
         \\end{{proof}}\n"
    );
    check_src(&ok_src).expect("SetMap over explicit \\carrier[G] must succeed");
}

#[test]
fn audit5_nested_quantifier_compound_subject_and_reconstruction_evidence() {
    let check_src = |src: &str| {
        let scan = felix_syntax::scan_complete_verification_text(
            felix_syntax::SourceDescriptor::new("audit5.tex"),
            src,
        )
        .unwrap();
        let mut lexicon = felix_syntax::Lexicon::builtins();
        let mut parser = felix_syntax::FelixParser::from_lexicon(&lexicon);
        let mut blocks = Vec::new();
        for (idx, chunk) in scan.chunks.iter().enumerate() {
            let fixity = scan.chunk_fixities.get(idx).copied().flatten();
            if felix_syntax::adapt::adapt_lexicon_for_chunk_with_fixity(&mut lexicon, chunk, fixity)
                .unwrap()
            {
                parser = felix_syntax::FelixParser::from_lexicon(&lexicon);
            }
            blocks.push(parser.parse_block(chunk).unwrap());
        }
        let mut driver = ModuleDriver::new();
        let res = driver.check_blocks(&blocks, false);
        (res, driver)
    };

    // 1. Nested quantifier inside a compound subject must NOT pull sibling subjects
    //    into its negation scope (`b \notin C` must NOT prove `twin(no element of A) and b are elements of C`).
    let nested_bad_obv = r#"
\begin{abbreviation}\label{twin}
  The twin of $A$ is $A$.
\end{abbreviation}
\begin{proposition}\label{nested_quant_bad_obv}
  Let $A, C, b$ be sets.
  Suppose $b \notin C$.
  Then the twin of no element of $A$ and $b$ are elements of $C$.
\end{proposition}
\begin{proof}
  Follows by assumption.
\end{proof}
"#;
    let (res_bad_obv, _) = check_src(nested_bad_obv);
    assert!(
        matches!(res_bad_obv, Err(CheckingError::ProofStepMismatch(_))),
        "nested quantifier in compound subject must fail `Follows by assumption.` with ProofStepMismatch, got {res_bad_obv:?}"
    );

    let nested_bad_auto = r#"
\begin{abbreviation}\label{twin}
  The twin of $A$ is $A$.
\end{abbreviation}
\begin{proposition}\label{nested_quant_bad_auto}
  Let $A, C, b$ be sets.
  Suppose $b \notin C$.
  Then the twin of no element of $A$ and $b$ are elements of $C$.
\end{proposition}
\begin{proof}
  Follows.
\end{proof}
"#;
    let (res_bad_auto, driver_bad_auto) = check_src(nested_bad_auto);
    let emitted_atp = match res_bad_auto {
        Err(_) => true,
        Ok(_) => !driver_bad_auto.emitted_requests.is_empty(),
    };
    assert!(
        emitted_atp,
        "nested quantifier in compound subject must NOT be proved by `Follows.` with 0 ATP obligations"
    );

    // Positive soundness check: under `For all x, x \notin A` and `b \in C`,
    // `(¬∃x. x ∈ A ∧ x ∈ C) ∧ (b ∈ C)` IS genuinely provable!
    let nested_ok = r#"
\begin{abbreviation}\label{twin}
  The twin of $A$ is $A$.
\end{abbreviation}
\begin{proposition}\label{nested_quant_ok}
  Let $A, C, b$ be sets.
  Suppose $b \in C$.
  Suppose for all $x$ we have $x \notin A$.
  Then the twin of no element of $A$ and $b$ are elements of $C$.
\end{proposition}
\begin{proof}
  Follows.
\end{proof}
"#;
    let (res_ok, driver_ok) = check_src(nested_ok);
    res_ok.expect("genuinely true compound subject with nested quantifier must verify");
    let fact_term = driver_ok
        .facts
        .get("nested_quant_ok")
        .expect("verified fact must exist")
        .term();
    // Peel 3 foralls + 2 header implications and confirm the conclusion is a top-level `And(Not(Exists(...)), Member(b, C))`.
    let mut cur = fact_term;
    for _ in 0..3 {
        let CanonicalTerm::Forall(_, body) = cur else {
            panic!("expected outer Forall");
        };
        cur = body.as_ref();
    }
    for _ in 0..2 {
        let CanonicalTerm::Imp(_, body) = cur else {
            panic!("expected header Imp");
        };
        cur = body.as_ref();
    }
    assert!(
        matches!(cur, CanonicalTerm::And(l, _) if matches!(l.as_ref(), CanonicalTerm::Not(_))),
        "expected top-level conjunction `And(Not(Exists(..)), b ∈ C)`, got {cur:?}"
    );

    // 2. Structure reconstruction must require active checked structure evidence on the base:
    //    plain set vars, equality aliases (`Let N = R`), out-of-scope subproof assertions,
    //    insufficient parent schemas, and unasserted plain definitions must all fail with
    //    `StructureSoundness`.
    let struct_base = r#"
\begin{struct}\label{coord_rec}
  Let $X$ be a set.
  A coordinate record $R$ on $X$ is a record equipped with
  \begin{enumerate}
\item a set $\atlas[R]$;
  \end{enumerate}.
\end{struct}
\begin{definition}\label{plain_coord}
  $\PlainCoord{X} = \structure[coordinate record on X]{\atlas=\emptyset}$.
\end{definition}
"#;

    for (label, body) in [
        (
            "alias_plain_set",
            r#"
\begin{proposition}\label{alias_plain}
  Let $R, X$ be sets.
  Then $R = R$.
\end{proposition}
\begin{proof}
  Let $N = R$.
  $(coordinate record on X based on N) = (coordinate record on X based on N)$.
  Follows.
\end{proof}
"#,
        ),
        (
            "alias_of_struct",
            r#"
\begin{proposition}\label{alias_of_struct}
  Let $R$ be a coordinate record on $X$.
  Then $R = R$.
\end{proposition}
\begin{proof}
  Let $N = R$.
  $(coordinate record on X based on N) = (coordinate record on X based on N)$.
  Follows.
\end{proof}
"#,
        ),
        (
            "escaped_subproof_scope",
            r#"
\begin{proposition}\label{escaped_scope}
  Let $R, X$ be sets.
  Then $R = R$.
\end{proposition}
\begin{proof}
  Show if $R$ is a coordinate record on $X$, then $R = R$.
  \begin{subproof}
Assume $R$ is a coordinate record on $X$.
$(coordinate record on X based on R) = (coordinate record on X based on R)$.
Follows.
  \end{subproof}
  $(coordinate record on X based on R) = (coordinate record on X based on R)$.
  Follows.
\end{proof}
"#,
        ),
        (
            "missing_copied_field",
            r#"
\begin{proposition}\label{missing_field}
  Let $R$ be a record.
  Let $X$ be a set.
  Then $(coordinate record on X based on R) = (coordinate record on X based on R)$.
\end{proposition}
\begin{proof}
  Follows.
\end{proof}
"#,
        ),
        (
            "unasserted_plain_def",
            r#"
\begin{proposition}\label{unasserted_def}
  Let $X$ be a set.
  Then $(coordinate record on X based on \PlainCoord{X}) = (coordinate record on X based on \PlainCoord{X})$.
\end{proposition}
\begin{proof}
  Follows.
\end{proof}
"#,
        ),
    ] {
        let full = format!("{struct_base}\n{body}");
        let (res, _) = check_src(&full);
        let err = res.expect_err(&format!(
            "reconstruction case `{label}` must be rejected with StructureSoundness"
        ));
        assert!(
            matches!(
                err,
                CheckingError::Elaboration(ElaborationError::StructureSoundness(_))
            ),
            "case `{label}` expected StructureSoundness, got {err:?}"
        );
    }

    // Positive reconstruction cases:
    // (a) inside subproof where `Assume R is a coordinate record on X` is active,
    // (b) alias `Let N = R` after explicitly proving `N is a coordinate record on X`,
    // (c) `Let R be a record` when all copied fields are overridden (`with \atlas = \emptyset`),
    // (d) expression `\PlainCoord{X}` when explicitly assumed to be a coordinate record on `X`.
    let recon_ok = format!(
        "{struct_base}\n{}",
        r#"
\begin{proposition}\label{recon_subproof_ok}
  Let $R, X$ be sets.
  Then $R = R$.
\end{proposition}
\begin{proof}
  Show if $R$ is a coordinate record on $X$, then $R = R$.
  \begin{subproof}
Assume $R$ is a coordinate record on $X$.
$(coordinate record on X based on R) = (coordinate record on X based on R)$.
Follows.
  \end{subproof}
  Follows.
\end{proof}
\begin{proposition}\label{recon_alias_asserted_ok}
  Let $R, X$ be sets.
  Suppose $R$ is a coordinate record on $X$.
  Then $R = R$.
\end{proposition}
\begin{proof}
  Let $N = R$.
  $N$ is a coordinate record on $X$.
  $(coordinate record on X based on N) = (coordinate record on X based on N)$.
  Follows.
\end{proof}
\begin{proposition}\label{recon_parent_override_ok}
  Let $R$ be a record.
  Let $X$ be a set.
  Then $(coordinate record on X based on R with \atlas = \emptyset) = (coordinate record on X based on R with \atlas = \emptyset)$.
\end{proposition}
\begin{proof}
  Follows.
\end{proof}
\begin{proposition}\label{recon_expr_asserted_ok}
  Let $X$ be a set.
  Suppose $\PlainCoord{X}$ is a coordinate record on $X$.
  Then $(coordinate record on X based on \PlainCoord{X}) = (coordinate record on X based on \PlainCoord{X})$.
\end{proposition}
\begin{proof}
  Follows.
\end{proof}
"#
    );
    let (res_recon_ok, _) = check_src(&recon_ok);
    res_recon_ok.expect("valid checked reconstruction cases must all verify");
}
