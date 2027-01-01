use super::*;

const AXIOM: &str = r"\begin{axiom}\label{same} For all $x$ we have $x=x$. \end{axiom}";
const TOP: &str = r"\begin{theorem}\label{top} For all $x$ we have $x=x$. \end{theorem}
\begin{proof} Omitted. \end{proof}";
const NESTED: &str = r"\begin{theorem}\label{nested} For all $x$ we have $x=x$. \end{theorem}
\begin{proof} Fix $x$. Omitted. \end{proof}";
const USES: &str = r"
\begin{theorem}\label{citation} For all $x$ we have $x=x$. \end{theorem}
\begin{proof} Follows by \obv{nested}. \end{proof}
\begin{theorem}\label{usesax} For all $x$ we have $x=x$. \end{theorem}
\begin{proof} Follows by \obv{same}. \end{proof}
\begin{theorem}\label{indep} For all $x$ we have $x=x$. \end{theorem}";

fn check_origins(driver: &ModuleDriver) {
    for (marker, expected) in [
        ("same", EscapeKinds::SOURCE_AXIOM),
        ("top", EscapeKinds::OMITTED),
        ("nested", EscapeKinds::OMITTED),
        ("citation", EscapeKinds::OMITTED),
        ("usesax", EscapeKinds::SOURCE_AXIOM),
        ("indep", EscapeKinds::EMPTY),
    ] {
        let authority = driver.authorities().get(marker).unwrap();
        assert_eq!(authority.safety.escapes(), expected, "{marker}");
        assert_eq!(
            matches!(
                authority.authorization,
                DirectAuthorization::OmittedAuthorization
            ),
            matches!(marker, "top" | "nested")
        );
    }
}

fn check_omission_locations(driver: &ModuleDriver, source: &str) {
    let omissions: Vec<_> = driver
        .local_direct_escapes()
        .into_iter()
        .filter(|(kind, _)| *kind == EscapeKind::Omitted)
        .map(|(_, loc)| loc)
        .collect();
    let expected: Vec<_> = source
        .lines()
        .enumerate()
        .filter_map(|(i, line)| {
            line.find("Omitted.").map(|j| {
                felix_syntax::Location::new(
                    felix_syntax::SourceDescriptor::new("audit.tex"),
                    i + 1,
                    j + 1,
                )
            })
        })
        .collect();
    assert_eq!(omissions, expected);
}

#[test]
fn nested_escape_keeps_its_own_identity_in_both_declaration_orders() {
    for blocks in [[AXIOM, NESTED, TOP, USES], [TOP, NESTED, AXIOM, USES]] {
        let source = blocks.join("\n");
        let mut driver = ModuleDriver::new();
        driver.set_internal_solver_config(felix_solver::SolverConfig::enabled_default());
        check(&mut driver, &source);
        check_origins(&driver);
        check_omission_locations(&driver, &source);
        assert_eq!(driver.direct_escapes().len(), 3);
    }
}

#[test]
fn nested_escape_and_its_citations_survive_module_and_seed_imports() {
    let mut initial = ModuleDriver::new();
    initial.enter_module(1, &[1]).unwrap();
    check(&mut initial, AXIOM);
    let (base, seed) = initial.finish_module_with_seed().unwrap();
    let scope = Arc::new(ModuleMask::from_ids(&[1, 2]));
    for mut driver in [
        ModuleDriver::from_imports(2, scope.clone(), &[&base]).unwrap(),
        ModuleDriver::from_seed_and_deltas(2, scope, Arc::new(seed), &[]).unwrap(),
    ] {
        driver.set_internal_solver_config(felix_solver::SolverConfig::enabled_default());
        let source = [TOP, NESTED, USES].join("\n");
        check(&mut driver, &source);
        check_origins(&driver);
        check_omission_locations(&driver, &source);
        assert_eq!(driver.local_direct_escapes().len(), 2);
        let (middle, seed) = driver.finish_module_with_seed().unwrap();
        let graph = Arc::new(ModuleMask::from_ids(&[1, 2, 3]));
        for mut end in [
            ModuleDriver::from_imports(3, graph.clone(), &[&base, &middle]).unwrap(),
            ModuleDriver::from_seed_and_deltas(3, graph, Arc::new(seed), &[]).unwrap(),
        ] {
            check(
                &mut end,
                r"
              \begin{theorem}\label{last} For all $x$ we have $x=x$. \end{theorem}
              \begin{proof} Follows by \obv{citation}. \end{proof}",
            );
            assert_eq!(
                end.authorities().get("last").unwrap().safety.escapes(),
                EscapeKinds::OMITTED
            );
            assert!(end.local_direct_escapes().is_empty());
            assert_eq!(end.direct_escapes().len(), 3);
            end.finish_module().unwrap();
        }
    }
}

#[test]
fn explicit_axiom_use_and_multiple_real_omissions_still_accumulate() {
    let source = r"\begin{axiom}\label{prior} For all $x$ we have $x=\emptyset$. \end{axiom}
\begin{theorem}\label{mixed} For all $x$ we have $x=\emptyset$. \end{theorem}
\begin{proof}
Fix $x$.
$x=\emptyset$ by \obv{prior}.
Show $x=x$.
\begin{subproof}
    Omitted.
\end{subproof}
Omitted.
\end{proof}";
    let mut driver = ModuleDriver::new();
    check(&mut driver, source);
    let mixed = driver.authorities().get("mixed").unwrap();
    assert_eq!(
        mixed.safety.escapes(),
        EscapeKinds::SOURCE_AXIOM.union(EscapeKinds::OMITTED)
    );
    check_omission_locations(&driver, source);
    assert_eq!(driver.local_direct_escapes().len(), 3);
}

#[test]
fn omission_slots_are_distinct_and_rollback_restores_anonymous_taint() {
    let mut driver = duplicates();
    let fact = driver.facts.get("axiomatic").unwrap().clone();
    let ctx = ProofContext::root(driver.foundation.clone(), driver.closure.global_typing());
    driver.current_proof_requests = Some(SourceProofAudit::default());
    let mut imports = ProofImports::default();
    let loc = felix_syntax::Location::anonymous(21, 7);
    let first = imports.push_omitted(&fact, 1, "proof", &loc);
    let snapshot = driver.snapshot_speculative_proof_state(imports.len());
    let second = imports.push_omitted(&fact, 1, "proof", &loc);
    let anon = imports.intern_anonymous(&fact);
    assert_eq!([first.0, second.0, anon.0], [0, 1, 2]);
    let replay = |driver: &mut ModuleDriver, imports: &ProofImports, ix| {
        let proof = felix_kernel::imported_proof(&ctx, ix, &fact);
        replay_checked_proof(&ctx, imports, &proof).unwrap();
        driver.note_used_imports_safety(imports, proof.derivation());
        driver.current_proof_requests.as_ref().unwrap().escapes
    };
    assert_eq!(replay(&mut driver, &imports, second), EscapeKinds::OMITTED);
    driver.restore_speculative_proof_state(&mut imports, snapshot);
    let restored = imports.intern_anonymous(&fact);
    assert_eq!(restored, second);
    assert_eq!(
        replay(&mut driver, &imports, restored),
        EscapeKinds::SOURCE_AXIOM
    );
    assert_eq!(imports.into_omissions(1, "proof").unwrap(), [loc]);
}

#[test]
fn omitted_imports_cannot_migrate_to_a_different_proof() {
    let driver = duplicates();
    let fact = driver.facts.get("axiomatic").unwrap();
    for (owner, name) in [(1, "other"), (2, "proof")] {
        let mut imports = ProofImports::default();
        imports.push_omitted(fact, 1, "proof", &felix_syntax::Location::anonymous(1, 1));
        assert!(matches!(
            imports.into_omissions(owner, name),
            Err(CheckingError::ProofStepMismatch(_))
        ));
    }
}
