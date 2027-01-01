use super::*;
use crate::declaration::tests::{boot_driver_with_prelude, check_snippet};

#[test]
fn carrier_projection_uses_the_public_name_in_diagnostics() {
    let (mut driver, _) = boot_driver_with_prelude();
    driver.ensure_builtin_structures().unwrap();
    let key = FieldKey::new(BUILTIN_MODULE_ID, "onesorted_structure", "carrier");
    let id = driver
        .structures
        .field_resources_by_key(&key)
        .unwrap()
        .projection_id;
    let mut renderer = Renderer::new(&driver, 0);
    assert_eq!(renderer.term(&CanonicalTerm::Global(id)).0, "carrier");
    assert!(!renderer.truncated);
}

// A small syntactic analogue of the singleton-distribution failure. The
// signatures are deliberately opaque: this checks the queued obligation,
// without granting it a successful ATP verdict.
#[test]
fn membership_application_preserves_argument_order_and_local_definitions() {
    let (mut driver, mut lex) = boot_driver_with_prelude();
    let proof = r#"\begin{signature}\label{funs}
$\funs{A}{B}$ is a set.
\end{signature}
\begin{signature}\label{reals}
$\reals$ is a set.
\end{signature}
\begin{signature}\label{partial}
$\RealDistributionPartial{I}{U}{T}{i}$ is a set.
\end{signature}
\begin{lemma}\label{distribution_target}
Let $I,U,T,i,M$ be sets.
Then $M=M$.
\end{lemma}
\begin{proof}
Let $A=M$.
Let $P=\RealDistributionPartial{I}{U}{T}{i}$.
$P\in\funs{A}{\reals}$ by
    \auto{setext}.
Let $W=A$.
Follows.
\end{proof}"#;
    check_snippet(&mut driver, &mut lex, proof).unwrap();
    let d = driver.emitted_diagnostics()[0].as_ref().unwrap();
    let target = d.goal.as_deref().unwrap();
    assert!(
        target.starts_with("P ∈ ") && target.contains("funs(A, ") && target.contains("reals"),
        "{d:?}"
    );
    assert!(d
        .bindings
        .iter()
        .any(|b| b.starts_with("P = ") && b.contains("(I, U, T, i)")));
    assert!(d.bindings.iter().any(|b| b.starts_with("A = M")));
    assert!(!d.bindings.iter().any(|b| b.starts_with('W')));
    assert_eq!(d.references, ["setext"]);
    assert_eq!(d.location.as_ref().unwrap().line, 18);
}

#[test]
fn take_and_fix_report_the_local_goal_before_unwinding_binders() {
    let (mut driver, mut lex) = boot_driver_with_prelude();
    let proof = r#"\begin{lemma}\label{witness}
Let $A$ be a set.
Then $A=A$.
\end{lemma}
\begin{proof}
Take $x$ such that $x\in A$ by \obv{missing}.
Follows.
\end{proof}"#;
    check_snippet(&mut driver, &mut lex, proof).unwrap_err();
    let d = driver.last_proof_diagnostic().unwrap();
    assert_eq!(d.step_path, ["Take[1]"]);
    assert!(d.goal.as_ref().unwrap().contains("∃"));
    assert_eq!(d.bindings[0], "requested witness x");
    let proof = r#"\begin{lemma}\label{fixing}
For all $x$ we have $x=x$.
\end{lemma}
\begin{proof}
Fix $a,b$.
Follows.
\end{proof}"#;
    check_snippet(&mut driver, &mut lex, proof).unwrap_err();
    let d = driver.last_proof_diagnostic().unwrap();
    assert_eq!(d.step_path, ["Fix[1]"]);
    assert_eq!(d.goal.as_deref(), Some("a = a"));
    assert_eq!(d.bindings, ["a : Set"]);
}

#[test]
fn unresolved_parameter_retains_known_name_and_expected_type() {
    let (mut driver, mut lex) = boot_driver_with_prelude();
    let proof = r#"\begin{axiom}\label{chained}
For all $x,y,z$ we have if $x\in y$ and $y\in z$, then $x\in z$.
\end{axiom}
\begin{lemma}\label{unresolved}
Let $A,B$ be sets.
Then $A\in B$.
\end{lemma}
\begin{proof}
Follows by \obv{chained}.
\end{proof}"#;
    let err = check_snippet(&mut driver, &mut lex, proof).unwrap_err();
    let d = driver.last_proof_diagnostic().unwrap();
    assert!(d.obvious_failure.is_some());
    assert!(
        d.matches
            .iter()
            .any(|m| m.contains("unresolved parameter #1 y (Set)")),
        "{d:?} / {err:?}"
    );
}

#[test]
fn shadowed_binders_and_large_terms_degrade_without_ambiguity() {
    let mut driver = ModuleDriver::new();
    let mut scope = ElaborationScope::new();
    scope.push("A".into(), CoreType::Set);
    scope.push("A".into(), CoreType::Set);
    driver.proof_trace.push_frame();
    driver.proof_trace.binders(&scope);
    let mut render = Renderer::new(&driver, 2);
    assert_eq!(render.local(0), "A");
    assert_eq!(render.local(1), "<local#1>");
    let mut huge = CanonicalTerm::Bound(0);
    for _ in 0..2048 {
        huge = CanonicalTerm::app(huge, CanonicalTerm::Bound(1));
    }
    let mut render = Renderer::new(&driver, 2);
    let display = render.term(&huge).0;
    assert!(render.truncated && display.contains('…'));
    assert!(display.len() < 1024);
}

#[test]
fn failed_matching_reports_actual_citation_substitution_and_premise() {
    let (mut driver, mut lex) = boot_driver_with_prelude();
    let mut plain = driver.clone();
    let mut plain_lex = lex.clone();
    plain.set_proof_diagnostics(false);
    let proof = r#"\begin{axiom}\label{other}
For all $x,y$ we have $x=x$ and $y=y$.
\end{axiom}
\begin{axiom}\label{flip}
For all $x,y$ we have if $x\in y$, then $y\in x$.
\end{axiom}
\begin{lemma}\label{blocked}
Let $A,B$ be sets.
Suppose $A=A$ and $B=B$.
Then $A\in B$.
\end{lemma}
\begin{proof}
Follows by \obv{other,other,flip}.
\end{proof}"#;
    let err = check_snippet(&mut driver, &mut lex, proof).unwrap_err();
    assert_eq!(
        err,
        check_snippet(&mut plain, &mut plain_lex, proof).unwrap_err()
    );
    assert!(plain.last_proof_diagnostic().is_none());
    let d = driver.last_proof_diagnostic().unwrap();
    assert!(
        d.matches.iter().any(|m| m.starts_with("flip ")
            && m.contains("#0 := B")
            && m.contains("#1 := A")
            && m.ends_with("B ∈ A")),
        "{d:?} / {err:?}"
    );
    assert!(d.limits.iter().any(|c| c.label == "refutation work"));
}

#[test]
fn failing_calc_edge_has_its_own_target() {
    let (mut driver, mut lex) = boot_driver_with_prelude();
    let proof = r#"\begin{lemma}\label{arithmetic}
Let $A,B$ be sets.
Then $A=B$.
\end{lemma}
\begin{proof}
\begin{align*}
A &= A \\
  &= B
\end{align*}
Follows.
\end{proof}"#;
    check_snippet(&mut driver, &mut lex, proof).unwrap_err();
    let d = driver.last_proof_diagnostic().unwrap();
    assert_eq!(d.step_path, ["Calc[1].2"]);
    assert_eq!(d.location.as_ref().unwrap().line, 8);
    assert_eq!(d.goal.as_deref(), Some("A = B"));
}

#[test]
fn two_atp_obligations_have_distinct_origins_and_identical_requests_with_diagnostics_off() {
    let (mut driver, mut lex) = boot_driver_with_prelude();
    let mut baseline = driver.clone();
    let mut baseline_lex = lex.clone();
    baseline.set_proof_diagnostics(false);
    let proof = r#"\begin{lemma}\label{two_goals}
Let $X,Y$ be sets.
Then $X=X$.
\end{lemma}
\begin{proof}
Let $A=Y$.
Let $P=X$.
$P \in A$ by \auto.
Let $W=A$.
$W \in P$ by \auto.
Follows.
\end{proof}"#;
    check_snippet(&mut driver, &mut lex, proof).unwrap();
    check_snippet(&mut baseline, &mut baseline_lex, proof).unwrap();
    assert!(driver.last_proof_diagnostic().is_none());
    assert_eq!(driver.emitted_requests().len(), 2);
    assert_eq!(driver.emitted_diagnostics().len(), 2);
    let first = driver.emitted_diagnostics()[0].as_ref().unwrap();
    let second = driver.emitted_diagnostics()[1].as_ref().unwrap();
    assert_eq!(first.goal.as_deref(), Some("P ∈ A"));
    assert_eq!(first.location.as_ref().unwrap().line, 8);
    assert_eq!(second.location.as_ref().unwrap().line, 10);
    assert_eq!(second.goal.as_deref(), Some("W ∈ P"));
    assert_eq!(first.declaration, "two_goals");
    assert_eq!(first.step_path, ["Have[3]"]);
    assert_eq!(first.subgoal, 1);
    assert_eq!(second.subgoal, 2);
    assert!(first.bindings.iter().any(|v| v.starts_with("P = X")));
    assert!(first.bindings.iter().any(|v| v.starts_with("A = Y")));
    assert!(!first.bindings.iter().any(|v| v.starts_with('W')));
    assert!(second.hypotheses.iter().any(|h| h == "P ∈ A"));
    assert!(baseline.emitted_diagnostics().iter().all(Option::is_none));
    assert_eq!(
        baseline.authorities().get("two_goals"),
        driver.authorities().get("two_goals")
    );
    let ids = |driver: &ModuleDriver| {
        driver
            .emitted_requests()
            .iter()
            .map(|(m, r)| (m.clone(), PreparedRequestId::from_request(r)))
            .collect::<Vec<_>>()
    };
    assert_eq!(ids(&baseline), ids(&driver));
    for ((_, left), (_, right)) in baseline
        .emitted_requests()
        .iter()
        .zip(driver.emitted_requests())
    {
        let tiers = |r: &PreparedVerificationRequest| {
            std::iter::successors(Some(r), |tier| tier.fallback.as_deref())
                .map(|tier| {
                    (
                        tier.mode,
                        tier.dialect,
                        tier.problem_text.clone(),
                        tier.fallback.as_ref().map(|f| f.follows_quick_attempt()),
                    )
                })
                .collect::<Vec<_>>()
        };
        assert_eq!(tiers(left), tiers(right));
    }
    let (requests, origins) = driver.drain_emitted_with_origins();
    assert_eq!(requests.len(), 2);
    assert_eq!(origins.len(), 2);
    assert!(driver.emitted_requests().is_empty());
    assert!(driver.emitted_diagnostics().is_empty());
}

#[test]
fn inner_failure_keeps_references_and_discards_rolled_back_atp_work() {
    let (mut driver, mut lex) = boot_driver_with_prelude();
    let proof = r#"\begin{lemma}\label{nested}
Let $A,B$ be sets.
Then $A=A$.
\end{lemma}
\begin{proof}
$A \in B$ by \auto.
Show that $B=B$.
\begin{subproof}
Since $B=B$, we have $A \in B$ by \obv{not_here}.
\end{subproof}
Follows.
\end{proof}"#;
    let err = check_snippet(&mut driver, &mut lex, proof).unwrap_err();
    assert_eq!(err, CheckingError::UnknownReference("not_here".into()));
    assert!(driver.emitted_requests().is_empty());
    assert!(driver.emitted_diagnostics().is_empty());
    let d = driver.last_proof_diagnostic().unwrap();
    assert_eq!(d.goal.as_deref(), Some("A ∈ B"));
    assert_eq!(d.location.as_ref().unwrap().line, 9);
    assert_eq!(d.step_path, ["Subclaim[2]", "Since[1].2"]);
    assert!(d.hypotheses.iter().any(|h| h == "B = B"));
    assert_eq!(d.references, ["not_here"]);
    assert!(driver.proof_trace.frames.is_empty());
    assert!(!driver
        .visible_reference_names()
        .iter()
        .any(|r| r == "nested" || r.starts_with('\0')));
}

#[test]
fn implicit_close_belongs_to_pending_declaration_not_next_block() {
    let (mut driver, mut lex) = boot_driver_with_prelude();
    let proof = r#"\begin{lemma}\label{pending}
Let $A$ be a set.
Then $A\in A$.
\end{lemma}
\begin{lemma}\label{following}
Let $A$ be a set.
Then $A=A$.
\end{lemma}"#;
    check_snippet(&mut driver, &mut lex, proof).unwrap_err();
    let d = driver.last_proof_diagnostic().unwrap();
    assert_eq!(d.declaration, "pending");
    assert_eq!(d.step_path, ["implicit Qed[1]"]);
    assert_eq!(d.location.as_ref().unwrap().line, 1);
    assert_eq!(d.goal.as_deref(), Some("A ∈ A"));
}

#[test]
fn user_structure_projections_and_records_render_without_internal_hashes() {
    let (mut driver, mut lex) = boot_driver_with_prelude();
    let src = r#"\begin{struct}\label{my_magma}
A my magma $M$ is a onesorted structure equipped with
\begin{enumerate}
  \item $\myop$;
  \item $\myunit$;
\end{enumerate}
such that
\begin{enumerate}
  \item\label{my_magma_refl} $M = M$.
\end{enumerate}
\end{struct}
\begin{proposition}\label{record_goal_fail}
Let $M$ be a my magma and $b$ be a set.
Then $\myop[(my magma based on M with \myunit = b)] = b$.
\end{proposition}
\begin{proof}
Follows by \auto.
\end{proof}"#;
    check_snippet(&mut driver, &mut lex, src).unwrap();
    let d = driver.emitted_diagnostics()[0].as_ref().unwrap();
    let goal = d.goal.as_deref().unwrap();
    assert!(!goal.contains("__proj_"), "{goal}");
    assert!(!goal.contains("__sel_"), "{goal}");
    assert!(!goal.contains("PairSet("), "{goal}");
    assert!(goal.contains("myop("), "{goal}");
    assert!(goal.contains("#myunit := b"), "{goal}");
    assert!(goal.ends_with("= b"), "{goal}");
}

#[test]
fn elaboration_error_inside_declaration_captures_inner_line() {
    let (mut driver, mut lex) = boot_driver_with_prelude();
    let src = r#"\begin{proposition}\label{self_bound}
For all $x \in x$ we have $x = x$.
\end{proposition}"#;
    let err = check_snippet(&mut driver, &mut lex, src).unwrap_err();
    assert!(matches!(
        err,
        CheckingError::Elaboration(ElaborationError::SelfReferentialBound(_))
    ));
    let d = driver.last_proof_diagnostic().unwrap();
    assert_eq!(d.location.as_ref().unwrap().line, 2, "{d:?}");
}

#[test]
fn transfinite_induction_duplicate_hereditary_guard_reports_multiple_guards_on_binder() {
    let (mut driver, mut lex) = boot_driver_with_prelude();
    let setup = r#"\begin{signature}\label{rford_sig}
$x$ can be rford.
\end{signature}
\begin{axiom}\label{rford_hered}
Let $a$ be an rford set and $b \in a$.
Then $b$ is rford.
\end{axiom}
\begin{signature}\label{altord_sig}
$x$ can be altord.
\end{signature}
\begin{axiom}\label{altord_hered}
Let $a$ be an altord set and $b \in a$.
Then $b$ is altord.
\end{axiom}"#;
    check_snippet(&mut driver, &mut lex, setup).unwrap();

    // Case 1: (A, A) — duplicate hereditary guard on the same binder `x`.
    let dup_guard = r#"\begin{proposition}\label{dup_ord_guard}
Let $x$ be an rford set.
Suppose $x$ is rford.
Then $x = x$.
\end{proposition}
\begin{proof}[Proof by transfinite induction]
Follows.
\end{proof}"#;
    let err = check_snippet(&mut driver.clone(), &mut lex.clone(), dup_guard).unwrap_err();
    assert_eq!(
        err,
        CheckingError::AmbiguousInduction {
            kind: InductionKind::Transfinite,
            reason: AmbiguousInductionReason::MultipleGuardsOnBinder {
                binder: "x".into(),
                guards: vec![HereditaryGuardCount {
                    name: "rford".into(),
                    count: 2,
                }],
            },
        }
    );

    // Case 2: (A, B) — two distinct hereditary guards on the same binder `x`.
    let distinct_guards = r#"\begin{proposition}\label{distinct_ord_guard}
Let $x$ be an rford set.
Suppose $x$ is altord.
Then $x = x$.
\end{proposition}
\begin{proof}[Proof by transfinite induction]
Follows.
\end{proof}"#;
    let err = check_snippet(&mut driver.clone(), &mut lex.clone(), distinct_guards).unwrap_err();
    assert_eq!(
        err,
        CheckingError::AmbiguousInduction {
            kind: InductionKind::Transfinite,
            reason: AmbiguousInductionReason::MultipleGuardsOnBinder {
                binder: "x".into(),
                guards: vec![
                    HereditaryGuardCount {
                        name: "rford".into(),
                        count: 1,
                    },
                    HereditaryGuardCount {
                        name: "altord".into(),
                        count: 1,
                    },
                ],
            },
        }
    );

    // Case 3: (A, A, B) — mixed duplicate + distinct hereditary guards on `x`.
    let mixed_aab = r#"\begin{proposition}\label{mixed_aab_ord_guard}
Let $x$ be an rford set.
Suppose $x$ is rford.
Suppose $x$ is altord.
Then $x = x$.
\end{proposition}
\begin{proof}[Proof by transfinite induction]
Follows.
\end{proof}"#;
    let err = check_snippet(&mut driver.clone(), &mut lex.clone(), mixed_aab).unwrap_err();
    assert_eq!(
        err,
        CheckingError::AmbiguousInduction {
            kind: InductionKind::Transfinite,
            reason: AmbiguousInductionReason::MultipleGuardsOnBinder {
                binder: "x".into(),
                guards: vec![
                    HereditaryGuardCount {
                        name: "rford".into(),
                        count: 2,
                    },
                    HereditaryGuardCount {
                        name: "altord".into(),
                        count: 1,
                    },
                ],
            },
        }
    );

    // Case 4: (A, A, B, B) — multiple duplicated hereditary guards on `x`.
    let mixed_aabb = r#"\begin{proposition}\label{mixed_aabb_ord_guard}
Let $x$ be an rford set.
Suppose $x$ is rford.
Suppose $x$ is altord.
Suppose $x$ is altord.
Then $x = x$.
\end{proposition}
\begin{proof}[Proof by transfinite induction]
Follows.
\end{proof}"#;
    let err = check_snippet(&mut driver.clone(), &mut lex.clone(), mixed_aabb).unwrap_err();
    assert_eq!(
        err,
        CheckingError::AmbiguousInduction {
            kind: InductionKind::Transfinite,
            reason: AmbiguousInductionReason::MultipleGuardsOnBinder {
                binder: "x".into(),
                guards: vec![
                    HereditaryGuardCount {
                        name: "rford".into(),
                        count: 2,
                    },
                    HereditaryGuardCount {
                        name: "altord".into(),
                        count: 2,
                    },
                ],
            },
        }
    );

    // Case 5: hereditary guards on two distinct binders `x` and `y`.
    let multi_binders = r#"\begin{proposition}\label{multi_ord_binders}
Let $x$ be an rford set and $y$ be an rford set.
Then $x = x$.
\end{proposition}
\begin{proof}[Proof by transfinite induction]
Follows.
\end{proof}"#;
    let err = check_snippet(&mut driver.clone(), &mut lex.clone(), multi_binders).unwrap_err();
    assert_eq!(
        err,
        CheckingError::AmbiguousInduction {
            kind: InductionKind::Transfinite,
            reason: AmbiguousInductionReason::MultipleBinders(vec!["x".into(), "y".into()]),
        }
    );
}

#[test]
fn render_enforces_byte_budget_for_overlong_structure_field_and_large_records() {
    let (mut driver, mut lex) = boot_driver_with_prelude();
    let long_field = "f".repeat(4096);
    let struct_src = format!(
        r#"\begin{{struct}}\label{{long_struct}}
A long struct $M$ is a onesorted structure equipped with
\begin{{enumerate}}
  \item $\myop$;
  \item $\{long_field}$;
\end{{enumerate}}
such that
\begin{{enumerate}}
  \item\label{{long_struct_refl}} $M = M$.
\end{{enumerate}}
\end{{struct}}"#
    );
    check_snippet(&mut driver, &mut lex, &struct_src).unwrap();
    let goal_src = format!(
        r#"\begin{{proposition}}\label{{long_field_goal}}
Let $M$ be a long struct and $b$ be a set.
Then $\myop[(long struct based on M with \{long_field} = b)] = b$.
\end{{proposition}}
\begin{{proof}}
Follows by \auto.
\end{{proof}}"#
    );

    // Default budget (768 bytes)
    let mut default_driver = driver.clone();
    let mut default_lex = lex.clone();
    check_snippet(&mut default_driver, &mut default_lex, &goal_src).unwrap();
    let d_default = default_driver.emitted_diagnostics()[0].as_ref().unwrap();
    let goal_default = d_default.goal.as_deref().unwrap();
    assert!(
        goal_default.len() <= 768,
        "default goal exceeded 768 bytes: {}",
        goal_default.len()
    );
    assert!(
        d_default.truncated,
        "expected truncated=true: {d_default:?}"
    );
    assert!(
        !goal_default.contains(&long_field),
        "raw 4096-byte field leaked into goal"
    );

    // Full budget (2048 bytes)
    driver.set_proof_diagnostic_full(true);
    check_snippet(&mut driver, &mut lex, &goal_src).unwrap();
    let d_full = driver.emitted_diagnostics()[0].as_ref().unwrap();
    let goal_full = d_full.goal.as_deref().unwrap();
    assert!(
        goal_full.len() <= 2048,
        "full goal exceeded 2048 bytes: {}",
        goal_full.len()
    );
    assert!(d_full.truncated, "expected truncated=true: {d_full:?}");
    assert!(
        !goal_full.contains(&long_field),
        "raw 4096-byte field leaked into full goal"
    );

    // Also test direct Renderer budget clipping on a term with many 180-byte globals
    // (each <= NAME_BYTES, combined > both 768 and 2048 bytes).
    let mut d = ModuleDriver::new();
    let long_name = "g".repeat(180);
    let gid = d.closure.register(long_name, CoreType::Set, None);
    let mut big = CanonicalTerm::Global(gid);
    for _ in 0..20 {
        big = CanonicalTerm::app(big, CanonicalTerm::Global(gid));
    }
    let mut r_default = Renderer::new(&d, 0);
    let (out_default, _) = r_default.term(&big);
    assert!(out_default.len() <= 768, "len={}", out_default.len());
    assert!(r_default.truncated && out_default.ends_with('…'));

    d.set_proof_diagnostic_full(true);
    let mut r_full = Renderer::new(&d, 0);
    let (out_full, _) = r_full.term(&big);
    assert!(out_full.len() <= 2048, "len={}", out_full.len());
    assert!(r_full.truncated && out_full.ends_with('…'));
}

#[test]
fn solver_incomplete_populates_typed_detail_without_polluting_limits() {
    let (mut driver, mut lex) = boot_driver_with_prelude();
    driver.set_internal_solver_config(felix_solver::SolverConfig::default());
    let src = r#"\begin{proposition}\label{solver_disabled_diag}
Let $A, B$ be sets.
Then $A \in B$.
\end{proposition}
\begin{proof}
Follows by \auto.
\end{proof}"#;
    check_snippet(&mut driver, &mut lex, src).unwrap();
    let d = driver.emitted_diagnostics()[0].as_ref().unwrap();
    assert!(
        d.limits.is_empty(),
        "expected empty limits, got {:?}",
        d.limits
    );
    let solver = d.solver.expect("expected typed solver incomplete detail");
    assert_eq!(solver.reason, SolverIncompleteReason::Disabled);
    assert_eq!(solver.work_used, 0);
    assert_eq!(solver.clauses_generated, 0);
}

#[test]
fn duplicate_binder_reports_exact_duplicate_and_prior_binder_locations() {
    let (mut driver, mut lex) = boot_driver_with_prelude();
    let src = r#"\begin{proposition}\label{dup_binder_repro}
Let $A$ be a set.
Suppose $A=A$.
Then for all $A$ we have $A=A$.
\end{proposition}"#;
    let err = check_snippet(&mut driver.clone(), &mut lex.clone(), src).unwrap_err();
    assert!(
        matches!(
            err,
            CheckingError::Elaboration(ElaborationError::DuplicateParameter(_))
        ),
        "expected DuplicateParameter, got {err:?}"
    );
    // Run directly on `driver` so we inspect its captured ProofDiagnostic.
    let mut d_claim = driver.clone();
    let mut l_claim = lex.clone();
    check_snippet(&mut d_claim, &mut l_claim, src).unwrap_err();
    let diag = d_claim.last_proof_diagnostic().unwrap();
    let primary = diag
        .location
        .as_ref()
        .expect("primary duplicate binder loc");
    let prior = diag
        .prior_binder_location
        .as_ref()
        .expect("prior binder loc");
    assert_eq!((primary.line, primary.column), (4, 15), "{diag:?}");
    assert_eq!((prior.line, prior.column), (2, 6), "{diag:?}");

    // Also verify duplicate binder inside a proof block (`Fix $A$.`) points to
    // the `Fix` binder and records the claim header `Let $A$` as prior location.
    let proof_src = r#"\begin{proposition}\label{dup_binder_in_proof}
Let $A$ be a set.
Suppose $A=A$.
Then for all $x$ we have $x=x$.
\end{proposition}
\begin{proof}
Fix $A$.
Follows.
\end{proof}"#;
    let err = check_snippet(&mut driver, &mut lex, proof_src).unwrap_err();
    assert!(
        matches!(
            err,
            CheckingError::Elaboration(ElaborationError::DuplicateParameter(_))
        ),
        "expected DuplicateParameter in proof, got {err:?}"
    );
    let diag = driver.last_proof_diagnostic().unwrap();
    let primary = diag.location.as_ref().expect("primary proof binder loc");
    let prior = diag
        .prior_binder_location
        .as_ref()
        .expect("prior header binder loc");
    assert_eq!((primary.line, primary.column), (7, 6), "{diag:?}");
    assert_eq!((prior.line, prior.column), (2, 6), "{diag:?}");
}
