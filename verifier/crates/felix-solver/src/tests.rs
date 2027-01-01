mod audit;
mod generality;
#[cfg(feature = "guidance")]
mod guided;
mod scheduling;
use std::sync::Arc;

use felix_core::{
    check_scoped_canonical_core, checked_foundation, CanonicalTerm, CoreContext, CoreType,
    FoundationAxiomTag, FrozenCheckedCore, GlobalTyping, ScopedCheckedCore,
};
use felix_kernel::{replay_derivation, ProofContext};

use crate::{
    solve, IncompleteReason, PremiseSource, ProofReconstructor, SolveOutcome, SolverBudget,
    SolverConfig, SolverPremise, SolverProblem, SolverTaskMode, SolverTelemetry,
};

fn test_typing() -> GlobalTyping<u32> {
    // 1 = a : Set, 2 = b : Set, 3 = c : Set, 4 = P : Prop, 5 = Q : Prop
    GlobalTyping::from_lookup(|id| match *id {
        1..=3 => Some(CoreType::Set),
        4 | 5 => Some(CoreType::Prop),
        _ => None,
    })
}

fn check_closed(gt: &GlobalTyping<u32>, term: &CanonicalTerm<u32>) -> FrozenCheckedCore<u32> {
    check_scoped_canonical_core(gt, &CoreContext::empty(), term)
        .expect("closed term should check")
        .close()
        .expect("term should be closed")
}

fn check_scoped(ctx: &ProofContext<u32>, term: &CanonicalTerm<u32>) -> ScopedCheckedCore<u32> {
    ctx.scoped_term(term).expect("scoped term should check")
}

fn assert_replays(
    ctx: &ProofContext<u32>,
    imports: &[FrozenCheckedCore<u32>],
    goal: &ScopedCheckedCore<u32>,
    proof: &felix_kernel::BuiltProof<u32>,
) {
    let replayed = replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        imports,
        ctx.types(),
        ctx.hypotheses(),
        proof.derivation(),
    )
    .expect("kernel replay must accept solver proof");
    assert_eq!(replayed.term(), goal.term());
}

#[test]
fn disabled_config_returns_disabled() {
    let foundation = checked_foundation().expect("foundation");
    let gt = test_typing();
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(&ctx, &CanonicalTerm::Truth);
    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &[],
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    match solve(&problem, &SolverConfig::default()) {
        SolveOutcome::Incomplete {
            reason: IncompleteReason::Disabled,
            ..
        } => {}
        other => panic!("expected Disabled, got {other:?}"),
    }
}

#[test]
fn direct_proves_truth_and_replays() {
    let foundation = checked_foundation().expect("foundation");
    let gt = test_typing();
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(&ctx, &CanonicalTerm::Truth);
    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &[],
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved) = solve(&problem, &SolverConfig::enabled_default()) else {
        panic!("expected Truth to be proved");
    };
    assert_eq!(solved.engine, "direct");
    assert!(solved.used_premises.is_empty());
    assert_replays(&ctx, &[], &goal, &solved.proof);
}

#[test]
fn direct_proves_refl_and_symm_and_replays() {
    let foundation = checked_foundation().expect("foundation");
    let gt = test_typing();
    let eq_ab = CanonicalTerm::Eq(
        CoreType::Set,
        Arc::new(CanonicalTerm::Global(1)),
        Arc::new(CanonicalTerm::Global(2)),
    );
    let eq_ba = CanonicalTerm::Eq(
        CoreType::Set,
        Arc::new(CanonicalTerm::Global(2)),
        Arc::new(CanonicalTerm::Global(1)),
    );
    let eq_aa = CanonicalTerm::Eq(
        CoreType::Set,
        Arc::new(CanonicalTerm::Global(1)),
        Arc::new(CanonicalTerm::Global(1)),
    );

    let root = ProofContext::root(foundation, gt);
    let h_ab = check_scoped(&root, &eq_ab);
    let ctx = root.extend_hypothesis(h_ab);

    // Reflexivity
    let goal_refl = check_scoped(&ctx, &eq_aa);
    let prob_refl = SolverProblem {
        ctx: &ctx,
        goal: &goal_refl,
        premises: &[],
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved_refl) = solve(&prob_refl, &SolverConfig::enabled_default())
    else {
        panic!("expected a = a to be proved");
    };
    assert_replays(&ctx, &[], &goal_refl, &solved_refl.proof);

    // Symmetry from hypothesis
    let goal_symm = check_scoped(&ctx, &eq_ba);
    let prob_symm = SolverProblem {
        ctx: &ctx,
        goal: &goal_symm,
        premises: &[],
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved_symm) = solve(&prob_symm, &SolverConfig::enabled_default())
    else {
        panic!("expected b = a from a = b to be proved");
    };
    assert_replays(&ctx, &[], &goal_symm, &solved_symm.proof);
}

#[test]
fn direct_proves_from_contradiction_and_replays() {
    let foundation = checked_foundation().expect("foundation");
    let gt = test_typing();
    let p = CanonicalTerm::Global(4);
    let not_p = CanonicalTerm::Not(Arc::new(p.clone()));
    let q = CanonicalTerm::Global(5);

    let root = ProofContext::root(foundation, gt);
    let h_p = check_scoped(&root, &p);
    let ctx1 = root.extend_hypothesis(h_p);
    let h_not_p = check_scoped(&ctx1, &not_p);
    let ctx = ctx1.extend_hypothesis(h_not_p);
    let goal = check_scoped(&ctx, &q);

    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &[],
        task_mode: SolverTaskMode::Contradiction,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved) = solve(&problem, &SolverConfig::enabled_default()) else {
        panic!("expected Q from P and ¬P");
    };
    assert_replays(&ctx, &[], &goal, &solved.proof);
}

#[test]
fn direct_proves_imported_premise_with_lazy_import_base_and_replays() {
    let foundation = checked_foundation().expect("foundation");
    let gt = test_typing();
    let p_fact = check_closed(&gt, &CanonicalTerm::Global(4));
    let q_fact = check_closed(&gt, &CanonicalTerm::Global(5));
    let unrelated = check_closed(&gt, &CanonicalTerm::Truth);

    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(&ctx, &CanonicalTerm::Global(5));
    let premises = [
        SolverPremise {
            name: "p",
            fact: &p_fact,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "q",
            fact: &q_fact,
            source: PremiseSource::Imported,
        },
    ];
    let mut auto_imports = vec![unrelated];
    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &premises,
        task_mode: SolverTaskMode::Theorem,
        import_base: auto_imports.len(),
    };
    let SolveOutcome::Proved(solved) = solve(&problem, &SolverConfig::enabled_default()) else {
        panic!("expected Q from premise[1]");
    };
    // Only premise[1] should be recorded, not premise[0].
    assert_eq!(solved.used_premises, vec![1]);
    for ix in solved.used_premises {
        auto_imports.push(premises[ix].fact.clone());
    }
    assert_eq!(auto_imports.len(), 2);
    assert_replays(&ctx, &auto_imports, &goal, &solved.proof);
}

#[test]
fn direct_proves_foundation_premise_without_import_slot_and_replays() {
    let foundation = checked_foundation().expect("foundation");
    let gt = test_typing();
    let tag = FoundationAxiomTag::SetExtensionality;
    let ax = foundation.axiom_frozen(tag).eliminate_void::<u32>();

    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(&ctx, ax.term());
    let premises = [SolverPremise {
        name: "aux_foundation_set_ext",
        fact: &ax,
        source: PremiseSource::Foundation(tag),
    }];
    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &premises,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved) = solve(&problem, &SolverConfig::enabled_default()) else {
        panic!("expected foundation axiom match");
    };
    assert!(solved.used_premises.is_empty());
    assert_replays(&ctx, &[], &goal, &solved.proof);
}

#[test]
fn reconstructor_prove_trans_replays_cleanly() {
    let foundation = checked_foundation().expect("foundation");
    let gt = test_typing();
    let eq_ab = CanonicalTerm::Eq(
        CoreType::Set,
        Arc::new(CanonicalTerm::Global(1)),
        Arc::new(CanonicalTerm::Global(2)),
    );
    let eq_bc = CanonicalTerm::Eq(
        CoreType::Set,
        Arc::new(CanonicalTerm::Global(2)),
        Arc::new(CanonicalTerm::Global(3)),
    );
    let eq_ac = CanonicalTerm::Eq(
        CoreType::Set,
        Arc::new(CanonicalTerm::Global(1)),
        Arc::new(CanonicalTerm::Global(3)),
    );

    let root = ProofContext::root(foundation, gt);
    let h_ab = check_scoped(&root, &eq_ab);
    let ctx1 = root.extend_hypothesis(h_ab);
    let h_bc = check_scoped(&ctx1, &eq_bc);
    let ctx = ctx1.extend_hypothesis(h_bc);
    let goal = check_scoped(&ctx, &eq_ac);

    let mut rec = ProofReconstructor::new(&ctx, &[], 0, 128);
    // Hypotheses are stored most-recent first: ix 0 = (b = c), ix 1 = (a = b).
    let pf_bc = rec.use_hypothesis(0).expect("bc");
    let pf_ab = rec.use_hypothesis(1).expect("ab");
    let pf_ac = rec.prove_trans(pf_ab, pf_bc).expect("transitivity");
    assert_replays(&ctx, &[], &goal, &pf_ac);
}

#[test]
fn budget_exhaustion_and_telemetry_merge() {
    let foundation = checked_foundation().expect("foundation");
    let gt = test_typing();
    let p_fact = check_closed(&gt, &CanonicalTerm::Global(4));
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(&ctx, &CanonicalTerm::Global(5));
    let mut cfg = SolverConfig::enabled_default();
    cfg.budget = SolverBudget {
        max_work: 0,
        max_clauses: 0,
        max_proof_nodes: 0,
    };
    let premises = [SolverPremise {
        name: "p",
        fact: &p_fact,
        source: PremiseSource::Imported,
    }];
    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &premises,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Incomplete { reason, stats } = solve(&problem, &cfg) else {
        panic!("expected Incomplete with zero work budget");
    };
    assert_eq!(reason, IncompleteReason::BudgetExhausted);

    let mut t1 = SolverTelemetry::default();
    t1.record_incomplete(reason, stats);
    let mut t2 = SolverTelemetry::default();
    t2.record_proved("direct", stats);
    t1.merge(&t2);
    assert_eq!(t1.calls, 2);
    assert_eq!(t1.proved, 1);
    assert!(t1.to_string().contains("calls=2 proved=1 (50.0%)"));
}

// ---------------------------------------------------------------------------
// Extended rich typing & tests for Phase 1 (congruence), Phase 2 (prop_inst),
// and Phase 3 (superposition). Every proved test is independently replayed
// through `felix_kernel::replay_derivation`.
// ---------------------------------------------------------------------------

fn rich_typing() -> GlobalTyping<u32> {
    // 1..=5: a, b, c, d, e : Set
    // 10..=12: P, Q, R_prop : Prop
    // 20..=22: f, g, inv : Set -> Set
    // 25: mul : Set -> Set -> Set
    // 30..=32: U, V, W : Set -> Prop
    // 35..=36: Mem, Sub : Set -> Set -> Prop
    let s = CoreType::Set;
    let p = CoreType::Prop;
    GlobalTyping::from_lookup(move |id| match *id {
        1..=5 => Some(s.clone()),
        10..=12 => Some(p.clone()),
        20..=22 => Some(CoreType::arrow(s.clone(), s.clone())),
        25 => Some(CoreType::arrow(
            s.clone(),
            CoreType::arrow(s.clone(), s.clone()),
        )),
        30..=32 => Some(CoreType::arrow(s.clone(), p.clone())),
        35..=36 => Some(CoreType::arrow(
            s.clone(),
            CoreType::arrow(s.clone(), p.clone()),
        )),
        _ => None,
    })
}

fn app1(f: u32, x: CanonicalTerm<u32>) -> CanonicalTerm<u32> {
    CanonicalTerm::App(Arc::new(CanonicalTerm::Global(f)), Arc::new(x))
}

fn app2(f: u32, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>) -> CanonicalTerm<u32> {
    CanonicalTerm::App(Arc::new(app1(f, x)), Arc::new(y))
}

fn eq_set(l: CanonicalTerm<u32>, r: CanonicalTerm<u32>) -> CanonicalTerm<u32> {
    CanonicalTerm::Eq(CoreType::Set, Arc::new(l), Arc::new(r))
}

fn only_engine_config(engine: &str) -> SolverConfig {
    SolverConfig {
        enabled: true,
        budget: SolverBudget::default(),
        tier2: crate::Tier2Config {
            enabled: false,
            ..crate::Tier2Config::default()
        },
        enable_direct: engine == "direct",
        enable_congruence: engine == "congruence",
        enable_prop_inst: engine == "prop_inst",
        enable_superposition: engine == "superposition",
    }
}

#[test]
fn congruence_proves_transitivity_and_nested_app_congruence() {
    let foundation = checked_foundation().expect("foundation");
    let gt = rich_typing();
    let a = CanonicalTerm::Global(1);
    let b = CanonicalTerm::Global(2);
    let c = CanonicalTerm::Global(3);

    // Hypotheses: a = b, f(f(b)) = c  |-  f(f(a)) = c
    let root = ProofContext::root(foundation, gt);
    let h1 = check_scoped(&root, &eq_set(a.clone(), b.clone()));
    let ctx1 = root.extend_hypothesis(h1);
    let h2 = check_scoped(&ctx1, &eq_set(app1(20, app1(20, b)), c.clone()));
    let ctx = ctx1.extend_hypothesis(h2);
    let goal = check_scoped(&ctx, &eq_set(app1(20, app1(20, a)), c));

    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &[],
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved) = solve(&problem, &only_engine_config("congruence")) else {
        panic!("congruence should prove f(f(a)) = c");
    };
    assert_eq!(solved.engine, "congruence");
    assert_replays(&ctx, &[], &goal, &solved.proof);
}

#[test]
fn congruence_proves_predicate_rewrite_and_disequality_contradiction() {
    let foundation = checked_foundation().expect("foundation");
    let gt = rich_typing();
    let a = CanonicalTerm::Global(1);
    let b = CanonicalTerm::Global(2);
    let c = CanonicalTerm::Global(3);

    // Predicate rewrite: a = b, b = c, U(a) |- U(c)
    let root = ProofContext::root(foundation.clone(), gt.clone());
    let ctx1 = root.extend_hypothesis(check_scoped(&root, &eq_set(a.clone(), b.clone())));
    let ctx2 = ctx1.extend_hypothesis(check_scoped(&ctx1, &eq_set(b.clone(), c.clone())));
    let ctx = ctx2.extend_hypothesis(check_scoped(&ctx2, &app1(30, a.clone())));
    let goal = check_scoped(&ctx, &app1(30, c.clone()));

    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &[],
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved) = solve(&problem, &only_engine_config("congruence")) else {
        panic!("congruence should prove U(c)");
    };
    assert_replays(&ctx, &[], &goal, &solved.proof);

    // Negated equality goal: f(a) ≠ f(b) |- a ≠ b
    let root2 = ProofContext::root(foundation, gt);
    let h_neq = check_scoped(
        &root2,
        &CanonicalTerm::Not(Arc::new(eq_set(app1(20, a.clone()), app1(20, b.clone())))),
    );
    let ctx_neq = root2.extend_hypothesis(h_neq);
    let goal_neq = check_scoped(&ctx_neq, &CanonicalTerm::Not(Arc::new(eq_set(a, b))));
    let prob2 = SolverProblem {
        ctx: &ctx_neq,
        goal: &goal_neq,
        premises: &[],
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved2) = solve(&prob2, &only_engine_config("congruence")) else {
        panic!("congruence should prove a ≠ b from f(a) ≠ f(b)");
    };
    assert_replays(&ctx_neq, &[], &goal_neq, &solved2.proof);
}

#[test]
fn prop_inst_proves_peirce_and_disjunctive_syllogism() {
    let foundation = checked_foundation().expect("foundation");
    let gt = rich_typing();
    let p = CanonicalTerm::Global(10);
    let q = CanonicalTerm::Global(11);
    let r = CanonicalTerm::Global(12);

    // Classical Peirce's law: ((P -> Q) -> P) -> P
    let ctx = ProofContext::root(foundation.clone(), gt.clone());
    let peirce = CanonicalTerm::Imp(
        Arc::new(CanonicalTerm::Imp(
            Arc::new(CanonicalTerm::Imp(Arc::new(p.clone()), Arc::new(q.clone()))),
            Arc::new(p.clone()),
        )),
        Arc::new(p.clone()),
    );
    let goal = check_scoped(&ctx, &peirce);
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &[],
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved) = solve(&prob, &only_engine_config("prop_inst")) else {
        panic!("prop_inst should prove Peirce's law");
    };
    assert_replays(&ctx, &[], &goal, &solved.proof);

    // Modus tollens + disjunctive syllogism: P ∨ Q, P -> R, ¬R |- Q
    let root = ProofContext::root(foundation, gt);
    let c1 = root.extend_hypothesis(check_scoped(
        &root,
        &CanonicalTerm::Or(Arc::new(p.clone()), Arc::new(q.clone())),
    ));
    let c2 = c1.extend_hypothesis(check_scoped(
        &c1,
        &CanonicalTerm::Imp(Arc::new(p), Arc::new(r.clone())),
    ));
    let c3 = c2.extend_hypothesis(check_scoped(&c2, &CanonicalTerm::Not(Arc::new(r))));
    let goal2 = check_scoped(&c3, &q);
    let prob2 = SolverProblem {
        ctx: &c3,
        goal: &goal2,
        premises: &[],
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved2) = solve(&prob2, &only_engine_config("prop_inst")) else {
        panic!("prop_inst should prove Q via MT + DS");
    };
    assert_replays(&c3, &[], &goal2, &solved2.proof);
}

#[test]
fn prop_inst_proves_quantifier_instantiation_and_exists() {
    let foundation = checked_foundation().expect("foundation");
    let gt = rich_typing();

    // Premise: ∀x:Set. U(x) -> V(x)
    let all_u_to_v = CanonicalTerm::Forall(
        CoreType::Set,
        Arc::new(CanonicalTerm::Imp(
            Arc::new(app1(30, CanonicalTerm::Bound(0))),
            Arc::new(app1(31, CanonicalTerm::Bound(0))),
        )),
    );
    let prem_fact = check_closed(&gt, &all_u_to_v);
    let premises = [SolverPremise {
        name: "u_imp_v",
        fact: &prem_fact,
        source: PremiseSource::Imported,
    }];

    // Hypothesis: ∃x:Set. U(x)  |-  ∃x:Set. V(x)
    let root = ProofContext::root(foundation, gt);
    let ex_u = CanonicalTerm::Exists(CoreType::Set, Arc::new(app1(30, CanonicalTerm::Bound(0))));
    let ex_v = CanonicalTerm::Exists(CoreType::Set, Arc::new(app1(31, CanonicalTerm::Bound(0))));
    let ctx = root.extend_hypothesis(check_scoped(&root, &ex_u));
    let goal = check_scoped(&ctx, &ex_v);

    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &premises,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved) = solve(&prob, &only_engine_config("prop_inst")) else {
        panic!("prop_inst should prove ∃x. V(x)");
    };
    assert_eq!(solved.used_premises, vec![0]);
    assert_replays(&ctx, &[prem_fact], &goal, &solved.proof);
}

#[test]
fn superposition_proves_resolution_and_non_horn_factoring() {
    let foundation = checked_foundation().expect("foundation");
    let gt = rich_typing();
    let a = CanonicalTerm::Global(1);

    // ∀x. U(x) ∨ V(x), ∀x. U(x) -> W(x), ∀x. V(x) -> W(x) |- W(a)
    let f1 = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            CoreType::Set,
            Arc::new(CanonicalTerm::Or(
                Arc::new(app1(30, CanonicalTerm::Bound(0))),
                Arc::new(app1(31, CanonicalTerm::Bound(0))),
            )),
        ),
    );
    let f2 = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            CoreType::Set,
            Arc::new(CanonicalTerm::Imp(
                Arc::new(app1(30, CanonicalTerm::Bound(0))),
                Arc::new(app1(32, CanonicalTerm::Bound(0))),
            )),
        ),
    );
    let f3 = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            CoreType::Set,
            Arc::new(CanonicalTerm::Imp(
                Arc::new(app1(31, CanonicalTerm::Bound(0))),
                Arc::new(app1(32, CanonicalTerm::Bound(0))),
            )),
        ),
    );
    let unused = check_closed(&gt, &CanonicalTerm::Global(10));
    let premises = [
        SolverPremise {
            name: "unused",
            fact: &unused,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "u_or_v",
            fact: &f1,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "u_to_w",
            fact: &f2,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "v_to_w",
            fact: &f3,
            source: PremiseSource::Imported,
        },
    ];

    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(&ctx, &app1(32, a));
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &premises,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved) = solve(&prob, &only_engine_config("superposition")) else {
        panic!("superposition should prove W(a) via resolution + factoring");
    };
    assert_eq!(solved.engine, "superposition");
    // Unused premise[0] must NOT be imported!
    assert!(!solved.used_premises.contains(&0));
    let imports: Vec<FrozenCheckedCore<u32>> = solved
        .used_premises
        .iter()
        .map(|&ix| premises[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);
}

#[test]
fn superposition_proves_group_right_identity_via_equational_superposition() {
    let foundation = checked_foundation().expect("foundation");
    let gt = rich_typing();
    let a = CanonicalTerm::Global(1);
    let e = CanonicalTerm::Global(5);

    // Classic group-theory superposition benchmark (cannot be proved by CC or shallow inst!):
    //   1. ∀x. mul(e, x) = x
    //   2. ∀x. mul(inv(x), x) = e
    //   3. ∀x y z. mul(mul(x, y), z) = mul(x, mul(y, z))
    // Goal: mul(a, inv(a)) = e  (right inverse from left axioms!)
    let left_id = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            CoreType::Set,
            Arc::new(eq_set(
                app2(25, e.clone(), CanonicalTerm::Bound(0)),
                CanonicalTerm::Bound(0),
            )),
        ),
    );
    let left_inv = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            CoreType::Set,
            Arc::new(eq_set(
                app2(
                    25,
                    app1(22, CanonicalTerm::Bound(0)),
                    CanonicalTerm::Bound(0),
                ),
                e.clone(),
            )),
        ),
    );
    let assoc = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            CoreType::Set,
            Arc::new(CanonicalTerm::Forall(
                CoreType::Set,
                Arc::new(CanonicalTerm::Forall(
                    CoreType::Set,
                    Arc::new(eq_set(
                        app2(
                            25,
                            app2(25, CanonicalTerm::Bound(2), CanonicalTerm::Bound(1)),
                            CanonicalTerm::Bound(0),
                        ),
                        app2(
                            25,
                            CanonicalTerm::Bound(2),
                            app2(25, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                        ),
                    )),
                )),
            )),
        ),
    );
    let premises = [
        SolverPremise {
            name: "left_id",
            fact: &left_id,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "left_inv",
            fact: &left_inv,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "assoc",
            fact: &assoc,
            source: PremiseSource::Imported,
        },
    ];

    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(&ctx, &eq_set(app2(25, a.clone(), app1(22, a)), e));
    let mut cfg = only_engine_config("superposition");
    cfg.budget.max_work = 65_536;
    cfg.budget.max_clauses = 4_096;

    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &premises,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved) = solve(&prob, &cfg) else {
        panic!("superposition should prove group right-inverse mul(a, inv(a)) = e");
    };
    assert_eq!(solved.engine, "superposition");
    let imports: Vec<FrozenCheckedCore<u32>> = solved
        .used_premises
        .iter()
        .map(|&ix| premises[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);
}

#[test]
fn superposition_proves_conditional_paramodulation_and_inner_forall() {
    let foundation = checked_foundation().expect("foundation");
    let gt = rich_typing();
    let a = CanonicalTerm::Global(1);
    let b = CanonicalTerm::Global(2);
    let c = CanonicalTerm::Global(3);

    // 1. Conditional equality + paramodulation into predicate:
    //    ∀x. U(x) -> f(x) = g(x), U(a), V(f(a)) |- V(g(a))
    let cond_eq = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            CoreType::Set,
            Arc::new(CanonicalTerm::Imp(
                Arc::new(app1(30, CanonicalTerm::Bound(0))),
                Arc::new(eq_set(
                    app1(20, CanonicalTerm::Bound(0)),
                    app1(21, CanonicalTerm::Bound(0)),
                )),
            )),
        ),
    );
    let root = ProofContext::root(foundation.clone(), gt.clone());
    let ctx1 = root.extend_hypothesis(check_scoped(&root, &app1(30, a.clone())));
    let ctx = ctx1.extend_hypothesis(check_scoped(&ctx1, &app1(31, app1(20, a.clone()))));
    let goal = check_scoped(&ctx, &app1(31, app1(21, a.clone())));
    let premises = [SolverPremise {
        name: "cond_eq",
        fact: &cond_eq,
        source: PremiseSource::Imported,
    }];
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &premises,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved) = solve(&prob, &only_engine_config("superposition")) else {
        panic!("superposition should prove V(g(a)) via conditional paramodulation");
    };
    assert_replays(&ctx, &[cond_eq], &goal, &solved.proof);

    // 2. Inner positive `Forall` inside implication (subset-style definition):
    //    ∀x y. Sub(x, y) -> (∀z. Mem(z, x) -> Mem(z, y)), Sub(a, b), Mem(c, a) |- Mem(c, b)
    let sub_def = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            CoreType::Set,
            Arc::new(CanonicalTerm::Forall(
                CoreType::Set,
                Arc::new(CanonicalTerm::Imp(
                    Arc::new(app2(36, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0))),
                    Arc::new(CanonicalTerm::Forall(
                        CoreType::Set,
                        Arc::new(CanonicalTerm::Imp(
                            Arc::new(app2(35, CanonicalTerm::Bound(0), CanonicalTerm::Bound(2))),
                            Arc::new(app2(35, CanonicalTerm::Bound(0), CanonicalTerm::Bound(1))),
                        )),
                    )),
                )),
            )),
        ),
    );
    let root2 = ProofContext::root(foundation, gt);
    let s1 = root2.extend_hypothesis(check_scoped(&root2, &app2(36, a.clone(), b.clone())));
    let s2 = s1.extend_hypothesis(check_scoped(&s1, &app2(35, c.clone(), a)));
    let goal2 = check_scoped(&s2, &app2(35, c, b));
    let prems2 = [SolverPremise {
        name: "sub_def",
        fact: &sub_def,
        source: PremiseSource::Imported,
    }];
    let prob2 = SolverProblem {
        ctx: &s2,
        goal: &goal2,
        premises: &prems2,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved2) = solve(&prob2, &only_engine_config("superposition")) else {
        panic!("superposition should prove Mem(c, b) with inner Forall");
    };
    assert_replays(&s2, &[sub_def], &goal2, &solved2.proof);
}

#[test]
fn superposition_proves_equality_factoring() {
    let foundation = checked_foundation().expect("foundation");
    let gt = rich_typing();
    let a = CanonicalTerm::Global(1);
    let b = CanonicalTerm::Global(2);
    let c = CanonicalTerm::Global(3);
    let d = CanonicalTerm::Global(4);

    // (a = b ∨ a = c), b = d, c = d |- a = d
    let root = ProofContext::root(foundation, gt);
    let h1 = check_scoped(
        &root,
        &CanonicalTerm::Or(
            Arc::new(eq_set(a.clone(), b.clone())),
            Arc::new(eq_set(a.clone(), c.clone())),
        ),
    );
    let ctx1 = root.extend_hypothesis(h1);
    let ctx2 = ctx1.extend_hypothesis(check_scoped(&ctx1, &eq_set(b, d.clone())));
    let ctx = ctx2.extend_hypothesis(check_scoped(&ctx2, &eq_set(c, d.clone())));
    let goal = check_scoped(&ctx, &eq_set(a, d));

    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &[],
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved) = solve(&prob, &only_engine_config("superposition")) else {
        panic!("superposition should prove a = d from (a = b ∨ a = c), b = d, c = d");
    };
    assert_replays(&ctx, &[], &goal, &solved.proof);
}

fn ho_typing() -> GlobalTyping<u32> {
    // 1..=5: a, b, c, d, e : Set
    // 10..=12: P, Q, R : Prop
    // 25: app : Set -> Set -> Set
    // 30..=32: U, V, W : Set -> Prop
    // 35: Mem : Set -> Set -> Prop
    // 40: p_ho : Prop -> Prop
    // 41: q_ho : Prop -> Prop
    // 42: f_ho : Set -> Set -> Set
    // 100..=199: noise_k : Set -> Set (for HO SInE distractor tests)
    // 200..=299: noise_def_k : Set -> Set
    let s = CoreType::Set;
    let p = CoreType::Prop;
    GlobalTyping::from_lookup(move |id| match *id {
        1..=5 => Some(s.clone()),
        10..=12 => Some(p.clone()),
        25 | 42 => Some(CoreType::arrow(
            s.clone(),
            CoreType::arrow(s.clone(), s.clone()),
        )),
        30..=32 => Some(CoreType::arrow(s.clone(), p.clone())),
        35 => Some(CoreType::arrow(
            s.clone(),
            CoreType::arrow(s.clone(), p.clone()),
        )),
        40 | 41 => Some(CoreType::arrow(p.clone(), p.clone())),
        100..=299 => Some(CoreType::arrow(s.clone(), s.clone())),
        _ => None,
    })
}

#[test]
fn congruence_ground_rewriter_proves_bw_combinator_fixpt() {
    let foundation = checked_foundation().expect("foundation");
    let gt = rich_typing();
    // Use globals: 1=b, 2=w, 3=f : Set, 25=app : Set -> Set -> Set.
    let b = CanonicalTerm::Global(1);
    let w = CanonicalTerm::Global(2);
    let f = CanonicalTerm::Global(3);
    let ap = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| app2(25, x, y);

    // ∀X Y Z. app(app(app(b, X), Y), Z) = app(X, app(Y, Z))
    let b_def = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            CoreType::Set,
            Arc::new(CanonicalTerm::Forall(
                CoreType::Set,
                Arc::new(CanonicalTerm::Forall(
                    CoreType::Set,
                    Arc::new(eq_set(
                        ap(
                            ap(
                                ap(b.clone(), CanonicalTerm::Bound(2)),
                                CanonicalTerm::Bound(1),
                            ),
                            CanonicalTerm::Bound(0),
                        ),
                        ap(
                            CanonicalTerm::Bound(2),
                            ap(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                        ),
                    )),
                )),
            )),
        ),
    );
    // ∀X Y. app(app(w, X), Y) = app(app(X, Y), Y)
    let w_def = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            CoreType::Set,
            Arc::new(CanonicalTerm::Forall(
                CoreType::Set,
                Arc::new(eq_set(
                    ap(
                        ap(w.clone(), CanonicalTerm::Bound(1)),
                        CanonicalTerm::Bound(0),
                    ),
                    ap(
                        ap(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                        CanonicalTerm::Bound(0),
                    ),
                )),
            )),
        ),
    );
    let premises = [
        SolverPremise {
            name: "b_def",
            fact: &b_def,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "w_def",
            fact: &w_def,
            source: PremiseSource::Imported,
        },
    ];
    let lhs = ap(
        ap(
            ap(b.clone(), ap(w.clone(), w.clone())),
            ap(ap(b.clone(), w), ap(ap(b.clone(), b.clone()), b)),
        ),
        f.clone(),
    );
    let rhs = ap(f, lhs.clone());

    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(&ctx, &eq_set(lhs, rhs));
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &premises,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved) = solve(&prob, &only_engine_config("congruence")) else {
        panic!("congruence ground rewriter should prove B/W Statman fixed point");
    };
    assert_eq!(solved.engine, "congruence");
    let imports: Vec<FrozenCheckedCore<u32>> = solved
        .used_premises
        .iter()
        .map(|&ix| premises[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);
}

#[test]
fn goal_split_splits_relevant_ground_or_premise_and_replays() {
    let foundation = checked_foundation().expect("foundation");
    let gt = rich_typing();
    let a = CanonicalTerm::Global(1);

    // Premise 0: U(a) ∨ V(a)
    // Premise 1: ∀x. U(x) -> W(x)
    // Premise 2: ∀x. V(x) -> W(x)
    // Goal: W(a)
    let p_or = check_closed(
        &gt,
        &CanonicalTerm::Or(Arc::new(app1(30, a.clone())), Arc::new(app1(31, a.clone()))),
    );
    let p_u_w = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            CoreType::Set,
            Arc::new(CanonicalTerm::Imp(
                Arc::new(app1(30, CanonicalTerm::Bound(0))),
                Arc::new(app1(32, CanonicalTerm::Bound(0))),
            )),
        ),
    );
    let p_v_w = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            CoreType::Set,
            Arc::new(CanonicalTerm::Imp(
                Arc::new(app1(31, CanonicalTerm::Bound(0))),
                Arc::new(app1(32, CanonicalTerm::Bound(0))),
            )),
        ),
    );
    let premises = [
        SolverPremise {
            name: "u_or_v",
            fact: &p_or,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "u_to_w",
            fact: &p_u_w,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "v_to_w",
            fact: &p_v_w,
            source: PremiseSource::Imported,
        },
    ];
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(&ctx, &app1(32, a));
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &premises,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved) = solve(&prob, &only_engine_config("superposition")) else {
        panic!("goal_split should split relevant ground Or premise and prove W(a)");
    };
    assert_eq!(solved.engine, "goal_split");
    let imports: Vec<FrozenCheckedCore<u32>> = solved
        .used_premises
        .iter()
        .map(|&ix| premises[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);
}

#[test]
fn superposition_horn_guard_closure_and_curried_sequent_replay() {
    let foundation = checked_foundation().expect("foundation");
    let gt = rich_typing();
    let a = CanonicalTerm::Global(1);
    let b = CanonicalTerm::Global(2);

    // Guarded closure + guarded commutativity:
    //   ∀x y. U(x) -> U(y) -> U(mul(x, y))
    //   ∀x y. U(x) -> U(y) -> mul(x, y) = mul(y, x)
    //   U(a), U(b)  |-  mul(mul(a, b), a) = mul(a, mul(b, a))
    let u_mul = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            CoreType::Set,
            Arc::new(CanonicalTerm::Forall(
                CoreType::Set,
                Arc::new(CanonicalTerm::Imp(
                    Arc::new(app1(30, CanonicalTerm::Bound(1))),
                    Arc::new(CanonicalTerm::Imp(
                        Arc::new(app1(30, CanonicalTerm::Bound(0))),
                        Arc::new(app1(
                            30,
                            app2(25, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                        )),
                    )),
                )),
            )),
        ),
    );
    let comm_guarded = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            CoreType::Set,
            Arc::new(CanonicalTerm::Forall(
                CoreType::Set,
                Arc::new(CanonicalTerm::Imp(
                    Arc::new(app1(30, CanonicalTerm::Bound(1))),
                    Arc::new(CanonicalTerm::Imp(
                        Arc::new(app1(30, CanonicalTerm::Bound(0))),
                        Arc::new(eq_set(
                            app2(25, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                            app2(25, CanonicalTerm::Bound(0), CanonicalTerm::Bound(1)),
                        )),
                    )),
                )),
            )),
        ),
    );
    let u_a = check_closed(&gt, &app1(30, a.clone()));
    let u_b = check_closed(&gt, &app1(30, b.clone()));
    let premises = [
        SolverPremise {
            name: "u_mul",
            fact: &u_mul,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "comm_guarded",
            fact: &comm_guarded,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "u_a",
            fact: &u_a,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "u_b",
            fact: &u_b,
            source: PremiseSource::Imported,
        },
    ];
    let ctx = ProofContext::root(foundation, gt);
    let lhs = app2(25, app2(25, a.clone(), b.clone()), a.clone());
    let rhs = app2(25, a.clone(), app2(25, b, a));
    let goal = check_scoped(&ctx, &eq_set(lhs, rhs));
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &premises,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved) = solve(&prob, &only_engine_config("superposition")) else {
        panic!("superposition with Horn guard closure should prove guarded commutativity chain");
    };
    let imports: Vec<FrozenCheckedCore<u32>> = solved
        .used_premises
        .iter()
        .map(|&ix| premises[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);
}

#[test]
fn superposition_handles_wide_disjunction_without_subsumption_panic() {
    let foundation = checked_foundation().expect("foundation");
    let gt = rich_typing();
    let a = CanonicalTerm::Global(1);
    let b = CanonicalTerm::Global(2);

    // Build a >16-literal disjunction `U(f^0(a)) ∨ U(f^1(a)) ∨ ... ∨ U(f^18(a))`
    // together with `∀x. U(x) -> V(b)` to exercise `subsumes_lits` on >16-lit clauses
    // (regression test for the lazy `.then(|| ...)` fix in `calculus.rs`!).
    let mut terms = Vec::new();
    let mut cur = a;
    for _ in 0..19 {
        terms.push(cur.clone());
        cur = app1(20, cur);
    }
    let mut wide_disj = app1(30, terms[18].clone());
    for t in terms[..18].iter().rev() {
        wide_disj = CanonicalTerm::Or(Arc::new(app1(30, t.clone())), Arc::new(wide_disj));
    }
    let wide_fact = check_closed(&gt, &wide_disj);
    let u_to_vb = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            CoreType::Set,
            Arc::new(CanonicalTerm::Imp(
                Arc::new(app1(30, CanonicalTerm::Bound(0))),
                Arc::new(app1(31, b.clone())),
            )),
        ),
    );
    let premises = [
        SolverPremise {
            name: "wide_disj",
            fact: &wide_fact,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "u_to_vb",
            fact: &u_to_vb,
            source: PremiseSource::Imported,
        },
    ];
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(&ctx, &app1(31, b));
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &premises,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved) = solve(&prob, &only_engine_config("superposition")) else {
        panic!("wide >16-literal disjunction should prove cleanly without panicking");
    };
    let imports: Vec<FrozenCheckedCore<u32>> = solved
        .used_premises
        .iter()
        .map(|&ix| premises[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);
}

#[test]
fn ho_reduce_bool_comm_congruence_and_o_case_split_replays() {
    let foundation = checked_foundation().expect("foundation");
    let gt = ho_typing();
    let p_prop = CanonicalTerm::Global(10);
    let q_prop = CanonicalTerm::Global(11);

    // 1. Goal-Head Congruence on Prop arguments: `p_ho(P ∧ Q) =_Prop p_ho(Q ∧ P)`
    let ctx = ProofContext::root(foundation.clone(), gt.clone());
    let lhs = app1(
        40,
        CanonicalTerm::And(Arc::new(p_prop.clone()), Arc::new(q_prop.clone())),
    );
    let rhs = app1(40, CanonicalTerm::And(Arc::new(q_prop), Arc::new(p_prop)));
    let goal1 = check_scoped(
        &ctx,
        &CanonicalTerm::Eq(CoreType::Prop, Arc::new(lhs), Arc::new(rhs)),
    );
    let prob1 = SolverProblem {
        ctx: &ctx,
        goal: &goal1,
        premises: &[],
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved1) = solve(&prob1, &SolverConfig::enabled_default()) else {
        panic!("ho_reduce should prove p_ho(P ∧ Q) =_Prop p_ho(Q ∧ P)");
    };
    assert_eq!(solved1.engine, "ho_reduce");
    assert_replays(&ctx, &[], &goal1, &solved1.proof);

    // 2. Boolean `$o` quantification / case split:
    //    q_ho(⊤), q_ho(⊥) |- ∀x:Prop. q_ho(x)
    let h_top = check_closed(&gt, &app1(41, CanonicalTerm::Truth));
    let h_bot = check_closed(&gt, &app1(41, CanonicalTerm::Falsum));
    let prems2 = [
        SolverPremise {
            name: "q_top",
            fact: &h_top,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "q_bot",
            fact: &h_bot,
            source: PremiseSource::Imported,
        },
    ];
    let ctx2 = ProofContext::root(foundation, gt);
    let goal2 = check_scoped(
        &ctx2,
        &CanonicalTerm::Forall(CoreType::Prop, Arc::new(app1(41, CanonicalTerm::Bound(0)))),
    );
    let prob2 = SolverProblem {
        ctx: &ctx2,
        goal: &goal2,
        premises: &prems2,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved2) = solve(&prob2, &SolverConfig::enabled_default()) else {
        panic!("ho_reduce should prove ∀x:Prop. q_ho(x) from q_ho(⊤) and q_ho(⊥)");
    };
    let imports2: Vec<FrozenCheckedCore<u32>> = solved2
        .used_premises
        .iter()
        .map(|&ix| prems2[ix].fact.clone())
        .collect();
    assert_replays(&ctx2, &imports2, &goal2, &solved2.proof);
}

#[test]
fn ho_reduce_cantor_witness_and_ho_sine_with_distractors_replays() {
    let foundation = checked_foundation().expect("foundation");
    let gt = ho_typing();

    // 60 irrelevant HO lambda definitions `noise_def_k = λx:Set. noise_k(x)` as distractors
    // plus 1 connected axiom mentioning `Mem`, verifying HO-side SInE drops all 60 disconnected
    // noise defs and Tier-1 witness synthesis proves Cantor diagonalization:
    // `∃s:(Set->Prop). ∀x:Set. (s x =_Prop ¬Mem(x, x))`.
    let mut noise_facts: Vec<FrozenCheckedCore<u32>> = Vec::new();
    let set_to_set = CoreType::arrow(CoreType::Set, CoreType::Set);
    for k in 0u32..60 {
        let def_t = CanonicalTerm::Eq(
            set_to_set.clone(),
            Arc::new(CanonicalTerm::Global(200 + k)),
            Arc::new(CanonicalTerm::Lam(
                CoreType::Set,
                Arc::new(app1(100 + k, CanonicalTerm::Bound(0))),
            )),
        );
        noise_facts.push(check_closed(&gt, &def_t));
    }
    let connected_mem = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            CoreType::Set,
            Arc::new(CanonicalTerm::Eq(
                CoreType::Prop,
                Arc::new(app2(35, CanonicalTerm::Bound(0), CanonicalTerm::Bound(0))),
                Arc::new(app2(35, CanonicalTerm::Bound(0), CanonicalTerm::Bound(0))),
            )),
        ),
    );
    noise_facts.push(connected_mem);
    let premises: Vec<SolverPremise<'_, u32>> = noise_facts
        .iter()
        .map(|f| SolverPremise {
            name: "premise",
            fact: f,
            source: PremiseSource::Imported,
        })
        .collect();

    let ctx = ProofContext::root(foundation, gt);
    let set_to_prop = CoreType::arrow(CoreType::Set, CoreType::Prop);
    let cantor_goal = CanonicalTerm::Exists(
        set_to_prop,
        Arc::new(CanonicalTerm::Forall(
            CoreType::Set,
            Arc::new(CanonicalTerm::Eq(
                CoreType::Prop,
                Arc::new(CanonicalTerm::App(
                    Arc::new(CanonicalTerm::Bound(1)),
                    Arc::new(CanonicalTerm::Bound(0)),
                )),
                Arc::new(CanonicalTerm::Not(Arc::new(app2(
                    35,
                    CanonicalTerm::Bound(0),
                    CanonicalTerm::Bound(0),
                )))),
            )),
        )),
    );
    let goal = check_scoped(&ctx, &cantor_goal);
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &premises,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved) = solve(&prob, &SolverConfig::enabled_default()) else {
        panic!("ho_reduce should prove Cantor diagonal witness despite 60 HO noise definitions");
    };
    assert_eq!(solved.engine, "ho_reduce");
    assert!(
        solved.used_premises.is_empty(),
        "HO SInE must drop all 60 disconnected noise definitions, got {:?}",
        solved.used_premises
    );
    assert_replays(&ctx, &[], &goal, &solved.proof);
}

#[test]
fn soundness_csat_fof_and_th0_never_proved() {
    let foundation = checked_foundation().expect("foundation");
    let gt = ho_typing();
    let a = CanonicalTerm::Global(1);
    let b = CanonicalTerm::Global(2);

    // 1. FOF countersatisfiable: `U(a) |- U(b)` must NOT be proved!
    let root = ProofContext::root(foundation.clone(), gt.clone());
    let ctx1 = root.extend_hypothesis(check_scoped(&root, &app1(30, a)));
    let goal1 = check_scoped(&ctx1, &app1(30, b));
    let prob1 = SolverProblem {
        ctx: &ctx1,
        goal: &goal1,
        premises: &[],
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert!(
        matches!(
            solve(&prob1, &SolverConfig::enabled_default()),
            SolveOutcome::Incomplete { .. }
        ),
        "FOF countersatisfiable goal must never be proved"
    );

    // 2. TH0 countersatisfiable: `q_ho(⊤) |- ∀x:Prop. q_ho(x)` (missing `q_ho(⊥)`) must NOT be proved!
    let ctx2 = ProofContext::root(foundation, gt);
    let h_top = check_closed(&ho_typing(), &app1(41, CanonicalTerm::Truth));
    let prems2 = [SolverPremise {
        name: "q_top_only",
        fact: &h_top,
        source: PremiseSource::Imported,
    }];
    let goal2 = check_scoped(
        &ctx2,
        &CanonicalTerm::Forall(CoreType::Prop, Arc::new(app1(41, CanonicalTerm::Bound(0)))),
    );
    let prob2 = SolverProblem {
        ctx: &ctx2,
        goal: &goal2,
        premises: &prems2,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert!(
        matches!(
            solve(&prob2, &SolverConfig::enabled_default()),
            SolveOutcome::Incomplete { .. }
        ),
        "TH0 countersatisfiable goal must never be proved"
    );
}

#[test]
fn avatar_cdcl_euf_proves_disjunctive_equality_and_replays() {
    let foundation = checked_foundation().expect("foundation");
    let gt = ho_typing();
    let a = CanonicalTerm::Global(1);
    let b = CanonicalTerm::Global(2);
    let c = CanonicalTerm::Global(3);
    let d = CanonicalTerm::Global(4);
    let eq = |x: &CanonicalTerm<u32>, y: &CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(x.clone()), Arc::new(y.clone()))
    };
    let or =
        |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| CanonicalTerm::Or(Arc::new(x), Arc::new(y));
    let fa = app1(100, a.clone());
    let fb = app1(100, b.clone());
    let fc = app1(100, c.clone());
    let fd = app1(100, d.clone());

    // Pure ground disjunctive EUF (requires CDCL + Congruence Closure conflict lemmas):
    // (a = b | a = c), (b = d | b = c), (c = d | f(c) = f(d)),
    // (f(a) != f(d) | a = c), f(a) != f(d)  |-  f(a) = f(d) (Wait: make goal `f(a) = f(d)`)
    let p1 = check_closed(&gt, &or(eq(&a, &b), eq(&a, &c)));
    let p2 = check_closed(&gt, &or(eq(&b, &d), eq(&b, &c)));
    let p3 = check_closed(&gt, &or(eq(&c, &d), eq(&fc, &fd)));
    let p4 = check_closed(&gt, &or(eq(&fa, &fb), eq(&a, &b)));
    let prems = [
        SolverPremise {
            name: "p1",
            fact: &p1,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "p2",
            fact: &p2,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "p3",
            fact: &p3,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "p4",
            fact: &p4,
            source: PremiseSource::Imported,
        },
    ];
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(&ctx, &eq(&fa, &fd));
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut cfg = SolverConfig::enabled_default();
    cfg.enable_direct = false;
    cfg.enable_congruence = false;
    cfg.enable_prop_inst = false;
    let SolveOutcome::Proved(solved) = solve(&prob, &cfg) else {
        panic!("CDCL + Ground EUF avatar should prove disjunctive equality goal");
    };
    assert_eq!(solved.engine, "superposition");
    let imports: Vec<FrozenCheckedCore<u32>> = solved
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);
}

#[test]
fn superposition_ac_ordered_demodulation_and_comm_lemma_replays() {
    let foundation = checked_foundation().expect("foundation");
    let gt = ho_typing();
    let a = CanonicalTerm::Global(1);
    let b = CanonicalTerm::Global(2);
    let c = CanonicalTerm::Global(3);
    let mul = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| app2(25, x, y);
    let eq = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(x), Arc::new(y))
    };

    // Commutativity: ∀x,y. mul(x, y) = mul(y, x)
    let comm = CanonicalTerm::Forall(
        CoreType::Set,
        Arc::new(CanonicalTerm::Forall(
            CoreType::Set,
            Arc::new(eq(
                mul(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                mul(CanonicalTerm::Bound(0), CanonicalTerm::Bound(1)),
            )),
        )),
    );
    // Associativity: ∀x,y,z. mul(mul(x, y), z) = mul(x, mul(y, z))
    let assoc = CanonicalTerm::Forall(
        CoreType::Set,
        Arc::new(CanonicalTerm::Forall(
            CoreType::Set,
            Arc::new(CanonicalTerm::Forall(
                CoreType::Set,
                Arc::new(eq(
                    mul(
                        mul(CanonicalTerm::Bound(2), CanonicalTerm::Bound(1)),
                        CanonicalTerm::Bound(0),
                    ),
                    mul(
                        CanonicalTerm::Bound(2),
                        mul(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                    ),
                )),
            )),
        )),
    );
    let p_comm = check_closed(&gt, &comm);
    let p_assoc = check_closed(&gt, &assoc);
    let prems = [
        SolverPremise {
            name: "comm",
            fact: &p_comm,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "assoc",
            fact: &p_assoc,
            source: PremiseSource::Imported,
        },
    ];
    let ctx = ProofContext::root(foundation, gt);
    // Goal: mul(a, mul(b, c)) = mul(c, mul(a, b))
    let goal = check_scoped(
        &ctx,
        &eq(mul(a.clone(), mul(b.clone(), c.clone())), mul(c, mul(a, b))),
    );
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved) = solve(&prob, &only_engine_config("superposition")) else {
        panic!("superposition with AC ordered demodulation should prove AC permutation");
    };
    let imports: Vec<FrozenCheckedCore<u32>> = solved
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);
}

#[test]
fn congruence_guarded_ground_rewriter_proves_algebra_eq_and_replays() {
    let foundation = checked_foundation().expect("foundation");
    let gt = ho_typing();
    let a = CanonicalTerm::Global(1);
    let e = CanonicalTerm::Global(5);
    let g = CanonicalTerm::Global(2);
    let mul = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| app2(25, x, y);
    let eq = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(x), Arc::new(y))
    };

    // Guarded right identity: ∀x. Mem(x, G) -> mul(x, e) = x
    let right_id = CanonicalTerm::Forall(
        CoreType::Set,
        Arc::new(CanonicalTerm::Imp(
            Arc::new(app2(35, CanonicalTerm::Bound(0), g.clone())),
            Arc::new(eq(
                mul(CanonicalTerm::Bound(0), e.clone()),
                CanonicalTerm::Bound(0),
            )),
        )),
    );
    // Closure guard: ∀x. ∀y. Mem(x, G) -> Mem(y, G) -> Mem(mul(x, y), G)
    let closure = CanonicalTerm::Forall(
        CoreType::Set,
        Arc::new(CanonicalTerm::Forall(
            CoreType::Set,
            Arc::new(CanonicalTerm::Imp(
                Arc::new(app2(35, CanonicalTerm::Bound(1), g.clone())),
                Arc::new(CanonicalTerm::Imp(
                    Arc::new(app2(35, CanonicalTerm::Bound(0), g.clone())),
                    Arc::new(app2(
                        35,
                        mul(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                        g.clone(),
                    )),
                )),
            )),
        )),
    );
    let p_id = check_closed(&gt, &right_id);
    let p_cl = check_closed(&gt, &closure);
    let p_a = check_closed(&gt, &app2(35, a.clone(), g.clone()));
    let p_e = check_closed(&gt, &app2(35, e.clone(), g));
    let prems = [
        SolverPremise {
            name: "right_id",
            fact: &p_id,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "closure",
            fact: &p_cl,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "mem_a",
            fact: &p_a,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "mem_e",
            fact: &p_e,
            source: PremiseSource::Imported,
        },
    ];
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(&ctx, &eq(mul(mul(a.clone(), e.clone()), e), a));
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved) = solve(&prob, &only_engine_config("congruence")) else {
        panic!("guarded ground rewriter should prove mul(mul(a, e), e) = a");
    };
    let imports: Vec<FrozenCheckedCore<u32>> = solved
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);
}

#[test]
fn superposition_positive_urr_proves_horn_chain_and_replays() {
    let foundation = checked_foundation().expect("foundation");
    let gt = ho_typing();
    let a = CanonicalTerm::Global(1);
    let f = |x: CanonicalTerm<u32>| app1(100, x);
    let u = |x: CanonicalTerm<u32>| app1(30, x);
    let step_ax = CanonicalTerm::Forall(
        CoreType::Set,
        Arc::new(CanonicalTerm::Imp(
            Arc::new(u(CanonicalTerm::Bound(0))),
            Arc::new(u(f(CanonicalTerm::Bound(0)))),
        )),
    );
    let p_base = check_closed(&gt, &u(a.clone()));
    let p_step = check_closed(&gt, &step_ax);
    let prems = [
        SolverPremise {
            name: "base",
            fact: &p_base,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "step",
            fact: &p_step,
            source: PremiseSource::Imported,
        },
    ];
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(&ctx, &u(f(f(f(f(a))))));
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved) = solve(&prob, &only_engine_config("superposition")) else {
        panic!("Positive URR pass should prove 4-step Horn chain");
    };
    let imports: Vec<FrozenCheckedCore<u32>> = solved
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);
}

#[test]
fn superposition_nonground_avatar_split_proves_disjunctive_fo_and_replays() {
    let foundation = checked_foundation().expect("foundation");
    let gt = ho_typing();
    let a = CanonicalTerm::Global(1);
    let b = CanonicalTerm::Global(2);
    // Variable-disjoint non-ground clause: ∀x,y. U(x) ∨ V(y), with ¬U(a) and ¬V(b) |- ⊥
    let disj = CanonicalTerm::Forall(
        CoreType::Set,
        Arc::new(CanonicalTerm::Forall(
            CoreType::Set,
            Arc::new(CanonicalTerm::Or(
                Arc::new(app1(30, CanonicalTerm::Bound(1))),
                Arc::new(app1(31, CanonicalTerm::Bound(0))),
            )),
        )),
    );
    let p_disj = check_closed(&gt, &disj);
    let p_nu = check_closed(&gt, &CanonicalTerm::Not(Arc::new(app1(30, a))));
    let p_nv = check_closed(&gt, &CanonicalTerm::Not(Arc::new(app1(31, b))));
    let prems = [
        SolverPremise {
            name: "disj",
            fact: &p_disj,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "not_ua",
            fact: &p_nu,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "not_vb",
            fact: &p_nv,
            source: PremiseSource::Imported,
        },
    ];
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(&ctx, &CanonicalTerm::Falsum);
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved) = solve(&prob, &only_engine_config("superposition")) else {
        panic!("superposition with non-ground splitting should refute (∀x,y. U(x) ∨ V(y)) ∧ ¬U(a) ∧ ¬V(b)");
    };
    let imports: Vec<FrozenCheckedCore<u32>> = solved
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);
}

#[test]
fn ho_reduce_arg_cong_and_neg_ext_replays() {
    let foundation = checked_foundation().expect("foundation");
    let gt = ho_typing();
    let set_to_set = CoreType::arrow(CoreType::Set, CoreType::Set);
    let f = CanonicalTerm::Global(100);
    let g = CanonicalTerm::Global(101);
    let a = CanonicalTerm::Global(1);

    // 1. HO-ArgCong: (f =_{Set->Set} g) |- f(a) =_Set g(a)
    let ctx1 = ProofContext::root(foundation.clone(), gt.clone());
    let h_eq = check_closed(
        &gt,
        &CanonicalTerm::Eq(set_to_set.clone(), Arc::new(f.clone()), Arc::new(g.clone())),
    );
    let prems1 = [SolverPremise {
        name: "fg_eq",
        fact: &h_eq,
        source: PremiseSource::Imported,
    }];
    let goal1 = check_scoped(
        &ctx1,
        &CanonicalTerm::Eq(
            CoreType::Set,
            Arc::new(app1(100, a.clone())),
            Arc::new(app1(101, a)),
        ),
    );
    let prob1 = SolverProblem {
        ctx: &ctx1,
        goal: &goal1,
        premises: &prems1,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved1) = solve(&prob1, &SolverConfig::enabled_default()) else {
        panic!("ho_reduce should prove f = g |- f(a) = g(a)");
    };
    let imports1: Vec<FrozenCheckedCore<u32>> = solved1
        .used_premises
        .iter()
        .map(|&ix| prems1[ix].fact.clone())
        .collect();
    assert_replays(&ctx1, &imports1, &goal1, &solved1.proof);

    // 2. Negative Extensionality: ¬(f =_{Set->Set} g) |- ∃x:Set. ¬(f(x) = g(x))
    let ctx2 = ProofContext::root(foundation, gt.clone());
    let h_neq = check_closed(
        &gt,
        &CanonicalTerm::Not(Arc::new(CanonicalTerm::Eq(
            set_to_set,
            Arc::new(f),
            Arc::new(g),
        ))),
    );
    let prems2 = [SolverPremise {
        name: "fg_neq",
        fact: &h_neq,
        source: PremiseSource::Imported,
    }];
    let goal2 = check_scoped(
        &ctx2,
        &CanonicalTerm::Exists(
            CoreType::Set,
            Arc::new(CanonicalTerm::Not(Arc::new(CanonicalTerm::Eq(
                CoreType::Set,
                Arc::new(app1(100, CanonicalTerm::Bound(0))),
                Arc::new(app1(101, CanonicalTerm::Bound(0))),
            )))),
        ),
    );
    let prob2 = SolverProblem {
        ctx: &ctx2,
        goal: &goal2,
        premises: &prems2,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved2) = solve(&prob2, &SolverConfig::enabled_default()) else {
        panic!("ho_reduce should prove ¬(f = g) |- ∃x. f(x) ≠ g(x)");
    };
    let imports2: Vec<FrozenCheckedCore<u32>> = solved2
        .used_premises
        .iter()
        .map(|&ix| prems2[ix].fact.clone())
        .collect();
    assert_replays(&ctx2, &imports2, &goal2, &solved2.proof);
}

#[test]
fn superposition_mizar_der_def_inlining_and_replays() {
    let foundation = checked_foundation().expect("foundation");
    let gt = ho_typing();
    let a = CanonicalTerm::Global(1);
    let b = CanonicalTerm::Global(2);
    // Mizar-style functional definition:
    // ∀x:Set. ∀c:Set. (c = f(x)) <=> (∀y:Set. Mem(y, c) <=> (Mem(y, x) ∧ U(y)))
    let def_f = CanonicalTerm::Forall(
        CoreType::Set,
        Arc::new(CanonicalTerm::Forall(
            CoreType::Set,
            Arc::new(CanonicalTerm::Eq(
                CoreType::Prop,
                Arc::new(CanonicalTerm::Eq(
                    CoreType::Set,
                    Arc::new(CanonicalTerm::Bound(0)),
                    Arc::new(app1(100, CanonicalTerm::Bound(1))),
                )),
                Arc::new(CanonicalTerm::Forall(
                    CoreType::Set,
                    Arc::new(CanonicalTerm::Eq(
                        CoreType::Prop,
                        Arc::new(app2(35, CanonicalTerm::Bound(0), CanonicalTerm::Bound(1))),
                        Arc::new(CanonicalTerm::And(
                            Arc::new(app2(35, CanonicalTerm::Bound(0), CanonicalTerm::Bound(2))),
                            Arc::new(app1(30, CanonicalTerm::Bound(0))),
                        )),
                    )),
                )),
            )),
        )),
    );
    let p_def = check_closed(&gt, &def_f);
    let p_mem = check_closed(&gt, &app2(35, b.clone(), a.clone()));
    let p_u = check_closed(&gt, &app1(30, b.clone()));
    let prems = [
        SolverPremise {
            name: "def_f",
            fact: &p_def,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "mem_ba",
            fact: &p_mem,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "u_b",
            fact: &p_u,
            source: PremiseSource::Imported,
        },
    ];
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(&ctx, &app2(35, b, app1(100, a)));
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved) = solve(&prob, &only_engine_config("superposition")) else {
        panic!("superposition with Mizar DER def inlining should prove Mem(b, f(a))");
    };
    let imports: Vec<FrozenCheckedCore<u32>> = solved
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);
}

#[test]
fn superposition_guarded_ac_group_normalizer_and_replays() {
    let foundation = checked_foundation().expect("foundation");
    let gt = ho_typing();
    let a = CanonicalTerm::Global(1);
    let b = CanonicalTerm::Global(2);
    let c = CanonicalTerm::Global(3);
    let e = CanonicalTerm::Global(5);
    let add = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| app2(25, x, y);
    let inv = |x: CanonicalTerm<u32>| app1(100, x);
    let g_pred = |x: CanonicalTerm<u32>| app1(30, x);
    let eq = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(x), Arc::new(y))
    };

    let closure = CanonicalTerm::Forall(
        CoreType::Set,
        Arc::new(CanonicalTerm::Forall(
            CoreType::Set,
            Arc::new(CanonicalTerm::Imp(
                Arc::new(g_pred(CanonicalTerm::Bound(1))),
                Arc::new(CanonicalTerm::Imp(
                    Arc::new(g_pred(CanonicalTerm::Bound(0))),
                    Arc::new(g_pred(add(
                        CanonicalTerm::Bound(1),
                        CanonicalTerm::Bound(0),
                    ))),
                )),
            )),
        )),
    );
    let inv_cl = CanonicalTerm::Forall(
        CoreType::Set,
        Arc::new(CanonicalTerm::Imp(
            Arc::new(g_pred(CanonicalTerm::Bound(0))),
            Arc::new(g_pred(inv(CanonicalTerm::Bound(0)))),
        )),
    );
    let comm = CanonicalTerm::Forall(
        CoreType::Set,
        Arc::new(CanonicalTerm::Forall(
            CoreType::Set,
            Arc::new(CanonicalTerm::Imp(
                Arc::new(g_pred(CanonicalTerm::Bound(1))),
                Arc::new(CanonicalTerm::Imp(
                    Arc::new(g_pred(CanonicalTerm::Bound(0))),
                    Arc::new(eq(
                        add(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                        add(CanonicalTerm::Bound(0), CanonicalTerm::Bound(1)),
                    )),
                )),
            )),
        )),
    );
    let assoc = CanonicalTerm::Forall(
        CoreType::Set,
        Arc::new(CanonicalTerm::Forall(
            CoreType::Set,
            Arc::new(CanonicalTerm::Forall(
                CoreType::Set,
                Arc::new(CanonicalTerm::Imp(
                    Arc::new(g_pred(CanonicalTerm::Bound(2))),
                    Arc::new(CanonicalTerm::Imp(
                        Arc::new(g_pred(CanonicalTerm::Bound(1))),
                        Arc::new(CanonicalTerm::Imp(
                            Arc::new(g_pred(CanonicalTerm::Bound(0))),
                            Arc::new(eq(
                                add(
                                    add(CanonicalTerm::Bound(2), CanonicalTerm::Bound(1)),
                                    CanonicalTerm::Bound(0),
                                ),
                                add(
                                    CanonicalTerm::Bound(2),
                                    add(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                                ),
                            )),
                        )),
                    )),
                )),
            )),
        )),
    );
    let right_id = CanonicalTerm::Forall(
        CoreType::Set,
        Arc::new(CanonicalTerm::Imp(
            Arc::new(g_pred(CanonicalTerm::Bound(0))),
            Arc::new(eq(
                add(CanonicalTerm::Bound(0), e.clone()),
                CanonicalTerm::Bound(0),
            )),
        )),
    );
    let right_inv = CanonicalTerm::Forall(
        CoreType::Set,
        Arc::new(CanonicalTerm::Imp(
            Arc::new(g_pred(CanonicalTerm::Bound(0))),
            Arc::new(eq(
                add(CanonicalTerm::Bound(0), inv(CanonicalTerm::Bound(0))),
                e,
            )),
        )),
    );

    let p_cl = check_closed(&gt, &closure);
    let p_icl = check_closed(&gt, &inv_cl);
    let p_comm = check_closed(&gt, &comm);
    let p_assoc = check_closed(&gt, &assoc);
    let p_id = check_closed(&gt, &right_id);
    let p_inv = check_closed(&gt, &right_inv);
    let p_ga = check_closed(&gt, &g_pred(a.clone()));
    let p_gb = check_closed(&gt, &g_pred(b.clone()));
    let p_gc = check_closed(&gt, &g_pred(c.clone()));
    let prems = [
        SolverPremise {
            name: "cl",
            fact: &p_cl,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "icl",
            fact: &p_icl,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "comm",
            fact: &p_comm,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "assoc",
            fact: &p_assoc,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "id",
            fact: &p_id,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "inv",
            fact: &p_inv,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "ga",
            fact: &p_ga,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "gb",
            fact: &p_gb,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "gc",
            fact: &p_gc,
            source: PremiseSource::Imported,
        },
    ];
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(
        &ctx,
        &eq(
            add(add(add(a.clone(), b.clone()), c.clone()), inv(a)),
            add(c, b),
        ),
    );
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut cfg = only_engine_config("superposition");
    cfg.budget.max_work = 1024;
    cfg.tier2.enabled = true;
    let SolveOutcome::Proved(solved) = solve(&prob, &cfg) else {
        panic!("guarded AC/group normalizer should prove (((a+b)+c)+(-a)) = c+b");
    };
    let imports: Vec<FrozenCheckedCore<u32>> = solved
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);
}

#[test]
fn superposition_shared_rhs_injectivity_and_replays() {
    let foundation = checked_foundation().expect("foundation");
    let gt = ho_typing();
    let a = CanonicalTerm::Global(1);
    let b = CanonicalTerm::Global(2);
    let c = CanonicalTerm::Global(3);
    let d = CanonicalTerm::Global(4);
    let e = CanonicalTerm::Global(5);
    let pair = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| app2(25, x, y);
    let eq = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(x), Arc::new(y))
    };

    let inj = CanonicalTerm::Forall(
        CoreType::Set,
        Arc::new(CanonicalTerm::Forall(
            CoreType::Set,
            Arc::new(CanonicalTerm::Forall(
                CoreType::Set,
                Arc::new(CanonicalTerm::Forall(
                    CoreType::Set,
                    Arc::new(CanonicalTerm::Imp(
                        Arc::new(eq(
                            pair(CanonicalTerm::Bound(3), CanonicalTerm::Bound(2)),
                            pair(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                        )),
                        Arc::new(CanonicalTerm::And(
                            Arc::new(eq(CanonicalTerm::Bound(3), CanonicalTerm::Bound(1))),
                            Arc::new(eq(CanonicalTerm::Bound(2), CanonicalTerm::Bound(0))),
                        )),
                    )),
                )),
            )),
        )),
    );
    let p_inj = check_closed(&gt, &inj);
    let p_eq1 = check_closed(&gt, &eq(pair(a.clone(), b), e.clone()));
    let p_eq2 = check_closed(&gt, &eq(pair(c.clone(), d), e));
    let prems = [
        SolverPremise {
            name: "inj",
            fact: &p_inj,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "eq1",
            fact: &p_eq1,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "eq2",
            fact: &p_eq2,
            source: PremiseSource::Imported,
        },
    ];
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(&ctx, &eq(a, c));
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved) = solve(&prob, &only_engine_config("superposition")) else {
        panic!("shared-RHS injectivity should prove a = c");
    };
    let imports: Vec<FrozenCheckedCore<u32>> = solved
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);
}

#[test]
fn superposition_unit_pred_diseq_guarded_ground_and_replays() {
    let foundation = checked_foundation().expect("foundation");
    let gt = ho_typing();
    let a = CanonicalTerm::Global(1);
    let b = CanonicalTerm::Global(2);
    let empty = CanonicalTerm::Global(5);
    let eq = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(x), Arc::new(y))
    };

    let empty_ax = CanonicalTerm::Forall(
        CoreType::Set,
        Arc::new(CanonicalTerm::Not(Arc::new(app2(
            35,
            CanonicalTerm::Bound(0),
            empty.clone(),
        )))),
    );
    let guarded_u = CanonicalTerm::Forall(
        CoreType::Set,
        Arc::new(CanonicalTerm::Imp(
            Arc::new(CanonicalTerm::Not(Arc::new(eq(
                CanonicalTerm::Bound(0),
                empty,
            )))),
            Arc::new(app1(30, CanonicalTerm::Bound(0))),
        )),
    );
    let p_empty = check_closed(&gt, &empty_ax);
    let p_mem = check_closed(&gt, &app2(35, a, b.clone()));
    let p_guard = check_closed(&gt, &guarded_u);
    let prems = [
        SolverPremise {
            name: "empty",
            fact: &p_empty,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "mem",
            fact: &p_mem,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "guard",
            fact: &p_guard,
            source: PremiseSource::Imported,
        },
    ];
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(&ctx, &app1(30, b));
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved) = solve(&prob, &only_engine_config("superposition")) else {
        panic!("guarded ground UnitPredDiseq should prove U(b)");
    };
    let imports: Vec<FrozenCheckedCore<u32>> = solved
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);
}

#[test]
fn goal_split_tier2_not_exists_structured_vs_atomic_bypass_and_replays() {
    let foundation = checked_foundation().expect("foundation");
    let gt = ho_typing();
    let a = CanonicalTerm::Global(1);
    let b = CanonicalTerm::Global(2);

    // 1. Bare atomic `¬∃x. U(x)` must NOT be intercepted by Tier-2 `goal_split`.
    let ctx_atom = ProofContext::root(foundation.clone(), gt.clone());
    let goal_atom = check_scoped(
        &ctx_atom,
        &CanonicalTerm::Not(Arc::new(CanonicalTerm::Exists(
            CoreType::Set,
            Arc::new(app1(30, CanonicalTerm::Bound(0))),
        ))),
    );
    let prob_atom = SolverProblem {
        ctx: &ctx_atom,
        goal: &goal_atom,
        premises: &[],
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert!(
        !crate::engines::goal_split::should_attempt_tier2(&prob_atom),
        "bare atomic ¬∃x. U(x) should bypass Tier-2 goal_split"
    );

    // 2. Structured `¬∃x. (Mem(x, a) ∧ Mem(x, b))` IS intercepted by Tier-2 `goal_split`
    // and proves + replays cleanly.
    let disj_ax = CanonicalTerm::Forall(
        CoreType::Set,
        Arc::new(CanonicalTerm::Imp(
            Arc::new(app2(35, CanonicalTerm::Bound(0), a.clone())),
            Arc::new(CanonicalTerm::Not(Arc::new(app2(
                35,
                CanonicalTerm::Bound(0),
                b.clone(),
            )))),
        )),
    );
    let p_disj = check_closed(&gt, &disj_ax);
    let prems = [SolverPremise {
        name: "disj",
        fact: &p_disj,
        source: PremiseSource::Imported,
    }];
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(
        &ctx,
        &CanonicalTerm::Not(Arc::new(CanonicalTerm::Exists(
            CoreType::Set,
            Arc::new(CanonicalTerm::And(
                Arc::new(app2(35, CanonicalTerm::Bound(0), a)),
                Arc::new(app2(35, CanonicalTerm::Bound(0), b)),
            )),
        ))),
    );
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert!(
        crate::engines::goal_split::should_attempt_tier2(&prob),
        "structured ¬∃x. (A ∧ B) should trigger Tier-2 goal_split"
    );
    let SolveOutcome::Proved(solved) = solve(&prob, &SolverConfig::enabled_default()) else {
        panic!("structured ¬∃x. (Mem(x, a) ∧ Mem(x, b)) should be proved");
    };
    let imports: Vec<FrozenCheckedCore<u32>> = solved
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);
}

#[test]
fn goal_split_tier2_guarded_horn_extra_var_and_replays() {
    let foundation = checked_foundation().expect("foundation");
    let gt = ho_typing();
    let a = CanonicalTerm::Global(1);

    let horn = CanonicalTerm::Forall(
        CoreType::Set,
        Arc::new(CanonicalTerm::Imp(
            Arc::new(CanonicalTerm::Forall(
                CoreType::Set,
                Arc::new(CanonicalTerm::Imp(
                    Arc::new(app2(35, CanonicalTerm::Bound(0), CanonicalTerm::Bound(1))),
                    Arc::new(app1(30, CanonicalTerm::Bound(0))),
                )),
            )),
            Arc::new(app1(31, CanonicalTerm::Bound(0))),
        )),
    );
    let hyp_a = CanonicalTerm::Forall(
        CoreType::Set,
        Arc::new(CanonicalTerm::Imp(
            Arc::new(app2(35, CanonicalTerm::Bound(0), a.clone())),
            Arc::new(app1(30, CanonicalTerm::Bound(0))),
        )),
    );
    let p_horn = check_closed(&gt, &horn);
    let p_hyp = check_closed(&gt, &hyp_a);
    let prems = [
        SolverPremise {
            name: "horn",
            fact: &p_horn,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "hyp_a",
            fact: &p_hyp,
            source: PremiseSource::Imported,
        },
    ];
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(&ctx, &app1(31, a));
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved) = solve(&prob, &SolverConfig::enabled_default()) else {
        panic!("guarded Horn with universal premise should prove V(a)");
    };
    let imports: Vec<FrozenCheckedCore<u32>> = solved
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);
}

#[test]
fn superposition_cdcl_euf_disjunction_is_deterministic_and_replays() {
    let foundation = checked_foundation().expect("foundation");
    let gt = ho_typing();
    let a = CanonicalTerm::Global(1);
    let b = CanonicalTerm::Global(2);
    let c = CanonicalTerm::Global(3);
    let d = CanonicalTerm::Global(4);
    let eq = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(x), Arc::new(y))
    };

    let c1 = CanonicalTerm::Or(
        Arc::new(eq(a.clone(), b.clone())),
        Arc::new(eq(c.clone(), d.clone())),
    );
    let c2 = CanonicalTerm::Or(
        Arc::new(CanonicalTerm::Not(Arc::new(eq(a.clone(), b.clone())))),
        Arc::new(CanonicalTerm::Not(Arc::new(eq(app1(100, a), app1(100, b))))),
    );
    let c3 = CanonicalTerm::Or(
        Arc::new(CanonicalTerm::Not(Arc::new(eq(c.clone(), d.clone())))),
        Arc::new(CanonicalTerm::Not(Arc::new(eq(app1(101, c), app1(101, d))))),
    );
    let p1 = check_closed(&gt, &c1);
    let p2 = check_closed(&gt, &c2);
    let p3 = check_closed(&gt, &c3);
    let prems = [
        SolverPremise {
            name: "c1",
            fact: &p1,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "c2",
            fact: &p2,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "c3",
            fact: &p3,
            source: PremiseSource::Imported,
        },
    ];
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(&ctx, &CanonicalTerm::Falsum);
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let cfg = only_engine_config("superposition");
    let SolveOutcome::Proved(s1) = solve(&prob, &cfg) else {
        panic!("ground CDCL+EUF pass should refute contradictory disjunctions");
    };
    let SolveOutcome::Proved(s2) = solve(&prob, &cfg) else {
        panic!("second run should also prove");
    };
    assert_eq!(s1.stats.work_used, s2.stats.work_used);
    assert_eq!(s1.stats.proof_nodes, s2.stats.proof_nodes);
    let imports: Vec<FrozenCheckedCore<u32>> = s1
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &s1.proof);
}

#[test]
fn superposition_exact_input_unit_subsumption_and_replays() {
    let foundation = checked_foundation().expect("foundation");
    let gt = ho_typing();
    let a = CanonicalTerm::Global(1);
    let b = CanonicalTerm::Global(2);

    let p_ua = check_closed(&gt, &app1(30, a.clone()));
    let p_sub = check_closed(
        &gt,
        &CanonicalTerm::Or(Arc::new(app1(30, a.clone())), Arc::new(app1(31, b))),
    );
    let p_imp = check_closed(
        &gt,
        &CanonicalTerm::Imp(Arc::new(app1(30, a.clone())), Arc::new(app1(32, a.clone()))),
    );
    let prems = [
        SolverPremise {
            name: "ua",
            fact: &p_ua,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "sub",
            fact: &p_sub,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "imp",
            fact: &p_imp,
            source: PremiseSource::Imported,
        },
    ];
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(&ctx, &app1(32, a));
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved) = solve(&prob, &only_engine_config("superposition")) else {
        panic!("superposition should prove W(a) cleanly with subsumed input clause");
    };
    let imports: Vec<FrozenCheckedCore<u32>> = solved
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);
}

#[test]
fn superposition_guarded_ac_transitivity_closure_and_replays() {
    let foundation = checked_foundation().expect("foundation");
    let gt = ho_typing();
    let a = CanonicalTerm::Global(1);
    let b = CanonicalTerm::Global(2);
    let c = CanonicalTerm::Global(3);
    let d = CanonicalTerm::Global(4);
    let add = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| app2(25, x, y);
    let g_pred = |x: CanonicalTerm<u32>| app1(30, x);
    let le = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| app2(35, x, y);
    let eq = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(x), Arc::new(y))
    };

    let trans = CanonicalTerm::Forall(
        CoreType::Set,
        Arc::new(CanonicalTerm::Forall(
            CoreType::Set,
            Arc::new(CanonicalTerm::Forall(
                CoreType::Set,
                Arc::new(CanonicalTerm::Imp(
                    Arc::new(g_pred(CanonicalTerm::Bound(2))),
                    Arc::new(CanonicalTerm::Imp(
                        Arc::new(g_pred(CanonicalTerm::Bound(1))),
                        Arc::new(CanonicalTerm::Imp(
                            Arc::new(g_pred(CanonicalTerm::Bound(0))),
                            Arc::new(CanonicalTerm::Imp(
                                Arc::new(le(CanonicalTerm::Bound(2), CanonicalTerm::Bound(1))),
                                Arc::new(CanonicalTerm::Imp(
                                    Arc::new(le(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0))),
                                    Arc::new(le(CanonicalTerm::Bound(2), CanonicalTerm::Bound(0))),
                                )),
                            )),
                        )),
                    )),
                )),
            )),
        )),
    );
    let closure = CanonicalTerm::Forall(
        CoreType::Set,
        Arc::new(CanonicalTerm::Forall(
            CoreType::Set,
            Arc::new(CanonicalTerm::Imp(
                Arc::new(g_pred(CanonicalTerm::Bound(1))),
                Arc::new(CanonicalTerm::Imp(
                    Arc::new(g_pred(CanonicalTerm::Bound(0))),
                    Arc::new(g_pred(add(
                        CanonicalTerm::Bound(1),
                        CanonicalTerm::Bound(0),
                    ))),
                )),
            )),
        )),
    );
    let comm = CanonicalTerm::Forall(
        CoreType::Set,
        Arc::new(CanonicalTerm::Forall(
            CoreType::Set,
            Arc::new(CanonicalTerm::Imp(
                Arc::new(g_pred(CanonicalTerm::Bound(1))),
                Arc::new(CanonicalTerm::Imp(
                    Arc::new(g_pred(CanonicalTerm::Bound(0))),
                    Arc::new(eq(
                        add(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                        add(CanonicalTerm::Bound(0), CanonicalTerm::Bound(1)),
                    )),
                )),
            )),
        )),
    );
    let assoc = CanonicalTerm::Forall(
        CoreType::Set,
        Arc::new(CanonicalTerm::Forall(
            CoreType::Set,
            Arc::new(CanonicalTerm::Forall(
                CoreType::Set,
                Arc::new(CanonicalTerm::Imp(
                    Arc::new(g_pred(CanonicalTerm::Bound(2))),
                    Arc::new(CanonicalTerm::Imp(
                        Arc::new(g_pred(CanonicalTerm::Bound(1))),
                        Arc::new(CanonicalTerm::Imp(
                            Arc::new(g_pred(CanonicalTerm::Bound(0))),
                            Arc::new(eq(
                                add(
                                    CanonicalTerm::Bound(2),
                                    add(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                                ),
                                add(
                                    add(CanonicalTerm::Bound(2), CanonicalTerm::Bound(1)),
                                    CanonicalTerm::Bound(0),
                                ),
                            )),
                        )),
                    )),
                )),
            )),
        )),
    );

    let p_trans = check_closed(&gt, &trans);
    let p_cl = check_closed(&gt, &closure);
    let p_comm = check_closed(&gt, &comm);
    let p_assoc = check_closed(&gt, &assoc);
    let p_ga = check_closed(&gt, &g_pred(a.clone()));
    let p_gb = check_closed(&gt, &g_pred(b.clone()));
    let p_gc = check_closed(&gt, &g_pred(c.clone()));
    let p_gd = check_closed(&gt, &g_pred(d.clone()));
    // Edge 1: le((a + b) + c, (c + d) + a), Edge 2: le((a + c) + d, (b + d) + c)
    let p_e1 = check_closed(
        &gt,
        &le(
            add(add(a.clone(), b.clone()), c.clone()),
            add(add(c.clone(), d.clone()), a.clone()),
        ),
    );
    let p_e2 = check_closed(
        &gt,
        &le(
            add(add(a.clone(), c.clone()), d.clone()),
            add(add(b.clone(), d.clone()), c.clone()),
        ),
    );
    let prems = [
        SolverPremise {
            name: "trans",
            fact: &p_trans,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "cl",
            fact: &p_cl,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "comm",
            fact: &p_comm,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "assoc",
            fact: &p_assoc,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "ga",
            fact: &p_ga,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "gb",
            fact: &p_gb,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "gc",
            fact: &p_gc,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "gd",
            fact: &p_gd,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "e1",
            fact: &p_e1,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "e2",
            fact: &p_e2,
            source: PremiseSource::Imported,
        },
    ];
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(
        &ctx,
        &le(add(a, add(c.clone(), b.clone())), add(c, add(d, b))),
    );
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut cfg = only_engine_config("superposition");
    cfg.budget.max_work = 1024;
    cfg.tier2.enabled = true;
    let SolveOutcome::Proved(solved) = solve(&prob, &cfg) else {
        panic!("guarded AC transitivity closure should prove le(a+(c+b), c+(d+b))");
    };
    let imports: Vec<FrozenCheckedCore<u32>> = solved
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);
}

#[test]
fn solver_rejects_non_propositional_goals_and_premises_before_search() {
    let gt = test_typing();
    let ctx = ProofContext::root(checked_foundation().unwrap(), gt.clone());
    let term = CanonicalTerm::Global(1);
    let set = check_closed(&gt, &term);
    let premises = [SolverPremise {
        name: "set",
        fact: &set,
        source: PremiseSource::Imported,
    }];
    for (goal, inputs) in [
        (&term, &premises[..]),
        (&term, &[][..]),
        (&CanonicalTerm::Truth, &premises[..]),
    ] {
        let goal = check_scoped(&ctx, goal);
        let problem = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: inputs,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        assert!(
            matches!(solve(&problem,&SolverConfig::enabled_default()),SolveOutcome::Incomplete {reason:IncompleteReason::UnsupportedFragment,stats} if stats==Default::default())
        );
    }
}

#[test]
fn superposition_many_sorted_arrow_and_fool_prop_quantifiers_replay() {
    let foundation = checked_foundation().expect("foundation");
    let cls_ty = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let cls_ty_1 = cls_ty.clone();
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 | 2 => Some(cls_ty_1.clone()), // c0, c1 : Set -> Prop (Metamath classes)
        3 => Some(CoreType::Arrow(
            Arc::new(cls_ty_1.clone()),
            Arc::new(CoreType::Arrow(
                Arc::new(cls_ty_1.clone()),
                Arc::new(CoreType::Prop),
            )),
        )), // wcel : Class -> Class -> Prop
        4 => Some(CoreType::Arrow(
            Arc::new(CoreType::Prop),
            Arc::new(CoreType::Prop),
        )), // thm : Prop -> Prop
        5 => Some(CoreType::Arrow(
            Arc::new(CoreType::Prop),
            Arc::new(CoreType::Arrow(
                Arc::new(CoreType::Prop),
                Arc::new(CoreType::Prop),
            )),
        )), // wi : Prop -> Prop -> Prop
        6 => Some(CoreType::Prop), // p0 : Prop
        7 => Some(CoreType::Prop), // p1 : Prop
        _ => None,
    });
    let c0 = CanonicalTerm::Global(1);
    let c1 = CanonicalTerm::Global(2);
    let wcel = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::App(
            Arc::new(CanonicalTerm::App(
                Arc::new(CanonicalTerm::Global(3)),
                Arc::new(x),
            )),
            Arc::new(y),
        )
    };
    let thm = |p: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(CanonicalTerm::Global(4)), Arc::new(p))
    };
    let wi = |p: CanonicalTerm<u32>, q: CanonicalTerm<u32>| {
        CanonicalTerm::App(
            Arc::new(CanonicalTerm::App(
                Arc::new(CanonicalTerm::Global(5)),
                Arc::new(p),
            )),
            Arc::new(q),
        )
    };
    let p0 = CanonicalTerm::Global(6);
    let p1 = CanonicalTerm::Global(7);

    // 1. Metamath-style many-sorted arrow equality + FOOL Prop modus ponens:
    //    ∀Ph:$o. ∀Ps:$o. thm(Ph) -> thm(wi(Ph, Ps)) -> thm(Ps)
    //    ∀A:Class. ∀B:Class. (A = B) -> thm(wcel(A, B)) -> thm(p0)
    //    c0 = c1, thm(wcel(c1, c1)), thm(wi(p0, p1))  |-  thm(p1)
    let ax_mp = CanonicalTerm::Forall(
        CoreType::Prop,
        Arc::new(CanonicalTerm::Forall(
            CoreType::Prop,
            Arc::new(CanonicalTerm::Imp(
                Arc::new(thm(CanonicalTerm::Bound(1))),
                Arc::new(CanonicalTerm::Imp(
                    Arc::new(thm(wi(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)))),
                    Arc::new(thm(CanonicalTerm::Bound(0))),
                )),
            )),
        )),
    );
    let ax_cls = CanonicalTerm::Forall(
        cls_ty.clone(),
        Arc::new(CanonicalTerm::Forall(
            cls_ty.clone(),
            Arc::new(CanonicalTerm::Imp(
                Arc::new(CanonicalTerm::Eq(
                    cls_ty.clone(),
                    Arc::new(CanonicalTerm::Bound(1)),
                    Arc::new(CanonicalTerm::Bound(0)),
                )),
                Arc::new(CanonicalTerm::Imp(
                    Arc::new(thm(wcel(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)))),
                    Arc::new(thm(p0.clone())),
                )),
            )),
        )),
    );
    let ax_eq = CanonicalTerm::Eq(cls_ty, Arc::new(c0.clone()), Arc::new(c1.clone()));
    let ax_mem = thm(wcel(c1.clone(), c1));
    let ax_wi = thm(wi(p0, p1.clone()));

    let prems_owned = [
        check_closed(&gt, &ax_mp),
        check_closed(&gt, &ax_cls),
        check_closed(&gt, &ax_eq),
        check_closed(&gt, &ax_mem),
        check_closed(&gt, &ax_wi),
    ];
    let prems: Vec<_> = prems_owned
        .iter()
        .enumerate()
        .map(|(i, fact)| SolverPremise {
            name: match i {
                0 => "mp",
                1 => "cls",
                2 => "eq",
                3 => "mem",
                _ => "wi",
            },
            fact,
            source: PremiseSource::Imported,
        })
        .collect();
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(&ctx, &thm(p1));
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved) = solve(&prob, &only_engine_config("superposition")) else {
        panic!("many-sorted + FOOL superposition should prove Metamath-style goal");
    };
    let imports: Vec<FrozenCheckedCore<u32>> = solved
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);
}

#[test]
fn superposition_ho_app_bridge_and_polymorphic_drinker_skolem_replay() {
    let foundation = checked_foundation().expect("foundation");
    let fn_ty = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let fn_ty_1 = fn_ty.clone();
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 | 2 | 3 => Some(CoreType::Set), // a, b, c : Set
        4 => Some(fn_ty_1.clone()),       // f : Set -> Set
        5 => Some(CoreType::Arrow(
            Arc::new(fn_ty_1.clone()),
            Arc::new(CoreType::Prop),
        )), // good : (Set -> Set) -> Prop
        _ => None,
    });
    let a = CanonicalTerm::Global(1);
    let b = CanonicalTerm::Global(2);
    let c = CanonicalTerm::Global(3);
    let f = CanonicalTerm::Global(4);
    let good = |g: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(CanonicalTerm::Global(5)), Arc::new(g))
    };
    let app = |fun: CanonicalTerm<u32>, arg: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(fun), Arc::new(arg))
    };
    let eq_set = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(x), Arc::new(y))
    };

    // Premise 1: ∃F:(Set->Set). good(F) ∧ (F @ a = b)  (triggers Arrow-sorted Skolem Drinker!)
    let ax_ex = CanonicalTerm::Exists(
        fn_ty.clone(),
        Arc::new(CanonicalTerm::And(
            Arc::new(good(CanonicalTerm::Bound(0))),
            Arc::new(eq_set(app(CanonicalTerm::Bound(0), a.clone()), b.clone())),
        )),
    );
    // Premise 2: ∀G:(Set->Set). good(G) -> (G = f)  (Arrow-sorted equality!)
    let ax_uniq = CanonicalTerm::Forall(
        fn_ty.clone(),
        Arc::new(CanonicalTerm::Imp(
            Arc::new(good(CanonicalTerm::Bound(0))),
            Arc::new(CanonicalTerm::Eq(
                fn_ty.clone(),
                Arc::new(CanonicalTerm::Bound(0)),
                Arc::new(f.clone()),
            )),
        )),
    );
    // Premise 3: f(a) = c  (first-order applied f/1, connected to HoApp(f/0, a) via HoApp bridge!)
    let ax_fa = eq_set(app(f, a), c.clone());

    let p1 = check_closed(&gt, &ax_ex);
    let p2 = check_closed(&gt, &ax_uniq);
    let p3 = check_closed(&gt, &ax_fa);
    let prems = [
        SolverPremise {
            name: "ex",
            fact: &p1,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "uniq",
            fact: &p2,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "fa",
            fact: &p3,
            source: PremiseSource::Imported,
        },
    ];
    let ctx = ProofContext::root(foundation.clone(), gt.clone());
    let goal = check_scoped(&ctx, &eq_set(b.clone(), c));
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved) = solve(&prob, &only_engine_config("superposition")) else {
        panic!("HoApp bridge + polymorphic Drinker Skolem should prove b = c");
    };
    let imports: Vec<FrozenCheckedCore<u32>> = solved
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);

    // Negative soundness check: `∀X:Set. X = a` must NEVER unify with Arrow-sorted `f = g`
    // or prove `b = c` without `ax_ex` / `ax_uniq`!
    let ax_all_set_a = CanonicalTerm::Forall(
        CoreType::Set,
        Arc::new(eq_set(CanonicalTerm::Bound(0), CanonicalTerm::Global(1))),
    );
    let ax_not_f_eq_f_impossible = CanonicalTerm::Forall(
        fn_ty.clone(),
        Arc::new(CanonicalTerm::Not(Arc::new(good(CanonicalTerm::Bound(0))))),
    );
    let ps1 = check_closed(&gt, &ax_all_set_a);
    let ps2 = check_closed(&gt, &ax_not_f_eq_f_impossible);
    let csat_prems = [
        SolverPremise {
            name: "s1",
            fact: &ps1,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "s2",
            fact: &ps2,
            source: PremiseSource::Imported,
        },
    ];
    let ctx2 = ProofContext::root(foundation, gt);
    let falsum = check_scoped(&ctx2, &CanonicalTerm::Falsum);
    let csat_prob = SolverProblem {
        ctx: &ctx2,
        goal: &falsum,
        premises: &csat_prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert!(
        !matches!(
            solve(&csat_prob, &only_engine_config("superposition")),
            SolveOutcome::Proved(_)
        ),
        "soundness: Set quantifier and Arrow quantifier must remain sort-isolated"
    );
}

#[test]
fn superposition_fool_boolean_axioms_and_compound_prop_unification_replay() {
    let foundation = checked_foundation().expect("foundation");
    let gt = GlobalTyping::from_lookup(|id| match *id {
        1 | 2 => Some(CoreType::Arrow(
            Arc::new(CoreType::Prop),
            Arc::new(CoreType::Prop),
        )), // P, Q : Prop -> Prop
        3 => Some(CoreType::Prop), // a : Prop
        _ => None,
    });
    let p_pred = |x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(CanonicalTerm::Global(1)), Arc::new(x))
    };
    let q_pred = |x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(CanonicalTerm::Global(2)), Arc::new(x))
    };
    let a = CanonicalTerm::Global(3);

    // 1. Boolean completeness via FOOL axioms: P(⊤) ∧ P(⊥) |- ∀x:Prop. P(x)
    let p_top = check_closed(&gt, &p_pred(CanonicalTerm::Truth));
    let p_bot = check_closed(&gt, &p_pred(CanonicalTerm::Falsum));
    let prems1 = [
        SolverPremise {
            name: "p_top",
            fact: &p_top,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "p_bot",
            fact: &p_bot,
            source: PremiseSource::Imported,
        },
    ];
    let ctx1 = ProofContext::root(foundation.clone(), gt.clone());
    let goal1 = check_scoped(
        &ctx1,
        &CanonicalTerm::Forall(CoreType::Prop, Arc::new(p_pred(CanonicalTerm::Bound(0)))),
    );
    let prob1 = SolverProblem {
        ctx: &ctx1,
        goal: &goal1,
        premises: &prems1,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved1) = solve(&prob1, &only_engine_config("superposition")) else {
        panic!("FOOL Boolean axioms should prove P(⊤) ∧ P(⊥) |- ∀x:Prop. P(x)");
    };
    let imports1: Vec<_> = solved1
        .used_premises
        .iter()
        .map(|&ix| prems1[ix].fact.clone())
        .collect();
    assert_replays(&ctx1, &imports1, &goal1, &solved1.proof);

    // 2. Compound Prop template unification + `PosToEqTruth`:
    //    (∀x:Prop. P(¬x) -> Q(x)), P(¬a), a |- Q(⊤)
    let ax_rule = CanonicalTerm::Forall(
        CoreType::Prop,
        Arc::new(CanonicalTerm::Imp(
            Arc::new(p_pred(CanonicalTerm::Not(Arc::new(CanonicalTerm::Bound(0))))),
            Arc::new(q_pred(CanonicalTerm::Bound(0))),
        )),
    );
    let p_not_a = p_pred(CanonicalTerm::Not(Arc::new(a.clone())));
    let r1 = check_closed(&gt, &ax_rule);
    let r2 = check_closed(&gt, &p_not_a);
    let r3 = check_closed(&gt, &a);
    let prems2 = [
        SolverPremise {
            name: "rule",
            fact: &r1,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "p_not_a",
            fact: &r2,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "a",
            fact: &r3,
            source: PremiseSource::Imported,
        },
    ];
    let ctx2 = ProofContext::root(foundation, gt);
    let goal2 = check_scoped(&ctx2, &q_pred(CanonicalTerm::Truth));
    let prob2 = SolverProblem {
        ctx: &ctx2,
        goal: &goal2,
        premises: &prems2,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved2) = solve(&prob2, &only_engine_config("superposition")) else {
        panic!("compound Prop lifting + PosToEqTruth should prove Q(⊤)");
    };
    let imports2: Vec<_> = solved2
        .used_premises
        .iter()
        .map(|&ix| prems2[ix].fact.clone())
        .collect();
    assert_replays(&ctx2, &imports2, &goal2, &solved2.proof);
}

#[test]
fn superposition_fool_prop_term_defs_and_global_prop_arg_replay() {
    let foundation = checked_foundation().expect("foundation");
    let gt = GlobalTyping::from_lookup(|id| match *id {
        1 | 2 => Some(CoreType::Prop), // p, q : Prop
        3 => Some(CoreType::Arrow(
            Arc::new(CoreType::Prop),
            Arc::new(CoreType::Set),
        )), // f : Prop -> Set
        4 => Some(CoreType::Set), // a : Set
        _ => None,
    });
    let p = CanonicalTerm::Global(1);
    let q = CanonicalTerm::Global(2);
    let f_of = |x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(CanonicalTerm::Global(3)), Arc::new(x))
    };
    let a = CanonicalTerm::Global(4);
    let eq_set = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(x), Arc::new(y))
    };

    // 1. Global `Prop` arg triggers FOOL: `p, q, f(p) = a |- f(q) = a`
    let h1 = check_closed(&gt, &p);
    let h2 = check_closed(&gt, &q);
    let h3 = check_closed(&gt, &eq_set(f_of(p.clone()), a.clone()));
    let prems1 = [
        SolverPremise { name: "p", fact: &h1, source: PremiseSource::Imported },
        SolverPremise { name: "q", fact: &h2, source: PremiseSource::Imported },
        SolverPremise { name: "fp_a", fact: &h3, source: PremiseSource::Imported },
    ];
    let ctx1 = ProofContext::root(foundation.clone(), gt.clone());
    let goal1 = check_scoped(&ctx1, &eq_set(f_of(q), a.clone()));
    let prob1 = SolverProblem {
        ctx: &ctx1,
        goal: &goal1,
        premises: &prems1,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved1) = solve(&prob1, &only_engine_config("superposition")) else {
        panic!("FOOL should prove p, q, f(p) = a |- f(q) = a");
    };
    let imports1: Vec<_> = solved1.used_premises.iter().map(|&ix| prems1[ix].fact.clone()).collect();
    assert_replays(&ctx1, &imports1, &goal1, &solved1.proof);

    // 2. Compound Boolean term def + minimal `⊥` precedence:
    //    `p, f(¬p) = a |- f(⊥) = a`
    let f_not_p = check_closed(
        &gt,
        &eq_set(f_of(CanonicalTerm::Not(Arc::new(p))), a.clone()),
    );
    let prems2 = [
        SolverPremise { name: "p", fact: &h1, source: PremiseSource::Imported },
        SolverPremise { name: "f_not_p", fact: &f_not_p, source: PremiseSource::Imported },
    ];
    let ctx2 = ProofContext::root(foundation, gt);
    let goal2 = check_scoped(&ctx2, &eq_set(f_of(CanonicalTerm::Falsum), a));
    let prob2 = SolverProblem {
        ctx: &ctx2,
        goal: &goal2,
        premises: &prems2,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved2) = solve(&prob2, &only_engine_config("superposition")) else {
        panic!("FOOL Boolean term defs + minimal ⊥ precedence should prove p, f(¬p) = a |- f(⊥) = a");
    };
    let imports2: Vec<_> = solved2.used_premises.iter().map(|&ix| prems2[ix].fact.clone()).collect();
    assert_replays(&ctx2, &imports2, &goal2, &solved2.proof);
}

#[test]
fn superposition_fsd_guarded_rewrite_and_deep_var_compaction_replay() {
    let foundation = checked_foundation().expect("foundation");
    let gt = GlobalTyping::from_lookup(|id| match *id {
        1 => Some(CoreType::Set), // c0 : Set
        10..=50 => Some(CoreType::Arrow(
            Arc::new(CoreType::Set),
            Arc::new(CoreType::Prop),
        )), // P_10..P_50 : Set -> Prop
        60..=62 => Some(CoreType::Arrow(
            Arc::new(CoreType::Set),
            Arc::new(CoreType::Set),
        )), // f, g, h : Set -> Set
        _ => None,
    });
    let pred = |id: u32, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(CanonicalTerm::Global(id)), Arc::new(x))
    };
    let fun = |id: u32, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(CanonicalTerm::Global(id)), Arc::new(x))
    };
    let eq_set = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(x), Arc::new(y))
    };
    let forall_set = |body: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(body));
    let imp = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(a), Arc::new(b))
    };

    // 30-step universally quantified implication chain + guarded equality rewrite (triggers
    // both FSD and `compact_vars_in_place` well beyond the old 24-step 2^k `max_var` cliff!).
    let mut facts = Vec::new();
    // Guarded equation: `∀x. P_10(x) -> f(g(x)) = h(x)`
    facts.push(check_closed(
        &gt,
        &forall_set(imp(
            pred(10, CanonicalTerm::Bound(0)),
            eq_set(
                fun(60, fun(61, CanonicalTerm::Bound(0))),
                fun(62, CanonicalTerm::Bound(0)),
            ),
        )),
    ));
    // Seed: `∀x. P_10(x) -> P_11(f(g(x)))`
    facts.push(check_closed(
        &gt,
        &forall_set(imp(
            pred(10, CanonicalTerm::Bound(0)),
            pred(11, fun(60, fun(61, CanonicalTerm::Bound(0)))),
        )),
    ));
    // Chain `P_k(x) -> P_{k+1}(x)` for `k = 11..40` (30 steps!)
    for k in 11..40 {
        facts.push(check_closed(
            &gt,
            &forall_set(imp(
                pred(k, CanonicalTerm::Bound(0)),
                pred(k + 1, CanonicalTerm::Bound(0)),
            )),
        ));
    }
    facts.push(check_closed(&gt, &pred(10, CanonicalTerm::Global(1))));
    let prems: Vec<SolverPremise<'_, u32>> = facts
        .iter()
        .enumerate()
        .map(|(i, f)| SolverPremise {
            name: if i == 0 { "guarded_eq" } else { "step" },
            fact: f,
            source: PremiseSource::Imported,
        })
        .collect();
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(&ctx, &pred(40, fun(62, CanonicalTerm::Global(1))));
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved) = solve(&prob, &only_engine_config("superposition")) else {
        panic!("FSD + variable compaction should prove 30-step guarded chain");
    };
    let imports: Vec<_> = solved.used_premises.iter().map(|&ix| prems[ix].fact.clone()).collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);
}

#[test]
fn superposition_hol_eta_beta_bridges_prove_metamath_ralbiim_and_replay() {
    let foundation = checked_foundation().expect("foundation");
    let set_to_prop = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let cwral_ty = CoreType::Arrow(
        Arc::new(set_to_prop.clone()),
        Arc::new(CoreType::Arrow(
            Arc::new(CoreType::Set),
            Arc::new(CoreType::Prop),
        )),
    );
    let mem_ty = CoreType::Arrow(
        Arc::new(CoreType::Set),
        Arc::new(CoreType::Arrow(
            Arc::new(CoreType::Set),
            Arc::new(CoreType::Prop),
        )),
    );
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 => Some(CoreType::Set),        // A : Set
        2 => Some(set_to_prop.clone()),  // ph : Set -> Prop
        3 => Some(set_to_prop.clone()),  // ps : Set -> Prop
        10 => Some(cwral_ty.clone()),    // cwral : (Set -> Prop) -> Set -> Prop
        11 => Some(mem_ty.clone()),      // mem : Set -> Set -> Prop
        _ => None,
    });
    let app = |f: CanonicalTerm<u32>, a: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(a))
    };
    let iff = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Prop, Arc::new(a), Arc::new(b))
    };
    let imp = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(a), Arc::new(b))
    };
    let cwral = CanonicalTerm::Global(10);
    let mem = CanonicalTerm::Global(11);
    let a = CanonicalTerm::Global(1);
    let ph = CanonicalTerm::Global(2);
    let ps = CanonicalTerm::Global(3);

    // df_ral: ∀P:(Set->Prop). ∀S:Set. (cwral @ P @ S) <=> (∀x:Set. mem @ x @ S => P @ x)
    let df_ral = CanonicalTerm::Forall(
        CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop)),
        Arc::new(CanonicalTerm::Forall(
            CoreType::Set,
            Arc::new(iff(
                app(app(cwral.clone(), CanonicalTerm::Bound(1)), CanonicalTerm::Bound(0)),
                CanonicalTerm::Forall(
                    CoreType::Set,
                    Arc::new(imp(
                        app(app(mem, CanonicalTerm::Bound(0)), CanonicalTerm::Bound(1)),
                        app(CanonicalTerm::Bound(2), CanonicalTerm::Bound(0)),
                    )),
                ),
            )),
        )),
    );
    let p_df = check_closed(&gt, &df_ral);
    let prems = [SolverPremise {
        name: "df_ral",
        fact: &p_df,
        source: PremiseSource::Imported,
    }];
    let lam_iff = CanonicalTerm::Lam(
        CoreType::Set,
        Arc::new(iff(
            app(ph.clone(), CanonicalTerm::Bound(0)),
            app(ps.clone(), CanonicalTerm::Bound(0)),
        )),
    );
    let lam_ph = CanonicalTerm::Lam(
        CoreType::Set,
        Arc::new(app(ph, CanonicalTerm::Bound(0))),
    );
    let lam_ps = CanonicalTerm::Lam(
        CoreType::Set,
        Arc::new(app(ps, CanonicalTerm::Bound(0))),
    );
    let goal_term = imp(
        app(app(cwral.clone(), lam_iff), a.clone()),
        imp(
            app(app(cwral.clone(), lam_ph), a.clone()),
            app(app(cwral, lam_ps), a),
        ),
    );
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(&ctx, &goal_term);
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved) = solve(&prob, &only_engine_config("superposition")) else {
        panic!("HOL η/β bridges should prove Metamath ralbiim pattern");
    };
    let imports: Vec<_> = solved
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);
}

#[test]
fn superposition_hol_arg_cong_and_nonprop_beta_bridge_replay() {
    let foundation = checked_foundation().expect("foundation");
    let set_to_set = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 => Some(CoreType::Set),        // a : Set
        10..=12 => Some(set_to_set.clone()), // f, g, h : Set -> Set
        _ => None,
    });
    let app = |f: CanonicalTerm<u32>, a: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(a))
    };
    let a = CanonicalTerm::Global(1);
    let f = CanonicalTerm::Global(10);
    let g = CanonicalTerm::Global(11);
    let h = CanonicalTerm::Global(12);
    let set_to_set_ty = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));

    // Premise 1: `f =_{Set->Set} (λx:Set. g(h(x)))` (lazy `HoApp` interning enables
    // `ArgCong` + β-bridge + `ho_app_bridges` without any dummy HO variable premise!)
    let lam_gh = CanonicalTerm::Lam(
        CoreType::Set,
        Arc::new(app(g.clone(), app(h.clone(), CanonicalTerm::Bound(0)))),
    );
    let p1 = check_closed(
        &gt,
        &CanonicalTerm::Eq(set_to_set_ty, Arc::new(f.clone()), Arc::new(lam_gh)),
    );
    let prems = [SolverPremise {
        name: "f_eq_lam",
        fact: &p1,
        source: PremiseSource::Imported,
    }];
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(
        &ctx,
        &CanonicalTerm::Eq(
            CoreType::Set,
            Arc::new(app(f, a.clone())),
            Arc::new(app(g, app(h, a))),
        ),
    );
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved) = solve(&prob, &only_engine_config("superposition")) else {
        panic!("ArgCong + non-Prop β-bridge should prove f = (λx. g(h(x))) |- f(a) = g(h(a))");
    };
    let imports: Vec<_> = solved
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);
}

#[test]
fn superposition_epr_grounding_proves_and_replays_and_certifies_sat() {
    let foundation = checked_foundation().expect("foundation");
    let gt = GlobalTyping::from_lookup(|id| match *id {
        1..=6 => Some(CoreType::Set), // c1..c6 : Set
        10..=13 => Some(CoreType::Arrow(
            Arc::new(CoreType::Set),
            Arc::new(CoreType::Prop),
        )), // P, Q, R, S : Set -> Prop
        _ => None,
    });
    let pred = |p: u32, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(CanonicalTerm::Global(p)), Arc::new(x))
    };
    let or = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Or(Arc::new(a), Arc::new(b))
    };
    let not = |a: CanonicalTerm<u32>| CanonicalTerm::Not(Arc::new(a));
    let forall = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));

    // Unsat EPR: ∀x. P(x) ∨ Q(x), ∀x. ¬P(x) ∨ R(x), ∀x. ¬Q(x) ∨ R(x), ∀x. ¬R(x) ∨ S(x), ¬S(c1), P(c2)..P(c6)
    let p1 = check_closed(
        &gt,
        &forall(or(
            pred(10, CanonicalTerm::Bound(0)),
            pred(11, CanonicalTerm::Bound(0)),
        )),
    );
    let p2 = check_closed(
        &gt,
        &forall(or(
            not(pred(10, CanonicalTerm::Bound(0))),
            pred(12, CanonicalTerm::Bound(0)),
        )),
    );
    let p3 = check_closed(
        &gt,
        &forall(or(
            not(pred(11, CanonicalTerm::Bound(0))),
            pred(12, CanonicalTerm::Bound(0)),
        )),
    );
    let p4 = check_closed(
        &gt,
        &forall(or(
            not(pred(12, CanonicalTerm::Bound(0))),
            pred(13, CanonicalTerm::Bound(0)),
        )),
    );
    let p5 = check_closed(&gt, &pred(10, CanonicalTerm::Global(2)));
    let p6 = check_closed(&gt, &pred(11, CanonicalTerm::Global(3)));
    let prems = [
        SolverPremise { name: "p1", fact: &p1, source: PremiseSource::Imported },
        SolverPremise { name: "p2", fact: &p2, source: PremiseSource::Imported },
        SolverPremise { name: "p3", fact: &p3, source: PremiseSource::Imported },
        SolverPremise { name: "p4", fact: &p4, source: PremiseSource::Imported },
        SolverPremise { name: "p5", fact: &p5, source: PremiseSource::Imported },
        SolverPremise { name: "p6", fact: &p6, source: PremiseSource::Imported },
    ];
    let ctx = ProofContext::root(foundation.clone(), gt.clone());
    let goal = check_scoped(&ctx, &pred(13, CanonicalTerm::Global(1)));
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved) = solve(&prob, &only_engine_config("superposition")) else {
        panic!("EPR grounding pass should prove function-free Bernays-Schoenfinkel theorem");
    };
    let imports: Vec<_> = solved
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);

    // Satisfiable EPR (missing `p3`): must return Incomplete (CompleteSat), NEVER Proved!
    let prems_sat = [prems[0], prems[1], prems[3], prems[4], prems[5]];
    let prob_sat = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems_sat,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert!(
        matches!(
            solve(&prob_sat, &only_engine_config("superposition")),
            SolveOutcome::Incomplete { .. }
        ),
        "Satisfiable EPR formula must never be proved"
    );
}

#[test]
fn superposition_def_elim_fde_and_pde_replays() {
    let foundation = checked_foundation().expect("foundation");
    let s1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let s2 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s1.clone()));
    let p1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let p2 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(p1.clone()));
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 | 2 => Some(CoreType::Set),     // a, b : Set
        3 | 4 => Some(s2.clone()),        // mul, diff : Set -> Set -> Set
        5 => Some(s1.clone()),            // to_z : Set -> Set
        6 | 7 => Some(p2.clone()),        // eq_alias, eq_alias2 : Set -> Set -> Prop
        8 | 9 | 10 => Some(p1.clone()),   // Q, R, S : Set -> Prop
        _ => None,
    });
    let app1 = |f: u32, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(CanonicalTerm::Global(f)), Arc::new(x))
    };
    let app2 = |f: u32, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(app1(f, x)), Arc::new(y))
    };
    let eq_s = |l: CanonicalTerm<u32>, r: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(l), Arc::new(r))
    };
    let iff = |l: CanonicalTerm<u32>, r: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Prop, Arc::new(l), Arc::new(r))
    };
    let forall_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let a = CanonicalTerm::Global(1);
    let b = CanonicalTerm::Global(2);

    // 1. Weight-expanding function def `mul(x, y) = diff(x, diff(x, y))`,
    //    commutativity `diff(x, diff(x, y)) = diff(y, diff(y, x))`,
    //    1-to-1 predicate alias `eq_alias(x, y) <=> to_z(x) = to_z(y)`,
    //    BVE predicate def `Q(x) <=> R(x) & S(x)`.
    let p_mul = check_closed(
        &gt,
        &forall_s(forall_s(eq_s(
            app2(3, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
            app2(
                4,
                CanonicalTerm::Bound(1),
                app2(4, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
            ),
        ))),
    );
    let p_comm = check_closed(
        &gt,
        &forall_s(forall_s(eq_s(
            app2(
                4,
                CanonicalTerm::Bound(1),
                app2(4, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
            ),
            app2(
                4,
                CanonicalTerm::Bound(0),
                app2(4, CanonicalTerm::Bound(0), CanonicalTerm::Bound(1)),
            ),
        ))),
    );
    let p_alias = check_closed(
        &gt,
        &forall_s(forall_s(iff(
            app2(6, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
            eq_s(
                app1(5, CanonicalTerm::Bound(1)),
                app1(5, CanonicalTerm::Bound(0)),
            ),
        ))),
    );
    let p_bve = check_closed(
        &gt,
        &forall_s(iff(
            app1(8, CanonicalTerm::Bound(0)),
            CanonicalTerm::And(
                Arc::new(app1(9, CanonicalTerm::Bound(0))),
                Arc::new(app1(10, CanonicalTerm::Bound(0))),
            ),
        )),
    );
    let p_qa = check_closed(&gt, &app1(8, app2(3, a.clone(), b.clone())));
    let prems = [
        SolverPremise { name: "p_mul", fact: &p_mul, source: PremiseSource::Imported },
        SolverPremise { name: "p_comm", fact: &p_comm, source: PremiseSource::Imported },
        SolverPremise { name: "p_alias", fact: &p_alias, source: PremiseSource::Imported },
        SolverPremise { name: "p_bve", fact: &p_bve, source: PremiseSource::Imported },
        SolverPremise { name: "p_qa", fact: &p_qa, source: PremiseSource::Imported },
    ];
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(
        &ctx,
        &CanonicalTerm::And(
            Arc::new(app2(
                6,
                app2(3, a.clone(), b.clone()),
                app2(3, b.clone(), a.clone()),
            )),
            Arc::new(app1(10, app2(3, b, a))),
        ),
    );
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut cfg = only_engine_config("superposition");
    cfg.tier2.enabled = true;
    let SolveOutcome::Proved(solved) = solve(&prob, &cfg) else {
        panic!("fde + pde definition elimination should prove and replay cleanly");
    };
    let imports: Vec<_> = solved
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);
}

#[test]
fn superposition_bounded_herbrand_proves_infinite_ramsey_and_sound_on_sat() {
    let foundation = checked_foundation().expect("foundation");
    let s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let s2s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2o.clone()));
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 => Some(CoreType::Set),   // z
        2 => Some(s2s.clone()),     // s : Set -> Set
        3 | 4 => Some(s2s2o.clone()), // r, b : Set -> Set -> Prop
        _ => None,
    });
    let app1 = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(x))
    };
    let app2 = |f: u32, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        app1(app1(CanonicalTerm::Global(f), x), y)
    };
    let eq_s = |l: CanonicalTerm<u32>, r: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(l), Arc::new(r))
    };
    let forall_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let not = |a: CanonicalTerm<u32>| CanonicalTerm::Not(Arc::new(a));
    let or = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Or(Arc::new(a), Arc::new(b))
    };

    // Part 1: First-order infinite Ramsey R(3,3) = 6 with injective non-surjective `s`:
    let snz = check_closed(
        &gt,
        &forall_s(not(eq_s(
            app1(CanonicalTerm::Global(2), CanonicalTerm::Bound(0)),
            CanonicalTerm::Global(1),
        ))),
    );
    let sinj = check_closed(
        &gt,
        &forall_s(forall_s(or(
            not(eq_s(
                app1(CanonicalTerm::Global(2), CanonicalTerm::Bound(1)),
                app1(CanonicalTerm::Global(2), CanonicalTerm::Bound(0)),
            )),
            eq_s(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
        ))),
    );
    let rb = check_closed(
        &gt,
        &forall_s(forall_s(or(
            or(
                eq_s(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                app2(3, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
            ),
            app2(4, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
        ))),
    );
    let no_k3 = |pred_id: u32| {
        check_closed(
            &gt,
            &forall_s(forall_s(forall_s(or(
                or(
                    not(app2(pred_id, CanonicalTerm::Bound(2), CanonicalTerm::Bound(1))),
                    not(app2(pred_id, CanonicalTerm::Bound(2), CanonicalTerm::Bound(0))),
                ),
                not(app2(pred_id, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0))),
            )))),
        )
    };
    let axr = no_k3(3);
    let axb = no_k3(4);
    let ctx = ProofContext::root(foundation, gt.clone());
    let falsum = check_scoped(&ctx, &CanonicalTerm::Falsum);
    let prems = [
        SolverPremise { name: "snz", fact: &snz, source: PremiseSource::Imported },
        SolverPremise { name: "sinj", fact: &sinj, source: PremiseSource::Imported },
        SolverPremise { name: "rb", fact: &rb, source: PremiseSource::Imported },
        SolverPremise { name: "axr", fact: &axr, source: PremiseSource::Imported },
        SolverPremise { name: "axb", fact: &axb, source: PremiseSource::Imported },
    ];
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &falsum,
        premises: &prems,
        task_mode: SolverTaskMode::Contradiction,
        import_base: 0,
    };
    let mut cfg = only_engine_config("superposition");
    cfg.tier2.enabled = true;
    let SolveOutcome::Proved(solved) = solve(&prob, &cfg) else {
        panic!("bounded Herbrand pass must refute infinite Ramsey R(3,3) cleanly");
    };
    let imports: Vec<_> = solved
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &falsum, &solved.proof);

    // Part 2: Satisfiable 1-unary-function formula (missing `axb`) must NEVER be proved!
    let prems_sat = [prems[0], prems[1], prems[2], prems[3]];
    let prob_sat = SolverProblem {
        ctx: &ctx,
        goal: &falsum,
        premises: &prems_sat,
        task_mode: SolverTaskMode::Contradiction,
        import_base: 0,
    };
    assert!(
        matches!(solve(&prob_sat, &cfg), SolveOutcome::Incomplete { .. }),
        "satisfiable infinite Ramsey instance must never be proved"
    );
}

#[test]
fn higher_order_step_cannot_pack_its_orbit_into_five_slots() {
    // Each state must occupy a slot. The slots have capacity one, but a state
    // may occupy several. An injective step that reserves the start state
    // produces six different states already at depth five.
    use CanonicalTerm::{And, App, Bound, Eq, Exists, Forall, Global, Imp, Lam, Not, Or};
    let endo = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let rule = CoreType::Arrow(Arc::new(endo.clone()), Arc::new(CoreType::Prop));
    let slot = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 => Some(CoreType::Set), // start
        2 | 3 => Some(rule.clone()),
        4..=8 => Some(slot.clone()),
        _ => None,
    });
    let ctx = ProofContext::root(checked_foundation().unwrap(), gt.clone());
    let app = |f, x| App(Arc::new(f), Arc::new(x));
    let all = |body| Forall(CoreType::Set, Arc::new(body));
    let eq = |a, b| Eq(CoreType::Set, Arc::new(a), Arc::new(b));
    let implies = |a, b| Imp(Arc::new(a), Arc::new(b));
    let define = |symbol, body| {
        let ty = CoreType::Arrow(Arc::new(endo.clone()), Arc::new(CoreType::Prop));
        let rhs = Lam(endo.clone(), Arc::new(body));
        check_closed(&gt, &Eq(ty, Arc::new(Global(symbol)), Arc::new(rhs)))
    };
    // Under the two state binders the step function is bound at index 2.
    let distinct_images = define(
        2,
        all(all(implies(
            Not(Arc::new(eq(Bound(1), Bound(0)))),
            Not(Arc::new(eq(app(Bound(2), Bound(1)), app(Bound(2), Bound(0))))),
        ))),
    );
    let reserves_start = define(3, all(Not(Arc::new(eq(app(Bound(1), Bound(0)), Global(1))))));
    let orbit = check_closed(
        &gt,
        &Exists(
            endo,
            Arc::new(And(
                Arc::new(app(Global(2), Bound(0))),
                Arc::new(app(Global(3), Bound(0))),
            )),
        ),
    );
    let covered = (5..=8).fold(app(Global(4), Bound(0)), |acc, i| {
        Or(Arc::new(acc), Arc::new(app(Global(i), Bound(0))))
    });
    let total = check_closed(&gt, &all(covered));
    let capacity = [4, 5, 6, 7, 8].map(|i| {
        let pair = And(
            Arc::new(app(Global(i), Bound(1))),
            Arc::new(app(Global(i), Bound(0))),
        );
        check_closed(&gt, &all(all(implies(pair, eq(Bound(1), Bound(0))))))
    });
    let facts = [
        ("total", &total),
        ("distinct_images", &distinct_images),
        ("reserves_start", &reserves_start),
        ("orbit", &orbit),
        ("capacity_a", &capacity[0]),
        ("capacity_b", &capacity[1]),
        ("capacity_c", &capacity[2]),
        ("capacity_d", &capacity[3]),
        ("capacity_e", &capacity[4]),
    ];
    let premises = facts.map(|(name, fact)| SolverPremise {
        name,
        fact,
        source: PremiseSource::Imported,
    });
    let goal = check_scoped(&ctx, &CanonicalTerm::Falsum);
    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &premises,
        task_mode: SolverTaskMode::Contradiction,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved) = solve(&problem, &SolverConfig::enabled_default()) else {
        panic!("higher-order reduction and Herbrand grounding must expose a slot collision");
    };
    let imports: Vec<_> = solved
        .used_premises
        .iter()
        .map(|&i| premises[i].fact.clone())
        .collect();
    assert_eq!(imports.len(), premises.len());
    assert_replays(&ctx, &imports, &goal, &solved.proof);
}

#[test]
fn superposition_general_splitting_proves_wide_and_skolem_clauses_and_replays() {
    let foundation = checked_foundation().expect("foundation");
    let p1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let p2 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(p1.clone()));
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 | 2 | 3 | 4 => Some(CoreType::Set), // a, b, c, d
        10 | 11 | 12 | 13 => Some(p2.clone()), // p, q, r, s : Set -> Set -> Prop
        14 => Some(p1.clone()),                // t : Set -> Prop
        _ => None,
    });
    let app1 = |p: u32, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(CanonicalTerm::Global(p)), Arc::new(x))
    };
    let app2 = |p: u32, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(app1(p, x)), Arc::new(y))
    };
    let forall_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let not = |a: CanonicalTerm<u32>| CanonicalTerm::Not(Arc::new(a));
    let or = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Or(Arc::new(a), Arc::new(b))
    };
    // Wide 5-literal 4-variable clause with disconnected variable cliques + Skolem witness:
    //   ∀x y z w. ¬p(x,y) ∨ ¬q(y,z) ∨ ¬r(z,w) ∨ ¬s(x,x) ∨ ∃u. t(u) & s(w, u)
    // Triggers 2 chained choice-free GeneralSplitting steps while keeping `∃u` Skolem in `other_lits`!
    let wide = check_closed(
        &gt,
        &forall_s(forall_s(forall_s(forall_s(or(
            or(
                or(
                    or(
                        not(app2(10, CanonicalTerm::Bound(3), CanonicalTerm::Bound(2))),
                        not(app2(11, CanonicalTerm::Bound(2), CanonicalTerm::Bound(1))),
                    ),
                    not(app2(12, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0))),
                ),
                not(app2(13, CanonicalTerm::Bound(3), CanonicalTerm::Bound(3))),
            ),
            CanonicalTerm::Exists(
                CoreType::Set,
                Arc::new(CanonicalTerm::And(
                    Arc::new(app1(14, CanonicalTerm::Bound(0))),
                    Arc::new(app2(13, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0))),
                )),
            ),
        ))))),
    );
    let f1 = check_closed(&gt, &app2(10, CanonicalTerm::Global(1), CanonicalTerm::Global(2)));
    let f2 = check_closed(&gt, &app2(11, CanonicalTerm::Global(2), CanonicalTerm::Global(3)));
    let f3 = check_closed(&gt, &app2(12, CanonicalTerm::Global(3), CanonicalTerm::Global(4)));
    let f4 = check_closed(&gt, &app2(13, CanonicalTerm::Global(1), CanonicalTerm::Global(1)));
    let prems = [
        SolverPremise { name: "wide", fact: &wide, source: PremiseSource::Imported },
        SolverPremise { name: "f1", fact: &f1, source: PremiseSource::Imported },
        SolverPremise { name: "f2", fact: &f2, source: PremiseSource::Imported },
        SolverPremise { name: "f3", fact: &f3, source: PremiseSource::Imported },
        SolverPremise { name: "f4", fact: &f4, source: PremiseSource::Imported },
    ];
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(
        &ctx,
        &CanonicalTerm::Exists(
            CoreType::Set,
            Arc::new(app2(13, CanonicalTerm::Global(4), CanonicalTerm::Bound(0))),
        ),
    );
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut cfg = only_engine_config("superposition");
    cfg.tier2.enabled = true;
    cfg.budget.max_work = 512; // Force Tier-2 escalation where GeneralSplitting activates!
    let SolveOutcome::Proved(solved) = solve(&prob, &cfg) else {
        panic!("GeneralSplitting on wide Skolemized clause must prove and replay cleanly");
    };
    let imports: Vec<_> = solved
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);
}

#[test]
fn superposition_multi_guard_fsd_unit_contextual_demod_and_bsd_replays() {
    let foundation = checked_foundation().expect("foundation");
    let s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let s2s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2s.clone()));
    let s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 | 2 => Some(CoreType::Set),             // a, b
        10 | 11 | 12 => Some(s2s.clone()),        // f, g, h
        13 => Some(s2s2s.clone()),                // op
        20 | 21 | 22 => Some(s2o.clone()),        // p, q, seed
        _ => None,
    });
    let app1 = |g: u32, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(CanonicalTerm::Global(g)), Arc::new(x))
    };
    let app2 = |g: u32, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(app1(g, x)), Arc::new(y))
    };
    let eq = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(a), Arc::new(b))
    };
    let forall_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let imp = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(a), Arc::new(b))
    };
    let and = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::And(Arc::new(a), Arc::new(b))
    };
    let a = CanonicalTerm::Global(1);
    let b = CanonicalTerm::Global(2);

    // 3-lit multi-guard conditional rewrite: ∀x. (p(x) ∧ q(x)) => f(x) = g(x)
    let cond_fg = check_closed(
        &gt,
        &forall_s(imp(
            and(
                app1(20, CanonicalTerm::Bound(0)),
                app1(21, CanonicalTerm::Bound(0)),
            ),
            eq(
                app1(10, CanonicalTerm::Bound(0)),
                app1(11, CanonicalTerm::Bound(0)),
            ),
        )),
    );
    // 3-lit guarded commutativity (instance-oriented): ∀x y. (p(x) ∧ p(y)) => op(x,y) = op(y,x)
    let cond_comm = check_closed(
        &gt,
        &forall_s(forall_s(imp(
            and(
                app1(20, CanonicalTerm::Bound(1)),
                app1(20, CanonicalTerm::Bound(0)),
            ),
            eq(
                app2(13, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                app2(13, CanonicalTerm::Bound(0), CanonicalTerm::Bound(1)),
            ),
        ))),
    );
    // Delayed unit derivation so BSD is also exercised on already-active clauses:
    let seed_a = check_closed(&gt, &app1(22, a.clone()));
    let seed_to_p = check_closed(
        &gt,
        &forall_s(imp(
            app1(22, CanonicalTerm::Bound(0)),
            app1(20, CanonicalTerm::Bound(0)),
        )),
    );
    let p_to_q = check_closed(
        &gt,
        &forall_s(imp(
            app1(20, CanonicalTerm::Bound(0)),
            app1(21, CanonicalTerm::Bound(0)),
        )),
    );
    let p_to_pg = check_closed(
        &gt,
        &forall_s(imp(
            app1(20, CanonicalTerm::Bound(0)),
            app1(20, app1(11, CanonicalTerm::Bound(0))),
        )),
    );
    let p_b = check_closed(&gt, &app1(20, b.clone()));
    let prems = [
        SolverPremise { name: "cond_fg", fact: &cond_fg, source: PremiseSource::Imported },
        SolverPremise { name: "cond_comm", fact: &cond_comm, source: PremiseSource::Imported },
        SolverPremise { name: "seed_a", fact: &seed_a, source: PremiseSource::Imported },
        SolverPremise { name: "seed_to_p", fact: &seed_to_p, source: PremiseSource::Imported },
        SolverPremise { name: "p_to_q", fact: &p_to_q, source: PremiseSource::Imported },
        SolverPremise { name: "p_to_pg", fact: &p_to_pg, source: PremiseSource::Imported },
        SolverPremise { name: "p_b", fact: &p_b, source: PremiseSource::Imported },
    ];
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(
        &ctx,
        &eq(
            app1(12, app2(13, app1(10, a.clone()), b.clone())),
            app1(12, app2(13, b, app1(11, a))),
        ),
    );
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut cfg = only_engine_config("superposition");
    cfg.tier2.enabled = true;
    let SolveOutcome::Proved(solved) = solve(&prob, &cfg) else {
        panic!("Multi-guard contextual FSD + guarded commutativity + BSD must prove and replay");
    };
    let imports: Vec<_> = solved
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);
}

#[test]
fn goal_split_backchain_imp_induction_with_permuted_quantifiers_replays() {
    let foundation = checked_foundation().expect("foundation");
    let s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let s2s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2o.clone()));
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 => Some(CoreType::Set),          // z
        2 => Some(s2s.clone()),            // s
        10 | 11 | 12 => Some(s2o.clone()), // nat, q, r
        13 => Some(s2s2o.clone()),         // p : Set -> Set -> Prop
        _ => None,
    });
    let app1 = |g: u32, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(CanonicalTerm::Global(g)), Arc::new(x))
    };
    let app2 = |g: u32, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(app1(g, x)), Arc::new(y))
    };
    let eq = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(a), Arc::new(b))
    };
    let forall_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let exists_s = |b: CanonicalTerm<u32>| CanonicalTerm::Exists(CoreType::Set, Arc::new(b));
    let imp = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(a), Arc::new(b))
    };
    let and = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::And(Arc::new(a), Arc::new(b))
    };
    let or = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Or(Arc::new(a), Arc::new(b))
    };
    let z = CanonicalTerm::Global(1);

    // Base + Step lemmas:
    let base_ax = check_closed(
        &gt,
        &forall_s(imp(
            app1(11, CanonicalTerm::Bound(0)),
            app2(13, z.clone(), CanonicalTerm::Bound(0)),
        )),
    );
    let step_ax = check_closed(
        &gt,
        &forall_s(forall_s(imp(
            and(
                app1(10, CanonicalTerm::Bound(1)),
                app2(13, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
            ),
            app2(
                13,
                app1(2, CanonicalTerm::Bound(1)),
                CanonicalTerm::Bound(0),
            ),
        ))),
    );
    // Closed induction premise `ANT => CONCL` where `CONCL` has nested `∀x. nat(x) => ∀y. (q(y) ∧ r(y)) => p(x, y)`
    // while the goal has prenex-permuted `∀x y. (nat(x) ∧ r(y) ∧ q(y)) => p(x, y)`:
    let prop_for = |x_idx: usize| {
        forall_s(imp(
            and(
                app1(11, CanonicalTerm::Bound(0)),
                app1(12, CanonicalTerm::Bound(0)),
            ),
            app2(13, CanonicalTerm::Bound(x_idx + 1), CanonicalTerm::Bound(0)),
        ))
    };
    let ant = forall_s(imp(
        or(
            exists_s(and(
                and(
                    eq(CanonicalTerm::Bound(1), app1(2, CanonicalTerm::Bound(0))),
                    app1(10, CanonicalTerm::Bound(0)),
                ),
                prop_for(0),
            )),
            eq(CanonicalTerm::Bound(0), z),
        ),
        prop_for(0),
    ));
    let concl = forall_s(imp(app1(10, CanonicalTerm::Bound(0)), prop_for(0)));
    let ind_prem = check_closed(&gt, &imp(ant, concl));
    let prems = [
        SolverPremise { name: "base_ax", fact: &base_ax, source: PremiseSource::Imported },
        SolverPremise { name: "step_ax", fact: &step_ax, source: PremiseSource::Imported },
        SolverPremise { name: "ind_prem", fact: &ind_prem, source: PremiseSource::Imported },
    ];
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(
        &ctx,
        &forall_s(forall_s(imp(
            and(
                and(
                    app1(10, CanonicalTerm::Bound(1)),
                    app1(12, CanonicalTerm::Bound(0)),
                ),
                app1(11, CanonicalTerm::Bound(0)),
            ),
            app2(13, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
        ))),
    );
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut tracker = crate::engines::BudgetTracker::new_tier2(SolverBudget {
        max_work: 32_768,
        max_clauses: 4096,
        max_proof_nodes: 32_768,
    });
    let mut rec = ProofReconstructor::new(&ctx, &prems, 0, 32_768);
    let crate::engines::EngineResult::Proved { proof, .. } =
        crate::engines::goal_split::run(&prob, &mut tracker, &mut rec)
    else {
        panic!(
            "goal_split top-level ANT => CONCL backchain with permuted quantifiers must prove (rej={:?})",
            rec.rejection()
        );
    };
    assert!(rec.rejection().is_none());
    let imports: Vec<_> = rec
        .into_used_premises()
        .into_iter()
        .map(|ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &proof);
}

#[test]
fn goal_split_backchain_usize_max_and_budget_floor_and_clause_accounting() {
    let foundation = checked_foundation().expect("foundation");
    let s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let s2s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2o.clone()));
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 => Some(CoreType::Set),          // a
        2 => Some(s2s.clone()),            // f
        10 | 11 | 12 => Some(s2o.clone()), // q, r, unprov
        13 => Some(s2s2o.clone()),         // p : Set -> Set -> Prop
        _ => None,
    });
    let app1 = |g: u32, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(CanonicalTerm::Global(g)), Arc::new(x))
    };
    let app2 = |g: u32, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(app1(g, x)), Arc::new(y))
    };
    let a = CanonicalTerm::Global(1);
    let forall_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let imp = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(x), Arc::new(y))
    };
    let and = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::And(Arc::new(x), Arc::new(y))
    };
    let or = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Or(Arc::new(x), Arc::new(y))
    };

    // Nested-quantifier conclusion that requires Tier-1 `superposition` in `prove_concl_entails_goal`:
    //   concl = ∀x. q(x) => ∀y. r(y) => p(x, y)
    //   goal  = ∀x y. (r(y) ∧ q(x)) => p(x, y)
    let concl = forall_s(imp(
        app1(10, CanonicalTerm::Bound(0)),
        forall_s(imp(
            app1(11, CanonicalTerm::Bound(0)),
            app2(13, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
        )),
    ));
    let goal_term = forall_s(forall_s(imp(
        and(
            app1(11, CanonicalTerm::Bound(0)),
            app1(10, CanonicalTerm::Bound(1)),
        ),
        app2(13, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
    )));
    // Decoy backchain premises whose antecedents are unprovable and generate non-trivial FO clauses
    // via `unprov(x) => unprov(f(x))`:
    let decoy1 = check_closed(
        &gt,
        &imp(
            and(app1(12, app1(2, a.clone())), app1(12, a.clone())),
            concl.clone(),
        ),
    );
    let decoy2 = check_closed(
        &gt,
        &imp(
            or(app1(12, app1(2, a.clone())), app1(12, a.clone())),
            concl.clone(),
        ),
    );
    let loop_ax = check_closed(
        &gt,
        &forall_s(imp(
            app1(12, CanonicalTerm::Bound(0)),
            app1(12, app1(2, CanonicalTerm::Bound(0))),
        )),
    );
    let direct_p = check_closed(
        &gt,
        &forall_s(forall_s(imp(
            app1(10, CanonicalTerm::Bound(1)),
            app2(13, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
        ))),
    );
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(&ctx, &goal_term);

    // 1. Machine-limit `usize::MAX` must never overflow in `try_backchain_imp`, and normal
    // fallback must still prove the goal after both decoys fail.
    let prems = [
        SolverPremise { name: "decoy1", fact: &decoy1, source: PremiseSource::Imported },
        SolverPremise { name: "decoy2", fact: &decoy2, source: PremiseSource::Imported },
        SolverPremise { name: "loop_ax", fact: &loop_ax, source: PremiseSource::Imported },
        SolverPremise { name: "direct_p", fact: &direct_p, source: PremiseSource::Imported },
    ];
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut max_tracker = crate::engines::BudgetTracker::new_tier2(SolverBudget {
        max_work: usize::MAX,
        max_clauses: 4096,
        max_proof_nodes: 16_384,
    });
    let mut max_rec = ProofReconstructor::new(&ctx, &prems, 0, 16_384);
    let crate::engines::EngineResult::Proved { proof, .. } =
        crate::engines::goal_split::run(&prob, &mut max_tracker, &mut max_rec)
    else {
        panic!("backchain miss at usize::MAX must fall back cleanly without overflow");
    };
    let imports: Vec<_> = max_rec
        .into_used_premises()
        .into_iter()
        .map(|ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &proof);

    // 2. On an unprovable goal with 2 decoy backchain premises requiring Tier-1 superposition
    // entailment checks, spent work and generated clauses from backchain misses must be reported.
    let unsat_prems = [
        SolverPremise { name: "decoy1", fact: &decoy1, source: PremiseSource::Imported },
        SolverPremise { name: "decoy2", fact: &decoy2, source: PremiseSource::Imported },
        SolverPremise { name: "loop_ax", fact: &loop_ax, source: PremiseSource::Imported },
    ];
    let unsat_prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &unsat_prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut floor_tracker = crate::engines::BudgetTracker::new_tier2(SolverBudget {
        max_work: 8192,
        max_clauses: 4096,
        max_proof_nodes: 16_384,
    });
    let mut floor_rec = ProofReconstructor::new(&ctx, &unsat_prems, 0, 16_384);
    let res = crate::engines::goal_split::run(&unsat_prob, &mut floor_tracker, &mut floor_rec);
    match res {
        crate::engines::EngineResult::Incomplete {
            reason,
            work_used,
            clauses_generated,
        } => {
            assert!(!reason.is_rejected());
            assert!(work_used > 0, "miss work must be accounted");
            assert!(
                clauses_generated > 0,
                "clauses from backchain misses (including run_tier1_capped) must be accounted"
            );
            assert!(work_used <= 8192, "backchain must never exceed total budget");
        }
        other => panic!("unprovable decoy problem must not be proved, got {other:?}"),
    }
}

#[test]
fn goal_split_ctor_exhaustion_proves_three_way_case_split_with_ho_aux_and_replays() {
    // Models a Coq `Z.mul_eq_0`-style non-recursive datatype with explicit sort guards
    // (`g_Z(x) => x = Z0 ∨ (∃p. g_Pos(p) ∧ x = Zpos(p)) ∨ (∃p. g_Pos(p) ∧ x = Zneg(p))`)
    // alongside an auxiliary higher-order induction premise (`Pos_ind`), verifying:
    // 1. `should_attempt_tier2_ctor` returns `true` for the non-recursive `Z` schema (and `false`
    //    for a recursive `nat` schema `g_nat(x) => x = O ∨ ∃k. g_nat(k) ∧ x = S(k)`),
    // 2. Tier-2 dispatches directly to `goal_split` (`solved.engine == "goal_split"`),
    // 3. `DisjSource::CtorExhaustion` + pure-FO leaf fast path prove and replay with 0 rejections.
    let foundation = checked_foundation().expect("foundation");
    let s = CoreType::Set;
    let s2s = CoreType::arrow(s.clone(), s.clone());
    let s2s2s = CoreType::arrow(s.clone(), s2s.clone());
    let s2o = CoreType::arrow(s.clone(), CoreType::Prop);
    let ho_ind_ty = CoreType::arrow(s2o.clone(), CoreType::Prop);
    let s2s_c = s2s.clone();
    let s2s2s_c = s2s2s.clone();
    let s2o_c = s2o.clone();
    let ho_ind_c = ho_ind_ty.clone();
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        10 => Some(CoreType::Set),    // Z0
        11 => Some(s2s_c.clone()),    // Zpos
        12 => Some(s2s_c.clone()),    // Zneg
        13 => Some(s2s2s_c.clone()),  // mul
        14 => Some(s2s2s_c.clone()),  // pmul
        15 => Some(ho_ind_c.clone()), // Pos_ind (aux HO)
        16 => Some(s2o_c.clone()),    // g_Z
        17 => Some(s2o_c.clone()),    // g_Pos
        _ => None,
    });
    let app1 = |f: u32, a: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(CanonicalTerm::Global(f)), Arc::new(a))
    };
    let app2 = |f: u32, a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(app1(f, a)), Arc::new(b))
    };
    let eq_s = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(a), Arc::new(b))
    };
    let and = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::And(Arc::new(a), Arc::new(b))
    };
    let or = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Or(Arc::new(a), Arc::new(b))
    };
    let imp = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(a), Arc::new(b))
    };
    let not = |a: CanonicalTerm<u32>| CanonicalTerm::Not(Arc::new(a));
    let fa_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let ex_s = |b: CanonicalTerm<u32>| CanonicalTerm::Exists(CoreType::Set, Arc::new(b));
    let z0 = CanonicalTerm::Global(10);

    let z_exhaust = check_closed(
        &gt,
        &fa_s(imp(
            app1(16, CanonicalTerm::Bound(0)),
            or(
                eq_s(CanonicalTerm::Bound(0), z0.clone()),
                or(
                    ex_s(and(
                        app1(17, CanonicalTerm::Bound(0)),
                        eq_s(CanonicalTerm::Bound(1), app1(11, CanonicalTerm::Bound(0))),
                    )),
                    ex_s(and(
                        app1(17, CanonicalTerm::Bound(0)),
                        eq_s(CanonicalTerm::Bound(1), app1(12, CanonicalTerm::Bound(0))),
                    )),
                ),
            ),
        )),
    );
    let mul_0_l = check_closed(&gt, &fa_s(eq_s(app2(13, z0.clone(), CanonicalTerm::Bound(0)), z0.clone())));
    let mul_0_r = check_closed(&gt, &fa_s(eq_s(app2(13, CanonicalTerm::Bound(0), z0.clone()), z0.clone())));
    let mul_pp = check_closed(
        &gt,
        &fa_s(fa_s(eq_s(
            app2(13, app1(11, CanonicalTerm::Bound(1)), app1(11, CanonicalTerm::Bound(0))),
            app1(11, app2(14, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0))),
        ))),
    );
    let mul_pn = check_closed(
        &gt,
        &fa_s(fa_s(eq_s(
            app2(13, app1(11, CanonicalTerm::Bound(1)), app1(12, CanonicalTerm::Bound(0))),
            app1(12, app2(14, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0))),
        ))),
    );
    let mul_np = check_closed(
        &gt,
        &fa_s(fa_s(eq_s(
            app2(13, app1(12, CanonicalTerm::Bound(1)), app1(11, CanonicalTerm::Bound(0))),
            app1(12, app2(14, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0))),
        ))),
    );
    let mul_nn = check_closed(
        &gt,
        &fa_s(fa_s(eq_s(
            app2(13, app1(12, CanonicalTerm::Bound(1)), app1(12, CanonicalTerm::Bound(0))),
            app1(11, app2(14, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0))),
        ))),
    );
    let disj_pos = check_closed(&gt, &fa_s(not(eq_s(app1(11, CanonicalTerm::Bound(0)), z0.clone()))));
    let disj_neg = check_closed(&gt, &fa_s(not(eq_s(app1(12, CanonicalTerm::Bound(0)), z0.clone()))));
    let aux_ho = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            s2o,
            Arc::new(imp(
                app1(15, CanonicalTerm::Bound(0)),
                fa_s(CanonicalTerm::App(
                    Arc::new(CanonicalTerm::Bound(1)),
                    Arc::new(CanonicalTerm::Bound(0)),
                )),
            )),
        ),
    );

    let prems = [
        SolverPremise { name: "z_exhaust", fact: &z_exhaust, source: PremiseSource::Imported },
        SolverPremise { name: "mul_0_l", fact: &mul_0_l, source: PremiseSource::Imported },
        SolverPremise { name: "mul_0_r", fact: &mul_0_r, source: PremiseSource::Imported },
        SolverPremise { name: "mul_pp", fact: &mul_pp, source: PremiseSource::Imported },
        SolverPremise { name: "mul_pn", fact: &mul_pn, source: PremiseSource::Imported },
        SolverPremise { name: "mul_np", fact: &mul_np, source: PremiseSource::Imported },
        SolverPremise { name: "mul_nn", fact: &mul_nn, source: PremiseSource::Imported },
        SolverPremise { name: "disj_pos", fact: &disj_pos, source: PremiseSource::Imported },
        SolverPremise { name: "disj_neg", fact: &disj_neg, source: PremiseSource::Imported },
        SolverPremise { name: "aux_ho", fact: &aux_ho, source: PremiseSource::Imported },
    ];
    let ctx = ProofContext::root(foundation, gt.clone());
    let goal_term = fa_s(imp(
        app1(16, CanonicalTerm::Bound(0)),
        fa_s(imp(
            app1(16, CanonicalTerm::Bound(0)),
            imp(
                eq_s(app2(13, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)), z0.clone()),
                or(
                    eq_s(CanonicalTerm::Bound(1), z0.clone()),
                    eq_s(CanonicalTerm::Bound(0), z0.clone()),
                ),
            ),
        )),
    ));
    let goal = check_scoped(&ctx, &goal_term);
    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert!(crate::engines::ho_reduce::has_ho_features(&problem));
    assert!(
        crate::engines::goal_split::should_attempt_tier2_ctor(&problem),
        "non-recursive guarded Z exhaustion must trigger Tier-2 goal_split before ho_reduce"
    );
    assert_eq!(
        crate::strategy::Pass::select(&problem, true).name,
        crate::engines::goal_split::ENGINE_NAME,
        "Tier-2 Pass::select must dispatch non-recursive Z exhaustion to goal_split before ho_reduce"
    );
    let mut t2_tracker = crate::engines::BudgetTracker::new_tier2(SolverBudget {
        max_work: 65_536,
        max_clauses: 8192,
        max_proof_nodes: 65_536,
    });
    let mut rec = ProofReconstructor::new(&ctx, &prems, 0, 65_536);
    let crate::engines::EngineResult::Proved { proof, .. } =
        crate::engines::goal_split::run(&problem, &mut t2_tracker, &mut rec)
    else {
        panic!(
            "Tier-2 goal_split CtorExhaustion + FO leaf fast path must prove (rej={:?})",
            rec.rejection()
        );
    };
    assert!(rec.rejection().is_none());
    let imports: Vec<_> = rec
        .into_used_premises()
        .into_iter()
        .map(|ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &proof);

    // Negative check: a recursive datatype schema (`g_Z(x) => x = Z0 ∨ ∃k. g_Z(k) ∧ x = Zpos(k)`)
    // must NOT trigger `should_attempt_tier2_ctor` (so structural induction is never starved).
    let rec_exhaust = check_closed(
        &gt,
        &fa_s(imp(
            app1(16, CanonicalTerm::Bound(0)),
            or(
                eq_s(CanonicalTerm::Bound(0), z0),
                ex_s(and(
                    app1(16, CanonicalTerm::Bound(0)),
                    eq_s(CanonicalTerm::Bound(1), app1(11, CanonicalTerm::Bound(0))),
                )),
            ),
        )),
    );
    let rec_prems = [
        SolverPremise { name: "rec_exhaust", fact: &rec_exhaust, source: PremiseSource::Imported },
        SolverPremise { name: "mul_0_l", fact: &mul_0_l, source: PremiseSource::Imported },
        SolverPremise { name: "mul_pp", fact: &mul_pp, source: PremiseSource::Imported },
    ];
    let rec_problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &rec_prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert!(
        !crate::engines::goal_split::should_attempt_tier2_ctor(&rec_problem),
        "recursive datatype exhaustion must never bypass HO induction via should_attempt_tier2_ctor"
    );
}

#[test]
fn superposition_deep_conjunction_split_past_ho_siblings_and_replays() {
    let foundation = checked_foundation().expect("foundation");
    let s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let s2s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2o.clone()));
    let ho_ty = CoreType::Arrow(Arc::new(s2s.clone()), Arc::new(CoreType::Prop));
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 | 2 => Some(CoreType::Set),      // a, b
        3 | 4 => Some(s2o.clone()),        // g, p
        5 => Some(ho_ty.clone()),          // H : (Set->Set)->Prop
        6 | 7 => Some(CoreType::Prop),     // q0, q1
        8 | 9 => Some(s2s2o.clone()),      // r, q_bin : Set->Set->Prop
        _ => None,
    });
    let app1 = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(x))
    };
    let and = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::And(Arc::new(a), Arc::new(b))
    };
    let eq_s = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(a), Arc::new(b))
    };
    let eq_o = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Prop, Arc::new(a), Arc::new(b))
    };
    let imp = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(a), Arc::new(b))
    };
    let ho_leaf = CanonicalTerm::Forall(
        CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set)),
        Arc::new(app1(CanonicalTerm::Global(5), CanonicalTerm::Bound(0))),
    );
    // Deeply nested left-leaning conjunction mixing HO-quantified leaves with buried FO
    // leaves (`g(a)`, `∀x. g(x) => x = b`, `q0 <=> p(b)`, `q0`) at depths 5..6 — well past
    // the old 1-level `And` fallback!
    let leaf1 = app1(CanonicalTerm::Global(3), CanonicalTerm::Global(1));
    let leaf2 = CanonicalTerm::Forall(
        CoreType::Set,
        Arc::new(imp(
            app1(CanonicalTerm::Global(3), CanonicalTerm::Bound(0)),
            eq_s(CanonicalTerm::Bound(0), CanonicalTerm::Global(2)),
        )),
    );
    let leaf3 = eq_o(
        CanonicalTerm::Global(6),
        app1(CanonicalTerm::Global(4), CanonicalTerm::Global(2)),
    );
    let leaf4 = CanonicalTerm::Global(6);
    let mut bundle = leaf1;
    bundle = and(bundle, ho_leaf.clone());
    bundle = and(bundle, leaf2);
    bundle = and(bundle, ho_leaf.clone());
    bundle = and(bundle, leaf3);
    bundle = and(bundle, leaf4);
    bundle = and(bundle, ho_leaf);
    let bundled_fact = check_closed(&gt, &bundle);
    let prems = [SolverPremise {
        name: "bundle",
        fact: &bundled_fact,
        source: PremiseSource::Imported,
    }];
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(&ctx, &app1(CanonicalTerm::Global(4), CanonicalTerm::Global(1)));
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let cfg = only_engine_config("superposition");
    let SolveOutcome::Proved(solved) = solve(&prob, &cfg) else {
        panic!("deep recursive And splitting must extract FO conjuncts buried past HO siblings");
    };
    let imports: Vec<_> = solved
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);

    // Also exercise `outer_tys != [] && conj_path != [] && leaf_tys != []` with a buried
    // biconditional leaf whose `Part::Whole` exceeds `MAX_CLAUSES_PER_FORMULA` (33 conjuncts)
    // so only `Part::Direction` (backward) succeeds and replays cleanly!
    let app2 = |head: u32, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        app1(app1(CanonicalTerm::Global(head), x), y)
    };
    let q_xy = app2(9, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0));
    let mut big_conj = q_xy.clone();
    for _ in 0..32 {
        big_conj = and(big_conj, q_xy.clone());
    }
    let lam_leaf = eq_s(
        app1(
            CanonicalTerm::Lam(CoreType::Set, Arc::new(CanonicalTerm::Bound(0))),
            CanonicalTerm::Bound(0),
        ),
        CanonicalTerm::Bound(0),
    );
    let inner_iff_leaf = CanonicalTerm::Forall(
        CoreType::Set,
        Arc::new(eq_o(
            app2(8, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
            big_conj,
        )),
    );
    let outer_bundled = CanonicalTerm::Forall(
        CoreType::Set,
        Arc::new(and(lam_leaf, inner_iff_leaf)),
    );
    let outer_bundled_fact = check_closed(ctx.global_typing(), &outer_bundled);
    let q_ab_fact = check_closed(
        ctx.global_typing(),
        &app2(9, CanonicalTerm::Global(1), CanonicalTerm::Global(2)),
    );
    let prems2 = [
        SolverPremise {
            name: "outer_bundle",
            fact: &outer_bundled_fact,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "q_ab",
            fact: &q_ab_fact,
            source: PremiseSource::Imported,
        },
    ];
    let goal2 = check_scoped(&ctx, &app2(8, CanonicalTerm::Global(1), CanonicalTerm::Global(2)));
    let prob2 = SolverProblem {
        ctx: &ctx,
        goal: &goal2,
        premises: &prems2,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved2) = solve(&prob2, &cfg) else {
        panic!("outer_tys + conj_path + leaf_tys Part::Direction fallback must prove cleanly");
    };
    let imports2: Vec<_> = solved2
        .used_premises
        .iter()
        .map(|&ix| prems2[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports2, &goal2, &solved2.proof);
}

#[test]
fn without_guarded_cong_filters_syntactic_cong_flood_and_preserves_fallback() {
    let foundation = checked_foundation().expect("foundation");
    let s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let ho_pred = CoreType::Arrow(Arc::new(s2s.clone()), Arc::new(CoreType::Prop));
    let s2s_c = s2s.clone();
    let s2o_c = s2o.clone();
    let ho_pred_c = ho_pred.clone();
    let ho_bin_pred = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(ho_pred.clone()));
    let ho_bin_pred_c = ho_bin_pred.clone();
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 => Some(s2o_c.clone()),         // g : Set -> Prop
        2 | 3 => Some(s2s_c.clone()),     // f1, f2 : Set -> Set
        10..=15 => Some(ho_pred_c.clone()), // H0..H5 : (Set->Set) -> Prop
        16 => Some(ho_bin_pred_c.clone()), // H_bin : Set -> (Set->Set) -> Prop
        20 | 21 => Some(CoreType::Prop),  // p, q
        _ => None,
    });
    let app1 = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(x))
    };
    let imp = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(a), Arc::new(b))
    };
    let fa_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let eq_s = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(a), Arc::new(b))
    };
    let eq_o = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Prop, Arc::new(a), Arc::new(b))
    };
    let mk_cong = |h_id: u32| {
        let g_fn = |f_idx: usize| {
            fa_s(imp(
                app1(CanonicalTerm::Global(1), CanonicalTerm::Bound(0)),
                app1(
                    CanonicalTerm::Global(1),
                    app1(CanonicalTerm::Bound(f_idx + 1), CanonicalTerm::Bound(0)),
                ),
            ))
        };
        let ext = fa_s(imp(
            app1(CanonicalTerm::Global(1), CanonicalTerm::Bound(0)),
            eq_s(
                app1(CanonicalTerm::Bound(2), CanonicalTerm::Bound(0)),
                app1(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
            ),
        ));
        CanonicalTerm::Forall(
            s2s.clone(),
            Arc::new(CanonicalTerm::Forall(
                s2s.clone(),
                Arc::new(imp(
                    g_fn(1),
                    imp(
                        g_fn(0),
                        imp(
                            ext,
                            eq_o(
                                app1(CanonicalTerm::Global(h_id), CanonicalTerm::Bound(1)),
                                app1(CanonicalTerm::Global(h_id), CanonicalTerm::Bound(0)),
                            ),
                        ),
                    ),
                )),
            )),
        )
    };
    let cong_facts: Vec<_> = (10..=15)
        .map(|h| check_closed(&gt, &mk_cong(h)))
        .collect();
    for cf in &cong_facts {
        assert!(crate::engines::ho_reduce::is_guarded_ho_cong_axiom(
            cf.term()
        ));
    }
    // Interleaved `Forall`/`Imp` guarded congruence axiom must ALSO be detected:
    // `∀x:Set. g(x) => ∀F:(Set->Set). g(F) => ∀G:(Set->Set). g(G) => (∀e:Set. g(e) => F e = G e) => H_bin x F = H_bin x G`
    let g_fn_at0 = fa_s(imp(
        app1(CanonicalTerm::Global(1), CanonicalTerm::Bound(0)),
        app1(
            CanonicalTerm::Global(1),
            app1(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
        ),
    ));
    let interleaved_cong = check_closed(
        &gt,
        &fa_s(imp(
            app1(CanonicalTerm::Global(1), CanonicalTerm::Bound(0)),
            CanonicalTerm::Forall(
                s2s.clone(),
                Arc::new(imp(
                    g_fn_at0.clone(),
                    CanonicalTerm::Forall(
                        s2s.clone(),
                        Arc::new(imp(
                            g_fn_at0,
                            imp(
                                fa_s(imp(
                                    app1(CanonicalTerm::Global(1), CanonicalTerm::Bound(0)),
                                    eq_s(
                                        app1(CanonicalTerm::Bound(2), CanonicalTerm::Bound(0)),
                                        app1(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                                    ),
                                )),
                                eq_o(
                                    app1(
                                        app1(CanonicalTerm::Global(16), CanonicalTerm::Bound(2)),
                                        CanonicalTerm::Bound(1),
                                    ),
                                    app1(
                                        app1(CanonicalTerm::Global(16), CanonicalTerm::Bound(2)),
                                        CanonicalTerm::Bound(0),
                                    ),
                                ),
                            ),
                        )),
                    ),
                )),
            ),
        )),
    );
    assert!(
        crate::engines::ho_reduce::is_guarded_ho_cong_axiom(interleaved_cong.term()),
        "interleaved Forall/Imp guarded congruence axiom must be detected"
    );
    // Non-congruence HO implication must NOT be flagged by `is_guarded_ho_cong_axiom`.
    let non_cong = CanonicalTerm::Forall(
        s2s.clone(),
        Arc::new(imp(
            app1(CanonicalTerm::Global(10), CanonicalTerm::Bound(0)),
            app1(CanonicalTerm::Global(11), CanonicalTerm::Bound(0)),
        )),
    );
    assert!(!crate::engines::ho_reduce::is_guarded_ho_cong_axiom(&non_cong));

    let g_f1 = check_closed(
        &gt,
        &fa_s(imp(
            app1(CanonicalTerm::Global(1), CanonicalTerm::Bound(0)),
            app1(
                CanonicalTerm::Global(1),
                app1(CanonicalTerm::Global(2), CanonicalTerm::Bound(0)),
            ),
        )),
    );
    let g_f2 = check_closed(
        &gt,
        &fa_s(imp(
            app1(CanonicalTerm::Global(1), CanonicalTerm::Bound(0)),
            app1(
                CanonicalTerm::Global(1),
                app1(CanonicalTerm::Global(3), CanonicalTerm::Bound(0)),
            ),
        )),
    );
    let f1_eq_f2 = check_closed(
        &gt,
        &fa_s(imp(
            app1(CanonicalTerm::Global(1), CanonicalTerm::Bound(0)),
            eq_s(
                app1(CanonicalTerm::Global(2), CanonicalTerm::Bound(0)),
                app1(CanonicalTerm::Global(3), CanonicalTerm::Bound(0)),
            ),
        )),
    );
    let h10_f1 = check_closed(
        &gt,
        &app1(CanonicalTerm::Global(10), CanonicalTerm::Global(2)),
    );
    let p_imp_q = check_closed(&gt, &imp(CanonicalTerm::Global(20), CanonicalTerm::Global(21)));
    let p_fact = check_closed(&gt, &CanonicalTerm::Global(20));

    let mut prems: Vec<SolverPremise<'_, u32>> = cong_facts
        .iter()
        .map(|f| SolverPremise {
            name: "cong",
            fact: f,
            source: PremiseSource::Imported,
        })
        .collect();
    prems.push(SolverPremise { name: "g_f1", fact: &g_f1, source: PremiseSource::Imported });
    prems.push(SolverPremise { name: "g_f2", fact: &g_f2, source: PremiseSource::Imported });
    prems.push(SolverPremise { name: "ext", fact: &f1_eq_f2, source: PremiseSource::Imported });
    prems.push(SolverPremise { name: "h10_f1", fact: &h10_f1, source: PremiseSource::Imported });
    prems.push(SolverPremise { name: "p_imp_q", fact: &p_imp_q, source: PremiseSource::Imported });
    prems.push(SolverPremise { name: "p", fact: &p_fact, source: PremiseSource::Imported });

    let ctx = ProofContext::root(foundation, gt);
    // 1. Direct `without_guarded_cong` probe proves `q` cleanly and restores exact premise slots.
    let goal_q = check_scoped(&ctx, &CanonicalTerm::Global(21));
    let prob_q = SolverProblem {
        ctx: &ctx,
        goal: &goal_q,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut t2 = crate::engines::BudgetTracker::new_tier2(SolverBudget {
        max_work: 32_768,
        max_clauses: 4_096,
        max_proof_nodes: 32_768,
    });
    let mut totals = crate::SolveStats::default();
    let solved_q = crate::strategy::without_guarded_cong(&prob_q, &mut t2, 32_768, &mut totals)
        .expect("without_guarded_cong must prove goal independent of cong flood");
    let imports_q: Vec<_> = solved_q
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports_q, &goal_q, &solved_q.proof);

    // 2. Goal that genuinely NEEDS `cong_10` still proves via full-premise fallback!
    let goal_h10_f2 = check_scoped(
        &ctx,
        &app1(CanonicalTerm::Global(10), CanonicalTerm::Global(3)),
    );
    let prob_cong = SolverProblem {
        ctx: &ctx,
        goal: &goal_h10_f2,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved_cong) = solve(&prob_cong, &SolverConfig::enabled_default())
    else {
        panic!("full fallback must preserve completeness when a cong axiom is genuinely required");
    };
    let imports_cong: Vec<_> = solved_cong
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports_cong, &goal_h10_f2, &solved_cong.proof);
}

#[test]
fn goal_split_local_var_eq_subst_and_conjunctive_backchain_replay() {
    let foundation = checked_foundation().expect("foundation");
    let s1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let s2 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s1.clone()));
    let p1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    // 1: nil:Set, 2: cons:Set->Set->Set, 3: lh:Set->Set, 4: z:Set, 5: s:Set->Set,
    // 6: app:Set->Set->Set, 7: plus:Set->Set->Set, 8: tag:Set->Prop, 9: ok:Set->Prop
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 | 4 => Some(CoreType::Set),
        3 | 5 => Some(s1.clone()),
        2 | 6 | 7 => Some(s2.clone()),
        8 | 9 => Some(p1.clone()),
        _ => None,
    });
    let app1 = |f: CanonicalTerm<u32>, a: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(a))
    };
    let app2 = |f: CanonicalTerm<u32>, a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        app1(app1(f, a), b)
    };
    let eq_s = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(a), Arc::new(b))
    };
    let fa_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let ex_s = |b: CanonicalTerm<u32>| CanonicalTerm::Exists(CoreType::Set, Arc::new(b));
    let imp = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(a), Arc::new(b))
    };
    let and = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::And(Arc::new(a), Arc::new(b))
    };
    let or = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Or(Arc::new(a), Arc::new(b))
    };

    let nil = CanonicalTerm::Global(1);
    let cons = CanonicalTerm::Global(2);
    let lh = CanonicalTerm::Global(3);
    let z = CanonicalTerm::Global(4);
    let suc = CanonicalTerm::Global(5);
    let app = CanonicalTerm::Global(6);
    let plus = CanonicalTerm::Global(7);
    let tag = CanonicalTerm::Global(8);
    let ok = CanonicalTerm::Global(9);

    // Rewrite axioms for `lh`, `app`, `plus`, plus a hypothesis-rewriting axiom `tag(cons(x,xs)) => ok(cons(x,xs))`
    // and `tag(nil) => ok(nil)`.
    let ax_lh_nil = check_closed(&gt, &eq_s(app1(lh.clone(), nil.clone()), z.clone()));
    let ax_lh_cons = check_closed(
        &gt,
        &fa_s(fa_s(eq_s(
            app1(
                lh.clone(),
                app2(cons.clone(), CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
            ),
            app1(suc.clone(), app1(lh.clone(), CanonicalTerm::Bound(0))),
        ))),
    );
    let ax_app_nil = check_closed(
        &gt,
        &fa_s(eq_s(
            app2(app.clone(), nil.clone(), CanonicalTerm::Bound(0)),
            CanonicalTerm::Bound(0),
        )),
    );
    let ax_app_cons = check_closed(
        &gt,
        &fa_s(fa_s(fa_s(eq_s(
            app2(
                app.clone(),
                app2(cons.clone(), CanonicalTerm::Bound(2), CanonicalTerm::Bound(1)),
                CanonicalTerm::Bound(0),
            ),
            app2(
                cons.clone(),
                CanonicalTerm::Bound(2),
                app2(app.clone(), CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
            ),
        )))),
    );
    let ax_plus_z = check_closed(
        &gt,
        &fa_s(eq_s(
            app2(plus.clone(), z.clone(), CanonicalTerm::Bound(0)),
            CanonicalTerm::Bound(0),
        )),
    );
    let ax_plus_s = check_closed(
        &gt,
        &fa_s(fa_s(eq_s(
            app2(
                plus.clone(),
                app1(suc.clone(), CanonicalTerm::Bound(1)),
                CanonicalTerm::Bound(0),
            ),
            app1(
                suc.clone(),
                app2(plus.clone(), CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
            ),
        ))),
    );
    let ax_tag_nil = check_closed(
        &gt,
        &imp(app1(tag.clone(), nil.clone()), app1(ok.clone(), nil.clone())),
    );
    let ax_tag_cons = check_closed(
        &gt,
        &fa_s(fa_s(imp(
            app1(
                tag.clone(),
                app2(cons.clone(), CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
            ),
            app1(
                ok.clone(),
                app2(cons.clone(), CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
            ),
        ))),
    );

    // Goal property P(l1): ∀l2. lh(app(l1, l2)) = plus(lh(l1), lh(l2))
    let prop_p = |l1: CanonicalTerm<u32>| {
        fa_s(eq_s(
            app1(
                lh.clone(),
                app2(
                    app.clone(),
                    felix_core::shift_canonical(1, 0, &l1),
                    CanonicalTerm::Bound(0),
                ),
            ),
            app2(
                plus.clone(),
                app1(lh.clone(), felix_core::shift_canonical(1, 0, &l1)),
                app1(lh.clone(), CanonicalTerm::Bound(0)),
            ),
        ))
    };
    // Mutual-induction premise: (∀l1. (l1 = nil ∨ ∃h t. l1 = cons(h, t) ∧ P(t)) => P(l1))
    //                        => ((∀l1. P(l1)) ∧ (∀l1. tag(l1) => tag(l1)))
    let ind_ant = fa_s(imp(
        or(
            eq_s(CanonicalTerm::Bound(0), nil.clone()),
            ex_s(ex_s(and(
                eq_s(
                    CanonicalTerm::Bound(2),
                    app2(cons.clone(), CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                ),
                prop_p(CanonicalTerm::Bound(0)),
            ))),
        ),
        prop_p(CanonicalTerm::Bound(0)),
    ));
    let ind_concl = and(
        fa_s(prop_p(CanonicalTerm::Bound(0))),
        fa_s(imp(
            app1(tag.clone(), CanonicalTerm::Bound(0)),
            app1(tag.clone(), CanonicalTerm::Bound(0)),
        )),
    );
    let ax_ind = check_closed(&gt, &imp(ind_ant, ind_concl));

    let prems = [
        SolverPremise { name: "lh_nil", fact: &ax_lh_nil, source: PremiseSource::Imported },
        SolverPremise { name: "lh_cons", fact: &ax_lh_cons, source: PremiseSource::Imported },
        SolverPremise { name: "app_nil", fact: &ax_app_nil, source: PremiseSource::Imported },
        SolverPremise { name: "app_cons", fact: &ax_app_cons, source: PremiseSource::Imported },
        SolverPremise { name: "plus_z", fact: &ax_plus_z, source: PremiseSource::Imported },
        SolverPremise { name: "plus_s", fact: &ax_plus_s, source: PremiseSource::Imported },
        SolverPremise { name: "tag_nil", fact: &ax_tag_nil, source: PremiseSource::Imported },
        SolverPremise { name: "tag_cons", fact: &ax_tag_cons, source: PremiseSource::Imported },
        SolverPremise { name: "ind", fact: &ax_ind, source: PremiseSource::Imported },
    ];

    let ctx = ProofContext::root(foundation, gt);
    // 1. Conjunctive backchain + GoalSubstEq on `l1 = nil` / `l1 = cons(h, t)`.
    let goal1 = check_scoped(&ctx, &fa_s(prop_p(CanonicalTerm::Bound(0))));
    let prob1 = SolverProblem {
        ctx: &ctx,
        goal: &goal1,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved1) = solve(&prob1, &SolverConfig::enabled_default()) else {
        panic!("conjunctive backchain + GoalSubstEq must prove list-append length theorem");
    };
    let imports1: Vec<_> = solved1
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports1, &goal1, &solved1.proof);

    // 2. HypSubstEq + GoalSubstEq directly on `∀l. (l = nil ∨ ∃h t. cons(h, t) = l) => tag(l) => ok(l)`
    // (note flipped `cons(h, t) = l` tests both equality orientations!).
    let goal2 = check_scoped(
        &ctx,
        &fa_s(imp(
            or(
                eq_s(CanonicalTerm::Bound(0), nil),
                ex_s(ex_s(eq_s(
                    app2(cons, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                    CanonicalTerm::Bound(2),
                ))),
            ),
            imp(
                app1(tag, CanonicalTerm::Bound(0)),
                app1(ok, CanonicalTerm::Bound(0)),
            ),
        )),
    );
    let prob2 = SolverProblem {
        ctx: &ctx,
        goal: &goal2,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved2) = solve(&prob2, &SolverConfig::enabled_default()) else {
        panic!("HypSubstEq + GoalSubstEq must handle both equality orientations cleanly");
    };
    let imports2: Vec<_> = solved2
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports2, &goal2, &solved2.proof);
}

#[test]
fn ho_reduce_self_recursive_term_growing_horn_does_not_flood_replay() {
    let foundation = checked_foundation().expect("foundation");
    let pred_ty = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let num_ty = CoreType::Arrow(Arc::new(pred_ty), Arc::new(CoreType::Prop));
    let rel_ty = CoreType::Arrow(
        Arc::new(num_ty.clone()),
        Arc::new(CoreType::Arrow(
            Arc::new(num_ty.clone()),
            Arc::new(CoreType::Prop),
        )),
    );
    let succ_ty = CoreType::Arrow(Arc::new(num_ty.clone()), Arc::new(num_ty.clone()));
    // 1: r : T -> T -> Prop, 2: c0 : T, 3: csucc : T -> T, 4: p : Prop
    let num_ty_gt = num_ty.clone();
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 => Some(rel_ty.clone()),
        2 => Some(num_ty_gt.clone()),
        3 => Some(succ_ty.clone()),
        4 => Some(CoreType::Prop),
        _ => None,
    });
    let app1 = |f: CanonicalTerm<u32>, a: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(a))
    };
    let app2 = |f: CanonicalTerm<u32>, a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        app1(app1(f, a), b)
    };
    let r = CanonicalTerm::Global(1);
    let c0 = CanonicalTerm::Global(2);
    let csucc = CanonicalTerm::Global(3);

    // Self-recursive term-growing Horn rule (SEV291^5 shape):
    // `r c0 c0`, `∀x y:T. r x y => r (csucc x) (csucc y)` |- `r (csucc c0) (csucc c0)`.
    let h0 = check_closed(&gt, &app2(r.clone(), c0.clone(), c0.clone()));
    let h1 = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            num_ty.clone(),
            Arc::new(CanonicalTerm::Forall(
                num_ty,
                Arc::new(CanonicalTerm::Imp(
                    Arc::new(app2(
                        r.clone(),
                        CanonicalTerm::Bound(1),
                        CanonicalTerm::Bound(0),
                    )),
                    Arc::new(app2(
                        r.clone(),
                        app1(csucc.clone(), CanonicalTerm::Bound(1)),
                        app1(csucc.clone(), CanonicalTerm::Bound(0)),
                    )),
                )),
            )),
        ),
    );
    let prems = [
        SolverPremise { name: "h0", fact: &h0, source: PremiseSource::Imported },
        SolverPremise { name: "h1", fact: &h1, source: PremiseSource::Imported },
    ];
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(
        &ctx,
        &app2(
            r,
            app1(csucc.clone(), c0.clone()),
            app1(csucc, c0),
        ),
    );
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved) = solve(&prob, &SolverConfig::enabled_default()) else {
        panic!("SEV291^5-style self-recursive HO Horn rule must prove cleanly without flooding");
    };
    let imports: Vec<_> = solved
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);
}

#[test]
fn strategy_pure_fo_subset_filters_ho_prelude_and_preserves_ho_fallback_replay() {
    let foundation = checked_foundation().expect("foundation");
    let pred_ty = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let eps_ty = CoreType::Arrow(Arc::new(pred_ty.clone()), Arc::new(CoreType::Set));
    // 1: eps : (Set -> Prop) -> Set, 2: v1 : Set -> Prop, 3: k1 : Set,
    // 10..15: p0..p5 : Prop
    let pred_ty_gt = pred_ty.clone();
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 => Some(eps_ty.clone()),
        2 => Some(pred_ty_gt.clone()),
        3 => Some(CoreType::Set),
        10..=19 => Some(CoreType::Prop),
        _ => None,
    });
    let app1 = |f: CanonicalTerm<u32>, a: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(a))
    };
    let imp = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(a), Arc::new(b))
    };
    // Mizar40-style HO prelude axioms:
    // eps_ax: ∀P:(Set->Prop). (∃x:Set. P x) => P (eps P)
    // d2: k1 = eps (λx:Set. v1 x)
    let eps_ax = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            pred_ty,
            Arc::new(imp(
                CanonicalTerm::Exists(
                    CoreType::Set,
                    Arc::new(app1(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0))),
                ),
                app1(
                    CanonicalTerm::Bound(0),
                    app1(CanonicalTerm::Global(1), CanonicalTerm::Bound(0)),
                ),
            )),
        ),
    );
    let d2 = check_closed(
        &gt,
        &CanonicalTerm::Eq(
            CoreType::Set,
            Arc::new(CanonicalTerm::Global(3)),
            Arc::new(app1(
                CanonicalTerm::Global(1),
                CanonicalTerm::Lam(
                    CoreType::Set,
                    Arc::new(app1(CanonicalTerm::Global(2), CanonicalTerm::Bound(0))),
                ),
            )),
        ),
    );
    // 10 pure-FO premises out of 12 (83% >= 60%): p0..p4 chain, ∃x. v1(x), plus 4 FO axioms.
    let f0 = check_closed(&gt, &CanonicalTerm::Global(10));
    let f1 = check_closed(&gt, &imp(CanonicalTerm::Global(10), CanonicalTerm::Global(11)));
    let f2 = check_closed(&gt, &imp(CanonicalTerm::Global(11), CanonicalTerm::Global(12)));
    let f3 = check_closed(&gt, &imp(CanonicalTerm::Global(12), CanonicalTerm::Global(13)));
    let f4 = check_closed(&gt, &imp(CanonicalTerm::Global(13), CanonicalTerm::Global(14)));
    let f5 = check_closed(
        &gt,
        &CanonicalTerm::Exists(
            CoreType::Set,
            Arc::new(app1(CanonicalTerm::Global(2), CanonicalTerm::Bound(0))),
        ),
    );
    let f6 = check_closed(&gt, &CanonicalTerm::Global(16));
    let f7 = check_closed(&gt, &CanonicalTerm::Global(17));
    let f8 = check_closed(&gt, &CanonicalTerm::Global(18));
    let f9 = check_closed(&gt, &CanonicalTerm::Global(19));
    let prems = [
        SolverPremise { name: "eps_ax", fact: &eps_ax, source: PremiseSource::Imported },
        SolverPremise { name: "d2", fact: &d2, source: PremiseSource::Imported },
        SolverPremise { name: "f0", fact: &f0, source: PremiseSource::Imported },
        SolverPremise { name: "f1", fact: &f1, source: PremiseSource::Imported },
        SolverPremise { name: "f2", fact: &f2, source: PremiseSource::Imported },
        SolverPremise { name: "f3", fact: &f3, source: PremiseSource::Imported },
        SolverPremise { name: "f4", fact: &f4, source: PremiseSource::Imported },
        SolverPremise { name: "f5", fact: &f5, source: PremiseSource::Imported },
        SolverPremise { name: "f6", fact: &f6, source: PremiseSource::Imported },
        SolverPremise { name: "f7", fact: &f7, source: PremiseSource::Imported },
        SolverPremise { name: "f8", fact: &f8, source: PremiseSource::Imported },
        SolverPremise { name: "f9", fact: &f9, source: PremiseSource::Imported },
    ];
    let ctx = ProofContext::root(foundation, gt);

    // 1. Pure-FO goal `p4`: `pure_fo_subset` drops `eps_ax`/`d2`, proves `p4`, restores exact slots!
    let goal_fo = check_scoped(&ctx, &CanonicalTerm::Global(14));
    let prob_fo = SolverProblem {
        ctx: &ctx,
        goal: &goal_fo,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut t2 = crate::engines::BudgetTracker::new_tier2(SolverBudget {
        max_work: 32_768,
        max_clauses: 4_096,
        max_proof_nodes: 32_768,
    });
    let mut totals = crate::SolveStats::default();
    let crate::strategy::PureFoProbe::Proved(solved_fo) =
        crate::strategy::pure_fo_subset(&prob_fo, &mut t2, 32_768, &mut totals)
    else {
        panic!("pure_fo_subset must prove pure-FO goal after filtering HO prelude");
    };
    let imports_fo: Vec<_> = solved_fo
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports_fo, &goal_fo, &solved_fo.proof);

    // 2. Goal `v1(k1)` genuinely NEEDS `eps_ax` + `d2`: `pure_fo_subset` saturates cleanly and
    //    full HO fallback proves `v1(k1)` with exact kernel replay!
    let goal_ho = check_scoped(
        &ctx,
        &app1(CanonicalTerm::Global(2), CanonicalTerm::Global(3)),
    );
    let prob_ho = SolverProblem {
        ctx: &ctx,
        goal: &goal_ho,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut t2_sat = crate::engines::BudgetTracker::new_tier2(SolverBudget {
        max_work: 32_768,
        max_clauses: 4_096,
        max_proof_nodes: 32_768,
    });
    let mut totals_sat = crate::SolveStats::default();
    assert!(
        matches!(
            crate::strategy::pure_fo_subset(&prob_ho, &mut t2_sat, 32_768, &mut totals_sat),
            crate::strategy::PureFoProbe::Saturated
        ),
        "pure_fo_subset should saturate cleanly when HO axiom is genuinely needed"
    );
    let SolveOutcome::Proved(solved_ho) = solve(&prob_ho, &SolverConfig::enabled_default()) else {
        panic!("full HO fallback must still prove v1(k1) using eps_ax + d2");
    };
    let imports_ho: Vec<_> = solved_ho
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports_ho, &goal_ho, &solved_ho.proof);
}

#[test]
fn superposition_signed_guard_high_arity_redef_horn_seeding_replays() {
    let foundation = checked_foundation().expect("foundation");
    let s1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let s2 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s1.clone()));
    let p1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let p2 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(p1.clone()));
    let p3 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(p2.clone()));
    // Mizar-style signed-guard (`~empty(A)`), 3-ary relation, redefinition alias (`domA(A) = domB(A)`),
    // and forward guarded equality (`equiv3(A, X, Y) => X = Y`)!
    // 1: empty : Set->Prop, 2: mem : Set->Set->Prop, 3: ok : Set->Prop,
    // 4: domA : Set->Set, 5: domB : Set->Set, 6: op : Set->Set->Set,
    // 7: eqrel : Set->Set->Set->Prop, 8: goal_rel : Set->Set->Set->Prop,
    // 10..12: a, b, c : Set
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 | 3 => Some(p1.clone()),
        2 => Some(p2.clone()),
        7 | 8 => Some(p3.clone()),
        4 | 5 => Some(s1.clone()),
        6 => Some(s2.clone()),
        10..=12 => Some(CoreType::Set),
        _ => None,
    });
    let app1 = |f: CanonicalTerm<u32>, a: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(a))
    };
    let app2 = |f: CanonicalTerm<u32>, a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        app1(app1(f, a), b)
    };
    let app3 = |f: CanonicalTerm<u32>,
                a: CanonicalTerm<u32>,
                b: CanonicalTerm<u32>,
                c: CanonicalTerm<u32>| { app1(app2(f, a, b), c) };
    let eq_s = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(a), Arc::new(b))
    };
    let fa_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let imp = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(a), Arc::new(b))
    };
    let and = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::And(Arc::new(a), Arc::new(b))
    };
    let not = |a: CanonicalTerm<u32>| CanonicalTerm::Not(Arc::new(a));

    let empty = CanonicalTerm::Global(1);
    let mem = CanonicalTerm::Global(2);
    let ok = CanonicalTerm::Global(3);
    let dom_a = CanonicalTerm::Global(4);
    let dom_b = CanonicalTerm::Global(5);
    let op = CanonicalTerm::Global(6);
    let eqrel = CanonicalTerm::Global(7);
    let goal_rel = CanonicalTerm::Global(8);
    let a = CanonicalTerm::Global(10);
    let b = CanonicalTerm::Global(11);
    let c = CanonicalTerm::Global(12);

    // redef: ∀X. domA(X) = domB(X)
    let ax_redef = check_closed(
        &gt,
        &fa_s(eq_s(
            app1(dom_a.clone(), CanonicalTerm::Bound(0)),
            app1(dom_b.clone(), CanonicalTerm::Bound(0)),
        )),
    );
    // dt_op: ∀X Y. (~empty(X) & ok(Y) & mem(Y, domB(X))) => ok(op(X, Y))
    let ax_dt = check_closed(
        &gt,
        &fa_s(fa_s(imp(
            and(
                not(app1(empty.clone(), CanonicalTerm::Bound(1))),
                and(
                    app1(ok.clone(), CanonicalTerm::Bound(0)),
                    app2(
                        mem.clone(),
                        CanonicalTerm::Bound(0),
                        app1(dom_b.clone(), CanonicalTerm::Bound(1)),
                    ),
                ),
            ),
            app1(
                ok.clone(),
                app2(op.clone(), CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
            ),
        ))),
    );
    // thm_eqrel: ∀X Y Z. (~empty(X) & ok(Y) & ok(op(X, Y)) & mem(Y, domB(X)) & mem(Z, domB(X)))
    //                 => eqrel(X, op(X, Y), op(X, Z))
    let ax_thm = check_closed(
        &gt,
        &fa_s(fa_s(fa_s(imp(
            and(
                not(app1(empty.clone(), CanonicalTerm::Bound(2))),
                and(
                    app1(ok.clone(), CanonicalTerm::Bound(1)),
                    and(
                        app1(
                            ok.clone(),
                            app2(op.clone(), CanonicalTerm::Bound(2), CanonicalTerm::Bound(1)),
                        ),
                        and(
                            app2(
                                mem.clone(),
                                CanonicalTerm::Bound(1),
                                app1(dom_b.clone(), CanonicalTerm::Bound(2)),
                            ),
                            app2(
                                mem.clone(),
                                CanonicalTerm::Bound(0),
                                app1(dom_b.clone(), CanonicalTerm::Bound(2)),
                            ),
                        ),
                    ),
                ),
            ),
            app3(
                eqrel.clone(),
                CanonicalTerm::Bound(2),
                app2(op.clone(), CanonicalTerm::Bound(2), CanonicalTerm::Bound(1)),
                app2(op.clone(), CanonicalTerm::Bound(2), CanonicalTerm::Bound(0)),
            ),
        )))),
    );
    // redef_eqrel: ∀X U V. (~empty(X) & ok(U) & ok(V) & eqrel(X, U, V)) => U = V
    let ax_redef_rel = check_closed(
        &gt,
        &fa_s(fa_s(fa_s(imp(
            and(
                not(app1(empty.clone(), CanonicalTerm::Bound(2))),
                and(
                    app1(ok.clone(), CanonicalTerm::Bound(1)),
                    and(
                        app1(ok.clone(), CanonicalTerm::Bound(0)),
                        app3(
                            eqrel,
                            CanonicalTerm::Bound(2),
                            CanonicalTerm::Bound(1),
                            CanonicalTerm::Bound(0),
                        ),
                    ),
                ),
            ),
            eq_s(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
        )))),
    );
    // refl_goal: ∀X U. (~empty(X) & ok(U)) => goal_rel(X, U, U)
    let ax_refl = check_closed(
        &gt,
        &fa_s(fa_s(imp(
            and(
                not(app1(empty.clone(), CanonicalTerm::Bound(1))),
                app1(ok.clone(), CanonicalTerm::Bound(0)),
            ),
            app3(
                goal_rel.clone(),
                CanonicalTerm::Bound(1),
                CanonicalTerm::Bound(0),
                CanonicalTerm::Bound(0),
            ),
        ))),
    );
    // Ground facts (using `domA`, requiring alias demodulation to `domB`!):
    let f_ne = check_closed(&gt, &not(app1(empty, a.clone())));
    let f_ok_b = check_closed(&gt, &app1(ok.clone(), b.clone()));
    let f_ok_c = check_closed(&gt, &app1(ok, c.clone()));
    let f_mem_b = check_closed(&gt, &app2(mem.clone(), b.clone(), app1(dom_a.clone(), a.clone())));
    let f_mem_c = check_closed(&gt, &app2(mem, c.clone(), app1(dom_a, a.clone())));

    let prems = [
        SolverPremise { name: "redef", fact: &ax_redef, source: PremiseSource::Imported },
        SolverPremise { name: "dt", fact: &ax_dt, source: PremiseSource::Imported },
        SolverPremise { name: "thm", fact: &ax_thm, source: PremiseSource::Imported },
        SolverPremise { name: "redef_rel", fact: &ax_redef_rel, source: PremiseSource::Imported },
        SolverPremise { name: "refl", fact: &ax_refl, source: PremiseSource::Imported },
        SolverPremise { name: "f_ne", fact: &f_ne, source: PremiseSource::Imported },
        SolverPremise { name: "f_ok_b", fact: &f_ok_b, source: PremiseSource::Imported },
        SolverPremise { name: "f_ok_c", fact: &f_ok_c, source: PremiseSource::Imported },
        SolverPremise { name: "f_mem_b", fact: &f_mem_b, source: PremiseSource::Imported },
        SolverPremise { name: "f_mem_c", fact: &f_mem_c, source: PremiseSource::Imported },
    ];
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(
        &ctx,
        &app3(
            goal_rel,
            a.clone(),
            app2(op.clone(), a.clone(), b),
            app2(op, a, c),
        ),
    );
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved) = solve(&prob, &only_engine_config("superposition")) else {
        panic!("signed-guard high-arity Horn + redef alias + fwd-eq seeding must prove cleanly");
    };
    let imports: Vec<_> = solved
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);
}

#[test]
fn ho_reduce_guarded_eq_def_unfolds_via_guard_index_and_replays() {
    let foundation = checked_foundation().expect("foundation");
    let p1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let f1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    // 1: g : Set -> Prop, 2: f : Set -> Set, 3: a : Set, 4: P : Set -> Prop, 5: Q0 : Set -> Prop
    let p1_c = p1.clone();
    let f1_c = f1.clone();
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 | 4 | 5 => Some(p1_c.clone()),
        2 => Some(f1_c.clone()),
        3 => Some(CoreType::Set),
        _ => None,
    });
    let app1 = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(x))
    };
    let imp = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(a), Arc::new(b))
    };
    let iff = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Prop, Arc::new(a), Arc::new(b))
    };
    let fa_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let fa_p = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(p1.clone(), Arc::new(b));

    let g = CanonicalTerm::Global(1);
    let f = CanonicalTerm::Global(2);
    let a = CanonicalTerm::Global(3);
    let p_def = CanonicalTerm::Global(4);
    let q0 = CanonicalTerm::Global(5);

    // Guarded HO Knaster-Tarski definition:
    // ∀x. g(x) => (P(x) <=> ∀R. (∀y. g(y) => Q0(y) => R(y)) => R(x))
    let rhs = fa_p(imp(
        fa_s(imp(
            app1(g.clone(), CanonicalTerm::Bound(0)),
            imp(
                app1(q0.clone(), CanonicalTerm::Bound(0)),
                app1(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
            ),
        )),
        app1(CanonicalTerm::Bound(0), CanonicalTerm::Bound(1)),
    ));
    let ax_def = check_closed(
        &gt,
        &fa_s(imp(
            app1(g.clone(), CanonicalTerm::Bound(0)),
            iff(app1(p_def.clone(), CanonicalTerm::Bound(0)), rhs),
        )),
    );
    let ax_ga = check_closed(&gt, &app1(g.clone(), a.clone()));
    let ax_gf = check_closed(
        &gt,
        &fa_s(imp(
            app1(g.clone(), CanonicalTerm::Bound(0)),
            app1(g, app1(f.clone(), CanonicalTerm::Bound(0))),
        )),
    );
    let fa = app1(f, a);
    let ax_q0 = check_closed(&gt, &app1(q0, fa.clone()));

    let prems = [
        SolverPremise { name: "def_P", fact: &ax_def, source: PremiseSource::Imported },
        SolverPremise { name: "ga", fact: &ax_ga, source: PremiseSource::Imported },
        SolverPremise { name: "gf", fact: &ax_gf, source: PremiseSource::Imported },
        SolverPremise { name: "q0_fa", fact: &ax_q0, source: PremiseSource::Imported },
    ];
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(&ctx, &app1(p_def, fa));
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let cfg = SolverConfig {
        enable_direct: false,
        enable_congruence: false,
        enable_prop_inst: false,
        ..SolverConfig::enabled_default()
    };
    let SolveOutcome::Proved(solved) = solve(&prob, &cfg) else {
        panic!("guarded HO EqDef must unfold via GuardIndex and prove cleanly");
    };
    assert_eq!(solved.engine, "ho_reduce");
    let imports: Vec<_> = solved
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);
}

#[test]
fn ho_reduce_dual_predicate_negation_and_local_hyp_priority_replays() {
    let foundation = checked_foundation().expect("foundation");
    let p1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let f1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    // 1: step : Set -> Prop, 2: next : Set -> Set, 3: Q : Set -> Prop,
    // 4: a : Set, 5: b : Set, 6..=15: distractor preds Set -> Prop
    let p1_c = p1.clone();
    let f1_c = f1.clone();
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 | 3 | 6..=15 => Some(p1_c.clone()),
        2 => Some(f1_c.clone()),
        4 | 5 => Some(CoreType::Set),
        _ => None,
    });
    let app1 = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(x))
    };
    let imp = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(a), Arc::new(b))
    };
    let not = |a: CanonicalTerm<u32>| CanonicalTerm::Not(Arc::new(a));
    let fa_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let fa_p = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(p1.clone(), Arc::new(b));

    let step = CanonicalTerm::Global(1);
    let next = CanonicalTerm::Global(2);
    let q = CanonicalTerm::Global(3);
    let a = CanonicalTerm::Global(4);
    let b = CanonicalTerm::Global(5);

    // Local HO hypothesis: ∀R. R(a) => (∀x. step(x) => R(x) => R(next(x))) => R(b)
    let local_ind_term = fa_p(imp(
        app1(CanonicalTerm::Bound(0), a.clone()),
        imp(
            fa_s(imp(
                app1(step.clone(), CanonicalTerm::Bound(0)),
                imp(
                    app1(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                    app1(
                        CanonicalTerm::Bound(1),
                        app1(next.clone(), CanonicalTerm::Bound(0)),
                    ),
                ),
            )),
            app1(CanonicalTerm::Bound(0), b.clone()),
        ),
    ));
    let ax_base = check_closed(&gt, &not(app1(q.clone(), a.clone())));
    let ax_step = check_closed(
        &gt,
        &fa_s(imp(
            app1(step, CanonicalTerm::Bound(0)),
            imp(
                not(app1(q.clone(), CanonicalTerm::Bound(0))),
                not(app1(q.clone(), app1(next, CanonicalTerm::Bound(0)))),
            ),
        )),
    );
    // 10 distractor HO premises to verify local hyp priority and guaranteed `neg_pred_lams` slot.
    let distractors: Vec<_> = (6u32..=15)
        .map(|gid| {
            let d = CanonicalTerm::Global(gid);
            check_closed(
                &gt,
                &fa_p(imp(
                    app1(d, a.clone()),
                    app1(CanonicalTerm::Bound(0), a.clone()),
                )),
            )
        })
        .collect();
    let mut prems: Vec<SolverPremise<'_, u32>> = distractors
        .iter()
        .map(|fact| SolverPremise {
            name: "distractor",
            fact,
            source: PremiseSource::Imported,
        })
        .collect();
    prems.push(SolverPremise {
        name: "base",
        fact: &ax_base,
        source: PremiseSource::Imported,
    });
    prems.push(SolverPremise {
        name: "step",
        fact: &ax_step,
        source: PremiseSource::Imported,
    });

    let root = ProofContext::root(foundation, gt);
    let local_ind = check_scoped(&root, &local_ind_term);
    let ctx = root.extend_hypothesis(local_ind);
    let goal = check_scoped(&ctx, &not(app1(q, b)));
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved) = solve(&prob, &SolverConfig::enabled_default()) else {
        panic!("dual predicate negation + local HO hyp priority must prove cleanly");
    };
    assert_eq!(solved.engine, "ho_reduce");
    let imports: Vec<_> = solved
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);
}

#[test]
fn ho_reduce_ground_premise_guarded_binary_induction_replays() {
    let foundation = checked_foundation().expect("foundation");
    let f1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let p2 = CoreType::Arrow(
        Arc::new(CoreType::Set),
        Arc::new(CoreType::Arrow(
            Arc::new(CoreType::Set),
            Arc::new(CoreType::Prop),
        )),
    );
    // 1: z : Set, 2: s : Set -> Set, 3: ok : Set -> Set -> Prop,
    // 4: rel : Set -> Set -> Prop, 5: m : Set, 6: n : Set,
    // 10..=19: 10 distractor binary relations (verifies Pillar 24E `goal_rel_lams` priority
    // never starves past `limit = 8` on realistic libraries!).
    let f1_c = f1.clone();
    let p2_c = p2.clone();
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 | 5 | 6 => Some(CoreType::Set),
        2 => Some(f1_c.clone()),
        3 | 4 | 10..=19 => Some(p2_c.clone()),
        _ => None,
    });
    let app1 = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(x))
    };
    let app2 = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        app1(app1(f, x), y)
    };
    let imp = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(a), Arc::new(b))
    };
    let not = |a: CanonicalTerm<u32>| CanonicalTerm::Not(Arc::new(a));
    let fa_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let fa_r = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(p2.clone(), Arc::new(b));

    let z = CanonicalTerm::Global(1);
    let s = CanonicalTerm::Global(2);
    let ok = CanonicalTerm::Global(3);
    let rel = CanonicalTerm::Global(4);
    let m = CanonicalTerm::Global(5);
    let n = CanonicalTerm::Global(6);

    // 2-ary induction (`Nat.diff_induct` shape):
    // ∀R. (∀x. R x z) => (∀y. R z (s y)) => (∀x y. R x y => R (s x) (s y)) => ∀x y. R x y
    let ax_ind = check_closed(
        &gt,
        &fa_r(imp(
            fa_s(app2(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0), z.clone())),
            imp(
                fa_s(app2(
                    CanonicalTerm::Bound(1),
                    z.clone(),
                    app1(s.clone(), CanonicalTerm::Bound(0)),
                )),
                imp(
                    fa_s(fa_s(imp(
                        app2(
                            CanonicalTerm::Bound(2),
                            CanonicalTerm::Bound(1),
                            CanonicalTerm::Bound(0),
                        ),
                        app2(
                            CanonicalTerm::Bound(2),
                            app1(s.clone(), CanonicalTerm::Bound(1)),
                            app1(s.clone(), CanonicalTerm::Bound(0)),
                        ),
                    ))),
                    fa_s(fa_s(app2(
                        CanonicalTerm::Bound(2),
                        CanonicalTerm::Bound(1),
                        CanonicalTerm::Bound(0),
                    ))),
                ),
            ),
        )),
    );
    // Ground premise (`conj_0` convention, NOT an `Imp` in the goal): `ok(m, n)`
    let ax_conj0 = check_closed(&gt, &app2(ok.clone(), m.clone(), n.clone()));
    let ax_base1 = check_closed(
        &gt,
        &fa_s(imp(
            app2(ok.clone(), CanonicalTerm::Bound(0), z.clone()),
            app2(rel.clone(), CanonicalTerm::Bound(0), z.clone()),
        )),
    );
    let ax_base2 = check_closed(
        &gt,
        &fa_s(not(app2(
            ok.clone(),
            z,
            app1(s.clone(), CanonicalTerm::Bound(0)),
        ))),
    );
    let ax_step = check_closed(
        &gt,
        &fa_s(fa_s(imp(
            imp(
                app2(ok.clone(), CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                app2(rel.clone(), CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
            ),
            imp(
                app2(
                    ok,
                    app1(s.clone(), CanonicalTerm::Bound(1)),
                    app1(s.clone(), CanonicalTerm::Bound(0)),
                ),
                app2(
                    rel.clone(),
                    app1(s.clone(), CanonicalTerm::Bound(1)),
                    app1(s, CanonicalTerm::Bound(0)),
                ),
            ),
        ))),
    );

    let distractors: Vec<_> = (10u32..=19)
        .map(|gid| {
            let d = CanonicalTerm::Global(gid);
            check_closed(&gt, &app2(d, m.clone(), n.clone()))
        })
        .collect();
    let mut prems: Vec<SolverPremise<'_, u32>> = distractors
        .iter()
        .map(|fact| SolverPremise {
            name: "distractor_rel",
            fact,
            source: PremiseSource::Imported,
        })
        .collect();
    prems.extend([
        SolverPremise { name: "diff_induct", fact: &ax_ind, source: PremiseSource::Imported },
        SolverPremise { name: "conj_0", fact: &ax_conj0, source: PremiseSource::Imported },
        SolverPremise { name: "base1", fact: &ax_base1, source: PremiseSource::Imported },
        SolverPremise { name: "base2", fact: &ax_base2, source: PremiseSource::Imported },
        SolverPremise { name: "step", fact: &ax_step, source: PremiseSource::Imported },
    ]);
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(&ctx, &app2(rel, m, n));
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved) = solve(&prob, &SolverConfig::enabled_default()) else {
        panic!("ground-premise guarded 2-ary induction must synthesize λx y. ok(x,y)=>rel(x,y) and prove");
    };
    assert_eq!(solved.engine, "ho_reduce");
    let imports: Vec<_> = solved
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);
}

#[test]
fn superposition_early_input_der_and_binary_carrier_seeding_replays() {
    let foundation = checked_foundation().expect("foundation");
    let p1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let p2 = CoreType::Arrow(
        Arc::new(CoreType::Set),
        Arc::new(CoreType::Arrow(
            Arc::new(CoreType::Set),
            Arc::new(CoreType::Prop),
        )),
    );
    let f1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    // 1: ok : Set -> Prop, 2: mem : Set -> Set -> Prop,
    // 3: f : Set -> Set, 4: neg : Set -> Set, 5: poly : Set -> Set,
    // 6: a : Set, 7: r : Set
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 => Some(p1.clone()),
        2 => Some(p2.clone()),
        3 | 4 | 5 => Some(f1.clone()),
        6 | 7 => Some(CoreType::Set),
        _ => None,
    });
    let app1 = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(x))
    };
    let app2 = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        app1(app1(f, x), y)
    };
    let eq_s = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(x), Arc::new(y))
    };
    let imp = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(x), Arc::new(y))
    };
    let and = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::And(Arc::new(x), Arc::new(y))
    };
    let fa_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));

    let ok = CanonicalTerm::Global(1);
    let mem = CanonicalTerm::Global(2);
    let f = CanonicalTerm::Global(3);
    let neg = CanonicalTerm::Global(4);
    let poly = CanonicalTerm::Global(5);
    let a = CanonicalTerm::Global(6);
    let r = CanonicalTerm::Global(7);

    // DER-guarded axiom: ∀X Y R. (X = f(Y) & ok(Y)) => mem(X, poly(R))
    let ax_der = check_closed(
        &gt,
        &fa_s(fa_s(fa_s(imp(
            and(
                eq_s(
                    CanonicalTerm::Bound(2),
                    app1(f.clone(), CanonicalTerm::Bound(1)),
                ),
                app1(ok.clone(), CanonicalTerm::Bound(1)),
            ),
            app2(
                mem.clone(),
                CanonicalTerm::Bound(2),
                app1(poly.clone(), CanonicalTerm::Bound(0)),
            ),
        )))),
    );
    // Binary carrier membership closure where BOTH `neg(X)` and `poly(R)` are compound of equal weight:
    // ∀X R. mem(X, poly(R)) => mem(neg(X), poly(R))
    let ax_neg = check_closed(
        &gt,
        &fa_s(fa_s(imp(
            app2(
                mem.clone(),
                CanonicalTerm::Bound(1),
                app1(poly.clone(), CanonicalTerm::Bound(0)),
            ),
            app2(
                mem.clone(),
                app1(neg.clone(), CanonicalTerm::Bound(1)),
                app1(poly.clone(), CanonicalTerm::Bound(0)),
            ),
        ))),
    );
    let ax_ok = check_closed(&gt, &app1(ok, a.clone()));

    let prems = [
        SolverPremise { name: "ax_der", fact: &ax_der, source: PremiseSource::Imported },
        SolverPremise { name: "ax_neg", fact: &ax_neg, source: PremiseSource::Imported },
        SolverPremise { name: "ax_ok", fact: &ax_ok, source: PremiseSource::Imported },
    ];
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(&ctx, &app2(mem, app1(neg, app1(f, a)), app1(poly, r)));
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved) = solve(&prob, &only_engine_config("superposition")) else {
        panic!("early input DER + binary carrier seeding must prove cleanly");
    };
    let imports: Vec<_> = solved
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);
}

#[test]
fn goal_split_preserves_ambient_root_let_equalities_replay() {
    let foundation = checked_foundation().expect("foundation");
    let p1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let f1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    // 1: P : Set -> Prop, 2: Q : Set -> Prop, 3: f : Set -> Set, 4: a : Set, 5: g : Set -> Set
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 | 2 => Some(p1.clone()),
        3 | 5 => Some(f1.clone()),
        4 => Some(CoreType::Set),
        _ => None,
    });
    let app1 = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(x))
    };
    let eq_s = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(x), Arc::new(y))
    };
    let imp = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(x), Arc::new(y))
    };
    let and = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::And(Arc::new(x), Arc::new(y))
    };
    let fa_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));

    let p = CanonicalTerm::Global(1);
    let q = CanonicalTerm::Global(2);
    let f = CanonicalTerm::Global(3);
    let a = CanonicalTerm::Global(4);
    let g = CanonicalTerm::Global(5);

    // Ambient root context with `x : Set` and `Let`-style abbreviation `x = f(a)` plus `P(x)` & `Q(g(x))`.
    let root = ProofContext::root(foundation, gt).extend_binder(CoreType::Set);
    let h_let = check_scoped(&root, &eq_s(CanonicalTerm::Bound(0), app1(f, a.clone())));
    let h_px = check_scoped(&root, &app1(p.clone(), CanonicalTerm::Bound(0)));
    let h_qgx = check_scoped(
        &root,
        &app1(q.clone(), app1(g.clone(), CanonicalTerm::Bound(0))),
    );
    let ctx = root
        .extend_hypothesis(h_let)
        .extend_hypothesis(h_px)
        .extend_hypothesis(h_qgx);

    // Goal introduces fresh `y : Set` and compound equality `y = g(x) => P(x) & Q(y)`:
    // `GoalSubstEq` substitutes the fresh `y = g(x)` (compound RHS!), while the root-guard
    // prevents destructively unfolding the ambient `Let` abbreviation `x = f(a)`.
    let goal = check_scoped(
        &ctx,
        &fa_s(imp(
            eq_s(
                CanonicalTerm::Bound(0),
                app1(g, CanonicalTerm::Bound(1)),
            ),
            and(
                app1(p, CanonicalTerm::Bound(1)),
                app1(q, CanonicalTerm::Bound(0)),
            ),
        )),
    );
    let _ = a;
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &[],
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let cfg = SolverConfig {
        enable_direct: false,
        enable_congruence: false,
        enable_prop_inst: false,
        ..SolverConfig::enabled_default()
    };
    let SolveOutcome::Proved(solved) = solve(&prob, &cfg) else {
        panic!("goal_split must substitute fresh ImpIntro equality while preserving root Let equality");
    };
    assert_eq!(solved.engine, "goal_split");
    assert_replays(&ctx, &[], &goal, &solved.proof);
}

#[test]
fn ho_reduce_multi_case_guarded_eq_def_and_beta_guard_replays() {
    let foundation = checked_foundation().expect("foundation");
    let p1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let f1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let f1_to_prop = CoreType::Arrow(Arc::new(f1.clone()), Arc::new(CoreType::Prop));
    // 1: g1 : Set->Prop, 2: g2 : Set->Prop, 3: P : (Set->Set)->Prop,
    // 4: Q0 : Set->Prop, 5: h : Set->Set, 6: a : Set, 7: g_fn : (Set->Set)->Prop
    let p1_c = p1.clone();
    let f1_c = f1.clone();
    let f1p_c = f1_to_prop.clone();
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 | 2 | 4 => Some(p1_c.clone()),
        5 => Some(f1_c.clone()),
        3 | 7 => Some(f1p_c.clone()),
        6 => Some(CoreType::Set),
        _ => None,
    });
    let app1 = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(x))
    };
    let imp = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(a), Arc::new(b))
    };
    let iff = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Prop, Arc::new(a), Arc::new(b))
    };
    let fa_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let fa_f = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(f1.clone(), Arc::new(b));
    let fa_p = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(p1.clone(), Arc::new(b));

    let g1 = CanonicalTerm::Global(1);
    let g2 = CanonicalTerm::Global(2);
    let p_def = CanonicalTerm::Global(3);
    let q0 = CanonicalTerm::Global(4);
    let h = CanonicalTerm::Global(5);
    let a = CanonicalTerm::Global(6);

    // Case 1 guarded def (guard `g1(f(a))` UNPROVABLE!):
    // ∀f. g1(f a) => (P f <=> ∀R. (∀y. Q0 y => R y) => R (f a))
    let rhs_ho = fa_p(imp(
        fa_s(imp(
            app1(q0.clone(), CanonicalTerm::Bound(0)),
            app1(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
        )),
        app1(
            CanonicalTerm::Bound(0),
            app1(CanonicalTerm::Bound(1), a.clone()),
        ),
    ));
    let ax_def1 = check_closed(
        &gt,
        &fa_f(imp(
            app1(g1, app1(CanonicalTerm::Bound(0), a.clone())),
            iff(app1(p_def.clone(), CanonicalTerm::Bound(0)), rhs_ho.clone()),
        )),
    );
    // Case 2 guarded def for the SAME head `P` (guard `g2(f(a))` PROVABLE after β-reduction
    // when `f = λz. h z` -> `g2((λz. h z) a)` β-reduces to `g2(h a)`!):
    let ax_def2 = check_closed(
        &gt,
        &fa_f(imp(
            app1(g2.clone(), app1(CanonicalTerm::Bound(0), a.clone())),
            iff(app1(p_def.clone(), CanonicalTerm::Bound(0)), rhs_ho),
        )),
    );
    let ha = app1(h.clone(), a.clone());
    let ax_g2_ha = check_closed(&gt, &app1(g2, ha.clone()));
    let ax_q0_ha = check_closed(&gt, &app1(q0, ha));

    let prems = [
        SolverPremise { name: "def_case1", fact: &ax_def1, source: PremiseSource::Imported },
        SolverPremise { name: "def_case2", fact: &ax_def2, source: PremiseSource::Imported },
        SolverPremise { name: "g2_ha", fact: &ax_g2_ha, source: PremiseSource::Imported },
        SolverPremise { name: "q0_ha", fact: &ax_q0_ha, source: PremiseSource::Imported },
    ];
    let ctx = ProofContext::root(foundation, gt);
    let eta_h = CanonicalTerm::Lam(
        CoreType::Set,
        Arc::new(app1(h, CanonicalTerm::Bound(0))),
    );
    let goal = check_scoped(&ctx, &app1(p_def, eta_h));
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let cfg = SolverConfig {
        enable_direct: false,
        enable_congruence: false,
        enable_prop_inst: false,
        ..SolverConfig::enabled_default()
    };
    let SolveOutcome::Proved(solved) = solve(&prob, &cfg) else {
        panic!("multi-case guarded EqDef with β-reducible guard antecedent must prove cleanly");
    };
    assert_eq!(solved.engine, "ho_reduce");
    let imports: Vec<_> = solved
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);
}

#[test]
fn superposition_rewrite_eval_sort_directed_conditional_counterexample_replays() {
    let foundation = checked_foundation().expect("foundation");
    let s1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let s2 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s1.clone()));
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 | 2 | 3 | 4 => Some(CoreType::Set), // z, btrue, bfalse, two
        5 | 6 | 7 => Some(s1.clone()),        // s, notb, prop
        8 | 9 | 10 | 11 | 12 => Some(s2.clone()), // mk, eq_nat, eq_pair, eq_bool, add_nat
        _ => None,
    });
    let app1 = |f: u32, a: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(CanonicalTerm::Global(f)), Arc::new(a))
    };
    let app2 = |f: u32, a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(app1(f, a)), Arc::new(b))
    };
    let eq_s = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(a), Arc::new(b))
    };
    let imp = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(a), Arc::new(b))
    };
    let fa_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let ex_s = |b: CanonicalTerm<u32>| CanonicalTerm::Exists(CoreType::Set, Arc::new(b));

    let z = CanonicalTerm::Global(1);
    let btrue = CanonicalTerm::Global(2);
    let bfalse = CanonicalTerm::Global(3);
    let two = CanonicalTerm::Global(4);

    // 0-ary constant abbreviation: two = s(s(z))
    let ax_two = check_closed(&gt, &eq_s(two.clone(), app1(5, app1(5, z.clone()))));
    let ax_not_t = check_closed(&gt, &eq_s(app1(6, btrue.clone()), bfalse.clone()));
    let ax_not_f = check_closed(&gt, &eq_s(app1(6, bfalse.clone()), btrue.clone()));
    let ax_eq_b_refl = check_closed(
        &gt,
        &fa_s(eq_s(
            app2(11, CanonicalTerm::Bound(0), CanonicalTerm::Bound(0)),
            btrue.clone(),
        )),
    );
    let ax_eq_n_refl = check_closed(
        &gt,
        &fa_s(eq_s(
            app2(9, CanonicalTerm::Bound(0), CanonicalTerm::Bound(0)),
            btrue.clone(),
        )),
    );
    let ax_eq_n_ss = check_closed(
        &gt,
        &fa_s(fa_s(eq_s(
            app2(
                9,
                app1(5, CanonicalTerm::Bound(1)),
                app1(5, CanonicalTerm::Bound(0)),
            ),
            app2(9, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
        ))),
    );
    let ax_eq_n_zs = check_closed(
        &gt,
        &fa_s(eq_s(
            app2(9, z.clone(), app1(5, CanonicalTerm::Bound(0))),
            bfalse.clone(),
        )),
    );
    let ax_eq_n_sz = check_closed(
        &gt,
        &fa_s(eq_s(
            app2(9, app1(5, CanonicalTerm::Bound(0)), z.clone()),
            bfalse.clone(),
        )),
    );
    // 2-condition Horn rule for Pair equality:
    // eq_nat(x, u) = btrue => eq_nat(y, v) = btrue => eq_pair(mk(x, y), mk(u, v)) = btrue
    let ax_eq_pair = check_closed(
        &gt,
        &fa_s(fa_s(fa_s(fa_s(imp(
            eq_s(
                app2(9, CanonicalTerm::Bound(3), CanonicalTerm::Bound(1)),
                btrue.clone(),
            ),
            imp(
                eq_s(
                    app2(9, CanonicalTerm::Bound(2), CanonicalTerm::Bound(0)),
                    btrue.clone(),
                ),
                eq_s(
                    app2(
                        10,
                        app2(8, CanonicalTerm::Bound(3), CanonicalTerm::Bound(2)),
                        app2(8, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                    ),
                    btrue.clone(),
                ),
            ),
        ))))),
    );
    let ax_add_z = check_closed(
        &gt,
        &fa_s(eq_s(
            app2(12, z.clone(), CanonicalTerm::Bound(0)),
            CanonicalTerm::Bound(0),
        )),
    );
    let ax_add_s = check_closed(
        &gt,
        &fa_s(fa_s(eq_s(
            app2(12, app1(5, CanonicalTerm::Bound(1)), CanonicalTerm::Bound(0)),
            app1(5, app2(12, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0))),
        ))),
    );
    // prop(X) = notb(eq_pair(X, mk(add_nat(s(z), s(z)), two)))
    // Witness X = mk(s(s(z)), s(s(z))) (weight 7, Pair sort) makes prop(X) -> bfalse!
    let target_pair = app2(8, app2(12, app1(5, z.clone()), app1(5, z)), two);
    let ax_prop = check_closed(
        &gt,
        &fa_s(eq_s(
            app1(7, CanonicalTerm::Bound(0)),
            app1(6, app2(10, CanonicalTerm::Bound(0), target_pair)),
        )),
    );

    let prems = [
        SolverPremise { name: "two", fact: &ax_two, source: PremiseSource::Imported },
        SolverPremise { name: "not_t", fact: &ax_not_t, source: PremiseSource::Imported },
        SolverPremise { name: "not_f", fact: &ax_not_f, source: PremiseSource::Imported },
        SolverPremise { name: "eq_b_refl", fact: &ax_eq_b_refl, source: PremiseSource::Imported },
        SolverPremise { name: "eq_n_refl", fact: &ax_eq_n_refl, source: PremiseSource::Imported },
        SolverPremise { name: "eq_n_ss", fact: &ax_eq_n_ss, source: PremiseSource::Imported },
        SolverPremise { name: "eq_n_zs", fact: &ax_eq_n_zs, source: PremiseSource::Imported },
        SolverPremise { name: "eq_n_sz", fact: &ax_eq_n_sz, source: PremiseSource::Imported },
        SolverPremise { name: "eq_pair", fact: &ax_eq_pair, source: PremiseSource::Imported },
        SolverPremise { name: "add_z", fact: &ax_add_z, source: PremiseSource::Imported },
        SolverPremise { name: "add_s", fact: &ax_add_s, source: PremiseSource::Imported },
        SolverPremise { name: "prop", fact: &ax_prop, source: PremiseSource::Imported },
    ];
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(
        &ctx,
        &ex_s(eq_s(
            app2(11, app1(7, CanonicalTerm::Bound(0)), bfalse.clone()),
            btrue.clone(),
        )),
    );
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let cfg = SolverConfig {
        enable_direct: false,
        enable_congruence: false,
        enable_prop_inst: false,
        ..SolverConfig::enabled_default()
    };
    let SolveOutcome::Proved(solved) = solve(&prob, &cfg) else {
        panic!("rewrite_eval must find and replay sort-directed 2-cond counterexample");
    };
    assert_eq!(solved.engine, "superposition");
    let imports: Vec<_> = solved
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);

    // Soundness check: if `prop(X) = btrue` for all X, `∃X. eq_b(prop(X), bfalse) = btrue`
    // is NOT provable (satisfiable under btrue != bfalse).
    let ax_prop_const = check_closed(
        ctx.global_typing(),
        &fa_s(eq_s(app1(7, CanonicalTerm::Bound(0)), btrue)),
    );
    let sat_prems = [
        SolverPremise { name: "two", fact: &ax_two, source: PremiseSource::Imported },
        SolverPremise { name: "not_t", fact: &ax_not_t, source: PremiseSource::Imported },
        SolverPremise { name: "not_f", fact: &ax_not_f, source: PremiseSource::Imported },
        SolverPremise { name: "eq_b_refl", fact: &ax_eq_b_refl, source: PremiseSource::Imported },
        SolverPremise { name: "eq_n_refl", fact: &ax_eq_n_refl, source: PremiseSource::Imported },
        SolverPremise { name: "eq_n_ss", fact: &ax_eq_n_ss, source: PremiseSource::Imported },
        SolverPremise { name: "prop_const", fact: &ax_prop_const, source: PremiseSource::Imported },
    ];
    let sat_prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &sat_prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut small_cfg = cfg;
    small_cfg.budget.max_work = 2_048;
    assert!(
        !matches!(solve(&sat_prob, &small_cfg), SolveOutcome::Proved(_)),
        "rewrite_eval must remain sound on satisfiable rewrite specifications"
    );
}

#[test]
fn ho_reduce_generalized_guarded_induction_and_backchain_replays() {
    let foundation = checked_foundation().expect("foundation");
    let p1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let p2 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(p1.clone()));
    let f2 = CoreType::Arrow(
        Arc::new(CoreType::Set),
        Arc::new(CoreType::Arrow(
            Arc::new(CoreType::Set),
            Arc::new(CoreType::Set),
        )),
    );
    let p1_gt = p1.clone();
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 | 2 | 3 => Some(CoreType::Set), // bot, v_A, v_B
        4 | 5 => Some(p1_gt.clone()),     // g_s0, finite
        6 | 7 => Some(p2.clone()),        // sub, mem
        8 | 9 => Some(f2.clone()),        // ins, diff
        _ => None,
    });
    let app1 = |f: CanonicalTerm<u32>, a: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(a))
    };
    let app2 = |f: u32, a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        app1(app1(CanonicalTerm::Global(f), a), b)
    };
    let eq_s = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(a), Arc::new(b))
    };
    let iff = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Prop, Arc::new(a), Arc::new(b))
    };
    let imp = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(a), Arc::new(b))
    };
    let and = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::And(Arc::new(a), Arc::new(b))
    };
    let not = |a: CanonicalTerm<u32>| CanonicalTerm::Not(Arc::new(a));
    let fa_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let fa_p = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(p1.clone(), Arc::new(b));

    let bot = CanonicalTerm::Global(1);
    let va = CanonicalTerm::Global(2);
    let vb = CanonicalTerm::Global(3);
    let g_s0 = CanonicalTerm::Global(4);
    let finite = CanonicalTerm::Global(5);

    // Compact Isabelle `Finite_Set.rev_finite_subset` kernel-replay regression:
    // requires synthesizing `λB. ∀A. g_s0(A) => sub(A, B) => finite(A)` into
    // `GuardedHoFact` AND bridging `ho_reduce -> goal_split::run_fo_only -> backchain::Curried`.
    let ax_g_bot = check_closed(&gt, &app1(g_s0.clone(), bot.clone()));
    let ax_g_va = check_closed(&gt, &app1(g_s0.clone(), va.clone()));
    let ax_g_vb = check_closed(&gt, &app1(g_s0.clone(), vb.clone()));
    let ax_g_diff = check_closed(
        &gt,
        &fa_s(imp(
            app1(g_s0.clone(), CanonicalTerm::Bound(0)),
            fa_s(imp(
                app1(g_s0.clone(), CanonicalTerm::Bound(0)),
                app1(
                    g_s0.clone(),
                    app2(9, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                ),
            )),
        )),
    );
    let ax_g_ins = check_closed(
        &gt,
        &fa_s(fa_s(imp(
            app1(g_s0.clone(), CanonicalTerm::Bound(0)),
            app1(
                g_s0.clone(),
                app2(8, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
            ),
        ))),
    );
    let ax_ins_diff = check_closed(
        &gt,
        &fa_s(fa_s(imp(
            app1(g_s0.clone(), CanonicalTerm::Bound(0)),
            imp(
                app2(7, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                eq_s(
                    app2(
                        8,
                        CanonicalTerm::Bound(1),
                        app2(
                            9,
                            CanonicalTerm::Bound(0),
                            app2(8, CanonicalTerm::Bound(1), bot.clone()),
                        ),
                    ),
                    CanonicalTerm::Bound(0),
                ),
            ),
        ))),
    );
    let ax_sub_bot = check_closed(
        &gt,
        &fa_s(imp(
            app1(g_s0.clone(), CanonicalTerm::Bound(0)),
            iff(
                app2(6, CanonicalTerm::Bound(0), bot.clone()),
                eq_s(CanonicalTerm::Bound(0), bot.clone()),
            ),
        )),
    );
    let ax_sub_ins = check_closed(
        &gt,
        &fa_s(imp(
            app1(g_s0.clone(), CanonicalTerm::Bound(0)),
            fa_s(fa_s(imp(
                app1(g_s0.clone(), CanonicalTerm::Bound(0)),
                iff(
                    app2(
                        6,
                        CanonicalTerm::Bound(2),
                        app2(8, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                    ),
                    and(
                        imp(
                            app2(7, CanonicalTerm::Bound(1), CanonicalTerm::Bound(2)),
                            app2(
                                6,
                                app2(
                                    9,
                                    CanonicalTerm::Bound(2),
                                    app2(8, CanonicalTerm::Bound(1), bot.clone()),
                                ),
                                CanonicalTerm::Bound(0),
                            ),
                        ),
                        imp(
                            not(app2(7, CanonicalTerm::Bound(1), CanonicalTerm::Bound(2))),
                            app2(6, CanonicalTerm::Bound(2), CanonicalTerm::Bound(0)),
                        ),
                    ),
                ),
            ))),
        )),
    );
    let ax_fin_bot = check_closed(&gt, &app1(finite.clone(), bot.clone()));
    let ax_fin_ins = check_closed(
        &gt,
        &fa_s(imp(
            app1(g_s0.clone(), CanonicalTerm::Bound(0)),
            fa_s(imp(
                app1(finite.clone(), CanonicalTerm::Bound(1)),
                app1(
                    finite.clone(),
                    app2(8, CanonicalTerm::Bound(0), CanonicalTerm::Bound(1)),
                ),
            )),
        )),
    );
    let ax_fin_induct = check_closed(
        &gt,
        &fa_s(imp(
            app1(g_s0.clone(), CanonicalTerm::Bound(0)),
            fa_p(imp(
                app1(finite.clone(), CanonicalTerm::Bound(1)),
                imp(
                    app1(CanonicalTerm::Bound(0), bot.clone()),
                    imp(
                        fa_s(fa_s(imp(
                            app1(g_s0.clone(), CanonicalTerm::Bound(0)),
                            imp(
                                app1(finite.clone(), CanonicalTerm::Bound(0)),
                                imp(
                                    app1(CanonicalTerm::Bound(2), CanonicalTerm::Bound(0)),
                                    app1(
                                        CanonicalTerm::Bound(2),
                                        app2(8, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                                    ),
                                ),
                            ),
                        ))),
                        app1(CanonicalTerm::Bound(0), CanonicalTerm::Bound(1)),
                    ),
                ),
            )),
        )),
    );
    let ax_fin_vb = check_closed(&gt, &app1(finite.clone(), vb.clone()));
    let ax_sub_ab = check_closed(&gt, &app2(6, va.clone(), vb));

    let prems = [
        SolverPremise { name: "g_bot", fact: &ax_g_bot, source: PremiseSource::Imported },
        SolverPremise { name: "g_va", fact: &ax_g_va, source: PremiseSource::Imported },
        SolverPremise { name: "g_vb", fact: &ax_g_vb, source: PremiseSource::Imported },
        SolverPremise { name: "g_diff", fact: &ax_g_diff, source: PremiseSource::Imported },
        SolverPremise { name: "g_ins", fact: &ax_g_ins, source: PremiseSource::Imported },
        SolverPremise { name: "ins_diff", fact: &ax_ins_diff, source: PremiseSource::Imported },
        SolverPremise { name: "sub_bot", fact: &ax_sub_bot, source: PremiseSource::Imported },
        SolverPremise { name: "sub_ins", fact: &ax_sub_ins, source: PremiseSource::Imported },
        SolverPremise { name: "fin_bot", fact: &ax_fin_bot, source: PremiseSource::Imported },
        SolverPremise { name: "fin_ins", fact: &ax_fin_ins, source: PremiseSource::Imported },
        SolverPremise { name: "fin_induct", fact: &ax_fin_induct, source: PremiseSource::Imported },
        SolverPremise { name: "fin_vb", fact: &ax_fin_vb, source: PremiseSource::Imported },
        SolverPremise { name: "sub_ab", fact: &ax_sub_ab, source: PremiseSource::Imported },
    ];
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(&ctx, &app1(finite, va));
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let cfg = SolverConfig {
        enable_direct: false,
        enable_congruence: false,
        enable_prop_inst: false,
        ..SolverConfig::enabled_default()
    };
    let SolveOutcome::Proved(solved) = solve(&prob, &cfg) else {
        panic!("generalized guarded HO induction + curried backchain split must prove cleanly");
    };
    assert_eq!(solved.engine, "ho_reduce");
    let imports: Vec<_> = solved
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);
}

#[test]
fn goal_split_backchain_head_rank_and_guarded_atomic_ih_replays() {
    let foundation = checked_foundation().expect("foundation");
    let s1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let s2 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s1.clone()));
    let p1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 | 2 => Some(CoreType::Set),          // nil, z
        3 | 4 | 5 => Some(s1.clone()),         // s, foo, bar
        6 | 7 | 8 | 9 => Some(s2.clone()),     // cons, app, occ, add
        10 | 11 => Some(p1.clone()),           // list, ok
        _ => None,
    });
    let app1 = |f: u32, a: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(CanonicalTerm::Global(f)), Arc::new(a))
    };
    let app2 = |f: u32, a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(app1(f, a)), Arc::new(b))
    };
    let eq_s = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(a), Arc::new(b))
    };
    let imp = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(a), Arc::new(b))
    };
    let and = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::And(Arc::new(a), Arc::new(b))
    };
    let or = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Or(Arc::new(a), Arc::new(b))
    };
    let fa_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let ex_s = |b: CanonicalTerm<u32>| CanonicalTerm::Exists(CoreType::Set, Arc::new(b));

    let nil = CanonicalTerm::Global(1);
    let z = CanonicalTerm::Global(2);

    // 6 unrelated Eq(Set) decomposable-antecedent distractors placed BEFORE the real induction
    // premise so Pillar 25C's `EqSet(l, r)` head-ranking is strictly exercised!
    let mut distractors = Vec::new();
    for _ in 0..6 {
        distractors.push(check_closed(
            &gt,
            &imp(
                and(
                    eq_s(app1(4, nil.clone()), app1(5, nil.clone())),
                    eq_s(app1(4, z.clone()), app1(5, z.clone())),
                ),
                fa_s(eq_s(
                    app1(4, CanonicalTerm::Bound(0)),
                    app1(5, CanonicalTerm::Bound(0)),
                )),
            ),
        ));
    }
    let ax_app_nil = check_closed(
        &gt,
        &fa_s(eq_s(
            app2(7, nil.clone(), CanonicalTerm::Bound(0)),
            CanonicalTerm::Bound(0),
        )),
    );
    let ax_app_cons = check_closed(
        &gt,
        &fa_s(fa_s(fa_s(eq_s(
            app2(
                7,
                app2(6, CanonicalTerm::Bound(2), CanonicalTerm::Bound(1)),
                CanonicalTerm::Bound(0),
            ),
            app2(
                6,
                CanonicalTerm::Bound(2),
                app2(7, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
            ),
        )))),
    );
    let ax_occ_nil = check_closed(
        &gt,
        &fa_s(eq_s(app2(8, CanonicalTerm::Bound(0), nil.clone()), z.clone())),
    );
    let ax_occ_cons = check_closed(
        &gt,
        &fa_s(fa_s(fa_s(eq_s(
            app2(
                8,
                CanonicalTerm::Bound(2),
                app2(6, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
            ),
            app1(3, app2(8, CanonicalTerm::Bound(2), CanonicalTerm::Bound(0))),
        )))),
    );
    let ax_add_z = check_closed(
        &gt,
        &fa_s(eq_s(
            app2(9, z.clone(), CanonicalTerm::Bound(0)),
            CanonicalTerm::Bound(0),
        )),
    );
    let ax_add_s = check_closed(
        &gt,
        &fa_s(fa_s(eq_s(
            app2(9, app1(3, CanonicalTerm::Bound(1)), CanonicalTerm::Bound(0)),
            app1(3, app2(9, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0))),
        ))),
    );
    // Explicit Prolog-style induction axiom with unguarded `Xx` + conjunctive guard
    // `(list(Xl2) ∧ ok(Xx))` in the universally quantified atomic `Eq(Set)` IH!
    let p_of = |l1: CanonicalTerm<u32>| {
        fa_s(fa_s(imp(
            and(
                app1(10, CanonicalTerm::Bound(0)),
                app1(11, CanonicalTerm::Bound(1)),
            ),
            eq_s(
                app2(
                    8,
                    CanonicalTerm::Bound(1),
                    app2(
                        7,
                        felix_core::shift_canonical(2, 0, &l1),
                        CanonicalTerm::Bound(0),
                    ),
                ),
                app2(
                    9,
                    app2(
                        8,
                        CanonicalTerm::Bound(1),
                        felix_core::shift_canonical(2, 0, &l1),
                    ),
                    app2(8, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                ),
            ),
        )))
    };
    let ax_ind = check_closed(
        &gt,
        &imp(
            fa_s(imp(
                or(
                    ex_s(ex_s(and(
                        eq_s(
                            CanonicalTerm::Bound(2),
                            app2(6, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                        ),
                        and(
                            app1(10, CanonicalTerm::Bound(0)),
                            p_of(CanonicalTerm::Bound(0)),
                        ),
                    ))),
                    eq_s(CanonicalTerm::Bound(0), nil),
                ),
                p_of(CanonicalTerm::Bound(0)),
            )),
            fa_s(imp(
                app1(10, CanonicalTerm::Bound(0)),
                p_of(CanonicalTerm::Bound(0)),
            )),
        ),
    );

    let mut prems: Vec<SolverPremise<'_, u32>> = distractors
        .iter()
        .map(|d| SolverPremise {
            name: "distractor",
            fact: d,
            source: PremiseSource::Imported,
        })
        .collect();
    prems.extend([
        SolverPremise { name: "app_nil", fact: &ax_app_nil, source: PremiseSource::Imported },
        SolverPremise { name: "app_cons", fact: &ax_app_cons, source: PremiseSource::Imported },
        SolverPremise { name: "occ_nil", fact: &ax_occ_nil, source: PremiseSource::Imported },
        SolverPremise { name: "occ_cons", fact: &ax_occ_cons, source: PremiseSource::Imported },
        SolverPremise { name: "add_z", fact: &ax_add_z, source: PremiseSource::Imported },
        SolverPremise { name: "add_s", fact: &ax_add_s, source: PremiseSource::Imported },
        SolverPremise { name: "induction", fact: &ax_ind, source: PremiseSource::Imported },
    ]);
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(
        &ctx,
        &fa_s(fa_s(fa_s(imp(
            and(
                app1(10, CanonicalTerm::Bound(1)),
                and(
                    app1(10, CanonicalTerm::Bound(0)),
                    app1(11, CanonicalTerm::Bound(2)),
                ),
            ),
            eq_s(
                app2(
                    8,
                    CanonicalTerm::Bound(2),
                    app2(7, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                ),
                app2(
                    9,
                    app2(8, CanonicalTerm::Bound(2), CanonicalTerm::Bound(1)),
                    app2(8, CanonicalTerm::Bound(2), CanonicalTerm::Bound(0)),
                ),
            ),
        )))),
    );
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert!(
        crate::engines::goal_split::should_attempt_tier2(&prob),
        "goal_split Tier-2 detector must recognize exact EqSet induction premise past distractors"
    );
    let mut t2_budget = crate::engines::BudgetTracker::new_tier2(SolverBudget {
        max_work: 32_768,
        max_clauses: 4_096,
        max_proof_nodes: 16_384,
    });
    let mut rec = crate::reconstruct::ProofReconstructor::new(&ctx, &prems, 0, 16_384);
    let crate::engines::EngineResult::Proved { proof, .. } =
        crate::engines::goal_split::run(&prob, &mut t2_budget, &mut rec)
    else {
        panic!("goal_split backchain must rank exact EqSet induction ahead of distractors");
    };
    let used_premises = rec.into_used_premises();
    let imports: Vec<_> = used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &proof);
}

#[test]
fn ho_reduce_deep_linear_conjunction_premise_unpack_replays() {
    let foundation = checked_foundation().expect("foundation");
    let p1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let ho_op = CoreType::Arrow(Arc::new(p1.clone()), Arc::new(p1.clone()));
    let p1_gt = p1.clone();
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 => Some(CoreType::Set),      // w0
        2 => Some(p1_gt.clone()),      // base_p
        3 => Some(ho_op.clone()),      // box_op : (Set->Prop)->(Set->Prop)
        4..=20 => Some(CoreType::Prop), // filler props
        _ => None,
    });
    let app1 = |f: CanonicalTerm<u32>, a: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(a))
    };
    let iff = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Prop, Arc::new(a), Arc::new(b))
    };
    let and = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::And(Arc::new(a), Arc::new(b))
    };
    let fa_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let fa_p = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(p1.clone(), Arc::new(b));

    let w0 = CanonicalTerm::Global(1);
    let base_p = CanonicalTerm::Global(2);
    let box_op = CanonicalTerm::Global(3);

    // Put the needed HO definition `∀P w. box_op(P, w) <=> P(w)` and base fact `base_p(w0)`
    // at left-nesting depth 13 (> old depth-8 cap!) inside a compact (< 512 nodes) bundle!
    let def_box = fa_p(fa_s(iff(
        app1(
            app1(box_op.clone(), CanonicalTerm::Bound(1)),
            CanonicalTerm::Bound(0),
        ),
        app1(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
    )));
    let mut bundle = and(def_box, app1(base_p.clone(), w0.clone()));
    for id in 4u32..=16u32 {
        bundle = and(bundle, CanonicalTerm::Global(id));
    }
    let ax_bundle = check_closed(&gt, &bundle);
    let prems = [SolverPremise {
        name: "deep_bundle",
        fact: &ax_bundle,
        source: PremiseSource::Imported,
    }];
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(&ctx, &app1(app1(box_op, base_p), w0));
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let cfg = SolverConfig {
        enable_direct: false,
        enable_congruence: false,
        enable_prop_inst: false,
        ..SolverConfig::enabled_default()
    };
    let SolveOutcome::Proved(solved) = solve(&prob, &cfg) else {
        panic!("ho_reduce must unpack deep linear-spine conjunctions past depth 8");
    };
    assert_eq!(solved.engine, "ho_reduce");
    let imports: Vec<_> = solved
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);
}

#[test]
fn superposition_rewrite_eval_many_sorted_and_reversed_const_abbr_safe_and_replays() {
    let foundation = checked_foundation().expect("foundation");
    let s1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let s2 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s1.clone()));
    let p2s = CoreType::Arrow(Arc::new(CoreType::Prop), Arc::new(CoreType::Set));
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 | 2 | 3 | 4 => Some(CoreType::Set), // z, btrue, bfalse, two
        5 | 6 | 7 => Some(s1.clone()),        // s, notb, prop
        8 | 9 => Some(s2.clone()),            // eq_nat, eq_bool
        10 => Some(p2s.clone()),              // from_prop : Prop -> Set (non-Set arg!)
        11 => Some(CoreType::Prop),           // p0 : Prop
        _ => None,
    });
    let app1 = |f: u32, a: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(CanonicalTerm::Global(f)), Arc::new(a))
    };
    let app2 = |f: u32, a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(app1(f, a)), Arc::new(b))
    };
    let eq_s = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(a), Arc::new(b))
    };
    let fa_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let ex_s = |b: CanonicalTerm<u32>| CanonicalTerm::Exists(CoreType::Set, Arc::new(b));

    let z = CanonicalTerm::Global(1);
    let btrue = CanonicalTerm::Global(2);
    let bfalse = CanonicalTerm::Global(3);
    let two = CanonicalTerm::Global(4);

    // Reversed ground constant abbreviation: s(s(z)) = two (must NOT mark `s` as defined!)
    let ax_two_rev = check_closed(&gt, &eq_s(app1(5, app1(5, z.clone())), two.clone()));
    // Distractor equation involving non-Set-arg function `from_prop : Prop -> Set`
    let ax_from_prop = check_closed(&gt, &eq_s(app1(10, CanonicalTerm::Global(11)), z.clone()));
    let ax_not_t = check_closed(&gt, &eq_s(app1(6, btrue.clone()), bfalse.clone()));
    let ax_not_f = check_closed(&gt, &eq_s(app1(6, bfalse.clone()), btrue.clone()));
    let ax_eq_b_refl = check_closed(
        &gt,
        &fa_s(eq_s(
            app2(9, CanonicalTerm::Bound(0), CanonicalTerm::Bound(0)),
            btrue.clone(),
        )),
    );
    let ax_eq_n_refl = check_closed(
        &gt,
        &fa_s(eq_s(
            app2(8, CanonicalTerm::Bound(0), CanonicalTerm::Bound(0)),
            btrue.clone(),
        )),
    );
    let ax_eq_n_ss = check_closed(
        &gt,
        &fa_s(fa_s(eq_s(
            app2(
                8,
                app1(5, CanonicalTerm::Bound(1)),
                app1(5, CanonicalTerm::Bound(0)),
            ),
            app2(8, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
        ))),
    );
    let ax_eq_n_zs = check_closed(
        &gt,
        &fa_s(eq_s(
            app2(8, z.clone(), app1(5, CanonicalTerm::Bound(0))),
            bfalse.clone(),
        )),
    );
    let ax_eq_n_sz = check_closed(
        &gt,
        &fa_s(eq_s(
            app2(8, app1(5, CanonicalTerm::Bound(0)), z),
            bfalse.clone(),
        )),
    );
    // prop(X) = notb(eq_nat(X, two)) -> witness X = s(s(z)) must be enumerated (proving `s`
    // remained a constructor despite reversed `s(s(z)) = two` and `from_prop` stayed filtered!).
    let ax_prop = check_closed(
        &gt,
        &fa_s(eq_s(
            app1(7, CanonicalTerm::Bound(0)),
            app1(6, app2(8, CanonicalTerm::Bound(0), two)),
        )),
    );
    let prems = [
        SolverPremise { name: "two_rev", fact: &ax_two_rev, source: PremiseSource::Imported },
        SolverPremise { name: "from_prop", fact: &ax_from_prop, source: PremiseSource::Imported },
        SolverPremise { name: "not_t", fact: &ax_not_t, source: PremiseSource::Imported },
        SolverPremise { name: "not_f", fact: &ax_not_f, source: PremiseSource::Imported },
        SolverPremise { name: "eq_b_refl", fact: &ax_eq_b_refl, source: PremiseSource::Imported },
        SolverPremise { name: "eq_n_refl", fact: &ax_eq_n_refl, source: PremiseSource::Imported },
        SolverPremise { name: "eq_n_ss", fact: &ax_eq_n_ss, source: PremiseSource::Imported },
        SolverPremise { name: "eq_n_zs", fact: &ax_eq_n_zs, source: PremiseSource::Imported },
        SolverPremise { name: "eq_n_sz", fact: &ax_eq_n_sz, source: PremiseSource::Imported },
        SolverPremise { name: "prop", fact: &ax_prop, source: PremiseSource::Imported },
    ];
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(
        &ctx,
        &ex_s(eq_s(
            app2(9, app1(7, CanonicalTerm::Bound(0)), bfalse),
            btrue,
        )),
    );
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let cfg = SolverConfig {
        enable_direct: false,
        enable_congruence: false,
        enable_prop_inst: false,
        ..SolverConfig::enabled_default()
    };
    let SolveOutcome::Proved(solved) = solve(&prob, &cfg) else {
        panic!("rewrite_eval must handle reversed constant abbr and non-Set-arg symbols cleanly");
    };
    let imports: Vec<_> = solved
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);
}

#[test]
fn goal_split_unguarded_induction_no_self_backchain_and_replays() {
    let foundation = checked_foundation().expect("foundation");
    let s1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let p1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 => Some(CoreType::Set), // z
        2 => Some(s1.clone()),    // s
        3 => Some(p1.clone()),    // p
        _ => None,
    });
    let app1 = |f: u32, a: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(CanonicalTerm::Global(f)), Arc::new(a))
    };
    let imp = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(a), Arc::new(b))
    };
    let and = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::And(Arc::new(a), Arc::new(b))
    };
    let fa_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let z = CanonicalTerm::Global(1);

    let ax_base = check_closed(&gt, &app1(3, z.clone()));
    let ax_step = check_closed(
        &gt,
        &fa_s(imp(
            app1(3, CanonicalTerm::Bound(0)),
            app1(3, app1(2, CanonicalTerm::Bound(0))),
        )),
    );
    // Unguarded induction `(p(z) ∧ (∀n. p(n) => p(s(n)))) => ∀n. p(n)`:
    // `allow_backchain = false` inside `try_backchain_imp` must prevent depth-1 self-backchain!
    let ax_ind = check_closed(
        &gt,
        &imp(
            and(
                app1(3, z),
                fa_s(imp(
                    app1(3, CanonicalTerm::Bound(0)),
                    app1(3, app1(2, CanonicalTerm::Bound(0))),
                )),
            ),
            fa_s(app1(3, CanonicalTerm::Bound(0))),
        ),
    );
    let prems = [
        SolverPremise { name: "base", fact: &ax_base, source: PremiseSource::Imported },
        SolverPremise { name: "step", fact: &ax_step, source: PremiseSource::Imported },
        SolverPremise { name: "ind", fact: &ax_ind, source: PremiseSource::Imported },
    ];
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(&ctx, &fa_s(app1(3, CanonicalTerm::Bound(0))));
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut t2_budget = crate::engines::BudgetTracker::new_tier2(SolverBudget {
        max_work: 16_384,
        max_clauses: 2_048,
        max_proof_nodes: 8_192,
    });
    let mut rec = crate::reconstruct::ProofReconstructor::new(&ctx, &prems, 0, 8_192);
    let crate::engines::EngineResult::Proved { proof, .. } =
        crate::engines::goal_split::run(&prob, &mut t2_budget, &mut rec)
    else {
        panic!("unguarded induction must prove cleanly in goal_split without self-backchain");
    };
    assert!(
        rec.proof_nodes() < 64,
        "proof must be compact without redundant depth-1 double induction (got {} nodes)",
        rec.proof_nodes()
    );
    let used = rec.into_used_premises();
    let imports: Vec<_> = used.iter().map(|&ix| prems[ix].fact.clone()).collect();
    assert_replays(&ctx, &imports, &goal, &proof);
}

#[test]
fn ho_reduce_discharge_exhaustion_implication_replays() {
    let foundation = checked_foundation().expect("foundation");
    let s1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let p1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let p1_gt = p1.clone();
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 => Some(CoreType::Set), // z
        2 | 3 => Some(s1.clone()), // s, pred
        4 => Some(p1_gt.clone()),  // ok
        _ => None,
    });
    let app1 = |f: CanonicalTerm<u32>, a: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(a))
    };
    let eq_s = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(a), Arc::new(b))
    };
    let imp = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(a), Arc::new(b))
    };
    let and = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::And(Arc::new(a), Arc::new(b))
    };
    let fa_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let fa_p = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(p1.clone(), Arc::new(b));

    let z = CanonicalTerm::Global(1);
    let s = CanonicalTerm::Global(2);
    let pred = CanonicalTerm::Global(3);
    let ok = CanonicalTerm::Global(4);

    // Peano induction schema (NO explicit exhaustion axiom!) + `pred(z) = z`, `pred(s(x)) = x`,
    // `ok(z)`, `∀x. ok(s(x))`: `discharge_exhaustion_implication` derives `∀n. n = z ∨ ∃k. n = s(k)`.
    let ax_ind = check_closed(
        &gt,
        &fa_p(imp(
            and(
                app1(CanonicalTerm::Bound(0), z.clone()),
                fa_s(imp(
                    app1(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                    app1(
                        CanonicalTerm::Bound(1),
                        app1(s.clone(), CanonicalTerm::Bound(0)),
                    ),
                )),
            ),
            fa_s(app1(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0))),
        )),
    );
    let ax_pred_z = check_closed(&gt, &eq_s(app1(pred.clone(), z.clone()), z.clone()));
    let ax_pred_s = check_closed(
        &gt,
        &fa_s(eq_s(
            app1(pred.clone(), app1(s.clone(), CanonicalTerm::Bound(0))),
            CanonicalTerm::Bound(0),
        )),
    );
    let ax_ok_z = check_closed(&gt, &app1(ok.clone(), z.clone()));
    let ax_ok_s = check_closed(&gt, &fa_s(app1(ok.clone(), app1(s, CanonicalTerm::Bound(0)))));

    let prems = [
        SolverPremise { name: "ind", fact: &ax_ind, source: PremiseSource::Imported },
        SolverPremise { name: "pred_z", fact: &ax_pred_z, source: PremiseSource::Imported },
        SolverPremise { name: "pred_s", fact: &ax_pred_s, source: PremiseSource::Imported },
        SolverPremise { name: "ok_z", fact: &ax_ok_z, source: PremiseSource::Imported },
        SolverPremise { name: "ok_s", fact: &ax_ok_s, source: PremiseSource::Imported },
    ];
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(&ctx, &fa_s(app1(ok, app1(pred, CanonicalTerm::Bound(0)))));
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let cfg = SolverConfig {
        enable_direct: false,
        enable_congruence: false,
        enable_prop_inst: false,
        ..SolverConfig::enabled_default()
    };
    let SolveOutcome::Proved(solved) = solve(&prob, &cfg) else {
        panic!("ho_reduce exhaustion discharge must derive cases theorem and prove cleanly");
    };
    assert_eq!(solved.engine, "ho_reduce");
    let imports: Vec<_> = solved
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);
}

fn assert_superposition_directly_proves_and_replays(
    prob: &SolverProblem<'_, u32>,
    tier2: bool,
    msg: &str,
) {
    let budget_cfg = SolverBudget::default();
    let mut budget = if tier2 {
        crate::engines::BudgetTracker::new_tier2(budget_cfg)
    } else {
        crate::engines::BudgetTracker::new(budget_cfg)
    };
    let mut rec = ProofReconstructor::new(
        prob.ctx,
        prob.premises,
        prob.import_base,
        budget_cfg.max_proof_nodes,
    );
    match crate::engines::superposition::run(prob, &mut budget, &mut rec) {
        crate::engines::EngineResult::Proved { proof, .. } => {
            let imports: Vec<_> = rec
                .into_used_premises()
                .into_iter()
                .map(|ix| prob.premises[ix].fact.clone())
                .collect();
            assert_replays(prob.ctx, &imports, prob.goal, &proof);
        }
        other => panic!("{msg}: expected direct superposition::run Proved, got {other:?}"),
    }
}

#[test]
fn superposition_r26_bool_eq_simp_p0_fool_axioms_and_in_loop_expand_replays() {
    let foundation = checked_foundation().expect("foundation");
    let p_to_p = CoreType::Arrow(Arc::new(CoreType::Prop), Arc::new(CoreType::Prop));
    let s_to_p = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let s_to_p_gt = s_to_p.clone();
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 | 2 | 3 => Some(CoreType::Prop), // a, b, c : Prop
        4 => Some(CoreType::Set),          // s0 : Set
        10 => Some(p_to_p.clone()),        // P_o : Prop -> Prop
        11 | 12 => Some(s_to_p_gt.clone()), // F, G : Set -> Prop
        _ => None,
    });
    let c = CanonicalTerm::Global(3);
    let s0 = CanonicalTerm::Global(4);
    let p_o = CanonicalTerm::Global(10);
    let f = CanonicalTerm::Global(11);
    let g = CanonicalTerm::Global(12);
    let eq_o = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Prop, Arc::new(x), Arc::new(y))
    };
    let not = |x: CanonicalTerm<u32>| CanonicalTerm::Not(Arc::new(x));
    let or = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Or(Arc::new(x), Arc::new(y))
    };
    let imp = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(x), Arc::new(y))
    };
    let app = |fun: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(fun), Arc::new(x))
    };
    let fa_o = |body: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Prop, Arc::new(body));

    // 1. All 4 orientations where `BoolEqSimp` rewrites a variable/constant
    //    equality `+(X = ⊥) / +(⊥ = X) / -(X = ⊤) / -(⊤ = X)` and grounds `X := ⊤`!
    //    Each clause `∀X:Prop. lit(X) ∨ c` is equivalent to `∀X. ¬X ∨ c`, hence `c` via `X := ⊤`.
    for (idx, lit_fn) in [
        eq_o(CanonicalTerm::Bound(0), CanonicalTerm::Falsum),
        eq_o(CanonicalTerm::Falsum, CanonicalTerm::Bound(0)),
        not(eq_o(CanonicalTerm::Bound(0), CanonicalTerm::Truth)),
        not(eq_o(CanonicalTerm::Truth, CanonicalTerm::Bound(0))),
    ]
    .into_iter()
    .enumerate()
    {
        let ax = check_closed(&gt, &fa_o(or(lit_fn, c.clone())));
        let prems = [SolverPremise {
            name: "ax",
            fact: &ax,
            source: PremiseSource::Imported,
        }];
        let ctx = ProofContext::root(foundation.clone(), gt.clone());
        let goal = check_scoped(&ctx, &c);
        let prob = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &prems,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        assert_superposition_directly_proves_and_replays(
            &prob,
            true,
            &format!("BoolEqSimp orientation {idx} must reconstruct cleanly"),
        );
    }

    // 2. `FoolAxiom::TruthIsTrue` & `FoolAxiom::FalsumIsFalse` must NEVER be
    //    deleted as Boolean tautologies in `seeds.rs` / `reduction.rs`!
    for (name, body, goal_arg) in [
        (
            "truth_is_true",
            imp(
                CanonicalTerm::Bound(0),
                app(p_o.clone(), CanonicalTerm::Bound(0)),
            ),
            CanonicalTerm::Truth,
        ),
        (
            "falsum_is_false",
            imp(
                not(CanonicalTerm::Bound(0)),
                app(p_o.clone(), CanonicalTerm::Bound(0)),
            ),
            CanonicalTerm::Falsum,
        ),
    ] {
        let ax = check_closed(&gt, &fa_o(body));
        let prems = [SolverPremise {
            name,
            fact: &ax,
            source: PremiseSource::Imported,
        }];
        let ctx = ProofContext::root(foundation.clone(), gt.clone());
        let goal = check_scoped(&ctx, &app(p_o.clone(), goal_arg));
        let prob = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &prems,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        assert_superposition_directly_proves_and_replays(
            &prob,
            true,
            &format!("FOOL axiom completeness ({name})"),
        );
    }

    // 3. Real in-loop `BoolEqExpand`: `F =_{Set→Prop} G`, `F s0`, `∀p:Prop. P_o p → P_o p` (forces
    //    FOOL) ⊢ `G s0`. `F = G` is an arrow equality; `ArgCong` derives `HoApp(F, X) =_Prop HoApp(G, X)`
    //    inside saturation (never top-level CNF), and `BoolEqExpand` splits it to bridge `F s0 ⊢ G s0`!
    let ax_fg = check_closed(
        &gt,
        &CanonicalTerm::Eq(s_to_p, Arc::new(f.clone()), Arc::new(g.clone())),
    );
    let ax_fs0 = check_closed(&gt, &app(f, s0.clone()));
    let ax_fool = check_closed(
        &gt,
        &fa_o(or(
            not(CanonicalTerm::Bound(0)),
            app(p_o, CanonicalTerm::Bound(0)),
        )),
    );
    let prems3 = [
        SolverPremise { name: "fg", fact: &ax_fg, source: PremiseSource::Imported },
        SolverPremise { name: "fs0", fact: &ax_fs0, source: PremiseSource::Imported },
        SolverPremise { name: "fool", fact: &ax_fool, source: PremiseSource::Imported },
    ];
    let ctx3 = ProofContext::root(foundation, gt);
    let goal3 = check_scoped(&ctx3, &app(g, s0));
    let prob3 = SolverProblem {
        ctx: &ctx3,
        goal: &goal3,
        premises: &prems3,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob3,
        true,
        "in-loop ArgCong + BoolEqExpand on SORT_PROP equality",
    );
}

#[test]
fn superposition_r26_pure_pred_var_and_leibniz_elim_replays() {
    let foundation = checked_foundation().expect("foundation");
    let s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let s2s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2o.clone()));
    let s2o_gt = s2o.clone();
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 | 2 | 3 | 4 => Some(CoreType::Set), // a, b, c, d
        10 | 11 => Some(s2o_gt.clone()),      // R, Q : Set -> Prop
        _ => None,
    });
    let app = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(x))
    };
    let not = |x: CanonicalTerm<u32>| CanonicalTerm::Not(Arc::new(x));
    let or = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Or(Arc::new(x), Arc::new(y))
    };
    let imp = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(x), Arc::new(y))
    };
    let eq_s = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(x), Arc::new(y))
    };
    let a = CanonicalTerm::Global(1);
    let b = CanonicalTerm::Global(2);
    let c = CanonicalTerm::Global(3);
    let d = CanonicalTerm::Global(4);
    let r = CanonicalTerm::Global(10);
    let q = CanonicalTerm::Global(11);

    let ax_leib = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            s2o.clone(),
            Arc::new(imp(
                app(CanonicalTerm::Bound(0), a.clone()),
                or(
                    app(CanonicalTerm::Bound(0), b.clone()),
                    app(CanonicalTerm::Bound(0), c.clone()),
                ),
            )),
        ),
    );
    let ax_pure_pos = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            s2o.clone(),
            Arc::new(or(
                app(CanonicalTerm::Bound(0), d.clone()),
                app(r.clone(), a.clone()),
            )),
        ),
    );
    let ax_pure_neg = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            s2o,
            Arc::new(or(
                not(app(CanonicalTerm::Bound(0), d.clone())),
                not(eq_s(a.clone(), c.clone())),
            )),
        ),
    );
    let prems = [
        SolverPremise { name: "ax_leib", fact: &ax_leib, source: PremiseSource::Imported },
        SolverPremise { name: "ax_pure_pos", fact: &ax_pure_pos, source: PremiseSource::Imported },
        SolverPremise { name: "ax_pure_neg", fact: &ax_pure_neg, source: PremiseSource::Imported },
    ];
    let ctx = ProofContext::root(foundation.clone(), gt.clone());
    let goal = check_scoped(&ctx, &app(r, b.clone()));
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob,
        true,
        "direct superposition PurePredVarElim + multi-occurrence unary LeibnizElim",
    );

    // Binary Leibniz directly inside superposition:
    // `∀P:(Set→Set→Prop). P a c → P b d`, `Q a`, `Q c` ⊢ `Q b ∧ Q d`
    let ax_leib2 = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            s2s2o,
            Arc::new(imp(
                app(app(CanonicalTerm::Bound(0), a.clone()), c.clone()),
                app(app(CanonicalTerm::Bound(0), b.clone()), d.clone()),
            )),
        ),
    );
    let ax_qa = check_closed(&gt, &app(q.clone(), a));
    let ax_qc = check_closed(&gt, &app(q.clone(), c));
    let prems2 = [
        SolverPremise { name: "ax_leib2", fact: &ax_leib2, source: PremiseSource::Imported },
        SolverPremise { name: "ax_qa", fact: &ax_qa, source: PremiseSource::Imported },
        SolverPremise { name: "ax_qc", fact: &ax_qc, source: PremiseSource::Imported },
    ];
    let ctx2 = ProofContext::root(foundation, gt);
    let goal2 = check_scoped(
        &ctx2,
        &CanonicalTerm::And(Arc::new(app(q.clone(), b)), Arc::new(app(q, d))),
    );
    let prob2 = SolverProblem {
        ctx: &ctx2,
        goal: &goal2,
        premises: &prems2,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob2,
        true,
        "direct superposition binary LeibnizElim",
    );
}

#[test]
fn superposition_r26_func_pred_and_curried_extensionality_replays() {
    let foundation = checked_foundation().expect("foundation");
    let s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let s2s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2s.clone()));
    let s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let f2o = CoreType::Arrow(Arc::new(s2s.clone()), Arc::new(CoreType::Prop));
    let f2s = CoreType::Arrow(Arc::new(s2s.clone()), Arc::new(CoreType::Set));
    let p2o = CoreType::Arrow(Arc::new(s2o.clone()), Arc::new(CoreType::Prop));
    let c2o = CoreType::Arrow(Arc::new(s2s2s.clone()), Arc::new(CoreType::Prop));
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 | 2 => Some(s2s.clone()),   // f, g : Set -> Set
        3 => Some(f2o.clone()),       // H : (Set -> Set) -> Prop
        4 | 5 => Some(s2o.clone()),   // P, Q : Set -> Prop
        6 => Some(p2o.clone()),       // K : (Set -> Prop) -> Prop
        7 | 8 => Some(s2s2s.clone()), // f2, g2 : Set -> Set -> Set
        9 => Some(c2o.clone()),       // M : (Set -> Set -> Set) -> Prop
        10 => Some(f2s.clone()),      // F : (Set -> Set) -> Set
        _ => None,
    });
    let app = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(x))
    };
    let eq_s = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(x), Arc::new(y))
    };
    let eq_o = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Prop, Arc::new(x), Arc::new(y))
    };
    let fa_s = |body: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(body));
    let f = CanonicalTerm::Global(1);
    let g = CanonicalTerm::Global(2);
    let h = CanonicalTerm::Global(3);
    let p = CanonicalTerm::Global(4);
    let q = CanonicalTerm::Global(5);
    let k = CanonicalTerm::Global(6);
    let f2 = CanonicalTerm::Global(7);
    let g2 = CanonicalTerm::Global(8);
    let m = CanonicalTerm::Global(9);
    let ff = CanonicalTerm::Global(10);

    // 1. Function extensionality WITHOUT any input `f = g` literal (direct superposition::run,
    //    both Tier-1 and Tier-2!): `(∀x:Set. f x = g x) ∧ H f ⊢ H g`
    let ax_pw_fg = check_closed(
        &gt,
        &fa_s(eq_s(
            app(f.clone(), CanonicalTerm::Bound(0)),
            app(g.clone(), CanonicalTerm::Bound(0)),
        )),
    );
    let ax_hf = check_closed(&gt, &app(h.clone(), f.clone()));
    let prems1 = [
        SolverPremise { name: "pw_fg", fact: &ax_pw_fg, source: PremiseSource::Imported },
        SolverPremise { name: "hf", fact: &ax_hf, source: PremiseSource::Imported },
    ];
    let ctx1 = ProofContext::root(foundation.clone(), gt.clone());
    let goal1 = check_scoped(&ctx1, &app(h, g.clone()));
    let prob1 = SolverProblem {
        ctx: &ctx1,
        goal: &goal1,
        premises: &prems1,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob1,
        false,
        "direct Tier-1 superposition FuncExt (A->Set, no input f=g)",
    );
    assert_superposition_directly_proves_and_replays(
        &prob1,
        true,
        "direct Tier-2 superposition FuncExt (A->Set, no input f=g)",
    );

    // 2. Predicate extensionality WITHOUT any input `P = Q` literal:
    //    `(∀x:Set. P x ↔ Q x) ∧ K P ⊢ K Q`
    let ax_pw_pq = check_closed(
        &gt,
        &fa_s(eq_o(
            app(p.clone(), CanonicalTerm::Bound(0)),
            app(q.clone(), CanonicalTerm::Bound(0)),
        )),
    );
    let ax_kp = check_closed(&gt, &app(k.clone(), p));
    let prems2 = [
        SolverPremise { name: "pw_pq", fact: &ax_pw_pq, source: PremiseSource::Imported },
        SolverPremise { name: "kp", fact: &ax_kp, source: PremiseSource::Imported },
    ];
    let ctx2 = ProofContext::root(foundation.clone(), gt.clone());
    let goal2 = check_scoped(&ctx2, &app(k, q));
    let prob2 = SolverProblem {
        ctx: &ctx2,
        goal: &goal2,
        premises: &prems2,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob2,
        true,
        "direct superposition FuncExt (A->Prop, no input P=Q)",
    );

    // 3. Curried 2-arg function extensionality WITHOUT input `f2 = g2` or partial `f2 x`:
    //    `(∀x,y:Set. f2 x y = g2 x y) ∧ M f2 ⊢ M g2`
    let ax_pw_curried = check_closed(
        &gt,
        &fa_s(fa_s(eq_s(
            app(
                app(f2.clone(), CanonicalTerm::Bound(1)),
                CanonicalTerm::Bound(0),
            ),
            app(
                app(g2.clone(), CanonicalTerm::Bound(1)),
                CanonicalTerm::Bound(0),
            ),
        ))),
    );
    let ax_mf2 = check_closed(&gt, &app(m.clone(), f2));
    let prems3 = [
        SolverPremise { name: "pw_curried", fact: &ax_pw_curried, source: PremiseSource::Imported },
        SolverPremise { name: "mf2", fact: &ax_mf2, source: PremiseSource::Imported },
    ];
    let ctx3 = ProofContext::root(foundation.clone(), gt.clone());
    let goal3 = check_scoped(&ctx3, &app(m, g2));
    let prob3 = SolverProblem {
        ctx: &ctx3,
        goal: &goal3,
        premises: &prems3,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob3,
        true,
        "direct superposition curried FuncExt (A->B->Set)",
    );

    // 4. Arrow-sorted argument inside `Eq(F(f), F(g))` (`F : (Set→Set) → Set`):
    //    `(∀x:Set. f x = g x) ⊢ F f = F g`
    let prems4 = [SolverPremise {
        name: "pw_fg",
        fact: &ax_pw_fg,
        source: PremiseSource::Imported,
    }];
    let ctx4 = ProofContext::root(foundation, gt);
    let goal4 = check_scoped(&ctx4, &eq_s(app(ff.clone(), f), app(ff, g)));
    let prob4 = SolverProblem {
        ctx: &ctx4,
        goal: &goal4,
        premises: &prems4,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob4,
        true,
        "direct superposition FuncExt inside Eq(F(f), F(g))",
    );
}

#[test]
fn superposition_r27_neg_ext_and_flex_flex_simplify_replays() {
    let foundation = checked_foundation().expect("foundation");
    let s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let s2s_gt = s2s.clone();
    let s2o_gt = s2o.clone();
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 | 2 => Some(CoreType::Set), // a, b : Set
        3 | 4 => Some(s2s_gt.clone()), // f, g : Set -> Set
        5 | 6 => Some(s2o_gt.clone()), // P, Q : Set -> Prop
        _ => None,
    });
    let app = |fun: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(fun), Arc::new(x))
    };
    let eq_s = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(x), Arc::new(y))
    };
    let eq_o = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Prop, Arc::new(x), Arc::new(y))
    };
    let not = |x: CanonicalTerm<u32>| CanonicalTerm::Not(Arc::new(x));
    let ex_s = |body: CanonicalTerm<u32>| CanonicalTerm::Exists(CoreType::Set, Arc::new(body));
    let a = CanonicalTerm::Global(1);
    let b = CanonicalTerm::Global(2);
    let f = CanonicalTerm::Global(3);
    let g = CanonicalTerm::Global(4);
    let p = CanonicalTerm::Global(5);
    let q = CanonicalTerm::Global(6);

    // 1. NegExt (A->Set): `(f ≠ g) ⊢ ∃x:Set. f x ≠ g x`
    let ax_f_neq_g = check_closed(
        &gt,
        &not(CanonicalTerm::Eq(s2s.clone(), Arc::new(f.clone()), Arc::new(g.clone()))),
    );
    let prems1 = [SolverPremise {
        name: "f_neq_g",
        fact: &ax_f_neq_g,
        source: PremiseSource::Imported,
    }];
    let ctx1 = ProofContext::root(foundation.clone(), gt.clone());
    let goal1 = check_scoped(
        &ctx1,
        &ex_s(not(eq_s(
            app(f, CanonicalTerm::Bound(0)),
            app(g, CanonicalTerm::Bound(0)),
        ))),
    );
    let prob1 = SolverProblem {
        ctx: &ctx1,
        goal: &goal1,
        premises: &prems1,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob1,
        true,
        "direct superposition NegExt (A->Set)",
    );

    // 2. NegExt (A->Prop without FOOL): `(P ≠ Q) ⊢ ∃x:Set. ¬(P x ↔ Q x)`
    let ax_p_neq_q = check_closed(
        &gt,
        &not(CanonicalTerm::Eq(s2o, Arc::new(p.clone()), Arc::new(q.clone()))),
    );
    let prems2 = [SolverPremise {
        name: "p_neq_q",
        fact: &ax_p_neq_q,
        source: PremiseSource::Imported,
    }];
    let ctx2 = ProofContext::root(foundation.clone(), gt.clone());
    let goal2 = check_scoped(
        &ctx2,
        &ex_s(not(eq_o(
            app(p, CanonicalTerm::Bound(0)),
            app(q, CanonicalTerm::Bound(0)),
        ))),
    );
    let prob2 = SolverProblem {
        ctx: &ctx2,
        goal: &goal2,
        premises: &prems2,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob2,
        true,
        "direct superposition NegExt (A->Prop without FOOL)",
    );

    // 3. FlexFlexSimplify: `(∀F,G:(Set→Set). F a ≠ G b) ⊢ ⊥`
    let ax_ff = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            s2s.clone(),
            Arc::new(CanonicalTerm::Forall(
                s2s,
                Arc::new(not(eq_s(
                    app(CanonicalTerm::Bound(1), a),
                    app(CanonicalTerm::Bound(0), b),
                ))),
            )),
        ),
    );
    let prems3 = [SolverPremise {
        name: "ff",
        fact: &ax_ff,
        source: PremiseSource::Imported,
    }];
    let ctx3 = ProofContext::root(foundation, gt);
    let goal3 = check_scoped(&ctx3, &CanonicalTerm::Falsum);
    let prob3 = SolverProblem {
        ctx: &ctx3,
        goal: &goal3,
        premises: &prems3,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob3,
        true,
        "direct superposition FlexFlexSimplify",
    );
}

#[test]
fn superposition_r27_imitate_project_dual_leibniz_and_prim_inst_replays() {
    let foundation = checked_foundation().expect("foundation");
    let s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let s2s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2o.clone()));
    let o2o = CoreType::Arrow(Arc::new(CoreType::Prop), Arc::new(CoreType::Prop));
    let p2o = CoreType::Arrow(Arc::new(s2o.clone()), Arc::new(CoreType::Prop));
    let s2o_gt = s2o.clone();
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 | 2 | 3 => Some(CoreType::Set), // a, b, c : Set
        10 => Some(s2o_gt.clone()),       // R : Set -> Prop
        11 => Some(p2o.clone()),          // H : (Set -> Prop) -> Prop
        _ => None,
    });
    let app = |fun: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(fun), Arc::new(x))
    };
    let eq_s = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(x), Arc::new(y))
    };
    let not = |x: CanonicalTerm<u32>| CanonicalTerm::Not(Arc::new(x));
    let imp = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(x), Arc::new(y))
    };
    let and = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::And(Arc::new(x), Arc::new(y))
    };
    let a = CanonicalTerm::Global(1);
    let b = CanonicalTerm::Global(2);
    let c = CanonicalTerm::Global(3);
    let r = CanonicalTerm::Global(10);
    let h = CanonicalTerm::Global(11);

    // 1. ImitateProject K-combinator: `(∀F:(Set→Set). F a = b → R (F c)) ⊢ R b`
    let ax_ck = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            s2s.clone(),
            Arc::new(imp(
                eq_s(app(CanonicalTerm::Bound(0), a.clone()), b.clone()),
                app(r.clone(), app(CanonicalTerm::Bound(0), c.clone())),
            )),
        ),
    );
    let prems1 = [SolverPremise { name: "ck", fact: &ax_ck, source: PremiseSource::Imported }];
    let ctx1 = ProofContext::root(foundation.clone(), gt.clone());
    let goal1 = check_scoped(&ctx1, &app(r.clone(), b.clone()));
    let prob1 = SolverProblem {
        ctx: &ctx1,
        goal: &goal1,
        premises: &prems1,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob1,
        true,
        "direct superposition ImitateProject K-combinator",
    );

    // 2. ImitateProject Projection: `(∀F:(Set→Set). F a = a → R (F b)) ⊢ R b`
    let ax_proj = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            s2s,
            Arc::new(imp(
                eq_s(app(CanonicalTerm::Bound(0), a.clone()), a.clone()),
                app(r.clone(), app(CanonicalTerm::Bound(0), b.clone())),
            )),
        ),
    );
    let prems2 = [SolverPremise { name: "proj", fact: &ax_proj, source: PremiseSource::Imported }];
    let ctx2 = ProofContext::root(foundation.clone(), gt.clone());
    let goal2 = check_scoped(&ctx2, &app(r, b.clone()));
    let prob2 = SolverProblem {
        ctx: &ctx2,
        goal: &goal2,
        premises: &prems2,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob2,
        true,
        "direct superposition ImitateProject projection",
    );

    // 3. Dual Leibniz: `(∀P:(Set→Prop). (P b ∧ P c) → P a)`, `a ≠ b`, `a ≠ c` ⊢ `⊥`
    let ax_dual = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            s2o.clone(),
            Arc::new(imp(
                and(
                    app(CanonicalTerm::Bound(0), b.clone()),
                    app(CanonicalTerm::Bound(0), c.clone()),
                ),
                app(CanonicalTerm::Bound(0), a.clone()),
            )),
        ),
    );
    let ax_ab = check_closed(&gt, &not(eq_s(a.clone(), b.clone())));
    let ax_ac = check_closed(&gt, &not(eq_s(a.clone(), c)));
    let prems3 = [
        SolverPremise { name: "dual", fact: &ax_dual, source: PremiseSource::Imported },
        SolverPremise { name: "ab", fact: &ax_ab, source: PremiseSource::Imported },
        SolverPremise { name: "ac", fact: &ax_ac, source: PremiseSource::Imported },
    ];
    let ctx3 = ProofContext::root(foundation.clone(), gt.clone());
    let goal3 = check_scoped(&ctx3, &CanonicalTerm::Falsum);
    let prob3 = SolverProblem {
        ctx: &ctx3,
        goal: &goal3,
        premises: &prems3,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob3,
        true,
        "direct superposition Dual LeibnizElim",
    );

    // 4. Shielded PrimInst (`P := λz. ⊥`): `(∀P:(Set→Prop). H P → P a)`, `(∀Q. H Q)` ⊢ `⊥`
    let ax_hp_pa = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            s2o.clone(),
            Arc::new(imp(
                app(h.clone(), CanonicalTerm::Bound(0)),
                app(CanonicalTerm::Bound(0), a.clone()),
            )),
        ),
    );
    let ax_hq = check_closed(
        &gt,
        &CanonicalTerm::Forall(s2o, Arc::new(app(h, CanonicalTerm::Bound(0)))),
    );
    let prems4 = [
        SolverPremise { name: "hp_pa", fact: &ax_hp_pa, source: PremiseSource::Imported },
        SolverPremise { name: "hq", fact: &ax_hq, source: PremiseSource::Imported },
    ];
    let ctx4 = ProofContext::root(foundation.clone(), gt.clone());
    let goal4 = check_scoped(&ctx4, &CanonicalTerm::Falsum);
    let prob4 = SolverProblem {
        ctx: &ctx4,
        goal: &goal4,
        premises: &prems4,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob4,
        true,
        "direct superposition shielded PrimitiveInstantiation",
    );

    // 5. Binary `eq2` PrimInst (`P := λx y. x = y`): `(∀P:(Set→Set→Prop). P a b → ¬P a a) ⊢ a ≠ b`
    let ax_eq2 = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            s2s2o,
            Arc::new(imp(
                app(app(CanonicalTerm::Bound(0), a.clone()), b.clone()),
                not(app(app(CanonicalTerm::Bound(0), a.clone()), a.clone())),
            )),
        ),
    );
    let prems5 = [SolverPremise { name: "eq2", fact: &ax_eq2, source: PremiseSource::Imported }];
    let ctx5 = ProofContext::root(foundation.clone(), gt.clone());
    let goal5 = check_scoped(&ctx5, &not(eq_s(a, b)));
    let prob5 = SolverProblem {
        ctx: &ctx5,
        goal: &goal5,
        premises: &prems5,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob5,
        true,
        "direct superposition binary eq2 PrimitiveInstantiation",
    );

    // 6. `Prop -> Prop` `PrimInst` (`λz. ¬z`): `(∀P:(Prop→Prop). P ⊥ → P ⊤) ⊢ ⊥`
    let ax_pnot = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            o2o,
            Arc::new(imp(
                app(CanonicalTerm::Bound(0), CanonicalTerm::Falsum),
                app(CanonicalTerm::Bound(0), CanonicalTerm::Truth),
            )),
        ),
    );
    let prems6 = [SolverPremise { name: "pnot", fact: &ax_pnot, source: PremiseSource::Imported }];
    let ctx6 = ProofContext::root(foundation, gt);
    let goal6 = check_scoped(&ctx6, &CanonicalTerm::Falsum);
    let prob6 = SolverProblem {
        ctx: &ctx6,
        goal: &goal6,
        premises: &prems6,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob6,
        true,
        "direct superposition Prop->Prop not PrimitiveInstantiation",
    );
}

#[test]
fn superposition_r28_nary_curried_lambda_def_unpack_and_partial_app_replays() {
    let foundation = checked_foundation().expect("foundation");
    let s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let s2s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2s.clone()));
    let s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let s2s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2o.clone()));
    let p2o = CoreType::Arrow(Arc::new(s2o.clone()), Arc::new(CoreType::Prop));
    // 7-ary Isabelle-style typeclass predicate:
    // tc7 : (Set->Set->Set) -> Set -> (Set->Set) -> (Set->Set->Prop) -> (Set->Set) -> Set -> Set -> Prop
    let tc7_ty = CoreType::Arrow(
        Arc::new(s2s2s.clone()),
        Arc::new(CoreType::Arrow(
            Arc::new(CoreType::Set),
            Arc::new(CoreType::Arrow(
                Arc::new(s2s.clone()),
                Arc::new(CoreType::Arrow(
                    Arc::new(s2s2o.clone()),
                    Arc::new(CoreType::Arrow(
                        Arc::new(s2s.clone()),
                        Arc::new(CoreType::Arrow(
                            Arc::new(CoreType::Set),
                            Arc::new(CoreType::Arrow(
                                Arc::new(CoreType::Set),
                                Arc::new(CoreType::Prop),
                            )),
                        )),
                    )),
                )),
            )),
        )),
    );
    // 3-ary Set-returning curried function: f3 : Set -> Set -> Set -> Set
    let s3s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2s2s.clone()));
    let f2o = CoreType::Arrow(Arc::new(s2s.clone()), Arc::new(CoreType::Prop));
    let s2s_gt = s2s.clone();
    let s2s2s_gt = s2s2s.clone();
    let s2o_gt = s2o.clone();
    let s2s2o_gt = s2s2o.clone();
    let p2o_gt = p2o.clone();
    let tc7_gt = tc7_ty.clone();
    let s3s_gt = s3s.clone();
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 => Some(tc7_gt.clone()),    // tc7 (7-ary curried typeclass pred)
        2 => Some(s2s2s_gt.clone()),  // plus : Set -> Set -> Set
        3 => Some(CoreType::Set),     // zero : Set
        4 => Some(s2s_gt.clone()),    // uminus : Set -> Set
        5 => Some(s2s2o_gt.clone()),  // leq : Set -> Set -> Prop
        6 => Some(s2s_gt.clone()),    // abs : Set -> Set
        7 | 8 => Some(CoreType::Set), // a, b : Set
        9 => Some(p2o_gt.clone()),    // sethood : (Set -> Prop) -> Prop
        10 => Some(s2o_gt.clone()),   // P0 : Set -> Prop
        11 => Some(s2o_gt.clone()),   // R0 : Set -> Prop
        12 | 13 => Some(s3s_gt.clone()), // f3, g3 : Set -> Set -> Set -> Set
        14 | 15 => Some(s2s2s_gt.clone()), // h2, k2 : Set -> Set -> Set
        16 => Some(f2o.clone()),      // H : (Set -> Set) -> Prop
        _ => None,
    });
    let app = |fun: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(fun), Arc::new(x))
    };
    let eq_s = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(x), Arc::new(y))
    };
    let fa_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let imp = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(x), Arc::new(y))
    };
    let and = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::And(Arc::new(x), Arc::new(y))
    };

    let tc7 = CanonicalTerm::Global(1);
    let plus = CanonicalTerm::Global(2);
    let zero = CanonicalTerm::Global(3);
    let uminus = CanonicalTerm::Global(4);
    let leq = CanonicalTerm::Global(5);
    let abs = CanonicalTerm::Global(6);
    let a = CanonicalTerm::Global(7);
    let b = CanonicalTerm::Global(8);
    let sethood = CanonicalTerm::Global(9);
    let p0 = CanonicalTerm::Global(10);
    let r0 = CanonicalTerm::Global(11);
    let f3 = CanonicalTerm::Global(12);
    let g3 = CanonicalTerm::Global(13);
    let h2 = CanonicalTerm::Global(14);
    let k2 = CanonicalTerm::Global(15);
    let hh = CanonicalTerm::Global(16);

    // 1. 7-ary curried λ-definition (exceeds previous 4-layer cap!):
    //    tc7 = λPl. λZ. λNeg. λLeq. λAbs. λX. λY.
    //            (Leq X Z → Abs X = Neg X) ∧ (Pl X Z = X)
    //    Binders inside body: Pl=6, Z=5, Neg=4, Leq=3, Abs=2, X=1, Y=0
    let body7 = and(
        imp(
            app(app(CanonicalTerm::Bound(3), CanonicalTerm::Bound(1)), CanonicalTerm::Bound(5)),
            eq_s(
                app(CanonicalTerm::Bound(2), CanonicalTerm::Bound(1)),
                app(CanonicalTerm::Bound(4), CanonicalTerm::Bound(1)),
            ),
        ),
        eq_s(
            app(app(CanonicalTerm::Bound(6), CanonicalTerm::Bound(1)), CanonicalTerm::Bound(5)),
            CanonicalTerm::Bound(1),
        ),
    );
    let lam7 = CanonicalTerm::Lam(
        s2s2s.clone(),
        Arc::new(CanonicalTerm::Lam(
            CoreType::Set,
            Arc::new(CanonicalTerm::Lam(
                s2s.clone(),
                Arc::new(CanonicalTerm::Lam(
                    s2s2o,
                    Arc::new(CanonicalTerm::Lam(
                        s2s.clone(),
                        Arc::new(CanonicalTerm::Lam(
                            CoreType::Set,
                            Arc::new(CanonicalTerm::Lam(CoreType::Set, Arc::new(body7))),
                        )),
                    )),
                )),
            )),
        )),
    );
    let ax_tc7_def = check_closed(
        &gt,
        &CanonicalTerm::Eq(tc7_ty, Arc::new(tc7.clone()), Arc::new(lam7)),
    );
    let ax_tc7_inst = check_closed(
        &gt,
        &app(
            app(
                app(
                    app(
                        app(app(app(tc7, plus.clone()), zero.clone()), uminus.clone()),
                        leq.clone(),
                    ),
                    abs.clone(),
                ),
                a.clone(),
            ),
            b.clone(),
        ),
    );
    let ax_leq_az = check_closed(&gt, &app(app(leq, a.clone()), zero));
    let prems1 = [
        SolverPremise { name: "tc7_def", fact: &ax_tc7_def, source: PremiseSource::Imported },
        SolverPremise { name: "tc7_inst", fact: &ax_tc7_inst, source: PremiseSource::Imported },
        SolverPremise { name: "leq_az", fact: &ax_leq_az, source: PremiseSource::Imported },
    ];
    let ctx1 = ProofContext::root(foundation.clone(), gt.clone());
    let goal1 = check_scoped(&ctx1, &eq_s(app(abs, a.clone()), app(uminus, a.clone())));
    let prob1 = SolverProblem {
        ctx: &ctx1,
        goal: &goal1,
        premises: &prems1,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob1,
        true,
        "direct superposition 7-ary curried LambdaDefUnpack",
    );

    // 2. Swapped 1-ary `cod == Prop` λ-definition (`(λP. ∀x. P x → R0 x) = sethood`):
    let lam_sh = CanonicalTerm::Lam(
        s2o,
        Arc::new(fa_s(imp(
            app(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
            app(r0.clone(), CanonicalTerm::Bound(0)),
        ))),
    );
    let ax_sh_def = check_closed(
        &gt,
        &CanonicalTerm::Eq(p2o, Arc::new(lam_sh), Arc::new(sethood.clone())),
    );
    let ax_sh_p0 = check_closed(&gt, &app(sethood, p0.clone()));
    let ax_p0_a = check_closed(&gt, &app(p0, a.clone()));
    let prems2 = [
        SolverPremise { name: "sh_def", fact: &ax_sh_def, source: PremiseSource::Imported },
        SolverPremise { name: "sh_p0", fact: &ax_sh_p0, source: PremiseSource::Imported },
        SolverPremise { name: "p0_a", fact: &ax_p0_a, source: PremiseSource::Imported },
    ];
    let ctx2 = ProofContext::root(foundation.clone(), gt.clone());
    let goal2 = check_scoped(&ctx2, &app(r0, a.clone()));
    let prob2 = SolverProblem {
        ctx: &ctx2,
        goal: &goal2,
        premises: &prems2,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob2,
        true,
        "direct superposition swapped 1-ary LambdaDefUnpack (sethood)",
    );

    // 3. Quantified `cod == Set` curried λ-definition: `∀y. f3 y = λx1 x2. g3 y x1 x2`
    let ax_f3_def = check_closed(
        &gt,
        &fa_s(CanonicalTerm::Eq(
            s2s2s,
            Arc::new(app(f3.clone(), CanonicalTerm::Bound(0))),
            Arc::new(CanonicalTerm::Lam(
                CoreType::Set,
                Arc::new(CanonicalTerm::Lam(
                    CoreType::Set,
                    Arc::new(app(
                        app(app(g3.clone(), CanonicalTerm::Bound(2)), CanonicalTerm::Bound(1)),
                        CanonicalTerm::Bound(0),
                    )),
                )),
            )),
        )),
    );
    let prems3 = [SolverPremise {
        name: "f3_def",
        fact: &ax_f3_def,
        source: PremiseSource::Imported,
    }];
    let ctx3 = ProofContext::root(foundation.clone(), gt.clone());
    let goal3 = check_scoped(
        &ctx3,
        &eq_s(
            app(app(app(f3, a.clone()), b.clone()), a.clone()),
            app(app(app(g3, a.clone()), b.clone()), a.clone()),
        ),
    );
    let prob3 = SolverProblem {
        ctx: &ctx3,
        goal: &goal3,
        premises: &prems3,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob3,
        true,
        "direct superposition quantified cod==Set LambdaDefUnpack",
    );

    // 4. Partial-application arrow global (`H (h2 a)` + `∀y. h2 a y = k2 a y` ⊢ `H (k2 a)`):
    let ax_pw_part = check_closed(
        &gt,
        &fa_s(eq_s(
            app(app(h2.clone(), a.clone()), CanonicalTerm::Bound(0)),
            app(app(k2.clone(), a.clone()), CanonicalTerm::Bound(0)),
        )),
    );
    let ax_hh_h2a = check_closed(&gt, &app(hh.clone(), app(h2, a.clone())));
    let prems4 = [
        SolverPremise { name: "pw_part", fact: &ax_pw_part, source: PremiseSource::Imported },
        SolverPremise { name: "hh_h2a", fact: &ax_hh_h2a, source: PremiseSource::Imported },
    ];
    let ctx4 = ProofContext::root(foundation, gt);
    let goal4 = check_scoped(&ctx4, &app(hh, app(k2, a)));
    let prob4 = SolverProblem {
        ctx: &ctx4,
        goal: &goal4,
        premises: &prems4,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob4,
        true,
        "direct superposition partial-application FuncExt",
    );
}

#[test]
fn superposition_r28_prop_domain_quant_curried_pred_ext_and_neq2_replays() {
    let foundation = checked_foundation().expect("foundation");
    let s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let s2s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2o.clone()));
    let o2o = CoreType::Arrow(Arc::new(CoreType::Prop), Arc::new(CoreType::Prop));
    let r2o = CoreType::Arrow(Arc::new(s2s2o.clone()), Arc::new(CoreType::Prop));
    let s2o_gt = s2o.clone();
    let s2s2o_gt = s2s2o.clone();
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 | 2 | 8 | 9 => Some(CoreType::Set), // a, b, c, d : Set
        3 | 4 => Some(s2o_gt.clone()),        // P, Q : Set -> Prop
        5 | 6 => Some(s2s2o_gt.clone()),      // R2, S2 : Set -> Set -> Prop
        7 => Some(r2o.clone()),               // M : (Set -> Set -> Prop) -> Prop
        _ => None,
    });
    let app = |fun: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(fun), Arc::new(x))
    };
    let eq_s = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(x), Arc::new(y))
    };
    let eq_o = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Prop, Arc::new(x), Arc::new(y))
    };
    let not = |x: CanonicalTerm<u32>| CanonicalTerm::Not(Arc::new(x));
    let or = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Or(Arc::new(x), Arc::new(y))
    };
    let imp = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(x), Arc::new(y))
    };
    let fa_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let ex_s = |b: CanonicalTerm<u32>| CanonicalTerm::Exists(CoreType::Set, Arc::new(b));
    let a = CanonicalTerm::Global(1);
    let b = CanonicalTerm::Global(2);
    let p = CanonicalTerm::Global(3);
    let q = CanonicalTerm::Global(4);
    let r2 = CanonicalTerm::Global(5);
    let s2 = CanonicalTerm::Global(6);
    let m = CanonicalTerm::Global(7);

    // 1. `Prop`-domain quantifier (`∀F:(Prop→Prop). ∀Q:(Set→Prop). F (Q a) → F (Q b)`)
    //    + `P a` ⊢ `P b` (exercises `type_takes_prop_arg` + FOOL `PropId`!).
    let ax_prop_dom = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            o2o,
            Arc::new(CanonicalTerm::Forall(
                s2o.clone(),
                Arc::new(imp(
                    app(
                        CanonicalTerm::Bound(1),
                        app(CanonicalTerm::Bound(0), a.clone()),
                    ),
                    app(
                        CanonicalTerm::Bound(1),
                        app(CanonicalTerm::Bound(0), b.clone()),
                    ),
                )),
            )),
        ),
    );
    let ax_pa = check_closed(&gt, &app(p.clone(), a.clone()));
    let prems1 = [
        SolverPremise { name: "prop_dom", fact: &ax_prop_dom, source: PremiseSource::Imported },
        SolverPremise { name: "pa", fact: &ax_pa, source: PremiseSource::Imported },
    ];
    let ctx1 = ProofContext::root(foundation.clone(), gt.clone());
    let goal1 = check_scoped(&ctx1, &app(p.clone(), b.clone()));
    let prob1 = SolverProblem {
        ctx: &ctx1,
        goal: &goal1,
        premises: &prems1,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob1,
        true,
        "direct superposition Prop-domain quantifier + PropId",
    );

    // 2. Curried 2-ary `PosPredExt -> PosExt`: `(∀x y. R2 x y ↔ S2 x y) ∧ M R2 ⊢ M S2`
    let ax_pw2 = check_closed(
        &gt,
        &fa_s(fa_s(eq_o(
            app(app(r2.clone(), CanonicalTerm::Bound(1)), CanonicalTerm::Bound(0)),
            app(app(s2.clone(), CanonicalTerm::Bound(1)), CanonicalTerm::Bound(0)),
        ))),
    );
    let ax_mr2 = check_closed(&gt, &app(m.clone(), r2));
    let prems2 = [
        SolverPremise { name: "pw2", fact: &ax_pw2, source: PremiseSource::Imported },
        SolverPremise { name: "mr2", fact: &ax_mr2, source: PremiseSource::Imported },
    ];
    let ctx2 = ProofContext::root(foundation.clone(), gt.clone());
    let goal2 = check_scoped(&ctx2, &app(m, s2));
    let prob2 = SolverProblem {
        ctx: &ctx2,
        goal: &goal2,
        premises: &prems2,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob2,
        true,
        "direct superposition curried 2-ary PosPredExt -> PosExt",
    );

    // 3. `Neq2` (`DeletePredNotRefl`): `(∀R:(Set→Set→Prop). R a a ∨ ¬R a b) ⊢ a = b`
    let ax_neq2 = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            s2s2o.clone(),
            Arc::new(or(
                app(app(CanonicalTerm::Bound(0), a.clone()), a.clone()),
                not(app(app(CanonicalTerm::Bound(0), a.clone()), b.clone())),
            )),
        ),
    );
    let prems3 = [SolverPremise {
        name: "neq2",
        fact: &ax_neq2,
        source: PremiseSource::Imported,
    }];
    let ctx3 = ProofContext::root(foundation.clone(), gt.clone());
    let goal3 = check_scoped(&ctx3, &eq_s(a.clone(), b.clone()));
    let prob3 = SolverProblem {
        ctx: &ctx3,
        goal: &goal3,
        premises: &prems3,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob3,
        true,
        "direct superposition binary neq2 DeletePredNotRefl",
    );

    // 4. `NegExt` under FOOL mode (`∃p:Prop. p` forces FOOL, plus `P ≠ Q` ⊢ `∃x. ¬(P x ↔ Q x)`):
    let ax_fool_ex = check_closed(
        &gt,
        &CanonicalTerm::Exists(CoreType::Prop, Arc::new(CanonicalTerm::Bound(0))),
    );
    let ax_p_neq_q = check_closed(
        &gt,
        &not(CanonicalTerm::Eq(
            s2o.clone(),
            Arc::new(p.clone()),
            Arc::new(q.clone()),
        )),
    );
    let prems4 = [
        SolverPremise { name: "fool_ex", fact: &ax_fool_ex, source: PremiseSource::Imported },
        SolverPremise { name: "p_neq_q", fact: &ax_p_neq_q, source: PremiseSource::Imported },
    ];
    let ctx4 = ProofContext::root(foundation.clone(), gt.clone());
    let goal4 = check_scoped(
        &ctx4,
        &ex_s(not(eq_o(
            app(p.clone(), CanonicalTerm::Bound(0)),
            app(q.clone(), CanonicalTerm::Bound(0)),
        ))),
    );
    let prob4 = SolverProblem {
        ctx: &ctx4,
        goal: &goal4,
        premises: &prems4,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob4,
        true,
        "direct superposition NegExt (A->Prop) under FOOL mode",
    );

    // 5. 2-ary `LeibnizKind::PropEq` (exercises second differing argument `arg_k = 1`):
    //    `∀R:(Set→Set→Prop). (R a c =_Prop R b d)` ⊢ `c = d` (requires `arg_k = 1`, not `arg_k = 0`!).
    let c = CanonicalTerm::Global(8);
    let d = CanonicalTerm::Global(9);
    let ax_prop_eq2 = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            s2s2o,
            Arc::new(eq_o(
                app(app(CanonicalTerm::Bound(0), a), c.clone()),
                app(app(CanonicalTerm::Bound(0), b), d.clone()),
            )),
        ),
    );
    let prems5 = [
        SolverPremise { name: "fool_ex", fact: &ax_fool_ex, source: PremiseSource::Imported },
        SolverPremise { name: "prop_eq2", fact: &ax_prop_eq2, source: PremiseSource::Imported },
    ];
    let ctx5 = ProofContext::root(foundation.clone(), gt.clone());
    let goal5 = check_scoped(&ctx5, &eq_s(c, d));
    let prob5 = SolverProblem {
        ctx: &ctx5,
        goal: &goal5,
        premises: &prems5,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob5,
        true,
        "direct superposition 2-ary LeibnizKind::PropEq",
    );

    // 6. `PosPredExt` with distinct trailing `VarId`s (`fwd_var = 0`, `bwd_var = 1`):
    let ax_fwd = check_closed(
        &gt,
        &fa_s(imp(
            app(p.clone(), CanonicalTerm::Bound(0)),
            app(q.clone(), CanonicalTerm::Bound(0)),
        )),
    );
    let ax_bwd_diff_var = check_closed(
        &gt,
        &fa_s(fa_s(imp(
            app(q.clone(), CanonicalTerm::Bound(0)),
            app(p.clone(), CanonicalTerm::Bound(0)),
        ))),
    );
    let prems6 = [
        SolverPremise { name: "fwd", fact: &ax_fwd, source: PremiseSource::Imported },
        SolverPremise { name: "bwd_diff", fact: &ax_bwd_diff_var, source: PremiseSource::Imported },
    ];
    let ctx6 = ProofContext::root(foundation, gt);
    let goal6 = check_scoped(
        &ctx6,
        &CanonicalTerm::Eq(s2o, Arc::new(p), Arc::new(q)),
    );
    let prob6 = SolverProblem {
        ctx: &ctx6,
        goal: &goal6,
        premises: &prems6,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob6,
        true,
        "direct superposition PosPredExt with fwd_var != bwd_var",
    );
}

#[test]
fn ho_reduce_r29_backward_nested_4var_induction_replays() {
    // 4-variable nested 2-level Peano induction (modeled on HOL4 `ABS_DIFF_SUMS`):
    // `∀n1 n2 m1 m2. le(dist(add(n1, n2), add(m1, m2)), add(dist(n1, m1), dist(n2, m2)))`.
    // Exercises 4-var universal generalization (> old 3-binder cap!) + 2-level nested
    // backward induction (`Depth::next_ind`) with exact 0-TCB kernel replay.
    let foundation = checked_foundation().expect("foundation");
    let s1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let s2 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s1.clone()));
    let p1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let p2 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(p1.clone()));
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 => Some(CoreType::Set),  // zero
        2 => Some(s1.clone()),     // suc
        3 | 4 => Some(s2.clone()), // add, dist
        5 => Some(p2.clone()),     // le
        _ => None,
    });
    let app = |f: CanonicalTerm<u32>, a: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(a))
    };
    let app1 = |f: u32, a: CanonicalTerm<u32>| app(CanonicalTerm::Global(f), a);
    let app2 = |f: u32, a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| app(app1(f, a), b);
    let eq_s = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(a), Arc::new(b))
    };
    let imp = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(a), Arc::new(b))
    };
    let and = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::And(Arc::new(a), Arc::new(b))
    };
    let fa_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let fa_p = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(p1.clone(), Arc::new(b));

    let z = CanonicalTerm::Global(1);
    let b0 = CanonicalTerm::Bound(0);
    let b1 = CanonicalTerm::Bound(1);
    let b2 = CanonicalTerm::Bound(2);
    let b3 = CanonicalTerm::Bound(3);

    // HOL4-style conjunctive Peano induction schema:
    // `∀P. (P 0 ∧ ∀n. P n → P (S n)) → ∀n. P n`
    let ax_ind = check_closed(
        &gt,
        &fa_p(imp(
            and(
                app(b0.clone(), z.clone()),
                fa_s(imp(
                    app(b1.clone(), b0.clone()),
                    app(b1.clone(), app1(2, b0.clone())),
                )),
            ),
            fa_s(app(b1.clone(), b0.clone())),
        )),
    );
    let ax_add_z = check_closed(&gt, &fa_s(eq_s(app2(3, z.clone(), b0.clone()), b0.clone())));
    let ax_add_s = check_closed(
        &gt,
        &fa_s(fa_s(eq_s(
            app2(3, app1(2, b1.clone()), b0.clone()),
            app1(2, app2(3, b1.clone(), b0.clone())),
        ))),
    );
    let ax_dist_zl = check_closed(&gt, &fa_s(eq_s(app2(4, z.clone(), b0.clone()), b0.clone())));
    let ax_dist_zr = check_closed(&gt, &fa_s(eq_s(app2(4, b0.clone(), z.clone()), b0.clone())));
    let ax_dist_ss = check_closed(
        &gt,
        &fa_s(fa_s(eq_s(
            app2(4, app1(2, b1.clone()), app1(2, b0.clone())),
            app2(4, b1.clone(), b0.clone()),
        ))),
    );
    let ax_le_refl = check_closed(&gt, &fa_s(app2(5, b0.clone(), b0.clone())));
    let ax_le_ss = check_closed(
        &gt,
        &fa_s(fa_s(imp(
            app2(5, b1.clone(), b0.clone()),
            app2(5, app1(2, b1.clone()), app1(2, b0.clone())),
        ))),
    );
    let ax_le_trans = check_closed(
        &gt,
        &fa_s(fa_s(fa_s(imp(
            app2(5, b2.clone(), b1.clone()),
            imp(
                app2(5, b1.clone(), b0.clone()),
                app2(5, b2.clone(), b0.clone()),
            ),
        )))),
    );
    let ax_dist_sl = check_closed(
        &gt,
        &fa_s(fa_s(app2(
            5,
            app2(4, app1(2, b1.clone()), b0.clone()),
            app1(2, app2(4, b1.clone(), b0.clone())),
        ))),
    );
    let ax_dist_sr = check_closed(
        &gt,
        &fa_s(fa_s(app2(
            5,
            app2(4, b1.clone(), app1(2, b0.clone())),
            app1(2, app2(4, b1.clone(), b0.clone())),
        ))),
    );

    let prems = [
        SolverPremise { name: "ind", fact: &ax_ind, source: PremiseSource::Imported },
        SolverPremise { name: "add_z", fact: &ax_add_z, source: PremiseSource::Imported },
        SolverPremise { name: "add_s", fact: &ax_add_s, source: PremiseSource::Imported },
        SolverPremise { name: "dist_zl", fact: &ax_dist_zl, source: PremiseSource::Imported },
        SolverPremise { name: "dist_zr", fact: &ax_dist_zr, source: PremiseSource::Imported },
        SolverPremise { name: "dist_ss", fact: &ax_dist_ss, source: PremiseSource::Imported },
        SolverPremise { name: "le_refl", fact: &ax_le_refl, source: PremiseSource::Imported },
        SolverPremise { name: "le_ss", fact: &ax_le_ss, source: PremiseSource::Imported },
        SolverPremise { name: "le_trans", fact: &ax_le_trans, source: PremiseSource::Imported },
        SolverPremise { name: "dist_sl", fact: &ax_dist_sl, source: PremiseSource::Imported },
        SolverPremise { name: "dist_sr", fact: &ax_dist_sr, source: PremiseSource::Imported },
    ];
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(
        &ctx,
        &fa_s(fa_s(fa_s(fa_s(app2(
            5,
            app2(4, app2(3, b3.clone(), b2.clone()), app2(3, b1.clone(), b0.clone())),
            app2(3, app2(4, b3, b1.clone()), app2(4, b2.clone(), b0.clone())),
        ))))),
    );
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut t2_budget = crate::engines::BudgetTracker::new_tier2(SolverBudget {
        max_work: 65_536,
        max_clauses: 8_192,
        max_proof_nodes: 32_768,
    });
    let mut rec = crate::reconstruct::ProofReconstructor::new(&ctx, &prems, 0, 32_768);
    let res = crate::engines::ho_reduce::run(&prob, &mut t2_budget, &mut rec);
    let crate::engines::EngineResult::Proved { proof, .. } = res else {
        panic!("backward nested 4-var induction failed: {:?}", match res {
            crate::engines::EngineResult::Incomplete { reason, work_used, clauses_generated } => (reason, work_used, clauses_generated),
            _ => unreachable!(),
        });
    };
    let used = rec.into_used_premises();
    let imports: Vec<_> = used.iter().map(|&ix| prems[ix].fact.clone()).collect();
    assert_replays(&ctx, &imports, &goal, &proof);
}

#[test]
fn ho_reduce_r29_guarded_coq_and_isabelle_schemas_replay() {
    let foundation = checked_foundation().expect("foundation");
    let s1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let s2 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s1.clone()));
    let p1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let p1_gt = p1.clone();
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 | 2 | 3 => Some(CoreType::Set), // zero, nil, v_xs
        4 => Some(s1.clone()),            // suc
        5 | 6 | 7 => Some(s2.clone()),    // add, cons, app
        8 | 9 => Some(p1_gt.clone()),     // g_nat, g_list
        _ => None,
    });
    let app = |f: CanonicalTerm<u32>, a: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(a))
    };
    let app1 = |f: u32, a: CanonicalTerm<u32>| app(CanonicalTerm::Global(f), a);
    let app2 = |f: u32, a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| app(app1(f, a), b);
    let eq_s = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(a), Arc::new(b))
    };
    let imp = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(a), Arc::new(b))
    };
    let fa_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let fa_p = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(p1.clone(), Arc::new(b));

    let z = CanonicalTerm::Global(1);
    let nil = CanonicalTerm::Global(2);
    let v_xs = CanonicalTerm::Global(3);
    let b0 = CanonicalTerm::Bound(0);
    let b1 = CanonicalTerm::Bound(1);
    let b2 = CanonicalTerm::Bound(2);

    // 1. CoqHammer curried guarded induction with mixed `g_list` + `g_nat` binders:
    //    `∀P. P 0 → (∀n. g_nat(n) → P n → P (S n)) → ∀n. g_nat(n) → P n`
    //    Goal: `∀l. g_list(l) → ∀x. g_nat(x) → ∀y. g_nat(y) → add(x, y) = add(y, x)`?
    //    Simpler clean identity needing generalization + guard matching:
    //    `∀l. g_list(l) → ∀n. g_nat(n) → add(n, 0) = n` (verifies `g_nat` selects `n`, not `l`!).
    let ax_coq_ind = check_closed(
        &gt,
        &fa_p(imp(
            app(b0.clone(), z.clone()),
            imp(
                fa_s(imp(
                    app1(8, b0.clone()),
                    imp(
                        app(b1.clone(), b0.clone()),
                        app(b1.clone(), app1(4, b0.clone())),
                    ),
                )),
                fa_s(imp(app1(8, b0.clone()), app(b1.clone(), b0.clone()))),
            ),
        )),
    );
    let ax_add_z = check_closed(
        &gt,
        &fa_s(imp(
            app1(8, b0.clone()),
            eq_s(app2(5, z.clone(), b0.clone()), b0.clone()),
        )),
    );
    let ax_add_s = check_closed(
        &gt,
        &fa_s(imp(
            app1(8, b0.clone()),
            fa_s(imp(
                app1(8, b0.clone()),
                eq_s(
                    app2(5, app1(4, b1.clone()), b0.clone()),
                    app1(4, app2(5, b1.clone(), b0.clone())),
                ),
            )),
        )),
    );
    let ax_gnat_z = check_closed(&gt, &app1(8, z.clone()));
    let prems1 = [
        SolverPremise { name: "coq_ind", fact: &ax_coq_ind, source: PremiseSource::Imported },
        SolverPremise { name: "add_z", fact: &ax_add_z, source: PremiseSource::Imported },
        SolverPremise { name: "add_s", fact: &ax_add_s, source: PremiseSource::Imported },
        SolverPremise { name: "gnat_z", fact: &ax_gnat_z, source: PremiseSource::Imported },
    ];
    let ctx1 = ProofContext::root(foundation.clone(), gt.clone());
    let goal1 = check_scoped(
        &ctx1,
        &fa_s(imp(
            app1(9, b0.clone()),
            fa_s(imp(
                app1(8, b0.clone()),
                eq_s(app2(5, b0.clone(), z.clone()), b0.clone()),
            )),
        )),
    );
    let prob1 = SolverProblem {
        ctx: &ctx1,
        goal: &goal1,
        premises: &prems1,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut cfg = SolverConfig::enabled_default();
    cfg.budget.max_work = 32_768;
    let SolveOutcome::Proved(s1_out) = solve(&prob1, &cfg) else {
        panic!("Coq curried guarded induction must select g_nat variable and prove");
    };
    let imp1: Vec<_> = s1_out
        .used_premises
        .iter()
        .map(|&ix| prems1[ix].fact.clone())
        .collect();
    assert_replays(&ctx1, &imp1, &goal1, &s1_out.proof);

    // 2. Isabelle `list.induct` binder order (`∀P. ∀l. g_list(l) → Base → Step → P @ l`)
    //    on Skolemized ground constant `v_xs` with premise `g_list(v_xs)`!
    let ax_isa_list_ind = check_closed(
        &gt,
        &fa_p(fa_s(imp(
            app1(9, b0.clone()),
            imp(
                app(b1.clone(), nil.clone()),
                imp(
                    fa_s(fa_s(imp(
                        app1(9, b0.clone()),
                        imp(
                            app(b3_var(), b0.clone()),
                            app(b3_var(), app2(6, b1.clone(), b0.clone())),
                        ),
                    ))),
                    app(b1.clone(), b0.clone()),
                ),
            ),
        ))),
    );
    let ax_app_nil = check_closed(
        &gt,
        &fa_s(imp(
            app1(9, b0.clone()),
            eq_s(app2(7, nil.clone(), b0.clone()), b0.clone()),
        )),
    );
    let ax_app_cons = check_closed(
        &gt,
        &fa_s(fa_s(imp(
            app1(9, b0.clone()),
            fa_s(imp(
                app1(9, b0.clone()),
                eq_s(
                    app2(7, app2(6, b2.clone(), b1.clone()), b0.clone()),
                    app2(6, b2, app2(7, b1, b0.clone())),
                ),
            )),
        ))),
    );
    let ax_glist_nil = check_closed(&gt, &app1(9, nil.clone()));
    let ax_glist_vxs = check_closed(&gt, &app1(9, v_xs.clone()));
    let prems2 = [
        SolverPremise { name: "list_ind", fact: &ax_isa_list_ind, source: PremiseSource::Imported },
        SolverPremise { name: "app_nil", fact: &ax_app_nil, source: PremiseSource::Imported },
        SolverPremise { name: "app_cons", fact: &ax_app_cons, source: PremiseSource::Imported },
        SolverPremise { name: "glist_nil", fact: &ax_glist_nil, source: PremiseSource::Imported },
        SolverPremise { name: "glist_vxs", fact: &ax_glist_vxs, source: PremiseSource::Imported },
    ];
    let ctx2 = ProofContext::root(foundation, gt);
    let goal2 = check_scoped(&ctx2, &eq_s(app2(7, v_xs.clone(), nil), v_xs));
    let prob2 = SolverProblem {
        ctx: &ctx2,
        goal: &goal2,
        premises: &prems2,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(s2_out) = solve(&prob2, &cfg) else {
        panic!("Isabelle `∀P ∀l. g(l) => Base => Step => P l` ground induction must prove");
    };
    let imp2: Vec<_> = s2_out
        .used_premises
        .iter()
        .map(|&ix| prems2[ix].fact.clone())
        .collect();
    assert_replays(&ctx2, &imp2, &goal2, &s2_out.proof);
}

#[inline]
fn b3_var() -> CanonicalTerm<u32> {
    CanonicalTerm::Bound(3)
}

#[test]
fn strategy_r29_large_theory_tautology_and_cong_strip_sine_replays() {
    // 72-premise theory mixing `$o`-tautology axioms, 5 guarded `cong_*` HO axioms,
    // 62 unrelated FO distractors (crossing the `>= 64` wide SInE threshold inside
    // `pure_fo_subset` / `without_guarded_cong`!), and a 3-step FO equality goal.
    let foundation = checked_foundation().expect("foundation");
    let s1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let p1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let ho_op = CoreType::Arrow(Arc::new(p1.clone()), Arc::new(CoreType::Set));
    let p1_gt = p1.clone();
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1..=80 => Some(CoreType::Set),
        100..=170 => Some(s1.clone()),
        200 => Some(p1_gt.clone()),
        201..=205 => Some(ho_op.clone()),
        _ => None,
    });
    let app = |f: CanonicalTerm<u32>, a: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(a))
    };
    let eq_s = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(a), Arc::new(b))
    };
    let eq_o = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Prop, Arc::new(a), Arc::new(b))
    };
    let imp = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(a), Arc::new(b))
    };
    let and = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::And(Arc::new(a), Arc::new(b))
    };
    let fa_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let fa_o = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Prop, Arc::new(b));
    let fa_p = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(p1.clone(), Arc::new(b));
    let b0 = CanonicalTerm::Bound(0);
    let b1 = CanonicalTerm::Bound(1);
    let b2 = CanonicalTerm::Bound(2);

    let mut facts = Vec::new();
    // 2 `$o`-tautology axioms (like HOL4 `ax_2..ax_18` / Isabelle `HOL.conjI`)
    facts.push(check_closed(
        &gt,
        &fa_o(fa_o(imp(and(b1.clone(), b0.clone()), b1.clone()))),
    ));
    facts.push(check_closed(
        &gt,
        &fa_o(fa_o(imp(and(b1.clone(), b0.clone()), b0.clone()))),
    ));
    // 5 guarded HO congruence axioms (`cong_*`)
    for op_id in 201u32..=205 {
        facts.push(check_closed(
            &gt,
            &fa_p(fa_p(imp(
                fa_s(imp(
                    app(CanonicalTerm::Global(200), b0.clone()),
                    eq_o(app(b2.clone(), b0.clone()), app(b1.clone(), b0.clone())),
                )),
                eq_s(
                    app(CanonicalTerm::Global(op_id), b1.clone()),
                    app(CanonicalTerm::Global(op_id), b0.clone()),
                ),
            ))),
        ));
    }
    // 62 unrelated FO distractors
    for i in 0u32..62 {
        facts.push(check_closed(
            &gt,
            &fa_s(eq_s(
                app(CanonicalTerm::Global(105 + i), b0.clone()),
                CanonicalTerm::Global(15 + i),
            )),
        ));
    }
    // 3 relevant FO axioms: `f(a) = b`, `g(b) = c`, `h(c) = d`
    facts.push(check_closed(
        &gt,
        &eq_s(
            app(CanonicalTerm::Global(100), CanonicalTerm::Global(1)),
            CanonicalTerm::Global(2),
        ),
    ));
    facts.push(check_closed(
        &gt,
        &eq_s(
            app(CanonicalTerm::Global(101), CanonicalTerm::Global(2)),
            CanonicalTerm::Global(3),
        ),
    ));
    facts.push(check_closed(
        &gt,
        &eq_s(
            app(CanonicalTerm::Global(102), CanonicalTerm::Global(3)),
            CanonicalTerm::Global(4),
        ),
    ));
    assert!(facts.len() >= 70);

    let prems: Vec<SolverPremise<'_, u32>> = facts
        .iter()
        .map(|f| SolverPremise {
            name: "p",
            fact: f,
            source: PremiseSource::Imported,
        })
        .collect();
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(
        &ctx,
        &eq_s(
            app(
                CanonicalTerm::Global(102),
                app(
                    CanonicalTerm::Global(101),
                    app(CanonicalTerm::Global(100), CanonicalTerm::Global(1)),
                ),
            ),
            CanonicalTerm::Global(4),
        ),
    );
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let cfg = SolverConfig {
        enable_direct: false,
        enable_congruence: false,
        enable_prop_inst: false,
        ..SolverConfig::enabled_default()
    };
    let SolveOutcome::Proved(solved) = solve(&prob, &cfg) else {
        panic!("large theory with $o-tautologies + cong_* + SInE must solve cleanly");
    };
    let imports: Vec<_> = solved
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);
}

#[test]
fn cnf_r29_conj_lambda_and_concrete_prop_arg_fast_path_replays() {
    // Regression lock for `cnf/problem.rs` fixes:
    // 1. An `And` premise containing a `Lam` (ZFC `flx_sep`-style, not a λ-definition) stays
    //    on the direct `Part::Whole` CNF path without spurious per-leaf splitting.
    // 2. A `Prop`-taking `Global` (`ite : Prop -> Set -> Set -> Set`) applied to a concrete
    //    `Prop` argument AND a `Bound`-headed `Prop` argument (`has_bound_prop_arg_call`:
    //    `∀P:(Set→Prop). ite (P a) a b = ite (P b) a b`) both extract and replay cleanly.
    let foundation = checked_foundation().expect("foundation");
    let p1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let sep_ty = CoreType::Arrow(
        Arc::new(CoreType::Set),
        Arc::new(CoreType::Arrow(Arc::new(p1.clone()), Arc::new(CoreType::Set))),
    );
    let ite_ty = CoreType::Arrow(
        Arc::new(CoreType::Prop),
        Arc::new(CoreType::Arrow(
            Arc::new(CoreType::Set),
            Arc::new(CoreType::Arrow(
                Arc::new(CoreType::Set),
                Arc::new(CoreType::Set),
            )),
        )),
    );
    let p1_gt = p1.clone();
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 | 2 | 3 => Some(CoreType::Set), // a, b, c
        4 => Some(p1_gt.clone()),         // q
        5 => Some(sep_ty.clone()),        // sep : Set -> (Set -> Prop) -> Set
        6 => Some(ite_ty.clone()),        // ite : Prop -> Set -> Set -> Set
        7 => Some(CoreType::Prop),        // flag : Prop
        _ => None,
    });
    let app = |f: CanonicalTerm<u32>, a: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(a))
    };
    let eq_s = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(a), Arc::new(b))
    };
    let and = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::And(Arc::new(a), Arc::new(b))
    };

    let a = CanonicalTerm::Global(1);
    let b = CanonicalTerm::Global(2);
    let c = CanonicalTerm::Global(3);
    let sep_term = app(
        app(CanonicalTerm::Global(5), a.clone()),
        CanonicalTerm::Lam(
            CoreType::Set,
            Arc::new(app(CanonicalTerm::Global(4), CanonicalTerm::Bound(0))),
        ),
    );
    let ite_term = app(
        app(app(CanonicalTerm::Global(6), CanonicalTerm::Global(7)), a.clone()),
        b.clone(),
    );
    let ax_conj_lam = check_closed(
        &gt,
        &and(
            eq_s(sep_term.clone(), ite_term.clone()),
            eq_s(ite_term, c.clone()),
        ),
    );
    let prems = [SolverPremise {
        name: "conj_lam_ite",
        fact: &ax_conj_lam,
        source: PremiseSource::Imported,
    }];
    let ctx = ProofContext::root(foundation.clone(), gt.clone());
    let goal = check_scoped(&ctx, &eq_s(sep_term, c));
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob,
        false,
        "CNF conj-lambda + concrete Prop-arg fast path",
    );

    // 3. `has_bound_prop_arg_call`: `∀P:(Set→Prop). ite (P a) a b = b` (with `Bound`-headed
    //    `Prop` arg `P a` and NO `∀p:Prop`) + `q a` ⊢ `ite (q a) a b = b`.
    let ax_bound_prop = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            p1,
            Arc::new(eq_s(
                app(
                    app(
                        app(
                            CanonicalTerm::Global(6),
                            app(CanonicalTerm::Bound(0), a.clone()),
                        ),
                        a.clone(),
                    ),
                    b.clone(),
                ),
                b.clone(),
            )),
        ),
    );
    let ax_qa = check_closed(&gt, &app(CanonicalTerm::Global(4), a.clone()));
    let prems2 = [
        SolverPremise {
            name: "bound_prop_call",
            fact: &ax_bound_prop,
            source: PremiseSource::Imported,
        },
        SolverPremise {
            name: "qa",
            fact: &ax_qa,
            source: PremiseSource::Imported,
        },
    ];
    let ctx2 = ProofContext::root(foundation, gt);
    let goal2 = check_scoped(
        &ctx2,
        &eq_s(
            app(
                app(
                    app(CanonicalTerm::Global(6), app(CanonicalTerm::Global(4), a.clone())),
                    a,
                ),
                b.clone(),
            ),
            b,
        ),
    );
    let prob2 = SolverProblem {
        ctx: &ctx2,
        goal: &goal2,
        premises: &prems2,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob2,
        true,
        "CNF has_bound_prop_arg_call with Bound-headed Prop arg",
    );
}

#[test]
fn reconstruct_r29_with_premise_subset_nesting_rollback_and_oob_reject() {
    let foundation = checked_foundation().expect("foundation");
    let gt = GlobalTyping::from_lookup(|id| match *id {
        1..=4 => Some(CoreType::Prop),
        _ => None,
    });
    let p1 = check_closed(&gt, &CanonicalTerm::Global(1));
    let p2 = check_closed(&gt, &CanonicalTerm::Global(2));
    let p3 = check_closed(&gt, &CanonicalTerm::Global(3));
    let p4 = check_closed(&gt, &CanonicalTerm::Global(4));
    let prems = [
        SolverPremise { name: "p1", fact: &p1, source: PremiseSource::Imported },
        SolverPremise { name: "p2", fact: &p2, source: PremiseSource::Imported },
        SolverPremise { name: "p3", fact: &p3, source: PremiseSource::Imported },
        SolverPremise { name: "p4", fact: &p4, source: PremiseSource::Imported },
    ];
    let ctx = ProofContext::root(foundation, gt);
    let mut rec = crate::reconstruct::ProofReconstructor::new(&ctx, &prems, 0, 256);

    // 1. Two-level nested subset projection: root `[0,1,2,3]` -> mid `[1,3]` -> inner `[1]` (= root `3`).
    let mid = rec.with_premise_subset(&[1, 3]).expect("mid subset");
    let mut inner = mid.with_premise_subset(&[1]).expect("inner subset");
    let pf4 = inner.use_premise_in(&ctx, 0).expect("root premise 3");
    assert_eq!(pf4.statement().term(), &CanonicalTerm::Global(4));

    // Rollback restores imports cleanly.
    let mark = rec.checkpoint();
    rec.commit_context_child(inner);
    assert_eq!(rec.proof_nodes(), 1);
    rec.rollback(mark);
    assert_eq!(rec.proof_nodes(), 0);

    // Commit nested subset proof and verify kernel replay + verify_replay_limits_in!
    let mut sub = rec.with_premise_subset(&[2, 0]).expect("sub");
    let pf3 = sub.use_premise_in(&ctx, 0).expect("root premise 2");
    let pf1 = sub.use_premise_in(&ctx, 1).expect("root premise 0");
    let conj = sub.prove_and_intro(pf3, pf1).expect("and intro");
    rec.commit_context_child(sub);
    rec.verify_replay_limits_in(&ctx, &conj)
        .expect("replay limits must pass with root indices");
    let goal = check_scoped(
        &ctx,
        &CanonicalTerm::And(
            Arc::new(CanonicalTerm::Global(3)),
            Arc::new(CanonicalTerm::Global(1)),
        ),
    );
    let used = rec.into_used_premises();
    assert_eq!(used, vec![2, 0]);
    let imports: Vec<_> = used.iter().map(|&ix| prems[ix].fact.clone()).collect();
    assert_replays(&ctx, &imports, &goal, &conj);

    // 2. Out-of-bounds subset index returns PremiseOutOfRange and latches RejectionReason::Premise.
    let rec2 = crate::reconstruct::ProofReconstructor::new(&ctx, &prems, 0, 256);
    assert!(rec2.with_premise_subset(&[99]).is_err());
    assert_eq!(
        rec2.rejection(),
        Some(IncompleteReason::Rejected(crate::RejectionReason::Premise))
    );
}

#[test]
fn ho_reduce_r29_x_before_p_finite_induct_and_unary_neg_goal_replay() {
    // Exercises two backward-induction paths:
    // 1. Isabelle `finite_induct` binder layout (`∀x. g(x) => ∀P. fin(x) => Base => Step => P x`),
    //    where `x_slot < p_slot` (`!p_before_x`) with TWO target guards (`g(x)` before `∀P` and
    //    `fin(x)` after `∀P`)!
    // 2. Stripped unary negated induction goal (`∀n. g(n) => ¬bad(n)` -> `n:Set, g(n), bad(n) ⊢ ⊥`),
    //    where `falsum_seed_hyp` falls back to unary `bad(n)`!
    let foundation = checked_foundation().expect("foundation");
    let s1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let p1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let p1_gt = p1.clone();
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 | 2 => Some(CoreType::Set),     // empty, v_F
        3 => Some(s1.clone()),            // step_op
        4 | 5 | 6 | 7 => Some(p1_gt.clone()), // g_s, fin, good, bad
        _ => None,
    });
    let app = |f: CanonicalTerm<u32>, a: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(a))
    };
    let app1 = |f: u32, a: CanonicalTerm<u32>| app(CanonicalTerm::Global(f), a);
    let imp = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(a), Arc::new(b))
    };
    let not = |a: CanonicalTerm<u32>| CanonicalTerm::Not(Arc::new(a));
    let fa_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let fa_p = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(p1.clone(), Arc::new(b));
    let empty = CanonicalTerm::Global(1);
    let vf = CanonicalTerm::Global(2);
    let b0 = CanonicalTerm::Bound(0);
    let b1 = CanonicalTerm::Bound(1);

    // Schema with `x_slot = 0`, `p_slot = 1` (`!p_before_x`) and TWO target guards!
    let ax_fin_ind = check_closed(
        &gt,
        &fa_s(imp(
            app1(4, b0.clone()),
            fa_p(imp(
                app1(5, b1.clone()),
                imp(
                    app(b0.clone(), empty.clone()),
                    imp(
                        fa_s(imp(
                            app1(4, b0.clone()),
                            imp(
                                app(b1.clone(), b0.clone()),
                                app(b1.clone(), app1(3, b0.clone())),
                            ),
                        )),
                        app(b0.clone(), b1.clone()),
                    ),
                ),
            )),
        )),
    );
    let ax_g_vf = check_closed(&gt, &app1(4, vf.clone()));
    let ax_fin_vf = check_closed(&gt, &app1(5, vf.clone()));
    let ax_good_empty = check_closed(&gt, &app1(6, empty.clone()));
    let ax_good_step = check_closed(
        &gt,
        &fa_s(imp(
            app1(4, b0.clone()),
            imp(app1(6, b0.clone()), app1(6, app1(3, b0.clone()))),
        )),
    );
    let prems1 = [
        SolverPremise { name: "fin_ind", fact: &ax_fin_ind, source: PremiseSource::Imported },
        SolverPremise { name: "g_vf", fact: &ax_g_vf, source: PremiseSource::Imported },
        SolverPremise { name: "fin_vf", fact: &ax_fin_vf, source: PremiseSource::Imported },
        SolverPremise { name: "good_0", fact: &ax_good_empty, source: PremiseSource::Imported },
        SolverPremise { name: "good_s", fact: &ax_good_step, source: PremiseSource::Imported },
    ];
    let ctx1 = ProofContext::root(foundation.clone(), gt.clone());
    let goal1 = check_scoped(&ctx1, &app1(6, vf));
    let prob1 = SolverProblem {
        ctx: &ctx1,
        goal: &goal1,
        premises: &prems1,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut t2_b1 = crate::engines::BudgetTracker::new_tier2(SolverBudget {
        max_work: 32_768,
        max_clauses: 4_096,
        max_proof_nodes: 16_384,
    });
    let mut rec1 = crate::reconstruct::ProofReconstructor::new(&ctx1, &prems1, 0, 16_384);
    let crate::engines::EngineResult::Proved { proof: pf1, .. } =
        crate::engines::ho_reduce::run(&prob1, &mut t2_b1, &mut rec1)
    else {
        panic!("x_before_p (`!p_before_x`) dual-guard schema must prove cleanly");
    };
    let imp1: Vec<_> = rec1
        .into_used_premises()
        .iter()
        .map(|&ix| prems1[ix].fact.clone())
        .collect();
    assert_replays(&ctx1, &imp1, &goal1, &pf1);

    // 2. Unary negated induction goal: `∀n. g_s(n) => ¬bad(n)` (strips to `g_s(n), bad(n) ⊢ ⊥`).
    let ax_nat_ind = check_closed(
        &gt,
        &fa_p(imp(
            app(b0.clone(), empty.clone()),
            imp(
                fa_s(imp(
                    app1(4, b0.clone()),
                    imp(
                        app(b1.clone(), b0.clone()),
                        app(b1.clone(), app1(3, b0.clone())),
                    ),
                )),
                fa_s(imp(app1(4, b0.clone()), app(b1.clone(), b0.clone()))),
            ),
        )),
    );
    let ax_not_bad_0 = check_closed(&gt, &not(app1(7, empty)));
    let ax_not_bad_s = check_closed(
        &gt,
        &fa_s(imp(
            app1(4, b0.clone()),
            imp(app1(7, app1(3, b0.clone())), app1(7, b0.clone())),
        )),
    );
    let prems2 = [
        SolverPremise { name: "nat_ind", fact: &ax_nat_ind, source: PremiseSource::Imported },
        SolverPremise { name: "nb0", fact: &ax_not_bad_0, source: PremiseSource::Imported },
        SolverPremise { name: "nbs", fact: &ax_not_bad_s, source: PremiseSource::Imported },
    ];
    let ctx2 = ProofContext::root(foundation, gt);
    let goal2 = check_scoped(&ctx2, &fa_s(imp(app1(4, b0.clone()), not(app1(7, b0)))));
    let prob2 = SolverProblem {
        ctx: &ctx2,
        goal: &goal2,
        premises: &prems2,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut t2_b2 = crate::engines::BudgetTracker::new_tier2(SolverBudget {
        max_work: 32_768,
        max_clauses: 4_096,
        max_proof_nodes: 16_384,
    });
    let mut rec2 = crate::reconstruct::ProofReconstructor::new(&ctx2, &prems2, 0, 16_384);
    let crate::engines::EngineResult::Proved { proof: pf2, .. } =
        crate::engines::ho_reduce::run(&prob2, &mut t2_b2, &mut rec2)
    else {
        panic!("unary negated induction goal must prove cleanly");
    };
    let imp2: Vec<_> = rec2
        .into_used_premises()
        .iter()
        .map(|&ix| prems2[ix].fact.clone())
        .collect();
    assert_replays(&ctx2, &imp2, &goal2, &pf2);
}

#[test]
fn strategy_r29_tautology_majority_pure_fo_and_without_cong_ho_replay() {
    // 1. Exercises `pure_fo_subset` when >65% of premises are `$o`-tautologies (20 tautologies +
    //    1 HO axiom + 8 FO axioms -> `non_taut = 9`, `keep = 8 >= 2/5 * 9`).
    // 2. Exercises `without_guarded_cong` + `CompactHigher` SInE when `pure_fo_subset` is
    //    inapplicable (HO goal + 5 `cong_*` + 2 `$o`-tautologies + 64 FO/HO premises)!
    let foundation = checked_foundation().expect("foundation");
    let s1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let p1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let ho_op = CoreType::Arrow(Arc::new(p1.clone()), Arc::new(CoreType::Set));
    let p1_gt = p1.clone();
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1..=80 => Some(CoreType::Set),
        100..=170 => Some(s1.clone()),
        200 | 210 => Some(p1_gt.clone()),
        201..=206 => Some(ho_op.clone()),
        _ => None,
    });
    let app = |f: CanonicalTerm<u32>, a: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(a))
    };
    let eq_s = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(a), Arc::new(b))
    };
    let eq_o = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Prop, Arc::new(a), Arc::new(b))
    };
    let imp = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(a), Arc::new(b))
    };
    let and = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::And(Arc::new(a), Arc::new(b))
    };
    let fa_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let fa_o = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Prop, Arc::new(b));
    let fa_p = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(p1.clone(), Arc::new(b));
    let b0 = CanonicalTerm::Bound(0);
    let b1 = CanonicalTerm::Bound(1);
    let b2 = CanonicalTerm::Bound(2);

    // Case 1: >65% `$o`-tautologies + 1 HO axiom + 8 FO axioms.
    let mut facts1 = Vec::new();
    for _ in 0..20 {
        facts1.push(check_closed(
            &gt,
            &fa_o(fa_o(imp(and(b1.clone(), b0.clone()), b1.clone()))),
        ));
    }
    facts1.push(check_closed(
        &gt,
        &fa_p(eq_s(
            app(CanonicalTerm::Global(201), b0.clone()),
            app(CanonicalTerm::Global(201), b0.clone()),
        )),
    ));
    for i in 0u32..5 {
        facts1.push(check_closed(
            &gt,
            &fa_s(eq_s(
                app(CanonicalTerm::Global(110 + i), b0.clone()),
                CanonicalTerm::Global(20 + i),
            )),
        ));
    }
    facts1.push(check_closed(
        &gt,
        &eq_s(
            app(CanonicalTerm::Global(100), CanonicalTerm::Global(1)),
            CanonicalTerm::Global(2),
        ),
    ));
    facts1.push(check_closed(
        &gt,
        &eq_s(
            app(CanonicalTerm::Global(101), CanonicalTerm::Global(2)),
            CanonicalTerm::Global(3),
        ),
    ));
    facts1.push(check_closed(
        &gt,
        &eq_s(
            app(CanonicalTerm::Global(102), CanonicalTerm::Global(3)),
            CanonicalTerm::Global(4),
        ),
    ));
    let prems1: Vec<SolverPremise<'_, u32>> = facts1
        .iter()
        .map(|f| SolverPremise { name: "p", fact: f, source: PremiseSource::Imported })
        .collect();
    let ctx1 = ProofContext::root(foundation.clone(), gt.clone());
    let goal1 = check_scoped(
        &ctx1,
        &eq_s(
            app(
                CanonicalTerm::Global(102),
                app(
                    CanonicalTerm::Global(101),
                    app(CanonicalTerm::Global(100), CanonicalTerm::Global(1)),
                ),
            ),
            CanonicalTerm::Global(4),
        ),
    );
    let prob1 = SolverProblem {
        ctx: &ctx1,
        goal: &goal1,
        premises: &prems1,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut b_fo = crate::engines::BudgetTracker::new_tier2(SolverBudget {
        max_work: 32_768,
        max_clauses: 4_096,
        max_proof_nodes: 16_384,
    });
    let mut stats1 = crate::SolveStats::default();
    let crate::strategy::PureFoProbe::Proved(s1) =
        crate::strategy::pure_fo_subset(&prob1, &mut b_fo, 16_384, &mut stats1)
    else {
        panic!("pure_fo_subset must exclude $o-tautologies from the 2/5 ratio denominator");
    };
    let imp1: Vec<_> = s1
        .used_premises
        .iter()
        .map(|&ix| prems1[ix].fact.clone())
        .collect();
    assert_replays(&ctx1, &imp1, &goal1, &s1.proof);

    // Case 2: HO goal (`pure_fo_subset` inapplicable!) + 5 `cong_*` + 2 `$o`-tautologies + 65 premises
    // exercising `without_guarded_cong` + `CompactHigher` SInE directly!
    let mut facts2 = Vec::new();
    facts2.push(check_closed(
        &gt,
        &fa_o(fa_o(imp(and(b1.clone(), b0.clone()), b1.clone()))),
    ));
    facts2.push(check_closed(
        &gt,
        &fa_o(fa_o(imp(and(b1.clone(), b0.clone()), b0.clone()))),
    ));
    for op_id in 201u32..=205 {
        facts2.push(check_closed(
            &gt,
            &fa_p(fa_p(imp(
                fa_s(imp(
                    app(CanonicalTerm::Global(200), b0.clone()),
                    eq_o(app(b2.clone(), b0.clone()), app(b1.clone(), b0.clone())),
                )),
                eq_s(
                    app(CanonicalTerm::Global(op_id), b1.clone()),
                    app(CanonicalTerm::Global(op_id), b0.clone()),
                ),
            ))),
        ));
    }
    for i in 0u32..63 {
        facts2.push(check_closed(
            &gt,
            &fa_s(eq_s(
                app(CanonicalTerm::Global(105 + i), b0.clone()),
                CanonicalTerm::Global(15 + i),
            )),
        ));
    }
    facts2.push(check_closed(
        &gt,
        &fa_p(eq_s(
            app(CanonicalTerm::Global(206), b0.clone()),
            CanonicalTerm::Global(1),
        )),
    ));
    facts2.push(check_closed(
        &gt,
        &eq_s(
            app(CanonicalTerm::Global(100), CanonicalTerm::Global(1)),
            CanonicalTerm::Global(2),
        ),
    ));
    let prems2: Vec<SolverPremise<'_, u32>> = facts2
        .iter()
        .map(|f| SolverPremise { name: "p", fact: f, source: PremiseSource::Imported })
        .collect();
    let ctx2 = ProofContext::root(foundation, gt);
    let goal2 = check_scoped(
        &ctx2,
        &eq_s(
            app(
                CanonicalTerm::Global(100),
                app(CanonicalTerm::Global(206), CanonicalTerm::Global(210)),
            ),
            CanonicalTerm::Global(2),
        ),
    );
    let prob2 = SolverProblem {
        ctx: &ctx2,
        goal: &goal2,
        premises: &prems2,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut b_cong = crate::engines::BudgetTracker::new_tier2(SolverBudget {
        max_work: 32_768,
        max_clauses: 4_096,
        max_proof_nodes: 16_384,
    });
    let mut stats2 = crate::SolveStats::default();
    let Some(s2) = crate::strategy::without_guarded_cong(&prob2, &mut b_cong, 16_384, &mut stats2)
    else {
        panic!("without_guarded_cong + CompactHigher SInE must solve HO >=64-premise theory");
    };
    let imp2: Vec<_> = s2
        .used_premises
        .iter()
        .map(|&ix| prems2[ix].fact.clone())
        .collect();
    assert_replays(&ctx2, &imp2, &goal2, &s2.proof);
}

#[test]
fn superposition_r30_zfc_sep_lambda_and_ordered_chaining_replay() {
    let foundation = checked_foundation().expect("foundation");
    let s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let s2s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2s.clone()));
    let s2s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2o.clone()));
    let sep_ty = CoreType::Arrow(
        Arc::new(CoreType::Set),
        Arc::new(CoreType::Arrow(Arc::new(s2o.clone()), Arc::new(CoreType::Set))),
    );
    let ite_ty = CoreType::Arrow(Arc::new(CoreType::Prop), Arc::new(s2s2s.clone()));
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1..=6 => Some(CoreType::Set),      // a, b, x, y, n, z0
        10 => Some(sep_ty.clone()),        // flx_sep : Set -> (Set -> Prop) -> Set
        11 => Some(ite_ty.clone()),        // flx_ite : Prop -> Set -> Set -> Set
        12 | 13 => Some(s2s.clone()),      // f, succ : Set -> Set
        14 | 15 | 16 => Some(s2s2s.clone()), // add, mul, div : Set -> Set -> Set
        20 => Some(s2o.clone()),           // P : Set -> Prop
        21 | 22 => Some(s2s2o.clone()),    // le, lt : Set -> Set -> Prop
        _ => None,
    });
    let app = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(x))
    };
    let app2 = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        app(app(f, x), y)
    };
    let eq_s = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(x), Arc::new(y))
    };
    let imp = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(x), Arc::new(y))
    };
    let not = |x: CanonicalTerm<u32>| CanonicalTerm::Not(Arc::new(x));
    let fa_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let b0 = CanonicalTerm::Bound(0);
    let b1 = CanonicalTerm::Bound(1);
    let b2 = CanonicalTerm::Bound(2);

    // 1. ZFC separation `flx_sep(a, λx. P(x))` alongside `Prop`-taking `flx_ite` must NOT
    //    spuriously intern `HoApp(Set, Prop)` and must prove + replay cleanly.
    let a = CanonicalTerm::Global(1);
    let b = CanonicalTerm::Global(2);
    let sep_term = app2(
        CanonicalTerm::Global(10),
        a.clone(),
        CanonicalTerm::Lam(CoreType::Set, Arc::new(app(CanonicalTerm::Global(20), b0.clone()))),
    );
    let ax_f_sep = check_closed(&gt, &eq_s(app(CanonicalTerm::Global(12), sep_term.clone()), b.clone()));
    let ax_ite = check_closed(
        &gt,
        &eq_s(
            app(
                app2(CanonicalTerm::Global(11), CanonicalTerm::Truth, a.clone()),
                b.clone(),
            ),
            a.clone(),
        ),
    );
    let prems_zfc = [
        SolverPremise { name: "f_sep", fact: &ax_f_sep, source: PremiseSource::Imported },
        SolverPremise { name: "ite", fact: &ax_ite, source: PremiseSource::Imported },
    ];
    let ctx_zfc = ProofContext::root(foundation.clone(), gt.clone());
    let goal_zfc = check_scoped(&ctx_zfc, &eq_s(app(CanonicalTerm::Global(12), sep_term), b));
    let prob_zfc = SolverProblem {
        ctx: &ctx_zfc,
        goal: &goal_zfc,
        premises: &prems_zfc,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob_zfc,
        false,
        "ZFC flx_sep lambda with flx_ite must prove cleanly without HoApp bloat",
    );

    // 2. Bachmair–Ganzinger Ordered Chaining modeled on `DIV_LE_MONOTONE` (`hol4_th0__006706`):
    //    pure & mixed `le`/`lt` transitivity + noisy order axioms + 4-step chain => `⊥`.
    let x = CanonicalTerm::Global(3);
    let y = CanonicalTerm::Global(4);
    let n = CanonicalTerm::Global(5);
    let z0 = CanonicalTerm::Global(6);
    let succ = CanonicalTerm::Global(13);
    let add = CanonicalTerm::Global(14);
    let mul = CanonicalTerm::Global(15);
    let div = CanonicalTerm::Global(16);
    let le = CanonicalTerm::Global(21);
    let lt = CanonicalTerm::Global(22);

    let t_sy = app2(mul.clone(), app(succ, app2(div.clone(), y.clone(), n.clone())), n.clone());
    let t_x = app2(mul, app2(div, x.clone(), n.clone()), n);
    let facts_ord = vec![
        check_closed(
            &gt,
            &fa_s(fa_s(fa_s(imp(
                app2(le.clone(), b2.clone(), b1.clone()),
                imp(app2(le.clone(), b1.clone(), b0.clone()), app2(le.clone(), b2.clone(), b0.clone())),
            )))),
        ),
        check_closed(
            &gt,
            &fa_s(fa_s(fa_s(imp(
                app2(lt.clone(), b2.clone(), b1.clone()),
                imp(app2(le.clone(), b1.clone(), b0.clone()), app2(lt.clone(), b2.clone(), b0.clone())),
            )))),
        ),
        check_closed(
            &gt,
            &fa_s(fa_s(fa_s(imp(
                app2(le.clone(), b2.clone(), b1.clone()),
                imp(app2(lt.clone(), b1.clone(), b0.clone()), app2(lt.clone(), b2.clone(), b0.clone())),
            )))),
        ),
        check_closed(&gt, &fa_s(not(app2(lt.clone(), b0.clone(), b0.clone())))),
        check_closed(&gt, &fa_s(fa_s(app2(le.clone(), b1.clone(), app2(add, b1.clone(), b0.clone()))))),
        check_closed(&gt, &fa_s(app2(le.clone(), z0, b0.clone()))),
        check_closed(&gt, &fa_s(app2(le.clone(), b0.clone(), b0))),
        check_closed(&gt, &app2(lt, y.clone(), t_sy.clone())),
        check_closed(&gt, &app2(le.clone(), t_sy, t_x.clone())),
        check_closed(&gt, &app2(le.clone(), t_x, x.clone())),
        check_closed(&gt, &app2(le, x, y)),
    ];
    let prems_ord: Vec<SolverPremise<'_, u32>> = facts_ord
        .iter()
        .map(|f| SolverPremise { name: "ord", fact: f, source: PremiseSource::Imported })
        .collect();
    let ctx_ord = ProofContext::root(foundation, gt);
    let goal_ord = check_scoped(&ctx_ord, &CanonicalTerm::Falsum);
    let prob_ord = SolverProblem {
        ctx: &ctx_ord,
        goal: &goal_ord,
        premises: &prems_ord,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob_ord,
        true,
        "Bachmair-Ganzinger ordered chaining DIV_LE_MONOTONE must replay 0-TCB",
    );
}

#[test]
fn superposition_r30_demand_choice_and_directed_ramsey_replay() {
    let foundation = checked_foundation().expect("foundation");
    let s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let s2s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2o.clone()));
    let choice_ty = CoreType::Arrow(Arc::new(s2o.clone()), Arc::new(CoreType::Set));
    let s2o_gt = s2o.clone();
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 | 2 => Some(CoreType::Set),      // a, z
        3 => Some(CoreType::Prop),         // G
        10 | 11 => Some(s2o_gt.clone()),   // Q, g : Set -> Prop
        12 => Some(choice_ty.clone()),     // eps : (Set -> Prop) -> Set
        13 => Some(s2s.clone()),           // s : Set -> Set
        14 | 15 => Some(s2s2o.clone()),    // r, b : Set -> Set -> Prop
        _ => None,
    });
    let app = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(x))
    };
    let app2 = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        app(app(f, x), y)
    };
    let eq_s = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(x), Arc::new(y))
    };
    let imp = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(x), Arc::new(y))
    };
    let or = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Or(Arc::new(x), Arc::new(y))
    };
    let not = |x: CanonicalTerm<u32>| CanonicalTerm::Not(Arc::new(x));
    let fa_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let fa_p = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(s2o.clone(), Arc::new(b));
    let b0 = CanonicalTerm::Bound(0);
    let b1 = CanonicalTerm::Bound(1);
    let b2 = CanonicalTerm::Bound(2);

    // 1. Guarded Hilbert Choice (`∀P:(Set→Prop) ∀x:Set. g x => P x => P (eps P)`):
    //    `g a`, `Q a`, `Q (eps Q) => G` ⊢ `G`.
    let a = CanonicalTerm::Global(1);
    let g_prop = CanonicalTerm::Global(3);
    let q = CanonicalTerm::Global(10);
    let guard = CanonicalTerm::Global(11);
    let eps = CanonicalTerm::Global(12);
    let facts_ch = vec![
        check_closed(
            &gt,
            &fa_p(fa_s(imp(
                app(guard.clone(), b0.clone()),
                imp(
                    app(b1.clone(), b0.clone()),
                    app(b1.clone(), app(eps.clone(), b1.clone())),
                ),
            ))),
        ),
        check_closed(&gt, &app(guard, a.clone())),
        check_closed(&gt, &app(q.clone(), a)),
        check_closed(&gt, &imp(app(q.clone(), app(eps, q)), g_prop.clone())),
    ];
    let prems_ch: Vec<SolverPremise<'_, u32>> = facts_ch
        .iter()
        .map(|f| SolverPremise { name: "ch", fact: f, source: PremiseSource::Imported })
        .collect();
    let ctx_ch = ProofContext::root(foundation.clone(), gt.clone());
    let goal_ch = check_scoped(&ctx_ch, &g_prop);
    let prob_ch = SolverProblem {
        ctx: &ctx_ch,
        goal: &goal_ch,
        premises: &prems_ch,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob_ch,
        true,
        "Vampire Choice.cpp demand-driven Hilbert choice must prove and replay 0-TCB",
    );

    // 2. Ramsey R(3,3) = 6 over Peano (`s(X) != z`, `sinj`, symmetric 2-coloring, no red or
    //    blue triangle) via Herbrand + width-chunked `SatChain` reconstruction & kernel replay.
    let z = CanonicalTerm::Global(2);
    let s = CanonicalTerm::Global(13);
    let r = CanonicalTerm::Global(14);
    let b = CanonicalTerm::Global(15);
    let facts_ram = vec![
        check_closed(&gt, &fa_s(not(eq_s(app(s.clone(), b0.clone()), z)))),
        check_closed(
            &gt,
            &fa_s(fa_s(imp(
                eq_s(app(s.clone(), b1.clone()), app(s, b0.clone())),
                eq_s(b1.clone(), b0.clone()),
            ))),
        ),
        check_closed(&gt, &fa_s(not(app2(r.clone(), b0.clone(), b0.clone())))),
        check_closed(&gt, &fa_s(not(app2(b.clone(), b0.clone(), b0.clone())))),
        check_closed(
            &gt,
            &fa_s(fa_s(imp(
                app2(r.clone(), b1.clone(), b0.clone()),
                app2(r.clone(), b0.clone(), b1.clone()),
            ))),
        ),
        check_closed(
            &gt,
            &fa_s(fa_s(imp(
                app2(b.clone(), b1.clone(), b0.clone()),
                app2(b.clone(), b0.clone(), b1.clone()),
            ))),
        ),
        check_closed(
            &gt,
            &fa_s(fa_s(or(
                eq_s(b1.clone(), b0.clone()),
                or(app2(r.clone(), b1.clone(), b0.clone()), app2(b.clone(), b1.clone(), b0.clone())),
            ))),
        ),
        check_closed(
            &gt,
            &fa_s(fa_s(fa_s(or(
                not(app2(r.clone(), b2.clone(), b1.clone())),
                or(
                    not(app2(r.clone(), b2.clone(), b0.clone())),
                    not(app2(r, b1.clone(), b0.clone())),
                ),
            )))),
        ),
        check_closed(
            &gt,
            &fa_s(fa_s(fa_s(or(
                not(app2(b.clone(), b2.clone(), b1.clone())),
                or(
                    not(app2(b.clone(), b2.clone(), b0.clone())),
                    not(app2(b, b1, b0)),
                ),
            )))),
        ),
    ];
    let prems_ram: Vec<SolverPremise<'_, u32>> = facts_ram
        .iter()
        .map(|f| SolverPremise { name: "ram", fact: f, source: PremiseSource::Imported })
        .collect();
    let ctx_ram = ProofContext::root(foundation, gt);
    let goal_ram = check_scoped(&ctx_ram, &CanonicalTerm::Falsum);
    let prob_ram = SolverProblem {
        ctx: &ctx_ram,
        goal: &goal_ram,
        premises: &prems_ram,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let ram_budget_cfg = SolverBudget {
        max_work: 65_536,
        max_clauses: 8_192,
        max_proof_nodes: 256_000,
    };
    let mut ram_budget = crate::engines::BudgetTracker::new_tier2(ram_budget_cfg);
    let mut ram_rec = ProofReconstructor::new(
        prob_ram.ctx,
        prob_ram.premises,
        prob_ram.import_base,
        ram_budget_cfg.max_proof_nodes,
    );
    match crate::engines::superposition::run(&prob_ram, &mut ram_budget, &mut ram_rec) {
        crate::engines::EngineResult::Proved { proof, .. } => {
            let imports: Vec<_> = ram_rec
                .into_used_premises()
                .into_iter()
                .map(|ix| prob_ram.premises[ix].fact.clone())
                .collect();
            assert_replays(prob_ram.ctx, &imports, prob_ram.goal, &proof);
        }
        other => panic!(
            "Ramsey R(3,3)=6 Herbrand + SatChain must reconstruct & replay 0-TCB: got {other:?}"
        ),
    }
}

#[test]
fn ho_reduce_r30_guarded_pointwise_ext_cong_and_deep_hoder_replay() {
    let foundation = checked_foundation().expect("foundation");
    let s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let s2s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2s.clone()));
    let f_to_o = CoreType::Arrow(Arc::new(s2s.clone()), Arc::new(CoreType::Prop));
    let p_to_o = CoreType::Arrow(Arc::new(s2o.clone()), Arc::new(CoreType::Prop));
    let sum_ty = CoreType::Arrow(
        Arc::new(s2s.clone()),
        Arc::new(CoreType::Arrow(Arc::new(s2o.clone()), Arc::new(CoreType::Set))),
    );
    let set_op_ty = CoreType::Arrow(
        Arc::new(s2o.clone()),
        Arc::new(CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2o.clone()))),
    );
    let s2s_gt = s2s.clone();
    let s2o_gt = s2o.clone();
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 | 2 | 3 => Some(CoreType::Set), // e, z0, a
        10 => Some(s2s_gt.clone()),       // f : Set -> Set
        11 => Some(s2s2s.clone()),        // add : Set -> Set -> Set
        12 | 13 | 14 => Some(s2o_gt.clone()), // EMPTY, g0, R : Set -> Prop
        15 => Some(f_to_o.clone()),       // gf : (Set -> Set) -> Prop
        16 => Some(p_to_o.clone()),       // gs : (Set -> Prop) -> Prop
        17 => Some(sum_ty.clone()),       // SUM_IMAGE
        18 | 19 => Some(set_op_ty.clone()), // INS, DEL
        _ => None,
    });
    let app = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(x))
    };
    let app2 = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        app(app(f, x), y)
    };
    let eq_s = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(x), Arc::new(y))
    };
    let eq_o = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Prop, Arc::new(x), Arc::new(y))
    };
    let imp = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(x), Arc::new(y))
    };
    let fa_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let fa_f = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(s2s.clone(), Arc::new(b));
    let fa_p = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(s2o.clone(), Arc::new(b));
    let b0 = CanonicalTerm::Bound(0);
    let b1 = CanonicalTerm::Bound(1);
    let b2 = CanonicalTerm::Bound(2);

    // 1. Guarded pointwise equivalence discharging `cong_SUM_IMAGE_1` (`hol4_th0__008106` shape)
    let e = CanonicalTerm::Global(1);
    let z0 = CanonicalTerm::Global(2);
    let f = CanonicalTerm::Global(10);
    let add = CanonicalTerm::Global(11);
    let empty = CanonicalTerm::Global(12);
    let g0 = CanonicalTerm::Global(13);
    let gf = CanonicalTerm::Global(15);
    let gs = CanonicalTerm::Global(16);
    let sum_img = CanonicalTerm::Global(17);
    let ins = CanonicalTerm::Global(18);
    let del = CanonicalTerm::Global(19);

    let facts_cong = vec![
        check_closed(
            &gt,
            &fa_f(imp(
                app(gf.clone(), b0.clone()),
                fa_p(imp(
                    app(gs.clone(), b0.clone()),
                    fa_p(imp(
                        app(gs.clone(), b0.clone()),
                        imp(
                            fa_s(imp(
                                app(g0.clone(), b0.clone()),
                                eq_o(app(b2.clone(), b0.clone()), app(b1.clone(), b0.clone())),
                            )),
                            eq_s(
                                app2(sum_img.clone(), b2.clone(), b1.clone()),
                                app2(sum_img.clone(), b2.clone(), b0.clone()),
                            ),
                        ),
                    )),
                )),
            )),
        ),
        check_closed(
            &gt,
            &fa_s(imp(
                app(g0.clone(), b0.clone()),
                fa_s(imp(
                    app(g0.clone(), b0.clone()),
                    eq_o(
                        app(app2(del.clone(), empty.clone(), b1.clone()), b0.clone()),
                        app(empty.clone(), b0.clone()),
                    ),
                )),
            )),
        ),
        check_closed(&gt, &eq_s(app2(sum_img.clone(), f.clone(), empty.clone()), z0.clone())),
        check_closed(
            &gt,
            &eq_s(
                app2(sum_img.clone(), f.clone(), app2(ins.clone(), empty.clone(), e.clone())),
                app2(
                    add.clone(),
                    app(f.clone(), e.clone()),
                    app2(sum_img.clone(), f.clone(), app2(del.clone(), empty.clone(), e.clone())),
                ),
            ),
        ),
        check_closed(&gt, &eq_s(app2(add, app(f.clone(), e.clone()), z0), app(f.clone(), e.clone()))),
        check_closed(&gt, &app(gf, f.clone())),
        check_closed(&gt, &app(g0.clone(), e.clone())),
        check_closed(&gt, &app(gs.clone(), empty.clone())),
        check_closed(
            &gt,
            &fa_s(imp(
                app(g0, b0.clone()),
                app(gs, app2(del, empty.clone(), b0.clone())),
            )),
        ),
    ];
    let prems_cong: Vec<SolverPremise<'_, u32>> = facts_cong
        .iter()
        .map(|fact| SolverPremise { name: "c", fact, source: PremiseSource::Imported })
        .collect();
    let ctx_cong = ProofContext::root(foundation.clone(), gt.clone());
    let goal_cong = check_scoped(
        &ctx_cong,
        &eq_s(
            app2(sum_img, f.clone(), app2(ins, empty, e.clone())),
            app(f, e),
        ),
    );
    let prob_cong = SolverProblem {
        ctx: &ctx_cong,
        goal: &goal_cong,
        premises: &prems_cong,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let solved_cong = match solve(
        &prob_cong,
        &SolverConfig {
            enabled: true,
            ..SolverConfig::default()
        },
    ) {
        SolveOutcome::Proved(s) => s,
        other => panic!("guarded pointwise ext + cong_SUM_IMAGE must solve, got {other:?}"),
    };
    let imp_cong: Vec<_> = solved_cong
        .used_premises
        .iter()
        .map(|&ix| prems_cong[ix].fact.clone())
        .collect();
    assert_replays(&ctx_cong, &imp_cong, &goal_cong, &solved_cong.proof);

    // 2. 12-chained HO-DER definitional equalities as a PREMISE (exceeding old MAX_HO_DER_CHAIN = 8):
    //    `∀P0..P11:(Set->Prop). (∀x. P0 x <=> R x) => ... => (∀x. P11 x <=> P10 x) => P11 a` ⊢ `R a`
    let a = CanonicalTerm::Global(3);
    let r = CanonicalTerm::Global(14);
    let mut chain = app(b0.clone(), a.clone());
    for step in (0usize..12).rev() {
        let p_cur = CanonicalTerm::Bound(12 - 1 - step + 1); // under inner `∀x:Set`
        let rhs_pred = if step == 0 {
            r.clone()
        } else {
            CanonicalTerm::Bound(12 - 1 - (step - 1) + 1)
        };
        let def_eq = fa_s(eq_o(app(p_cur, b0.clone()), app(rhs_pred, b0.clone())));
        chain = imp(def_eq, chain);
    }
    for _ in 0..12 {
        chain = fa_p(chain);
    }
    let ax_hoder = check_closed(&gt, &chain);
    let ctx_hoder = ProofContext::root(foundation, gt);
    let goal_hoder = check_scoped(&ctx_hoder, &app(r, a));
    let prems_hoder = [SolverPremise {
        name: "hoder",
        fact: &ax_hoder,
        source: PremiseSource::Imported,
    }];
    let prob_hoder = SolverProblem {
        ctx: &ctx_hoder,
        goal: &goal_hoder,
        premises: &prems_hoder,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut b_hoder = crate::engines::BudgetTracker::new_tier2(SolverBudget::default());
    let mut rec_hoder = ProofReconstructor::new(&ctx_hoder, &prems_hoder, 0, 16_384);
    match crate::engines::ho_reduce::run(&prob_hoder, &mut b_hoder, &mut rec_hoder) {
        crate::engines::EngineResult::Proved { proof, .. } => {
            let imp_h: Vec<_> = rec_hoder
                .into_used_premises()
                .into_iter()
                .map(|ix| prems_hoder[ix].fact.clone())
                .collect();
            assert_replays(&ctx_hoder, &imp_h, &goal_hoder, &proof);
        }
        other => panic!("12-chain HO-DER must prove cleanly via ho_reduce, got {other:?}"),
    }
}

#[test]
fn superposition_r30_review_regressions_hoapp_arg_noneta_sos_chaining_nonground_choice() {
    let foundation = checked_foundation().expect("foundation");
    let s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let s2s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2s.clone()));
    let s2s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2o.clone()));
    let f2o = CoreType::Arrow(Arc::new(s2s.clone()), Arc::new(CoreType::Prop));
    let choice_ty = CoreType::Arrow(Arc::new(s2o.clone()), Arc::new(CoreType::Set));
    let s2s_gt = s2s.clone();
    let f2o_gt = f2o.clone();
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1..=5 => Some(CoreType::Set),     // a, b, c, d, e
        6 => Some(CoreType::Prop),        // G
        10 | 11 => Some(s2s_gt.clone()),  // f, g : Set -> Set
        12 | 13 => Some(s2s2s.clone()),   // f2, g2 : Set -> Set -> Set
        14 | 15 => Some(f2o_gt.clone()),  // H, K : (Set -> Set) -> Prop
        16 => Some(choice_ty.clone()),    // eps : (Set -> Prop) -> Set
        17 | 18 => Some(s2s2o.clone()),   // R, le : Set -> Set -> Prop
        _ => None,
    });
    let app = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(x))
    };
    let app2 = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        app(app(f, x), y)
    };
    let eq_s = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(x), Arc::new(y))
    };
    let imp = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(x), Arc::new(y))
    };
    let fa_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let fa_f = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(s2s.clone(), Arc::new(b));
    let fa_p = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(s2o.clone(), Arc::new(b));
    let fa_m = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(f2o.clone(), Arc::new(b));
    let b0 = CanonicalTerm::Bound(0);
    let b1 = CanonicalTerm::Bound(1);
    let b2 = CanonicalTerm::Bound(2);

    // 1. `HoApp(M, f)` argument position (`i == 1`) with quantified `M : (Set→Set)→Prop`:
    //    `(∀x. f x = g x) ⊢ ∀M:(Set→Set)→Prop. M f → M g`
    let f = CanonicalTerm::Global(10);
    let g = CanonicalTerm::Global(11);
    let ax_pw = check_closed(
        &gt,
        &fa_s(eq_s(app(f.clone(), b0.clone()), app(g.clone(), b0.clone()))),
    );
    let prems1 = [SolverPremise { name: "pw", fact: &ax_pw, source: PremiseSource::Imported }];
    let ctx1 = ProofContext::root(foundation.clone(), gt.clone());
    let goal1 = check_scoped(
        &ctx1,
        &fa_m(imp(app(b0.clone(), f), app(b0.clone(), g))),
    );
    let prob1 = SolverProblem {
        ctx: &ctx1,
        goal: &goal1,
        premises: &prems1,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob1,
        true,
        "HoApp(M, f) argument position must intern HoApp(Set, Set)",
    );

    // 2. non-η lambda extensionality under quantified arrow type:
    //    `∀x. f2 x x = g2 x x`, `∀F:(Set→Set). H F → K F`, `H (λx. f2 x x)` ⊢ `K (λx. g2 x x)`
    let f2 = CanonicalTerm::Global(12);
    let g2 = CanonicalTerm::Global(13);
    let h = CanonicalTerm::Global(14);
    let k = CanonicalTerm::Global(15);
    let lam_f2 = CanonicalTerm::Lam(
        CoreType::Set,
        Arc::new(app2(f2.clone(), b0.clone(), b0.clone())),
    );
    let lam_g2 = CanonicalTerm::Lam(
        CoreType::Set,
        Arc::new(app2(g2.clone(), b0.clone(), b0.clone())),
    );
    let ax_diag = check_closed(
        &gt,
        &fa_s(eq_s(
            app2(f2, b0.clone(), b0.clone()),
            app2(g2, b0.clone(), b0.clone()),
        )),
    );
    let ax_hk = check_closed(
        &gt,
        &fa_f(imp(app(h.clone(), b0.clone()), app(k.clone(), b0.clone()))),
    );
    let ax_hf = check_closed(&gt, &app(h, lam_f2));
    let prems2 = [
        SolverPremise { name: "diag", fact: &ax_diag, source: PremiseSource::Imported },
        SolverPremise { name: "hk", fact: &ax_hk, source: PremiseSource::Imported },
        SolverPremise { name: "hf", fact: &ax_hf, source: PremiseSource::Imported },
    ];
    let ctx2 = ProofContext::root(foundation.clone(), gt.clone());
    let goal2 = check_scoped(&ctx2, &app(k, lam_g2));
    let prob2 = SolverProblem {
        ctx: &ctx2,
        goal: &goal2,
        premises: &prems2,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob2,
        true,
        "non-eta lambda extensionality under quantified arrow sort",
    );

    // 3. order facts BEFORE duplicate transitivity axioms (SoS ordering!)
    let a = CanonicalTerm::Global(1);
    let b = CanonicalTerm::Global(2);
    let c = CanonicalTerm::Global(3);
    let d = CanonicalTerm::Global(4);
    let le = CanonicalTerm::Global(18);
    let trans_formula = fa_s(fa_s(fa_s(imp(
        app2(le.clone(), b2.clone(), b1.clone()),
        imp(app2(le.clone(), b1.clone(), b0.clone()), app2(le.clone(), b2.clone(), b0.clone())),
    ))));
    let facts_sos = vec![
        // Order facts intentionally placed BEFORE both duplicate transitivity axioms!
        check_closed(&gt, &app2(le.clone(), a.clone(), b.clone())),
        check_closed(&gt, &app2(le.clone(), b, c.clone())),
        check_closed(&gt, &app2(le.clone(), c, d.clone())),
        check_closed(&gt, &trans_formula),
        check_closed(&gt, &trans_formula),
    ];
    let prems_sos: Vec<SolverPremise<'_, u32>> = facts_sos
        .iter()
        .map(|fact| SolverPremise { name: "s", fact, source: PremiseSource::Imported })
        .collect();
    let ctx_sos = ProofContext::root(foundation.clone(), gt.clone());
    let goal_sos = check_scoped(&ctx_sos, &app2(le, a.clone(), d));
    let prob_sos = SolverProblem {
        ctx: &ctx_sos,
        goal: &goal_sos,
        premises: &prems_sos,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob_sos,
        true,
        "order facts before duplicate transitivity axioms under SoS",
    );

    // 4. demand-driven Hilbert choice with a NON-GROUND predicate term `eps(R y)`
    //    exercising `alpha_canon_term` + `set_shifted` + `StepOrigin::HoBetaSubst` kernel replay!
    let g_prop = CanonicalTerm::Global(6);
    let eps = CanonicalTerm::Global(16);
    let r = CanonicalTerm::Global(17);
    let choice_ax = fa_p(fa_s(imp(
        app(b1.clone(), b0.clone()),
        app(b1.clone(), app(eps.clone(), b1)),
    )));
    let facts_ng = vec![
        check_closed(&gt, &choice_ax),
        check_closed(&gt, &choice_ax), // duplicate choice axiom deduplication check
        check_closed(&gt, &fa_s(app2(r.clone(), b0.clone(), a.clone()))),
        check_closed(
            &gt,
            &fa_s(imp(
                app2(r.clone(), b0.clone(), app(eps, app(r, b0))),
                g_prop.clone(),
            )),
        ),
    ];
    let prems_ng: Vec<SolverPremise<'_, u32>> = facts_ng
        .iter()
        .map(|fact| SolverPremise { name: "ng", fact, source: PremiseSource::Imported })
        .collect();
    let ctx_ng = ProofContext::root(foundation, gt);
    let goal_ng = check_scoped(&ctx_ng, &g_prop);
    let prob_ng = SolverProblem {
        ctx: &ctx_ng,
        goal: &goal_ng,
        premises: &prems_ng,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob_ng,
        true,
        "non-ground demand-driven choice `eps(R y)` + duplicate choice dedup must replay 0-TCB",
    );
}

#[test]
fn r31_extensionality_sine_seeding_connects_pure_equality_goal_and_replays() {
    let foundation = checked_foundation().expect("foundation");
    let s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let s2s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2s.clone()));
    let s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let s2s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2o.clone()));
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 | 2 => Some(CoreType::Set),               // a, b
        10 | 11 => Some(s2s2s.clone()),             // inter, nse
        20 | 21 => Some(s2s2o.clone()),             // member, subclass
        100..=299 => Some(s2o.clone()),             // distractor unary predicates
        300..=499 => Some(CoreType::Set),           // distractor constants
        _ => None,
    });
    let app = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(x))
    };
    let app2 = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        app(app(f, x), y)
    };
    let eq_s = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(x), Arc::new(y))
    };
    let imp = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(a), Arc::new(b))
    };
    let or = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Or(Arc::new(a), Arc::new(b))
    };
    let not = |a: CanonicalTerm<u32>| CanonicalTerm::Not(Arc::new(a));
    let fa_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let b0 = CanonicalTerm::Bound(0);
    let b1 = CanonicalTerm::Bound(1);
    let b2 = CanonicalTerm::Bound(2);
    let a = CanonicalTerm::Global(1);
    let b = CanonicalTerm::Global(2);
    let inter = CanonicalTerm::Global(10);
    let nse = CanonicalTerm::Global(11);
    let member = CanonicalTerm::Global(20);
    let subclass = CanonicalTerm::Global(21);

    // Core NBG-style extensionality axioms (`subclass` has ZERO overlap with goal `{inter, a, b}`!):
    let mut facts = vec![
        // Disconnected extensionality axiom: ∀X Y. subclass(X,Y) => subclass(Y,X) => X = Y
        check_closed(
            &gt,
            &fa_s(fa_s(imp(
                app2(subclass.clone(), b1.clone(), b0.clone()),
                imp(
                    app2(subclass.clone(), b0.clone(), b1.clone()),
                    eq_s(b1.clone(), b0.clone()),
                ),
            ))),
        ),
        // not_subclass1: ∀X Y. member(nse(X,Y), X) | subclass(X,Y)
        check_closed(
            &gt,
            &fa_s(fa_s(or(
                app2(
                    member.clone(),
                    app2(nse.clone(), b1.clone(), b0.clone()),
                    b1.clone(),
                ),
                app2(subclass.clone(), b1.clone(), b0.clone()),
            ))),
        ),
        // not_subclass2: ∀X Y. ~member(nse(X,Y), Y) | subclass(X,Y)
        check_closed(
            &gt,
            &fa_s(fa_s(or(
                not(app2(
                    member.clone(),
                    app2(nse, b1.clone(), b0.clone()),
                    b0.clone(),
                )),
                app2(subclass, b1.clone(), b0.clone()),
            ))),
        ),
        // intersection1/2/3:
        check_closed(
            &gt,
            &fa_s(fa_s(fa_s(imp(
                app2(
                    member.clone(),
                    b2.clone(),
                    app2(inter.clone(), b1.clone(), b0.clone()),
                ),
                app2(member.clone(), b2.clone(), b1.clone()),
            )))),
        ),
        check_closed(
            &gt,
            &fa_s(fa_s(fa_s(imp(
                app2(
                    member.clone(),
                    b2.clone(),
                    app2(inter.clone(), b1.clone(), b0.clone()),
                ),
                app2(member.clone(), b2.clone(), b0.clone()),
            )))),
        ),
        check_closed(
            &gt,
            &fa_s(fa_s(fa_s(imp(
                app2(member.clone(), b2.clone(), b1.clone()),
                imp(
                    app2(member.clone(), b2.clone(), b0.clone()),
                    app2(member, b2, app2(inter.clone(), b1, b0)),
                ),
            )))),
        ),
    ];
    // Add 70 unrelated distractor axioms so SInE filtering (`>= 64` clauses) actively triggers!
    for i in 0..70u32 {
        facts.push(check_closed(
            &gt,
            &app(
                CanonicalTerm::Global(100 + i),
                CanonicalTerm::Global(300 + i),
            ),
        ));
    }
    let prems: Vec<SolverPremise<'_, u32>> = facts
        .iter()
        .map(|fact| SolverPremise {
            name: "ax",
            fact,
            source: PremiseSource::Imported,
        })
        .collect();
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(
        &ctx,
        &eq_s(
            app2(inter.clone(), a.clone(), b.clone()),
            app2(inter, b, a),
        ),
    );
    // Verify formula-level SInE `SymbolGraph` seeds extensionality (level 1) & connects `not_subclass` (level 2)!
    let graph = crate::relevance::symbols::SymbolGraph::build(
        &ctx,
        goal.term(),
        prems.iter().map(|p| p.fact.term()),
        Default::default(),
        || Some(()),
    )
    .expect("SymbolGraph build");
    let lvls = graph.levels(15, 16, 4, true);
    assert_eq!(lvls[0], 1, "extensionality axiom must be seeded at SInE level 1");
    assert!(lvls[1] <= 2 && lvls[2] <= 2, "subclass helpers must be reached at SInE level <= 2");
    assert_eq!(lvls[10], 255, "unrelated distractor axioms must remain pruned");

    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob,
        true,
        "extensionality-aware SInE seeding must solve & replay pure-equality NBG commutativity",
    );
}

#[test]
fn r31_outer_set_interleaved_trigger_priority_and_3slot_symm_cong_replays() {
    let foundation = checked_foundation().expect("foundation");
    let s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let s2s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2s.clone()));
    let s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let s2o_to_o = CoreType::Arrow(Arc::new(s2o.clone()), Arc::new(CoreType::Prop));
    let del_ty = CoreType::Arrow(
        Arc::new(s2o.clone()),
        Arc::new(CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2o.clone()))),
    );
    let ins_ty = CoreType::Arrow(
        Arc::new(CoreType::Set),
        Arc::new(CoreType::Arrow(Arc::new(s2o.clone()), Arc::new(s2o.clone()))),
    );
    let sum_ty = CoreType::Arrow(
        Arc::new(s2s.clone()),
        Arc::new(CoreType::Arrow(Arc::new(s2o.clone()), Arc::new(CoreType::Set))),
    );
    let s2o_gt = s2o.clone();
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 | 2 => Some(s2o_gt.clone()),    // g0, g1
        3 => Some(s2s2s.clone()),         // add
        4 => Some(CoreType::Set),         // zero
        5 => Some(del_ty.clone()),        // del
        6 => Some(s2o_gt.clone()),        // empty
        7 => Some(s2o_to_o.clone()),      // fin
        8 => Some(sum_ty.clone()),        // sum_img
        9 => Some(ins_ty.clone()),        // ins
        _ => None,
    });
    let app = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(x))
    };
    let app2 = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        app(app(f, x), y)
    };
    let app3 = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>, z: CanonicalTerm<u32>| {
        app(app2(f, x, y), z)
    };
    let eq_s = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(x), Arc::new(y))
    };
    let iff = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Prop, Arc::new(x), Arc::new(y))
    };
    let imp = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(a), Arc::new(b))
    };
    let and = |a: CanonicalTerm<u32>, b: CanonicalTerm<u32>| {
        CanonicalTerm::And(Arc::new(a), Arc::new(b))
    };
    let fa_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let fa_f = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(s2s.clone(), Arc::new(b));
    let fa_p = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(s2o.clone(), Arc::new(b));
    let b0 = CanonicalTerm::Bound(0);
    let b1 = CanonicalTerm::Bound(1);
    let b2 = CanonicalTerm::Bound(2);
    let b3 = CanonicalTerm::Bound(3);
    let g0 = CanonicalTerm::Global(1);
    let g1 = CanonicalTerm::Global(2);
    let add = CanonicalTerm::Global(3);
    let zero = CanonicalTerm::Global(4);
    let del = CanonicalTerm::Global(5);
    let empty = CanonicalTerm::Global(6);
    let fin = CanonicalTerm::Global(7);
    let sum_img = CanonicalTerm::Global(8);
    let ins = CanonicalTerm::Global(9);

    let f_guard = |f_idx: usize| {
        fa_s(imp(
            app(g1.clone(), b0.clone()),
            app(g0.clone(), app(CanonicalTerm::Bound(f_idx + 1), b0.clone())),
        ))
    };
    // 3-slot symmetric congruence `cong_sum_1` (`CL0: i->i, CL1: i->o, CR1: i->o`):
    let cong_sum_1 = check_closed(
        &gt,
        &fa_f(fa_p(fa_p(imp(
            f_guard(2),
            imp(
                fa_s(imp(
                    app(g1.clone(), b0.clone()),
                    iff(app(b2.clone(), b0.clone()), app(b1.clone(), b0.clone())),
                )),
                eq_s(
                    app2(sum_img.clone(), b2.clone(), b1.clone()),
                    app2(sum_img.clone(), b2.clone(), b0.clone()),
                ),
            ),
        )))),
    );
    let ax_add0 = check_closed(
        &gt,
        &fa_s(imp(
            app(g0.clone(), b0.clone()),
            eq_s(app2(add.clone(), b0.clone(), zero.clone()), b0.clone()),
        )),
    );
    let ax_del_empty = check_closed(
        &gt,
        &fa_s(imp(
            app(g1.clone(), b0.clone()),
            fa_s(imp(
                app(g1.clone(), b0.clone()),
                iff(
                    app3(del.clone(), empty.clone(), b1.clone(), b0.clone()),
                    app(empty.clone(), b0.clone()),
                ),
            )),
        )),
    );
    let ax_fin_empty = check_closed(&gt, &app(fin.clone(), empty.clone()));
    // Interleaved `outer_sets = 1` theorem `ax_step` (exact `SUM_IMAGE_THM` shape):
    let ax_step = check_closed(
        &gt,
        &fa_f(imp(
            f_guard(0),
            and(
                eq_s(app2(sum_img.clone(), b0.clone(), empty.clone()), zero),
                fa_s(imp(
                    app(g1.clone(), b0.clone()),
                    fa_p(imp(
                        app(fin, b0.clone()),
                        eq_s(
                            app2(
                                sum_img.clone(),
                                b2.clone(),
                                app2(ins.clone(), b1.clone(), b0.clone()),
                            ),
                            app2(
                                add,
                                app(b2.clone(), b1.clone()),
                                app2(
                                    sum_img.clone(),
                                    b2.clone(),
                                    app2(del, b0.clone(), b1.clone()),
                                ),
                            ),
                        ),
                    )),
                )),
            ),
        )),
    );
    // Distractor congruence `cong_sum_0` to ensure 3-slot `symm_cong_pair` doesn't collide
    let cong_sum_0 = check_closed(
        &gt,
        &fa_f(fa_f(fa_p(imp(
            f_guard(2),
            imp(
                f_guard(1),
                imp(
                    fa_s(imp(
                        app(g1.clone(), b0.clone()),
                        eq_s(app(b3, b0.clone()), app(b2.clone(), b0.clone())),
                    )),
                    eq_s(
                        app2(sum_img.clone(), b2.clone(), b0.clone()),
                        app2(sum_img.clone(), b1.clone(), b0.clone()),
                    ),
                ),
            ),
        )))),
    );
    let prems = [
        SolverPremise { name: "cong_sum_0", fact: &cong_sum_0, source: PremiseSource::Imported },
        SolverPremise { name: "cong_sum_1", fact: &cong_sum_1, source: PremiseSource::Imported },
        SolverPremise { name: "ax_add0", fact: &ax_add0, source: PremiseSource::Imported },
        SolverPremise { name: "ax_del_empty", fact: &ax_del_empty, source: PremiseSource::Imported },
        SolverPremise { name: "ax_fin_empty", fact: &ax_fin_empty, source: PremiseSource::Imported },
        SolverPremise { name: "ax_step", fact: &ax_step, source: PremiseSource::Imported },
    ];
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(
        &ctx,
        &fa_f(imp(
            f_guard(0),
            fa_s(imp(
                app(g1, b0.clone()),
                eq_s(
                    app2(sum_img, b1.clone(), app2(ins, b0.clone(), empty)),
                    app(b1, b0),
                ),
            )),
        )),
    );
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut cfg = SolverConfig::enabled_default();
    cfg.tier2.enabled = true;
    let SolveOutcome::Proved(solved) = solve(&prob, &cfg) else {
        panic!("SUM_IMAGE__SING-shaped 3-slot symm_cong + outer_sets interleaved axiom must prove");
    };
    let imports: Vec<_> = solved
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);
}

#[test]
fn r31_tier1_lambda_def_gate_and_unused_lam_def_skip_replay() {
    let foundation = checked_foundation().expect("foundation");
    let s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let s2s_gt = s2s.clone();
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 => Some(CoreType::Set),               // a
        2 | 3 | 4 | 5 => Some(s2s_gt.clone()),  // f, g, h, unused_fn
        6 => Some(s2o.clone()),                 // p
        _ => None,
    });
    let app = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(x))
    };
    let eq_f = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(s2s.clone(), Arc::new(x), Arc::new(y))
    };
    let lam_s = |b: CanonicalTerm<u32>| CanonicalTerm::Lam(CoreType::Set, Arc::new(b));
    let b0 = CanonicalTerm::Bound(0);
    let a = CanonicalTerm::Global(1);
    let f = CanonicalTerm::Global(2);
    let g = CanonicalTerm::Global(3);
    let h = CanonicalTerm::Global(4);
    let unused_fn = CanonicalTerm::Global(5);
    let p = CanonicalTerm::Global(6);

    // Unused conservative lambda def (`unused_fn = λx. h(g(x))`) should be skipped cleanly in Tier-2,
    // while used `f = λx. g(h(x))` works cleanly in Tier-2 AND Tier-1 still proves opaque equality `p(f a)`!
    let def_f = check_closed(
        &gt,
        &eq_f(f.clone(), lam_s(app(g.clone(), app(h.clone(), b0.clone())))),
    );
    let def_unused = check_closed(
        &gt,
        &eq_f(unused_fn, lam_s(app(h.clone(), app(g.clone(), b0)))),
    );
    let fact_p = check_closed(&gt, &app(p.clone(), app(g, app(h, a.clone()))));
    let prems = [
        SolverPremise { name: "def_unused", fact: &def_unused, source: PremiseSource::Imported },
        SolverPremise { name: "def_f", fact: &def_f, source: PremiseSource::Imported },
        SolverPremise { name: "fact_p", fact: &fact_p, source: PremiseSource::Imported },
    ];
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(&ctx, &app(p, app(f, a)));
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob,
        true,
        "Tier-2 used lambda def + skipped unused lambda def must prove and replay 0-TCB",
    );
    // Also verify default portfolio (Tier-1 -> Tier-2) proves & replays with 0 rejection:
    let mut cfg = SolverConfig::enabled_default();
    cfg.tier2.enabled = true;
    let SolveOutcome::Proved(solved) = solve(&prob, &cfg) else {
        panic!("default portfolio must prove lambda def goal");
    };
    let imports: Vec<_> = solved
        .used_premises
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &solved.proof);
}


#[test]
fn r31_review_regressions_nonconservative_lam_def_and_deep_asymmetric_cong() {
    let foundation = checked_foundation().expect("foundation");
    let s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let s2s_gt = s2s.clone();
    let s2o_gt = s2o.clone();
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 | 2 => Some(CoreType::Set),         // a, b
        3 => Some(s2s_gt.clone()),            // g
        4 => Some(s2o_gt.clone()),            // p
        _ => None,
    });
    let eq_s = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(x), Arc::new(y))
    };
    let eq_f = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(s2s.clone(), Arc::new(x), Arc::new(y))
    };
    let not = |a: CanonicalTerm<u32>| CanonicalTerm::Not(Arc::new(a));
    let fa_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let lam_s = |b: CanonicalTerm<u32>| CanonicalTerm::Lam(CoreType::Set, Arc::new(b));
    let a = CanonicalTerm::Global(1);
    let b = CanonicalTerm::Global(2);
    let g = CanonicalTerm::Global(3);

    // Outer-quantified `∀y:Set. g = λx:Set. y` is NOT conservative (implies `a = b`!)
    // and must NEVER be pruned even when `g` never appears elsewhere!
    let noncons_def = check_closed(
        &gt,
        &fa_s(eq_f(g.clone(), lam_s(CanonicalTerm::Bound(1)))),
    );
    let prems1 = [SolverPremise {
        name: "noncons",
        fact: &noncons_def,
        source: PremiseSource::Imported,
    }];
    let ctx1 = ProofContext::root(foundation.clone(), gt.clone());
    let goal1 = check_scoped(&ctx1, &eq_s(a.clone(), b.clone()));
    let prob1 = SolverProblem {
        ctx: &ctx1,
        goal: &goal1,
        premises: &prems1,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob1,
        true,
        "outer-quantified `∀y. g = λx. y` must not be pruned and must prove `a = b`",
    );

    // Conflicting premise definitions `g = λx. a` and `g = λx. b` must not be pruned!
    let def_a = check_closed(&gt, &eq_f(g.clone(), lam_s(a.clone())));
    let def_b = check_closed(&gt, &eq_f(g.clone(), lam_s(b.clone())));
    let prems2 = [
        SolverPremise { name: "def_a", fact: &def_a, source: PremiseSource::Imported },
        SolverPremise { name: "def_b", fact: &def_b, source: PremiseSource::Imported },
    ];
    let ctx2 = ProofContext::root(foundation.clone(), gt.clone());
    let goal2 = check_scoped(&ctx2, &eq_s(a.clone(), b.clone()));
    let prob2 = SolverProblem {
        ctx: &ctx2,
        goal: &goal2,
        premises: &prems2,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob2,
        true,
        "conflicting `g = λx. a` and `g = λx. b` must both be kept and prove `a = b`",
    );

    // `Premise(0): g = λx. a`, `Premise(1): a ≠ b`, `Goal: ¬(g = λx. b)`
    // (`enter_refutation_context` turns Goal into `Hyp(0): g = λx. b`!).
    let neq_ab = check_closed(&gt, &not(eq_s(a.clone(), b.clone())));
    let prems3 = [
        SolverPremise { name: "def_a", fact: &def_a, source: PremiseSource::Imported },
        SolverPremise { name: "neq_ab", fact: &neq_ab, source: PremiseSource::Imported },
    ];
    let ctx3 = ProofContext::root(foundation.clone(), gt.clone());
    let goal3 = check_scoped(&ctx3, &not(eq_f(g, lam_s(b.clone()))));
    let prob3 = SolverProblem {
        ctx: &ctx3,
        goal: &goal3,
        premises: &prems3,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob3,
        true,
        "`Hyp(0): g = λx. b` vs `Premise(0): g = λx. a` must prove `¬(g = λx. b)`",
    );

    // Asymmetric antecedent at inner `Forall(Set)` depth 7 (`6 < 7 <= 12`) must NOT set
    // `symm_cong_pair`, so BOTH `(f1, f2)` and `(f2, f1)` orientations remain available and prove!
    let s2s_to_s = CoreType::Arrow(Arc::new(s2s.clone()), Arc::new(CoreType::Set));
    let s2s_gt2 = s2s.clone();
    let s2o_gt2 = s2o.clone();
    let gt2 = GlobalTyping::from_lookup(move |id| match *id {
        1 | 2 => Some(s2s_gt2.clone()), // f1, f2 : Set -> Set
        3 => Some(s2s_to_s.clone()),    // c : (Set -> Set) -> Set
        4 => Some(s2o_gt2.clone()),     // q : Set -> Prop
        5 => Some(CoreType::Set),       // z : Set
        _ => None,
    });
    let app = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(x))
    };
    let imp = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(x), Arc::new(y))
    };
    let fa_f = |body: CanonicalTerm<u32>| CanonicalTerm::Forall(s2s.clone(), Arc::new(body));
    let f1 = CanonicalTerm::Global(1);
    let f2 = CanonicalTerm::Global(2);
    let c_fn = CanonicalTerm::Global(3);
    let q_pred = CanonicalTerm::Global(4);
    let z = CanonicalTerm::Global(5);
    // `∀F G. ∀x₁..x₇:Set. q(F x₁) => c F = c G` (asymmetric in F vs G at depth 7!):
    let mut inner = imp(
        app(q_pred.clone(), app(CanonicalTerm::Bound(8), CanonicalTerm::Bound(6))),
        eq_s(
            app(c_fn.clone(), CanonicalTerm::Bound(8)),
            app(c_fn.clone(), CanonicalTerm::Bound(7)),
        ),
    );
    for _ in 0..7 {
        inner = fa_s(inner);
    }
    let asym_ax = check_closed(&gt2, &fa_f(fa_f(inner)));
    // Only `q(f2 x)` holds (NOT `q(f1 x)`!), while goal asks `c f1 = c f2` (requires `(F:=f2, G:=f1)` + symm!).
    let q_f2 = check_closed(
        &gt2,
        &fa_s(app(q_pred, app(f2.clone(), CanonicalTerm::Bound(0)))),
    );
    let dummy_z = check_closed(&gt2, &eq_s(z.clone(), z));
    let prems4 = [
        SolverPremise { name: "asym_ax", fact: &asym_ax, source: PremiseSource::Imported },
        SolverPremise { name: "q_f2", fact: &q_f2, source: PremiseSource::Imported },
        SolverPremise { name: "dummy_z", fact: &dummy_z, source: PremiseSource::Imported },
    ];
    let ctx4 = ProofContext::root(foundation, gt2);
    let goal4 = check_scoped(&ctx4, &eq_s(app(c_fn.clone(), f1), app(c_fn, f2)));
    let prob4 = SolverProblem {
        ctx: &ctx4,
        goal: &goal4,
        premises: &prems4,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut cfg = SolverConfig::enabled_default();
    cfg.tier2.enabled = true;
    let SolveOutcome::Proved(solved) = solve(&prob4, &cfg) else {
        panic!("depth-7 asymmetric axiom must NOT deduplicate `(f2, f1)` against `(f1, f2)`");
    };
    let imports: Vec<_> = solved
        .used_premises
        .iter()
        .map(|&ix| prems4[ix].fact.clone())
        .collect();
    assert_replays(&ctx4, &imports, &goal4, &solved.proof);
}

#[test]
fn r32_guarded_bicond_polarity_trim_and_linear_dist_replay() {
    let foundation = checked_foundation().expect("foundation");
    let s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let s2s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2o.clone()));
    let s2o_gt = s2o.clone();
    let s2s2o_gt = s2s2o.clone();
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 | 2 => Some(CoreType::Set),     // a, b
        3..=9 => Some(s2o_gt.clone()),    // g1, g2, p_def, q_def, r_pred, p_big, p_neg
        10 => Some(s2s2o_gt.clone()),     // m1 : Set -> Set -> Prop
        11..=120 => Some(s2o_gt.clone()), // c_1..c_110 : Set -> Prop
        200 => Some(s2o_gt.clone()),      // p_huge : Set -> Prop
        _ => None,
    });
    let app = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(x))
    };
    let app2 = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        app(app(f, x), y)
    };
    let not = |x: CanonicalTerm<u32>| CanonicalTerm::Not(Arc::new(x));
    let and = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::And(Arc::new(x), Arc::new(y))
    };
    let or = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Or(Arc::new(x), Arc::new(y))
    };
    let imp = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(x), Arc::new(y))
    };
    let iff = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Prop, Arc::new(x), Arc::new(y))
    };
    let fa_s = |body: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(body));
    let b0 = CanonicalTerm::Bound(0);
    let b1 = CanonicalTerm::Bound(1);
    let a = CanonicalTerm::Global(1);
    let b = CanonicalTerm::Global(2);
    let g1 = CanonicalTerm::Global(3);
    let g2 = CanonicalTerm::Global(4);
    let p_def = CanonicalTerm::Global(5);
    let q_def = CanonicalTerm::Global(6);
    let r_pred = CanonicalTerm::Global(7);
    let p_big = CanonicalTerm::Global(8);
    let p_neg = CanonicalTerm::Global(9);
    let m1 = CanonicalTerm::Global(10);
    let p_huge = CanonicalTerm::Global(200);

    // 1a. Guarded biconditional definition polarity trimming:
    //     ∀A. (¬g1(A) ∧ g2(A)) => (p_def(A) <=> ∀B. m1(B, A) => (c_11(B) ∧ ... ∧ c_20(B)))
    //     `p_def` only occurs positively outside its definition (`p_def(a)`), so the Skolem-heavy
    //     backward direction is trimmed while forward proves `c_11(b) ∧ c_20(b)` and replays 0-TCB.
    let mut rhs_conj = app(CanonicalTerm::Global(11), b0.clone());
    for id in 12..=20 {
        rhs_conj = and(rhs_conj, app(CanonicalTerm::Global(id), b0.clone()));
    }
    let def_guarded = check_closed(
        &gt,
        &fa_s(imp(
            and(not(app(g1.clone(), b0.clone())), app(g2.clone(), b0.clone())),
            iff(
                app(p_def.clone(), b0.clone()),
                fa_s(imp(app2(m1, b0.clone(), b1.clone()), rhs_conj)),
            ),
        )),
    );
    let ng1_a = check_closed(&gt, &not(app(g1.clone(), a.clone())));
    let g2_a = check_closed(&gt, &app(g2.clone(), a.clone()));
    let p_def_a = check_closed(&gt, &app(p_def.clone(), a.clone()));
    let m1_ba = check_closed(&gt, &app2(CanonicalTerm::Global(10), b.clone(), a.clone()));
    let prems1 = [
        SolverPremise { name: "def_guarded", fact: &def_guarded, source: PremiseSource::Imported },
        SolverPremise { name: "ng1_a", fact: &ng1_a, source: PremiseSource::Imported },
        SolverPremise { name: "g2_a", fact: &g2_a, source: PremiseSource::Imported },
        SolverPremise { name: "p_def_a", fact: &p_def_a, source: PremiseSource::Imported },
        SolverPremise { name: "m1_ba", fact: &m1_ba, source: PremiseSource::Imported },
    ];
    let ctx1 = ProofContext::root(foundation.clone(), gt.clone());
    let goal1 = check_scoped(
        &ctx1,
        &and(
            app(CanonicalTerm::Global(11), b.clone()),
            app(CanonicalTerm::Global(20), b),
        ),
    );
    let prob1 = SolverProblem {
        ctx: &ctx1,
        goal: &goal1,
        premises: &prems1,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob1,
        true,
        "guarded biconditional definition polarity trim must prove and replay 0-TCB",
    );

    // 1b. Guarded biconditional keeps BOTH directions when `p_def` occurs in both polarities:
    //     ∀A. g2(A) => (p_def(A) <=> q_def(A)), g2(a), q_def(a), ∀A. p_def(A) => r_pred(A) |- r_pred(a)
    let def_both = check_closed(
        &gt,
        &fa_s(imp(
            app(g2.clone(), b0.clone()),
            iff(app(p_def.clone(), b0.clone()), app(q_def.clone(), b0.clone())),
        )),
    );
    let q_def_a = check_closed(&gt, &app(q_def, a.clone()));
    let p_to_r = check_closed(
        &gt,
        &fa_s(imp(app(p_def, b0.clone()), app(r_pred.clone(), b0.clone()))),
    );
    let prems2 = [
        SolverPremise { name: "def_both", fact: &def_both, source: PremiseSource::Imported },
        SolverPremise { name: "g2_a", fact: &g2_a, source: PremiseSource::Imported },
        SolverPremise { name: "q_def_a", fact: &q_def_a, source: PremiseSource::Imported },
        SolverPremise { name: "p_to_r", fact: &p_to_r, source: PremiseSource::Imported },
    ];
    let ctx2 = ProofContext::root(foundation.clone(), gt.clone());
    let goal2 = check_scoped(&ctx2, &app(r_pred, a.clone()));
    let prob2 = SolverProblem {
        ctx: &ctx2,
        goal: &goal2,
        premises: &prems2,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob2,
        true,
        "guarded biconditional with both polarities must retain both directions",
    );

    // 1c. Positive 36-clause linear spine (`36 > MAX_CLAUSES_PER_FORMULA (32)`, `<= 96`):
    //     ∀A. g2(A) => (p_big(A) <=> (c_11(A) ∧ ... ∧ c_46(A))), g2(a), p_big(a) |- c_46(a)
    let mut big_conj = app(CanonicalTerm::Global(11), b0.clone());
    for id in 12..=46 {
        big_conj = and(big_conj, app(CanonicalTerm::Global(id), b0.clone()));
    }
    let def_big_pos = check_closed(
        &gt,
        &fa_s(imp(
            app(g2.clone(), b0.clone()),
            iff(app(p_big.clone(), b0.clone()), big_conj),
        )),
    );
    let p_big_a = check_closed(&gt, &app(p_big, a.clone()));
    let prems3 = [
        SolverPremise { name: "def_big_pos", fact: &def_big_pos, source: PremiseSource::Imported },
        SolverPremise { name: "g2_a", fact: &g2_a, source: PremiseSource::Imported },
        SolverPremise { name: "p_big_a", fact: &p_big_a, source: PremiseSource::Imported },
    ];
    let ctx3 = ProofContext::root(foundation.clone(), gt.clone());
    let goal3 = check_scoped(&ctx3, &app(CanonicalTerm::Global(46), a.clone()));
    let prob3 = SolverProblem {
        ctx: &ctx3,
        goal: &goal3,
        premises: &prems3,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob3,
        true,
        "36-clause positive linear guarded spine must clausify and replay 0-TCB",
    );

    // 1d. Negative 36-clause linear spine (`linear_n`, `36 > 32`):
    //     ∀A. g2(A) => (p_neg(A) <=> (c_11(A) ∨ ... ∨ c_46(A))), g2(a), c_46(a) |- p_neg(a)
    let mut big_disj = app(CanonicalTerm::Global(11), b0.clone());
    for id in 12..=46 {
        big_disj = or(big_disj, app(CanonicalTerm::Global(id), b0.clone()));
    }
    let def_big_neg = check_closed(
        &gt,
        &fa_s(imp(
            app(g2.clone(), b0.clone()),
            iff(app(p_neg.clone(), b0.clone()), big_disj),
        )),
    );
    let c46_a = check_closed(&gt, &app(CanonicalTerm::Global(46), a.clone()));
    let prems4 = [
        SolverPremise { name: "def_big_neg", fact: &def_big_neg, source: PremiseSource::Imported },
        SolverPremise { name: "g2_a", fact: &g2_a, source: PremiseSource::Imported },
        SolverPremise { name: "c46_a", fact: &c46_a, source: PremiseSource::Imported },
    ];
    let ctx4 = ProofContext::root(foundation.clone(), gt.clone());
    let goal4 = check_scoped(&ctx4, &app(p_neg, a.clone()));
    let prob4 = SolverProblem {
        ctx: &ctx4,
        goal: &goal4,
        premises: &prems4,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob4,
        true,
        "36-clause negative linear guarded spine must clausify and replay 0-TCB",
    );

    // 1e. `> MAX_LINEAR_DISTRIBUTE_CLAUSES (96)` (100 conjuncts) falls back safely to Tseitin:
    //     ∀A. g2(A) => (p_huge(A) <=> (c_11(A) ∧ ... ∧ c_110(A))), g2(a), p_huge(a) |- c_110(a)
    let mut huge_conj = app(CanonicalTerm::Global(11), b0.clone());
    for id in 12..=110 {
        huge_conj = and(huge_conj, app(CanonicalTerm::Global(id), b0.clone()));
    }
    let def_huge = check_closed(
        &gt,
        &fa_s(imp(
            app(g2, b0),
            iff(app(p_huge.clone(), CanonicalTerm::Bound(0)), huge_conj),
        )),
    );
    let p_huge_a = check_closed(&gt, &app(p_huge, a.clone()));
    let prems5 = [
        SolverPremise { name: "def_huge", fact: &def_huge, source: PremiseSource::Imported },
        SolverPremise { name: "g2_a", fact: &g2_a, source: PremiseSource::Imported },
        SolverPremise { name: "p_huge_a", fact: &p_huge_a, source: PremiseSource::Imported },
    ];
    let ctx5 = ProofContext::root(foundation, gt);
    let goal5 = check_scoped(&ctx5, &app(CanonicalTerm::Global(110), a));
    let prob5 = SolverProblem {
        ctx: &ctx5,
        goal: &goal5,
        premises: &prems5,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob5,
        true,
        "100-clause (> 96) guarded spine must safely fall back to Tseitin and replay 0-TCB",
    );
}

#[test]
fn r32_isolated_var_unit_cut_chained_soundness_and_avatar_replay() {
    let foundation = checked_foundation().expect("foundation");
    let s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let s2s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2o.clone()));
    let s2s_gt = s2s.clone();
    let s2o_gt = s2o.clone();
    let s2s2o_gt = s2s2o.clone();
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1..=4 => Some(CoreType::Set),     // a0, sk_ne, c1, c2
        5 => Some(s2s_gt.clone()),        // sk_ex : Set -> Set
        6 => Some(s2s2o_gt.clone()),      // m1 : Set -> Set -> Prop
        7..=10 => Some(s2o_gt.clone()),   // g_s1, target, bad, r_pred
        _ => None,
    });
    let app = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(x))
    };
    let app2 = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        app(app(f, x), y)
    };
    let eq_s = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(x), Arc::new(y))
    };
    let not = |x: CanonicalTerm<u32>| CanonicalTerm::Not(Arc::new(x));
    let or = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Or(Arc::new(x), Arc::new(y))
    };
    let imp = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(x), Arc::new(y))
    };
    let fa_s = |body: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(body));
    let b0 = CanonicalTerm::Bound(0);
    let b1 = CanonicalTerm::Bound(1);
    let b2 = CanonicalTerm::Bound(2);
    let b3 = CanonicalTerm::Bound(3);
    let a0 = CanonicalTerm::Global(1);
    let sk_ne = CanonicalTerm::Global(2);
    let c1 = CanonicalTerm::Global(3);
    let c2 = CanonicalTerm::Global(4);
    let sk_ex = CanonicalTerm::Global(5);
    let m1 = CanonicalTerm::Global(6);
    let g_s1 = CanonicalTerm::Global(7);
    let target = CanonicalTerm::Global(8);
    let bad = CanonicalTerm::Global(9);
    let r_pred = CanonicalTerm::Global(10);

    // 2a. Chained isolated-var unit cut (both non-ground `m1(sk_ex(X), X)` and ground `g_s1(sk_ne)`):
    //     ∀X. m1(sk_ex(X), X), g_s1(sk_ne),
    //     ∀A B C D. m1(B, A) => m1(C, A) => g_s1(D) => target(A)  |-  target(a0)
    let ax_m1 = check_closed(
        &gt,
        &fa_s(app2(m1.clone(), app(sk_ex.clone(), b0.clone()), b0.clone())),
    );
    let ax_gs1 = check_closed(&gt, &app(g_s1.clone(), sk_ne));
    let ax_multi = check_closed(
        &gt,
        &fa_s(fa_s(fa_s(fa_s(imp(
            app2(m1.clone(), b2.clone(), b3.clone()),
            imp(
                app2(m1.clone(), b1.clone(), b3.clone()),
                imp(app(g_s1.clone(), b0.clone()), app(target.clone(), b3.clone())),
            ),
        ))))),
    );
    let prems1 = [
        SolverPremise { name: "ax_m1", fact: &ax_m1, source: PremiseSource::Imported },
        SolverPremise { name: "ax_gs1", fact: &ax_gs1, source: PremiseSource::Imported },
        SolverPremise { name: "ax_multi", fact: &ax_multi, source: PremiseSource::Imported },
    ];
    let ctx1 = ProofContext::root(foundation.clone(), gt.clone());
    let goal1 = check_scoped(&ctx1, &app(target.clone(), a0.clone()));
    let prob1 = SolverProblem {
        ctx: &ctx1,
        goal: &goal1,
        premises: &prems1,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob1,
        true,
        "chained isolated-var unit cut (ground + non-ground) must prove and replay 0-TCB",
    );

    // 2b. Soundness: shared non-isolated variable `B` in `m1(B, A) => (B = a0) => bad(A)` must
    //     NEVER be cut without instantiating `B` in `B = a0`!
    let ax_shared = check_closed(
        &gt,
        &fa_s(fa_s(imp(
            app2(m1, b0.clone(), b1.clone()),
            imp(eq_s(b0.clone(), a0.clone()), app(bad.clone(), b1.clone())),
        ))),
    );
    let ax_neq = check_closed(&gt, &not(eq_s(app(sk_ex, a0.clone()), a0.clone())));
    let prems2 = [
        SolverPremise { name: "ax_m1", fact: &ax_m1, source: PremiseSource::Imported },
        SolverPremise { name: "ax_shared", fact: &ax_shared, source: PremiseSource::Imported },
        SolverPremise { name: "ax_neq", fact: &ax_neq, source: PremiseSource::Imported },
    ];
    let ctx2 = ProofContext::root(foundation.clone(), gt.clone());
    let goal2 = check_scoped(&ctx2, &app(bad, a0.clone()));
    let prob2 = SolverProblem {
        ctx: &ctx2,
        goal: &goal2,
        premises: &prems2,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut cfg = only_engine_config("superposition");
    cfg.tier2.enabled = true;
    assert!(
        !matches!(solve(&prob2, &cfg), SolveOutcome::Proved(_)),
        "isolated_var_unit_cut must NEVER bind variables shared with other literals"
    );

    // 2c. AVATAR branch safety: disjunctive ground witnesses `g_s1(c1) ∨ g_s1(c2)` split across
    //     AVATAR branches, each cutting isolated `Y` in `∀Y Z. g_s1(Y) => r_pred(Z) => target(a0)`.
    let ax_split = check_closed(
        &gt,
        &or(app(g_s1.clone(), c1.clone()), app(g_s1.clone(), c2)),
    );
    let ax_r = check_closed(&gt, &app(r_pred.clone(), c1));
    let ax_branch_rule = check_closed(
        &gt,
        &fa_s(fa_s(imp(
            app(g_s1, b1),
            imp(app(r_pred, b0), app(target.clone(), a0.clone())),
        ))),
    );
    let prems3 = [
        SolverPremise { name: "ax_split", fact: &ax_split, source: PremiseSource::Imported },
        SolverPremise { name: "ax_r", fact: &ax_r, source: PremiseSource::Imported },
        SolverPremise { name: "ax_branch_rule", fact: &ax_branch_rule, source: PremiseSource::Imported },
    ];
    let ctx3 = ProofContext::root(foundation, gt);
    let goal3 = check_scoped(&ctx3, &app(target, a0));
    let prob3 = SolverProblem {
        ctx: &ctx3,
        goal: &goal3,
        premises: &prems3,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob3,
        true,
        "AVATAR branch-scoped isolated-var unit cut must prove and replay 0-TCB",
    );
}

#[test]
fn r32_scan_arrow_usage_partial_app_and_bare_ext_replay() {
    let foundation = checked_foundation().expect("foundation");
    let s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let s2s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2s.clone()));
    let fn2o = CoreType::Arrow(Arc::new(s2s.clone()), Arc::new(CoreType::Prop));
    let s2s_gt = s2s.clone();
    let s2s2s_gt = s2s2s.clone();
    let fn2o_gt = fn2o.clone();
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 | 2 | 3 => Some(CoreType::Set), // a, b, c
        4 | 5 => Some(s2s2s_gt.clone()),  // f, op : Set -> Set -> Set
        6 | 7 => Some(s2s_gt.clone()),    // h1, h2 : Set -> Set
        8 => Some(fn2o_gt.clone()),       // H : (Set -> Set) -> Prop
        _ => None,
    });
    let app = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(x))
    };
    let app2 = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        app(app(f, x), y)
    };
    let eq_s = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(x), Arc::new(y))
    };
    let eq_f1 = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(s2s.clone(), Arc::new(x), Arc::new(y))
    };
    let eq_f2 = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(s2s2s.clone(), Arc::new(x), Arc::new(y))
    };
    let imp = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(x), Arc::new(y))
    };
    let fa_s = |body: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(body));
    let fa_f1 = |body: CanonicalTerm<u32>| CanonicalTerm::Forall(s2s.clone(), Arc::new(body));
    let lam_s = |body: CanonicalTerm<u32>| CanonicalTerm::Lam(CoreType::Set, Arc::new(body));
    let b0 = CanonicalTerm::Bound(0);
    let b1 = CanonicalTerm::Bound(1);
    let a = CanonicalTerm::Global(1);
    let b = CanonicalTerm::Global(2);
    let c = CanonicalTerm::Global(3);
    let f = CanonicalTerm::Global(4);
    let op = CanonicalTerm::Global(5);
    let h1 = CanonicalTerm::Global(6);
    let h2 = CanonicalTerm::Global(7);
    let h_pred = CanonicalTerm::Global(8);

    // 3a. Partial application `f a` of λ-defined `f = λx y. op(x, y)` retains arrow equality via
    //     `non_def_unapplied` while NOT forcing spurious `has_unapplied_and_applied` on pure ZFC!
    let def_f = check_closed(
        &gt,
        &eq_f2(f.clone(), lam_s(lam_s(app2(op.clone(), b1, b0.clone())))),
    );
    let eq_h1 = check_closed(&gt, &eq_f1(h1.clone(), app(f, a.clone())));
    let h1_prop = check_closed(&gt, &app(h_pred.clone(), h1.clone()));
    let h_rule = check_closed(
        &gt,
        &fa_f1(imp(
            app(h_pred.clone(), b0.clone()),
            eq_s(app(b0.clone(), b.clone()), c.clone()),
        )),
    );
    let prems1 = [
        SolverPremise { name: "def_f", fact: &def_f, source: PremiseSource::Imported },
        SolverPremise { name: "eq_h1", fact: &eq_h1, source: PremiseSource::Imported },
        SolverPremise { name: "h1_prop", fact: &h1_prop, source: PremiseSource::Imported },
        SolverPremise { name: "h_rule", fact: &h_rule, source: PremiseSource::Imported },
    ];
    let ctx1 = ProofContext::root(foundation.clone(), gt.clone());
    let goal1 = check_scoped(&ctx1, &eq_s(app2(op, a, b), c));
    let prob1 = SolverProblem {
        ctx: &ctx1,
        goal: &goal1,
        premises: &prems1,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob1,
        true,
        "partial application `f a` of `f = λx y. op x y` must retain arrow eq and replay",
    );

    // 3b. Bare unapplied `H(h1)` + applied `∀x. h1 x = h2 x` STILL sets `has_unapplied_and_applied`
    //     and proves `H(h2)` via PosExt!
    let ax_ext = check_closed(
        &gt,
        &fa_s(eq_s(app(h1, b0.clone()), app(h2.clone(), b0))),
    );
    let prems2 = [
        SolverPremise { name: "h1_prop", fact: &h1_prop, source: PremiseSource::Imported },
        SolverPremise { name: "ax_ext", fact: &ax_ext, source: PremiseSource::Imported },
    ];
    let ctx2 = ProofContext::root(foundation, gt);
    let goal2 = check_scoped(&ctx2, &app(h_pred, h2));
    let prob2 = SolverProblem {
        ctx: &ctx2,
        goal: &goal2,
        premises: &prems2,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob2,
        true,
        "bare `H(h1)` + `∀x. h1 x = h2 x` must still trigger PosExt and prove `H(h2)`",
    );
}

#[test]
fn r32_review_cnf_and_guarded_def_regressions_replay() {
    let foundation = checked_foundation().expect("foundation");
    let s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let s2s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2o.clone()));
    let s2s_gt = s2s.clone();
    let s2o_gt = s2o.clone();
    let s2s2o_gt = s2s2o.clone();
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 | 2 => Some(CoreType::Set),     // a, b
        3..=9 => Some(s2o_gt.clone()),    // g1, g2, p_def, q1, q2, trigger, p_neg_iff
        10 => Some(s2s2o_gt.clone()),     // g_rel : Set -> Set -> Prop
        11..=120 => Some(s2o_gt.clone()), // c_11..c_120 : Set -> Prop
        121 => Some(s2s_gt.clone()),      // f_def : Set -> Set
        _ => None,
    });
    let app = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(x))
    };
    let app2 = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        app(app(f, x), y)
    };
    let eq_s = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(x), Arc::new(y))
    };
    let not = |x: CanonicalTerm<u32>| CanonicalTerm::Not(Arc::new(x));
    let and = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::And(Arc::new(x), Arc::new(y))
    };
    let imp = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(x), Arc::new(y))
    };
    let iff = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Prop, Arc::new(x), Arc::new(y))
    };
    let fa_s = |body: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(body));
    let b0 = CanonicalTerm::Bound(0);
    let b1 = CanonicalTerm::Bound(1);
    let a = CanonicalTerm::Global(1);
    let b = CanonicalTerm::Global(2);
    let g1 = CanonicalTerm::Global(3);
    let g2 = CanonicalTerm::Global(4);
    let p_def = CanonicalTerm::Global(5);
    let q1 = CanonicalTerm::Global(6);
    let q2 = CanonicalTerm::Global(7);
    let trigger = CanonicalTerm::Global(8);
    let p_neg_iff = CanonicalTerm::Global(9);
    let g_rel = CanonicalTerm::Global(10);
    let f_def = CanonicalTerm::Global(121);

    // 70-conjunct guarded linear spine (inside old 65..=96 dead zone from `visits > 128`):
    let mut conj70 = app(CanonicalTerm::Global(11), b0.clone());
    for id in 12..=80 {
        conj70 = and(conj70, app(CanonicalTerm::Global(id), b0.clone()));
    }
    let def70 = check_closed(
        &gt,
        &fa_s(imp(
            app(g1.clone(), b0.clone()),
            iff(app(p_def.clone(), b0.clone()), conj70),
        )),
    );
    let g1_a = check_closed(&gt, &app(g1.clone(), a.clone()));
    let p_def_a = check_closed(&gt, &app(p_def.clone(), a.clone()));
    let prems1 = [
        SolverPremise { name: "def70", fact: &def70, source: PremiseSource::Imported },
        SolverPremise { name: "g1_a", fact: &g1_a, source: PremiseSource::Imported },
        SolverPremise { name: "p_def_a", fact: &p_def_a, source: PremiseSource::Imported },
    ];
    let ctx1 = ProofContext::root(foundation.clone(), gt.clone());
    let goal1 = check_scoped(&ctx1, &app(CanonicalTerm::Global(80), a.clone()));
    let prob1 = SolverProblem {
        ctx: &ctx1,
        goal: &goal1,
        premises: &prems1,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob1,
        true,
        "70-conjunct guarded linear spine must clausify and replay 0-TCB",
    );

    // Negative biconditional against atomic LHS with 40 conjuncts (`33..=96`) AND
    // nested positive `> 96` (100 conjuncts) biconditional must NEVER silently drop!
    let mut conj40 = app(CanonicalTerm::Global(11), a.clone());
    for id in 12..=50 {
        conj40 = and(conj40, app(CanonicalTerm::Global(id), a.clone()));
    }
    let neg_iff40 = check_closed(&gt, &not(iff(app(p_neg_iff.clone(), a.clone()), conj40)));
    let p_neg_true = check_closed(&gt, &app(p_neg_iff.clone(), a.clone()));
    let mut prems2_owned = vec![neg_iff40, p_neg_true];
    for id in 11..=50 {
        prems2_owned.push(check_closed(&gt, &app(CanonicalTerm::Global(id), a.clone())));
    }
    let prems2: Vec<_> = prems2_owned
        .iter()
        .enumerate()
        .map(|(i, fact)| SolverPremise {
            name: if i == 0 { "neg_iff40" } else { "fact" },
            fact,
            source: PremiseSource::Imported,
        })
        .collect();
    let ctx2 = ProofContext::root(foundation.clone(), gt.clone());
    let goal2 = check_scoped(&ctx2, &CanonicalTerm::Falsum);
    let prob2 = SolverProblem {
        ctx: &ctx2,
        goal: &goal2,
        premises: &prems2,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob2,
        true,
        "negative 40-conjunct biconditional against atomic LHS must not drop",
    );

    // Nested positive 100-conjunct (`> 96`) biconditional under a non-peeled disjunction
    // (`(¬trigger(a) ∨ (p_def(a) <=> (c_11(a) ∧ ... ∧ c_110(a))))`) must Tseitin-fallback cleanly!
    let mut conj100 = app(CanonicalTerm::Global(11), a.clone());
    for id in 12..=110 {
        conj100 = and(conj100, app(CanonicalTerm::Global(id), a.clone()));
    }
    let nested_iff100 = check_closed(
        &gt,
        &CanonicalTerm::Or(
            Arc::new(not(app(trigger.clone(), a.clone()))),
            Arc::new(iff(app(p_def.clone(), a.clone()), conj100)),
        ),
    );
    let trig_a = check_closed(&gt, &app(trigger.clone(), a.clone()));
    let prems3 = [
        SolverPremise { name: "nested_iff100", fact: &nested_iff100, source: PremiseSource::Imported },
        SolverPremise { name: "trig_a", fact: &trig_a, source: PremiseSource::Imported },
        SolverPremise { name: "p_def_a", fact: &p_def_a, source: PremiseSource::Imported },
    ];
    let ctx3 = ProofContext::root(foundation.clone(), gt.clone());
    let goal3 = check_scoped(&ctx3, &app(CanonicalTerm::Global(110), a.clone()));
    let prob3 = SolverProblem {
        ctx: &ctx3,
        goal: &goal3,
        premises: &prems3,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob3,
        true,
        "nested >96-conjunct biconditional must Tseitin-fallback and replay 0-TCB",
    );

    // `linear_p` + `try_clausify_mizar_der_def` overflow fallback (>96 after DER extras):
    // Build a 90-clause spine containing a Mizar DER-def conjunct (`∀C. (C = f_def(A)) <=> (∀Y. c_11(Y) ∧ ... ∧ c_22(Y))`)
    // that adds 12 DER-inlined clauses, pushing `clausify_signed` to > 96 -> Tseitin fallback!
    let mut der_phi = app(CanonicalTerm::Global(11), b0.clone());
    for id in 12..=22 {
        der_phi = and(der_phi, app(CanonicalTerm::Global(id), b0.clone()));
    }
    let der_conj = fa_s(iff(
        eq_s(b0.clone(), app(f_def, b1.clone())),
        fa_s(der_phi),
    ));
    let mut overflow_spine = der_conj;
    for id in 23..=110 {
        overflow_spine = and(overflow_spine, app(CanonicalTerm::Global(id), b0.clone()));
    }
    let def_overflow = check_closed(
        &gt,
        &fa_s(imp(
            app(g1.clone(), b0.clone()),
            iff(app(p_def.clone(), b0.clone()), overflow_spine),
        )),
    );
    let prems4 = [
        SolverPremise { name: "def_overflow", fact: &def_overflow, source: PremiseSource::Imported },
        SolverPremise { name: "g1_a", fact: &g1_a, source: PremiseSource::Imported },
        SolverPremise { name: "p_def_a", fact: &p_def_a, source: PremiseSource::Imported },
    ];
    let ctx4 = ProofContext::root(foundation.clone(), gt.clone());
    let goal4 = check_scoped(&ctx4, &app(CanonicalTerm::Global(110), a.clone()));
    let prob4 = SolverProblem {
        ctx: &ctx4,
        goal: &goal4,
        premises: &prems4,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob4,
        true,
        "linear_p + Mizar DER overflow (>96) must fall back to Tseitin and replay",
    );

    // Guarded predicate def with extra outer quantified guard variable `B`:
    // `∀A B. g_rel(A, B) => (p_def(A) <=> q1(A))`, `g_rel(a, b)`, `p_def(a)` |- `q1(a)`
    let def_extra_var = check_closed(
        &gt,
        &fa_s(fa_s(imp(
            app2(g_rel.clone(), b1.clone(), b0.clone()),
            iff(app(p_def.clone(), b1.clone()), app(q1.clone(), b1.clone())),
        ))),
    );
    let g_rel_ab = check_closed(&gt, &app2(g_rel, a.clone(), b));
    let prems5 = [
        SolverPremise { name: "def_extra_var", fact: &def_extra_var, source: PremiseSource::Imported },
        SolverPremise { name: "g_rel_ab", fact: &g_rel_ab, source: PremiseSource::Imported },
        SolverPremise { name: "p_def_a", fact: &p_def_a, source: PremiseSource::Imported },
    ];
    let ctx5 = ProofContext::root(foundation.clone(), gt.clone());
    let goal5 = check_scoped(&ctx5, &app(q1.clone(), a.clone()));
    let prob5 = SolverProblem {
        ctx: &ctx5,
        goal: &goal5,
        premises: &prems5,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob5,
        true,
        "guarded def with extra guard var B must trim safely and replay 0-TCB",
    );

    // Duplicate conflicting guarded definitions must NOT trim either direction!
    // `∀A. g1(A) => (p_def(A) <=> q1(A))`, `∀A. g2(A) => (p_def(A) <=> q2(A))`,
    // `g1(a)`, `g2(a)`, `q1(a)` |- `q2(a)` (even though `p_def` occurs nowhere outside the two defs!)
    let def_dup1 = check_closed(
        &gt,
        &fa_s(imp(
            app(g1, b0.clone()),
            iff(app(p_def.clone(), b0.clone()), app(q1.clone(), b0.clone())),
        )),
    );
    let def_dup2 = check_closed(
        &gt,
        &fa_s(imp(
            app(g2.clone(), b0.clone()),
            iff(app(p_def, b0.clone()), app(q2.clone(), b0)),
        )),
    );
    let g2_a = check_closed(&gt, &app(g2, a.clone()));
    let q1_a = check_closed(&gt, &app(q1, a.clone()));
    let prems6 = [
        SolverPremise { name: "def_dup1", fact: &def_dup1, source: PremiseSource::Imported },
        SolverPremise { name: "def_dup2", fact: &def_dup2, source: PremiseSource::Imported },
        SolverPremise { name: "g1_a", fact: &g1_a, source: PremiseSource::Imported },
        SolverPremise { name: "g2_a", fact: &g2_a, source: PremiseSource::Imported },
        SolverPremise { name: "q1_a", fact: &q1_a, source: PremiseSource::Imported },
    ];
    let ctx6 = ProofContext::root(foundation, gt);
    let goal6 = check_scoped(&ctx6, &app(q2, a));
    let prob6 = SolverProblem {
        ctx: &ctx6,
        goal: &goal6,
        premises: &prems6,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob6,
        true,
        "duplicate conflicting guarded defs must keep both directions and prove q2(a)",
    );
}

#[test]
fn superposition_r33_constructor_exhaustion_nat_pair_and_late_guard_replay() {
    let foundation = checked_foundation().expect("foundation");
    let s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let s2s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2s.clone()));
    let s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let s2s_gt = s2s.clone();
    let s2o_gt = s2o.clone();
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1..=5 => Some(CoreType::Set),   // O, a, k, w, ok
        10..=15 => Some(s2s_gt.clone()), // S, f, fst, snd, h
        16 => Some(s2s2s.clone()),       // pair
        20..=24 => Some(s2o_gt.clone()), // g, p, gp, ga, gb
        _ => None,
    });
    let app = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(x))
    };
    let app2 = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        app(app(f, x), y)
    };
    let eq_s = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(x), Arc::new(y))
    };
    let and = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::And(Arc::new(x), Arc::new(y))
    };
    let or = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Or(Arc::new(x), Arc::new(y))
    };
    let imp = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(x), Arc::new(y))
    };
    let fa_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let ex_s = |b: CanonicalTerm<u32>| CanonicalTerm::Exists(CoreType::Set, Arc::new(b));
    let b0 = CanonicalTerm::Bound(0);
    let b1 = CanonicalTerm::Bound(1);
    let b2 = CanonicalTerm::Bound(2);

    let zero = CanonicalTerm::Global(1);
    let a = CanonicalTerm::Global(2);
    let k = CanonicalTerm::Global(3);
    let w = CanonicalTerm::Global(4);
    let ok = CanonicalTerm::Global(5);
    let succ = CanonicalTerm::Global(10);
    let f = CanonicalTerm::Global(11);
    let fst = CanonicalTerm::Global(12);
    let snd = CanonicalTerm::Global(13);
    let h = CanonicalTerm::Global(14);
    let pair = CanonicalTerm::Global(16);
    let g = CanonicalTerm::Global(20);
    let p = CanonicalTerm::Global(21);
    let gp = CanonicalTerm::Global(22);
    let ga = CanonicalTerm::Global(23);
    let gb = CanonicalTerm::Global(24);

    // 1. Guarded `nat` exhaustion with late-arriving sort guard `g(k)` (derived from `p(k)`).
    let ax_nat_exh = check_closed(
        &gt,
        &fa_s(imp(
            app(g.clone(), b0.clone()),
            or(
                eq_s(b0.clone(), zero.clone()),
                ex_s(and(
                    app(g.clone(), b0.clone()),
                    eq_s(b1.clone(), app(succ.clone(), b0.clone())),
                )),
            ),
        )),
    );
    let ax_f0 = check_closed(&gt, &eq_s(app(f.clone(), zero), a.clone()));
    let ax_fs = check_closed(
        &gt,
        &fa_s(imp(
            app(g.clone(), b0.clone()),
            eq_s(app(f.clone(), app(succ, b0.clone())), a.clone()),
        )),
    );
    let ax_p_to_g = check_closed(
        &gt,
        &fa_s(imp(app(p.clone(), b0.clone()), app(g, b0.clone()))),
    );
    let ax_pk = check_closed(&gt, &app(p, k.clone()));
    let prems1 = [
        SolverPremise { name: "nat_exh", fact: &ax_nat_exh, source: PremiseSource::Imported },
        SolverPremise { name: "f0", fact: &ax_f0, source: PremiseSource::Imported },
        SolverPremise { name: "fs", fact: &ax_fs, source: PremiseSource::Imported },
        SolverPremise { name: "p_to_g", fact: &ax_p_to_g, source: PremiseSource::Imported },
        SolverPremise { name: "pk", fact: &ax_pk, source: PremiseSource::Imported },
    ];
    let ctx1 = ProofContext::root(foundation.clone(), gt.clone());
    let goal1 = check_scoped(&ctx1, &eq_s(app(f, k), a));
    let prob1 = SolverProblem {
        ctx: &ctx1,
        goal: &goal1,
        premises: &prems1,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob1,
        true,
        "R33A: guarded nat exhaustion with late-arriving sort guard must prove and replay 0-TCB",
    );

    // 2. 1-constructor `pair` product exhaustion (`∀z. gp(z) => ∃x y. ga(x) ∧ gb(y) ∧ z = pair(x, y)`).
    let ax_pair_exh = check_closed(
        &gt,
        &fa_s(imp(
            app(gp.clone(), b0.clone()),
            ex_s(ex_s(and(
                app(ga.clone(), b1.clone()),
                and(
                    app(gb.clone(), b0.clone()),
                    eq_s(b2.clone(), app2(pair.clone(), b1.clone(), b0.clone())),
                ),
            ))),
        )),
    );
    let ax_fst = check_closed(
        &gt,
        &fa_s(fa_s(eq_s(
            app(fst.clone(), app2(pair.clone(), b1.clone(), b0.clone())),
            b1.clone(),
        ))),
    );
    let ax_snd = check_closed(
        &gt,
        &fa_s(fa_s(eq_s(
            app(snd.clone(), app2(pair.clone(), b1.clone(), b0.clone())),
            b0.clone(),
        ))),
    );
    let ax_h_pair = check_closed(
        &gt,
        &fa_s(fa_s(imp(
            app(ga, b1.clone()),
            imp(
                app(gb, b0.clone()),
                eq_s(app(h.clone(), app2(pair, b1, b0)), ok.clone()),
            ),
        ))),
    );
    let ax_gpw = check_closed(&gt, &app(gp, w.clone()));
    let prems2 = [
        SolverPremise { name: "pair_exh", fact: &ax_pair_exh, source: PremiseSource::Imported },
        SolverPremise { name: "fst", fact: &ax_fst, source: PremiseSource::Imported },
        SolverPremise { name: "snd", fact: &ax_snd, source: PremiseSource::Imported },
        SolverPremise { name: "h_pair", fact: &ax_h_pair, source: PremiseSource::Imported },
        SolverPremise { name: "gpw", fact: &ax_gpw, source: PremiseSource::Imported },
    ];
    let ctx2 = ProofContext::root(foundation, gt);
    let goal2 = check_scoped(&ctx2, &eq_s(app(h, w), ok));
    let prob2 = SolverProblem {
        ctx: &ctx2,
        goal: &goal2,
        premises: &prems2,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob2,
        true,
        "R33A: 1-constructor product exhaustion (`pair`) must prove and replay 0-TCB",
    );
}

#[test]
fn ho_reduce_and_superposition_r33_param_strong_and_post_demod_induction_replay() {
    let foundation = checked_foundation().expect("foundation");
    let s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let s2s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2s.clone()));
    let s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let s2s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2o.clone()));
    let rel_to_s2o = CoreType::Arrow(Arc::new(s2s2o.clone()), Arc::new(s2o.clone()));
    let wf_ty = CoreType::Arrow(Arc::new(s2s2o.clone()), Arc::new(CoreType::Prop));
    let s2s_gt = s2s.clone();
    let s2s2s_gt = s2s2s.clone();
    let s2o_gt = s2o.clone();
    let s2s2o_gt = s2s2o.clone();
    let rel_to_s2o_gt = rel_to_s2o.clone();
    let wf_ty_gt = wf_ty.clone();
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1 | 2 => Some(CoreType::Set),       // nil/O, n0
        10 => Some(s2s_gt.clone()),         // S
        11 | 12 => Some(s2s2s_gt.clone()),  // cons, add
        20 | 21 => Some(s2o_gt.clone()),    // ok, dummy_p
        22 => Some(s2s2o_gt.clone()),       // lt : Set -> Set -> Prop
        23 | 24 => Some(rel_to_s2o_gt.clone()), // Sorted, good : (Set->Set->Prop) -> Set -> Prop
        25 => Some(wf_ty_gt.clone()),       // WF : (Set->Set->Prop) -> Prop
        _ => None,
    });
    let app = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(x))
    };
    let app2 = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        app(app(f, x), y)
    };
    let eq_s = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(x), Arc::new(y))
    };
    let imp = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(x), Arc::new(y))
    };
    let fa_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let fa_p = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(s2o.clone(), Arc::new(b));
    let fa_r = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(s2s2o.clone(), Arc::new(b));
    let b0 = CanonicalTerm::Bound(0);
    let b1 = CanonicalTerm::Bound(1);
    let b2 = CanonicalTerm::Bound(2);
    let b3 = CanonicalTerm::Bound(3);

    let nil = CanonicalTerm::Global(1);
    let succ = CanonicalTerm::Global(10);
    let cons = CanonicalTerm::Global(11);
    let add = CanonicalTerm::Global(12);
    let ok = CanonicalTerm::Global(20);
    let dummy_p = CanonicalTerm::Global(21);
    let lt = CanonicalTerm::Global(22);
    let sorted = CanonicalTerm::Global(23);
    let good = CanonicalTerm::Global(24);
    let wf = CanonicalTerm::Global(25);

    // 1. Parameterized inductive-predicate schema (`Sorted_ind`: leading `∀R:(Set->Set->Prop)`):
    let ax_sorted_ind = check_closed(
        &gt,
        &fa_r(fa_p(imp(
            app(b0.clone(), nil.clone()),
            imp(
                fa_s(fa_s(imp(
                    app2(sorted.clone(), b3.clone(), b0.clone()),
                    imp(
                        app(b2.clone(), b0.clone()),
                        app(b2.clone(), app2(cons.clone(), b1.clone(), b0.clone())),
                    ),
                ))),
                fa_s(imp(
                    app2(sorted.clone(), b2.clone(), b0.clone()),
                    app(b1.clone(), b0.clone()),
                )),
            ),
        ))),
    );
    let ax_good_nil = check_closed(&gt, &fa_r(app2(good.clone(), b0.clone(), nil.clone())));
    let ax_good_cons = check_closed(
        &gt,
        &fa_r(fa_s(fa_s(imp(
            app2(good.clone(), b2.clone(), b0.clone()),
            app2(good.clone(), b2.clone(), app2(cons, b1.clone(), b0.clone())),
        )))),
    );
    let prems1 = [
        SolverPremise { name: "sorted_ind", fact: &ax_sorted_ind, source: PremiseSource::Imported },
        SolverPremise { name: "good_nil", fact: &ax_good_nil, source: PremiseSource::Imported },
        SolverPremise { name: "good_cons", fact: &ax_good_cons, source: PremiseSource::Imported },
    ];
    let ctx1 = ProofContext::root(foundation.clone(), gt.clone());
    let goal1 = check_scoped(
        &ctx1,
        &fa_r(fa_s(imp(
            app2(sorted, b1.clone(), b0.clone()),
            app2(good, b1.clone(), b0.clone()),
        ))),
    );
    let prob1 = SolverProblem {
        ctx: &ctx1,
        goal: &goal1,
        premises: &prems1,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut b_t2 = crate::engines::BudgetTracker::new_tier2(SolverBudget {
        max_work: 32_768,
        max_clauses: 4_096,
        max_proof_nodes: 16_384,
    });
    let mut rec1 = ProofReconstructor::new(&ctx1, &prems1, 0, 16_384);
    let crate::engines::EngineResult::Proved { proof: pf1, .. } =
        crate::engines::ho_reduce::run(&prob1, &mut b_t2, &mut rec1)
    else {
        panic!("R33B: parameterized Sorted_ind schema must prove via ho_reduce");
    };
    let imp1: Vec<_> = rec1
        .into_used_premises()
        .iter()
        .map(|&ix| prems1[ix].fact.clone())
        .collect();
    assert_replays(&ctx1, &imp1, &goal1, &pf1);

    // 2. Strong/well-founded single-obligation induction (`∀R. WF(R) => ∀P. (∀x. (∀y. R y x => P y) => P x) => ∀x. P x`):
    let ax_wf_ind = check_closed(
        &gt,
        &fa_r(imp(
            app(wf.clone(), b0.clone()),
            fa_p(imp(
                fa_s(imp(
                    fa_s(imp(
                        app2(b3.clone(), b0.clone(), b1.clone()),
                        app(b2.clone(), b0.clone()),
                    )),
                    app(b1.clone(), b0.clone()),
                )),
                fa_s(app(b1.clone(), b0.clone())),
            )),
        )),
    );
    let ax_wf_lt = check_closed(&gt, &app(wf, lt.clone()));
    let ax_ok_wf = check_closed(
        &gt,
        &fa_s(imp(
            fa_s(imp(
                app2(lt, b0.clone(), b1.clone()),
                app(ok.clone(), b0.clone()),
            )),
            app(ok.clone(), b0.clone()),
        )),
    );
    let prems2 = [
        SolverPremise { name: "wf_ind", fact: &ax_wf_ind, source: PremiseSource::Imported },
        SolverPremise { name: "wf_lt", fact: &ax_wf_lt, source: PremiseSource::Imported },
        SolverPremise { name: "ok_wf", fact: &ax_ok_wf, source: PremiseSource::Imported },
    ];
    let ctx2 = ProofContext::root(foundation.clone(), gt.clone());
    let goal2 = check_scoped(&ctx2, &fa_s(app(ok, b0.clone())));
    let prob2 = SolverProblem {
        ctx: &ctx2,
        goal: &goal2,
        premises: &prems2,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut b_wf = crate::engines::BudgetTracker::new_tier2(SolverBudget {
        max_work: 32_768,
        max_clauses: 4_096,
        max_proof_nodes: 16_384,
    });
    let mut rec2 = ProofReconstructor::new(&ctx2, &prems2, 0, 16_384);
    let crate::engines::EngineResult::Proved { proof: pf2, .. } =
        crate::engines::ho_reduce::run(&prob2, &mut b_wf, &mut rec2)
    else {
        panic!("R33B: strong well-founded induction schema must prove via ho_reduce");
    };
    let imp2: Vec<_> = rec2
        .into_used_premises()
        .iter()
        .map(|&ix| prems2[ix].fact.clone())
        .collect();
    assert_replays(&ctx2, &imp2, &goal2, &pf2);

    // 3. Tier-3 `superposition` post-demodulation structural induction injection (including
    //    FO-premise subset remapping with an unrelated HO premise at index 0!):
    let ax_ho_noise = check_closed(&gt, &fa_p(imp(app(b0.clone(), nil.clone()), app(b0.clone(), nil.clone()))));
    let ax_nat_ind = check_closed(
        &gt,
        &fa_p(imp(
            app(b0.clone(), nil.clone()),
            imp(
                fa_s(imp(
                    app(b1.clone(), b0.clone()),
                    app(b1.clone(), app(succ.clone(), b0.clone())),
                )),
                fa_s(app(b1.clone(), b0.clone())),
            ),
        )),
    );
    let ax_add0 = check_closed(&gt, &fa_s(eq_s(app2(add.clone(), nil.clone(), b0.clone()), b0.clone())));
    let ax_adds = check_closed(
        &gt,
        &fa_s(fa_s(eq_s(
            app2(add.clone(), app(succ.clone(), b1.clone()), b0.clone()),
            app(succ, app2(add.clone(), b1.clone(), b0.clone())),
        ))),
    );
    let ax_dummy = check_closed(&gt, &app(dummy_p, nil.clone()));
    let prems3 = [
        SolverPremise { name: "ho_noise", fact: &ax_ho_noise, source: PremiseSource::Imported },
        SolverPremise { name: "nat_ind", fact: &ax_nat_ind, source: PremiseSource::Imported },
        SolverPremise { name: "add0", fact: &ax_add0, source: PremiseSource::Imported },
        SolverPremise { name: "adds", fact: &ax_adds, source: PremiseSource::Imported },
        SolverPremise { name: "dummy", fact: &ax_dummy, source: PremiseSource::Imported },
    ];
    let ctx3 = ProofContext::root(foundation, gt);
    let goal3 = check_scoped(&ctx3, &fa_s(eq_s(app2(add, b0.clone(), nil), b0)));
    let prob3 = SolverProblem {
        ctx: &ctx3,
        goal: &goal3,
        premises: &prems3,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut b_t3 = crate::engines::BudgetTracker::new_tier3(SolverBudget {
        max_work: 32_768,
        max_clauses: 4_096,
        max_proof_nodes: 32_768,
    });
    let mut rec3 = ProofReconstructor::new(&ctx3, &prems3, 0, 32_768);
    let crate::engines::EngineResult::Proved {
        proof: pf3,
        work_used: work_t3,
        ..
    } = crate::engines::superposition::run(&prob3, &mut b_t3, &mut rec3)
    else {
        panic!("R33B: Tier-3 superposition post-demodulation induction must prove `add(n, O) = n`");
    };
    assert_eq!(
        work_t3 + b_t3.remaining_work(),
        32_768,
        "R33B: superposition post-demodulation induction must conserve work accounting exactly"
    );
    let imp3: Vec<_> = rec3
        .into_used_premises()
        .iter()
        .map(|&ix| prems3[ix].fact.clone())
        .collect();
    assert_replays(&ctx3, &imp3, &goal3, &pf3);
}

#[test]
fn ho_reduce_r33_ambient_abs_partial_ho_and_inline_hoder_replay() {
    // Models the Metamath `cdlemk11tb` pattern:
    // - A 6-HO-binder theorem `∀P1 P2 P3 P4 P5 P6 : Set -> Set.` where `P1..P4, P6` are matched
    //   via local hypotheses + ambient-`Set`-abstracted stripped goal, while `P5` is ONLY
    //   definitionally constrained by an inner HO-DER antecedent `∀x. P5(x) = comb(P1(x), P2(x))`!
    // - Also verifies that an axiom with an un-eliminable extra HO binder does NOT reject or loop.
    let foundation = checked_foundation().expect("foundation");
    let s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let s2s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2s.clone()));
    let s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let s2s_gt = s2s.clone();
    let s2s2s_gt = s2s2s.clone();
    let s2o_gt = s2o.clone();
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1..=5 => Some(s2s_gt.clone()),   // f1..f5 : Set -> Set
        6 => Some(s2s2s_gt.clone()),     // comb : Set -> Set -> Set
        10..=16 => Some(s2o_gt.clone()), // tag1..tag6, res : Set -> Prop
        _ => None,
    });
    let app = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(x))
    };
    let app2 = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        app(app(f, x), y)
    };
    let eq_s = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(x), Arc::new(y))
    };
    let imp = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(x), Arc::new(y))
    };
    let fa_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let fa_f = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(s2s.clone(), Arc::new(b));
    let b0 = CanonicalTerm::Bound(0);
    let b1 = CanonicalTerm::Bound(1);
    let b2 = CanonicalTerm::Bound(2);
    let b3 = CanonicalTerm::Bound(3);
    let b4 = CanonicalTerm::Bound(4);
    let b5 = CanonicalTerm::Bound(5);
    let b6 = CanonicalTerm::Bound(6);

    let f1 = CanonicalTerm::Global(1);
    let f2 = CanonicalTerm::Global(2);
    let f3 = CanonicalTerm::Global(3);
    let f4 = CanonicalTerm::Global(4);
    let f5 = CanonicalTerm::Global(5);
    let comb = CanonicalTerm::Global(6);
    let tag1 = CanonicalTerm::Global(10);
    let tag2 = CanonicalTerm::Global(11);
    let tag3 = CanonicalTerm::Global(12);
    let tag4 = CanonicalTerm::Global(13);
    let tag6 = CanonicalTerm::Global(15);
    let res = CanonicalTerm::Global(16);

    // 6-HO-binder theorem (b6=P1, b5=P2, b4=P3, b3=P4, b2=P5(HO-DER!), b1=P6, b0=x):
    let ax_mm6 = check_closed(
        &gt,
        &fa_f(fa_f(fa_f(fa_f(fa_f(fa_f(imp(
            fa_s(app(tag1.clone(), app(b6.clone(), b0.clone()))),
            imp(
                fa_s(app(tag2.clone(), app(b5.clone(), b0.clone()))),
                imp(
                    fa_s(app(tag3.clone(), app(b4.clone(), b0.clone()))),
                    imp(
                        fa_s(app(tag4.clone(), app(b3.clone(), b0.clone()))),
                        imp(
                            fa_s(eq_s(
                                app(b2.clone(), b0.clone()),
                                app2(comb.clone(), app(b6.clone(), b0.clone()), app(b5.clone(), b0.clone())),
                            )),
                            imp(
                                fa_s(app(tag6.clone(), app(b1.clone(), b0.clone()))),
                                fa_s(imp(
                                    app(res.clone(), app(b1.clone(), b0.clone())),
                                    app(res.clone(), app(b2.clone(), b0.clone())),
                                )),
                            ),
                        ),
                    ),
                ),
            ),
        ))))))),
    );
    // Un-eliminable 6-HO-binder distractor where P5 has NO HO-DER equality antecedent:
    let ax_unelim = check_closed(
        &gt,
        &fa_f(fa_f(fa_f(fa_f(fa_f(fa_f(imp(
            fa_s(app(tag1.clone(), app(b6.clone(), b0.clone()))),
            imp(
                fa_s(app(tag2.clone(), app(b5.clone(), b0.clone()))),
                imp(
                    fa_s(app(tag3.clone(), app(b4.clone(), b0.clone()))),
                    imp(
                        fa_s(app(tag4.clone(), app(b3.clone(), b0.clone()))),
                        imp(
                            fa_s(app(tag6.clone(), app(b1.clone(), b0.clone()))),
                            fa_s(app(tag1.clone(), app(b2.clone(), b0.clone()))),
                        ),
                    ),
                ),
            ),
        ))))))),
    );

    let prems = [
        SolverPremise { name: "unelim", fact: &ax_unelim, source: PremiseSource::Imported },
        SolverPremise { name: "mm6", fact: &ax_mm6, source: PremiseSource::Imported },
    ];
    let ctx = ProofContext::root(foundation, gt);
    // Goal has stripped ambient `x:Set` in `res(comb(f1(x), f2(x)))` while hypotheses are quantified!
    let goal = check_scoped(
        &ctx,
        &fa_s(imp(
            fa_s(app(tag1, app(f1.clone(), b0.clone()))),
            imp(
                fa_s(app(tag2, app(f2.clone(), b0.clone()))),
                imp(
                    fa_s(app(tag3, app(f3, b0.clone()))),
                    imp(
                        fa_s(app(tag4, app(f4, b0.clone()))),
                        imp(
                            fa_s(app(tag6, app(f5.clone(), b0.clone()))),
                            imp(
                                app(res.clone(), app(f5, b0.clone())),
                                app(res, app2(comb, app(f1, b0.clone()), app(f2, b0))),
                            ),
                        ),
                    ),
                ),
            ),
        )),
    );
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut b_mm = crate::engines::BudgetTracker::new_tier2(SolverBudget {
        max_work: 32_768,
        max_clauses: 4_096,
        max_proof_nodes: 16_384,
    });
    let mut rec = ProofReconstructor::new(&ctx, &prems, 0, 16_384);
    let crate::engines::EngineResult::Proved { proof, .. } =
        crate::engines::ho_reduce::run(&prob, &mut b_mm, &mut rec)
    else {
        panic!("R33C: high-arity ambient-abs partial HO + inline HO-DER must prove cleanly");
    };
    let imports: Vec<_> = rec
        .into_used_premises()
        .iter()
        .map(|&ix| prems[ix].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &proof);
}

#[test]
fn superposition_r34_dynamic_alias_def_aware_sine_and_ground_denial_replay() {
    // Models the `SET170`-style pure-CNF scenario:
    // - Pure CNF (`goal = Falsum`, `>= 36` clauses) mixing non-ground all-negative axioms
    //   (`∀X. ~mem(X, empty)`) with ground denial (`~eq(inter(a, b), inter(b, a))`).
    // - An opaque witness function `sk(X, Y)` from extensionality (`mem(sk(X,Y), X) | mem(sk(X,Y), Y) | X = Y`)
    //   aliased dynamically via `StepOrigin::DynamicAlias` while Definition-Aware SInE preserves
    //   the defining clause of `inter(X, Y)` amidst >32 background noise clauses.
    let foundation = checked_foundation().expect("foundation");
    let s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let s2s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2s.clone()));
    let s2s2o = CoreType::Arrow(
        Arc::new(CoreType::Set),
        Arc::new(CoreType::Arrow(
            Arc::new(CoreType::Set),
            Arc::new(CoreType::Prop),
        )),
    );
    let s2s2s_gt = s2s2s.clone();
    let s2s2o_gt = s2s2o.clone();
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1..=5 => Some(CoreType::Set),       // a, b, empty, aux_c1, aux_c2
        10..=14 => Some(s2s2s_gt.clone()),  // inter, sk, union_n, diff_n, op_n
        20..=60 => Some(s2s2o_gt.clone()),  // mem (20), noise_21..60
        _ => None,
    });
    let app = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(x))
    };
    let app2 = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        app(app(f, x), y)
    };
    let eq_s = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(x), Arc::new(y))
    };
    let not = |x: CanonicalTerm<u32>| CanonicalTerm::Not(Arc::new(x));
    let or = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Or(Arc::new(x), Arc::new(y))
    };
    let fa_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let b0 = CanonicalTerm::Bound(0);
    let b1 = CanonicalTerm::Bound(1);
    let b2 = CanonicalTerm::Bound(2);

    let a = CanonicalTerm::Global(1);
    let b = CanonicalTerm::Global(2);
    let empty = CanonicalTerm::Global(3);
    let inter = CanonicalTerm::Global(10);
    let sk = CanonicalTerm::Global(11);
    let mem = CanonicalTerm::Global(20);

    let mut owned = vec![
        // Extensionality with opaque witness `sk(X, Y)`:
        check_closed(
            &gt,
            &fa_s(fa_s(or(
                app2(mem.clone(), app2(sk.clone(), b1.clone(), b0.clone()), b1.clone()),
                or(
                    app2(mem.clone(), app2(sk.clone(), b1.clone(), b0.clone()), b0.clone()),
                    eq_s(b1.clone(), b0.clone()),
                ),
            ))),
        ),
        check_closed(
            &gt,
            &fa_s(fa_s(or(
                not(app2(mem.clone(), app2(sk.clone(), b1.clone(), b0.clone()), b1.clone())),
                or(
                    not(app2(mem.clone(), app2(sk.clone(), b1.clone(), b0.clone()), b0.clone())),
                    eq_s(b1.clone(), b0.clone()),
                ),
            ))),
        ),
        // Definition of `inter(X, Y)`:
        check_closed(
            &gt,
            &fa_s(fa_s(fa_s(or(
                not(app2(mem.clone(), b0.clone(), app2(inter.clone(), b2.clone(), b1.clone()))),
                app2(mem.clone(), b0.clone(), b2.clone()),
            )))),
        ),
        check_closed(
            &gt,
            &fa_s(fa_s(fa_s(or(
                not(app2(mem.clone(), b0.clone(), app2(inter.clone(), b2.clone(), b1.clone()))),
                app2(mem.clone(), b0.clone(), b1.clone()),
            )))),
        ),
        check_closed(
            &gt,
            &fa_s(fa_s(fa_s(or(
                not(app2(mem.clone(), b0.clone(), b2.clone())),
                or(
                    not(app2(mem.clone(), b0.clone(), b1.clone())),
                    app2(mem.clone(), b0.clone(), app2(inter.clone(), b2.clone(), b1.clone())),
                ),
            )))),
        ),
        // Non-ground all-negative axiom (must NOT steal conjecture status from ground denial):
        check_closed(&gt, &fa_s(not(app2(mem.clone(), b0.clone(), empty.clone())))),
        // Ground denial conjecture: `inter(a, b) != inter(b, a)`:
        check_closed(
            &gt,
            &not(eq_s(
                app2(inter.clone(), a.clone(), b.clone()),
                app2(inter, b.clone(), a.clone()),
            )),
        ),
    ];
    // Add 32 irrelevant background clauses (`>= 32` total) so pure-CNF ground-denial & SInE run.
    for k in 21..=52u32 {
        let np = CanonicalTerm::Global(k);
        owned.push(check_closed(&gt, &fa_s(fa_s(app2(np, b1.clone(), b0.clone())))));
    }
    let prems: Vec<_> = owned
        .iter()
        .map(|fact| SolverPremise {
            name: "ax",
            fact,
            source: PremiseSource::Imported,
        })
        .collect();
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(&ctx, &CanonicalTerm::Falsum);
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob,
        true,
        "DynamicAlias + Definition-Aware SInE + ground-denial CNF must prove and replay 0-TCB",
    );
}

#[test]
fn superposition_r34_guard_closure_partial_spec_and_param_direct_ac_replay() {
    let foundation = checked_foundation().expect("foundation");
    let s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let s2s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2s.clone()));
    let s3s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2s2s.clone()));
    let s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let s2s2o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2o.clone()));
    let s2o_gt = s2o.clone();
    let s2s2o_gt = s2s2o.clone();
    let s3s_gt = s3s.clone();
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1..=5 => Some(CoreType::Set),     // s, a, b, c, d
        10 => Some(s3s_gt.clone()),       // op : Set -> Set -> Set -> Set
        20..=30 => Some(s2o_gt.clone()),  // g0..g7, target, struct_ok
        40 => Some(s2s2o_gt.clone()),     // elem : Set -> Set -> Prop
        _ => None,
    });
    let app = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(x))
    };
    let app2 = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        app(app(f, x), y)
    };
    let app3 = |f: CanonicalTerm<u32>,
                x: CanonicalTerm<u32>,
                y: CanonicalTerm<u32>,
                z: CanonicalTerm<u32>| app(app2(f, x, y), z);
    let eq_s = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(x), Arc::new(y))
    };
    let imp = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(x), Arc::new(y))
    };
    let fa_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let b0 = CanonicalTerm::Bound(0);
    let b1 = CanonicalTerm::Bound(1);
    let b2 = CanonicalTerm::Bound(2);
    let b3 = CanonicalTerm::Bound(3);

    let s = CanonicalTerm::Global(1);
    let a = CanonicalTerm::Global(2);
    let b = CanonicalTerm::Global(3);
    let c = CanonicalTerm::Global(4);
    let op = CanonicalTerm::Global(10);
    let struct_ok = CanonicalTerm::Global(29);
    let elem = CanonicalTerm::Global(40);

    // 1. 6-hop unary guard chain (`g0 => g1 => ... => g6`) + `ParamDirect` guarded AC (`op(S, X, Y)`):
    let mut owned = vec![
        check_closed(&gt, &app(CanonicalTerm::Global(20), s.clone())), // g0(s)
    ];
    for k in 20..26u32 {
        owned.push(check_closed(
            &gt,
            &fa_s(imp(
                app(CanonicalTerm::Global(k), b0.clone()),
                app(CanonicalTerm::Global(k + 1), b0.clone()),
            )),
        ));
    }
    let g6 = CanonicalTerm::Global(26);
    owned.push(check_closed(
        &gt,
        &fa_s(imp(app(g6.clone(), b0.clone()), app(struct_ok.clone(), b0.clone()))),
    ));
    // Element memberships:
    for x in [&a, &b, &c] {
        owned.push(check_closed(&gt, &app2(elem.clone(), s.clone(), x.clone())));
    }
    // Closure of `op(S, X, Y)`:
    owned.push(check_closed(
        &gt,
        &fa_s(fa_s(fa_s(imp(
            app(struct_ok.clone(), b2.clone()),
            imp(
                app2(elem.clone(), b2.clone(), b1.clone()),
                imp(
                    app2(elem.clone(), b2.clone(), b0.clone()),
                    app2(elem.clone(), b2.clone(), app3(op.clone(), b2.clone(), b1.clone(), b0.clone())),
                ),
            ),
        )))),
    ));
    // Guarded commutativity of `op(S, X, Y)`:
    owned.push(check_closed(
        &gt,
        &fa_s(fa_s(fa_s(imp(
            app(struct_ok.clone(), b2.clone()),
            imp(
                app2(elem.clone(), b2.clone(), b1.clone()),
                imp(
                    app2(elem.clone(), b2.clone(), b0.clone()),
                    eq_s(
                        app3(op.clone(), b2.clone(), b1.clone(), b0.clone()),
                        app3(op.clone(), b2.clone(), b0.clone(), b1.clone()),
                    ),
                ),
            ),
        )))),
    ));
    // Guarded associativity of `op(S, X, Y)`:
    owned.push(check_closed(
        &gt,
        &fa_s(fa_s(fa_s(fa_s(imp(
            app(struct_ok, b3.clone()),
            imp(
                app2(elem.clone(), b3.clone(), b2.clone()),
                imp(
                    app2(elem.clone(), b3.clone(), b1.clone()),
                    imp(
                        app2(elem, b3.clone(), b0.clone()),
                        eq_s(
                            app3(
                                op.clone(),
                                b3.clone(),
                                app3(op.clone(), b3.clone(), b2.clone(), b1.clone()),
                                b0.clone(),
                            ),
                            app3(
                                op.clone(),
                                b3.clone(),
                                b2.clone(),
                                app3(op.clone(), b3.clone(), b1.clone(), b0.clone()),
                            ),
                        ),
                    ),
                ),
            ),
        ))))),
    ));
    let prems: Vec<_> = owned
        .iter()
        .map(|fact| SolverPremise {
            name: "ax",
            fact,
            source: PremiseSource::Imported,
        })
        .collect();
    let ctx = ProofContext::root(foundation, gt);
    let goal = check_scoped(
        &ctx,
        &eq_s(
            app3(op.clone(), s.clone(), app3(op.clone(), s.clone(), a.clone(), b.clone()), c.clone()),
            app3(op.clone(), s.clone(), app3(op.clone(), s.clone(), c, a), b),
        ),
    );
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &prems,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert_superposition_directly_proves_and_replays(
        &prob,
        true,
        "6-hop unary-guard closure + ParamDirect guarded AC (`op(S, X, Y)`) must prove and replay",
    );
}

#[test]
fn superposition_r34_universal_lift_level0_strip_and_euf_soundness_replay() {
    // 1. Ramsey R(3, 3) = 6 over an infinite Peano domain (`s(X) != z`, `s(X) != s(Y) | X = Y`):
    //    exercises `herbrand.rs` 2-var injectivity seeding, `harvest_l0_diseq_units`,
    //    `alloc_ground_instance_stripped`, `UniversalLift` hoisting / `LiftGuardAssume` / `ForallElim`,
    //    `simplify_core_level0`, direct-inlined negative units, and `dag.rs` hot direct cuts.
    let foundation = checked_foundation().expect("foundation");
    let s2s = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let s2s2o = CoreType::Arrow(
        Arc::new(CoreType::Set),
        Arc::new(CoreType::Arrow(
            Arc::new(CoreType::Set),
            Arc::new(CoreType::Prop),
        )),
    );
    let s2s_gt = s2s.clone();
    let s2s2o_gt = s2s2o.clone();
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1..=5 => Some(CoreType::Set),     // z, v0..v4
        10 => Some(s2s_gt.clone()),       // s : Set -> Set
        20 | 21 => Some(s2s2o_gt.clone()), // r, b : Set -> Set -> Prop
        _ => None,
    });
    let app = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(x))
    };
    let app2 = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        app(app(f, x), y)
    };
    let eq_s = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(x), Arc::new(y))
    };
    let not = |x: CanonicalTerm<u32>| CanonicalTerm::Not(Arc::new(x));
    let or = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Or(Arc::new(x), Arc::new(y))
    };
    let fa_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let b0 = CanonicalTerm::Bound(0);
    let b1 = CanonicalTerm::Bound(1);
    let b2 = CanonicalTerm::Bound(2);

    let z = CanonicalTerm::Global(1);
    let s = CanonicalTerm::Global(10);
    let r = CanonicalTerm::Global(20);
    let b = CanonicalTerm::Global(21);

    let ax_snz = check_closed(&gt, &fa_s(not(eq_s(app(s.clone(), b0.clone()), z))));
    let ax_sinj = check_closed(
        &gt,
        &fa_s(fa_s(or(
            not(eq_s(app(s.clone(), b1.clone()), app(s.clone(), b0.clone()))),
            eq_s(b1.clone(), b0.clone()),
        ))),
    );
    let ax_rsym = check_closed(
        &gt,
        &fa_s(fa_s(or(
            not(app2(r.clone(), b1.clone(), b0.clone())),
            app2(r.clone(), b0.clone(), b1.clone()),
        ))),
    );
    let ax_bsym = check_closed(
        &gt,
        &fa_s(fa_s(or(
            not(app2(b.clone(), b1.clone(), b0.clone())),
            app2(b.clone(), b0.clone(), b1.clone()),
        ))),
    );
    let ax_rb = check_closed(
        &gt,
        &fa_s(fa_s(or(
            eq_s(b1.clone(), b0.clone()),
            or(
                app2(r.clone(), b1.clone(), b0.clone()),
                app2(b.clone(), b1.clone(), b0.clone()),
            ),
        ))),
    );
    let ax_no3r = check_closed(
        &gt,
        &fa_s(fa_s(fa_s(or(
            eq_s(b2.clone(), b1.clone()),
            or(
                eq_s(b2.clone(), b0.clone()),
                or(
                    eq_s(b1.clone(), b0.clone()),
                    or(
                        not(app2(r.clone(), b2.clone(), b1.clone())),
                        or(
                            not(app2(r.clone(), b2.clone(), b0.clone())),
                            not(app2(r.clone(), b1.clone(), b0.clone())),
                        ),
                    ),
                ),
            ),
        )))),
    );
    let ax_no3b = check_closed(
        &gt,
        &fa_s(fa_s(fa_s(or(
            eq_s(b2.clone(), b1.clone()),
            or(
                eq_s(b2.clone(), b0.clone()),
                or(
                    eq_s(b1.clone(), b0.clone()),
                    or(
                        not(app2(b.clone(), b2.clone(), b1.clone())),
                        or(
                            not(app2(b.clone(), b2.clone(), b0.clone())),
                            not(app2(b.clone(), b1.clone(), b0.clone())),
                        ),
                    ),
                ),
            ),
        )))),
    );
    let prems1 = [
        SolverPremise { name: "snz", fact: &ax_snz, source: PremiseSource::Imported },
        SolverPremise { name: "sinj", fact: &ax_sinj, source: PremiseSource::Imported },
        SolverPremise { name: "rsym", fact: &ax_rsym, source: PremiseSource::Imported },
        SolverPremise { name: "bsym", fact: &ax_bsym, source: PremiseSource::Imported },
        SolverPremise { name: "rb", fact: &ax_rb, source: PremiseSource::Imported },
        SolverPremise { name: "no3r", fact: &ax_no3r, source: PremiseSource::Imported },
        SolverPremise { name: "no3b", fact: &ax_no3b, source: PremiseSource::Imported },
    ];
    let ctx1 = ProofContext::root(foundation.clone(), gt.clone());
    let goal1 = check_scoped(&ctx1, &CanonicalTerm::Falsum);
    let prob1 = SolverProblem {
        ctx: &ctx1,
        goal: &goal1,
        premises: &prems1,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut b_r33 = crate::engines::BudgetTracker::new_tier2(SolverBudget {
        max_work: 32_768,
        max_clauses: 8_192,
        max_proof_nodes: 65_536,
    });
    let mut rec1 = ProofReconstructor::new(&ctx1, &prems1, 0, 65_536);
    let crate::engines::EngineResult::Proved { proof: pf1, .. } =
        crate::engines::superposition::run(&prob1, &mut b_r33, &mut rec1)
    else {
        panic!("Peano R(3,3)=6 with UniversalLift + level-0 guard stripping must prove and replay 0-TCB");
    };
    let imp1: Vec<_> = rec1
        .into_used_premises()
        .iter()
        .map(|&ix| prems1[ix].fact.clone())
        .collect();
    assert_replays(&ctx1, &imp1, &goal1, &pf1);

    // 2. Soundness: 5 distinct vertices (no Peano infinity!) admit a valid C_5 (3,3)-Ramsey coloring;
    //    `UniversalLift` and `is_pure_var_euf_tautology` must NEVER falsely refute a satisfiable instance!
    let vs = [
        CanonicalTerm::Global(1),
        CanonicalTerm::Global(2),
        CanonicalTerm::Global(3),
        CanonicalTerm::Global(4),
        CanonicalTerm::Global(5),
    ];
    let mut sat_owned = vec![ax_rsym, ax_bsym, ax_rb, ax_no3r, ax_no3b];
    for i in 0..5 {
        for j in (i + 1)..5 {
            sat_owned.push(check_closed(&gt, &not(eq_s(vs[i].clone(), vs[j].clone()))));
        }
    }
    let prems2: Vec<_> = sat_owned
        .iter()
        .map(|fact| SolverPremise {
            name: "sat_ax",
            fact,
            source: PremiseSource::Imported,
        })
        .collect();
    let ctx2 = ProofContext::root(foundation, gt);
    let goal2 = check_scoped(&ctx2, &CanonicalTerm::Falsum);
    let prob2 = SolverProblem {
        ctx: &ctx2,
        goal: &goal2,
        premises: &prems2,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut cfg = only_engine_config("superposition");
    cfg.tier2.enabled = true;
    assert!(
        !matches!(solve(&prob2, &cfg), SolveOutcome::Proved(_)),
        "soundness: 5-vertex (3,3)-Ramsey is SAT (C_5) and must never be refuted"
    );
}

#[test]
fn superposition_r35_one_point_tautology_negated_split_and_startup_guard_peel_replay() {
    let foundation = checked_foundation().expect("foundation");
    let p1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let p2 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(p1.clone()));
    let p3 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(p2.clone()));
    let f1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    // 1..4: a,b,c,d:Set; 10: f:Set->Set; 20: g:Set->Prop; 21: q:Set->Prop; 22: g_empty:Set->Prop;
    // 30: r:Set->Set->Prop; 31: s:Set->Set->Prop; 40: p:Set->Set->Set->Prop
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1..=4 => Some(CoreType::Set),
        10 => Some(f1.clone()),
        20..=22 => Some(p1.clone()),
        30 | 31 => Some(p2.clone()),
        40 => Some(p3.clone()),
        _ => None,
    });
    let app = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(x))
    };
    let app2 = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        app(app(f, x), y)
    };
    let app3 = |f: CanonicalTerm<u32>,
                x: CanonicalTerm<u32>,
                y: CanonicalTerm<u32>,
                z: CanonicalTerm<u32>| app(app2(f, x, y), z);
    let eq_s = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(x), Arc::new(y))
    };
    let iff = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Prop, Arc::new(x), Arc::new(y))
    };
    let and = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::And(Arc::new(x), Arc::new(y))
    };
    let imp = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(x), Arc::new(y))
    };
    let or = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Or(Arc::new(x), Arc::new(y))
    };
    let not = |x: CanonicalTerm<u32>| CanonicalTerm::Not(Arc::new(x));
    let fa_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let ex_s = |b: CanonicalTerm<u32>| CanonicalTerm::Exists(CoreType::Set, Arc::new(b));

    let a = CanonicalTerm::Global(1);
    let b = CanonicalTerm::Global(2);
    let c = CanonicalTerm::Global(3);
    let d = CanonicalTerm::Global(4);
    let f = CanonicalTerm::Global(10);
    let g = CanonicalTerm::Global(20);
    let q = CanonicalTerm::Global(21);
    let g_empty = CanonicalTerm::Global(22);
    let r = CanonicalTerm::Global(30);
    let s = CanonicalTerm::Global(31);
    let p = CanonicalTerm::Global(40);
    let b0 = CanonicalTerm::Bound(0);
    let b1 = CanonicalTerm::Bound(1);
    let b2 = CanonicalTerm::Bound(2);
    let b3 = CanonicalTerm::Bound(3);

    // 1. One-point tautology + guarded vacuous-quantifier redundancy + wide Horn clause
    //    exercising negated Horn-preserving `GeneralSplitting` and Tier-2 non-SoS startup guard peeling.
    let ax_ne_g = check_closed(&gt, &ex_s(app(g.clone(), b0.clone())));
    // One-point tautology: ∀x. g(x) => ((∃y. y = f(x) & q(y)) <=> q(f(x)))
    let ax_one_pt = check_closed(
        &gt,
        &fa_s(imp(
            app(g.clone(), b0.clone()),
            iff(
                ex_s(and(
                    eq_s(b0.clone(), app(f.clone(), b1.clone())),
                    app(q.clone(), b0.clone()),
                )),
                app(q.clone(), app(f.clone(), b0.clone())),
            ),
        )),
    );
    // Guarded vacuous quantifier redundancy (`Forall(Prop, ...)` matching `is_guarded_vacuous_quant_redundancy`):
    // ∀t:Prop. ((∀y:Set. g(y) => t) <=> t) — filtered pre-FOOL because `g` is witnessed inhabited by `ax_ne_g`!
    let ax_vac_red = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            CoreType::Prop,
            Arc::new(iff(
                fa_s(imp(app(g.clone(), b0.clone()), b1.clone())),
                b0.clone(),
            )),
        ),
    );
    // Wide 5-literal Horn clause with split components:
    // ∀X Y Z W. ~g(X) | ~g(Y) | ~r(X, Z) | ~s(Z, W) | p(X, Y, W)
    let ax_wide = check_closed(
        &gt,
        &fa_s(fa_s(fa_s(fa_s(or(
            not(app(g.clone(), b3.clone())),
            or(
                not(app(g.clone(), b2.clone())),
                or(
                    not(app2(r.clone(), b3.clone(), b1.clone())),
                    or(
                        not(app2(s.clone(), b1.clone(), b0.clone())),
                        app3(p.clone(), b3.clone(), b2.clone(), b0.clone()),
                    ),
                ),
            ),
        ))))),
    );
    let ax_ga = check_closed(&gt, &app(g.clone(), a.clone()));
    let ax_gb = check_closed(&gt, &app(g.clone(), b.clone()));
    let ax_rac = check_closed(&gt, &app2(r.clone(), a.clone(), c.clone()));
    let ax_scd = check_closed(&gt, &app2(s.clone(), c.clone(), d.clone()));

    let prems1 = [
        SolverPremise { name: "ne_g", fact: &ax_ne_g, source: PremiseSource::Imported },
        SolverPremise { name: "one_pt", fact: &ax_one_pt, source: PremiseSource::Imported },
        SolverPremise { name: "vac_red", fact: &ax_vac_red, source: PremiseSource::Imported },
        SolverPremise { name: "wide", fact: &ax_wide, source: PremiseSource::Imported },
        SolverPremise { name: "ga", fact: &ax_ga, source: PremiseSource::Imported },
        SolverPremise { name: "gb", fact: &ax_gb, source: PremiseSource::Imported },
        SolverPremise { name: "rac", fact: &ax_rac, source: PremiseSource::Imported },
        SolverPremise { name: "scd", fact: &ax_scd, source: PremiseSource::Imported },
    ];
    let ctx1 = ProofContext::root(foundation.clone(), gt.clone());
    let goal1 = check_scoped(&ctx1, &app3(p, a.clone(), b, d));
    let prob1 = SolverProblem {
        ctx: &ctx1,
        goal: &goal1,
        premises: &prems1,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut cfg = only_engine_config("superposition");
    cfg.tier2.enabled = true;
    let SolveOutcome::Proved(solved) = solve(&prob1, &cfg) else {
        panic!("one-point/vacuous tautology filtering + startup guard peel must prove");
    };
    let imports: Vec<_> = solved
        .used_premises
        .iter()
        .map(|&ix| prems1[ix].fact.clone())
        .collect();
    assert_replays(&ctx1, &imports, &goal1, &solved.proof);

    // 2. Soundness: `is_guarded_vacuous_quant_redundancy` must NOT drop `∀t:Prop. ((∀y. g_empty(y) => t) <=> t)`
    //    when `g_empty` is NOT witnessed inhabited (if `∀y. ¬g_empty(y)`, then `∀y. g_empty(y) => q(a)`
    //    holds vacuously, so instantiating `t := q(a)` genuinely proves `q(a)`!).
    let ax_uninhab = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            CoreType::Prop,
            Arc::new(iff(
                fa_s(imp(app(g_empty.clone(), b0.clone()), b1.clone())),
                b0.clone(),
            )),
        ),
    );
    let ax_empty_all = check_closed(&gt, &fa_s(not(app(g_empty, b0))));
    let prems2 = [
        SolverPremise { name: "uninhab", fact: &ax_uninhab, source: PremiseSource::Imported },
        SolverPremise { name: "empty_all", fact: &ax_empty_all, source: PremiseSource::Imported },
    ];
    let ctx2 = ProofContext::root(foundation, gt);
    let goal2 = check_scoped(&ctx2, &app(q, a));
    let prob2 = SolverProblem {
        ctx: &ctx2,
        goal: &goal2,
        premises: &prems2,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(solved2) = solve(&prob2, &cfg) else {
        panic!("soundness: uninhabited guard redundancy axiom must NOT be dropped as a tautology");
    };
    let imports2: Vec<_> = solved2
        .used_premises
        .iter()
        .map(|&ix| prems2[ix].fact.clone())
        .collect();
    assert_replays(&ctx2, &imports2, &goal2, &solved2.proof);
}

#[test]
fn ho_reduce_r35_eta_eq_def_proper_guard_and_bicond_induction_replay() {
    let foundation = checked_foundation().expect("foundation");
    let p1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let s2o = p1.clone();
    let s_s_o = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(s2o.clone()));
    let o_o_o = CoreType::Arrow(
        Arc::new(CoreType::Prop),
        Arc::new(CoreType::Arrow(Arc::new(CoreType::Prop), Arc::new(CoreType::Prop))),
    );
    let p_rel = CoreType::Arrow(
        Arc::new(s2o.clone()),
        Arc::new(CoreType::Arrow(Arc::new(s2o.clone()), Arc::new(CoreType::Prop))),
    );
    let proper_ty = CoreType::Arrow(
        Arc::new(p_rel.clone()),
        Arc::new(CoreType::Arrow(Arc::new(s2o.clone()), Arc::new(CoreType::Prop))),
    );
    let resp_ty = CoreType::Arrow(
        Arc::new(s_s_o.clone()),
        Arc::new(CoreType::Arrow(Arc::new(o_o_o), Arc::new(p_rel))),
    );
    let ral_ty = CoreType::Arrow(
        Arc::new(s2o.clone()),
        Arc::new(CoreType::Arrow(Arc::new(s_s_o.clone()), Arc::new(CoreType::Prop))),
    );
    let f1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let f2 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(f1.clone()));
    let mem_ty = CoreType::Arrow(
        Arc::new(CoreType::Set),
        Arc::new(CoreType::Arrow(Arc::new(s2o.clone()), Arc::new(CoreType::Prop))),
    );
    // 1: a, 2: b, 3: O : Set
    // 10: S : Set->Set, 11: add : Set->Set->Set
    // 20: g : Set->Prop, 21: q2 : Set->Set->Prop, 22: dom : Set->Set->Prop, 23: p_bi : Set->Prop
    // 30: ral : (Set->Prop)->(Set->Set->Prop)->Prop, 31: mem : Set->(Set->Prop)->Prop
    // 40: Proper, 41: respectful
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        1..=3 => Some(CoreType::Set),
        10 => Some(f1.clone()),
        11 => Some(f2.clone()),
        20 | 23 => Some(s2o.clone()),
        21 | 22 => Some(s_s_o.clone()),
        30 => Some(ral_ty.clone()),
        31 => Some(mem_ty.clone()),
        40 => Some(proper_ty.clone()),
        41 => Some(resp_ty.clone()),
        _ => None,
    });
    let app = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(f), Arc::new(x))
    };
    let app2 = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        app(app(f, x), y)
    };
    let eq_s = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(x), Arc::new(y))
    };
    let iff = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Prop, Arc::new(x), Arc::new(y))
    };
    let imp = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(x), Arc::new(y))
    };
    let fa_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let lam_s = |b: CanonicalTerm<u32>| CanonicalTerm::Lam(CoreType::Set, Arc::new(b));
    let lam_o = |b: CanonicalTerm<u32>| CanonicalTerm::Lam(CoreType::Prop, Arc::new(b));
    let b0 = CanonicalTerm::Bound(0);
    let b1 = CanonicalTerm::Bound(1);
    let b2 = CanonicalTerm::Bound(2);
    let b3 = CanonicalTerm::Bound(3);

    let a = CanonicalTerm::Global(1);
    let b = CanonicalTerm::Global(2);
    let zero = CanonicalTerm::Global(3);
    let succ = CanonicalTerm::Global(10);
    let add = CanonicalTerm::Global(11);
    let g = CanonicalTerm::Global(20);
    let q2 = CanonicalTerm::Global(21);
    let dom = CanonicalTerm::Global(22);
    let p_bi = CanonicalTerm::Global(23);
    let ral = CanonicalTerm::Global(30);
    let mem = CanonicalTerm::Global(31);
    let proper = CanonicalTerm::Global(40);
    let respectful = CanonicalTerm::Global(41);

    let mut cfg = SolverConfig::enabled_default();
    cfg.tier2.enabled = true;

    // (a) η-expanded EqDef (`adf_ral_ax` style) + unfolding under `∀z:Set.` binder:
    //     ∀P:(Set->Prop) A:(Set->Set->Prop).
    //       ral @ (λx. P @ x) @ (λx. A @ x) <=> (∀x. mem(x, A @ x) => P @ x)
    let ax_ral_eta = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            p1.clone(),
            Arc::new(CanonicalTerm::Forall(
                CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(p1.clone())),
                Arc::new(iff(
                    app2(
                        ral.clone(),
                        lam_s(app(b2.clone(), b0.clone())),
                        lam_s(app(b1.clone(), b0.clone())),
                    ),
                    fa_s(imp(
                        app2(mem.clone(), b0.clone(), app(b1.clone(), b0.clone())),
                        app(b2.clone(), b0.clone()),
                    )),
                )),
            )),
        ),
    );
    // Hypothesis under `∀z:Set.`: ∀z. ral @ (λw. q2(z, w)) @ (λw. dom(z))
    let ax_all_ral = check_closed(
        &gt,
        &fa_s(app2(
            ral,
            lam_s(app2(q2.clone(), b1.clone(), b0.clone())),
            lam_s(app(dom.clone(), b1.clone())),
        )),
    );
    let ax_mem_ab = check_closed(&gt, &app2(mem, a.clone(), app(dom, b.clone())));
    let prems_a = [
        SolverPremise { name: "ral_eta", fact: &ax_ral_eta, source: PremiseSource::Imported },
        SolverPremise { name: "all_ral", fact: &ax_all_ral, source: PremiseSource::Imported },
        SolverPremise { name: "mem_ab", fact: &ax_mem_ab, source: PremiseSource::Imported },
    ];
    let ctx_a = ProofContext::root(foundation.clone(), gt.clone());
    let goal_a = check_scoped(&ctx_a, &app2(q2, b, a));
    let prob_a = SolverProblem {
        ctx: &ctx_a,
        goal: &goal_a,
        premises: &prems_a,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(sol_a) = solve(&prob_a, &cfg) else {
        panic!("η-expanded EqDef + unfold_under_binders must prove and replay");
    };
    let imp_a: Vec<_> = sol_a
        .used_premises
        .iter()
        .map(|&ix| prems_a[ix].fact.clone())
        .collect();
    assert_replays(&ctx_a, &imp_a, &goal_a, &sol_a.proof);

    // (b) `Proper`-guarded structural induction schema (`LeafKind::PredGuard` Phase 0):
    let p_rel_ty = CoreType::Arrow(
        Arc::new(p1.clone()),
        Arc::new(CoreType::Arrow(Arc::new(p1.clone()), Arc::new(CoreType::Prop))),
    );
    let s_s_o_ty = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(p1.clone()));
    let o_o_o_ty = CoreType::Arrow(
        Arc::new(CoreType::Prop),
        Arc::new(CoreType::Arrow(Arc::new(CoreType::Prop), Arc::new(CoreType::Prop))),
    );
    let ax_proper_def = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            p_rel_ty,
            Arc::new(CanonicalTerm::Forall(
                p1.clone(),
                Arc::new(iff(
                    app2(proper.clone(), b1.clone(), b0.clone()),
                    app2(b1.clone(), b0.clone(), b0.clone()),
                )),
            )),
        ),
    );
    let ax_resp_def = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            s_s_o_ty,
            Arc::new(CanonicalTerm::Forall(
                o_o_o_ty,
                Arc::new(CanonicalTerm::Forall(
                    p1.clone(),
                    Arc::new(CanonicalTerm::Forall(
                        p1.clone(),
                        Arc::new(iff(
                            app2(
                                app2(respectful.clone(), b3.clone(), b2.clone()),
                                b1.clone(),
                                b0.clone(),
                            ),
                            fa_s(imp(
                                app(g.clone(), b0.clone()),
                                fa_s(imp(
                                    app(g.clone(), b0.clone()),
                                    imp(
                                        app2(
                                            CanonicalTerm::Bound(5),
                                            b1.clone(),
                                            b0.clone(),
                                        ),
                                        app2(
                                            CanonicalTerm::Bound(4),
                                            app(CanonicalTerm::Bound(3), b1.clone()),
                                            app(CanonicalTerm::Bound(2), b0.clone()),
                                        ),
                                    ),
                                )),
                            )),
                        )),
                    )),
                )),
            )),
        ),
    );
    let eq_lam = lam_s(lam_s(eq_s(b1.clone(), b0.clone())));
    let iff_lam = lam_o(lam_o(iff(b1.clone(), b0.clone())));
    let ax_proper_ind = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            p1.clone(),
            Arc::new(imp(
                app2(
                    proper,
                    app2(respectful, eq_lam, iff_lam),
                    b0.clone(),
                ),
                imp(
                    app(b0.clone(), zero.clone()),
                    imp(
                        fa_s(imp(
                            app(g.clone(), b0.clone()),
                            imp(
                                app(b1.clone(), b0.clone()),
                                app(b1.clone(), app(succ.clone(), b0.clone())),
                            ),
                        )),
                        fa_s(imp(
                            app(g.clone(), b0.clone()),
                            app(b1.clone(), b0.clone()),
                        )),
                    ),
                ),
            )),
        ),
    );
    let ax_add0 = check_closed(
        &gt,
        &fa_s(imp(
            app(g.clone(), b0.clone()),
            eq_s(app2(add.clone(), zero.clone(), b0.clone()), b0.clone()),
        )),
    );
    let ax_adds = check_closed(
        &gt,
        &fa_s(imp(
            app(g.clone(), b0.clone()),
            fa_s(imp(
                app(g.clone(), b0.clone()),
                eq_s(
                    app2(add.clone(), app(succ.clone(), b1.clone()), b0.clone()),
                    app(succ.clone(), app2(add.clone(), b1.clone(), b0.clone())),
                ),
            )),
        )),
    );
    let ax_g0 = check_closed(&gt, &app(g.clone(), zero.clone()));
    let ax_gs = check_closed(
        &gt,
        &fa_s(imp(
            app(g.clone(), b0.clone()),
            app(g.clone(), app(succ.clone(), b0.clone())),
        )),
    );
    let prems_b = [
        SolverPremise { name: "proper_def", fact: &ax_proper_def, source: PremiseSource::Imported },
        SolverPremise { name: "resp_def", fact: &ax_resp_def, source: PremiseSource::Imported },
        SolverPremise { name: "proper_ind", fact: &ax_proper_ind, source: PremiseSource::Imported },
        SolverPremise { name: "add0", fact: &ax_add0, source: PremiseSource::Imported },
        SolverPremise { name: "adds", fact: &ax_adds, source: PremiseSource::Imported },
        SolverPremise { name: "g0", fact: &ax_g0, source: PremiseSource::Imported },
        SolverPremise { name: "gs", fact: &ax_gs, source: PremiseSource::Imported },
    ];
    let ctx_b = ProofContext::root(foundation.clone(), gt.clone());
    let goal_b = check_scoped(
        &ctx_b,
        &fa_s(imp(
            app(g.clone(), b0.clone()),
            eq_s(app2(add, b0.clone(), zero.clone()), b0.clone()),
        )),
    );
    let prob_b = SolverProblem {
        ctx: &ctx_b,
        goal: &goal_b,
        premises: &prems_b,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(sol_b) = solve(&prob_b, &cfg) else {
        panic!("Proper-guarded Peano induction must prove Phase 0 PredGuard and replay 0-TCB");
    };
    let imp_b: Vec<_> = sol_b
        .used_premises
        .iter()
        .map(|&ix| prems_b[ix].fact.clone())
        .collect();
    assert_replays(&ctx_b, &imp_b, &goal_b, &sol_b.proof);

    // (c) Biconditional induction step schema (`bi_induction`):
    //     ∀P. P(O) => (∀n. g(n) => (P(n) <=> P(S(n)))) => ∀n. g(n) => P(n)
    let ax_bi_ind = check_closed(
        &gt,
        &CanonicalTerm::Forall(
            p1,
            Arc::new(imp(
                app(b0.clone(), zero.clone()),
                imp(
                    fa_s(imp(
                        app(g.clone(), b0.clone()),
                        iff(
                            app(b1.clone(), b0.clone()),
                            app(b1.clone(), app(succ.clone(), b0.clone())),
                        ),
                    )),
                    fa_s(imp(
                        app(g.clone(), b0.clone()),
                        app(b1.clone(), b0.clone()),
                    )),
                ),
            )),
        ),
    );
    let ax_p0 = check_closed(&gt, &app(p_bi.clone(), zero));
    let ax_p_step = check_closed(
        &gt,
        &fa_s(imp(
            app(g.clone(), b0.clone()),
            iff(
                app(p_bi.clone(), b0.clone()),
                app(p_bi.clone(), app(succ, b0.clone())),
            ),
        )),
    );
    let prems_c = [
        SolverPremise { name: "bi_ind", fact: &ax_bi_ind, source: PremiseSource::Imported },
        SolverPremise { name: "p0", fact: &ax_p0, source: PremiseSource::Imported },
        SolverPremise { name: "p_step", fact: &ax_p_step, source: PremiseSource::Imported },
    ];
    let ctx_c = ProofContext::root(foundation, gt);
    let goal_c = check_scoped(
        &ctx_c,
        &fa_s(imp(app(g, b0.clone()), app(p_bi, b0))),
    );
    let prob_c = SolverProblem {
        ctx: &ctx_c,
        goal: &goal_c,
        premises: &prems_c,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let SolveOutcome::Proved(sol_c) = solve(&prob_c, &cfg) else {
        panic!("biconditional induction schema (bi_induction) must prove and replay 0-TCB");
    };
    let imp_c: Vec<_> = sol_c
        .used_premises
        .iter()
        .map(|&ix| prems_c[ix].fact.clone())
        .collect();
    assert_replays(&ctx_c, &imp_c, &goal_c, &sol_c.proof);
}
