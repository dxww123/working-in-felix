use super::*;
use crate::engines::superposition::search::saturation::fixture::{fixture, literal};

fn model() -> Avatar {
    let mut branch = Avatar::new();
    branch.atoms.push(SatAtom::Ground(literal(1000).atom));
    assert_eq!(branch.sat.ensure_var(), 0);
    branch.model.push(make_lit(0, true));
    branch.sat.val[0] = 1;
    branch
}

fn member(
    pass: &mut Pass<'_>,
    branch: &mut Avatar,
    n: u32,
    dependent: bool,
    active: bool,
) -> ClauseId {
    let id = pass.unit(n);
    branch.refresh(&pass.arena);
    if dependent {
        branch.assertions[id.0 as usize] = vec![make_lit(0, true)];
    }
    if active {
        pass.seed_for_test(id);
    } else {
        pass.enqueue(id, false).unwrap();
    }
    id
}

#[test]
fn passive_only_flip_suspends_and_reactivates_exactly_once() {
    fixture(true, 20, |pass| {
        let mut branch = model();
        let sleeping = member(pass, &mut branch, 2, true, false);
        let stable = member(pass, &mut branch, 3, false, true);
        for _ in 0..5 {
            branch.sat.val[0] = -1;
            branch.sync_model(pass).unwrap();
            assert_eq!(branch.dormant, [sleeping]);
            assert!(!pass.live.residence.contains(sleeping));
            assert!(pass.live.residence.contains(stable));
            assert_eq!(pass.live.residence.retained(), 2);
            branch.sat.val[0] = 1;
            branch.sync_model(pass).unwrap();
            assert!(branch.dormant.is_empty());
            assert!(pass.live.residence.contains(sleeping));
            assert_eq!(pass.live.residence.retained(), 3);
        }
    });
}

#[test]
fn duplicate_watcher_deliveries_of_large_residuals_use_one_slot() {
    for width in [1, 16, 17, 24] {
        fixture(true, 16, |pass| {
            let mut branch = model();
            let id = pass.arena.alloc(
                (1..=width).map(literal).collect(),
                StepOrigin::GroundEufLemma,
                0,
                0,
            );
            branch.refresh(&pass.arena);
            for _ in 0..3 {
                branch.admit(pass, id, false).unwrap();
            }
            assert_eq!(pass.live.residence.retained(), 1);
            pass.live
                .residence
                .select(super::super::search::residence::Queue::Age)
                .unwrap();
            branch.forget(id, &pass.arena);
            pass.seed_for_test(id);
            branch.admit(pass, id, false).unwrap();
            assert_eq!(pass.live.residence.retained(), 1);
        });
    }
}

#[test]
fn model_switch_withdraws_invalid_duplicate_and_conditional_conflict_slots() {
    fixture(true, 810, |pass| {
        let mut branch = model();
        let pending = member(pass, &mut branch, 988, false, false);
        for i in 1..=208 {
            member(pass, &mut branch, i, i <= 2, true);
        }
        for i in 209..=802 {
            member(pass, &mut branch, i, i < 218, false);
        }
        for i in 3..=5 {
            member(pass, &mut branch, i, false, false);
        }
        assert_eq!(
            pass.live
                .residence
                .select(super::super::search::residence::Queue::Age),
            Some(pending)
        );
        assert_eq!(pass.live.residence.passive_count(), 597);
        assert_eq!(pass.live.residence.retained(), 806);
        // The selected conditional empty clause leaves before the SAT
        // conflict can introduce a new model.
        pass.live.residence.discard_given();
        branch.sat.val[0] = -1;
        branch.sync_model(pass).unwrap();
        assert_eq!(branch.dormant.len(), 11);
        assert_eq!(pass.live.residence.passive_count(), 586);
        assert_eq!(pass.live.residence.retained(), 792);
        for i in 803..=807 {
            member(pass, &mut branch, i, false, i <= 805);
        }
        assert_eq!(pass.live.residence.passive_count(), 588);
        assert_eq!(pass.live.residence.retained(), 797);
        for i in 808..821 {
            member(pass, &mut branch, i, false, false);
        }
        assert_eq!(pass.live.residence.retained(), 810);
        let more = pass.unit(907);
        assert!(matches!(pass.enqueue(more, false), Err(End::Limit)));
    });
}

#[test]
fn overflowing_dormant_storage_cannot_report_complete_saturation() {
    fixture(true, 32, |pass| {
        let mut branch = model();
        for _ in 0..2048 {
            let id = pass.unit(1);
            branch.suspend(pass, id);
            branch.suspend(pass, id);
        }
        assert!(pass.complete);
        let more = pass.unit(2);
        branch.suspend(pass, more);
        assert!(!pass.complete);
        assert_eq!(branch.dormant.len(), 2048);
    });
}

#[test]
fn in_loop_avatar_euf_propagator_refutes_equality_conflict() {
    use super::super::term::{FoTerm, SymId};
    fixture(true, 64, |pass| {
        let mut branch = Avatar::new();
        let c = |n: u32| FoTerm::constant(SymId(n));
        let eq = |a: u32, b: u32, pos: bool| FoLit {
            positive: pos,
            atom: FoAtom::Eq(c(a), c(b)),
        };
        // Clauses: (0 = 1 ∨ 0 = 2), (1 = 2 ∨ 0 = 2), (0 ≠ 2 ∨ 0 = 1), (0 ≠ 2) & (1 = 2) forced via 2-lit splits:
        // Simple ground EUF-unsat set: (0 = 1 ∨ 1 = 2), (0 = 1 ∨ 1 ≠ 2), (1 = 2 ∨ 0 ≠ 1), (0 ≠ 2 ∨ 0 ≠ 1)
        // Wait: test pure transitivity conflict `(0 = 1 ∨ 0 = 2)`, `(1 = 2 ∨ 0 = 2)`, `(0 ≠ 2 ∨ 0 = 1)`, `(0 ≠ 2 ∨ 1 = 2)`?
        // Cleanest 3-clause UNSAT: (0 = 1 ∨ 3 = 4), (0 = 1 ∨ 3 ≠ 4), (1 = 2 ∨ 3 = 4), (1 = 2 ∨ 3 ≠ 4), (0 ≠ 2 ∨ 3 = 4), (0 ≠ 2 ∨ 3 ≠ 4).
        let clauses = [
            vec![eq(0, 1, true), eq(3, 4, true)],
            vec![eq(0, 1, true), eq(3, 4, false)],
            vec![eq(1, 2, true), eq(3, 4, true)],
            vec![eq(1, 2, true), eq(3, 4, false)],
            vec![eq(0, 2, false), eq(3, 4, true)],
            vec![eq(0, 2, false), eq(3, 4, false)],
        ];
        let mut refuted = None;
        for lits in clauses {
            let cid = pass.arena.alloc(lits, StepOrigin::GroundEufLemma, 0, 0);
            branch.refresh(&pass.arena);
            match branch.partition(pass, cid) {
                Ok(true) => {}
                Ok(false) => panic!("ground 2-literal clause should partition into AVATAR SAT"),
                Err(End::Refuted(empty)) => {
                    refuted = Some(empty);
                    break;
                }
                Err(other) => panic!("unexpected end: {other:?}"),
            }
        }
        let empty = refuted.expect("in-loop AVATAR EUF propagator must refute a=b, b=c, a!=c");
        assert!(pass.arena.get(empty).is_empty());
    });
}

#[test]
fn euf_template_blocks_congruence_on_non_cc_safe_symbols_but_keeps_transitivity() {
    use super::super::term::{FoTerm, SymId};
    let c = |n: u32| FoTerm::constant(SymId(n));
    let sk = |x: FoTerm| FoTerm::app(SymId(10), [x]);
    let orig = |x: FoTerm| FoTerm::app(SymId(11), [x]);
    // SymId(10) is non-CC-safe (e.g., Skolem); SymId(11) and constants are CC-safe.
    let is_cc_safe = |s: SymId| s != SymId(10);

    // 1. `a = b`, `sk(a) != sk(b)` must NOT trigger a congruence conflict because `sk` is opaque!
    let atoms_sk = vec![
        FoAtom::Eq(c(1), c(2)),
        FoAtom::Eq(sk(c(1)), sk(c(2))),
    ];
    let tpl_sk = EufTemplate::try_build(&atoms_sk, is_cc_safe, 256, 512).unwrap();
    let mut euf_sk = FoEuf::new(tpl_sk.nodes.len());
    let mut sat_sk = CdclSolver::new(2);
    sat_sk.val[0] = 1;
    sat_sk.val[1] = -1;
    assert!(
        check_euf_conflicts(&tpl_sk, &mut euf_sk, &sat_sk, &atoms_sk, 4).is_empty(),
        "non-CC-safe arity-1 symbol must NOT trigger EUF congruence"
    );

    // 2. `sk(a) = x`, `x = y`, `sk(a) != y` MUST still trigger transitivity!
    let atoms_tr = vec![
        FoAtom::Eq(sk(c(1)), c(3)),
        FoAtom::Eq(c(3), c(4)),
        FoAtom::Eq(sk(c(1)), c(4)),
    ];
    let tpl_tr = EufTemplate::try_build(&atoms_tr, is_cc_safe, 256, 512).unwrap();
    let mut euf_tr = FoEuf::new(tpl_tr.nodes.len());
    let mut sat_tr = CdclSolver::new(3);
    sat_tr.val[0] = 1;
    sat_tr.val[1] = 1;
    sat_tr.val[2] = -1;
    assert!(
        !check_euf_conflicts(&tpl_tr, &mut euf_tr, &sat_tr, &atoms_tr, 4).is_empty(),
        "opaque non-CC-safe leaves must preserve equality transitivity"
    );

    // 3. `a = b`, `orig(a) != orig(b)` MUST trigger congruence on CC-safe symbols!
    let atoms_orig = vec![
        FoAtom::Eq(c(1), c(2)),
        FoAtom::Eq(orig(c(1)), orig(c(2))),
    ];
    let tpl_orig = EufTemplate::try_build(&atoms_orig, is_cc_safe, 256, 512).unwrap();
    let mut euf_orig = FoEuf::new(tpl_orig.nodes.len());
    let mut sat_orig = CdclSolver::new(2);
    sat_orig.val[0] = 1;
    sat_orig.val[1] = -1;
    assert!(
        !check_euf_conflicts(&tpl_orig, &mut euf_orig, &sat_orig, &atoms_orig, 4).is_empty(),
        "CC-safe arity-1 symbol must trigger EUF congruence"
    );
}

fn run_avatar_kernel_test(
    label: &str,
    gt: felix_core::GlobalTyping<u32>,
    premise_terms: &[felix_core::CanonicalTerm<u32>],
    goal_term: &felix_core::CanonicalTerm<u32>,
) -> Option<ClauseArena> {
    use super::super::ordering::{LitSelection, OrderingKind};
    let strat = StrategySpec::tier1(
        OrderingKind::Kbo,
        LitSelection::Lookahead,
        true,
        false,
        false,
        0,
        20,
        false,
        true,
    );
    run_avatar_kernel_test_with_strategy(label, gt, premise_terms, goal_term, strat)
}

fn run_avatar_kernel_test_with_strategy(
    label: &str,
    gt: felix_core::GlobalTyping<u32>,
    premise_terms: &[felix_core::CanonicalTerm<u32>],
    goal_term: &felix_core::CanonicalTerm<u32>,
    strat: StrategySpec,
) -> Option<ClauseArena> {
    use super::super::cnf::{clausify_problem, enter_refutation_context};
    use super::super::reconstruct_clausal::reconstruct_refutation;
    use super::super::term::SymTable;
    use crate::reconstruct::ProofReconstructor;
    use crate::{PremiseSource, SolverBudget, SolverPremise};
    use felix_core::{check_scoped_canonical_core, checked_foundation, CoreContext};
    use felix_kernel::{replay_derivation, ProofContext};

    let foundation = checked_foundation().expect("foundation");
    let checked_prems: Vec<_> = premise_terms
        .iter()
        .map(|t| {
            check_scoped_canonical_core(&gt, &CoreContext::empty(), t)
                .expect("closed premise should check")
                .close()
                .expect("premise should be closed")
        })
        .collect();
    let prems: Vec<_> = checked_prems
        .iter()
        .map(|fact| SolverPremise {
            name: "p",
            fact,
            source: PremiseSource::Imported,
        })
        .collect();
    let root_ctx = ProofContext::root(foundation, gt);
    let goal = root_ctx.scoped_term(goal_term).expect("goal should check");
    let (ref_ctx, wrappers) =
        enter_refutation_context(&root_ctx, &goal).expect("refutation context");
    let mut budget = BudgetTracker::new_tier2(SolverBudget {
        max_work: 8_192,
        max_clauses: 1_024,
        max_proof_nodes: 32_768,
    });
    let mut table = SymTable::new();
    let (inputs, _) = clausify_problem(&ref_ctx, &prems, &mut table, &mut budget)
        .expect("clausification should succeed");
    let base: Vec<usize> = (0..inputs.len()).collect();
    let meta = table.snapshot_meta();
    let outcome = saturate_pass_avatar(&inputs, &base, &[], strat, &meta, &mut budget, 4_096);
    match outcome {
        SaturationOutcome::Refuted {
            arena,
            empty_clause,
            ..
        } => {
            let mut rec = ProofReconstructor::new(&root_ctx, &prems, 0, 32_768);
            let proof = match reconstruct_refutation(
                empty_clause,
                &arena,
                &ref_ctx,
                &wrappers,
                &table,
                &mut rec,
                &mut budget,
            ) {
                Ok(p) => p,
                Err(e) => {
                    for (i, cl) in arena.clauses.iter().enumerate() {
                        eprintln!(
                            "  [{label}] C{i}: lits={:?} sat={:?} origin={:?}",
                            cl.lits,
                            arena.sat_clauses.get(&ClauseId(i as u32)),
                            cl.origin
                        );
                    }
                    panic!("[{label}] AVATAR non-ground split refutation must reconstruct cleanly: {e:?}");
                }
            };
            let imports: Vec<_> = rec
                .into_used_premises()
                .into_iter()
                .map(|ix| checked_prems[ix].clone())
                .collect();
            let replayed = replay_derivation(
                root_ctx.foundation(),
                root_ctx.global_typing(),
                &imports,
                root_ctx.types(),
                root_ctx.hypotheses(),
                proof.derivation(),
            )
            .expect("felix-kernel must accept reconstructed AVATAR non-ground split proof");
            assert_eq!(replayed.term(), goal.term());
            Some(arena)
        }
        _ => None,
    }
}

fn avatar_test_typing() -> felix_core::GlobalTyping<u32> {
    use felix_core::{CoreType, GlobalTyping};
    use std::sync::Arc;
    let u_fn = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let u_pred = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let b_pred = CoreType::Arrow(
        Arc::new(CoreType::Set),
        Arc::new(CoreType::Arrow(
            Arc::new(CoreType::Set),
            Arc::new(CoreType::Prop),
        )),
    );
    let t_pred = CoreType::Arrow(
        Arc::new(CoreType::Set),
        Arc::new(b_pred.clone()),
    );
    GlobalTyping::from_lookup(move |id| match *id {
        1..=4 => Some(CoreType::Set),          // a, b, c, d
        10..=14 => Some(u_fn.clone()),         // f, g, h, k, m
        20..=24 => Some(u_pred.clone()),       // P, Q, S, T
        30 => Some(b_pred.clone()),            // R : Set -> Set -> Prop
        31 => Some(t_pred.clone()),            // R3 : Set -> Set -> Set -> Prop
        _ => None,
    })
}

#[test]
fn in_loop_nonground_avatar_split_end_to_end_cases_replay() {
    use felix_core::{CanonicalTerm, CoreType};
    use std::sync::Arc;

    let app1 = |f: u32, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(CanonicalTerm::Global(f)), Arc::new(x))
    };
    let app2 = |f: u32, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(app1(f, x)), Arc::new(y))
    };
    let app3 = |f: u32, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>, z: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(app2(f, x, y)), Arc::new(z))
    };
    let eq = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(x), Arc::new(y))
    };
    let not = |x: CanonicalTerm<u32>| CanonicalTerm::Not(Arc::new(x));
    let or = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Or(Arc::new(x), Arc::new(y))
    };
    let forall = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let exists = |b: CanonicalTerm<u32>| CanonicalTerm::Exists(CoreType::Set, Arc::new(b));
    let a = CanonicalTerm::Global(1);
    let b = CanonicalTerm::Global(2);

    // Case 1: Pure 2-component non-ground split `(∀x. ∀y. P(f(x)) ∨ Q(f(y)))`, `¬P(f(a))`, `¬Q(f(b))`.
    let prems1 = [
        forall(forall(or(
            app1(20, app1(10, CanonicalTerm::Bound(1))),
            app1(21, app1(10, CanonicalTerm::Bound(0))),
        ))),
        not(app1(20, app1(10, a.clone()))),
        not(app1(21, app1(10, b.clone()))),
    ];
    let arena1 = run_avatar_kernel_test("Case1", avatar_test_typing(), &prems1, &CanonicalTerm::Falsum)
        .expect("Case 1 pure 2-component non-ground split must refute and replay");
    assert_eq!(arena1.avatar_comps.len(), 2);
    assert!(arena1
        .clauses
        .iter()
        .any(|c| matches!(c.origin, StepOrigin::AvatarSplit { .. })));
    assert!(arena1
        .clauses
        .iter()
        .any(|c| matches!(c.origin, StepOrigin::AvatarAssumeComp { .. })));

    // Case 2: Mixed ground + 2 non-ground components with flipped equalities:
    // `(∀x. ∀y. f(x) = g(x) ∨ h(y) = k(y) ∨ b = a)`, `g(a) ≠ f(a)`, `k(b) ≠ h(b)`, `a ≠ b`.
    let prems2 = [
        forall(forall(or(
            eq(
                app1(10, CanonicalTerm::Bound(1)),
                app1(11, CanonicalTerm::Bound(1)),
            ),
            or(
                eq(
                    app1(12, CanonicalTerm::Bound(0)),
                    app1(13, CanonicalTerm::Bound(0)),
                ),
                eq(b.clone(), a.clone()),
            ),
        ))),
        not(eq(app1(11, a.clone()), app1(10, a.clone()))),
        not(eq(app1(13, b.clone()), app1(12, b.clone()))),
        not(eq(a.clone(), b.clone())),
    ];
    let arena2 = run_avatar_kernel_test("Case2", avatar_test_typing(), &prems2, &CanonicalTerm::Falsum)
        .expect("Case 2 mixed ground + flipped-eq non-ground split must refute and replay");
    assert_eq!(arena2.avatar_comps.len(), 2);

    // Case 3: Cross-clause identical α-equivalent component deduplication:
    // `(∀x. ∀y. P(f(x)) ∨ Q(f(y)))`, `(∀u. ∀v. S(f(u)) ∨ P(f(v)))`, `¬P(f(a))`, `¬Q(f(b))`, `¬S(f(b))`
    // -> `P(f(x))` (`v0`) and `P(f(v))` (`v1`) MUST share one canonical `AvatarComp` (3 total, not 4)!
    let prems3 = [
        forall(forall(or(
            app1(20, app1(10, CanonicalTerm::Bound(1))),
            app1(21, app1(10, CanonicalTerm::Bound(0))),
        ))),
        forall(forall(or(
            app1(22, app1(10, CanonicalTerm::Bound(1))),
            app1(20, app1(10, CanonicalTerm::Bound(0))),
        ))),
        not(app1(20, app1(10, a.clone()))),
        not(app1(21, app1(10, b.clone()))),
        not(app1(22, app1(10, b.clone()))),
    ];
    let arena3 = run_avatar_kernel_test("Case3", avatar_test_typing(), &prems3, &CanonicalTerm::Falsum)
        .expect("Case 3 cross-clause α-equivalent components must dedup, refute, and replay");
    assert_eq!(
        arena3.avatar_comps.len(),
        3,
        "α-equivalent components P(f(x)) and P(f(v)) across clauses must share 1 AvatarComp (3 total)"
    );

    // Case 4A: Genuinely linked ternary Skolem inside split parent (directly executes
    // `open_skolems_for_leaf` on `sk(rigid_0, rigid_1)` — cannot pre-split before resolving, and
    // uses non-ground shared-variable refuters `∀w. ¬P(f(w)) ∨ ¬P(f(g(w)))` so `isolated_var_unit_cut`
    // peels `¬R3` to `P(f(x)) ∨ Q(f(y))` while still requiring AVATAR splitting on the derived clause!):
    let prems4a = [
        forall(forall(exists(app3(
            31,
            CanonicalTerm::Bound(2),
            CanonicalTerm::Bound(1),
            CanonicalTerm::Bound(0),
        )))),
        forall(forall(forall(or(
            not(app3(
                31,
                CanonicalTerm::Bound(2),
                CanonicalTerm::Bound(1),
                CanonicalTerm::Bound(0),
            )),
            or(
                app1(20, app1(10, CanonicalTerm::Bound(2))),
                app1(21, app1(10, CanonicalTerm::Bound(1))),
            ),
        )))),
        forall(or(
            not(app1(20, app1(10, CanonicalTerm::Bound(0)))),
            not(app1(20, app1(10, app1(11, CanonicalTerm::Bound(0))))),
        )),
        forall(or(
            not(app1(21, app1(10, CanonicalTerm::Bound(0)))),
            not(app1(21, app1(10, app1(11, CanonicalTerm::Bound(0))))),
        )),
    ];
    let arena4a = run_avatar_kernel_test("Case4A", avatar_test_typing(), &prems4a, &CanonicalTerm::Falsum)
        .expect("Case 4A linked ternary Skolem under AvatarSplit must refute and replay");
    assert!(
        arena4a
            .clauses
            .iter()
            .any(|c| matches!(c.origin, StepOrigin::AvatarSplit { .. })),
        "Case 4A must split the derived clause P(f(x)) ∨ Q(f(y))"
    );

    // Case 4B: Linked ternary Skolem under `AvatarSplit` INSIDE an ambient `∀u:Set.` goal binder!
    let goal4b = forall(CanonicalTerm::Imp(
        Arc::new(forall(or(
            not(app1(20, app1(10, CanonicalTerm::Bound(0)))),
            not(app1(20, app1(10, app1(11, CanonicalTerm::Bound(0))))),
        ))),
        Arc::new(CanonicalTerm::Imp(
            Arc::new(forall(or(
                not(app1(21, app1(10, CanonicalTerm::Bound(0)))),
                not(app1(21, app1(10, app1(11, CanonicalTerm::Bound(0))))),
            ))),
            Arc::new(CanonicalTerm::Falsum),
        )),
    ));
    let prems4b = [prems4a[0].clone(), prems4a[1].clone()];
    let arena4b = run_avatar_kernel_test("Case4B", avatar_test_typing(), &prems4b, &goal4b)
        .expect("Case 4B ambient binder + linked Skolem under AvatarSplit must refute and replay");
    assert!(arena4b
        .clauses
        .iter()
        .any(|c| matches!(c.origin, StepOrigin::AvatarSplit { .. })));

    // Case 5 (Soundness): Satisfiable non-ground split `(∀x. ∀y. P(f(x)) ∨ Q(f(y)))`, `¬P(f(a))`
    // must NEVER be refuted!
    let prems5 = [
        forall(forall(or(
            app1(20, app1(10, CanonicalTerm::Bound(1))),
            app1(21, app1(10, CanonicalTerm::Bound(0))),
        ))),
        not(app1(20, app1(10, a.clone()))),
    ];
    assert!(
        run_avatar_kernel_test("Case5", avatar_test_typing(), &prems5, &CanonicalTerm::Falsum).is_none(),
        "Satisfiable non-ground split must NEVER be refuted"
    );

    // Case 6: Conditional empty clause during `Round::resolve` in `Mode::Avatar`
    // MUST NOT drop unconditional partners (`∀x. S(f(x))` × `∀x. ¬S(f(x)) ∨ T(f(x))`).
    let prems6 = [
        or(app1(20, a.clone()), app1(21, b.clone())),
        forall(or(
            not(app1(20, a.clone())),
            not(app1(22, app1(10, CanonicalTerm::Bound(0)))),
        )),
        forall(app1(22, app1(10, CanonicalTerm::Bound(0)))),
        forall(or(
            not(app1(22, app1(10, CanonicalTerm::Bound(0)))),
            app1(23, app1(10, CanonicalTerm::Bound(0))),
        )),
        not(app1(23, app1(10, a.clone()))),
    ];
    run_avatar_kernel_test("Case6", avatar_test_typing(), &prems6, &CanonicalTerm::Falsum)
        .expect("Case 6 conditional empty in Mode::Avatar must not cause false CompleteSat");

    // Case 7: DER produces duplicate ground literals `[P(f(a)), P(f(a))]`
    // fed into `add_ground` + `SatChain`!
    let prems7 = [
        forall(or(
            not(eq(CanonicalTerm::Bound(0), app1(10, a.clone()))),
            or(
                app1(20, CanonicalTerm::Bound(0)),
                app1(20, app1(10, a.clone())),
            ),
        )),
        or(not(app1(20, app1(10, a.clone()))), app1(21, b.clone())),
        or(
            not(app1(20, app1(10, a.clone()))),
            not(app1(21, b.clone())),
        ),
    ];
    run_avatar_kernel_test("Case7", avatar_test_typing(), &prems7, &CanonicalTerm::Falsum)
        .expect("Case 7 duplicate ground literals from DER must dedup and replay through SatChain");

    // Case 8 (Nested AvatarSplit + symmetric equality component sharing):
    // `(∀x. ∀y. f(x) = g(x) ∨ h(y) = k(y))` and `(∀u. ∀v. m(u) = f(u) ∨ g(v) = f(v))`
    // share `f(v0) = g(v0)` via shape-oriented canonicalization (3 comps total, not 4!).
    let prems8 = [
        forall(forall(or(
            eq(
                app1(10, CanonicalTerm::Bound(1)),
                app1(11, CanonicalTerm::Bound(1)),
            ),
            eq(
                app1(12, CanonicalTerm::Bound(0)),
                app1(13, CanonicalTerm::Bound(0)),
            ),
        ))),
        forall(forall(or(
            eq(
                app1(14, CanonicalTerm::Bound(1)),
                app1(10, CanonicalTerm::Bound(1)),
            ),
            eq(
                app1(11, CanonicalTerm::Bound(0)),
                app1(10, CanonicalTerm::Bound(0)),
            ),
        ))),
        not(eq(app1(10, a.clone()), app1(11, a.clone()))),
        not(eq(app1(12, b.clone()), app1(13, b.clone()))),
        not(eq(app1(14, a.clone()), app1(10, a.clone()))),
    ];
    let arena8 = run_avatar_kernel_test("Case8", avatar_test_typing(), &prems8, &CanonicalTerm::Falsum)
        .expect("Case 8 symmetric equality component sharing must refute and replay");
    assert_eq!(
        arena8.avatar_comps.len(),
        3,
        "f(x) = g(x) and g(v) = f(v) must share 1 AvatarComp via shape-oriented canonicalization"
    );

    // Case 9: Nested `AvatarSplit` (`Comp(0)` derives a second splittable clause `S(f(u)) ∨ T(f(v))`
    // under conditional support `[+Comp(0)]`!).
    let prems9 = [
        forall(forall(or(
            app1(20, app1(10, CanonicalTerm::Bound(1))),
            app1(21, app1(10, CanonicalTerm::Bound(0))),
        ))),
        forall(forall(or(
            not(app1(20, app1(10, a.clone()))),
            or(
                app1(22, app1(10, CanonicalTerm::Bound(1))),
                app1(23, app1(10, CanonicalTerm::Bound(0))),
            ),
        ))),
        not(app1(21, app1(10, b.clone()))),
        not(app1(22, app1(10, a))),
        not(app1(23, app1(10, b))),
    ];
    let arena9 = run_avatar_kernel_test("Case9", avatar_test_typing(), &prems9, &CanonicalTerm::Falsum)
        .expect("Case 9 nested conditional AvatarSplit must refute and replay");
    assert!(
        arena9
            .clauses
            .iter()
            .filter(|c| matches!(c.origin, StepOrigin::AvatarSplit { .. }))
            .count()
            >= 2,
        "Case 9 must perform at least 2 nested AvatarSplits"
    );
}

#[test]
fn in_loop_avatar_observe_ground_unit_refutes_euf_conflict() {
    use super::super::term::{FoTerm, SymId};
    fixture(true, 64, |pass| {
        let mut branch = Avatar::new();
        let c = |n: u32| FoTerm::constant(SymId(n));
        let eq = |a: u32, b: u32, pos: bool| FoLit {
            positive: pos,
            atom: FoAtom::Eq(c(a), c(b)),
        };
        // Intern `0 = 1`, `1 = 2`, `0 = 2` via two ground disjunctions.
        for lits in [
            vec![eq(0, 1, true), eq(1, 2, true)],
            vec![eq(0, 2, false), eq(3, 4, true)],
        ] {
            let cid = pass.arena.alloc(lits, StepOrigin::GroundEufLemma, 0, 0);
            branch.refresh(&pass.arena);
            assert!(branch.partition(pass, cid).unwrap());
        }
        // Feed derived ground units `0 = 1`, `1 = 2`, `0 ≠ 2`: EUF propagator must refute!
        let mut refuted = false;
        for u in [eq(0, 1, true), eq(1, 2, true), eq(0, 2, false)] {
            let cid = pass.arena.alloc(vec![u], StepOrigin::GroundEufLemma, 0, 0);
            branch.refresh(&pass.arena);
            match branch.observe_ground_unit(pass, cid) {
                Ok(()) => {}
                Err(End::Refuted(empty)) => {
                    assert!(pass.arena.get(empty).is_empty());
                    refuted = true;
                    break;
                }
                Err(other) => panic!("unexpected end: {other:?}"),
            }
        }
        assert!(
            refuted,
            "feeding derived ground units a=b, b=c, a!=c into AVATAR must trigger EUF refutation"
        );
    });
}

#[test]
fn in_loop_avatar_with_sos_urr_and_ext_res_replays_cleanly() {
    use super::super::ordering::{LitSelection, OrderingKind, SymPrecedenceKind};
    use felix_core::{CanonicalTerm, CoreType};
    use std::sync::Arc;

    let a = CanonicalTerm::Global(1);
    let b = CanonicalTerm::Global(2);
    let app1 = |g: u32, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(CanonicalTerm::Global(g)), Arc::new(x))
    };
    let app2 = |g: u32, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::App(
            Arc::new(CanonicalTerm::App(
                Arc::new(CanonicalTerm::Global(g)),
                Arc::new(x),
            )),
            Arc::new(y),
        )
    };
    let not =
        |p: CanonicalTerm<u32>| CanonicalTerm::Imp(Arc::new(p), Arc::new(CanonicalTerm::Falsum));
    let or = |p: CanonicalTerm<u32>, q: CanonicalTerm<u32>| {
        CanonicalTerm::Imp(Arc::new(not(p)), Arc::new(q))
    };
    let eq = |l: CanonicalTerm<u32>, r: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(l), Arc::new(r))
    };
    let forall =
        |body: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(body));

    // 7 background axioms (>= 6 so `sos` activates!) including:
    // - Extensionality axiom `∀x. ∀y. sub(x,y) ∧ sub(y,x) → x = y` (pred 30)
    // - Multi-guard Horn rule `∀x. ∀y. T1(x) ∧ T2(y) → sub(x,y)` (collapsed by URR!)
    // - Background units T1(a), T2(b), T1(b), T2(a), plus an extra split-able dummy axiom.
    // Goal: `a = b` (negated conjecture `a ≠ b` triggers ExtRes + URR + AVATAR + SoS + EqProxy!).
    let raw_prems = [
        forall(forall(or(
            not(app2(30, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0))),
            or(
                not(app2(30, CanonicalTerm::Bound(0), CanonicalTerm::Bound(1))),
                eq(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
            ),
        ))),
        forall(forall(or(
            not(app1(20, CanonicalTerm::Bound(1))),
            or(
                not(app1(21, CanonicalTerm::Bound(0))),
                app2(30, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
            ),
        ))),
        app1(20, a.clone()),
        app1(21, b.clone()),
        app1(20, b.clone()),
        app1(21, a.clone()),
        or(app1(22, a.clone()), app1(23, b.clone())),
    ];
    let mut strategy = StrategySpec::tier1(
        OrderingKind::Kbo,
        LitSelection::Lookahead,
        true,
        true,
        false,
        0,
        20,
        true,
        false,
    );
    strategy.prec_kind = SymPrecedenceKind::Occurrence;
    strategy.use_avatar = true;
    strategy.use_urr = true;
    strategy.ext_res = true;
    strategy.eq_proxy = super::super::search::EqProxyMode::R;
    run_avatar_kernel_test_with_strategy(
        "AvatarSoSUrrExtRes",
        avatar_test_typing(),
        &raw_prems,
        &eq(a, b),
        strategy,
    )
    .expect("AVATAR + SoS + URR + ExtRes + EqProxy must refute and kernel-replay");
}

#[test]
fn in_loop_avatar_with_def_elim_direct_refutation_never_panics_and_replays() {
    use super::super::ordering::{LitSelection, OrderingKind};
    use felix_core::{CanonicalTerm, CoreType};
    use std::sync::Arc;

    let a = CanonicalTerm::Global(1);
    let app1 = |g: u32, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(CanonicalTerm::Global(g)), Arc::new(x))
    };
    let eq = |l: CanonicalTerm<u32>, r: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Set, Arc::new(l), Arc::new(r))
    };
    let iff = |l: CanonicalTerm<u32>, r: CanonicalTerm<u32>| {
        CanonicalTerm::Eq(CoreType::Prop, Arc::new(l), Arc::new(r))
    };
    let forall =
        |body: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(body));

    let mut strategy = StrategySpec::tier1(
        OrderingKind::Kbo,
        LitSelection::Lookahead,
        true,
        true,
        false,
        0,
        20,
        false,
        false,
    );
    strategy.use_avatar = true;
    strategy.use_def_elim = true;

    // 1. Direct FDE refutation under AVATAR: `∀x. f(x) = g(x) |- f(a) = g(a)`
    // (`def_elim` rewrites `f(a) ≠ g(a)` -> `g(a) ≠ g(a)` -> DER -> `□` inside `seed()`!).
    let prems_fde = [forall(eq(
        app1(10, CanonicalTerm::Bound(0)),
        app1(11, CanonicalTerm::Bound(0)),
    ))];
    run_avatar_kernel_test_with_strategy(
        "AvatarDefElimFdeDirect",
        avatar_test_typing(),
        &prems_fde,
        &eq(app1(10, a.clone()), app1(11, a.clone())),
        strategy,
    )
    .expect("AVATAR + def_elim FDE direct refutation must not panic and must kernel-replay");

    // 2. Direct PDE alias/BVE refutation under AVATAR: `∀x. P(x) <=> Q(x), P(a) |- Q(a)`.
    let prems_pde = [
        forall(iff(
            app1(20, CanonicalTerm::Bound(0)),
            app1(21, CanonicalTerm::Bound(0)),
        )),
        app1(20, a.clone()),
    ];
    run_avatar_kernel_test_with_strategy(
        "AvatarDefElimPdeDirect",
        avatar_test_typing(),
        &prems_pde,
        &app1(21, a),
        strategy,
    )
    .expect("AVATAR + def_elim PDE direct refutation must not panic and must kernel-replay");
}

#[test]
fn mixed_one_ground_one_nonground_avatar_split_emits_split_and_replays() {
    use felix_core::{CanonicalTerm, CoreType};
    use std::sync::Arc;

    let app1 = |f: u32, x: CanonicalTerm<u32>| {
        CanonicalTerm::App(Arc::new(CanonicalTerm::Global(f)), Arc::new(x))
    };
    let not = |x: CanonicalTerm<u32>| CanonicalTerm::Not(Arc::new(x));
    let or = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
        CanonicalTerm::Or(Arc::new(x), Arc::new(y))
    };
    let forall = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
    let a = CanonicalTerm::Global(1);
    let b = CanonicalTerm::Global(2);
    let c = CanonicalTerm::Global(3);

    // Case A: 1 ground literal + 1 non-ground component (`P(a) ∨ ∀x. Q(f(x))`), `¬P(a)`, `¬Q(f(b))`.
    // Must split via `StepOrigin::AvatarSplit` into SAT (`P(a) ∨ b_C`), NOT only a passive watcher!
    let prems_a = [
        forall(or(
            app1(20, a.clone()),
            app1(21, app1(10, CanonicalTerm::Bound(0))),
        )),
        not(app1(20, a.clone())),
        not(app1(21, app1(10, b.clone()))),
    ];
    let arena_a = run_avatar_kernel_test(
        "Mixed1G1NG",
        avatar_test_typing(),
        &prems_a,
        &CanonicalTerm::Falsum,
    )
    .expect("1 ground + 1 non-ground AVATAR split must refute and kernel-replay");
    assert_eq!(
        arena_a.avatar_comps.len(),
        1,
        "1 ground + 1 non-ground clause must register 1 AvatarComp"
    );
    assert!(
        arena_a
            .clauses
            .iter()
            .any(|cl| matches!(cl.origin, StepOrigin::AvatarSplit { .. })),
        "1 ground + 1 non-ground clause must emit StepOrigin::AvatarSplit"
    );

    // Case B: Shared non-ground component across TWO `1 ground + 1 non-ground` clauses:
    // `(P(a) ∨ ∀x. Q(f(x)))`, `(P(b) ∨ ∀x. Q(f(x)))`, `(¬P(a) ∨ ¬P(b))`, `¬Q(f(c))`.
    // Both clauses share the single `AvatarComp` SAT var `b_C`, refuting cleanly in 1 refutation of `Q(f(x))`!
    let prems_b = [
        forall(or(
            app1(20, a.clone()),
            app1(21, app1(10, CanonicalTerm::Bound(0))),
        )),
        forall(or(
            app1(20, b.clone()),
            app1(21, app1(10, CanonicalTerm::Bound(0))),
        )),
        or(not(app1(20, a)), not(app1(20, b))),
        not(app1(21, app1(10, c))),
    ];
    let arena_b = run_avatar_kernel_test(
        "MixedShared1G1NG",
        avatar_test_typing(),
        &prems_b,
        &CanonicalTerm::Falsum,
    )
    .expect("shared 1 ground + 1 non-ground AVATAR split must refute and kernel-replay");
    assert_eq!(
        arena_b.avatar_comps.len(),
        1,
        "identical non-ground component across two mixed clauses must share 1 AvatarComp"
    );
    assert!(
        arena_b
            .clauses
            .iter()
            .filter(|cl| matches!(cl.origin, StepOrigin::AvatarSplit { .. }))
            .count()
            >= 2,
        "both mixed clauses must emit StepOrigin::AvatarSplit"
    );
}
