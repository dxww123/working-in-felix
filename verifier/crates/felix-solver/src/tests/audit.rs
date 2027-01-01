//! Engine interactions at the proof, import and search budget boundaries.
use super::*;
use CanonicalTerm as Term;

fn root() -> ProofContext<u32> {
    ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(|_| Some(CoreType::Prop)),
    )
}

fn premises(facts: &[FrozenCheckedCore<u32>]) -> Vec<SolverPremise<'_, u32>> {
    facts
        .iter()
        .map(|fact| SolverPremise {
            name: "given",
            fact,
            source: PremiseSource::Imported,
        })
        .collect()
}

#[test]
fn disjunction_and_equivalence_do_not_leak_partial_derivations() {
    let ctx = root();
    for offset in [0, 97, 10000] {
        let p = Term::Global(offset);
        let q = Term::Global(offset + 1);
        let r = Term::Global(offset + 2);
        for (partial, first, last) in [
            (Term::and(p.clone(), r.clone()), p.clone(), q.clone()),
            (Term::Eq(CoreType::Prop, p.into(), q.clone().into()), q, r),
        ] {
            let facts = [
                check_closed(ctx.global_typing(), &first),
                check_closed(ctx.global_typing(), &last),
            ];
            let premises = premises(&facts);
            for target in [
                Term::or(partial.clone(), last.clone()),
                Term::or(last, partial),
            ] {
                let goal = check_scoped(&ctx, &target);
                let problem = SolverProblem {
                    ctx: &ctx,
                    goal: &goal,
                    premises: &premises,
                    task_mode: SolverTaskMode::Theorem,
                    import_base: 0,
                };
                for cap in [2, 8192] {
                    let mut config = SolverConfig::enabled_default();
                    config.enable_superposition = false;
                    config.budget.max_proof_nodes = cap;
                    let SolveOutcome::Proved(s) = solve(&problem, &config) else {
                        panic!("lost second branch {target:?} with {cap} nodes")
                    };
                    assert_eq!(s.used_premises, [1]);
                    let (used, _, nodes) = s.proof.derivation().dependencies_and_node_count();
                    assert_eq!(
                        used.into_iter().collect::<Vec<_>>(),
                        [felix_kernel::ImportIx(0)]
                    );
                    assert_eq!((s.stats.proof_nodes, nodes), (2, 2));
                    assert_replays(&ctx, &facts[1..], &goal, &s.proof);
                }
            }
        }
    }
}

#[test]
fn irrelevant_negations_and_local_contradictions_have_bounded_direct_cost() {
    let mut ctx = root();
    let goal = check_scoped(&ctx, &Term::Global(0));
    let facts = [goal.close().unwrap()];
    let premises = premises(&facts);
    for n in 1..=2048 {
        ctx = ctx.extend_hypothesis(check_scoped(&ctx, &Term::not(Term::Global(n))));
        if !matches!(n, 127 | 128 | 512 | 2048) {
            continue;
        }
        let config = SolverConfig::enabled_default();
        let problem = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &premises,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let SolveOutcome::Proved(s) = solve(&problem, &config) else {
            panic!("lost direct proof with {n} negatives")
        };
        assert_eq!(s.engine, "direct");
        assert_eq!(s.used_premises, [0]);
        assert_eq!(s.stats.work_used, n as usize + 1);
        assert_replays(&ctx, &facts, &goal, &s.proof);
        let local = ctx.extend_hypothesis(check_scoped(&ctx, &Term::Global(n)));
        let SolveOutcome::Proved(s) = solve(
            &SolverProblem {
                ctx: &local,
                ..problem
            },
            &config,
        ) else {
            panic!("lost local contradiction")
        };
        assert_eq!(s.engine, "direct");
        assert!(s.used_premises.is_empty());
        assert_eq!(s.stats.work_used, n as usize + 1);
        assert_replays(&local, &[], &goal, &s.proof);
    }
}

#[test]
fn declined_work_is_not_charged_and_extreme_caps_do_not_wrap() {
    let ctx = root();
    let goal = check_scoped(&ctx, &Term::Global(2));
    let facts = [
        check_closed(ctx.global_typing(), &Term::Global(1)),
        goal.close().unwrap(),
    ];
    let premises = premises(&facts);
    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &premises,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut config = SolverConfig::enabled_default();
    for cap in [0, 1] {
        config.budget.max_work = cap;
        let SolveOutcome::Incomplete { reason, stats } = solve(&problem, &config) else {
            panic!("unexpected success")
        };
        assert_eq!(reason, IncompleteReason::BudgetExhausted);
        assert_eq!(stats.work_used, cap);
    }
    config.budget.max_work = usize::MAX;
    let short = SolverProblem {
        premises: &premises[..1],
        ..problem
    };
    assert!(matches!(
        solve(&short, &config),
        SolveOutcome::Incomplete { .. }
    ));
    let SolveOutcome::Proved(s) = solve(&problem, &config) else {
        panic!("lost direct proof")
    };
    assert_eq!(s.stats.work_used, 2);
    assert_replays(&ctx, &facts[1..], &goal, &s.proof);
}

#[test]
fn overflowing_import_offset_cannot_create_or_alias_a_slot() {
    let ctx = root();
    let facts = [1, 2].map(|id| check_closed(ctx.global_typing(), &Term::Global(id)));
    let table = premises(&facts);
    let mut rec = ProofReconstructor::new(&ctx, &table, usize::MAX - 1, 4);
    let first = rec.use_premise(0).unwrap();
    assert!(rec.use_premise(1).is_err());
    let (deps, _, _) = first.derivation().dependencies_and_node_count();
    assert_eq!(
        deps.into_iter().collect::<Vec<_>>(),
        [felix_kernel::ImportIx(usize::MAX - 1)]
    );
    assert_eq!(rec.into_used_premises(), [0]);
}

#[test]
fn compact_view_keeps_a_two_link_chain_and_original_positions() {
    use crate::{
        engines::BudgetTracker,
        relevance::wide::{attempt, Projection},
        SolveStats,
    };
    let ctx = root();
    let fact = |t| check_closed(ctx.global_typing(), &t);
    for n in [32, 127, 512] {
        let mut facts: Vec<_> = (0..n).map(|i| fact(Term::Global(100 + i))).collect();
        facts[3] = fact(Term::Imp(Term::Global(1).into(), Term::Global(2).into()));
        facts[n as usize - 1] = fact(Term::Global(1));
        let table = premises(&facts);
        let goal = check_scoped(&ctx, &Term::Global(2));
        let problem = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &table,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let mut budget = BudgetTracker::new_tier2(SolverBudget::default());
        let before = budget.remaining_work();
        let mut stats = SolveStats::default();
        let plan = Projection::select(table.len(), budget.max_clauses(), false).unwrap();
        assert_eq!(plan, Projection::Compact);
        let proof = attempt(plan, &problem, &mut budget, 4096, &mut stats).unwrap();
        assert_eq!(stats.work_used, before - budget.remaining_work());
        assert!(stats.work_used >= table.len());
        let imports: Vec<_> = proof
            .used_premises
            .iter()
            .map(|&i| table[i].fact.clone())
            .collect();
        assert_eq!(imports.len(), 2);
        assert!(proof.used_premises.contains(&3));
        assert!(proof.used_premises.contains(&(table.len() - 1)));
        assert_replays(&ctx, &imports, &goal, &proof.proof);
    }
    assert_eq!(Projection::select(63, 512, true), None);
    assert_eq!(
        Projection::select(511, 512, true),
        Some(Projection::CompactHigher)
    );
    assert_eq!(
        Projection::select(513, 512, true),
        Some(Projection::Oversized)
    );
}

#[test]
fn wide_theories_keep_only_reachable_slots_and_bill_the_scan() {
    use crate::{engines::BudgetTracker, relevance::wide, SolveStats};
    let ctx = root();
    for (n, id, reverse) in [(4096, 17, false), (10_240, 701, true)] {
        let fact = |t| check_closed(ctx.global_typing(), &t);
        let mut facts: Vec<_> = (0..n).map(|i| fact(Term::Global(i + 10_000))).collect();
        let mut chain = vec![fact(Term::Global(id))];
        for i in id..id + 4 {
            chain.push(fact(Term::Imp(
                Term::Global(i).into(),
                Term::Global(i + 1).into(),
            )));
        }
        let goal = check_scoped(&ctx, &Term::Global(id + 4));
        for (i, rule) in chain.iter().enumerate() {
            facts.insert(i * (n as usize / 5) + 1, rule.clone());
        }
        if reverse {
            facts.reverse();
        }
        let mut table = premises(&facts);
        for missing in [false, true] {
            if missing {
                table.retain(|row| row.fact != &chain[2]);
            }
            let problem = SolverProblem {
                ctx: &ctx,
                goal: &goal,
                premises: &table,
                task_mode: SolverTaskMode::Theorem,
                import_base: 1,
            };
            for scan_only in [true, false] {
                // Leave insufficient credit for a complete traversal in the
                // first attempt. No partial index can authorize a proof.
                let units = if scan_only { table.len() + 2 } else { 32_768 };
                let mut budget = BudgetTracker::new_tier2(SolverBudget {
                    max_work: units * 4,
                    ..Default::default()
                });
                let mut stats = SolveStats::default();
                let proof = wide::attempt(
                    wide::Projection::Oversized,
                    &problem,
                    &mut budget,
                    4096,
                    &mut stats,
                );
                assert_eq!(stats.work_used, units * 4 - budget.remaining_work());
                if scan_only {
                    assert_eq!(stats.work_used, units);
                }
                if missing || scan_only {
                    assert!(proof.is_none());
                    continue;
                }
                let proof = proof.expect("connected chain");
                assert!(stats.work_used > table.len() && stats.work_used < 2 * table.len());
                assert_eq!(proof.used_premises.len(), chain.len());
                let mut imports = vec![fact(Term::Truth)];
                imports.extend(proof.used_premises.iter().map(|&i| table[i].fact.clone()));
                assert!(chain.iter().all(|rule| imports.contains(rule)));
                assert_replays(&ctx, &imports, &goal, &proof.proof);
                let mut config = only_engine_config("superposition");
                config.tier2.enabled = true;
                let SolveOutcome::Proved(actual) = solve(&problem, &config) else {
                    panic!("wide projection was not reached")
                };
                assert_eq!(actual.used_premises, proof.used_premises);
                assert_replays(&ctx, &imports, &goal, &actual.proof);
            }
        }
    }
}

#[test]
fn compact_higher_drops_unused_ho_axiom_and_restores_original_premise_slots() {
    use crate::{
        engines::BudgetTracker,
        relevance::wide::{attempt, Projection},
        SolveStats,
    };
    let s2o = CoreType::arrow(CoreType::Set, CoreType::Prop);
    let eps_ty = CoreType::arrow(s2o.clone(), CoreType::Set);
    let eps_c = eps_ty.clone();
    let gt = GlobalTyping::from_lookup(move |id| match *id {
        50 => Some(eps_c.clone()), // eps : (Set -> Prop) -> Set
        _ => Some(CoreType::Prop),
    });
    let ctx = ProofContext::root(checked_foundation().expect("foundation"), gt);
    let fact = |t| check_closed(ctx.global_typing(), &t);

    let mut facts: Vec<_> = (0..70u32).map(|i| fact(Term::Global(100 + i))).collect();
    // Unused HO Hilbert choice axiom at slot 0 makes `has_ho_features == true`!
    let eps_ax = Term::Forall(
        s2o,
        Term::Imp(
            Term::Exists(
                CoreType::Set,
                Term::App(Term::Bound(1).into(), Term::Bound(0).into()).into(),
            )
            .into(),
            Term::App(
                Term::Bound(0).into(),
                Term::App(Term::Global(50).into(), Term::Bound(0).into()).into(),
            )
            .into(),
        )
        .into(),
    );
    facts[0] = fact(eps_ax);
    facts[5] = fact(Term::Imp(Term::Global(1).into(), Term::Global(2).into()));
    facts[68] = fact(Term::Global(1));

    let table = premises(&facts);
    let goal = check_scoped(&ctx, &Term::Global(2));
    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &table,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert!(crate::engines::ho_reduce::has_ho_features(&problem));
    let mut budget = BudgetTracker::new_tier2(SolverBudget::default());
    let plan = Projection::select(table.len(), budget.max_clauses(), true).unwrap();
    assert_eq!(plan, Projection::CompactHigher);
    let mut stats = SolveStats::default();
    let proof = attempt(plan, &problem, &mut budget, 4096, &mut stats)
        .expect("CompactHigher SInE must drop unused HO axiom and solve FO chain");
    assert_eq!(proof.used_premises.len(), 2);
    assert!(proof.used_premises.contains(&5));
    assert!(proof.used_premises.contains(&68));
    assert!(!proof.used_premises.contains(&0));
    let imports: Vec<_> = proof
        .used_premises
        .iter()
        .map(|&i| table[i].fact.clone())
        .collect();
    assert_replays(&ctx, &imports, &goal, &proof.proof);
}
