//! Library-independent exercises for the focused passes. All successes are
//! checked with the original hypotheses and the reported import order.
use super::*;
use crate::{
    engines::{positive, BudgetTracker},
    strategy::{local_definitions, Pass},
    SolveStats,
};
use CanonicalTerm::{And, Bound, Eq, Exists, Forall, Global, Lam, Truth};

#[test]
fn positive_expansion_is_indexed_by_symbol_and_requires_its_rule() {
    for (id, noise, reverse) in [(30, 0, false), (59, 1024, true), (101, 1024, false)] {
        let gt = GlobalTyping::from_lookup(|_: &u32| {
            Some(CoreType::arrow(CoreType::Set, CoreType::Prop))
        });
        let ctx = ProofContext::root(checked_foundation().unwrap(), gt.clone());
        let rule = |predicate| {
            check_closed(
                &gt,
                &Forall(
                    CoreType::Set,
                    Eq(
                        CoreType::Prop,
                        app1(predicate, Bound(0)).into(),
                        Exists(
                            CoreType::Set,
                            And(app1(id + 1, Bound(1)).into(), app1(id + 2, Bound(0)).into())
                                .into(),
                        )
                        .into(),
                    )
                    .into(),
                ),
            )
        };
        let mut facts = (0..noise).map(|i| rule(i + 1000)).collect::<Vec<_>>();
        facts.push(rule(id));
        if reverse {
            facts.reverse();
        }
        let goal = ctx
            .scoped_term(&Forall(
                CoreType::Set,
                Eq(
                    CoreType::Prop,
                    app1(id, Bound(0)).into(),
                    Exists(
                        CoreType::Set,
                        And(app1(id + 2, Bound(0)).into(), app1(id + 1, Bound(1)).into()).into(),
                    )
                    .into(),
                )
                .into(),
            ))
            .unwrap();
        let expected = rule(id);
        for missing in [false, true] {
            let premises = facts
                .iter()
                .filter(|p| !missing || **p != expected)
                .map(|fact| SolverPremise {
                    name: if reverse { "aux_select_0" } else { "fixture" },
                    fact,
                    source: PremiseSource::Imported,
                })
                .collect::<Vec<_>>();
            let problem = SolverProblem {
                ctx: &ctx,
                goal: &goal,
                premises: &premises,
                task_mode: SolverTaskMode::Theorem,
                import_base: 0,
            };
            let mut budget = BudgetTracker::new(SolverBudget::default());
            let mut totals = SolveStats::default();
            let result = Pass {
                name: positive::ENGINE_NAME,
                run: positive::run,
                cap: 4096,
            }
            .try_proof(&problem, &mut budget, 4096, &mut totals);
            if missing {
                assert!(result.is_err());
                continue;
            }
            let solved = result.unwrap();
            assert_eq!(
                solved.used_premises,
                vec![if reverse { 0 } else { noise as usize }]
            );
            assert_replays(&ctx, &[rule(id)], &goal, &solved.proof);
            // One index build. Each subsequent fact lookup sees a single rule.
            assert!(totals.work_used <= noise as usize + 128, "{totals:?}");
        }
    }
}

#[test]
fn local_equations_are_restored_across_interleaved_hypotheses() {
    for (predicate, f, reverse) in [(35, 20, false), (36, 21, true)] {
        let root = ProofContext::root(checked_foundation().unwrap(), rich_typing())
            .extend_binder(CoreType::Set)
            .extend_binder(CoreType::Set);
        let mut terms = [
            Truth,
            app2(predicate, Bound(0), Bound(1)),
            Global(10),
            eq_set(Bound(1), app1(f, Bound(0))),
            Global(11),
        ];
        if reverse {
            terms.reverse();
        }
        let ctx = terms
            .iter()
            .fold(root, |c, t| c.extend_hypothesis(c.scoped_term(t).unwrap()));
        let goal = ctx
            .scoped_term(&app2(predicate, Bound(0), app1(f, Bound(0))))
            .unwrap();
        let problem = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &[],
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let attempt = |limit| {
            let mut budget = BudgetTracker::new_tier2(SolverBudget::default());
            local_definitions::attempt(&problem, &mut budget, limit, &mut SolveStats::default())
        };
        let proof = attempt(4096).unwrap();
        assert_replays(&ctx, &[], &goal, &proof.proof);
        assert!(attempt(5).is_none());
    }
}

#[test]
fn opaque_definitions_map_proofs_to_original_slots() {
    for (id, reverse) in [(20, false), (21, true)] {
        let gt = rich_typing();
        let ctx = ProofContext::root(checked_foundation().unwrap(), gt.clone());
        let alias = check_closed(
            &gt,
            &Eq(
                CoreType::arrow(CoreType::Set, CoreType::Set),
                Global(id).into(),
                Lam(CoreType::Set, Bound(0).into()).into(),
            ),
        );
        let equation = eq_set(app1(id, Global(1)), Global(1));
        let law = check_closed(&gt, &equation);
        let goal = ctx.scoped_term(&equation).unwrap();
        let mut premises = [
            SolverPremise {
                name: "def",
                fact: &alias,
                source: PremiseSource::Imported,
            },
            SolverPremise {
                name: "law",
                fact: &law,
                source: PremiseSource::Imported,
            },
        ];
        if reverse {
            premises.reverse();
        }
        let problem = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &premises,
            task_mode: SolverTaskMode::Theorem,
            import_base: 1,
        };
        let mut budget = BudgetTracker::new_tier2(SolverBudget::default());
        let proof =
            crate::strategy::opaque_heads(&problem, &mut budget, 4096, &mut SolveStats::default())
                .unwrap();
        assert_eq!(proof.used_premises, vec![usize::from(!reverse)]);
        assert_replays(&ctx, &[check_closed(&gt, &Truth), law], &goal, &proof.proof);
    }
}

#[test]
fn universal_guard_needs_a_proved_projection() {
    use CanonicalTerm::Imp;
    let gt = rich_typing();
    let root = ProofContext::root(checked_foundation().unwrap(), gt.clone());
    let equation = |x: CanonicalTerm<u32>| eq_set(app1(20, x.clone()), app1(21, x));
    let condition = Forall(
        CoreType::Set,
        Imp(app1(30, Bound(0)).into(), app1(31, Bound(0)).into()).into(),
    );
    let law = check_closed(
        &gt,
        &Forall(
            CoreType::Set,
            Imp(condition.clone().into(), equation(Bound(0)).into()).into(),
        ),
    );
    let projected = check_closed(
        &gt,
        &Imp(
            Global(10).into(),
            And(Global(11).into(), condition.into()).into(),
        ),
    );
    let rules = [&law, &projected].map(|fact| SolverPremise {
        name: "anonymous",
        source: PremiseSource::Imported,
        fact,
    });
    for local in [10, 12] {
        let ctx = root.extend_hypothesis(root.scoped_term(&Global(local)).unwrap());
        let goal = ctx.scoped_term(&equation(Global(2))).unwrap();
        let task = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &rules,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let result = solve(&task, &only_engine_config("prop_inst"));
        if local == 12 {
            assert!(matches!(result, SolveOutcome::Incomplete { .. }));
        } else {
            let SolveOutcome::Proved(solved) = result else {
                panic!("missing guarded projection");
            };
            let imports = solved
                .used_premises
                .iter()
                .map(|&i| rules[i].fact.clone())
                .collect::<Vec<_>>();
            assert_replays(&ctx, &imports, &goal, &solved.proof);
        }
    }
}

#[test]
fn evaluation_chain_instantiates_actual_lambdas_and_requires_the_domain_guard() {
    use CanonicalTerm as T;
    use CoreType::{Prop, Set};
    for offset in [40_u32, 804] {
        let ty = GlobalTyping::from_lookup(move |id: &u32| {
            Some(match id.checked_sub(offset)? {
                0 => CoreType::arrow(CoreType::arrow(Set, Set), Set),
                1 => CoreType::arrow(Set, CoreType::arrow(Set, Set)),
                2 | 3 => CoreType::arrow(Set, Set),
                4 => CoreType::arrow(Set, Prop),
                _ => Set,
            })
        });
        let ctx = ProofContext::root(checked_foundation().unwrap(), ty.clone());
        let eq = |l: T<u32>, r: T<u32>| Eq(Set, l.into(), r.into());
        let input = Global(offset + 5);
        let object = Global(offset + 6);
        let guard = |x| app1(offset + 4, x);
        let encode = |x| app1(offset, x);
        let eval = |f, x| app2(offset + 1, f, x);
        let transform = |x| app1(offset + 3, app1(offset + 2, x));
        let rule = check_closed(
            &ty,
            &T::forall(
                CoreType::arrow(Set, Set),
                T::forall(
                    Set,
                    T::imp(
                        guard(Bound(0)),
                        eq(eval(encode(Bound(1)), Bound(0)), T::app(Bound(1), Bound(0))),
                    ),
                ),
            ),
        );
        let def = eq(object.clone(), encode(Lam(Set, transform(Bound(0)).into())));
        let mut facts = [rule, check_closed(&ty, &T::Truth)];
        if offset == 40 {
            facts.reverse();
        }
        let premises: Vec<_> = facts
            .iter()
            .map(|fact| SolverPremise {
                name: "anonymous",
                fact,
                source: PremiseSource::Imported,
            })
            .collect();
        for has_guard in [false, true] {
            let mut inner = ctx.extend_hypothesis(ctx.scoped_term(&def).unwrap());
            if has_guard {
                inner = inner.extend_hypothesis(inner.scoped_term(&guard(input.clone())).unwrap());
            }
            let goal = inner
                .scoped_term(&eq(
                    eval(object.clone(), input.clone()),
                    transform(input.clone()),
                ))
                .unwrap();
            let problem = SolverProblem {
                ctx: &inner,
                goal: &goal,
                premises: &premises,
                task_mode: SolverTaskMode::Theorem,
                import_base: 0,
            };
            let mut budget = BudgetTracker::new(SolverBudget::default());
            let mut totals = SolveStats::default();
            let result = Pass {
                name: "ho_reduce",
                run: crate::engines::ho_reduce::run,
                cap: 4096,
            }
            .try_proof(&problem, &mut budget, 4096, &mut totals);
            if !has_guard {
                assert!(result.is_err());
                continue;
            }
            let solved = result.unwrap();
            let used = solved
                .used_premises
                .iter()
                .map(|&i| facts[i].clone())
                .collect::<Vec<_>>();
            assert_eq!(used.len(), 1);
            assert_replays(&inner, &used, &goal, &solved.proof);
        }
    }
}

#[test]
fn large_imports_find_a_two_step_chain_and_restore_the_original_slots() {
    use crate::relevance::sparse_instantiation;
    use CoreType::{Prop, Set};
    for (base, noise, reverse) in [(12, 128, false), (73, 1024, true), (3, 2048, false)] {
        let gt = GlobalTyping::from_lookup(|id: &u32| {
            Some(if *id == 0 {
                Set
            } else {
                CoreType::arrow(Set, Prop)
            })
        });
        let ctx = ProofContext::root(checked_foundation().unwrap(), gt.clone());
        let rule = |a, b| {
            check_closed(
                &gt,
                &CanonicalTerm::forall(
                    Set,
                    CanonicalTerm::imp(app1(a, Bound(0)), app1(b, Bound(0))),
                ),
            )
        };
        let mut facts: Vec<_> = (0..noise).map(|i| rule(4000 + i, 4001 + i)).collect();
        facts.insert(noise as usize / 2, rule(base, base + 1));
        facts.push(rule(base + 1, base + 2));
        if reverse {
            facts.reverse();
        }
        let ctx = ctx.extend_hypothesis(ctx.scoped_term(&app1(base, Global(0))).unwrap());
        let goal = ctx.scoped_term(&app1(base + 2, Global(0))).unwrap();
        for omit in [true, false] {
            let missing = rule(base, base + 1);
            let premises: Vec<_> = facts
                .iter()
                .filter(|f| !omit || **f != missing)
                .map(|fact| SolverPremise {
                    name: "same",
                    source: PremiseSource::Imported,
                    fact,
                })
                .collect();
            let problem = SolverProblem {
                ctx: &ctx,
                goal: &goal,
                premises: &premises,
                task_mode: SolverTaskMode::Theorem,
                import_base: 0,
            };
            let mut budget = BudgetTracker::new(SolverBudget::default());
            let before = budget.remaining_work();
            let mut totals = SolveStats::default();
            let result = sparse_instantiation(&problem, &mut budget, 4096, &mut totals);
            assert_eq!(totals.work_used, before - budget.remaining_work());
            // Exercise the public dispatcher too. A successful isolated pass
            // is insufficient if earlier engines consume the entire budget.
            let dispatched = solve(&problem, &SolverConfig::enabled_default());
            if omit {
                assert!(result.is_none());
                assert!(matches!(dispatched, SolveOutcome::Incomplete { .. }));
                continue;
            }
            let solved = result.expect("two connected rules");
            let imports = solved
                .used_premises
                .iter()
                .map(|&i| premises[i].fact.clone())
                .collect::<Vec<_>>();
            assert_eq!(imports.len(), 2);
            assert_replays(&ctx, &imports, &goal, &solved.proof);
            assert!(totals.work_used <= noise as usize + 512, "{totals:?}");
            let SolveOutcome::Proved(proof) = dispatched else {
                panic!("default solver missed the chain with {noise} unrelated premises");
            };
            let used = proof
                .used_premises
                .iter()
                .map(|&i| premises[i].fact.clone())
                .collect::<Vec<_>>();
            assert_eq!(used.len(), 2);
            assert_replays(&ctx, &used, &goal, &proof.proof);
        }
    }
}
