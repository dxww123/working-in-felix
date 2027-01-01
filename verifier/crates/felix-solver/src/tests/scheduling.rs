use super::*;
use crate::engines::{BudgetTracker, EngineResult};
use crate::{RejectionReason, SolveStats};
use std::sync::atomic::{AtomicUsize, Ordering};
use CanonicalTerm as Term;

fn imported(fact: &FrozenCheckedCore<u32>) -> SolverPremise<'_, u32> {
    SolverPremise {
        name: "row",
        fact,
        source: PremiseSource::Imported,
    }
}

#[test]
fn compact_retry_borrows_only_its_share_and_propagates_rejection() {
    let limits = SolverBudget {
        max_work: 40,
        max_clauses: 12,
        max_proof_nodes: 128,
    };
    let mut parent = BudgetTracker::new_tier2(limits);
    let mut retry = parent.compact_retry(SolverBudget {
        max_work: 16,
        max_clauses: 4,
        ..limits
    });
    assert!(retry.is_compact() && !retry.is_tier2());
    assert!(retry.with_work_cap(2).is_compact());
    assert_eq!(retry.max_clauses(), 4);
    let cap = retry.remaining_work();
    assert_eq!(cap, 16);
    assert!(retry.consume_work(7));
    let reason = retry.reject(RejectionReason::GoalMismatch);
    assert_eq!(parent.settle(cap, &retry), 7);
    assert_eq!(parent.remaining_work(), 33);
    assert_eq!(parent.rejection(), Some(reason));
    assert!(parent.is_tier2() && !parent.is_compact());
    assert_eq!(parent.max_clauses(), 12);
}

#[test]
fn splitting_prepays_a_context_before_using_the_last_assumption() {
    let root = ProofContext::root(checked_foundation().unwrap(), test_typing());
    let premise = check_scoped(&root, &Term::Global(4));
    let ctx = ProofContext::scoped(
        root.foundation().clone(),
        root.global_typing().clone(),
        root.types().clone(),
        vec![premise; 1_024],
    );
    let goal = check_scoped(&ctx, &Term::Global(4));
    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &[],
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    for work in [1, 32, 4096] {
        let mut budget = BudgetTracker::new(SolverBudget {
            max_work: work,
            ..Default::default()
        });
        let mut rec = crate::ProofReconstructor::new(&ctx, &[], 0, 256);
        let outcome = crate::engines::goal_split::run(&problem, &mut budget, &mut rec);
        let used = work - budget.remaining_work();
        if work <= 32 {
            assert!(
                matches!(outcome,EngineResult::Incomplete{reason:IncompleteReason::BudgetExhausted,work_used,..} if work_used==work)
            );
            assert_eq!(rec.proof_nodes(), 0);
        } else {
            let EngineResult::Proved {
                proof, work_used, ..
            } = outcome
            else {
                panic!("no leaf proof")
            };
            assert_eq!(work_used, used);
            assert!(used > 32);
            assert_replays(&ctx, &[], &goal, &proof);
        }
    }
}

#[test]
fn interrupted_direct_pass_reaches_arbitrary_slots_only_with_a_paid_retry() {
    let ctx = ProofContext::root(checked_foundation().unwrap(), test_typing());
    let noise = check_closed(ctx.global_typing(), &Term::Global(4));
    let target = check_closed(ctx.global_typing(), &Term::Global(5));
    let goal = check_scoped(&ctx, target.term());
    let standard = SolverConfig::enabled_default();
    let cap = standard.budget.max_work;
    assert_eq!(cap, 16_384);
    let mut state = 123_456_789u32;
    for len in [cap, cap + 1, cap * 2 + 19] {
        let mut table = vec![imported(&noise); len];
        for k in 0..6 {
            state = state.wrapping_mul(1664525).wrapping_add(1013904223);
            let ix = if k == 0 {
                len - 1
            } else {
                state as usize % len
            };
            table[ix] = imported(&target);
            let problem = SolverProblem {
                ctx: &ctx,
                goal: &goal,
                premises: &table,
                task_mode: SolverTaskMode::Theorem,
                import_base: 1,
            };
            let SolveOutcome::Proved(proof) = solve(&problem, &standard) else {
                panic!("lost original slot {ix}/{len}")
            };
            assert_eq!(proof.used_premises, [ix]);
            assert_eq!(proof.engine, "direct");
            assert_replays(&ctx, &[noise.clone(), target.clone()], &goal, &proof.proof);
            if ix < cap {
                assert_eq!(proof.stats.work_used, ix + 1);
            } else {
                assert!(proof.stats.work_used > cap + ix + 1);
                for disable_tier in [true, false] {
                    let mut config = standard;
                    if disable_tier {
                        config.tier2.enabled = false;
                    } else {
                        config.enable_superposition = false;
                    }
                    let SolveOutcome::Incomplete { reason, stats } = solve(&problem, &config)
                    else {
                        panic!("disabled tier was reached")
                    };
                    assert_eq!(reason, IncompleteReason::BudgetExhausted);
                    assert_eq!(stats.work_used, cap);
                }
            }
            table[ix] = imported(&noise);
        }
    }
}

fn repeated(n: usize, leaf: u32) -> Term<u32> {
    let mut t = Term::Global(leaf);
    for _ in 0..n {
        let pair = Arc::new(t);
        t = Term::Eq(CoreType::Prop, pair.clone(), pair);
    }
    t
}

#[test]
fn shared_graph_is_inspected_by_edges_and_unfinished_analysis_stays_unknown() {
    let queries = Arc::new(AtomicUsize::new(0));
    let tally = queries.clone();
    let ctx = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(move |_| {
            tally.fetch_add(1, Ordering::Relaxed);
            Some(CoreType::Prop)
        }),
    );
    for height in [8, 12, 16, 20, 32, 64] {
        let goal = check_scoped(&ctx, &repeated(height, 4));
        let problem = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &[],
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        queries.store(0, Ordering::Relaxed);
        let mut config = only_engine_config("superposition");
        config.budget.max_work = 1;
        let SolveOutcome::Incomplete { stats, .. } = solve(&problem, &config) else {
            panic!("unexpected proof")
        };
        assert_eq!(stats.work_used, 1);
        assert!(queries.load(Ordering::Relaxed) <= 8 * (height * 3 + 1));
        let mut budget = BudgetTracker::new(config.budget);
        if height >= 16 {
            assert_eq!(crate::dag::classify(&problem, &mut budget), None);
        }
        let mut budget = BudgetTracker::new(SolverBudget::default());
        queries.store(0, Ordering::Relaxed);
        assert_eq!(crate::dag::classify(&problem, &mut budget), Some(false));
        assert_eq!(queries.load(Ordering::Relaxed), 1);
    }
}

#[test]
fn matching_different_allocations_is_bounded_even_under_a_shared_equivalence() {
    let ctx = ProofContext::root(checked_foundation().unwrap(), test_typing());
    let goal = check_scoped(&ctx, &Term::not(repeated(40, 4)));
    let fact = check_closed(ctx.global_typing(), &Term::not(repeated(40, 4)));
    let rows = [imported(&fact)];
    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &rows,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut cfg = only_engine_config("direct");
    cfg.budget.max_work = 1;
    assert!(matches!(
        solve(&problem, &cfg),
        SolveOutcome::Incomplete {
            reason: IncompleteReason::BudgetExhausted,
            ..
        }
    ));
    cfg.budget.max_work = 16;
    let SolveOutcome::Proved(s) = solve(&problem, &cfg) else {
        panic!("DAG match failed")
    };
    assert!(s.stats.work_used > 1);
    assert_replays(&ctx, &[fact], &goal, &s.proof);
}

#[test]
fn substitution_memo_keeps_distinct_binder_depths_and_equal_sibling_edges() {
    let leaf = Arc::new(Term::<u32>::Bound(3));
    let pair = Arc::new(Term::And(leaf.clone(), leaf.clone()));
    let t = Term::And(pair, Arc::new(Term::Forall(CoreType::Set, leaf)));
    let mut seen = Vec::new();
    let replaced = crate::dag::scoped_replace(&t, 0, |term, d| {
        if matches!(term, Term::Bound(3)) {
            seen.push(d);
            Ok(Some(Term::Bound(d)))
        } else {
            Ok(None)
        }
    })
    .unwrap();
    assert_eq!(seen, [0, 1]);
    let Term::And(pair, body) = &replaced else {
        panic!()
    };
    let Term::And(a, b) = pair.as_ref() else {
        panic!()
    };
    assert!(Arc::ptr_eq(a, b));
    assert_eq!(a.as_ref(), &Term::Bound(0));
    assert_eq!(
        body.as_ref(),
        &Term::Forall(CoreType::Set, Term::Bound(1).into())
    );
    assert!(crate::dag::scoped_replace(&t, 0, |_, _| Err(())).is_none());
}

#[test]
fn a_declined_or_rejected_candidate_cannot_hide_behind_a_child_budget() {
    for why in [
        RejectionReason::Kernel,
        RejectionReason::Premise,
        RejectionReason::GoalMismatch,
    ] {
        let mut budget = BudgetTracker::new(SolverBudget::default());
        let before = budget.remaining_work();
        let result: EngineResult<u32> = budget.run_capped(10, |child| {
            assert!(child.consume_work(4));
            child.reject(why);
            EngineResult::Incomplete {
                reason: IncompleteReason::Saturated,
                work_used: 3,
                clauses_generated: 2,
            }
        });
        assert!(
            matches!(result,EngineResult::Incomplete{reason:IncompleteReason::Rejected(r),work_used:4,clauses_generated:2} if r==why)
        );
        let _: EngineResult<u32> =
            budget.run_capped(10, |_| panic!("integrity failure must stop dispatch"));
        assert_eq!(budget.remaining_work(), before - 4);
    }
    let ctx = ProofContext::root(checked_foundation().unwrap(), test_typing());
    let goal = check_scoped(&ctx, &Term::Global(4));
    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &[],
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let pass = crate::strategy::Pass {
        name: "different conclusion",
        cap: 1,
        run: |p, _, rec| EngineResult::Proved {
            proof: rec.prove_truth_in(p.ctx).unwrap(),
            work_used: 1,
            clauses_generated: 0,
        },
    };
    let mut budget = BudgetTracker::new(SolverBudget::default());
    let mut totals = SolveStats::default();
    assert!(matches!(
        pass.try_proof(&problem, &mut budget, 8, &mut totals),
        Err(IncompleteReason::Rejected(RejectionReason::GoalMismatch))
    ));
    assert_eq!(totals.work_used, 1);
}
