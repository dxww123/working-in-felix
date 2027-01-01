//! Regressions for proof-producing congruence and bounded rewriting.
use super::*;
use crate::{PremiseSource, RejectionReason, SolverBudget, SolverTaskMode};
use felix_core::{checked_foundation, FrozenCheckedCore, GlobalTyping};
use felix_kernel::replay_derivation;
use std::sync::Arc;
use CoreType::{Prop, Set};
type T = CanonicalTerm<u32>;

#[test]
fn symmetric_predicates_replay_below_an_application_and_disequality() {
    let predicate = CoreType::arrow(Set, Prop);
    let globals = GlobalTyping::from_lookup(|g: &u32| {
        Some(match g {
            0 => CoreType::arrow(CoreType::arrow(Set, Prop), Set),
            1 | 2 => CoreType::arrow(Set, Prop),
            _ => Set,
        })
    });
    let root = ProofContext::root(checked_foundation().unwrap(), globals);
    let app = |g, x| T::app(T::Global(g), x);
    let p = app(1, T::Bound(0));
    let q = app(2, T::Bound(0));
    let lam = |body| T::Lam(Set, Arc::new(body));
    for (a, b) in [
        (T::and(p.clone(), q.clone()), T::and(q.clone(), p.clone())),
        (
            T::Or(Arc::new(p.clone()), Arc::new(q.clone())),
            T::Or(Arc::new(q.clone()), Arc::new(p.clone())),
        ),
        (
            T::eq_term(Set, T::Bound(0), T::Global(3)),
            T::eq_term(Set, T::Global(3), T::Bound(0)),
        ),
    ] {
        let left = lam(a);
        let right = lam(b);
        for (l, r) in [(&left, &right), (&right, &left)] {
            let target = T::eq_term(predicate.clone(), l.clone(), r.clone());
            assert_eq!(check(&root, target, &[], 256).0, Ok(vec![]));
            let given = closed(&root, T::eq_term(Set, app(0, l.clone()), T::Global(4)));
            let denied = closed(
                &root,
                T::Not(Arc::new(T::eq_term(Set, T::Global(4), app(0, r.clone())))),
            );
            let inputs = [imported(&given), imported(&denied)];
            let (result, cost) = check(&root, T::Falsum, &inputs, 256);
            assert_eq!(result.unwrap().len(), 2);
            assert!(check(&root, T::Falsum, &inputs, cost - 1).0.is_err());
            assert!(check(&root, T::Falsum, &inputs[1..], 256).0.is_err());
        }
    }
}

#[test]
fn symmetric_predicates_keep_free_indices_and_connectives_distinct() {
    let outer = context().extend_binder(Set);
    let lam = |body| T::Lam(Set, Arc::new(body));
    let p = |i| T::app(T::Global(4), T::Bound(i));
    let eq = |a, b| T::eq_term(CoreType::arrow(Set, Prop), lam(a), lam(b));
    let a = T::and(p(0), p(1));
    let b = T::and(p(1), p(0));
    assert!(check(&outer, eq(a.clone(), b), &[], 256).0.is_ok());
    for goal in [
        eq(a.clone(), T::and(p(0), p(0))),
        eq(a, T::Or(Arc::new(p(1)), Arc::new(p(0)))),
        eq(T::imp(p(0), p(1)), T::imp(p(1), p(0))),
    ] {
        assert_eq!(
            check(&outer, goal, &[], 256).0,
            Err(IncompleteReason::Saturated)
        );
    }
}

fn context() -> ProofContext<u32> {
    let gt = GlobalTyping::from_lookup(|g: &u32| {
        Some(match g {
            0..=2 => Set,
            3 => CoreType::arrow(Set, CoreType::arrow(Set, Set)),
            4 => CoreType::arrow(Set, Prop),
            5 => CoreType::arrow(Set, Set),
            _ => Prop,
        })
    });
    ProofContext::root(checked_foundation().unwrap(), gt)
}

fn closed(ctx: &ProofContext<u32>, term: T) -> FrozenCheckedCore<u32> {
    ctx.scoped_term(&term).unwrap().close().unwrap()
}

fn imported(fact: &FrozenCheckedCore<u32>) -> SolverPremise<'_, u32> {
    SolverPremise {
        name: "input",
        fact,
        source: PremiseSource::Imported,
    }
}

fn tracker(cap: usize) -> BudgetTracker {
    BudgetTracker::new(SolverBudget {
        max_work: cap,
        ..Default::default()
    })
}

fn replay(
    ctx: &ProofContext<u32>,
    imports: &[FrozenCheckedCore<u32>],
    goal: &ScopedCheckedCore<u32>,
    proof: &BuiltProof<u32>,
) {
    let checked = replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        imports,
        ctx.types(),
        ctx.hypotheses(),
        proof.derivation(),
    )
    .unwrap();
    assert_eq!(checked.term(), goal.term());
}

fn check(
    ctx: &ProofContext<u32>,
    goal: T,
    premises: &[SolverPremise<'_, u32>],
    cap: usize,
) -> (Result<Vec<usize>, IncompleteReason>, usize) {
    let goal = ctx.scoped_term(&goal).unwrap();
    let problem = SolverProblem {
        ctx,
        goal: &goal,
        premises,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut budget = tracker(cap);
    let mut rec = ProofReconstructor::new(ctx, premises, 0, 8192);
    let result = run(&problem, &mut budget, &mut rec);
    let spent = cap - budget.remaining_work();
    let outcome = match result {
        EngineResult::Proved {
            proof, work_used, ..
        } => {
            assert_eq!(work_used, spent);
            let used = rec.into_used_premises();
            let imports: Vec<_> = used.iter().map(|&i| premises[i].fact.clone()).collect();
            replay(ctx, &imports, &goal, &proof);
            Ok(used)
        }
        EngineResult::Incomplete {
            reason, work_used, ..
        } => {
            assert_eq!(work_used, spent);
            assert_eq!(rec.proof_nodes(), 0);
            assert!(rec.into_used_premises().is_empty());
            Err(reason)
        }
    };
    (outcome, spent)
}

#[test]
fn skipped_sources_are_charged_in_order_and_a_first_witness_is_lazy() {
    let root = context();
    let noise = closed(&root, T::imp(T::Truth, T::Truth));
    let all = closed(&root, T::forall(Set, T::Truth));
    let bottom = closed(&root, T::Falsum);
    let direct = closed(&root, T::Global(9));
    let ctx = root.extend_binder(Set).extend_binder(Set);
    for skipped in [&noise, &all] {
        let mut premises: Vec<_> = (0..1024).map(|_| imported(skipped)).collect();
        premises.push(imported(&bottom));
        let goal = T::Global(9);
        for cap in [0, 1, 2, 3, 32] {
            assert_eq!(
                check(&ctx, goal.clone(), &premises, cap),
                (Err(IncompleteReason::BudgetExhausted), cap)
            );
        }
        let (result, spent) = check(&ctx, goal.clone(), &premises, usize::MAX);
        assert_eq!(result, Ok(vec![1024]));
        assert!(spent >= 33);
        premises.reverse();
        assert_eq!(check(&ctx, goal.clone(), &premises, 1), (Ok(vec![0]), 1));
        premises[0] = imported(&direct);
        assert_eq!(check(&ctx, goal, &premises, 1), (Ok(vec![0]), 1));
    }
}

#[test]
fn split_shared_conjunction_once_per_source_and_replay_under_binders() {
    let ctx = context();
    let mut term = Arc::new(T::Global(6));
    for _ in 0..8 {
        term = Arc::new(T::And(term.clone(), term));
    }
    let fact = closed(&ctx, term.as_ref().clone());
    let premises = [imported(&fact), imported(&fact)];
    let ctx = ctx.extend_binder(Set);
    let count = facts::facts(&ctx, None, &[], &premises).count();
    assert_eq!(count, 2 * (1 + 8 * 2));
    assert_eq!(check(&ctx, T::Global(6), &premises, 1), (Ok(vec![0]), 1));
}

#[test]
fn failed_candidates_rollback_imports_and_nodes_even_before_a_success() {
    let ctx = context();
    let goal = ctx.scoped_term(&T::Global(7)).unwrap();
    let facts = [T::Global(8), T::Global(9), T::Global(7)].map(|t| closed(&ctx, t));
    let inputs = facts.each_ref().map(imported);
    let mut rec = ProofReconstructor::new(&ctx, &inputs, 1, 2);
    rec.use_premise(0).unwrap();
    let mut budget = tracker(20);
    let mut count = 0;
    let extras = vec![T::Global(7); 40];
    let result = solve_with_lazy_extras(
        &ctx,
        &goal,
        &[],
        &extras,
        &mut |_, _, r| {
            count += 1;
            if count < 40 {
                r.use_premise(1)?;
                return r.use_premise(2);
            }
            r.use_premise(2)
        },
        &mut budget,
        &mut rec,
    );
    let EngineResult::Proved {
        proof, work_used, ..
    } = result
    else {
        panic!("{result:?}");
    };
    assert_eq!(count, 40);
    assert_eq!(rec.proof_nodes(), 2);
    assert_eq!(rec.into_used_premises(), [0, 2]);
    assert_eq!(work_used, 20 - budget.remaining_work());
    assert!(work_used >= 3, "rolled back attempts still consume work");
    replay(
        &ctx,
        &[facts[1].clone(), facts[0].clone(), facts[2].clone()],
        &goal,
        &proof,
    );
}

#[test]
fn integrity_errors_end_the_attempt_even_if_other_evidence_is_available() {
    let ctx = context();
    let goal = ctx.scoped_term(&T::Global(7)).unwrap();
    let facts = [T::Global(8), T::Global(7)].map(|t| closed(&ctx, t));
    let inputs = facts.each_ref().map(imported);
    for why in [
        RejectionReason::Premise,
        RejectionReason::Kernel,
        RejectionReason::GoalMismatch,
    ] {
        let mut rec = ProofReconstructor::new(&ctx, &inputs, 0, 10);
        let mut budget = tracker(10);
        let mut count = 0;
        let result = solve_with_lazy_extras(
            &ctx,
            &goal,
            &inputs,
            &[T::Global(7)],
            &mut |_, _, r| {
                count += 1;
                match why {
                    RejectionReason::Premise => r.use_premise(42),
                    RejectionReason::Kernel => {
                        let _ = r.clone().use_hypothesis(10);
                        Err(ReconstructError::CoreCheck)
                    }
                    RejectionReason::GoalMismatch => r.use_premise(0),
                }
            },
            &mut budget,
            &mut rec,
        );
        let EngineResult::Incomplete { reason, .. } = result else {
            panic!("accepted {why:?}");
        };
        assert_eq!(reason, IncompleteReason::Rejected(why));
        assert_eq!(budget.rejection(), Some(reason));
        assert_eq!(count, 1);
        assert_eq!(rec.proof_nodes(), 0);
        assert!(rec.into_used_premises().is_empty());
    }
}

#[test]
fn an_extended_negated_goal_cannot_see_hypotheses_outside_the_local_cut() {
    let ctx = context();
    let hidden = ctx.scoped_term(&T::Falsum).unwrap();
    let local = ctx
        .scoped_term(&T::Eq(Set, T::Global(0).into(), T::Global(1).into()))
        .unwrap();
    let ctx = ctx.extend_hypothesis(hidden).extend_hypothesis(local);
    let goal = ctx
        .scoped_term(&T::Not(
            T::Eq(Set, T::Global(1).into(), T::Global(2).into()).into(),
        ))
        .unwrap();
    let mut rec = ProofReconstructor::new(&ctx, &[], 0, 64);
    let mut budget = tracker(256);
    assert!(matches!(
        solve_local_hyps_only(&ctx, &goal, 1, &mut budget, &mut rec),
        EngineResult::Incomplete { .. }
    ));
    assert_eq!(rec.proof_nodes(), 0);
    let EngineResult::Proved { proof, .. } =
        solve_local_hyps_only(&ctx, &goal, 2, &mut budget, &mut rec)
    else {
        panic!("bottom should be visible");
    };
    replay(&ctx, &[], &goal, &proof);
}

fn diamond(base: T, depth: usize) -> Arc<T> {
    let mut term = Arc::new(base);
    let f = Arc::new(T::Global(3));
    for _ in 0..depth {
        term = Arc::new(T::App(T::App(f.clone(), term.clone()).into(), term));
    }
    term
}

#[test]
fn shared_typed_graph_is_interned_by_syntax_across_independent_allocations() {
    let ctx = context();
    for depth in [4, 18, 96] {
        let atom = || T::App(T::Global(4).into(), diamond(T::Global(0), depth));
        let fact = closed(&ctx, atom());
        let shifted = ctx.extend_binder(Set);
        let (used, spent) = check(&shifted, atom(), &[imported(&fact)], 2 * depth + 6);
        assert_eq!(used, Ok(vec![0]));
        assert_eq!(spent, (1 + 2 * (2 * depth + 4)).div_ceil(32));
        let (miss, activated) = check(&shifted, T::Global(7), &[imported(&fact)], (depth + 6) * 3);
        assert_eq!(miss, Err(IncompleteReason::Saturated));
        assert!(activated >= 2 * depth);
        for cap in [0, 1, 2, 3] {
            assert_eq!(
                check(&shifted, T::Global(7), &[imported(&fact)], cap),
                (Err(IncompleteReason::BudgetExhausted), cap)
            );
        }
        let left = atom();
        let right = atom();
        let mut syntax = syntax::Syntax::new();
        let mut budget = tracker(depth + 2);
        let mut work = Work::new(&mut budget);
        let id = syntax.intern(&left, &mut work).unwrap();
        assert_eq!(id, syntax.intern(&right, &mut work).unwrap());
        assert_eq!(syntax.nodes.len(), 2 * depth + 4);
    }
}

#[test]
fn budget_precedes_scanning_of_deep_or_shared_opaque_atoms() {
    let mut ty = Set;
    let mut node = Arc::new(T::Global(6));
    for _ in 0..256 {
        let child = Arc::new(ty);
        ty = CoreType::Arrow(child.clone(), child);
        node = Arc::new(T::Eq(Prop, node.clone(), node));
    }
    let term = T::Forall(ty, node);
    let mut syntax = syntax::Syntax::new();
    let mut budget = tracker(1);
    assert_eq!(
        syntax.intern(&term, &mut Work::new(&mut budget)),
        Err(IncompleteReason::BudgetExhausted)
    );
    assert!(
        syntax.nodes.is_empty(),
        "scanning must stop before reaching the first leaf"
    );
    let mut budget = tracker(64);
    syntax.intern(&term, &mut Work::new(&mut budget)).unwrap();
    assert_eq!(syntax.nodes.len(), 258);
    assert!(budget.remaining_work() < 50);
}

#[test]
fn oversized_rule_does_not_expand_and_does_not_hide_an_eligible_later_rule() {
    let ctx = context();
    let goal = T::Eq(
        Set,
        T::app(T::Global(5), T::Global(0)).into(),
        T::Global(0).into(),
    );
    let law = closed(
        &ctx,
        T::forall(
            Set,
            T::Eq(
                Set,
                T::app(T::Global(5), T::Bound(0)).into(),
                T::Bound(0).into(),
            ),
        ),
    );
    for depth in [12, 64, 128] {
        let huge = closed(
            &ctx,
            T::forall(
                Set,
                T::Eq(Set, diamond(T::Bound(0), depth), T::Global(0).into()),
            ),
        );
        let inputs = [imported(&huge), imported(&law)];
        let (used, spent) = check(&ctx, goal.clone(), &inputs, 256);
        assert_eq!(used, Ok(vec![1]));
        assert!(
            spent < 40,
            "repeated expansion of {depth} shared applications"
        );
    }
}

#[test]
fn conditional_rewrite_keeps_guard_sharing_and_binder_order() {
    let ctx = context();
    let mut guard = Arc::new(T::app(T::Global(4), T::Bound(0)));
    for _ in 0..10 {
        guard = Arc::new(T::And(guard.clone(), guard));
    }
    let apply = |a, b| T::app(T::app(T::Global(3), a), b);
    let eq = |a: T, b: T| T::Eq(Set, a.into(), b.into());
    let rule = T::forall(
        Set,
        T::Imp(
            guard,
            T::forall(Set, eq(apply(T::Bound(1), T::Bound(0)), T::Bound(1))).into(),
        ),
    );
    let facts = [rule, T::app(T::Global(4), T::Global(0))].map(|f| closed(&ctx, f));
    let goal = eq(apply(T::Global(0), T::Global(1)), T::Global(0));
    let (used, spent) = check(&ctx, goal, &facts.each_ref().map(imported), 256);
    let mut used = used.unwrap();
    used.sort();
    assert_eq!(used, [0, 1]);
    assert!(spent < 40);
}

// Both sides contain local names. The only applicable guard is true under
// a different name. Its equality proof must also appear in the certificate.
#[test]
fn guarded_rule_matches_both_sides_modulo_local_equations() {
    let ctx = context();
    let eq = |a: T, b: T| T::eq_term(Set, a, b);
    let f = |a| T::app(T::Global(5), a);
    let p = |a| T::app(T::Global(4), a);
    let op = |a, b| T::app(T::app(T::Global(3), a), b);
    let law = closed(
        &ctx,
        T::forall(
            Set,
            T::imp(
                p(T::Bound(0)),
                eq(op(T::Bound(0), T::Bound(0)), f(T::Bound(0))),
            ),
        ),
    );
    let ctx = ctx.extend_binder(Set).extend_binder(Set);
    let hypotheses = [
        eq(T::Bound(0), op(T::Global(0), T::Global(1))),
        eq(T::Bound(1), f(T::Global(1))),
        eq(T::Global(1), T::Global(0)),
        p(T::Global(1)),
    ];
    let goal = eq(T::Bound(1), T::Bound(0));
    let run = |missing| {
        let mut local = ctx.clone();
        for (index, hyp) in hypotheses.iter().enumerate() {
            if index != missing {
                local = local.extend_hypothesis(local.scoped_term(hyp).unwrap());
            }
        }
        check(&local, goal.clone(), &[imported(&law)], 512).0
    };
    assert_eq!(run(4), Ok(vec![0]));
    for missing in 0..4 {
        assert!(run(missing).is_err());
    }
}

#[test]
fn ambiguous_expansion_reconsiders_the_first_argument() {
    let root = context();
    let f = |x| T::app(T::Global(5), x);
    let op = |x, y| T::app(T::app(T::Global(3), x), y);
    let eq = |x, y| T::eq_term(Set, x, y);
    let law = closed(
        &root,
        T::forall(Set, eq(op(f(T::Bound(0)), T::Bound(0)), T::Global(2))),
    );
    for order in [[0, 1], [1, 0]] {
        let mut ctx = root.extend_binder(Set);
        for id in order {
            let h = eq(T::Bound(0), f(T::Global(id)));
            ctx = ctx.extend_hypothesis(ctx.scoped_term(&h).unwrap());
        }
        let goal = eq(op(T::Bound(0), T::Global(1)), T::Global(2));
        assert_eq!(check(&ctx, goal, &[imported(&law)], 512).0, Ok(vec![0]));
    }
}
