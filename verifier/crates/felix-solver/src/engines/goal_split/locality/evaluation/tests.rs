use super::*;
use crate::{PremiseSource, SolverBudget, SolverPremise, SolverTaskMode};
use felix_core::{checked_foundation, GlobalTyping};
use felix_kernel::replay_derivation;
use T::{Bound, Global};

// f(a) = graph(a, λx. h(x)), g(a) = graph(a, λx. apply(f(a), x)).
// For t in a, infer apply(f(a),t) = v and apply(alias,t) = v from
// alias = g(a) and h(t) = v. The membership guard is essential.
fn check(guarded: bool, max_work: usize, project: bool) -> bool {
    let arrow = CoreType::arrow;
    let typing = GlobalTyping::from_lookup(move |id: &u32| match *id {
        0..=3 => Some(Set),
        4..=6 => Some(arrow(Set, Set)),
        7 => Some(arrow(Set, arrow(arrow(Set, Set), Set))),
        8 | 10 => Some(arrow(Set, arrow(Set, Set))),
        9 => Some(arrow(Set, arrow(Set, CoreType::Prop))),
        _ => None,
    });
    let mut ctx = ProofContext::root(checked_foundation().unwrap(), typing);
    let unary = |op, x| T::app(Global(op), x);
    let binary = |op, a, b| T::app(unary(op, a), b);
    let eq = |x, y| T::eq_term(Set, x, y);
    let all = |body| T::forall(Set, body);
    let def = |op, body| {
        all(eq(
            unary(op, Bound(0)),
            binary(7, Bound(0), T::lam(Set, body)),
        ))
    };
    let f = def(4, unary(6, Bound(0)));
    let g = def(5, binary(8, unary(4, Bound(1)), Bound(0)));
    let evaluation = all(T::forall(
        arrow(Set, Set),
        all(T::imp(
            binary(9, Bound(0), Bound(2)),
            eq(
                binary(8, binary(7, Bound(2), Bound(1)), Bound(0)),
                T::app(Bound(1), Bound(0)),
            ),
        )),
    ));
    let mut laws = vec![f, g, evaluation];
    let input = if project {
        laws.push(all(all(eq(
            unary(6, binary(10, Bound(1), Bound(0))),
            Bound(1),
        ))));
        binary(10, Global(3), Global(1))
    } else {
        Global(1)
    };
    let closed: Vec<_> = laws
        .iter()
        .map(|x| ctx.scoped_term(x).unwrap().close().unwrap())
        .collect();
    let premises: Vec<_> = closed
        .iter()
        .map(|fact| SolverPremise {
            name: "equation",
            fact,
            source: PremiseSource::Imported,
        })
        .collect();
    let alias = eq(Global(2), unary(5, Global(0)));
    ctx = ctx.extend_hypothesis(ctx.scoped_term(&alias).unwrap());
    if !project {
        let h = eq(unary(6, Global(1)), Global(3));
        ctx = ctx.extend_hypothesis(ctx.scoped_term(&h).unwrap());
    }
    if guarded {
        let guard = binary(9, input.clone(), Global(0));
        ctx = ctx.extend_hypothesis(ctx.scoped_term(&guard).unwrap());
    }
    let target = |receiver| eq(binary(8, receiver, input.clone()), Global(3));
    let goal = ctx
        .scoped_term(&T::and(target(unary(4, Global(0))), target(Global(2))))
        .unwrap();
    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &premises,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut rec = ProofReconstructor::new(&ctx, &premises, 0, 8192);
    let mut budget = BudgetTracker::new(SolverBudget {
        max_work,
        ..Default::default()
    });
    let result = attempt_root(&problem, &mut budget, &mut rec);
    let used = rec.into_used_premises();
    let spent = max_work - budget.remaining_work();
    assert!(spent > 0 && spent <= max_work / 2);
    match result {
        Some(EngineResult::Proved {
            proof,
            work_used,
            clauses_generated,
        }) => {
            assert_eq!(spent, work_used);
            assert_eq!(clauses_generated, 0);
            assert_eq!(used.len(), premises.len());
            let imports: Vec<_> = used.iter().map(|&i| premises[i].fact.clone()).collect();
            let replayed = replay_derivation(
                ctx.foundation(),
                ctx.global_typing(),
                &imports,
                ctx.types(),
                ctx.hypotheses(),
                proof.derivation(),
            )
            .unwrap();
            assert_eq!(replayed.term(), goal.term());
            true
        }
        None => {
            assert!(used.is_empty());
            false
        }
        Some(EngineResult::Incomplete { reason, .. }) => panic!("rejection {reason:?}"),
    }
}

#[test]
fn guarded_evaluation_replays() {
    assert!(check(true, 8192, false));
}
#[test]
fn constructor_projection_replays() {
    assert!(check(true, 8192, true));
}
#[test]
fn missing_guard_rolls_back() {
    assert!(!check(false, 8192, false));
}
#[test]
fn short_probe_preserves_fallback() {
    assert!(!check(true, 6, false));
}

#[test]
fn substitution_under_lambda_keeps_the_local_binder() {
    let arrow = CoreType::arrow;
    let types = GlobalTyping::from_lookup(move |id: &u32| match *id {
        0 => Some(Set),
        1 => Some(arrow(Set, Set)),
        2 => Some(arrow(Set, arrow(Set, Set))),
        3 => Some(arrow(arrow(Set, Set), Set)),
        _ => None,
    });
    let ctx = ProofContext::root(checked_foundation().unwrap(), types).extend_binder(Set);
    let value = T::app(Global(1), Global(0));
    let alias = ctx
        .scoped_term(&T::eq_term(Set, Bound(0), value.clone()))
        .unwrap();
    let ctx = ctx.extend_hypothesis(alias);
    let graph = |v| {
        T::app(
            Global(3),
            T::lam(Set, T::app(T::app(Global(2), v), Bound(0))),
        )
    };
    let goal = T::eq_term(Set, graph(value.clone()), graph(Bound(1)));
    let mut budget = BudgetTracker::new(SolverBudget::default());
    let mut rec = ProofReconstructor::new(&ctx, &[], 0, 2048);
    let proof = under_lambda(&ctx, &goal, &[], &mut budget, &mut rec).unwrap();
    let replayed = replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        &[],
        ctx.types(),
        ctx.hypotheses(),
        proof.derivation(),
    )
    .unwrap();
    assert_eq!(replayed.term(), &goal);
    let captured = T::eq_term(Set, graph(value), graph(Bound(0)));
    assert!(under_lambda(&ctx, &captured, &[], &mut budget, &mut rec).is_none());
}

#[test]
fn guarded_alias_requires_the_same_argument() {
    let types = GlobalTyping::from_lookup(|id: &u32| match *id {
        0..=2 => Some(Set),
        3 => Some(CoreType::arrow(Set, Set)),
        4 => Some(CoreType::arrow(Set, CoreType::Prop)),
        _ => None,
    });
    let mut ctx = ProofContext::root(checked_foundation().unwrap(), types);
    let guard = |x| T::app(Global(4), x);
    let f = |x| T::app(Global(3), x);
    let eq = |x, y| T::eq_term(Set, x, y);
    let rule = T::forall(
        Set,
        T::imp(
            guard(Bound(0)),
            T::and(guard(Bound(0)), eq(Global(0), f(Bound(0)))),
        ),
    );
    for h in [rule, guard(Global(2)), eq(Global(0), Global(1))] {
        ctx = ctx.extend_hypothesis(ctx.scoped_term(&h).unwrap());
    }
    let mut rec = ProofReconstructor::new(&ctx, &[], 0, 1024);
    let mut budget = BudgetTracker::new(SolverBudget::default());
    let alias = rec.use_hypothesis_in(&ctx, 0).unwrap();
    assert!(via_guard(&ctx, &Global(1), alias.clone(), &mut budget, &mut rec).is_none());
    let pf = via_guard(&ctx, &Global(2), alias, &mut budget, &mut rec).unwrap();
    let replayed = replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        &[],
        ctx.types(),
        ctx.hypotheses(),
        pf.derivation(),
    )
    .unwrap();
    assert_eq!(replayed.term(), &eq(f(Global(2)), Global(1)));
}
