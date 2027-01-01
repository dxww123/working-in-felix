use super::*;
use crate::{PremiseSource, SolverBudget, SolverTaskMode};
use felix_core::{checked_foundation, GlobalTyping};
use felix_kernel::replay_derivation;
use Term::{Global, Intrinsic};

#[derive(Clone, Copy, PartialEq)]
enum Case {
    Complete,
    Reordered,
    NoClosure,
    NoGuard,
    NoLeft,
    NoEvaluation,
    TypedOnly,
    NoProjectedInput,
    NoTypingRule,
}

fn check(case: Case, max_work: usize) -> bool {
    let arrow = CoreType::arrow;
    let types = GlobalTyping::from_lookup(move |i: &u32| match *i {
        0..=4 => Some(Set),
        5..=8 => Some(arrow(Set, arrow(Set, Set))),
        9 => Some(arrow(Set, arrow(Set, arrow(arrow(Set, Set), Set)))),
        10..=12 => Some(arrow(Set, CoreType::Prop)),
        _ => None,
    });
    let mut ctx = ProofContext::root(checked_foundation().unwrap(), types);
    let app = Term::app;
    let pred = |i, x| app(Global(i), x);
    let op = |i, x, y| app(pred(i, x), y);
    let mem = |a, b| app(app(Intrinsic(CoreIntrinsicTag::Member), a), b);
    let fun = |a, b| op(5, a, b);
    let eval = |a, b| op(6, a, b);
    let graph = |a, b, f| app(op(9, a, b), f);
    let eq = |a, b| Term::eq_term(Set, a, b);
    let all = |t| Term::forall(Set, t);
    let fam = |t| Term::forall(arrow(Set, Set), t);
    let and = Term::and;
    let imp = Term::imp;
    let closed = all(imp(
        mem(Bound(0), Bound(3)),
        mem(app(Bound(1), Bound(0)), Bound(2)),
    ));
    let typing = all(all(fam(imp(
        closed,
        mem(graph(Bound(2), Bound(1), Bound(0)), fun(Bound(2), Bound(1))),
    ))));
    let point = all(imp(
        mem(Bound(0), Bound(3)),
        eq(
            eval(graph(Bound(3), Bound(2), Bound(1)), Bound(0)),
            app(Bound(1), Bound(0)),
        ),
    ));
    let evaluation = all(all(fam(point)));
    let law = |f, g, q| {
        let value = op(f, Bound(1), Bound(0));
        let goal = eq(op(g, Bound(1), value.clone()), Bound(0));
        all(imp(pred(q, Bound(0)), and(pred(12, value), goal)))
    };
    let back = law(8, 7, 11);
    let forth = if case == Case::NoLeft {
        back.clone()
    } else {
        law(7, 8, 10)
    };
    let laws = all(imp(pred(12, Bound(0)), and(back, forth)));
    let mut rules = vec![typing, laws];
    let typed_only = matches!(
        case,
        Case::TypedOnly | Case::NoProjectedInput | Case::NoTypingRule
    );
    if typed_only && case != Case::NoTypingRule {
        rules.push(all(imp(
            pred(11, Bound(0)),
            mem(op(8, Global(4), Bound(0)), Global(0)),
        )));
    }
    if case != Case::NoEvaluation {
        rules.push(evaluation);
    }
    let checked: Vec<_> = rules
        .iter()
        .map(|t| ctx.scoped_term(t).unwrap().close().unwrap())
        .collect();
    let premises: Vec<_> = checked
        .iter()
        .map(|fact| SolverPremise {
            name: "law",
            fact,
            source: PremiseSource::Imported,
        })
        .collect();
    let definition = |f, x, y, op_id| {
        eq(
            Global(f),
            graph(
                Global(x),
                Global(y),
                Term::lam(Set, op(op_id, Global(4), Bound(0))),
            ),
        )
    };
    let mut hyps = vec![and(definition(2, 0, 1, 7), definition(3, 1, 0, 8))];
    let valid = |f, x, y, q| {
        all(imp(
            mem(Bound(0), Global(x)),
            and(
                pred(q, Bound(0)),
                mem(op(f, Global(4), Bound(0)), Global(y)),
            ),
        ))
    };
    if case != Case::NoClosure {
        hyps.push(valid(7, 0, 1, 10));
    }
    if typed_only {
        hyps = vec![
            definition(2, 0, 1, 7),
            definition(3, 1, 0, 8),
            valid(7, 0, 1, 10),
        ];
        hyps.push(all(imp(mem(Bound(0), Global(1)), pred(10, Bound(0)))));
        if case != Case::NoProjectedInput {
            hyps.push(and(
                pred(12, Global(0)),
                all(imp(
                    pred(10, Bound(0)),
                    and(pred(12, Bound(0)), pred(11, Bound(0))),
                )),
            ));
        }
    } else {
        hyps.push(valid(8, 1, 0, 11));
    }
    if case != Case::NoGuard {
        hyps.push(pred(12, Global(4)));
    }
    for h in hyps {
        ctx = ctx.extend_hypothesis(ctx.scoped_term(&h).unwrap());
    }
    let inverse = |f, g, x| {
        all(imp(
            mem(Bound(0), Global(x)),
            eq(eval(Global(g), eval(Global(f), Bound(0))), Bound(0)),
        ))
    };
    let typed = and(
        mem(Global(2), fun(Global(0), Global(1))),
        mem(Global(3), fun(Global(1), Global(0))),
    );
    let goal = if typed_only {
        typed
    } else if case == Case::Reordered {
        and(inverse(3, 2, 1), and(inverse(2, 3, 0), typed))
    } else {
        and(and(typed, inverse(2, 3, 0)), inverse(3, 2, 1))
    };
    let goal = ctx.scoped_term(&goal).unwrap();
    let p = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &premises,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut b = BudgetTracker::new(SolverBudget {
        max_work,
        ..Default::default()
    });
    let mut r = ProofReconstructor::new(&ctx, &premises, 0, 4096);
    let mut work = 0;
    assert!(relevant(&p));
    let proof = attempt(&mut b, &mut r, &mut work, |b, r| derive(&p, b, r));
    assert!(r.rejection().is_none());
    assert_eq!(work, max_work - b.remaining_work());
    let used = r.into_used_premises();
    let Some(pf) = proof else {
        assert!(used.is_empty());
        return false;
    };
    let imports: Vec<_> = used.iter().map(|&i| premises[i].fact.clone()).collect();
    let result = replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        &imports,
        ctx.types(),
        ctx.hypotheses(),
        pf.derivation(),
    )
    .unwrap();
    assert_eq!(result.term(), goal.term());
    true
}

#[test]
fn maps_and_pointwise_inverses_replay() {
    assert!(check(Case::Complete, 512));
    assert!(check(Case::Reordered, 512));
}

#[test]
fn closure_and_outer_guard_are_required() {
    assert!(!check(Case::NoClosure, 512));
    assert!(!check(Case::NoGuard, 512));
}

#[test]
fn one_inverse_direction_or_no_evaluation_is_insufficient() {
    assert!(!check(Case::NoLeft, 512));
    assert!(!check(Case::NoEvaluation, 512));
}

#[test]
fn tight_budget_discards_imports() {
    assert!(!check(Case::Complete, 12));
}

#[test]
fn projected_guard_proves_graph_closure() {
    assert!(check(Case::TypedOnly, 512));
    assert!(!check(Case::NoProjectedInput, 512));
    assert!(!check(Case::NoTypingRule, 512));
}
