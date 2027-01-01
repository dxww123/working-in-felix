use super::*;
use crate::{PremiseSource, SolverBudget, SolverTaskMode};
use felix_core::{checked_foundation, GlobalTyping};
use felix_kernel::replay_derivation;
use Term::Global;

#[derive(Copy, Clone, PartialEq)]
enum Case {
    Full,
    Reversed,
    Unary,
    MissingProjection,
    MissingGuard,
    MissingClosure,
    OtherImage,
}

// The source predicate yields a closure rule through two definitions.
// A projection equation connects that rule's operations with the map laws.
// The second operation requires a third use of a source element.
fn check(case: Case, max_work: usize) -> bool {
    let arrow = CoreType::arrow;
    let types = GlobalTyping::from_lookup(move |i: &u32| match *i {
        0..=3 => Some(Set),
        4..=8 => Some(arrow(Set, Set)),
        9 | 10 => Some(arrow(Set, arrow(Set, Set))),
        11 => Some(arrow(Set, arrow(Set, arrow(Set, Set)))),
        12 | 13 => Some(arrow(Set, arrow(Set, Prop))),
        14 => Some(arrow(Set, Prop)),
        _ => None,
    });
    let mut ctx = ProofContext::root(checked_foundation().unwrap(), types);
    let apply = Term::app;
    let op = |i, t| apply(Global(i), t);
    let binary = |i, t, u| apply(op(i, t), u);
    let mem = |a, t| apply(apply(Intrinsic(CoreIntrinsicTag::Member), a), t);
    let image = |a| mem(a, Global(0));
    let all = |a| Term::forall(Set, a);
    let eq = |a, b| Term::eq_term(Set, a, b);
    let iff = |a, b| Term::eq_term(Prop, a, b);
    let imp = Term::imp;
    let and = Term::and;
    let map = |a| op(4, a);
    let plus = |h, a, b| apply(binary(11, op(6, h), a), b);
    let inverse = |h, a| binary(9, op(7, h), a);
    let member = |a| mem(a, Global(1));
    let outer = |x, y| binary(10, x, y);
    let def = all(iff(
        image(Bound(0)),
        Term::exists(Set, and(member(Bound(0)), eq(Bound(1), map(Bound(0))))),
    ));
    let contract = all(all(iff(
        binary(12, Bound(1), Bound(0)),
        and(op(14, Bound(0)), binary(13, Bound(1), op(5, Bound(0)))),
    )));
    let law = all(imp(
        mem(Bound(0), Bound(2)),
        all(imp(
            mem(Bound(0), Bound(3)),
            and(
                mem(plus(Bound(2), Bound(1), Bound(0)), Bound(3)),
                all(imp(
                    mem(Bound(0), Bound(4)),
                    mem(inverse(Bound(3), Bound(0)), Bound(4)),
                )),
            ),
        )),
    ));
    let closure = all(all(iff(
        binary(13, Bound(1), Bound(0)),
        and(op(14, Bound(0)), law),
    )));
    let fields = all(and(
        eq(op(6, op(5, Bound(0))), op(6, Bound(0))),
        eq(op(7, op(5, Bound(0))), op(7, Bound(0))),
    ));
    let add = all(all(imp(
        op(14, Global(3)),
        eq(
            map(plus(Global(2), Bound(1), Bound(0))),
            outer(map(Bound(1)), map(Bound(0))),
        ),
    )));
    let neg = all(imp(
        op(14, Global(3)),
        eq(map(inverse(Global(2), Bound(0))), op(8, map(Bound(0)))),
    ));
    let mut laws = vec![contract, add, neg];
    if case != Case::MissingClosure {
        laws.push(closure);
    }
    if case != Case::MissingProjection {
        laws.push(fields);
    }
    let closed: Vec<_> = laws
        .iter()
        .map(|t| ctx.scoped_term(t).unwrap().close().unwrap())
        .collect();
    let premises: Vec<_> = closed
        .iter()
        .map(|fact| SolverPremise {
            name: "law",
            fact,
            source: PremiseSource::Imported,
        })
        .collect();
    let mut hyps = vec![def, binary(12, Global(1), Global(2))];
    if case != Case::MissingGuard {
        hyps.push(op(14, Global(3)));
    }
    for h in hyps {
        ctx = ctx.extend_hypothesis(ctx.scoped_term(&h).unwrap());
    }
    let sum = if case == Case::Reversed {
        outer(Bound(0), Bound(1))
    } else {
        outer(Bound(1), Bound(0))
    };
    let result = if case == Case::OtherImage {
        Global(1)
    } else {
        Global(0)
    };
    let guard = |t| all(imp(image(Bound(0)), t));
    let goal = if case == Case::Unary {
        guard(image(op(8, Bound(0))))
    } else {
        guard(guard(and(mem(sum, result), image(op(8, Bound(1))))))
    };
    let goal = ctx.scoped_term(&goal).unwrap();
    let p = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &premises,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut budget = BudgetTracker::new(SolverBudget {
        max_work,
        ..Default::default()
    });
    let mut rec = ProofReconstructor::new(&ctx, &premises, 0, 4096);
    let mut work = 0;
    let pf = definition(&p).and_then(|def| {
        attempt(&mut budget, &mut rec, &mut work, |b, r| {
            derive(&ctx, goal.term(), def, 0, b, r)
        })
    });
    assert_eq!(work, max_work - budget.remaining_work());
    assert!(work <= max_work / 2);
    assert!(rec.rejection().is_none());
    let used = rec.into_used_premises();
    let Some(pf) = pf else {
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
fn image_closure_replays_in_both_argument_orders() {
    assert!(check(Case::Full, 512));
    assert!(check(Case::Reversed, 512));
}
#[test]
fn one_element_suffices_for_a_unary_law() {
    assert!(check(Case::Unary, 512));
}
#[test]
fn image_closure_needs_both_laws_and_their_guards() {
    assert!(!check(Case::MissingProjection, 512));
    assert!(!check(Case::MissingGuard, 512));
    assert!(!check(Case::MissingClosure, 512));
    assert!(!check(Case::OtherImage, 512));
}
#[test]
fn exhausted_image_search_leaves_no_dependencies() {
    assert!(!check(Case::Full, 48));
}
