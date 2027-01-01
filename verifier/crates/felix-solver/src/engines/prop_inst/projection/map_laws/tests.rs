use super::*;
use crate::{PremiseSource, SolverBudget, SolverTaskMode};
use felix_core::{checked_foundation, GlobalTyping};
use felix_kernel::replay_derivation;
use Term::{Bound, Global, Intrinsic};
#[derive(Copy, Clone, PartialEq)]
enum Case {
    Complete,
    NoOperation,
    NoType,
    NoDistribution,
    NoMap,
}

fn check(case: Case, max_work: usize) -> bool {
    let arrow = CoreType::arrow;
    let typing = GlobalTyping::from_lookup(move |i: &u32| match *i {
        0..=3 => Some(Set),
        4 => Some(arrow(Set, arrow(Set, Set))),
        5 | 6 => Some(arrow(Set, Set)),
        7 => Some(arrow(Set, CoreType::Prop)),
        _ => None,
    });
    let mut ctx = ProofContext::root(checked_foundation().unwrap(), typing);
    let app = Term::app;
    let call = |f, x| app(app(Global(4), f), x);
    let pair = |x, y| app(app(Intrinsic(CoreIntrinsicTag::OrderedPair), x), y);
    let binary = |f, x, y| call(f, pair(x, y));
    let mem = |x| app(app(Intrinsic(CoreIntrinsicTag::Member), x), Global(0));
    let f = |x, y| binary(Global(1), x, y);
    let h = |x| call(Global(2), x);
    let product = |x, y| binary(Global(3), x, y);
    let plus = |x, y| binary(app(Global(5), Global(0)), x, y);
    let sum = |x, y| binary(app(Global(6), Global(0)), x, y);
    let guard = |x| app(Global(7), x);
    let eq = |x, y| Term::eq_term(Set, x, y);
    let all = |t| Term::forall(Set, t);
    let imp = Term::imp;
    let two = |t| all(imp(mem(Bound(0)), all(imp(mem(Bound(0)), t))));
    let three = |t| two(all(imp(mem(Bound(0)), t)));
    let op = all(imp(
        guard(Bound(0)),
        Term::and(
            guard(Bound(0)),
            eq(app(Global(5), Bound(0)), app(Global(6), Bound(0))),
        ),
    ));
    let closure = two(mem(sum(Bound(1), Bound(0))));
    let linear = two(eq(
        h(sum(Bound(1), Bound(0))),
        sum(h(Bound(1)), h(Bound(0))),
    ));
    let typed = all(imp(mem(Bound(0)), mem(h(Bound(0)))));
    let distribute = three(eq(
        product(sum(Bound(2), Bound(1)), Bound(0)),
        sum(product(Bound(2), Bound(0)), product(Bound(1), Bound(0))),
    ));
    let mut rules = vec![op, closure, linear];
    if case != Case::NoType {
        rules.push(typed);
    }
    if case != Case::NoDistribution {
        rules.push(distribute);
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
    let contract = two(eq(f(Bound(1), Bound(0)), product(h(Bound(1)), Bound(0))));
    if case != Case::NoMap {
        ctx = ctx.extend_hypothesis(ctx.scoped_term(&contract).unwrap());
    }
    if case != Case::NoOperation {
        ctx = ctx.extend_hypothesis(ctx.scoped_term(&guard(Global(0))).unwrap());
    }
    let goal = three(eq(
        f(plus(Bound(2), Bound(1)), Bound(0)),
        plus(f(Bound(2), Bound(0)), f(Bound(1), Bound(0))),
    ));
    let goal = ctx.scoped_term(&goal).unwrap();
    let p = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &premises,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    assert!(relevant(&p));
    let mut b = BudgetTracker::new(SolverBudget {
        max_work,
        ..Default::default()
    });
    let mut r = ProofReconstructor::new(&ctx, &premises, 0, 4096);
    let mut work = 0;
    let result = attempt(&mut b, &mut r, &mut work, |b, r| {
        derive(&ctx, goal.term(), b, r)
    });
    assert_eq!(work, max_work - b.remaining_work());
    assert!(r.rejection().is_none());
    let used = r.into_used_premises();
    let Some(pf) = result else {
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
fn operation_preservation_replays() {
    assert!(check(Case::Complete, 896));
}
#[test]
fn operator_and_map_need_evidence() {
    assert!(!check(Case::NoOperation, 896));
    assert!(!check(Case::NoMap, 896));
}
#[test]
fn distribution_needs_law_and_domain() {
    assert!(!check(Case::NoType, 896));
    assert!(!check(Case::NoDistribution, 896));
}
#[test]
fn short_attempt_rolls_back_imports() {
    assert!(!check(Case::Complete, 18));
}
