use super::*;
use crate::engines::prop_inst::test_support::check;
use felix_core::{checked_foundation, GlobalTyping};
use Term::{And, Global};

type T = Term<u32>;
type Rules = Vec<(&'static str, T)>;
fn fun() -> CoreType {
    CoreType::arrow(Set, Set)
}
fn app(id: u32, x: T) -> T {
    T::app(Global(id), x)
}
fn at(f: T, x: T) -> T {
    T::app(app(0, f), x)
}
fn op(x: T, y: T) -> T {
    T::app(app(3, x), y)
}
fn typed(x: T) -> T {
    app(4, x)
}
fn inside(x: T) -> T {
    app(5, x)
}
fn eq(a: T, b: T) -> T {
    Eq(Set, a.into(), b.into())
}
fn all(t: T) -> T {
    T::forall(Set, t)
}
fn guarded(t: T) -> T {
    all(T::imp(inside(Bound(0)), t))
}

fn example(bits: usize, capture: bool) -> (Vec<T>, Rules, T) {
    let (x, y, z) = (Bound(0), Bound(1), Bound(2));
    let laws = vec![
        (
            "restriction",
            all(guarded(eq(
                at(app(1, y.clone()), x.clone()),
                at(y.clone(), x.clone()),
            ))),
        ),
        (
            "evaluation",
            T::forall(
                fun(),
                guarded(eq(
                    at(app(2, y.clone()), x.clone()),
                    T::app(y.clone(), x.clone()),
                )),
            ),
        ),
        (
            "exchange",
            all(all(T::imp(
                And(typed(y.clone()).into(), typed(x.clone()).into()),
                eq(op(y.clone(), x.clone()), op(x.clone(), y.clone())),
            ))),
        ),
        (
            "type",
            all(all(T::imp(
                typed(y.clone()),
                T::imp(inside(x.clone()), typed(at(y.clone(), x.clone()))),
            ))),
        ),
    ];
    let constant = Global(11);
    let source = Global(12);
    let inner = if capture { y.clone() } else { x.clone() };
    let graph = app(
        2,
        Lam(Set, op(constant.clone(), at(z.clone(), inner)).into()),
    );
    let def = if bits & 1 == 0 {
        eq(x.clone(), graph)
    } else {
        eq(graph, x.clone())
    };
    let point = eq(
        at(source.clone(), x.clone()),
        op(at(z, x.clone()), constant.clone()),
    );
    let local = guarded(And(
        point.into(),
        typed(at(source.clone(), x.clone())).into(),
    ));
    let facts = vec![def, local, typed(y.clone()), typed(constant)];
    let left = at(app(1, source), x.clone());
    let right = at(y, x);
    let goal = guarded(if bits & 2 == 0 {
        eq(left, right)
    } else {
        eq(right, left)
    });
    (facts, laws, goal)
}
fn verify(facts: &[T], laws: &[(&str, T)], goal: &T, cap: usize) -> bool {
    let typing = GlobalTyping::from_lookup(|n| match n {
        0 | 3 => Some(CoreType::arrow(Set, fun())),
        1 => Some(fun()),
        2 => Some(CoreType::arrow(fun(), Set)),
        4 | 5 => Some(CoreType::arrow(Set, CoreType::Prop)),
        _ => Some(Set),
    });
    let mut ctx = ProofContext::root(checked_foundation().unwrap(), typing)
        .extend_binder(Set)
        .extend_binder(Set);
    for f in facts {
        ctx = ctx.extend_hypothesis(ctx.scoped_term(f).unwrap());
    }
    check(&ctx, laws, goal, cap)
}
#[test]
fn guarded_evaluation_respects_equation_direction_and_rule_order() {
    for bits in 0..4 {
        let (mut facts, mut rules, goal) = example(bits, false);
        for _ in 0..2 {
            assert!(verify(&facts, &rules, &goal, 896), "bits={bits}");
            facts.reverse();
            rules.reverse();
        }
    }
}
#[test]
fn guarded_evaluation_does_not_assume_exchange_or_operand_types() {
    let (facts, rules, goal) = example(0, false);
    for i in 0..rules.len() {
        let mut subset = rules.clone();
        subset.remove(i);
        assert!(!verify(&facts, &subset, &goal, 896), "missing rule {i}");
    }
    for i in 0..facts.len() {
        let mut subset = facts.clone();
        subset.remove(i);
        assert!(!verify(&subset, &rules, &goal, 896), "missing fact {i}");
    }
    for cap in [1, 8, 16] {
        assert!(!verify(&facts, &rules, &goal, cap));
    }
    let (bad, _, _) = example(0, true);
    assert!(!verify(&bad, &rules, &goal, 896));
}
