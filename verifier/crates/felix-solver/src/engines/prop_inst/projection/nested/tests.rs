use super::*;
use crate::engines::prop_inst::test_support::check;
use felix_core::{checked_foundation, GlobalTyping};
use CoreType::Set;
use Term::{Bound, Global, Lam};

type T = Term<u32>;

fn op(id: u32, x: T, y: T) -> T {
    T::app(T::app(Global(id), x), y)
}
fn eq(x: T, y: T, rev: bool) -> T {
    let (a, b) = if rev { (y, x) } else { (x, y) };
    T::Eq(Set, a.into(), b.into())
}
fn graph(d: T, body: T) -> T {
    op(1, d, Lam(Set, body.into()))
}
fn rule() -> T {
    let f = CoreType::arrow(Set, Set);
    let lhs = op(0, op(1, Bound(2), Bound(1)), Bound(0));
    let rhs = T::app(Bound(1), Bound(0));
    let guard = op(3, Bound(0), Bound(2));
    T::forall(
        Set,
        T::forall(f, T::forall(Set, T::imp(guard, eq(lhs, rhs, false)))),
    )
}

fn example(depth: usize, bits: usize, capture: bool) -> (Vec<T>, T) {
    // The last graph survives evaluation. Its body refers to the
    // first and last arguments as well as to its own bound variable.
    let body = op(0, Bound(depth), op(0, Bound(1), Bound(0)));
    let mut definition = T::app(Global(2), graph(Global(9), body));
    let mut target = Bound(0);
    let mut facts = vec![];
    for i in 1..=depth {
        target = op(0, target, Bound(i));
        facts.push(op(3, Bound(i), Global(10 + i as u32)));
        definition = graph(Global(11 + (depth - i) as u32), definition);
    }
    facts.push(eq(Bound(0), definition, bits & 1 != 0));
    let arg = if capture { Bound(0) } else { Bound(depth + 1) };
    let value = graph(Global(9), op(0, Bound(2), op(0, arg, Bound(0))));
    let name = Bound(depth + 1);
    facts.push(eq(name.clone(), value, bits & 2 != 0));
    facts.push(op(3, T::app(Global(2), name), Global(20)));
    if bits & 4 != 0 {
        facts.reverse();
    }
    (facts, op(3, target, Global(20)))
}

fn verify(facts: &[T], laws: &[(&str, T)], goal: &T, cap: usize) -> bool {
    let f = CoreType::arrow(Set, Set);
    let typing = GlobalTyping::from_lookup(move |id| match id {
        0 => Some(CoreType::arrow(Set, f.clone())),
        1 => Some(CoreType::arrow(Set, CoreType::arrow(f.clone(), Set))),
        2 => Some(f.clone()),
        3 => Some(CoreType::arrow(Set, CoreType::arrow(Set, CoreType::Prop))),
        _ => Some(Set),
    });
    let mut ctx = ProofContext::root(checked_foundation().unwrap(), typing);
    for _ in 0..6 {
        ctx = ctx.extend_binder(Set);
    }
    for f in facts {
        ctx = ctx.extend_hypothesis(ctx.scoped_term(f).unwrap());
    }
    check(&ctx, laws, goal, cap)
}

#[test]
fn nested_evaluation_lifts_each_argument_and_retains_free_variables() {
    for depth in 2..=4 {
        for bits in 0..8 {
            let (facts, goal) = example(depth, bits, false);
            assert!(
                verify(&facts, &[("law", rule())], &goal, 512),
                "depth={depth}, bits={bits}"
            );
        }
    }
}

#[test]
fn nested_evaluation_requires_guards_and_authorized_rewrites() {
    let laws = [("law", rule())];
    let (facts, goal) = example(3, 0, false);
    assert!(!verify(&facts, &[], &goal, 512));
    for i in 0..facts.len() {
        let mut subset = facts.clone();
        subset.remove(i);
        assert!(!verify(&subset, &laws, &goal, 512), "missing fact {i}");
    }
    let mut bad = facts.clone();
    bad[1] = op(3, Bound(2), Global(11));
    assert!(!verify(&bad, &laws, &goal, 512));
    let (bad, _) = example(3, 0, true);
    assert!(!verify(&bad, &laws, &goal, 512));
    for cap in [1, 8, 16] {
        assert!(!verify(&facts, &laws, &goal, cap));
    }
}
