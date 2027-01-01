use super::*;
use crate::engines::prop_inst::test_support::check_using;
use felix_core::{checked_foundation, GlobalTyping};
use CoreType::Prop;
use Term::{Global, Truth};
type T = Term<u32>;

fn rel(id: u32, x: T, y: T) -> T {
    T::app(T::app(Global(id), x), y)
}
fn eq(x: T, y: T) -> T {
    Eq(Set, x.into(), y.into())
}
fn all(n: usize, mut x: T) -> T {
    for _ in 0..n {
        x = T::forall(Set, x);
    }
    x
}
fn run(remove: usize, reverse: bool, cap: usize, wrong: bool) -> bool {
    let ty = GlobalTyping::from_lookup(|id| {
        let arr = CoreType::arrow;
        Some(match id {
            0 | 4 | 5 => arr(Set, arr(Set, Set)),
            1 => arr(Set, arr(arr(Set, Set), Set)),
            2 => arr(Set, arr(Set, Prop)),
            3 | 6 => arr(Set, Set),
            _ => Set,
        })
    });
    let mut ctx = ProofContext::root(checked_foundation().unwrap(), ty);
    for _ in 0..4 {
        ctx = ctx.extend_binder(Set)
    }
    let x = Bound(0);
    let f = Bound(1);
    let v = Bound(2);
    let graph = Bound(3);
    let at = |f, x| rel(0, f, x);
    let named = |f| T::app(Global(3), f);
    let op = |f| T::app(Global(6), f);
    let domain = |i| rel(2, i, Global(7));
    let range = |i| rel(2, i, Global(8));
    let valid = |f| rel(2, f, rel(5, Global(7), Global(8)));
    let predicate = Lam(
        Set,
        at(Bound(2), if wrong { Global(11) } else { x.clone() }).into(),
    );
    let field = T::forall(
        Set,
        T::imp(
            domain(Bound(0)),
            eq(at(named(Bound(1)), Bound(0)), at(Bound(1), Bound(0))),
        ),
    );
    let bundle = T::forall(
        Set,
        T::imp(valid(Bound(0)), And(Truth.into(), field.into())),
    );
    let hs = [
        eq(graph.clone(), rel(1, Global(7), predicate)),
        domain(x.clone()),
        valid(f.clone()),
        eq(v.clone(), named(f)),
        bundle,
    ];
    for (i, h) in hs.iter().enumerate() {
        if remove != i {
            ctx = ctx.extend_hypothesis(ctx.scoped_term(h).unwrap());
        }
    }
    let graph_rule = T::forall(
        Set,
        T::forall(
            CoreType::arrow(Set, Set),
            T::forall(
                Set,
                T::imp(
                    rel(2, Bound(0), Bound(2)),
                    eq(
                        at(rel(1, Bound(2), Bound(1)), Bound(0)),
                        T::app(Bound(1), Bound(0)),
                    ),
                ),
            ),
        ),
    );
    let unit = all(
        1,
        T::imp(range(Bound(0)), eq(rel(4, Bound(0), Global(9)), Bound(0))),
    );
    let apply = all(
        4,
        T::imp(
            rel(2, Bound(3), rel(5, Bound(2), Bound(1))),
            T::imp(
                rel(2, Bound(0), Bound(2)),
                rel(2, at(Bound(3), Bound(0)), Bound(1)),
            ),
        ),
    );
    let eval = all(
        2,
        T::imp(
            domain(Bound(0)),
            eq(
                at(op(Bound(1)), Bound(0)),
                rel(4, at(Bound(1), Bound(0)), Global(9)),
            ),
        ),
    );
    let mut laws = vec![
        ("eval", eval),
        ("unit", unit),
        ("apply", apply),
        ("graph", graph_rule),
    ];
    if (hs.len()..hs.len() + laws.len()).contains(&remove) {
        laws.remove(remove - hs.len());
    }
    let (a, b) = (at(graph, x.clone()), at(op(v), x));
    let goal = if reverse {
        laws.reverse();
        eq(b, a)
    } else {
        eq(a, b)
    };
    check_using(&ctx, &laws, &goal, cap, super::super::super::via_operands)
}

#[test]
fn a_composite_application_uses_every_local_and_imported_guard() {
    for reverse in [false, true] {
        assert!(run(99, reverse, 896, false));
        for i in 0..9 {
            assert!(!run(i, reverse, 896, false), "unexpected proof without {i}");
        }
    }
}

#[test]
fn graph_with_another_argument_and_exhausted_budget_fail() {
    assert!(!run(99, false, 896, true));
    assert!(!run(99, false, 1, false));
}
