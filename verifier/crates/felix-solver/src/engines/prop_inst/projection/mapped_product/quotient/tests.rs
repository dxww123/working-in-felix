use super::*;
use crate::engines::prop_inst::test_support::check_using;
use felix_core::{checked_foundation, GlobalTyping};
use Term::{Bound as B, Global as C};
type T = Term<u32>;
fn eq(x: T, y: T) -> T {
    Eq(Set, x.into(), y.into())
}
fn op(i: u32, x: T, y: T) -> T {
    T::app(T::app(C(i), x), y)
}
fn mul(x: T, y: T) -> T {
    op(0, x, y)
}
fn inv(x: T) -> T {
    T::app(C(1), x)
}
fn rel(x: T, y: T) -> T {
    op(2, x, y)
}
fn all(n: usize, mut t: T) -> T {
    for _ in 0..n {
        t = T::forall(Set, t);
    }
    t
}
fn check(bits: u8, remove: usize, cap: usize) -> bool {
    let ty = GlobalTyping::from_lookup(|id| {
        let arr = CoreType::arrow;
        Some(match id {
            0 | 3 => arr(Set, arr(Set, Set)),
            1 => arr(Set, Set),
            2 => arr(Set, arr(Set, Prop)),
            _ => Set,
        })
    });
    let mut ctx = ProofContext::root(checked_foundation().unwrap(), ty).extend_binder(Set);
    let mut definition = eq(B(0), op(3, C(4), C(5)));
    if bits & 1 != 0 {
        definition = eq(op(3, C(4), C(5)), B(0));
    }
    let edge = if bits & 2 != 0 {
        rel(C(5), C(6))
    } else {
        rel(C(6), C(5))
    };
    for (i, t) in [definition, edge].iter().enumerate() {
        if remove != i {
            ctx = ctx.extend_hypothesis(ctx.scoped_term(t).unwrap());
        }
    }
    let mut laws = vec![
        (
            "expand",
            all(2, eq(op(3, B(1), B(0)), mul(B(1), inv(B(0))))),
        ),
        (
            "assoc",
            all(
                3,
                eq(mul(mul(B(2), B(1)), B(0)), mul(B(2), mul(B(1), B(0)))),
            ),
        ),
        ("comm", all(2, eq(mul(B(1), B(0)), mul(B(0), B(1))))),
        (
            "inv",
            all(
                1,
                T::imp(Not(eq(B(0), C(6)).into()), eq(mul(B(0), inv(B(0))), C(7))),
            ),
        ),
        ("unit", all(1, eq(mul(B(0), C(7)), B(0)))),
        ("irreflexive", all(1, Not(rel(B(0), B(0)).into()))),
    ];
    if (2..8).contains(&remove) {
        laws.remove(remove - 2);
    }
    if bits & 4 != 0 {
        laws.reverse();
    }
    let product = if bits & 8 != 0 {
        mul(B(0), C(5))
    } else {
        mul(C(5), B(0))
    };
    let goal = if bits & 16 != 0 {
        eq(C(4), product)
    } else {
        eq(product, C(4))
    };
    check_using(&ctx, &laws, &goal, cap, super::try_prove)
}
#[test]
fn named_quotient_cancels_in_both_orders_only_with_nonzero_proof() {
    for bits in 0..32 {
        assert!(check(bits, 99, 896), "configuration {bits}");
    }
}
#[test]
fn no_implicit_inverse_unit_or_irreflexivity() {
    for i in 0..8 {
        assert!(!check(0, i, 896), "missing {i}");
    }
    assert!(!check(0, 99, 1));
}
