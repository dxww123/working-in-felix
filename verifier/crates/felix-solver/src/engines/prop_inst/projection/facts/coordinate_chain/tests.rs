use super::*;
use crate::engines::prop_inst::test_support::check_using;
use felix_core::{checked_foundation, GlobalTyping};
use CoreType::Prop;
use Term::{Bound as B, Global as C};
type T = Term<u32>;
fn op(k: u32, x: T, y: T) -> T {
    T::app(T::app(C(k), x), y)
}
fn eq(x: T, y: T) -> T {
    Eq(Set, x.into(), y.into())
}
fn at(x: T, y: T) -> T {
    op(0, x, y)
}
fn all(n: usize, mut g: T) -> T {
    for _ in 0..n {
        g = T::forall(Set, g);
    }
    g
}
fn check(skip: usize, rev: bool, wrong: bool, cap: usize) -> bool {
    let ty = GlobalTyping::from_lookup(|id| {
        let a = CoreType::arrow;
        Some(match id {
            0 | 1 | 4 | 5 | 6 => a(Set, a(Set, Set)),
            2 => a(Set, Set),
            3 => a(Set, a(a(Set, Set), Set)),
            7 => a(Set, a(Set, Prop)),
            _ => Set,
        })
    });
    let mut ctx = ProofContext::root(checked_foundation().unwrap(), ty)
        .extend_binder(Set)
        .extend_binder(Set);
    let project = |i| T::app(C(2), i);
    let graph = op(3, C(12), Lam(Set, op(4, B(0), C(13)).into()));
    let hs = [
        eq(B(0), graph),
        eq(B(1), project(C(11))),
        op(7, C(10), C(12)),
        op(7, C(11), C(12)),
    ];
    for (i, h) in hs.iter().enumerate() {
        if skip != i {
            ctx = ctx.extend_hypothesis(ctx.scoped_term(h).unwrap());
        }
    }
    let compose = all(3, eq(at(op(1, B(2), B(1)), B(0)), at(B(2), at(B(1), B(0)))));
    let eval = all(
        2,
        T::imp(
            op(7, B(1), C(12)),
            eq(at(project(B(1)), B(0)), at(B(0), B(1))),
        ),
    );
    let apply = T::forall(
        Set,
        T::forall(
            CoreType::arrow(Set, Set),
            T::forall(
                Set,
                T::imp(
                    op(7, B(0), B(2)),
                    eq(at(op(3, B(2), B(1)), B(0)), T::app(B(1), B(0))),
                ),
            ),
        ),
    );
    let point = all(
        3,
        eq(at(op(4, B(2), B(1)), B(0)), op(5, B(2), at(B(1), B(0)))),
    );
    let finish = all(2, eq(op(5, B(1), B(0)), op(6, B(1), B(0))));
    let mut laws = vec![
        ("compose", compose),
        ("eval", eval),
        ("graph", apply),
        ("point", point),
        ("finish", finish),
    ];
    if (4..9).contains(&skip) {
        laws.remove(skip - 4);
    }
    if rev {
        laws.reverse();
    }
    let first = at(op(1, B(1), B(0)), C(10));
    let arg = if wrong { C(10) } else { C(11) };
    let middle = at(op(4, C(10), C(13)), arg.clone());
    let last = op(6, C(10), at(C(13), arg));
    let goal = And(eq(first, middle.clone()).into(), eq(middle, last).into());
    check_using(&ctx, &laws, &goal, cap, super::super::super::try_prove)
}

#[test]
fn specializes_the_pointwise_law_at_the_same_projection() {
    for rev in [false, true] {
        assert!(check(99, rev, false, 512));
    }
    assert!(!check(99, false, true, 512));
}
#[test]
fn missing_guards_or_laws_leave_no_candidate_proof() {
    for i in 0..9 {
        assert!(!check(i, false, false, 512), "missing {i}");
    }
    assert!(!check(99, false, false, 1));
}
