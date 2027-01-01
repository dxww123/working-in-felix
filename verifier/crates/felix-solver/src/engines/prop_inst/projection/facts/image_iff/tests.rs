use super::*;
use crate::engines::prop_inst::test_support::check_using;
use felix_core::{checked_foundation, GlobalTyping};
use Term::{Global as C, Truth};
type T = Term<u32>;
fn u(k: u32, a: T) -> T {
    T::app(C(k), a)
}
fn op(k: u32, a: T, b: T) -> T {
    T::app(u(k, a), b)
}
fn pred(k: u32, a: T, b: T, c: T) -> T {
    T::app(op(k, a, b), c)
}
fn eq(a: T, b: T) -> T {
    Eq(Set, a.into(), b.into())
}
fn iff(a: T, b: T) -> T {
    Eq(Prop, a.into(), b.into())
}
fn and(a: T, b: T) -> T {
    And(a.into(), b.into())
}
fn all(n: usize, mut x: T) -> T {
    for _ in 0..n {
        x = T::forall(Set, x);
    }
    x
}
fn app(a: T, b: T) -> T {
    op(5, a, b)
}
fn mem(x: T, a: T) -> T {
    inside(&x, &a)
}
fn fun(x: T) -> T {
    and(u(15, x.clone()), u(16, x))
}
fn dom(x: T) -> T {
    u(17, x)
}
fn inter(x: T, y: T) -> T {
    op(19, x, y)
}
fn image(x: T, y: T) -> T {
    op(18, x, y)
}
fn carrier(x: T) -> T {
    u(8, x)
}
fn wrap(x: T) -> T {
    u(10, x)
}
fn kernel(x: T, y: T) -> T {
    op(7, x, y)
}
fn laws() -> Vec<(&'static str, T)> {
    use Term::Bound as B;
    let imp = T::imp;
    let bij = || mem(B(2), op(12, B(1), B(0)));
    let typ = || mem(B(2), op(14, B(1), B(0)));
    let inj = all(
        1,
        imp(
            mem(B(0), dom(B(1))),
            all(
                1,
                imp(
                    mem(B(0), dom(B(2))),
                    imp(eq(app(B(2), B(1)), app(B(2), B(0))), eq(B(1), B(0))),
                ),
            ),
        ),
    );
    let witness = Exists(
        Set,
        and(mem(B(0), inter(dom(B(3)), B(1))), eq(B(2), app(B(3), B(0)))).into(),
    );
    vec![
        (
            "membership",
            all(
                4,
                imp(
                    pred(6, B(3), B(2), B(1)),
                    iff(
                        mem(B(0), kernel(B(3), B(2))),
                        and(mem(B(0), carrier(B(2))), eq(app(B(3), B(0)), u(9, B(1)))),
                    ),
                ),
            ),
        ),
        (
            "carrier",
            all(1, and(eq(carrier(wrap(B(0))), carrier(B(0))), Truth)),
        ),
        ("mapping", all(3, imp(pred(11, B(2), B(1), B(0)), bij()))),
        ("bijection", all(3, iff(bij(), and(Truth, u(13, B(2)))))),
        ("typed", all(3, imp(bij(), typ()))),
        (
            "at",
            all(
                4,
                imp(
                    mem(B(3), op(14, B(2), B(1))),
                    imp(mem(B(0), B(2)), mem(app(B(3), B(0)), B(1))),
                ),
            ),
        ),
        ("functional", all(3, imp(typ(), fun(B(2))))),
        (
            "domain",
            all(3, iff(typ(), and(eq(B(1), dom(B(2))), u(15, B(2))))),
        ),
        ("injectivity", all(1, imp(fun(B(0)), iff(u(13, B(0)), inj)))),
        (
            "intro",
            all(
                3,
                imp(
                    fun(B(2)),
                    imp(
                        mem(B(1), inter(dom(B(2)), B(0))),
                        mem(app(B(2), B(1)), image(B(2), B(0))),
                    ),
                ),
            ),
        ),
        (
            "elim",
            all(
                3,
                imp(fun(B(2)), imp(mem(B(1), image(B(2), B(0))), witness)),
            ),
        ),
        (
            "both",
            all(
                3,
                imp(
                    and(mem(B(2), B(1)), mem(B(2), B(0))),
                    mem(B(2), inter(B(1), B(0))),
                ),
            ),
        ),
        (
            "right",
            all(3, imp(mem(B(2), inter(B(1), B(0))), mem(B(2), B(0)))),
        ),
        (
            "subset",
            all(
                2,
                iff(
                    op(20, B(1), B(0)),
                    all(1, imp(mem(B(0), B(2)), mem(B(0), B(1)))),
                ),
            ),
        ),
    ]
}
fn check(drop: usize, rev: bool, bad: bool, cap: usize) -> bool {
    let gt = GlobalTyping::from_lookup(|id| {
        let arr = CoreType::arrow;
        Some(match id {
            5 | 7 | 12 | 14 | 18 | 19 => arr(Set, arr(Set, Set)),
            6 | 11 => arr(Set, arr(Set, arr(Set, Prop))),
            8 | 9 | 10 | 17 => arr(Set, Set),
            13 | 15 | 16 => arr(Set, Prop),
            20 => arr(Set, arr(Set, Prop)),
            _ => Set,
        })
    });
    let mut ctx = ProofContext::root(checked_foundation().unwrap(), gt);
    for _ in 0..4 {
        ctx = ctx.extend_binder(Set);
    }
    let (x, f, q, s) = (Bound(0), Bound(1), Bound(2), Bound(3));
    let facts = [
        and(
            pred(6, q.clone(), wrap(C(25)), C(27)),
            eq(kernel(q.clone(), wrap(C(25))), C(24)),
        ),
        pred(11, f.clone(), C(21), carrier(C(25))),
        op(20, s.clone(), if bad { C(28) } else { C(22) }),
        eq(C(24), image(f.clone(), s.clone())),
        eq(C(21), C(22)),
    ];
    for fact in &facts {
        ctx = ctx.extend_hypothesis(ctx.scoped_term(fact).unwrap());
    }
    let fx = app(f, x.clone());
    let mid = mem(fx.clone(), C(24));
    let goal = T::imp(
        mem(x.clone(), C(22)),
        and(
            iff(eq(app(q, fx), u(9, C(27))), mid.clone()),
            iff(mid, mem(x, s)),
        ),
    );
    let mut laws = laws();
    if drop < laws.len() {
        laws.remove(drop);
    }
    if rev {
        laws.reverse();
    }
    check_using(&ctx, &laws, &goal, cap, super::super::super::try_prove)
}
#[test]
fn an_image_witness_reflects_membership_only_after_both_domains_are_proved() {
    assert!(check(99, false, false, 512));
    assert!(check(99, true, false, 512));
    assert!(!check(99, false, true, 512));
    assert!(!check(99, false, false, 1));
}
#[test]
fn an_incomplete_chain_never_proves_the_goal() {
    for i in 0..laws().len() {
        assert!(!check(i, false, false, 512), "removed {i}");
    }
}
