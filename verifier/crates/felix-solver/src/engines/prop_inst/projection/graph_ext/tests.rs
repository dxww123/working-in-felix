use super::*;
use crate::engines::prop_inst::test_support::check;
use felix_core::{checked_foundation, GlobalTyping};
use Term::Global;
type T = Term<u32>;

fn bin(id: u32, x: T, y: T) -> T {
    T::app(T::app(Global(id), x), y)
}
fn eq(x: T, y: T) -> T {
    T::eq_term(Set, x, y)
}
fn guarded(d: T, t: T) -> T {
    T::forall(Set, T::imp(bin(2, Bound(0), d), t))
}
fn ext() -> T {
    let f = CoreType::arrow(Set, Set);
    let point = guarded(
        Bound(3),
        eq(T::app(Bound(2), Bound(0)), T::app(Bound(1), Bound(0))),
    );
    let out = eq(bin(0, Bound(2), Bound(1)), bin(0, Bound(2), Bound(0)));
    T::forall(Set, T::forall(f.clone(), T::forall(f, T::imp(point, out))))
}
fn verify(bits: usize, cap: usize) -> bool {
    let arrow = CoreType::arrow;
    let typing = GlobalTyping::from_lookup(move |id| match id {
        0 => Some(arrow(Set, arrow(arrow(Set, Set), Set))),
        1 => Some(arrow(Set, arrow(Set, Set))),
        2 => Some(arrow(Set, arrow(Set, CoreType::Prop))),
        _ => Some(Set),
    });
    let mut ctx = ProofContext::root(checked_foundation().unwrap(), typing).extend_binder(Set);
    let a = bin(1, Bound(0), Bound(1));
    let b = bin(1, Bound(1), Bound(0));
    let c = Bound(0);
    let graph = |x: T| bin(0, Global(3), Lam(Set, x.into()));
    let v = if bits & 8 != 0 { Bound(1) } else { c.clone() };
    let left = eq(graph(a.clone()), graph(b.clone()));
    let right = eq(graph(b.clone()), graph(v));
    let goal = T::and(left, right);
    let e1 = if bits & 1 == 0 {
        eq(a.clone(), b.clone())
    } else {
        eq(b.clone(), a)
    };
    let e2 = if bits & 16 == 0 { eq(b, c) } else { e1.clone() };
    let pair = if bits & 2 == 0 {
        T::and(e1, e2)
    } else {
        T::and(e2, e1)
    };
    let h = guarded(Global(if bits & 4 == 0 { 3 } else { 4 }), pair);
    ctx = ctx.extend_hypothesis(ctx.scoped_term(&h).unwrap());
    let rules = if bits & 32 == 0 {
        vec![("ext", ext())]
    } else {
        vec![]
    };
    check(&ctx, &rules, &goal, cap)
}
#[test]
fn graph_ext_checks_each_projection_beneath_the_domain_guard() {
    for bits in 0..4 {
        assert!(verify(bits, 384));
    }
}
#[test]
fn graph_ext_requires_the_law_the_domain_and_both_equalities() {
    for bits in [4, 8, 16, 32] {
        assert!(!verify(bits, 384));
    }
    for cap in [1, 4, 8] {
        assert!(!verify(0, cap));
    }
}
