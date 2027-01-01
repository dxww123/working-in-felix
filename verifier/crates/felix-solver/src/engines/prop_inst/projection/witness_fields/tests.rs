use super::*;
use crate::engines::prop_inst::test_support::check;
use felix_core::{checked_foundation, GlobalTyping};
use Term::Global;

type T = Term<u32>;
fn op(i: u32, x: T, y: T) -> T {
    T::app(T::app(Global(i), x), y)
}
fn all(x: T) -> T {
    T::forall(Set, x)
}
fn at(d: T, p: T) -> T {
    all(T::imp(op(0, d, Bound(0)), p))
}
fn packaged(input: bool, rev: bool, capture: bool) -> T {
    let d = if input { 3 } else { 4 };
    let name = if input {
        T::app(Global(9), Bound(2))
    } else if capture {
        Bound(0)
    } else {
        Bound(2)
    };
    let ty = op(1, Bound(0), Bound(d - 1));
    let bounded = at(Bound(d), op(2, Bound(1), name));
    let right = op(3, Bound(1), Bound(0));
    let extra = op(4, Bound(0), Bound(1));
    let tail = if !input {
        right
    } else if rev {
        T::and(right, extra)
    } else {
        T::and(extra, right)
    };
    let both = T::and(bounded, at(Bound(d), tail));
    Exists(
        Set,
        if rev {
            T::and(both, ty)
        } else {
            T::and(ty, both)
        }
        .into(),
    )
}
fn fixture(bits: usize) -> (Vec<T>, T, T) {
    let a = all(op(5, Bound(2), Bound(0)));
    let c = all(op(6, Bound(1), Bound(0)));
    let rule = all(all(T::imp(
        a,
        T::imp(c, packaged(true, bits & 1 != 0, false)),
    )));
    let mut facts = vec![
        all(op(5, Bound(3), Bound(0))),
        all(op(6, Bound(2), Bound(0))),
        T::eq_term(Set, Bound(0), T::app(Global(9), Bound(1))),
    ];
    if bits & 2 != 0 {
        facts.reverse();
    }
    (facts, rule, packaged(false, bits & 4 != 0, bits & 8 != 0))
}
fn verify(facts: &[T], rules: &[(&str, T)], goal: &T, cap: usize) -> bool {
    let a = CoreType::arrow;
    let typing = GlobalTyping::from_lookup(move |id| match id {
        9 => Some(a(Set, Set)),
        _ => Some(a(Set, a(Set, CoreType::Prop))),
    });
    let mut ctx = ProofContext::root(checked_foundation().unwrap(), typing);
    for _ in 0..3 {
        ctx = ctx.extend_binder(Set);
    }
    for h in facts {
        ctx = ctx.extend_hypothesis(ctx.scoped_term(h).unwrap());
    }
    check(&ctx, rules, goal, cap)
}
#[test]
fn witness_fields_keeps_a_common_witness_through_projections() {
    for bits in 0..8 {
        let (facts, rule, goal) = fixture(bits);
        assert!(verify(&facts, &[("rule", rule)], &goal, 384), "bits={bits}");
    }
}
#[test]
fn witness_fields_needs_all_guards_and_an_uncaptured_alias() {
    let (facts, rule, goal) = fixture(0);
    let laws = [("rule", rule)];
    for i in 0..facts.len() {
        let mut sub = facts.clone();
        sub.remove(i);
        assert!(!verify(&sub, &laws, &goal, 384), "missing {i}");
    }
    assert!(!verify(&facts, &[], &goal, 384));
    let (_, _, bad) = fixture(8);
    assert!(!verify(&facts, &laws, &bad, 384));
    for cap in [1, 4, 8] {
        assert!(!verify(&facts, &laws, &goal, cap));
    }
}
