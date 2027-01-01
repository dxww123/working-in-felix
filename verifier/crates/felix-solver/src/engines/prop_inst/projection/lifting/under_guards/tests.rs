use super::*;
use crate::engines::prop_inst::test_support::check_using;
use felix_core::{checked_foundation, GlobalTyping};
use Term::Global;

type T = Term<u32>;

fn rel(i: u32, a: T, b: T) -> T {
    T::app(T::app(Global(i), a), b)
}
fn and(a: T, b: T, reverse: bool) -> T {
    let (a, b) = if reverse { (b, a) } else { (a, b) };
    And(a.into(), b.into())
}
fn guard(a: T, body: T) -> T {
    T::forall(Set, T::imp(rel(0, a, Bound(0)), body))
}
fn output(x: T) -> T {
    Eq(
        Prop,
        Exists(Set, rel(1, x.clone(), Bound(0)).into()).into(),
        T::forall(Set, rel(2, x, Bound(0))).into(),
    )
}

fn fixture(bits: usize, capture: bool) -> (Vec<T>, T, T) {
    let x = Bound(2);
    let y = Bound(1);
    let ty = rel(3, Bound(1), Bound(0));
    let input = guard(
        x.clone(),
        and(
            rel(4, y.clone(), Bound(0)),
            rel(5, y, Bound(0)),
            bits & 1 != 0,
        ),
    );
    let rule = T::forall(
        Set,
        T::forall(Set, T::imp(ty.clone(), T::imp(input, output(x.clone())))),
    );
    let mut facts = vec![
        ty,
        guard(
            x.clone(),
            rel(4, if capture { Bound(0) } else { Bound(1) }, Bound(0)),
        ),
        and(
            rel(6, Bound(0), Bound(1)),
            guard(
                x.clone(),
                and(
                    rel(5, Bound(1), Bound(0)),
                    rel(6, Bound(1), Bound(0)),
                    bits & 2 != 0,
                ),
            ),
            bits & 4 != 0,
        ),
    ];
    if bits & 8 != 0 {
        facts.reverse();
    }
    (facts, rule, output(x))
}

fn verify(facts: &[T], laws: &[(&str, T)], goal: &T, cap: usize) -> bool {
    let typing =
        GlobalTyping::from_lookup(|_| Some(CoreType::arrow(Set, CoreType::arrow(Set, Prop))));
    let mut ctx = ProofContext::root(checked_foundation().unwrap(), typing)
        .extend_binder(Set)
        .extend_binder(Set);
    for fact in facts {
        ctx = ctx.extend_hypothesis(ctx.scoped_term(fact).unwrap());
    }
    check_using(&ctx, laws, goal, cap, super::super::try_prove)
}

#[test]
fn under_guards_recovers_hidden_argument_and_recombines_projections() {
    for bits in 0..16 {
        let (facts, rule, goal) = fixture(bits, false);
        assert!(verify(&facts, &[("rule", rule)], &goal, 384), "bits={bits}");
    }
}

#[test]
fn under_guards_rejects_capture_and_incomplete_evidence() {
    let (facts, rule, goal) = fixture(0, false);
    let laws = [("rule", rule)];
    for i in 0..facts.len() {
        let mut missing = facts.clone();
        missing.remove(i);
        assert!(!verify(&missing, &laws, &goal, 384), "missing {i}");
    }
    let (bad, _, _) = fixture(0, true);
    assert!(!verify(&bad, &laws, &goal, 384));
    let mut bad = facts.clone();
    bad[1] = guard(Bound(1), rel(4, Bound(1), Bound(0)));
    assert!(!verify(&bad, &laws, &goal, 384));
    assert!(!verify(&facts, &[], &goal, 384));
    for cap in [1, 4, 8] {
        assert!(!verify(&facts, &laws, &goal, cap));
    }
}
