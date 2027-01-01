use super::*;
use crate::engines::prop_inst::test_support::check_using;
use felix_core::{checked_foundation, GlobalTyping};
use Term::Global;

type T = Term<u32>;
type Rules = Vec<(&'static str, T)>;
fn app(n: u32, x: T) -> T {
    T::app(Global(n), x)
}
fn and(a: T, c: T) -> T {
    And(a.into(), c.into())
}
fn all(t: T) -> T {
    T::forall(Set, t)
}
fn eq(a: T, c: T) -> T {
    Eq(Set, a.into(), c.into())
}

// Two local names abbreviate F(x) and G(x). From two guarded bundles
// derive P(F(x)), Q(G(x)), F(x)=A(x) and G(x)=B(x). The final equation
// needs a projection from a separate guarded equivalence for P(F(x)).
fn example(rev: bool) -> (Vec<T>, Rules, T) {
    let bundle = |f, p, a| {
        let key = Bound(0);
        let value = app(f, Bound(1));
        let guard = if rev {
            eq(value, key.clone())
        } else {
            eq(key.clone(), value)
        };
        all(all(T::imp(
            guard,
            T::imp(
                app(6, Bound(1)),
                and(app(p, key.clone()), eq(key, app(a, Bound(1)))),
            ),
        )))
    };
    let rules = vec![
        ("left", bundle(0, 4, 2)),
        ("right", bundle(1, 5, 3)),
        (
            "conversion",
            all(T::imp(
                app(6, Bound(0)),
                Eq(
                    Prop,
                    app(4, app(0, Bound(0))).into(),
                    and(app(7, app(0, Bound(0))), app(8, Bound(0))).into(),
                ),
            )),
        ),
        (
            "bridge",
            all(T::imp(
                app(7, app(0, Bound(0))),
                eq(app(2, Bound(0)), app(3, Bound(0))),
            )),
        ),
    ];
    let name = |i, f| {
        if rev {
            eq(app(f, Global(10)), Bound(i))
        } else {
            eq(Bound(i), app(f, Global(10)))
        }
    };
    let facts = vec![name(0, 0), name(1, 1), app(6, Global(10))];
    let goal = and(
        and(app(4, Bound(0)), app(5, Bound(1))),
        and(app(6, Global(10)), eq(Bound(0), Bound(1))),
    );
    (facts, rules, goal)
}
fn verify(facts: &[T], laws: &[(&str, T)], goal: &T, cap: usize) -> bool {
    let typing = GlobalTyping::from_lookup(|n| match n {
        0..=3 => Some(CoreType::arrow(Set, Set)),
        4..=8 => Some(CoreType::arrow(Set, Prop)),
        _ => Some(Set),
    });
    let mut ctx = ProofContext::root(checked_foundation().unwrap(), typing)
        .extend_binder(Set)
        .extend_binder(Set);
    for f in facts {
        ctx = ctx.extend_hypothesis(ctx.scoped_term(f).unwrap());
    }
    check_using(&ctx, laws, goal, cap, try_prove)
}
#[test]
fn guarded_bundles_share_outputs_in_both_directions() {
    for rev in [false, true] {
        let (mut facts, mut rules, goal) = example(rev);
        for _ in 0..2 {
            assert!(verify(&facts, &rules, &goal, 512));
            rules.reverse();
            facts.reverse();
        }
    }
}
#[test]
fn guarded_bundles_require_every_law_and_local_definition() {
    let (facts, rules, goal) = example(false);
    for i in 0..facts.len() {
        let mut partial = facts.clone();
        partial.remove(i);
        assert!(!verify(&partial, &rules, &goal, 512));
    }
    for i in 0..rules.len() {
        let mut partial = rules.clone();
        partial.remove(i);
        assert!(!verify(&facts, &partial, &goal, 512));
    }
    for cap in [1, 8, 24, 36] {
        assert!(!verify(&facts, &rules, &goal, cap));
    }
    let mut bad = rules;
    bad[3].1 = all(T::imp(
        app(7, app(1, Bound(0))),
        eq(app(2, Bound(0)), app(3, Bound(0))),
    ));
    assert!(!verify(&facts, &bad, &goal, 512));
}
