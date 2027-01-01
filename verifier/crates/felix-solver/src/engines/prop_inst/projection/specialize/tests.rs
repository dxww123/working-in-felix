use super::*;
use crate::engines::prop_inst::test_support::check;
use felix_core::{checked_foundation, GlobalTyping};
use Term::{Bound, Global};

type T = Term<u32>;
fn app(id: u32, x: T) -> T {
    T::app(Global(id), x)
}
fn rel(x: T, y: T) -> T {
    T::app(app(3, x), y)
}
fn and(x: T, y: T) -> T {
    And(x.into(), y.into())
}
fn all(t: T) -> T {
    T::forall(Set, t)
}
fn eq(x: T, y: T) -> T {
    Eq(Set, x.into(), y.into())
}
fn verify(facts: &[T], goal: &T, cap: usize) -> bool {
    let typing = GlobalTyping::from_lookup(|n| match n {
        0..=2 => Some(CoreType::arrow(Set, Prop)),
        3 => Some(CoreType::arrow(Set, CoreType::arrow(Set, Prop))),
        4..=6 => Some(CoreType::arrow(Set, Set)),
        _ => Some(Set),
    });
    let mut ctx = ProofContext::root(checked_foundation().unwrap(), typing).extend_binder(Set);
    for t in facts {
        ctx = ctx.extend_hypothesis(ctx.scoped_term(t).unwrap());
    }
    check(&ctx, &[], goal, cap)
}

#[test]
fn project_both_directions_without_capturing_inner_variables() {
    let law = |t| all(all(T::imp(rel(Bound(1), Bound(0)), rel(t, Bound(1)))));
    let target = law(app(4, Bound(2)));
    let witness = and(app(0, app(4, Bound(0))), app(2, Bound(0)));
    for swap in [false, true] {
        let atom = app(1, Bound(0));
        let pair = if swap {
            and(law(Bound(2)), atom)
        } else {
            and(atom, law(Bound(2)))
        };
        for rev in [false, true] {
            let mut sides = [app(0, Bound(0)), pair.clone()];
            if rev {
                sides.reverse()
            }
            let [l, r] = sides;
            let def = all(Eq(Prop, l.into(), r.into()));
            assert!(!verify(std::slice::from_ref(&def), &target, 512));
            let facts = [def, witness.clone()];
            assert!(verify(&facts, &target, 512));
            assert!(!verify(&facts, &target, 2));
            for i in 0..2 {
                assert!(!verify(&facts, &law(app(4, Bound(i))), 512));
            }
        }
    }
}

/// The output only fixes z. Infer x from f(x)=f(outer) and y from
/// the quantified relation. The definition of z also needs g(y)=y.
fn example(rev: bool) -> (Vec<T>, T) {
    let equal = |a, b| if rev { eq(b, a) } else { eq(a, b) };
    let pair = |z: T| and(app(1, z.clone()), app(2, z));
    let guard = and(
        and(equal(app(4, Bound(2)), app(4, Bound(3))), app(0, Bound(2))),
        and(
            all(rel(Bound(2), Bound(0))),
            equal(Bound(0), app(6, app(5, Bound(1)))),
        ),
    );
    let law = all(all(all(T::imp(guard, pair(Bound(0))))));
    let y = Global(10);
    let z = Global(11);
    let facts = vec![
        law,
        app(0, Bound(0)),
        all(rel(y.clone(), Bound(0))),
        eq(app(5, y.clone()), y.clone()),
        eq(z.clone(), app(6, y)),
    ];
    (facts, pair(z))
}

#[test]
fn recover_hidden_arguments_and_transport_aliases_under_applications() {
    for rev in [false, true] {
        let (mut facts, goal) = example(rev);
        for _ in 0..2 {
            assert!(verify(&facts, &goal, 512));
            let bundled = and(facts[1].clone(), facts[2].clone());
            assert!(verify(
                &[
                    facts[0].clone(),
                    bundled,
                    facts[3].clone(),
                    facts[4].clone()
                ],
                &goal,
                512
            ));
            facts.reverse();
        }
    }
}

#[test]
fn incomplete_guard_or_budget_discards_the_derivation() {
    let (facts, goal) = example(false);
    for i in 0..facts.len() {
        let mut partial = facts.clone();
        partial.remove(i);
        assert!(!verify(&partial, &goal, 512), "missing {i}");
    }
    for cap in [1, 8, 24] {
        assert!(!verify(&facts, &goal, cap));
    }
    let mut malformed = facts;
    malformed[2] = all(rel(Bound(0), Bound(0)));
    assert!(!verify(&malformed, &goal, 512));
}
