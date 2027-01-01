use super::*;
use test_support::check_using;
use CanonicalTerm::{self as T, Bound, Global};
use CoreType::{Prop, Set};

fn context() -> ProofContext<u32> {
    let types = felix_core::GlobalTyping::from_lookup(|id: &u32| match id {
        0 => Some(CoreType::arrow(Set, Prop)),
        1 => Some(CoreType::arrow(Set, CoreType::arrow(Set, Prop))),
        2 => Some(CoreType::arrow(Set, Set)),
        _ => Some(Set),
    });
    ProofContext::root(felix_core::checked_foundation().unwrap(), types)
}
fn given(ctx: &ProofContext<u32>, term: T<u32>) -> ProofContext<u32> {
    ctx.extend_hypothesis(ctx.scoped_term(&term).unwrap())
}
fn all(n: usize, t: T<u32>) -> T<u32> {
    (0..n).fold(t, |acc, _| T::forall(Set, acc))
}

#[test]
fn finite_minimum_needs_the_predicate_and_an_actual_comparison() {
    let relation = |a, b| T::app(T::app(Global(1), a), b);
    let good = |x| T::app(Global(0), x);
    let reflexive = all(1, relation(Bound(0), Bound(0)));
    let total = all(
        2,
        T::Or(
            relation(Bound(1), Bound(0)).into(),
            relation(Bound(0), Bound(1)).into(),
        ),
    );
    let transitive = all(
        3,
        T::imp(
            relation(Bound(2), Bound(1)),
            T::imp(relation(Bound(1), Bound(0)), relation(Bound(2), Bound(0))),
        ),
    );
    let laws = [
        ("transitivity", transitive),
        ("reflexivity", reflexive),
        ("comparison", total),
    ];
    for start in [10, 24] {
        let mut ctx = context();
        let mut body = good(Bound(0));
        for i in start..start + 4 {
            ctx = given(&ctx, good(Global(i)));
            body = T::And(body.into(), relation(Bound(0), Global(i)).into());
        }
        let goal = T::Exists(Set, body.into());
        assert!(!check_using(
            &context(),
            &laws,
            &goal,
            2048,
            bounds::try_prove
        ));
        assert!(!check_using(
            &ctx,
            &laws[..2],
            &goal,
            2048,
            bounds::try_prove
        ));
        assert!(check_using(&ctx, &laws, &goal, 2048, bounds::try_prove));
        assert!(!check_using(&ctx, &laws, &goal, 8, bounds::try_prove));
    }
}

#[test]
fn a_local_cycle_does_not_make_an_unrelated_element_periodic() {
    let image = |x| T::app(Global(2), x);
    let good = |x| T::app(Global(0), x);
    let eq = |a: T<u32>, b: T<u32>| T::Eq(Set, a.into(), b.into());
    let cycle = given(
        &given(&context(), eq(image(Global(7)), Global(8))),
        eq(image(Global(8)), Global(7)),
    );
    let target = eq(image(image(Global(19))), Global(19));
    let law = all(
        1,
        T::imp(good(Bound(0)), eq(image(image(Bound(0))), Bound(0))),
    );
    let mut premises = vec![("irrelevant", good(Global(7))), ("guarded", law)];
    for _ in 0..2 {
        assert!(!check_using(
            &cycle,
            &premises,
            &target,
            2048,
            orbit::try_prove
        ));
        let full = given(&cycle, good(Global(19)));
        assert!(check_using(
            &full,
            &premises,
            &target,
            2048,
            orbit::try_prove
        ));
        assert!(!check_using(&full, &premises, &target, 1, orbit::try_prove));
        premises.reverse();
    }
}
