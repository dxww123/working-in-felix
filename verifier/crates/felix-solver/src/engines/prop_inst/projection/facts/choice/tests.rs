use super::*;
use crate::engines::prop_inst::test_support::check;
use felix_core::{checked_foundation, logical_selection_witness, GlobalTyping};
use Term::{Bound, Global};
type T = Term<u32>;

fn example(rev: bool, inner_first: bool) -> (Vec<T>, T) {
    let p = |x| T::app(Global(0), x);
    let q = |x| T::forall(Set, T::app(T::app(Global(1), Bound(0)), x));
    let bundle = |x, y| {
        if inner_first {
            T::and(q(y), p(x))
        } else {
            T::and(p(x), q(y))
        }
    };
    let selected = T::app(LogicalSelect(Set), T::lam(Set, bundle(Bound(0), Bound(1))));
    let alias = if rev {
        T::eq_term(Set, selected, Bound(0))
    } else {
        T::eq_term(Set, Bound(0), selected)
    };
    let facts = vec![
        alias,
        p(Bound(1)),
        T::and(q(Bound(2)), p(Global(10))),
        p(Global(11)),
    ];
    (facts, bundle(Bound(0), Bound(1)))
}

fn verify(facts: &[T], goal: &T, law: bool, cap: usize) -> bool {
    let typing = GlobalTyping::from_lookup(|id| {
        Some(match id {
            0 => CoreType::arrow(Set, CoreType::Prop),
            1 => CoreType::arrow(Set, CoreType::arrow(Set, CoreType::Prop)),
            _ => Set,
        })
    });
    let mut ctx = ProofContext::root(checked_foundation().unwrap(), typing)
        .extend_binder(Set)
        .extend_binder(Set);
    for f in facts {
        ctx = ctx.extend_hypothesis(ctx.scoped_term(f).unwrap());
    }
    let mut laws = vec![];
    if law {
        laws.push((
            "renamed",
            logical_selection_witness(Set)
                .eliminate_void::<u32>()
                .term()
                .clone(),
        ));
    }
    check(&ctx, &laws, goal, cap)
}

#[test]
fn named_choice_checks_the_whole_predicate_under_binders() {
    for rev in [false, true] {
        for first in [false, true] {
            let (mut facts, goal) = example(rev, first);
            for _ in 0..2 {
                assert!(verify(&facts, &goal, true, 512));
                assert!(!verify(&facts, &goal, false, 512));
                facts.reverse();
            }
        }
    }
}

#[test]
fn named_choice_rejects_mixed_witnesses_and_partial_proofs() {
    let (facts, goal) = example(false, false);
    for i in 0..3 {
        let mut subset = facts.clone();
        subset.remove(i);
        assert!(!verify(&subset, &goal, true, 512), "missing fact {i}");
    }
    for cap in [1, 10, 24] {
        assert!(!verify(&facts, &goal, true, cap));
    }
    let mut bad = facts;
    bad[2] = T::forall(Set, T::app(T::app(Global(1), Bound(0)), Bound(0)));
    assert!(!verify(&bad, &goal, true, 512));
}
