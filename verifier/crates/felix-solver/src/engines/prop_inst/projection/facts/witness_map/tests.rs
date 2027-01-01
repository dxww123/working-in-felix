use super::*;
use crate::engines::prop_inst::test_support::check;
use felix_core::{checked_foundation, GlobalTyping};
use Term::Global;

type T = Term<u32>;
fn relation(a: T, b: T) -> T {
    T::app(T::app(Global(0), a), b)
}
fn mem(a: T, b: T) -> T {
    T::app(T::app(Intrinsic(CoreIntrinsicTag::Member), a), b)
}
fn op(x: T) -> T {
    T::app(Global(1), x)
}
fn law(lhs: T, rhs: T) -> T {
    T::forall(Set, T::forall(Set, Eq(Prop, lhs.into(), rhs.into())))
}

fn laws(swap: bool) -> [(&'static str, T); 2] {
    let subset = law(
        relation(Bound(1), Bound(0)),
        T::forall(
            Set,
            T::imp(mem(Bound(0), Bound(2)), mem(Bound(0), Bound(1))),
        ),
    );
    let a = mem(Bound(0), Bound(2));
    let b = mem(Bound(1), Bound(0));
    let (left, right) = if swap { (b, a) } else { (a, b) };
    let image = law(
        mem(Bound(0), op(Bound(1))),
        Exists(Set, And(left.into(), right.into()).into()),
    );
    [("inclusion", subset), ("constructor", image)]
}
fn example(bits: usize) -> (Vec<T>, T) {
    let src = Bound(0);
    let dst = T::app(Global(2), Bound(1));
    let mut facts = vec![relation(src.clone(), dst.clone())];
    let mut name = |bit: usize, id, t| {
        if bits & bit == 0 {
            return op(t);
        }
        let (a, b) = (Global(id), op(t));
        let (l, r) = if bits & (bit << 2) == 0 {
            (a.clone(), b)
        } else {
            (b, a.clone())
        };
        facts.push(Eq(Set, l.into(), r.into()));
        a
    };
    let goal = relation(name(1, 4, src), name(2, 5, dst));
    (facts, goal)
}
fn verify(facts: &[T], laws: &[(&str, T)], goal: &T, cap: usize) -> bool {
    let typing = GlobalTyping::from_lookup(|n| match n {
        0 => Some(CoreType::arrow(Set, CoreType::arrow(Set, Prop))),
        1 | 2 => Some(CoreType::arrow(Set, Set)),
        _ => Some(Set),
    });
    let mut ctx = ProofContext::root(checked_foundation().unwrap(), typing)
        .extend_binder(Set)
        .extend_binder(Set);
    for f in facts {
        ctx = ctx.extend_hypothesis(ctx.scoped_term(f).unwrap());
    }
    check(&ctx, laws, goal, cap)
}

#[test]
fn lift_uses_the_same_witness_under_aliases_in_either_direction() {
    for bits in 0..16 {
        let (mut facts, goal) = example(bits);
        for swap in [false, true] {
            let mut rules = laws(swap);
            for _ in 0..2 {
                assert!(
                    verify(&facts, &rules, &goal, 512),
                    "bits {bits} swap {swap}"
                );
                facts.reverse();
                rules.reverse();
            }
        }
    }
}

#[test]
fn lift_requires_both_definitions_the_aliases_and_the_right_direction() {
    let (mut facts, goal) = example(3);
    let rules = laws(false);
    for i in 0..facts.len() {
        let mut partial = facts.clone();
        partial.remove(i);
        assert!(!verify(&partial, &rules, &goal, 512));
    }
    for rule in &rules {
        assert!(!verify(&facts, std::slice::from_ref(rule), &goal, 512));
    }
    for cap in [1, 12, 24] {
        assert!(!verify(&facts, &rules, &goal, cap));
    }
    facts[0] = relation(T::app(Global(2), Bound(1)), Bound(0));
    assert!(!verify(&facts, &rules, &goal, 512));
}

#[test]
fn lift_does_not_assume_monotonicity_of_the_constructor() {
    let (facts, goal) = example(3);
    let mut rules = laws(false);
    // The source supplies A ∈ Y but the target demands B ∈ Y.
    // A ⊆ B cannot justify that substitution.
    let condition = mem(Bound(2), Bound(0));
    let other = mem(Bound(1), Bound(0));
    rules[1].1 = law(
        mem(Bound(0), op(Bound(1))),
        Exists(Set, And(condition.into(), other.into()).into()),
    );
    assert!(!verify(&facts, &rules, &goal, 512));
}
