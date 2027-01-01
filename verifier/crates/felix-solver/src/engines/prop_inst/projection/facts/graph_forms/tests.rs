use super::*;
use crate::engines::prop_inst::test_support::check;
use felix_core::{checked_foundation, GlobalTyping};
use Term::Global;
type T = Term<u32>;
type Laws = Vec<(&'static str, T)>;
fn op(i: u32, x: T, y: T) -> T {
    T::app(T::app(Global(i), x), y)
}
fn mem(x: T, d: T) -> T {
    T::app(T::app(Intrinsic(CoreIntrinsicTag::Member), x), d)
}
fn eq(a: T, c: T) -> T {
    T::eq_term(Set, a, c)
}
fn all(t: T) -> T {
    T::forall(Set, t)
}
fn family(t: T) -> T {
    T::forall(CoreType::arrow(Set, Set), t)
}
fn graph_of(x: T) -> T {
    op(0, Global(10), Lam(Set, op(2, x, Bound(0)).into()))
}
fn fixture(point: bool, reverse: bool) -> (Vec<T>, Laws, T) {
    let d = Global(10);
    let k = Global(11);
    let type_rule = all(all(family(T::imp(
        all(T::imp(
            mem(Bound(0), Bound(3)),
            mem(T::app(Bound(1), Bound(0)), Bound(2)),
        )),
        mem(op(0, Bound(2), Bound(0)), op(1, Bound(2), Bound(1))),
    ))));
    let domain = all(T::eq_term(
        CoreType::Prop,
        mem(Bound(0), d.clone()),
        T::and(mem(Bound(0), k.clone()), mem(Bound(0), d.clone())),
    ));
    let closed = all(all(T::imp(
        T::and(mem(Bound(1), k.clone()), mem(Bound(0), k.clone())),
        mem(op(2, Bound(1), Bound(0)), k.clone()),
    )));
    let mut rules = vec![("type", type_rule), ("domain", domain), ("closed", closed)];
    if point {
        rules.push((
            "evaluate",
            all(family(all(T::imp(
                mem(Bound(0), Bound(2)),
                eq(
                    op(3, op(0, Bound(2), Bound(1)), Bound(0)),
                    T::app(Bound(1), Bound(0)),
                ),
            )))),
        ));
    } else {
        rules.push((
            "definition",
            all(eq(T::app(Global(4), Bound(0)), graph_of(Bound(1)))),
        ));
    }
    let mut facts = vec![];
    for i in 0..2 {
        facts.push(mem(Bound(i + 2), k.clone()));
        let v = if point {
            graph_of(Bound(i + 3))
        } else {
            T::app(Global(4), Bound(i + 2))
        };
        facts.push(if reverse {
            eq(v, Bound(i))
        } else {
            eq(Bound(i), v)
        });
    }
    if reverse {
        facts.reverse();
        rules.reverse();
    }
    let space = op(1, d.clone(), k);
    let types = T::and(mem(Bound(0), space.clone()), mem(Bound(1), space));
    let field = |i: usize| eq(op(3, Bound(i + 1), Bound(0)), op(2, Bound(i + 3), Bound(0)));
    let goal = if point {
        T::and(
            types,
            all(T::imp(mem(Bound(0), d), T::and(field(0), field(1)))),
        )
    } else {
        types
    };
    (facts, rules, goal)
}
fn verify(facts: &[T], laws: &[(&str, T)], goal: &T, cap: usize) -> bool {
    let a = CoreType::arrow;
    let typing = GlobalTyping::from_lookup(move |id| match id {
        0 => Some(a(Set, a(a(Set, Set), Set))),
        1..=3 => Some(a(Set, a(Set, Set))),
        4 => Some(a(Set, Set)),
        _ => Some(Set),
    });
    let mut ctx = ProofContext::root(checked_foundation().unwrap(), typing);
    for _ in 0..4 {
        ctx = ctx.extend_binder(Set);
    }
    for f in facts {
        ctx = ctx.extend_hypothesis(ctx.scoped_term(f).unwrap());
    }
    check(&ctx, laws, goal, cap)
}
#[test]
fn graph_forms_replays_both_named_definitions_and_local_maps() {
    for point in [false, true] {
        for rev in [false, true] {
            let (facts, laws, goal) = fixture(point, rev);
            assert!(
                verify(&facts, &laws, &goal, 512),
                "point={point}, rev={rev}"
            );
        }
    }
}
#[test]
fn graph_forms_requires_closure_definition_and_domains() {
    for point in [false, true] {
        let (facts, laws, goal) = fixture(point, false);
        for i in 0..facts.len() {
            let mut sub = facts.clone();
            sub.remove(i);
            assert!(!verify(&sub, &laws, &goal, 512), "missing fact {i}");
        }
        for i in 0..laws.len() {
            let mut sub = laws.clone();
            sub.remove(i);
            assert!(!verify(&facts, &sub, &goal, 512), "missing law {i}");
        }
        for cap in [1, 4, 10] {
            assert!(!verify(&facts, &laws, &goal, cap));
        }
    }
}
