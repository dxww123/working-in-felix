use super::super::test_support::check;
mod chains;
mod contracts;
mod operands;
mod transport;
use super::*;
use felix_core::{checked_foundation, GlobalTyping};
use CoreType::{Prop, Set};
use Term::{Bound, Global};

type T = Term<u32>;
fn context() -> ProofContext<u32> {
    let types = GlobalTyping::from_lookup(|id: &u32| match id {
        0..=2 => Some(CoreType::arrow(Set, Prop)),
        3 => Some(CoreType::arrow(Set, CoreType::arrow(Set, Prop))),
        4 => Some(CoreType::arrow(Set, CoreType::arrow(Set, Set))),
        5..=7 => Some(CoreType::arrow(Set, Set)),
        _ => Some(Set),
    });
    ProofContext::root(checked_foundation().unwrap(), types)
}
fn unary(id: u32, x: T) -> T {
    Term::app(Global(id), x)
}
fn binary(id: u32, x: T, y: T) -> T {
    Term::app(unary(id, x), y)
}
fn eq(a: T, b: T) -> T {
    Term::Eq(Set, a.into(), b.into())
}
fn and(a: T, b: T) -> T {
    Term::And(a.into(), b.into())
}
fn given(ctx: &ProofContext<u32>, t: T) -> ProofContext<u32> {
    ctx.extend_hypothesis(ctx.scoped_term(&t).unwrap())
}

#[test]
fn pointwise_rewrite_checks_the_input_alias_and_the_guard_alias() {
    let ctx = context().extend_binder(Set);
    let local = Term::forall(
        Set,
        Term::imp(
            unary(0, Bound(0)),
            and(
                binary(3, Bound(0), Global(8)),
                unary(1, binary(4, Bound(1), Bound(0))),
            ),
        ),
    );
    let rule = Term::forall(
        Set,
        Term::forall(
            Set,
            Term::imp(
                binary(3, Bound(0), unary(6, Bound(1))),
                eq(binary(4, unary(5, Bound(1)), Bound(0)), unary(7, Bound(0))),
            ),
        ),
    );
    let goal = Term::forall(
        Set,
        Term::imp(
            unary(0, Bound(0)),
            and(
                unary(1, binary(4, Bound(1), Bound(0))),
                eq(binary(4, Bound(1), Bound(0)), unary(7, Bound(0))),
            ),
        ),
    );
    let laws = [("irrelevant", unary(0, Global(11))), ("projection", rule)];
    let base = given(&ctx, local);
    let first = given(&base, eq(Bound(0), unary(5, Global(9))));
    let second = eq(Global(8), unary(6, Global(9)));
    assert!(!check(&first, &laws, &goal, 2048));
    assert!(!check(&given(&base, second.clone()), &laws, &goal, 2048));
    let full = given(&first, second);
    assert!(check(&full, &laws, &goal, 2048));
    assert!(!check(&full, &laws, &goal, 2));

    // Equations about another head must not displace the guarded rewrite.
    let mut mixed: Vec<_> = (0..63)
        .map(|i| {
            (
                "other",
                Term::forall(Set, eq(unary(6, Bound(0)), Global(100 + i))),
            )
        })
        .collect();
    mixed.push(laws[1].clone());
    for _ in 0..2 {
        assert!(check(&full, &mixed, &goal, 2048));
        assert!(!check(&first, &mixed, &goal, 2048));
        assert!(!check(&full, &mixed, &goal, 2));
        mixed.reverse();
    }
}

#[test]
fn matching_guard_projection_survives_unrelated_conjunctions() {
    let all = |t| Term::forall(Set, t);
    let p = unary(0, Bound(0));
    let q = unary(1, Bound(0));
    let r = unary(2, Bound(0));
    let required = unary(1, Global(10));
    let source = all(Term::imp(
        p.clone(),
        Term::imp(required.clone(), and(q.clone(), p.clone())),
    ));
    let consumer = all(Term::imp(q, r.clone()));
    let goal = all(Term::imp(p.clone(), r));
    let base = given(&context(), all(Term::imp(p.clone(), p.clone())));
    let full = given(&base, required);
    let mut laws: Vec<_> = (0..32)
        .map(|i| {
            let noise = and(p.clone(), unary(0, Global(100 + i)));
            ("other", all(Term::imp(p.clone(), noise)))
        })
        .collect();
    laws.extend([("contract", source), ("apply", consumer)]);
    for _ in 0..2 {
        assert!(check(&full, &laws, &goal, 2048));
        assert!(!check(&base, &laws, &goal, 2048));
        assert!(!check(&full, &laws, &goal, 1));
        laws.reverse();
    }
}

#[test]
fn derived_aliases_supply_a_witness_and_preserve_its_quantified_contract() {
    let ctx = context().extend_binder(Set);
    let contract = Term::forall(
        Set,
        Term::imp(
            unary(0, Bound(0)),
            and(binary(3, Bound(1), Bound(0)), unary(1, Bound(0))),
        ),
    );
    let result = and(
        and(unary(1, Bound(1)), eq(unary(6, Bound(1)), Bound(0))),
        contract,
    );
    let define = Term::imp(
        unary(0, Bound(2)),
        Term::imp(
            eq(Bound(1), unary(5, Bound(2))),
            Term::imp(eq(Bound(0), unary(7, Bound(1))), result),
        ),
    );
    let define = (0..3).fold(define, |t, _| Term::forall(Set, t));
    let transfer = Term::forall(
        Set,
        Term::imp(unary(1, Bound(0)), unary(2, unary(6, Bound(0)))),
    );
    let target = Term::Exists(
        Set,
        and(
            unary(2, Bound(0)),
            Term::forall(
                Set,
                Term::imp(unary(0, Bound(0)), binary(3, Bound(1), Bound(0))),
            ),
        )
        .into(),
    );
    let mut laws = vec![("package", define), ("transfer", transfer)];
    assert!(!check(&ctx, &laws, &target, 2048));
    let ctx = given(&ctx, unary(0, Bound(0)));
    assert!(!check(&ctx, &laws[..1], &target, 2048));
    assert!(check(&ctx, &laws, &target, 2048));
    laws.reverse();
    laws[0].0 = "renamed";
    laws.insert(0, ("distractor", unary(1, Global(19))));
    assert!(check(&ctx, &laws, &target, 2048));
    assert!(!check(&ctx, &laws, &target, 2));
}

#[test]
fn cyclic_and_forward_definitions_cannot_instantiate_a_missing_slot() {
    let slots = vec![Some(Global(20)), None, None];
    for rhs in [Bound(1), Bound(0)] {
        assert!(witness::defined(&eq(Bound(1), unary(6, rhs)), &slots).is_none());
    }
}

#[test]
fn nested_elimination_needs_the_outer_fact_inner_guard_and_alias() {
    let ctx = context().extend_binder(Set);
    let rule = Term::forall(
        Set,
        Term::imp(
            unary(1, Bound(0)),
            and(
                unary(0, binary(4, Bound(1), Bound(0))),
                binary(3, Bound(1), Bound(0)),
            ),
        ),
    );
    let contract = and(rule, unary(2, Bound(0)));
    let premise = unary(0, Bound(0));
    for (a, b) in [(premise.clone(), contract.clone()), (contract, premise)] {
        let definition = Term::forall(Set, Term::Eq(Prop, a.into(), b.into()));
        let base = given(&ctx, definition);
        let goal = and(unary(0, Bound(0)), binary(3, Global(9), Global(8)));
        let facts = [
            unary(0, Global(9)),
            unary(1, Global(8)),
            eq(binary(4, Global(9), Global(8)), Bound(0)),
        ];
        for shift in 0..facts.len() {
            let mut sub = base.clone();
            for n in 0..facts.len() {
                assert!(!check(&sub, &[], &goal, 512));
                sub = given(&sub, facts[(n + shift) % facts.len()].clone());
            }
            assert!(check(&sub, &[], &goal, 512));
            assert!(!check(&sub, &[], &goal, 1));
        }
    }
}

#[test]
fn pointwise_cases_require_every_branch_and_the_cover() {
    let p = |x| unary(1, x);
    let q = |x| unary(2, x);
    let a = Global(41);
    let b = Global(37);
    let cases = Term::Or(
        eq(Bound(0), a.clone()).into(),
        eq(Bound(0), b.clone()).into(),
    );
    let conclusion = Term::forall(Set, Term::imp(p(Bound(0)), q(Bound(0))));
    let ctx = given(&context(), q(a.clone()));
    let no_cover = given(&ctx, q(b.clone()));
    assert!(!check(&no_cover, &[], &conclusion, 2048));
    for cover in [
        Term::imp(p(Bound(0)), cases.clone()),
        Term::Eq(Prop, p(Bound(0)).into(), cases.into()),
    ] {
        let base = given(&ctx, Term::forall(Set, cover));
        assert!(!check(&base, &[], &conclusion, 2048));
        let full = given(&base, q(b.clone()));
        assert!(check(&full, &[], &conclusion, 2048));
        assert!(!check(&full, &[], &conclusion, 1));
    }
}

#[test]
fn missing_intermediate_is_bound_by_the_inferred_fact() {
    // R(f(x), y) follows from R(f(x), g(x)) and S(g(x), y).
    // The rule providing g(x) is not allowed to supply its own side condition.
    let relation = |x, y| binary(3, x, y);
    let value = |x| unary(5, x);
    let side = |x| unary(6, x);
    let sup = Global(12);
    let x = Global(13);
    let source = Term::forall(
        Set,
        Term::imp(
            unary(0, Bound(0)),
            relation(value(Bound(0)), side(Bound(0))),
        ),
    );
    let transport = Term::imp(
        relation(Bound(2), Bound(1)),
        Term::imp(relation(Bound(1), Bound(0)), relation(Bound(2), Bound(0))),
    );
    let transport = (0..3).fold(transport, |b, _| Term::forall(Set, b));
    let goal = relation(value(x.clone()), sup.clone());
    let ctx = given(&context(), unary(0, x.clone()));
    let full = given(&ctx, relation(side(x), sup));
    let mut laws = [("derive", source), ("transport", transport)];
    for _ in 0..2 {
        laws.reverse();
        assert!(!check(&ctx, &laws, &goal, 2048));
        assert!(!check(&full, &laws[..1], &goal, 2048));
        assert!(check(&full, &laws, &goal, 2048));
        assert!(!check(&full, &laws, &goal, 1));
    }

    // An unrelated guarded conjunction used to preempt the join entirely.
    let distractor = Term::forall(
        Set,
        Term::imp(
            unary(1, Bound(0)),
            and(unary(0, Bound(0)), unary(2, Bound(0))),
        ),
    );
    for count in [0, 24, 61] {
        let mut mixed: Vec<_> = (0..count)
            .map(|i| {
                (
                    "other",
                    Term::forall(Set, unary(2, binary(4, Bound(0), Global(100 + i)))),
                )
            })
            .collect();
        mixed.push(("unrelated", distractor.clone()));
        mixed.extend(laws.clone());
        for _ in 0..2 {
            assert!(check(&full, &mixed, &goal, 2048));
            assert!(!check(&ctx, &mixed, &goal, 2048));
            assert!(!check(&full, &mixed, &goal, 1));
            mixed.reverse();
        }
    }
}

/// The witness and the outer argument live at different binder depths.
/// Only a pointwise equivalence guarded by the actual two conditions fits.
#[test]
fn lifting_keeps_the_witness_and_discharges_both_guards() {
    use super::super::test_support::check_using;
    let iff = |a: T, b: T| Term::Eq(Prop, a.into(), b.into());
    let all = |x| Term::forall(Set, x);
    let prefix = |p| {
        all(Term::imp(
            unary(0, Bound(0)),
            Term::Exists(Set, and(unary(1, Bound(0)), p).into()),
        ))
    };
    let rel = |id| unary(id, binary(4, Bound(1), Bound(0)));
    let guarded = |a, b, cond| {
        all(Term::imp(
            unary(0, Bound(0)),
            all(Term::imp(unary(cond, Bound(0)), iff(a, b))),
        ))
    };
    let op = unary(2, Global(9));
    let goal = iff(op.clone(), prefix(rel(1)));
    let step = iff(prefix(binary(3, Bound(1), Bound(0))), prefix(rel(0)));
    let first = guarded(rel(0), binary(3, Bound(1), Bound(0)), 1);
    let last = guarded(rel(0), rel(1), 1);
    let def = iff(op, prefix(rel(0)));
    let run = |ctx: &ProofContext<u32>, cap| check_using(ctx, &[], &goal, cap, lifting::try_prove);
    let base = given(&given(&context(), def), step);
    let left = given(&base, first);
    assert!(!run(&base, 2048));
    assert!(!run(&left, 2048));
    let bad = guarded(rel(0), rel(1), 2);
    assert!(!run(&given(&left, bad), 2048));
    let mixed = guarded(rel(0), unary(1, binary(4, Bound(0), Bound(1))), 1);
    assert!(!run(&given(&left, mixed), 2048));
    let ctx = given(&left, last);
    assert!(run(&ctx, 2048));
    assert!(!run(&ctx, 1));
}

#[test]
fn nested_projection_checks_guard_definition_witness_and_alias() {
    // ∀ x y z w, z = f(x) → P(x) → P(y) → P(w) →
    //   P(x*y) ∧ (∀t, Q(t) ∧ R(t*z) → B(x*y,t)).
    // The unused w must still come from an actual guard. A second
    // instance supplies P(a*c), and an equivalence exposes Q(a*c).
    let p = |x| unary(0, x);
    let q = |x| unary(1, x);
    let r = |x| unary(2, x);
    let mul = |x, y| binary(4, x, y);
    let output = Term::forall(
        Set,
        Term::imp(
            and(q(Bound(0)), r(mul(Bound(0), Bound(2)))),
            binary(3, mul(Bound(4), Bound(3)), Bound(0)),
        ),
    );
    let mut rule = and(p(mul(Bound(3), Bound(2))), output);
    for atom in [
        p(Bound(0)),
        p(Bound(2)),
        p(Bound(3)),
        eq(Bound(1), unary(5, Bound(3))),
    ] {
        rule = Term::imp(atom, rule);
    }
    for _ in 0..4 {
        rule = Term::forall(Set, rule);
    }
    let equiv = Term::forall(
        Set,
        Term::Eq(
            Prop,
            p(Bound(0)).into(),
            and(Term::Truth, q(Bound(0))).into(),
        ),
    );
    let mut laws = [("law", rule), ("definition", equiv)];
    let ctx = context().extend_binder(Set);
    let target = mul(Global(8), Bound(0));
    let goal = binary(3, Global(10), target.clone());
    let base = given(&ctx, and(p(Global(8)), p(Global(9))));
    let alias = eq(mul(Global(8), Global(9)), Global(10));
    let condition = r(mul(target, unary(5, Global(8))));
    let inputs = given(&base, p(Bound(0)));
    let full = given(&given(&inputs, alias.clone()), condition.clone());
    assert!(!check(
        &given(&inputs, condition.clone()),
        &laws,
        &goal,
        2048
    ));
    assert!(!check(&given(&inputs, alias.clone()), &laws, &goal, 2048));
    assert!(!check(
        &given(&given(&base, alias), condition),
        &laws,
        &goal,
        2048
    ));
    assert!(!check(&full, &laws[..1], &goal, 2048));
    assert!(!check(&full, &laws, &goal, 2));
    assert!(check(&full, &laws, &goal, 2048));
    laws.reverse();
    assert!(check(&full, &laws, &goal, 2048));
}
