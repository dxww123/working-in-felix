use super::*;
use crate::engines::prop_inst::test_support::check_using;
mod definitions;
mod packages;

fn prove(ctx: &ProofContext<u32>, laws: &[(&str, T)], goal: &T, cap: usize) -> bool {
    check_using(ctx, laws, goal, cap, via_operands)
}

#[test]
fn existential_output_uses_one_hidden_argument_and_an_equivalent_domain() {
    let conditional = |d, value| Term::forall(Set, Term::imp(binary(3, Bound(0), d), value));
    let conclusion = |d| Term::Exists(Set, binary(3, Bound(0), d).into());
    let hidden = conditional(Bound(2), binary(3, Bound(0), Bound(1)));
    let law = Term::forall(
        Set,
        Term::forall(
            Set,
            Term::imp(unary(0, Bound(0)), Term::imp(hidden, conclusion(Bound(2)))),
        ),
    );
    let mut rules = [("unused", unary(0, Global(19))), ("obtain", law)];
    let premise = conditional(
        Global(9),
        and(unary(1, Bound(0)), binary(3, Bound(0), Global(10))),
    );
    let ctx = given(&context(), premise);
    let domain = binary(4, Global(11), Global(12));
    let goal = conclusion(domain.clone());
    let named = given(&ctx, eq(Global(9), domain));
    let full = given(&named, unary(0, Global(10)));
    for _ in 0..2 {
        assert!(!prove(&named, &rules, &goal, 2048));
        assert!(!prove(
            &given(&ctx, unary(0, Global(10))),
            &rules,
            &goal,
            2048
        ));
        assert!(!prove(&full, &rules, &goal, 1));
        assert!(prove(&full, &rules, &goal, 2048));
        rules.reverse();
        rules[0].0 = "renamed";
    }
}

#[test]
fn pointwise_translation_requires_both_the_image_law_and_its_guard() {
    let prove = |ctx: &ProofContext<u32>, laws: &[(&str, T)], goal: &T, cap| {
        check_using(ctx, laws, goal, cap, try_prove)
    };
    let op = |x, y| binary(4, x, y);
    let inv = |x| unary(7, x);
    let all = |n, t| (0..n).fold(t, |p, _| Term::forall(Set, p));
    let assoc = all(
        3,
        eq(
            op(op(Bound(2), Bound(1)), Bound(0)),
            op(Bound(2), op(Bound(1), Bound(0))),
        ),
    );
    let commute = all(2, eq(op(Bound(1), Bound(0)), op(Bound(0), Bound(1))));
    let cancel = all(2, eq(op(op(Bound(1), Bound(0)), inv(Bound(0))), Bound(1)));
    let image = all(
        2,
        Term::imp(
            unary(1, Bound(0)),
            eq(
                inv(op(Bound(1), Bound(0))),
                op(inv(Bound(1)), inv(Bound(0))),
            ),
        ),
    );
    let translation = all(
        1,
        Term::imp(
            unary(0, Bound(0)),
            eq(unary(5, Bound(0)), op(unary(6, Bound(0)), Global(20))),
        ),
    );
    let difference = |f| op(unary(f, Bound(0)), inv(unary(f, Global(14))));
    let goal = all(
        1,
        Term::imp(unary(0, Bound(0)), eq(difference(5), difference(6))),
    );
    let ctx = given(&given(&context(), translation), unary(0, Global(14)));
    let full = given(&ctx, unary(1, Global(20)));
    let mut laws = [
        ("irrelevant", unary(1, Global(23))),
        ("commutative", commute),
        ("associative", assoc),
        ("cancellation", cancel),
        ("image", image),
    ];
    assert!(!prove(&full, &laws[..4], &goal, 2048));
    for _ in 0..2 {
        assert!(!prove(&ctx, &laws, &goal, 2048));
        assert!(prove(&full, &laws, &goal, 2048));
        assert!(!prove(&full, &laws, &goal, 2));
        laws.reverse();
        laws[0].0 = "renamed";
    }
}

#[test]
fn packed_witness_preserves_a_relation_only_for_one_shared_parameter() {
    let relation = |x, y| binary(3, x, y);
    let image = |x, t| binary(4, x, t);
    let all = |n, t| (0..n).fold(t, |p, _| Term::forall(Set, p));
    let lift = all(
        3,
        Term::imp(
            relation(Bound(2), Bound(1)),
            relation(image(Bound(2), Bound(0)), image(Bound(1), Bound(0))),
        ),
    );
    let package = all(
        2,
        Term::imp(
            unary(0, Bound(1)),
            Term::imp(
                unary(1, Bound(0)),
                Term::Exists(
                    Set,
                    and(
                        and(
                            unary(2, Bound(0)),
                            eq(Bound(0), image(Bound(2), Global(10))),
                        ),
                        relation(Bound(2), Bound(1)),
                    )
                    .into(),
                ),
            ),
        ),
    );
    let base = given(&given(&context(), unary(0, Global(8))), unary(1, Global(9)));
    let goal = |parameter| {
        Term::Exists(
            Set,
            and(
                unary(2, Bound(0)),
                relation(Bound(0), image(Global(9), Global(parameter))),
            )
            .into(),
        )
    };
    let mut laws = [("source", package), ("lift", lift)];
    assert!(!prove(&base, &laws[..1], &goal(10), 2048));
    for _ in 0..2 {
        assert!(prove(&base, &laws, &goal(10), 2048));
        assert!(!prove(&base, &laws, &goal(11), 2048));
        assert!(!prove(&base, &laws, &goal(10), 1));
        laws.reverse();
    }
}

#[test]
fn quantified_conversion_checks_each_finite_guard() {
    let all = |t| Term::forall(Set, t);
    let map = |x| unary(5, x);
    let abstract_value = |x| unary(6, x);
    let expanded = |x| binary(4, Global(8), x);
    let finite = all(Term::Eq(
        Prop,
        unary(0, Bound(0)).into(),
        Term::Or(
            eq(Bound(0), Global(9)).into(),
            eq(Bound(0), Global(10)).into(),
        )
        .into(),
    ));
    let description = all(Term::imp(
        unary(1, Bound(0)),
        eq(abstract_value(Bound(0)), expanded(Bound(0))),
    ));
    let value = |f: fn(T) -> T| {
        all(Term::imp(
            unary(0, Bound(0)),
            eq(f(map(Bound(0))), Global(11)),
        ))
    };
    let ctx = given(&given(&context(), finite), description);
    let ctx = given(&ctx, value(abstract_value));
    let ctx = given(&ctx, unary(1, map(Global(9))));
    let goal = value(expanded);
    let full = given(&ctx, unary(1, map(Global(10))));
    assert!(!prove(&ctx, &[], &goal, 2048));
    assert!(prove(&full, &[], &goal, 2048));
    assert!(!prove(&full, &[], &goal, 2));
}

#[test]
fn guarded_permutation_uses_a_local_equation_without_assuming_closure() {
    let op = |x, y| binary(4, x, y);
    let neg = |x| unary(7, x);
    let all = |n, t| (0..n).fold(t, |p, _| Term::forall(Set, p));
    let guarded = |n, t| all(n, (0..n).fold(t, |p, i| Term::imp(unary(0, Bound(i)), p)));
    let commutes = guarded(2, eq(op(Bound(1), Bound(0)), op(Bound(0), Bound(1))));
    let assoc = guarded(
        3,
        eq(
            op(Bound(2), op(Bound(1), Bound(0))),
            op(op(Bound(2), Bound(1)), Bound(0)),
        ),
    );
    let inverse = guarded(1, eq(op(Bound(0), neg(Bound(0))), Global(12)));
    let neutral = guarded(1, eq(op(Global(12), Bound(0)), Bound(0)));
    let mut laws = [
        ("commute", commutes),
        ("associate", assoc),
        ("inverse", inverse),
        ("neutral", neutral),
    ];
    let x = Global(9);
    let y = Global(10);
    let name = unary(5, Global(11));
    let goal = eq(op(x.clone(), name.clone()), y.clone());
    let base = given(&context(), eq(name, op(y.clone(), neg(x.clone()))));
    let base = given(&given(&base, unary(0, x.clone())), unary(0, y));
    let full = given(&base, unary(0, neg(x)));
    for _ in 0..2 {
        assert!(!check(&base, &laws, &goal, 2048));
        assert!(check(&full, &laws, &goal, 2048));
        assert!(!check(&full, &laws, &goal, 1));
        laws.reverse();
    }
}

#[test]
fn guarded_rewriting_under_a_constructor_uses_proven_components_only() {
    let base = context().extend_binder(Set);
    let named = given(&base, eq(Bound(0), Global(11)));
    let full = given(&named, unary(0, Global(14)));
    let description = and(
        eq(unary(6, Global(11)), Global(12)),
        eq(unary(5, Global(11)), Global(13)),
    );
    let law = Term::forall(
        Set,
        Term::imp(
            unary(0, Bound(0)),
            eq(binary(4, Bound(0), Global(13)), Bound(0)),
        ),
    );
    let mut rules = [
        ("unrelated", unary(0, Global(15))),
        ("description", description),
        ("simplification", law),
    ];
    let goal = eq(
        unary(7, binary(4, Global(14), unary(5, Bound(0)))),
        unary(7, Global(14)),
    );
    let engine = super::super::operands::algebra::try_prove;
    for _ in 0..2 {
        assert!(!check_using(&named, &rules, &goal, 2048, engine));
        assert!(!check_using(&full, &rules, &goal, 2, engine));
        assert!(check_using(&full, &rules, &goal, 2048, engine));
        rules.reverse();
        rules[0].0 = "renamed";
    }
}

#[test]
fn one_abstract_witness_supplies_both_components_of_a_guard() {
    let pair = |x: T| and(unary(0, x.clone()), unary(1, x));
    let declaration = Term::forall(
        Set,
        Term::forall(
            Set,
            Term::imp(binary(3, Bound(1), Bound(0)), pair(Bound(1))),
        ),
    );
    let rule = Term::forall(
        Set,
        Term::forall(
            Set,
            Term::imp(
                pair(Bound(1)),
                Term::imp(
                    unary(2, Bound(0)),
                    eq(binary(4, Bound(1), Bound(0)), Bound(0)),
                ),
            ),
        ),
    );
    let target = Term::forall(
        Set,
        Term::imp(
            unary(1, Bound(0)),
            eq(binary(4, Global(8), Bound(0)), Bound(0)),
        ),
    );
    let mut rules = [
        ("unused", unary(0, Global(14))),
        ("guard", declaration),
        ("law", rule),
    ];
    let base = given(&context(), binary(3, Global(12), Global(13)));
    let base = given(
        &base,
        Term::forall(Set, Term::imp(unary(1, Bound(0)), unary(2, Bound(0)))),
    );
    let full = given(&base, binary(3, Global(8), Global(11)));
    for _ in 0..2 {
        assert!(!check(&base, &rules, &target, 2048));
        assert!(check(&full, &rules, &target, 2048));
        assert!(!check(&full, &rules, &target, 1));
        rules.reverse();
    }
}

#[test]
fn agreement_transports_the_domain_and_chooses_a_matching_projection() {
    let typed = |f, d, c| binary(3, f, binary(4, d, c));
    let member = |x, d| binary(3, x, d);
    let value = |f, x| binary(4, f, x);
    let sub = |d, e| binary(3, unary(5, d), e);
    let all = |body| Term::forall(Set, body);
    let equal_values = all(Term::imp(
        member(Bound(0), Bound(4)),
        eq(value(Bound(5), Bound(0)), value(Bound(2), Bound(0))),
    ));
    let ext = all(all(all(all(all(Term::imp(
        typed(Bound(4), Bound(3), Bound(2)),
        Term::imp(
            typed(Bound(1), Bound(3), Bound(0)),
            Term::imp(equal_values, eq(Bound(4), Bound(1))),
        ),
    ))))));
    let subset = all(all(Term::Eq(
        Prop,
        sub(Bound(1), Bound(0)).into(),
        all(Term::imp(
            member(Bound(0), Bound(2)),
            member(Bound(0), Bound(1)),
        ))
        .into(),
    )));
    let f = Global(8);
    let g = unary(7, Global(9));
    let rule = all(Term::imp(
        member(Bound(0), Global(10)),
        eq(value(g.clone(), Bound(0)), value(Global(11), Bound(0))),
    ));
    let d = Global(12);
    let ctx = given(&context(), typed(f.clone(), d.clone(), Global(13)));
    let ctx = given(&ctx, typed(g.clone(), d.clone(), Global(14)));
    let input = member(Bound(0), d.clone());
    let local = |image| eq(value(f.clone(), Bound(0)), value(Global(image), Bound(0)));
    let ctx = given(&ctx, all(Term::imp(input, and(local(15), local(11)))));
    let goal = eq(f, g);
    let full = given(&ctx, sub(d, Global(10)));
    let mut laws = [("agree", ext), ("domain", subset), ("operation", rule)];
    for _ in 0..2 {
        assert!(!prove(&ctx, &laws, &goal, 2048));
        assert!(prove(&full, &laws, &goal, 2048));
        assert!(!prove(&full, &laws, &goal, 2));
        laws.reverse();
    }
}

#[test]
fn conditional_substitution_keeps_the_existential_witness_in_scope() {
    let contract = |value: T| {
        Term::forall(
            Set,
            Term::imp(
                unary(0, Bound(0)),
                Term::Exists(Set, binary(3, Bound(1), value).into()),
            ),
        )
    };
    let source = contract(Bound(0));
    let need = contract(unary(5, Bound(0)));
    let body = binary(3, Bound(1), Bound(0));
    let rule = Term::forall(Set, Term::imp(need, Term::Exists(Set, body.into())));
    let goal = Term::Exists(Set, binary(3, Global(12), Bound(0)).into());
    let law = |p| {
        Term::forall(
            Set,
            Term::forall(
                Set,
                Term::imp(unary(p, Bound(1)), eq(unary(5, Bound(0)), Bound(0))),
            ),
        )
    };
    let ctx = given(&context(), source);
    let mut laws = vec![("unrelated", unary(1, Global(27))), ("convert", rule)];
    for _ in 0..2 {
        assert!(!prove(&given(&ctx, law(1)), &laws, &goal, 2048));
        let full = given(&ctx, law(0));
        assert!(prove(&full, &laws, &goal, 2048));
        assert!(!prove(&full, &laws, &goal, 4));
        laws.reverse();
        laws[0].0 = "renamed";
    }
}

#[test]
fn separate_outputs_use_the_same_guarded_instance() {
    let guarded = |item: T| {
        Term::forall(
            Set,
            Term::imp(unary(0, Bound(0)), binary(3, item, Bound(0))),
        )
    };
    let pair = and(unary(2, Bound(1)), guarded(Bound(1)));
    let rule = Term::forall(
        Set,
        Term::forall(
            Set,
            Term::imp(guarded(Bound(2)), Term::imp(guarded(Bound(1)), pair)),
        ),
    );
    let first = Term::forall(
        Set,
        Term::imp(
            unary(0, Bound(0)),
            and(unary(1, Bound(0)), binary(3, Global(8), Bound(0))),
        ),
    );
    let ctx = given(&given(&context(), first), guarded(Global(9)));
    let goal = and(unary(2, Global(8)), binary(3, Global(9), Global(10)));
    let laws = [("unrelated", unary(0, Global(11))), ("pair", rule)];
    assert!(!prove(&ctx, &laws, &goal, 2048));
    let ctx = given(&ctx, unary(0, Global(10)));
    assert!(prove(&ctx, &laws, &goal, 2048));
    assert!(!prove(&ctx, &laws, &goal, 2));
}

#[test]
fn quantified_patterns_fix_multiple_existential_witnesses() {
    let predicate = |arg| Term::forall(Set, binary(3, Bound(0), arg));
    let body = and(
        unary(0, Bound(1)),
        predicate(binary(4, unary(5, Bound(2)), Bound(1))),
    );
    let goal = Term::Exists(Set, Term::Exists(Set, body.into()).into());
    let ctx = context().extend_binder(Set).extend_binder(Set);
    let ctx = given(
        &given(&ctx, eq(Bound(1), unary(5, Global(8)))),
        eq(Bound(0), binary(4, Bound(1), Global(9))),
    );
    let ctx = given(&ctx, predicate(Bound(1)));
    assert!(!prove(&ctx, &[], &goal, 2048));
    let ctx = given(&ctx, unary(0, Global(8)));
    assert!(prove(&ctx, &[], &goal, 2048));
    assert!(!prove(&ctx, &[], &goal, 1));
}
