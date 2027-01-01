mod relations;
use super::super::super::test_support::check_using;
use super::*;

fn all(n: usize, t: T) -> T {
    (0..n).fold(t, |body, _| Term::forall(Set, body))
}
fn iff(a: T, b: T) -> T {
    Term::Eq(Prop, a.into(), b.into())
}
fn or(a: T, b: T) -> T {
    Term::Or(a.into(), b.into())
}
fn op(x: T, y: T) -> T {
    binary(4, x, y)
}

#[test]
fn nested_reassociation_checks_the_contraction_and_each_guard() {
    let inv = |x| unary(7, x);
    let zero = Global(99);
    let (a, b, c) = (Global(10), Global(21), Global(56));
    let assoc = all(
        3,
        eq(
            op(Bound(2), op(Bound(1), Bound(0))),
            op(op(Bound(2), Bound(1)), Bound(0)),
        ),
    );
    let left = all(1, eq(op(zero.clone(), Bound(0)), Bound(0)));
    let cancel = all(
        1,
        Term::imp(unary(1, Bound(0)), eq(op(inv(Bound(0)), Bound(0)), zero)),
    );
    let lhs = op(op(a.clone(), inv(b.clone())), op(b.clone(), c.clone()));
    let goal = eq(lhs, op(a, c));
    let mut rules = [("rotate", assoc), ("neutral", left), ("reduce", cancel)];
    let root = context();
    let ctx = given(&root, unary(1, b));
    for _ in 0..3 {
        rules.rotate_left(1);
        assert!(!check(&root, &rules, &goal, 2048));
        assert!(!check(&ctx, &rules[..2], &goal, 2048));
        assert!(check(&ctx, &rules, &goal, 2048));
        assert!(!check(&ctx, &rules, &goal, 1));
    }
}

#[test]
fn every_alternative_requires_a_proved_component_equation() {
    let x = Global(17);
    let y = Global(33);
    let a = Global(11);
    let b = Global(20);
    let choices = or(
        eq(Bound(0), op(a.clone(), b.clone())),
        eq(Bound(0), op(b.clone(), a.clone())),
    );
    let cases = all(1, iff(unary(2, Bound(0)), choices));
    let split = all(
        4,
        iff(
            eq(op(Bound(3), Bound(2)), op(Bound(1), Bound(0))),
            and(eq(Bound(3), Bound(1)), eq(Bound(2), Bound(0))),
        ),
    );
    let ctx = given(&context(), unary(2, op(x.clone(), y)));
    let bad = or(eq(x.clone(), a.clone()), eq(x.clone(), Global(12)));
    let goal = or(eq(x.clone(), a), eq(x, b));
    let mut rules = [("split", split), ("options", cases)];
    for _ in 0..2 {
        rules.reverse();
        assert!(!check(&ctx, &rules[..1], &goal, 2048));
        assert!(!check(&ctx, &rules, &bad, 2048));
        assert!(check(&ctx, &rules, &goal, 2048));
        assert!(!check(&ctx, &rules, &goal, 1));
    }
}

#[test]
fn named_outputs_are_eliminated_only_under_their_actual_conditions() {
    let f = |x| unary(5, x);
    let g = |x| unary(7, x);
    let alias = all(1, eq(unary(6, Bound(0)), f(g(Bound(0)))));
    let outputs = and(binary(3, Bound(0), Bound(2)), unary(0, Bound(1)));
    let rule = all(
        3,
        Term::imp(
            unary(1, Bound(2)),
            Term::imp(
                eq(Bound(1), g(Bound(2))),
                Term::imp(eq(Bound(0), f(Bound(1))), outputs),
            ),
        ),
    );
    let base = context().extend_binder(Set).extend_binder(Set);
    let contract = |x, i| binary(3, Bound(i), Global(x));
    let goal = and(contract(8, 1), contract(9, 0));
    let mut rules = [("definition", alias), ("eliminate", rule)];
    let mut ctx = given(
        &given(&base, eq(Bound(0), unary(6, Global(9)))),
        eq(Bound(1), unary(6, Global(8))),
    );
    let solve = |ctx, laws: &[(&str, T)], cap| check_using(ctx, laws, &goal, cap, via_operands);
    ctx = given(&ctx, unary(1, Global(9)));
    assert!(!solve(&ctx, &rules, 2048));
    let full = given(&ctx, unary(1, Global(8)));
    for _ in 0..2 {
        rules.reverse();
        assert!(!solve(&full, &rules[..1], 2048));
        assert!(solve(&full, &rules, 2048));
        assert!(!solve(&full, &rules, 1));
    }
}

#[test]
fn lifting_two_definitions_replays_local_aliases_and_discards_failed_trials() {
    let prefix = |p| all(1, Term::imp(unary(0, Bound(0)), binary(3, p, Bound(0))));
    let expand = |predicate, fun| {
        all(
            1,
            iff(unary(predicate, Bound(0)), prefix(unary(fun, Bound(1)))),
        )
    };
    let first = expand(1, 5);
    let second = expand(2, 6);
    let x = Global(25);
    let y = Global(73);
    let sides = |arg: T| binary(3, arg, Bound(0));
    let bridge = all(
        1,
        Term::imp(
            unary(0, Bound(0)),
            iff(sides(Bound(1)), sides(unary(6, y.clone()))),
        ),
    );
    let ctx = given(&context().extend_binder(Set), bridge);
    let goal = iff(unary(1, x.clone()), unary(2, y));
    let linked = given(&ctx, eq(Bound(0), unary(5, x)));
    let solve =
        |ctx, laws: &[(&str, T)], cap| check_using(ctx, laws, &goal, cap, lifting::try_prove);
    let mut laws = [("a", first), ("b", second)];
    for _ in 0..2 {
        laws.reverse();
        assert!(!solve(&ctx, &laws, 2048));
        assert!(!solve(&linked, &laws[..1], 2048));
        assert!(solve(&linked, &laws, 2048));
        assert!(!solve(&linked, &laws, 1));
    }
}

#[test]
fn existential_projection_may_omit_an_interior_witness_but_not_change_a_guard() {
    let exists = |t: T| Term::Exists(Set, t.into());
    let witness = |x, y| binary(3, x, y);
    // The middle witness occurs only in an extra conjunct.
    let package = exists(exists(exists(and(
        and(unary(1, Bound(2)), unary(2, Bound(1))),
        witness(Bound(2), Bound(0)),
    ))));
    let rule = Term::imp(unary(0, Global(9)), and(unary(0, Global(10)), package));
    let goal = exists(and(unary(1, Bound(0)), exists(witness(Bound(1), Bound(0)))));
    let bad = exists(and(unary(1, Bound(0)), exists(witness(Bound(0), Bound(1)))));
    let root = context();
    let ctx = given(&root, unary(0, Global(9)));
    let laws = [("selection", rule)];
    let solve = |ctx, goal, cap| check_using(ctx, &laws, goal, cap, via_operands);
    assert!(!solve(&root, &goal, 2048));
    assert!(!solve(&ctx, &bad, 2048));
    assert!(solve(&ctx, &goal, 2048));
    assert!(!solve(&ctx, &goal, 1));
}

#[test]
fn guarded_composition_changes_symbols_only_via_the_given_pointwise_equation() {
    for (f, g, c) in [(5, 7, 28), (6, 5, 79)] {
        let prop = |op| {
            all(
                1,
                Term::imp(
                    unary(0, Bound(0)),
                    binary(3, unary(op, Bound(0)), Global(c)),
                ),
            )
        };
        let source = unary(1, Global(c));
        let mid = unary(2, Global(c));
        let guard = unary(0, Global(c));
        let mut rules = [
            (
                "point",
                Term::imp(guard.clone(), iff(source.clone(), mid.clone())),
            ),
            ("spec", Term::imp(guard.clone(), iff(mid, prop(f)))),
        ];
        let goal = iff(source, prop(g));
        let base = given(&context(), guard);
        let check = |ctx: &ProofContext<u32>, laws: &[(&str, T)], cap| {
            check_using(ctx, laws, &goal, cap, lifting::try_prove)
        };
        for _ in 0..2 {
            rules.reverse();
            for (a, b) in [(f, g), (g, f)] {
                let law = all(
                    1,
                    Term::imp(
                        unary(0, Bound(0)),
                        eq(unary(a, Bound(0)), unary(b, Bound(0))),
                    ),
                );
                let ctx = given(&base, law.clone());
                assert!(!check(&base, &rules, 2048));
                assert!(!check(&given(&context(), law), &rules, 2048));
                assert!(!check(&ctx, &rules[..1], 2048));
                assert!(check(&ctx, &rules, 2048));
                assert!(!check(&ctx, &rules, 1));
            }
        }
    }
}

#[test]
fn a_concrete_witness_requires_its_guards_before_universal_elimination() {
    let ex = |t: T| Term::Exists(Set, t.into());
    let obj = Global(87);
    let witness = Global(92);
    let param = Global(56);
    let lhs = ex(and(unary(2, Bound(0)), binary(3, Bound(1), Bound(0))));
    let output = |x, y| ex(binary(3, Bound(0), op(x, y)));
    let rhs = all(1, Term::imp(unary(1, Bound(0)), output(Bound(2), Bound(1))));
    let rule = all(1, Term::imp(unary(0, Bound(0)), iff(lhs, rhs)));
    let goal = output(obj.clone(), param.clone());
    let mut laws = [("introduce", rule), ("noise", unary(2, Global(120)))];
    let mut hyps = [
        unary(0, obj.clone()),
        unary(1, param),
        unary(2, witness.clone()),
        binary(3, obj, witness),
    ];
    for _ in 0..2 {
        hyps.reverse();
        laws.reverse();
        let build = |skip: usize| {
            hyps.iter()
                .enumerate()
                .filter(|(i, _)| *i != skip)
                .fold(context(), |ctx, (_, h)| given(&ctx, h.clone()))
        };
        let solve =
            |ctx: &ProofContext<u32>, cap| check_using(ctx, &laws, &goal, cap, via_operands);
        for i in 0..hyps.len() {
            assert!(!solve(&build(i), 2048));
        }
        let ctx = build(hyps.len());
        assert!(solve(&ctx, 2048));
        assert!(!solve(&ctx, 1));
    }
}

#[test]
fn cooccurring_outputs_constrain_hidden_names_and_type_proofs() {
    for (f, g, input) in [(5, 6, 120), (7, 5, 999)] {
        let name = |x| unary(f, x);
        let outer = |x| unary(g, x);
        let obj = Global(input);
        let cond = |x| unary(0, x);
        let out = |x, y| and(unary(1, x), unary(2, y));
        let ctx = context().extend_binder(Set).extend_binder(Set);
        let source = given(&ctx, eq(Bound(1), name(obj.clone())));
        let names = given(&source, eq(Bound(0), outer(Bound(1))));
        let ready = given(&names, cond(obj.clone()));
        let goal = out(Bound(0), obj.clone());
        let rule = all(
            3,
            Term::imp(
                unary(2, Bound(2)),
                Term::imp(
                    eq(Bound(1), name(Bound(2))),
                    Term::imp(eq(Bound(0), outer(Bound(1))), out(Bound(0), Bound(2))),
                ),
            ),
        );
        let contract = all(
            1,
            Term::imp(cond(Bound(0)), and(unary(2, Bound(0)), unary(0, Bound(0)))),
        );
        let mut rules = [("law", rule), ("contract", contract)];
        for _ in 0..2 {
            rules.reverse();
            assert!(check(&ready, &rules, &goal, 2048));
            assert!(!check(&names, &rules, &goal, 2048));
            assert!(!check(&ready, &rules[..1], &goal, 2048));
            assert!(!check(&ready, &rules, &out(Bound(1), obj.clone()), 2048));
            assert!(!check(&ready, &rules, &goal, 1));
        }
    }
}
#[test]
fn conclusions_with_abbreviated_arguments_require_the_named_relation() {
    let root = context().extend_binder(Set);
    let arg = Global(53);
    let key = Global(72);
    let goal = binary(3, Bound(0), key.clone());
    let condition = unary(0, arg.clone());
    let rule = all(
        2,
        Term::imp(unary(0, Bound(1)), binary(3, unary(7, Bound(1)), Bound(0))),
    );
    let laws = [("premise", rule)];
    let solve = |ctx: &ProofContext<u32>, cap| check_using(ctx, &laws, &goal, cap, via_operands);
    let ctx = given(&root, condition);
    let linked = given(&ctx, eq(Bound(0), unary(7, arg.clone())));
    assert!(solve(&linked, 2048));
    assert!(!solve(
        &given(&root, eq(Bound(0), unary(7, arg.clone()))),
        2048
    ));
    assert!(!solve(&given(&ctx, eq(Bound(0), unary(6, arg))), 2048));
    assert!(!solve(&ctx, 2048));
    assert!(!solve(&linked, 1));
}

#[test]
fn a_decomposition_needs_the_actual_split_point_and_both_cases() {
    let member = |x: T, y: T| Term::app(Term::app(Term::Intrinsic(CoreIntrinsicTag::Member), x), y);
    let incl = |a, b| binary(3, a, b);
    let subset = all(
        2,
        iff(
            incl(Bound(1), Bound(0)),
            all(
                1,
                Term::imp(member(Bound(0), Bound(2)), member(Bound(0), Bound(1))),
            ),
        ),
    );
    let split = all(
        3,
        iff(
            member(Bound(2), op(Bound(1), Bound(0))),
            or(member(Bound(2), Bound(1)), member(Bound(2), Bound(0))),
        ),
    );
    for (id, point) in [(5, Global(37)), (7, Global(144))] {
        let from = |x| unary(id, x);
        let rewrite = all(
            2,
            Term::imp(
                member(Bound(0), from(Bound(1))),
                eq(from(Bound(1)), op(Bound(1), Bound(0))),
            ),
        );
        let a = Global(17);
        let target = Global(24);
        let guard = unary(1, a.clone());
        let goal = and(guard.clone(), incl(from(a.clone()), target.clone()));
        let hyps = [
            guard,
            member(point.clone(), from(a.clone())),
            incl(a, target.clone()),
            incl(point, target),
        ];
        let mut laws = [
            ("range", subset.clone()),
            ("join", split.clone()),
            ("break", rewrite),
        ];
        let build = |skip| {
            hyps.iter()
                .enumerate()
                .filter(|(i, _)| *i != skip)
                .fold(context(), |ctx, (_, h)| given(&ctx, h.clone()))
        };
        for _ in 0..3 {
            laws.rotate_left(1);
            let ctx = build(hyps.len());
            for i in 0..hyps.len() {
                assert!(!check_using(&build(i), &laws, &goal, 2048, via_operands));
            }
            assert!(!check_using(&ctx, &laws[..2], &goal, 2048, via_operands));
            assert!(check_using(&ctx, &laws, &goal, 2048, via_operands));
            assert!(!check_using(&ctx, &laws, &goal, 1, via_operands));
        }
    }
}
