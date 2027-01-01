use super::*;

#[test]
fn an_intermediate_comparison_needs_the_swap_guard_and_both_edges() {
    let op = |x, y| binary(19, x, y);
    let lt = |x, y| binary(10, x, y);
    let le = |x, y| binary(11, x, y);
    let typed = |x| unary(2, x);
    let commute = all(
        2,
        T::imp(
            typed(Bound(0)),
            eq(op(Bound(1), Bound(0)), op(Bound(0), Bound(1))),
        ),
    );
    let lift = all(
        4,
        T::imp(
            lt(Bound(3), Bound(1)),
            T::imp(
                lt(Bound(2), Bound(0)),
                lt(op(Bound(3), Bound(2)), op(Bound(1), Bound(0))),
            ),
        ),
    );
    let trans = |id| {
        all(
            3,
            T::imp(
                binary(id, Bound(2), Bound(1)),
                T::imp(lt(Bound(1), Bound(0)), lt(Bound(2), Bound(0))),
            ),
        )
    };
    let laws = [
        ("irrelevant", unary(3, Global(45))),
        ("reorder", commute),
        ("morphism", lift),
        ("trans", trans(10)),
        ("join", trans(11)),
    ];
    let base = context(1);
    let mut ctx = given(&base, eq(Bound(0), unary(15, Global(42))));
    for atom in [
        le(Bound(0), op(Global(30), Global(31))),
        lt(Global(30), Global(32)),
        lt(Global(31), Global(33)),
        lt(op(Global(33), Global(32)), Global(34)),
    ] {
        ctx = given(&ctx, atom);
    }
    let goal = lt(unary(15, Global(42)), Global(34));
    let run = |ctx: &ProofContext<u32>, laws: &[(&str, T)], cap| {
        check_using(ctx, laws, &goal, cap, projection::via_operands)
    };
    assert!(!run(&ctx, &laws, 2048));
    let typed = given(&ctx, typed(Global(33)));
    assert!(!run(&typed, &laws[2..], 2048));
    assert!(!run(&typed, &laws[..4], 2048));
    assert!(!run(&typed, &laws, 4));
    assert!(run(&typed, &laws, 2048));
}

#[test]
fn a_projected_input_can_select_a_pointwise_witness_under_an_alias() {
    let obj = unary(15, Global(34));
    let ctx = given(
        &context(1),
        T::and(unary(0, obj.clone()), unary(1, Global(39))),
    );
    let law = all(
        1,
        T::imp(
            unary(0, Bound(0)),
            all(
                1,
                T::imp(
                    binary(10, Bound(0), Bound(1)),
                    T::exists(
                        Set,
                        T::and(
                            binary(11, Bound(0), Bound(1)),
                            T::exists(Set, binary(12, Bound(1), Bound(0))),
                        ),
                    ),
                ),
            ),
        ),
    );
    let goal = T::exists(
        Set,
        T::exists(
            Set,
            T::and(
                binary(11, Bound(1), Global(45)),
                binary(12, Bound(1), Bound(0)),
            ),
        ),
    );
    let run = |ctx: &ProofContext<u32>, cap| {
        check_using(
            ctx,
            &[("lift", law.clone())],
            &goal,
            cap,
            projection::via_operands,
        )
    };
    let guard = binary(10, Global(45), Bound(0));
    assert!(!run(&given(&ctx, guard.clone()), 2048));
    let named = given(&ctx, eq(Bound(0), obj));
    assert!(!run(&given(&named, binary(10, Global(47), Bound(0))), 2048));
    assert!(!run(&given(&named, guard.clone()), 4));
    assert!(run(&given(&named, guard), 2048));
}

#[test]
fn pointwise_evaluation_requires_the_typing_and_the_range_composition() {
    let at = |f, x| binary(19, f, x);
    let map = |f| unary(15, f);
    let typed = |f, d| binary(10, f, d);
    let subset = |a, b| binary(11, a, b);
    let range = |f| unary(16, f);
    let intro = all(
        2,
        T::imp(
            typed(Bound(1), Bound(0)),
            T::and(unary(1, Bound(1)), subset(range(Bound(1)), Bound(0))),
        ),
    );
    let chain = all(
        3,
        T::imp(
            T::and(subset(Bound(2), Bound(1)), subset(Bound(1), Bound(0))),
            subset(Bound(2), Bound(0)),
        ),
    );
    let evaluation = all(
        2,
        T::imp(
            unary(1, Bound(1)),
            T::imp(
                subset(range(Bound(1)), Global(35)),
                eq(
                    at(map(Bound(1)), Bound(0)),
                    at(Bound(1), unary(17, Bound(0))),
                ),
            ),
        ),
    );
    let laws = [("evaluate", evaluation), ("type", intro), ("range", chain)];
    let pair = |x: T| eq(at(Global(30), x.clone()), at(Global(31), x));
    let goal = all(
        1,
        T::imp(
            unary(0, Bound(0)),
            eq(at(map(Global(30)), Bound(0)), at(map(Global(31)), Bound(0))),
        ),
    );
    let local = given(
        &context(0),
        all(1, T::imp(unary(0, Bound(0)), pair(unary(17, Bound(0))))),
    );
    let local = given(
        &local,
        T::and(typed(Global(30), Global(33)), typed(Global(31), Global(33))),
    );
    let ready = given(&local, subset(Global(33), Global(35)));
    assert!(!check(&local, &laws, &goal, 2048));
    assert!(!check(&ready, &laws[..2], &goal, 2048));
    assert!(!check(&ready, &laws, &goal, 4));
    assert!(check(&ready, &laws, &goal, 2048));

    // The first operand may also have a large, irrelevant definition.
    // Expanding every argument named inside that value would exhaust the
    // local fact pool before reaching the directly requested operands.
    let mut crowded = ready;
    let mut leaves = Vec::new();
    for i in 0..64 {
        crowded = given(&crowded, typed(Global(i + 50), Global(33)));
        leaves.push(Global(i + 50));
    }
    while leaves.len() > 1 {
        leaves = leaves
            .chunks_exact(2)
            .map(|pair| at(pair[0].clone(), pair[1].clone()))
            .collect();
    }
    let named = given(&crowded, eq(Global(30), leaves.pop().unwrap()));
    assert!(check(&named, &laws, &goal, 2048));
    assert!(!check(&named, &laws[..2], &goal, 2048));
}

#[test]
fn a_constructor_with_a_guarded_involution_checks_each_local_equation() {
    let op = |a, b| binary(19, a, b);
    let f = |x| unary(15, x);
    let p = |x| unary(0, x);
    let mut rule = eq(f(Bound(2)), op(Bound(1), Bound(0)));
    for guard in [
        eq(Bound(0), f(Bound(3))),
        eq(Bound(1), f(Bound(4))),
        eq(Bound(2), op(Bound(3), Bound(4))),
        p(Bound(4)),
    ] {
        rule = T::imp(guard, rule);
    }
    let laws = [
        ("conditional", all(5, rule)),
        (
            "involution",
            all(1, T::imp(p(Bound(0)), eq(f(f(Bound(0))), Bound(0)))),
        ),
    ];
    let ctx = context(2);
    let values = [
        (Global(38), Global(32), Bound(1)),
        (Global(39), Global(33), Bound(0)),
    ];
    let mut facts = ctx;
    for (x, arg, name) in values {
        facts = given(
            &facts,
            T::and(eq(x, op(arg.clone(), name.clone())), p(name.clone())),
        );
        facts = given(&facts, eq(name, f(arg)));
    }
    let goal = T::and(eq(f(Global(38)), Global(38)), eq(f(Global(39)), Global(39)));
    let run = |ctx: &ProofContext<u32>, laws: &[(&str, T)], cap| {
        check_using(ctx, laws, &goal, cap, projection::via_operands)
    };
    let left = given(&facts, p(Global(32)));
    assert!(!run(&left, &laws, 2048));
    let complete = given(&left, p(Global(33)));
    assert!(!run(&complete, &laws[..1], 2048));
    assert!(!run(&complete, &laws, 6));
    assert!(run(&complete, &laws, 2048));
}

#[test]
fn contract_reordering_cannot_move_atoms_across_binders() {
    let contract = |swap, wrong| {
        let p = unary(1, Bound(0));
        let q = binary(10, Bound(0), if wrong { Bound(2) } else { Bound(1) });
        let guard = if swap { T::and(q, p) } else { T::and(p, q) };
        all(
            1,
            T::exists(
                Set,
                T::and(
                    binary(11, Bound(0), Bound(2)),
                    all(1, T::imp(guard, binary(12, Bound(0), Bound(3)))),
                ),
            ),
        )
    };
    let source = |wrong| all(1, T::imp(unary(0, Bound(0)), contract(true, wrong)));
    let conclusion = |x| T::exists(Set, T::and(unary(3, Bound(0)), binary(13, Bound(0), x)));
    let consume = all(1, T::imp(contract(false, false), conclusion(Bound(1))));
    let ctx = given(&context(0), unary(0, Global(44)));
    let run = |ctx: &ProofContext<u32>, wrong, cap| {
        check_using(
            ctx,
            &[("build", source(wrong)), ("use", consume.clone())],
            &conclusion(Global(44)),
            cap,
            projection::via_operands,
        )
    };
    assert!(!run(&context(0), false, 2048));
    assert!(!run(&ctx, true, 2048));
    assert!(!run(&ctx, false, 4));
    assert!(run(&ctx, false, 2048));
}

#[test]
fn a_symmetric_image_requires_an_explicit_law_and_all_domain_evidence() {
    let pair = |x, y| binary(19, x, y);
    let left = |x, y| unary(15, pair(x, y));
    let right = |x, y| unary(16, pair(x, y));
    let relation = |x| binary(10, x, Global(34));
    let rule = all(
        2,
        T::imp(
            binary(12, Bound(1), Bound(0)),
            relation(left(Bound(1), Bound(0))),
        ),
    );
    let bridge = all(2, eq(right(Bound(1), Bound(0)), left(Bound(1), Bound(0))));
    let swap = all(
        2,
        T::imp(
            unary(3, Bound(1)),
            eq(right(Bound(1), Bound(0)), right(Bound(0), Bound(1))),
        ),
    );
    let facts = [
        eq(Bound(0), left(Global(32), Global(33))),
        eq(Bound(1), left(Global(33), Global(32))),
        binary(12, Global(32), Global(33)),
    ];
    let base = facts.into_iter().fold(context(2), |ctx, f| given(&ctx, f));
    let ctx = given(&base, unary(3, Global(33)));
    let goal = T::and(relation(Bound(0)), relation(Bound(1)));
    let laws = [
        ("direct", rule),
        ("representation", bridge),
        ("symmetric", swap),
    ];
    let run = |ctx: &ProofContext<u32>, laws: &[(&str, T)], cap| {
        check_using(ctx, laws, &goal, cap, projection::via_operands)
    };
    assert!(!run(&ctx, &laws[..2], 2048));
    assert!(!run(&base, &laws, 2048));
    assert!(!run(&ctx, &laws, 4));
    assert!(run(&ctx, &laws, 2048));
}

#[test]
fn avoiding_an_image_requires_a_guarded_preimage_and_actual_exclusion() {
    let m = |x, y| binary(10, x, y);
    let f = |x| unary(15, x);
    let g = |x| unary(16, x);
    let eligible = |x| unary(3, x);
    let x = Bound(0);
    let y = f(x.clone());
    let target = eq(y.clone(), g(x.clone()));
    let positive = m(y.clone(), Global(40));
    let goal = all(
        1,
        T::imp(
            eligible(x.clone()),
            T::and(target.clone(), m(y, Global(41))),
        ),
    );
    let definition = all(
        1,
        T::eq_term(
            Prop,
            m(x.clone(), Global(41)),
            T::and(m(x.clone(), Global(40)), T::not(m(x.clone(), Global(42)))),
        ),
    );
    let excluded = all(
        1,
        T::eq_term(Prop, m(x.clone(), Global(42)), eq(x.clone(), Global(43))),
    );
    let preimage = all(
        1,
        T::imp(
            eligible(x.clone()),
            T::eq_term(
                Prop,
                eq(g(x.clone()), Global(43)),
                eq(x.clone(), Global(44)),
            ),
        ),
    );
    let laws = [
        ("restricted", definition),
        ("forbidden", excluded),
        ("reflect", preimage),
    ];
    let base = given(
        &context(0),
        all(1, T::imp(eligible(x.clone()), T::and(target, positive))),
    );
    let negative = |a| {
        all(
            1,
            T::imp(eligible(x.clone()), T::not(eq(x.clone(), Global(a)))),
        )
    };
    let ready = given(&base, negative(44));
    assert!(!check(&base, &laws, &goal, 2048));
    assert!(!check(&given(&base, negative(45)), &laws, &goal, 2048));
    assert!(!check(&ready, &laws[..2], &goal, 2048));
    assert!(!check(&ready, &laws, &goal, 4));
    assert!(check(&ready, &laws, &goal, 2048));
}

#[test]
fn a_named_witness_requires_the_same_parameter_and_all_equation_guards() {
    let witness = T::exists(
        Set,
        T::and(binary(11, Bound(0), Bound(1)), unary(1, Bound(0))),
    );
    let supply = all(
        1,
        T::imp(
            unary(0, Bound(0)),
            T::imp(
                binary(10, unary(15, Bound(0)), Global(25)),
                T::and(unary(8, Bound(0)), T::and(witness, unary(9, Bound(0)))),
            ),
        ),
    );
    let change = all(
        1,
        T::imp(
            unary(3, Bound(0)),
            eq(unary(15, Bound(0)), unary(16, Bound(0))),
        ),
    );
    let name = all(
        1,
        T::eq_term(
            Prop,
            unary(4, Bound(0)),
            T::and(unary(1, Bound(0)), unary(2, Global(24))),
        ),
    );
    let laws = [("alias", change), ("packed", supply), ("property", name)];
    let goal = T::exists(
        Set,
        T::and(unary(4, Bound(0)), binary(11, Bound(0), Bound(1))),
    );
    let run = |ctx: &ProofContext<u32>, laws: &[(&str, T)], cap| {
        check_using(ctx, laws, &goal, cap, projection::via_operands)
    };
    let base = given(&context(2), unary(0, Bound(0)));
    let eq_guard = given(&base, unary(3, Bound(0)));
    let all_guards = given(&eq_guard, unary(2, Global(24)));
    let relation = |x| binary(10, unary(16, x), Global(25));
    let ready = given(&all_guards, relation(Bound(0)));
    let no_guard = given(&base, unary(2, Global(24)));
    assert!(!run(&given(&all_guards, relation(Bound(1))), &laws, 2048));
    assert!(!run(&given(&no_guard, relation(Bound(0))), &laws, 2048));
    assert!(!run(&given(&eq_guard, relation(Bound(0))), &laws, 2048));
    assert!(!run(&ready, &laws[..2], 2048));
    assert!(!run(&ready, &laws[1..], 2048));
    assert!(!run(&ready, &laws, 4));
    assert!(run(&ready, &laws, 2048));
}
