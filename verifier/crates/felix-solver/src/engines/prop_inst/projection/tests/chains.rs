use super::super::super::test_support::check_using;
use super::*;

#[test]
fn guarded_links_require_the_middle_facts_and_alias_evidence() {
    let edge = |x, y| binary(3, x, y);
    let step = Term::imp(
        unary(0, Bound(1)),
        Term::imp(
            edge(Bound(2), Bound(1)),
            Term::imp(edge(Bound(1), Bound(0)), edge(Bound(2), Bound(0))),
        ),
    );
    let law = (0..3).fold(step, |body, _| Term::forall(Set, body));
    let laws = [("compose", law)];
    let ctx = given(
        &context(),
        and(edge(Global(8), Global(9)), edge(Global(9), Global(10))),
    );
    let ctx = given(&ctx, edge(Global(11), Global(12)));
    let goal = and(edge(Global(8), Global(12)), edge(Global(9), Global(12)));
    let verify = |ctx: &ProofContext<u32>, cap| {
        check_using(ctx, &laws, &goal, cap, guarded_chain::try_prove)
    };
    let guards = and(unary(0, Global(9)), unary(0, Global(10)));
    assert!(!verify(&given(&ctx, guards.clone()), 2048));
    let ctx = given(&ctx, eq(Global(10), Global(11)));
    assert!(!verify(&given(&ctx, unary(0, Global(9))), 2048));
    let ctx = given(&ctx, guards);
    assert!(!check_using(
        &ctx,
        &[],
        &goal,
        2048,
        guarded_chain::try_prove
    ));
    assert!(verify(&ctx, 2048));
    assert!(!verify(&ctx, 1));
}

#[test]
fn the_pointwise_condition_must_hold_under_the_new_witness_and_binder() {
    let contract = |item| {
        Term::exists(
            Set,
            and(
                unary(2, Bound(0)),
                Term::forall(
                    Set,
                    Term::imp(unary(0, Bound(0)), binary(3, item, Bound(1))),
                ),
            ),
        )
    };
    let source = Term::forall(
        Set,
        Term::imp(unary(1, Bound(0)), contract(unary(5, Bound(0)))),
    );
    let rewrite = |guard| {
        Term::forall(
            Set,
            Term::imp(unary(guard, Bound(0)), eq(unary(5, Bound(0)), Bound(0))),
        )
    };
    let mut laws = [("witness", source), ("rewrite", rewrite(0))];
    let goal = contract(Bound(0));
    let ctx = given(&context(), and(unary(1, Global(9)), unary(2, Global(9))));
    let verify = |ctx: &ProofContext<u32>, laws: &[(&str, T)], cap| {
        check_using(ctx, laws, &goal, cap, via_operands)
    };
    assert!(verify(&ctx, &laws, 2048));
    laws.reverse();
    assert!(verify(&ctx, &laws, 2048));
    assert!(!verify(&ctx, &laws, 1));
    assert!(!verify(&context(), &laws, 2048));
    assert!(!verify(&ctx, &laws[1..], 2048));
    // The second predicate holds of the witness and a named constant.
    // Neither is the arbitrary point of the requested universal guarantee.
    laws[0].1 = rewrite(2);
    assert!(!verify(&ctx, &laws, 2048));
}

#[test]
fn a_guard_and_equation_share_one_justified_substitution() {
    let point = |x| unary(0, x);
    let output = |x: T, b| and(unary(1, x.clone()), eq(unary(6, x), unary(7, b)));
    let guarded = Term::imp(
        point(Bound(0)),
        Term::imp(
            eq(unary(5, Bound(0)), Bound(2)),
            Term::imp(eq(Bound(2), unary(6, Bound(1))), output(Bound(0), Bound(1))),
        ),
    );
    let law = (0..3).fold(guarded, |body, _| Term::forall(Set, body));
    let laws = [("paired", law)];
    let goal = |b| Term::forall(Set, Term::imp(point(Bound(0)), output(Bound(0), b)));
    let condition = Term::forall(
        Set,
        Term::imp(point(Bound(0)), eq(unary(5, Bound(0)), Global(10))),
    );
    let root = given(&context(), eq(Global(9), unary(6, Global(8))));
    let alias = eq(Global(10), Global(9));
    let ctx = given(&root, condition);
    assert!(!check(&ctx, &laws, &goal(Global(8)), 2048));
    assert!(!check(
        &given(&root, alias.clone()),
        &laws,
        &goal(Global(8)),
        2048
    ));
    let ctx = given(&ctx, alias);
    assert!(check(&ctx, &laws, &goal(Global(8)), 2048));
    assert!(!check(&ctx, &laws, &goal(Global(11)), 2048));
    assert!(!check(&ctx, &laws, &goal(Global(8)), 1));
}
