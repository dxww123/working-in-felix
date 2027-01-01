use super::*;

fn witnesses(count: usize, body: T) -> T {
    (0..count).fold(body, |b, _| Term::Exists(Set, b.into()))
}

fn fields(indices: &[usize]) -> T {
    indices
        .iter()
        .enumerate()
        .map(|(tag, &index)| binary(3, Bound(index), Global(20 + tag as u32)))
        .reduce(and)
        .unwrap()
}

#[test]
fn ordered_projected_witnesses_can_be_a_prefix_suffix_or_subsequence() {
    let ctx = context();
    let goal = witnesses(4, fields(&[3, 2, 1, 0]));
    for (count, indices) in [
        (4, [3, 2, 1, 0]),
        (7, [3, 2, 1, 0]),
        (7, [6, 5, 4, 3]),
        (8, [6, 4, 3, 1]),
        (12, [3, 2, 1, 0]),
    ] {
        let extra = (0..count).map(|i| unary(2, Bound(i))).reduce(and).unwrap();
        let source = witnesses(count, and(extra, fields(&indices)));
        let mut rules = [("noise", unary(1, Global(16))), ("package", source)];
        for _ in 0..2 {
            assert!(!prove(&ctx, &rules, &goal, 2));
            assert!(
                prove(&ctx, &rules, &goal, 1024),
                "failed {indices:?} of {count}"
            );
            rules.reverse();
            rules[0].0 = "renamed";
        }
    }
}

#[test]
fn a_matching_field_is_only_a_hint_and_all_output_conditions_are_required() {
    let ctx = context();
    let goal = witnesses(2, and(fields(&[1, 0]), unary(1, Bound(1))));
    // The only syntactic match for the first field belongs to a witness
    // that lacks the extra property. Another candidate has the property
    // but requires an equality to provide the same field.
    let facts = and(
        fields(&[1, 0]),
        and(unary(1, Bound(2)), binary(3, Bound(2), Global(30))),
    );
    let rules = [("package", witnesses(3, facts))];
    assert!(!prove(&ctx, &rules, &goal, 2048));
    let full = given(&ctx, eq(Global(30), Global(20)));
    assert!(prove(&full, &rules, &goal, 2048));
}

#[test]
fn outer_witness_is_recovered_from_a_local_condition() {
    let inner = and(unary(1, Bound(0)), binary(3, Bound(0), Bound(1)));
    let law = Term::forall(
        Set,
        Term::imp(unary(0, Bound(0)), Term::Exists(Set, inner.clone().into())),
    );
    let claim = and(unary(2, Bound(1)), inner);
    let goal = Term::Exists(Set, Term::Exists(Set, claim.into()).into());
    let mut rules = [("unused", unary(0, Global(19))), ("supply", law)];
    let base = given(&context(), unary(0, Global(8)));
    let other = given(&base, unary(2, Global(9)));
    let full = given(&other, eq(Global(8), Global(9)));
    for _ in 0..2 {
        assert!(!prove(&base, &rules, &goal, 2048));
        assert!(!prove(&other, &rules, &goal, 2048));
        assert!(!prove(&full, &rules, &goal, 2));
        assert!(prove(&full, &rules, &goal, 2048));
        rules.reverse();
    }
}

#[test]
fn quantified_input_and_output_require_independent_alias_proofs() {
    let chain = |f, x| unary(f, unary(f, x));
    let pointwise = |p, x| Term::forall(Set, Term::imp(unary(p, Bound(0)), binary(3, x, Bound(0))));
    let input = pointwise(0, chain(5, Bound(2)));
    let output = pointwise(0, chain(6, Bound(1)));
    let law = Term::forall(
        Set,
        Term::forall(Set, Term::imp(unary(1, Bound(1)), Term::imp(input, output))),
    );
    let mut rules = [("noise", unary(1, Global(11))), ("transport", law)];
    let mut ctx = (0..4).fold(context(), |ctx, _| ctx.extend_binder(Set));
    for definition in [
        eq(Bound(0), unary(6, Bound(1))),
        eq(Bound(1), unary(6, Global(13))),
        eq(Bound(2), unary(5, Bound(3))),
        eq(Bound(3), unary(5, Global(12))),
    ] {
        ctx = given(&ctx, definition);
    }
    let goal = pointwise(0, Bound(1));
    let need = given(&ctx, pointwise(0, Bound(3)));
    let wrong = given(&given(&ctx, unary(1, Global(12))), pointwise(2, Bound(3)));
    let full = given(&need, unary(1, Global(12)));
    for _ in 0..2 {
        assert!(!prove(&need, &rules, &goal, 2048));
        assert!(!prove(&wrong, &rules, &goal, 2048));
        assert!(!prove(&full, &rules, &goal, 2));
        assert!(prove(&full, &rules, &goal, 2048));
        rules.reverse();
        rules[0].0 = "renamed";
    }
}

fn package() -> T {
    let both = Term::forall(
        Set,
        Term::imp(
            unary(0, Bound(0)),
            and(binary(3, Bound(0), Bound(2)), binary(3, Bound(0), Bound(1))),
        ),
    );
    let body = and(
        and(
            binary(3, Bound(1), Bound(2)),
            eq(Bound(1), unary(5, Bound(2))),
        ),
        both,
    );
    let exists = Term::Exists(Set, Term::Exists(Set, body.into()).into());
    Term::forall(
        Set,
        Term::imp(unary(0, Bound(0)), Term::imp(unary(1, Bound(0)), exists)),
    )
}
fn components() -> T {
    let parts = and(
        eq(unary(6, Bound(1)), unary(5, Bound(1))),
        unary(0, Bound(0)),
    );
    Term::forall(
        Set,
        Term::forall(
            Set,
            Term::imp(eq(Bound(0), Bound(1)), Term::imp(unary(0, Bound(0)), parts)),
        ),
    )
}
fn classification() -> T {
    Term::forall(
        Set,
        Term::forall(
            Set,
            Term::Eq(
                Prop,
                binary(3, Bound(1), Bound(0)).into(),
                and(unary(1, Bound(0)), unary(2, Bound(1))).into(),
            ),
        ),
    )
}
fn target(witness: T) -> T {
    let relation = Term::forall(
        Set,
        Term::imp(unary(0, Bound(0)), binary(3, Bound(0), witness)),
    );
    Term::Exists(
        Set,
        and(and(unary(2, Bound(0)), eq(Bound(0), Global(9))), relation).into(),
    )
}
#[test]
fn project_one_witness_with_classification_named_output_and_conditional_relation() {
    let mut rules = [
        ("supply", package()),
        ("class", classification()),
        ("parts", components()),
    ];
    let mut ctx = given(&given(&context(), unary(1, Global(8))), unary(0, Global(8)));
    for id in 20..32 {
        ctx = given(&ctx, unary(0, Global(id)));
    }
    let goal = target(Bound(1));
    assert!(!prove(&ctx, &rules, &goal, 2048));
    let full = given(&ctx, eq(Global(9), unary(6, Global(8))));
    assert!(!prove(&full, &rules[..2], &goal, 2048));
    for _ in 0..2 {
        assert!(!prove(&full, &rules, &goal, 1));
        assert!(!prove(&full, &rules, &target(Global(11)), 2048));
        assert!(prove(&full, &rules, &goal, 2048));
        rules.reverse();
        rules[0].0 = "renamed";
    }
}
