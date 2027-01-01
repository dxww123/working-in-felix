//! A local name for the result determines which of several equally
//! shaped quantified inputs is applicable.
use super::*;

fn value(i: usize) -> T {
    Global(100 + i as u32)
}
fn property(x: T) -> T {
    Term::forall(Set, binary(3, Bound(0), x))
}
fn definition(a: T, b: T) -> T {
    eq(a, unary(5, b))
}

/// The last argument is fixed by a universally quantified property.
/// Every intermediate value has a separate defining equality.
fn law(count: usize, layers: usize) -> T {
    let result = (0..layers).fold(Bound(0), |x, _| unary(6, x));
    let mut body = unary(0, result);
    for i in 0..count {
        body = Term::imp(definition(Bound(i), Bound(i + 1)), body);
    }
    body = Term::imp(unary(1, Bound(count)), body);
    body = Term::imp(property(Bound(count + 1)), body);
    (0..=count).fold(body, |p, _| Term::forall(Set, p))
}

fn aliases(count: usize, layers: usize, omit: Option<usize>) -> (ProofContext<u32>, T) {
    let mut ctx = context();
    for i in 0..count {
        if Some(i) != omit {
            ctx = given(&ctx, definition(value(i), value(i + 1)));
        }
    }
    let mut result = value(0);
    for i in 0..layers {
        let name = Global(200 + i as u32);
        ctx = given(&ctx, eq(name.clone(), unary(6, result)));
        result = name;
    }
    (ctx, unary(0, result))
}

#[test]
fn named_outputs_select_the_shared_input_before_matching_quantified_guards() {
    for (count, layers) in [(3, 1), (18, 2), (36, 4)] {
        let (ctx, goal) = aliases(count, layers, None);
        let source = value(count);
        let ctx = given(&ctx, unary(1, source.clone()));
        let ctx = given(&ctx, property(source));
        let mut rules = [
            ("irrelevant", unary(2, Global(22))),
            ("derive", law(count, layers)),
        ];
        assert!(prove(&ctx, &rules, &goal, 2048));
        // The most recent quantified facts have the right shape and all
        // their side conditions, but do not generate this particular result.
        let noisy = (25..42).fold(ctx, |c, i| {
            given(&given(&c, unary(1, Global(i))), property(Global(i)))
        });
        rules.reverse();
        rules[0].0 = "renamed";
        assert!(!prove(&noisy, &rules, &goal, count));
        assert!(prove(&noisy, &rules, &goal, 2048));
    }
}

#[test]
fn a_partial_alias_chain_or_an_unrelated_guard_cannot_prove_the_result() {
    let count = 5;
    let (ctx, goal) = aliases(count, 3, None);
    let (broken, _) = aliases(count, 3, Some(2));
    let rules = [("rule", law(count, 3))];
    let input = value(count);
    let with_guard = given(&ctx, unary(1, input.clone()));
    assert!(!prove(
        &given(&with_guard, property(Global(24))),
        &rules,
        &goal,
        2048
    ));
    assert!(!prove(
        &given(&ctx, property(input.clone())),
        &rules,
        &goal,
        2048
    ));
    let partial = given(
        &given(&broken, unary(1, input.clone())),
        property(input.clone()),
    );
    assert!(!prove(&partial, &rules, &goal, 2048));
    assert!(prove(
        &given(&with_guard, property(input)),
        &rules,
        &goal,
        2048
    ));
}
