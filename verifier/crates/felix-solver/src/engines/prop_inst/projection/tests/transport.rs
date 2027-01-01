use super::*;

fn all(t: T) -> T {
    Term::forall(Set, t)
}

/// P is the larger domain, Q the smaller. Two functions agree on P.
/// Transport a two-variable law along that equality, then transport the
/// returned pointwise conclusion in the opposite direction.
fn example(reverse: bool, capture: bool) -> (Vec<T>, T) {
    let p = |x| unary(0, x);
    let q = |x| unary(1, x);
    let tag = |x| unary(2, x);
    let next = |x| unary(5, x);
    let rel = |x, y| binary(3, x, y);
    let at = |f, x| binary(4, f, x);
    let (f, g, pt, output) = (Global(30), Global(31), Global(32), Global(33));
    let lift = all(Term::imp(q(Bound(0)), and(p(Bound(0)), p(next(Bound(0))))));
    let equality = {
        let a = at(f.clone(), Bound(0));
        let b = at(g.clone(), Bound(0));
        all(Term::imp(
            p(Bound(0)),
            if reverse { eq(b, a) } else { eq(a, b) },
        ))
    };
    let law = |domain: T, function: T, index: T| {
        all(Term::imp(
            domain,
            all(Term::imp(
                q(Bound(0)),
                rel(
                    at(function.clone(), Bound(1)),
                    at(at(function, next(index)), Bound(0)),
                ),
            )),
        ))
    };
    let result = |function: T, name: T| {
        and(
            tag(name),
            all(Term::imp(
                q(Bound(0)),
                rel(at(function, next(pt.clone())), Bound(0)),
            )),
        )
    };
    let source = law(
        p(Bound(0)),
        g.clone(),
        if capture { Bound(0) } else { Bound(1) },
    );
    let contract = all(all(Term::imp(
        and(p(Bound(1)), law(q(Bound(0)), Bound(3), Bound(1))),
        result(Bound(2), Bound(0)),
    )));
    let facts = vec![
        p(f),
        q(pt.clone()),
        lift,
        equality,
        source,
        and(tag(Global(34)), contract),
    ];
    (facts, result(g, output))
}

fn verify(facts: &[T], goal: &T, cap: usize) -> bool {
    let ctx = facts
        .iter()
        .fold(context(), |ctx, h| given(&ctx, h.clone()));
    check(&ctx, &[], goal, cap)
}

#[test]
fn local_transport_replays_both_directions_under_nested_binders() {
    for flip in [false, true] {
        let (mut facts, goal) = example(flip, false);
        for _ in 0..2 {
            assert!(verify(&facts, &goal, 2048));
            facts.reverse();
        }
    }
}

#[test]
fn local_transport_requires_each_guard_and_rolls_back_partial_proofs() {
    let (facts, goal) = example(false, false);
    for i in 0..facts.len() {
        let mut subset = facts.clone();
        subset.remove(i);
        assert!(!verify(&subset, &goal, 2048), "missing fact {i}");
    }
    for cap in [1, 16, 40] {
        assert!(!verify(&facts, &goal, cap));
    }
}

#[test]
fn local_transport_keeps_the_outer_and_inner_indices_distinct() {
    let (mut facts, goal) = example(true, true);
    assert!(!verify(&facts, &goal, 2048));
    let (good, _) = example(true, false);
    facts.insert(0, good[4].clone());
    assert!(verify(&facts, &goal, 2048));
}
