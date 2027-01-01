//! Image, set restriction and singletons are opaque constructors. The
//! supplied laws alone specify their behavior in this synthetic example.
use super::*;
use felix_core::CoreIntrinsicTag::{Member, OrderedPair};

fn member(x: T, s: T) -> T {
    T::app(T::app(T::Intrinsic(Member), x), s)
}
fn pair(x: T, y: T) -> T {
    T::app(T::app(T::Intrinsic(OrderedPair), x), y)
}
fn at(f: T, x: T) -> T {
    binary(19, f, x)
}
fn iff(a: T, b: T) -> T {
    T::eq_term(Prop, a, b)
}

#[test]
fn matching_a_joined_output_must_transport_names_and_prove_each_guard() {
    let mark = |x| unary(2, x);
    let source = all(
        4,
        T::imp(
            member(Bound(3), unary(15, Bound(2))),
            T::imp(
                unary(3, Bound(2)),
                T::imp(
                    eq(at(Bound(3), Global(20)), pair(Bound(1), Bound(0))),
                    T::and(
                        mark(at(Global(21), Bound(1))),
                        mark(at(Global(21), Bound(0))),
                    ),
                ),
            ),
        ),
    );
    let laws = [("correlated", source)];
    let goal = T::and(mark(Global(30)), mark(Global(31)));
    let proofs = [
        eq(Global(30), at(Global(32), Global(33))),
        eq(Global(31), at(Global(32), Global(34))),
        eq(Global(32), Global(21)),
        member(Global(35), unary(15, Global(36))),
        unary(3, Global(36)),
        eq(at(Global(35), Global(20)), pair(Global(33), Global(34))),
    ];
    for skip in 0..proofs.len() {
        let mut base = context(0);
        for (j, p) in proofs.iter().enumerate() {
            if j != skip {
                base = given(&base, p.clone());
            }
        }
        assert!(!check(&base, &laws, &goal, 2048));
        let complete = given(&base, proofs[skip].clone());
        assert!(!check(&complete, &laws, &goal, 4));
        assert!(check(&complete, &laws, &goal, 2048));
    }
}

#[test]
fn classified_pairs_need_closure_on_both_components_of_every_case() {
    let criterion = all(
        4,
        T::imp(
            eq(Bound(3), at(Bound(2), Bound(1))),
            iff(
                member(Bound(0), pair(Bound(2), Bound(1))),
                T::or(
                    eq(Bound(0), pair(Bound(2), Bound(3))),
                    eq(Bound(0), pair(Bound(3), Bound(1))),
                ),
            ),
        ),
    );
    let injective = all(
        4,
        iff(
            eq(pair(Bound(3), Bound(2)), pair(Bound(1), Bound(0))),
            T::and(eq(Bound(3), Bound(1)), eq(Bound(2), Bound(0))),
        ),
    );
    let closed = all(
        2,
        T::imp(
            member(Bound(1), Bound(2)),
            T::imp(
                member(Bound(0), Bound(2)),
                member(at(Bound(1), Bound(0)), Bound(2)),
            ),
        ),
    );
    let laws = [("class", criterion), ("inverse", injective)];
    let goal = T::and(member(Global(30), Bound(0)), member(Global(31), Bound(0)));
    let base = given(
        &context(1),
        member(pair(Global(30), Global(31)), pair(Global(32), Global(33))),
    );
    let left = given(&base, member(Global(32), Bound(0)));
    let both = given(&left, member(Global(33), Bound(0)));
    let complete = given(&both, closed.clone());
    assert!(!check(&left, &laws, &goal, 2048));
    assert!(!check(&given(&left, closed), &laws, &goal, 2048));
    assert!(!check(&both, &laws, &goal, 2048));
    assert!(!check(&complete, &laws[..1], &goal, 2048));
    assert!(!check(&complete, &laws, &goal, 8));
    assert!(check(&complete, &laws, &goal, 2048));
}

#[test]
fn image_restriction_replays_only_with_all_characterizations_and_a_true_exclusion() {
    for (op, reverse) in [(10, false), (14, true)] {
        let sub = |a, b| binary(op, a, b);
        let relation = |f: T| T::and(unary(1, f.clone()), unary(2, f));
        let image = |f, d| unary(15, at(f, d));
        let maps = |d, c| unary(16, at(d, c));
        let minus = |d, a| unary(17, at(d, a));
        let one = |x| unary(18, x);
        let inclusion = all(
            2,
            iff(
                sub(Bound(1), Bound(0)),
                all(
                    1,
                    T::imp(member(Bound(0), Bound(2)), member(Bound(0), Bound(1))),
                ),
            ),
        );
        let graph = all(
            3,
            iff(
                member(Bound(2), image(Bound(1), Bound(0))),
                T::exists(
                    Set,
                    T::and(
                        member(Bound(0), Bound(1)),
                        member(pair(Bound(0), Bound(3)), Bound(2)),
                    ),
                ),
            ),
        );
        let evaluate = all(
            3,
            T::imp(
                relation(Bound(2)),
                T::imp(
                    member(pair(Bound(1), Bound(0)), Bound(2)),
                    eq(at(Bound(2), Bound(1)), Bound(0)),
                ),
            ),
        );
        let typed = all(
            3,
            T::imp(
                member(Bound(2), maps(Bound(1), Bound(0))),
                relation(Bound(2)),
            ),
        );
        let apply = all(
            4,
            T::imp(
                member(Bound(3), maps(Bound(2), Bound(1))),
                T::imp(
                    member(Bound(0), Bound(2)),
                    member(at(Bound(3), Bound(0)), Bound(1)),
                ),
            ),
        );
        let exclude = all(
            3,
            iff(
                member(Bound(0), minus(Bound(2), Bound(1))),
                T::and(
                    member(Bound(0), Bound(2)),
                    T::not(member(Bound(0), Bound(1))),
                ),
            ),
        );
        let singleton = all(
            2,
            iff(member(Bound(1), one(Bound(0))), eq(Bound(1), Bound(0))),
        );
        let mut laws = vec![
            ("subset", inclusion),
            ("graph", graph),
            ("apply", evaluate),
            ("typed", typed),
            ("codomain", apply),
            ("restriction", exclude),
            ("one", singleton),
        ];
        if reverse {
            laws.reverse();
        }
        let pointwise = |codomain| {
            all(
                1,
                T::imp(
                    member(Bound(0), Global(30)),
                    member(at(Global(31), Bound(0)), codomain),
                ),
            )
        };
        let without = minus(Global(33), one(Global(34)));
        let goal = T::and(
            T::and(
                sub(Global(40), Global(33)),
                sub(Global(40), without.clone()),
            ),
            pointwise(without),
        );
        let mut ctx = context(0);
        for fact in [
            sub(Global(30), Global(32)),
            member(Global(31), maps(Global(32), Global(33))),
            eq(Global(40), image(Global(31), Global(30))),
            pointwise(Global(40)),
        ] {
            ctx = given(&ctx, fact);
        }
        let wrong = given(&ctx, T::not(member(Global(35), Global(40))));
        let complete = given(&ctx, T::not(member(Global(34), Global(40))));
        let run = |ctx: &ProofContext<u32>, laws: &[(&str, T)], cap| {
            check_using(ctx, laws, &goal, cap, projection::via_operands)
        };
        assert!(!run(&wrong, &laws, 2048));
        assert!(!run(&complete, &laws, 4));
        for i in 0..laws.len() {
            let mut shortened = laws.clone();
            shortened.remove(i);
            assert!(!run(&complete, &shortened, 2048), "missing law {i}");
        }
        assert!(run(&complete, &laws, 2048));
    }
}
