//! Symbol changes, input order and distractors must not change which
//! projection or constructor is justified. Each positive run is replayed.
use super::*;

#[test]
fn preservation_ignores_unrelated_imports_and_competing_local_definitions() {
    for (symbol, reverse) in [(0, false), (4, true)] {
        let p = |v| unary(symbol, v);
        let q = |v| unary(symbol + 1, v);
        let op = |a, b| binary(19, a, b);
        let rule = all(
            2,
            T::imp(p(Bound(1)), T::imp(q(Bound(0)), p(op(Bound(1), Bound(0))))),
        );
        let mut laws = (0..512)
            .map(|i| ("other", unary(8, Global(i + 90))))
            .collect::<Vec<_>>();
        if reverse {
            laws.insert(0, ("renamed", rule));
        } else {
            laws.push(("test", rule));
        }
        let mut ctx = context(2);
        for i in 0..320 {
            ctx = given(&ctx, eq(Global(5000 + i), unary(18, Global(8000 + i))));
        }
        let mut relevant = vec![
            eq(Bound(0), op(Global(30), Global(32))),
            eq(Bound(1), op(Global(31), Global(33))),
            eq(Bound(0), op(Global(35), Global(34))),
            p(Global(30)),
            p(Global(31)),
            q(Global(32)),
        ];
        if reverse {
            relevant.reverse();
        }
        for hyp in relevant {
            ctx = given(&ctx, hyp);
        }
        let goal = T::and(p(Bound(0)), p(Bound(1)));
        let run = |ctx: &ProofContext<u32>, cap| {
            check_using(ctx, &laws, &goal, cap, projection::via_operands)
        };
        assert!(!run(&ctx, 4096));
        let ready = given(&ctx, q(Global(33)));
        assert!(!run(&ready, 8));
        assert!(run(&ready, 4096));
    }
}

#[test]
fn an_image_argument_must_be_in_the_input_domain_before_projecting() {
    let at = |x| unary(15, x);
    let pointwise = all(
        1,
        T::imp(
            unary(0, Bound(0)),
            T::and(unary(1, Bound(0)), unary(2, Bound(0))),
        ),
    );
    let local = given(&context(0), pointwise);
    let target = eq(unary(16, Global(30)), Global(31));
    let required = all(1, T::imp(unary(3, Bound(0)), unary(1, at(Bound(0)))));
    let consumer = all(1, T::imp(required, eq(unary(16, Bound(0)), Global(31))));
    let typing = |head| all(1, T::imp(unary(head, Bound(0)), unary(0, at(Bound(0)))));
    let run = |head, cap| {
        check_using(
            &local,
            &[("domain", typing(head)), ("use", consumer.clone())],
            &target,
            cap,
            projection::via_operands,
        )
    };
    assert!(!run(4, 2048));
    assert!(!run(3, 4));
    assert!(run(3, 2048));
}

#[test]
fn a_quantified_definition_preserves_rigid_arguments_and_shared_domains() {
    let domain = |x| unary(15, x);
    let h = |x| unary(0, x);
    let local = given(&context(1), eq(domain(Global(35)), Bound(0)));
    let local = given(&local, eq(domain(Global(36)), Bound(0)));
    let local = given(&local, h(Global(35)));
    let intro = all(
        1,
        T::imp(
            h(Bound(0)),
            all(
                1,
                T::imp(
                    binary(10, Bound(0), domain(Bound(1))),
                    binary(11, Bound(1), Bound(0)),
                ),
            ),
        ),
    );
    let use_it = all(
        2,
        T::imp(
            eq(domain(Bound(1)), Bound(0)),
            T::eq_term(
                Prop,
                binary(12, Bound(1), Bound(0)),
                all(
                    1,
                    T::imp(
                        binary(10, Bound(0), Bound(1)),
                        binary(11, Bound(2), Bound(0)),
                    ),
                ),
            ),
        ),
    );
    let laws = [("definition", use_it), ("producer", intro)];
    let run = |arg, cap| {
        check_using(
            &local,
            &laws,
            &binary(12, Global(arg), Bound(0)),
            cap,
            projection::via_operands,
        )
    };
    assert!(!run(36, 2048));
    assert!(!run(35, 4));
    assert!(run(35, 2048));
}
