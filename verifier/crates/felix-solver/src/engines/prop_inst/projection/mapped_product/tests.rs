use super::*;
use crate::engines::prop_inst::test_support::check_using;
use felix_core::{checked_foundation, GlobalTyping};
use Term::{Bound, Global};

type T = Term<u32>;
type Laws = Vec<(&'static str, T)>;
fn fun() -> CoreType {
    CoreType::arrow(Set, Set)
}
fn app(i: u32, t: T) -> T {
    T::app(Global(i), t)
}
fn binary(i: u32, x: T, y: T) -> T {
    T::app(app(i, x), y)
}
fn op(x: T, y: T) -> T {
    binary(0, x, y)
}
fn p(x: T) -> T {
    app(1, x)
}
fn inv(x: T) -> T {
    app(2, x)
}
fn q(x: T) -> T {
    app(3, x)
}
fn nz(x: T) -> T {
    app(4, x)
}
fn pow(x: T) -> T {
    app(5, x)
}
fn eq(x: T, y: T) -> T {
    Eq(Set, x.into(), y.into())
}
fn and(x: T, y: T) -> T {
    And(x.into(), y.into())
}
fn all(n: usize, t: T) -> T {
    (0..n).fold(t, |body, _| T::forall(Set, body))
}

fn example(bits: usize, capture: bool) -> (ProofContext<u32>, Laws, T) {
    let typing = GlobalTyping::from_lookup(|n| match n {
        0 | 6 => Some(CoreType::arrow(Set, fun())),
        1 | 3 | 4 => Some(CoreType::arrow(Set, Prop)),
        2 | 5 | 7 => Some(fun()),
        8 => Some(CoreType::arrow(fun(), Set)),
        _ => Some(Set),
    });
    let root = ProofContext::root(checked_foundation().unwrap(), typing);
    let mut ctx = root.extend_binder(Set).extend_binder(Set);
    let one = app(7, Global(90));
    let make = |flag, u, v| if bits & flag == 0 { op(u, v) } else { op(v, u) };
    let equal = |u, v| if bits & 16 == 0 { eq(u, v) } else { eq(v, u) };
    let y = Bound(0);
    let w = Bound(1);
    let x = pow(y.clone());
    let z = inv(y.clone());
    let alias = Global(41);
    let name = Global(42);
    // Bound(1) would denote the very same argument used at this application.
    let argument = if capture { Bound(2) } else { Bound(0) };
    let graph = app(8, Lam(Set, make(8, Bound(2), pow(app(7, argument))).into()));
    for fact in [
        p(y.clone()),
        p(w.clone()),
        nz(y.clone()),
        eq(app(7, y.clone()), y.clone()),
        equal(alias.clone(), make(1, x.clone(), y.clone())),
        equal(name.clone(), graph),
    ] {
        ctx = ctx.extend_hypothesis(ctx.scoped_term(&fact).unwrap());
    }
    let lhs = make(4, alias, make(2, w.clone(), z));
    let rhs = if bits & 128 == 0 {
        binary(6, name, y)
    } else {
        make(8, w, x)
    };
    let goal = if bits & 32 == 0 {
        eq(lhs, rhs)
    } else {
        eq(rhs, lhs)
    };
    let (a, b, c) = (Bound(2), Bound(1), Bound(0));
    let pair = and(p(b.clone()), p(c.clone()));
    let laws = vec![
        (
            "evaluation",
            T::forall(
                fun(),
                all(
                    1,
                    T::imp(
                        p(c.clone()),
                        eq(
                            binary(6, app(8, b.clone()), c.clone()),
                            T::app(b.clone(), c.clone()),
                        ),
                    ),
                ),
            ),
        ),
        (
            "associativity",
            all(
                3,
                T::imp(
                    and(p(a.clone()), pair.clone()),
                    eq(
                        op(op(a.clone(), b.clone()), c.clone()),
                        op(a, op(b.clone(), c.clone())),
                    ),
                ),
            ),
        ),
        (
            "commutativity",
            all(
                2,
                T::imp(
                    pair.clone(),
                    eq(op(b.clone(), c.clone()), op(c.clone(), b.clone())),
                ),
            ),
        ),
        (
            "inverse",
            all(
                1,
                T::imp(
                    p(c.clone()),
                    T::imp(
                        nz(c.clone()),
                        equal(op(c.clone(), inv(c.clone())), one.clone()),
                    ),
                ),
            ),
        ),
        (
            "unit",
            all(
                1,
                T::imp(p(c.clone()), equal(make(64, c.clone(), one), c.clone())),
            ),
        ),
        ("range", all(1, T::imp(p(c.clone()), q(pow(c.clone()))))),
        (
            "inclusion",
            all(
                1,
                Eq(
                    Prop,
                    q(c.clone()).into(),
                    and(p(c.clone()), nz(c.clone())).into(),
                ),
            ),
        ),
        (
            "inverse type",
            all(1, T::imp(p(c.clone()), p(inv(c.clone())))),
        ),
        ("closure", all(2, T::imp(pair, p(op(b, c))))),
    ];
    (ctx, laws, goal)
}
fn check(ctx: &ProofContext<u32>, laws: &[(&str, T)], goal: &T, cap: usize) -> bool {
    check_using(ctx, laws, goal, cap, try_prove)
}

#[test]
fn all_factor_orders_alias_directions_and_guards_replay() {
    for bits in 0..256 {
        let (ctx, mut laws, goal) = example(bits, false);
        if bits & 128 != 0 {
            laws.remove(0);
        }
        if bits % 3 != 0 {
            laws.reverse();
        }
        assert!(check(&ctx, &laws, &goal, 2048), "variant {bits}");
    }
}

#[test]
fn missing_laws_and_wrong_lambda_scope_are_rejected() {
    let (ctx, laws, goal) = example(0, false);
    assert!(check(&ctx, &laws, &goal, 2048));
    for ix in 0..laws.len() {
        let mut reduced = laws.clone();
        reduced.remove(ix);
        assert!(
            !check(&ctx, &reduced, &goal, 2048),
            "missing {}",
            laws[ix].0
        );
    }
    for cap in [1, 32, 120, 230] {
        assert!(!check(&ctx, &laws, &goal, cap));
    }
    let (other, laws, goal) = example(0, true);
    assert!(!check(&other, &laws, &goal, 2048));
}

#[test]
fn unreachable_equations_and_closure_rules_do_not_shadow_valid_ones() {
    let (ctx, mut laws, goal) = example(31, false);
    let mut irrelevant = vec![];
    for (label, rule) in &laws {
        if matches!(*label, "inverse" | "range" | "associativity") {
            irrelevant.push(("unreachable", T::imp(nz(Global(99)), rule.clone())));
        }
    }
    irrelevant.push(("cycle", all(1, T::imp(p(Bound(0)), p(Bound(0))))));
    assert!(!check(&ctx, &irrelevant, &goal, 2048));
    irrelevant.append(&mut laws);
    assert!(check(&ctx, &irrelevant, &goal, 2048));
}

#[test]
fn interchange_needs_distribution_swap_grouping_and_local_evaluation() {
    let typing = GlobalTyping::from_lookup(|n| match n {
        0 | 6 | 9 | 10 => Some(CoreType::arrow(Set, fun())),
        _ => Some(Set),
    });
    let root = ProofContext::root(checked_foundation().unwrap(), typing);
    let a = Global(21);
    let b = Global(22);
    let u = Global(23);
    let v = Global(24);
    let w = Global(25);
    let name = Global(26);
    let x = Bound(2);
    let y = Bound(1);
    let z = Bound(0);
    let eval = |a, b| binary(6, Global(27), binary(10, a, b));
    let call = |a, b| binary(9, a, b);
    let local = all(2, eq(eval(y.clone(), z.clone()), op(y.clone(), z.clone())));
    for swap in [false, true] {
        let factor = |t, r| if swap { call(r, t) } else { call(t, r) };
        let lhs = op(
            op(a.clone(), b.clone()),
            factor(op(u.clone(), v.clone()), w.clone()),
        );
        let rhs = eval(
            op(a.clone(), factor(u.clone(), w.clone())),
            op(b.clone(), factor(v.clone(), w.clone())),
        );
        let alias = eq(lhs, name.clone());
        let ctx = root.extend_hypothesis(root.scoped_term(&alias).unwrap());
        let extended = ctx.extend_hypothesis(ctx.scoped_term(&local).unwrap());
        let mut rules = vec![
            (
                "group",
                all(
                    3,
                    eq(
                        op(op(x.clone(), y.clone()), z.clone()),
                        op(x.clone(), op(y.clone(), z.clone())),
                    ),
                ),
            ),
            (
                "swap",
                all(2, eq(op(y.clone(), z.clone()), op(z.clone(), y.clone()))),
            ),
            (
                "distribute",
                all(
                    3,
                    eq(
                        factor(op(x.clone(), y.clone()), z.clone()),
                        op(factor(x.clone(), z.clone()), factor(y.clone(), z.clone())),
                    ),
                ),
            ),
        ];
        for goal in [eq(name.clone(), rhs.clone()), eq(rhs, name.clone())] {
            rules.reverse();
            assert!(check(&extended, &rules, &goal, 2048));
            assert!(!check(&ctx, &rules, &goal, 2048));
            assert!(!check(&extended, &rules, &goal, 12));
            for ix in 0..rules.len() {
                let mut reduced = rules.clone();
                reduced.remove(ix);
                assert!(!check(&extended, &reduced, &goal, 2048));
            }
        }
    }
}

#[test]
fn difference_of_differences_replays_only_with_negation_laws() {
    let root = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(|n| match n {
            0 => Some(CoreType::arrow(Set, fun())),
            2 => Some(fun()),
            _ => Some(Set),
        }),
    );
    let (a, b, c, d) = (Global(11), Global(12), Global(13), Global(14));
    let (x, y, z) = (Bound(2), Bound(1), Bound(0));
    let rules = vec![
        (
            "group",
            all(
                3,
                eq(
                    op(op(x.clone(), y.clone()), z.clone()),
                    op(x, op(y.clone(), z.clone())),
                ),
            ),
        ),
        (
            "swap",
            all(2, eq(op(y.clone(), z.clone()), op(z.clone(), y.clone()))),
        ),
        (
            "distribute",
            all(
                2,
                eq(inv(op(y.clone(), z.clone())), op(inv(y), inv(z.clone()))),
            ),
        ),
        ("twice", all(1, eq(inv(inv(z.clone())), z))),
    ];
    let sub = |u, v| op(u, inv(v));
    let facts = and(
        eq(Global(16), sub(Global(17), Global(18))),
        and(
            eq(Global(17), sub(a.clone(), b.clone())),
            eq(Global(18), sub(c.clone(), d.clone())),
        ),
    );
    let ctx = root.extend_hypothesis(root.scoped_term(&facts).unwrap());
    let rhs = sub(op(a.clone(), d), op(b.clone(), c.clone()));
    for g in [eq(Global(16), rhs.clone()), eq(rhs, Global(16))] {
        assert!(check(&ctx, &rules, &g, 2048));
        assert!(!check(&ctx, &rules, &g, 10));
        assert!(!check(&root, &rules, &g, 2048));
        for i in 0..rules.len() {
            let mut fewer = rules.clone();
            fewer.remove(i);
            assert!(!check(&ctx, &fewer, &g, 2048));
        }
    }
    assert!(!check(
        &ctx,
        &rules,
        &eq(Global(16), sub(op(a.clone(), a), op(b, c))),
        2048
    ));
}

#[test]
fn nested_right_distribution_requires_all_laws_and_guard_projections() {
    let root = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(|n| match n {
            0 | 6 => Some(CoreType::arrow(Set, fun())),
            1 | 3 => Some(CoreType::arrow(Set, Prop)),
            2 => Some(fun()),
            _ => Some(Set),
        }),
    );
    let (x, y, z) = (Bound(2), Bound(1), Bound(0));
    let sum = |a, b| binary(6, a, b);
    let rules = vec![
        (
            "group",
            all(
                3,
                eq(
                    op(op(x.clone(), y.clone()), z.clone()),
                    op(x.clone(), op(y.clone(), z.clone())),
                ),
            ),
        ),
        (
            "distribute",
            all(
                3,
                T::imp(
                    p(z.clone()),
                    eq(
                        op(sum(x.clone(), y.clone()), z.clone()),
                        sum(op(x, z.clone()), op(y, z.clone())),
                    ),
                ),
            ),
        ),
    ];
    let k = Global(11);
    let (a, b, c) = (Global(12), Global(13), Global(14));
    let w = inv(Global(16));
    let alias = eq(Global(17), op(Global(18), w.clone()));
    let body = eq(
        Global(18),
        op(k.clone(), sum(a.clone(), sum(b.clone(), c.clone()))),
    );
    let guard = all(1, T::imp(q(z.clone()), and(p(inv(z.clone())), q(z))));
    let need = q(Global(16));
    let goal = eq(
        Global(17),
        op(k, sum(op(a, w.clone()), sum(op(b, w.clone()), op(c, w)))),
    );
    let facts = [alias, body, guard, need];
    for skip in 0..=facts.len() {
        let mut ctx = root.clone();
        for (i, h) in facts.iter().enumerate() {
            if i != skip {
                ctx = ctx.extend_hypothesis(ctx.scoped_term(h).unwrap());
            }
        }
        assert_eq!(check(&ctx, &rules, &goal, 2048), skip == facts.len());
        for i in 0..2 {
            assert!(!check(&ctx, &rules[i..=i], &goal, 2048));
        }
        assert!(!check(&ctx, &rules, &goal, 10));
    }
}

#[test]
fn evaluating_named_pair_needs_codomain_transport_and_input_evidence() {
    let root = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(|n| match n {
            0 | 6 | 9 | 10 | 11 | 12 => Some(CoreType::arrow(Set, fun())),
            2 | 5 | 13 => Some(fun()),
            1 | 3 => Some(CoreType::arrow(Set, Prop)),
            7 | 8 => Some(CoreType::arrow(Set, CoreType::arrow(Set, Prop))),
            _ => Some(Set),
        }),
    );
    let call = |x, y| binary(6, x, y);
    let join = |x, y| binary(9, x, y);
    let prod = |x, y| binary(10, x, y);
    let graph = |x, y| binary(11, x, y);
    let mem = |x, y| binary(7, x, y);
    let subset = |x, y| binary(8, x, y);
    let singleton = |x| app(13, x);
    let (x, y, z) = (Bound(2), Bound(1), Bound(0));
    let universe = Global(26);
    let ty = |x, set| mem(x, binary(12, Global(25), set));
    let mut laws = vec![
        (
            "apply both",
            all(
                3,
                T::imp(
                    ty(y.clone(), universe.clone()),
                    eq(
                        call(join(x.clone(), y.clone()), z.clone()),
                        op(call(x.clone(), z.clone()), call(y.clone(), z.clone())),
                    ),
                ),
            ),
        ),
        (
            "apply prod",
            all(
                3,
                eq(
                    call(prod(x.clone(), y.clone()), z.clone()),
                    prod(call(x.clone(), z.clone()), call(y.clone(), z.clone())),
                ),
            ),
        ),
        (
            "apply constant",
            all(
                2,
                eq(call(graph(Global(25), y.clone()), z.clone()), y.clone()),
            ),
        ),
        (
            "narrow",
            all(1, ty(graph(Global(25), z.clone()), singleton(z.clone()))),
        ),
        (
            "widen",
            all(
                3,
                T::imp(
                    ty(x.clone(), y.clone()),
                    T::imp(subset(y.clone(), z.clone()), ty(x.clone(), z.clone())),
                ),
            ),
        ),
        (
            "subset",
            all(
                2,
                Eq(
                    Prop,
                    subset(y.clone(), z.clone()).into(),
                    T::forall(
                        Set,
                        T::imp(mem(z.clone(), x.clone()), mem(z.clone(), y.clone())),
                    )
                    .into(),
                ),
            ),
        ),
        (
            "singleton",
            all(
                2,
                Eq(
                    Prop,
                    mem(y.clone(), singleton(z.clone())).into(),
                    eq(y.clone(), z.clone()).into(),
                ),
            ),
        ),
    ];
    let name = prod(Global(14), Global(15));
    let a = Global(16);
    let b = Global(17);
    let val = inv(Global(18));
    let arg = Global(19);
    let facts = [
        eq(
            name.clone(),
            join(prod(a.clone(), b.clone()), graph(Global(25), val.clone())),
        ),
        p(Global(18)),
        all(1, T::imp(p(z.clone()), mem(inv(z), universe))),
    ];
    let lhs = call(name, arg.clone());
    let rhs = op(prod(call(a, arg.clone()), call(b, arg)), val);
    for skip in 0..=facts.len() {
        let mut ctx = root.clone();
        for (i, h) in facts.iter().enumerate() {
            if i != skip {
                ctx = ctx.extend_hypothesis(ctx.scoped_term(h).unwrap());
            }
        }
        for g in [eq(lhs.clone(), rhs.clone()), eq(rhs.clone(), lhs.clone())] {
            laws.reverse();
            assert_eq!(check(&ctx, &laws, &g, 2048), skip == facts.len());
            if skip == facts.len() {
                for i in 0..laws.len() {
                    let mut reduced = laws.clone();
                    reduced.remove(i);
                    assert!(!check(&ctx, &reduced, &g, 2048));
                }
                assert!(!check(&ctx, &laws, &g, 20));
            }
        }
    }
}
#[test]
fn quantified_pair_can_align_under_applications_without_binding_a_local_variable() {
    let root = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(|n| match n {
            2 => Some(fun()),
            0 | 6 | 9 => Some(CoreType::arrow(Set, fun())),
            8 => Some(CoreType::arrow(fun(), Set)),
            7 => Some(CoreType::arrow(Set, CoreType::arrow(Set, Prop))),
            _ => Some(Set),
        }),
    );
    let mem = |x| binary(7, x, Global(21));
    let actual = |x| app(8, Lam(Set, binary(6, x, Bound(0)).into()));
    let other = |x| app(8, Lam(Set, binary(9, Bound(0), x).into()));
    let arg = Global(22);
    let alias = all(
        1,
        T::imp(
            mem(Bound(0)),
            and(
                eq(actual(Bound(1)), other(Bound(1))),
                eq(other(Bound(1)), actual(Bound(1))),
            ),
        ),
    );
    let rhs = |x| binary(6, x, Global(23));
    let facts = [
        and(mem(arg.clone()), mem(Global(28))),
        alias,
        eq(inv(Global(24)), rhs(arg.clone())),
    ];
    let law = all(
        2,
        T::imp(
            mem(Bound(1)),
            T::imp(
                eq(Bound(0), rhs(Bound(1))),
                and(
                    eq(Global(25), Global(25)),
                    eq(op(other(Bound(2)), Global(26)), rhs(Bound(1))),
                ),
            ),
        ),
    );
    let g = eq(op(actual(arg.clone()), Global(26)), inv(Global(24)));
    let laws = [("bundle", law)];
    for skip in 0..=facts.len() {
        let mut ctx = root.clone();
        for (i, h) in facts.iter().enumerate() {
            if i != skip {
                ctx = ctx.extend_hypothesis(ctx.scoped_term(h).unwrap());
            }
        }
        assert_eq!(check(&ctx, &laws, &g, 2048), skip == facts.len());
        assert!(!check(&ctx, &[], &g, 2048));
        assert!(!check(&ctx, &laws, &g, 10));
        let other = eq(op(actual(Global(27)), Global(26)), inv(Global(24)));
        assert!(!check(&ctx, &laws, &other, 2048));
    }
}
