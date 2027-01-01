use super::*;

fn belongs(x: T, y: T) -> T {
    Term::app(Term::app(Term::Intrinsic(CoreIntrinsicTag::Member), x), y)
}
fn inclusion_law() -> T {
    all(
        2,
        iff(
            binary(3, Bound(1), Bound(0)),
            all(
                1,
                Term::imp(belongs(Bound(0), Bound(2)), belongs(Bound(0), Bound(1))),
            ),
        ),
    )
}

#[test]
fn a_guarded_conjunction_must_establish_the_universal_clause_in_its_actual_domain() {
    let domain = Global(44);
    let base = Global(55);
    let range = Global(66);
    let first = Global(72);
    let second = Global(81);
    let rel = |x| binary(3, domain.clone(), x);
    let goal = and(rel(first.clone()), rel(second.clone()));
    for id in [5, 7] {
        let definition = all(
            2,
            Term::imp(
                eq(Bound(0), unary(id, Bound(1))),
                iff(
                    binary(3, domain.clone(), Bound(0)),
                    and(
                        unary(1, Bound(1)),
                        all(
                            1,
                            Term::imp(
                                belongs(Bound(0), domain.clone()),
                                belongs(unary(6, Bound(0)), range.clone()),
                            ),
                        ),
                    ),
                ),
            ),
        );
        let observed = all(
            1,
            Term::imp(
                belongs(Bound(0), domain.clone()),
                and(
                    unary(2, Bound(0)),
                    belongs(unary(6, Bound(0)), base.clone()),
                ),
            ),
        );
        let hyps = [
            eq(first.clone(), unary(id, Global(96))),
            eq(second.clone(), unary(id, Global(92))),
            unary(1, Global(96)),
            unary(1, Global(92)),
            observed,
            binary(3, base.clone(), range.clone()),
        ];
        let mut laws = [("def", definition), ("incl", inclusion_law())];
        for _ in 0..2 {
            laws.reverse();
            let build = |skip| {
                hyps.iter()
                    .enumerate()
                    .filter(|(i, _)| *i != skip)
                    .fold(context(), |ctx, (_, h)| given(&ctx, h.clone()))
            };
            let ctx = build(hyps.len());
            assert!(check(&ctx, &laws, &goal, 2048));
            for i in 0..hyps.len() {
                assert!(!check(&build(i), &laws, &goal, 2048));
            }
            assert!(!check(&ctx, &laws[..1], &goal, 2048));
            assert!(!check(&ctx, &laws, &goal, 1));
        }
    }
}

#[test]
fn exclusion_uses_only_the_matching_negative_observation_and_the_complete_package() {
    let not = |a: T| Term::Not(a.into());
    let a = Global(64);
    let b = Global(99);
    let source = Global(101);
    let codomain = Global(102);
    let target = Global(103);
    let point = Global(104);
    let value = Global(105);
    let remove = all(
        3,
        iff(
            belongs(Bound(2), op(Bound(1), Bound(0))),
            and(
                belongs(Bound(2), Bound(1)),
                not(belongs(Bound(2), Bound(0))),
            ),
        ),
    );
    let singleton = all(
        2,
        iff(
            belongs(Bound(1), unary(7, Bound(0))),
            eq(Bound(1), Bound(0)),
        ),
    );
    let bundle = all(
        2,
        Term::imp(
            eq(Bound(1), unary(6, Bound(0))),
            Term::imp(
                unary(2, Bound(0)),
                and(unary(0, Bound(0)), belongs(Bound(1), codomain.clone())),
            ),
        ),
    );
    let goal = and(
        belongs(a.clone(), codomain),
        binary(
            3,
            source.clone(),
            op(target.clone(), unary(7, point.clone())),
        ),
    );
    let mut rules = [
        ("observe", bundle),
        ("unique", singleton),
        ("relation", inclusion_law()),
        ("exclude", remove),
    ];
    for id in [5, 6] {
        let hyp = all(
            1,
            Term::imp(
                belongs(Bound(0), source.clone()),
                and(
                    belongs(Bound(0), target.clone()),
                    eq(unary(id, Bound(0)), value.clone()),
                ),
            ),
        );
        let negative = |v| not(eq(unary(id, point.clone()), v));
        let hyps = [
            hyp,
            eq(a.clone(), unary(6, b.clone())),
            unary(2, b.clone()),
            negative(value.clone()),
        ];
        let build = |skip| {
            hyps.iter()
                .enumerate()
                .filter(|(i, _)| *i != skip)
                .fold(context(), |ctx, (_, h)| given(&ctx, h.clone()))
        };
        let ctx = build(hyps.len());
        for i in 0..hyps.len() {
            rules.rotate_left(1);
            assert!(check_using(&ctx, &rules, &goal, 2048, via_operands));
            assert!(!check_using(&build(i), &rules, &goal, 2048, via_operands));
            assert!(!check_using(&ctx, &rules[..3], &goal, 2048, via_operands));
        }
        assert!(!check_using(&ctx, &rules, &goal, 1, via_operands));
        assert!(!check_using(
            &given(&build(3), negative(Global(88))),
            &rules,
            &goal,
            2048,
            via_operands
        ));
    }
}

#[test]
fn an_existential_output_uses_rigid_guards_before_ambiguous_inputs() {
    let root = context().extend_binder(Set);
    let rel = |x, y| binary(3, x, y);
    let predicate = |v| all(1, Term::imp(unary(2, Bound(0)), rel(Bound(0), v)));
    for (param, name, other) in [(27, 29, 45), (33, 42, 34)] {
        let chosen = Global(param);
        let hidden = Global(other);
        let alias = Global(name);
        let rule = all(
            2,
            Term::imp(
                rel(Bound(1), Bound(0)),
                Term::imp(
                    predicate(Bound(1)),
                    Term::exists(
                        Set,
                        and(rel(Bound(0), Bound(2)), rel(Bound(0), alias.clone())),
                    ),
                ),
            ),
        );
        let laws = [("rule", rule)];
        let goal = Term::exists(
            Set,
            and(rel(Bound(0), chosen.clone()), rel(Bound(0), Bound(1))),
        );
        let facts = [
            rel(chosen, hidden.clone()),
            predicate(hidden),
            eq(Bound(0), alias),
        ];
        for reverse in [false, true] {
            let build = |omit| {
                let mut active = facts
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| *i != omit)
                    .map(|(_, f)| f.clone())
                    .collect::<Vec<_>>();
                active.extend((73..83).map(|i| predicate(Global(i))));
                if reverse {
                    active.reverse();
                }
                active
                    .into_iter()
                    .fold(root.clone(), |ctx, f| given(&ctx, f))
            };
            let ctx = build(facts.len());
            assert!(check_using(&ctx, &laws, &goal, 2048, via_operands));
            for i in 0..facts.len() {
                assert!(!check_using(&build(i), &laws, &goal, 2048, via_operands));
            }
            assert!(!check_using(&ctx, &laws, &goal, 1, via_operands));
        }
    }
}
