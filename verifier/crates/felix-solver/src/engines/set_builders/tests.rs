//! Synthetic constructor trees independent of library identifiers and order.
use super::*;
use crate::{PremiseSource, SolverBudget, SolverPremise, SolverTaskMode};
use felix_core::{checked_foundation, FoundationAxiomTag as Axiom, GlobalTyping};
use felix_kernel::replay_derivation;

type T = Term<u32>;

fn binary_term(op: Tag, x: T, y: T) -> T {
    T::app(T::app(T::Intrinsic(op), x), y)
}
fn pair(x: T, y: T) -> T {
    binary_term(Tag::OrderedPair, x, y)
}
fn pair_set(x: T, y: T) -> T {
    binary_term(Tag::PairSet, x, y)
}
fn member(x: T, y: T) -> T {
    binary_term(Tag::Member, x, y)
}
fn union(x: T, y: T) -> T {
    T::app(T::Intrinsic(Tag::FamilyUnion), pair_set(x, y))
}
fn eq(x: T, y: T) -> T {
    T::eq_term(Set, x, y)
}

fn check(
    goal: T,
    definitions: &[T],
    hyps: &[T],
    axioms: &[Axiom],
    work: usize,
    nodes: usize,
) -> bool {
    let typing = GlobalTyping::from_lookup(|id| {
        Some(match *id {
            500 => CoreType::arrow(Set, Set),
            501 => CoreType::arrow(Set, Prop),
            502 => CoreType::arrow(Set, CoreType::arrow(Set, Set)),
            503 => CoreType::arrow(Set, CoreType::arrow(Set, Prop)),
            _ => Set,
        })
    });
    let mut ctx = Context::root(checked_foundation().unwrap(), typing);
    let mut rules = Vec::new();
    for t in definitions {
        rules.push((
            ctx.scoped_term(t).unwrap().close().unwrap(),
            PremiseSource::Imported,
        ));
    }
    for &ax in axioms {
        rules.push((
            ctx.foundation().axiom_frozen(ax).eliminate_void(),
            PremiseSource::Foundation(ax),
        ));
    }
    for h in hyps {
        ctx = ctx.extend_hypothesis(ctx.scoped_term(h).unwrap());
    }
    let premises = rules
        .iter()
        .map(|(fact, source)| SolverPremise {
            name: "unrelated_label",
            fact,
            source: *source,
        })
        .collect::<Vec<_>>();
    let goal = ctx.scoped_term(&goal).unwrap();
    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &premises,
        task_mode: SolverTaskMode::Theorem,
        import_base: 1,
    };
    let mut rec = ProofReconstructor::new(&ctx, &premises, 1, nodes);
    let mut budget = BudgetTracker::new(SolverBudget {
        max_work: work,
        ..Default::default()
    });
    assert!(should_attempt(&problem));
    let (proof, work_used) = match run(&problem, &mut budget, &mut rec) {
        EngineResult::Proved {
            proof, work_used, ..
        } => (proof, work_used),
        EngineResult::Incomplete { work_used, .. } => {
            assert_eq!(work_used, work - budget.remaining_work());
            assert!(rec.into_used_premises().is_empty());
            return false;
        }
    };
    assert_eq!(work_used, work - budget.remaining_work());
    assert!(rec.proof_nodes() <= nodes);
    let mut imports = vec![ctx.scoped_term(&T::Truth).unwrap().close().unwrap()];
    for i in rec.into_used_premises() {
        assert_eq!(premises[i].source, PremiseSource::Imported);
        imports.push(premises[i].fact.clone());
    }
    let result = replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        &imports,
        ctx.types(),
        ctx.hypotheses(),
        proof.derivation(),
    )
    .unwrap();
    assert_eq!(result, goal);
    let referenced = proof.derivation().dependencies_and_node_count().0;
    assert_eq!(
        referenced.len(),
        imports.len() - 1,
        "a failed branch retained an import"
    );
    !referenced.iter().any(|ix| ix.0 == 0)
}

const RULES: [Axiom; 4] = [
    Axiom::FamilyUnionCharacteristic,
    Axiom::EmptyCharacteristic,
    Axiom::OrderedPairInjective,
    Axiom::PairSetCharacteristic,
];

#[test]
fn projecting_a_component_after_a_union_split_needs_both_branches() {
    let product = |a, b| T::app(T::app(T::Global(502), a), b);
    let relation = |a, b| T::app(T::app(T::Global(503), a), b);
    let inclusion = T::forall(
        Set,
        T::forall(
            Set,
            T::eq_term(
                Prop,
                relation(T::Bound(1), T::Bound(0)),
                T::forall(
                    Set,
                    T::imp(
                        member(T::Bound(0), T::Bound(2)),
                        member(T::Bound(0), T::Bound(1)),
                    ),
                ),
            ),
        ),
    );
    let guard = member(
        pair(T::Bound(3), T::Bound(2)),
        product(T::Bound(1), T::Bound(0)),
    );
    let result = T::and(
        member(T::Bound(3), T::Bound(1)),
        member(T::Bound(2), T::Bound(0)),
    );
    let projection = (0..4).fold(T::imp(guard, result), |body, _| T::forall(Set, body));
    let set = T::Global(733);
    let source = T::Global(92);
    let union_alias = T::Global(93);
    let branch = product(T::Global(31), set.clone());
    let goal = member(T::Global(47), set);
    let run = |codomain, left, rule| {
        let alias = eq(union_alias.clone(), union(left, branch.clone()));
        let relation = relation(source.clone(), product(T::Global(81), T::Global(codomain)));
        let hyp = member(pair(T::Global(58), T::Global(47)), union_alias.clone());
        check(
            goal.clone(),
            &[T::Truth, rule, projection.clone()],
            &[alias, hyp, relation],
            &RULES,
            2048,
            1024,
        )
    };
    assert!(run(733, source.clone(), inclusion.clone()));
    assert!(!run(734, source.clone(), inclusion.clone()));
    assert!(!run(733, T::Global(99), inclusion));
    assert!(!run(733, source.clone(), T::Truth));
}

#[test]
fn binary_union_of_arbitrary_sets_works_without_any_library_definition() {
    let formula = |swap: bool| {
        let a = T::Bound(2);
        let b = T::Bound(1);
        let x = T::Bound(0);
        let lhs = member(x.clone(), union(a.clone(), b.clone()));
        let first = member(x.clone(), a);
        let second = member(x, b);
        let rhs = if swap {
            T::or(second, first)
        } else {
            T::or(first, second)
        };
        T::forall(
            Set,
            T::forall(Set, T::forall(Set, T::eq_term(Prop, lhs, rhs))),
        )
    };
    for swap in [true, false] {
        assert!(check(formula(swap), &[], &[], &RULES, 4096, 8192));
        assert!(!check(formula(swap), &[], &[], &RULES[1..], 4096, 8192));
    }
}

#[test]
fn membership_uses_authorized_rules_and_respects_both_budgets() {
    let x = T::Global(15);
    let set = union(
        pair_set(T::Global(10), T::Global(20)),
        pair_set(x.clone(), T::Global(40)),
    );
    let try_member = |elem, axioms: &[Axiom], work, nodes| {
        check(
            member(elem, set.clone()),
            &[T::Truth],
            &[],
            axioms,
            work,
            nodes,
        )
    };
    assert!(try_member(x.clone(), &RULES, 4096, 8192));
    assert!(!try_member(T::Global(76), &RULES, 4096, 8192));
    assert!(!try_member(x.clone(), &RULES[1..], 4096, 8192));
    assert!(!try_member(x.clone(), &RULES, 1, 8192));
    assert!(!try_member(x, &RULES, 4096, 1));
}

fn graph(keys: &[u32]) -> T {
    let mut out = T::Intrinsic(Tag::Empty);
    for (i, k) in keys.iter().enumerate() {
        let entry = pair(T::Global(*k), T::Global(100 + i as u32));
        out = union(out, pair_set(entry.clone(), entry));
    }
    out
}

#[test]
fn arbitrary_graphs_support_witnesses_and_domain_in_both_directions() {
    for keys in [&[19, 3][..], &[16, 23, 55, 67][..]] {
        let r = T::Global(71);
        let def = eq(r.clone(), graph(keys));
        let relation = T::forall(
            Set,
            T::imp(
                member(T::Bound(0), r.clone()),
                T::exists(
                    Set,
                    T::exists(Set, eq(T::Bound(2), pair(T::Bound(1), T::Bound(0)))),
                ),
            ),
        );
        assert!(check(
            relation,
            &[def.clone(), T::Truth],
            &[],
            &RULES,
            4096,
            8192
        ));

        let dom = |set| T::app(T::Global(500), set);
        let rule = T::forall(
            Set,
            T::forall(
                Set,
                T::eq_term(
                    Prop,
                    member(T::Bound(0), dom(T::Bound(1))),
                    T::exists(Set, member(pair(T::Bound(1), T::Bound(0)), T::Bound(2))),
                ),
            ),
        );
        let alternatives = keys
            .iter()
            .rev()
            .map(|&k| eq(T::Bound(0), T::Global(k)))
            .reduce(T::or)
            .unwrap();
        let goal = T::forall(
            Set,
            T::eq_term(Prop, member(T::Bound(0), dom(r)), alternatives),
        );
        let defs = [rule, T::Truth, def];
        assert!(check(goal.clone(), &defs, &[], &RULES, 4096, 8192));
        assert!(!check(goal, &defs, &[], &RULES[..3], 4096, 8192));
    }
}

#[test]
fn uniqueness_requires_distinctness_and_fails_for_conflicting_values() {
    let unique = |r| T::app(T::Global(501), r);
    let predicate = T::forall(
        Set,
        T::eq_term(
            Prop,
            unique(T::Bound(0)),
            T::forall(
                Set,
                T::forall(
                    Set,
                    T::forall(
                        Set,
                        T::imp(
                            T::and(
                                member(pair(T::Bound(2), T::Bound(1)), T::Bound(3)),
                                member(pair(T::Bound(2), T::Bound(0)), T::Bound(3)),
                            ),
                            eq(T::Bound(1), T::Bound(0)),
                        ),
                    ),
                ),
            ),
        ),
    );
    let r = T::Global(72);
    let distinct = T::not(eq(T::Global(999), T::Global(903)));
    let prove = |keys: &[u32], hyps: &[T]| {
        check(
            unique(r.clone()),
            &[T::Truth, eq(r.clone(), graph(keys)), predicate.clone()],
            hyps,
            &RULES,
            4096,
            8192,
        )
    };
    assert!(prove(&[903, 999], std::slice::from_ref(&distinct)));
    assert!(!prove(&[903, 999], &[]));
    assert!(!prove(&[903, 903], &[distinct]));
}

#[test]
fn guarded_membership_consequence_needs_every_guard_and_an_actual_entry() {
    let read = |s, i| T::app(T::app(T::Global(502), s), i);
    let guard = |s| T::app(T::Global(501), s);
    let law = T::forall(
        Set,
        T::forall(
            Set,
            T::forall(
                Set,
                T::imp(
                    guard(T::Bound(2)),
                    T::imp(
                        member(pair(T::Bound(0), T::Bound(1)), T::Bound(2)),
                        eq(read(T::Bound(2), T::Bound(0)), T::Bound(1)),
                    ),
                ),
            ),
        ),
    );
    let alias = T::Global(333);
    let defs = [eq(alias.clone(), graph(&[79, 80, 81, 82])), T::Truth, law];
    let g = guard(alias.clone());
    let test = |i, y, h: &[T]| {
        check(
            eq(read(alias.clone(), T::Global(i)), T::Global(y)),
            &defs,
            h,
            &RULES,
            4096,
            8192,
        )
    };
    assert!(test(81, 102, std::slice::from_ref(&g)));
    assert!(!test(81, 102, &[]));
    assert!(!test(81, 100, &[g]));
}

#[test]
fn conditional_equation_chain_needs_alias_and_guard_only_argument() {
    let read = |s| T::app(T::Global(500), s);
    let at = |s, i| T::app(T::app(T::Global(502), s), i);
    let singleton = |x: T| union(pair_set(x.clone(), x), T::Intrinsic(Tag::Empty));
    let value = T::Global(711);
    let alias = T::Global(41);
    let domain = T::Global(99);
    let law = T::forall(
        Set,
        T::forall(
            Set,
            T::imp(
                member(T::Bound(1), T::Bound(0)),
                eq(
                    read(singleton(T::Bound(1))),
                    at(singleton(T::Bound(1)), T::Bound(1)),
                ),
            ),
        ),
    );
    let lookup = T::forall(
        Set,
        T::forall(
            Set,
            T::imp(
                member(T::Bound(0), T::Bound(1)),
                eq(at(T::Bound(1), T::Bound(0)), T::Bound(0)),
            ),
        ),
    );
    // This rule matches the same constructor. Its unavailable first
    // premise must cause rollback before the successful law is tried.
    let rejected = T::forall(
        Set,
        T::forall(
            Set,
            T::imp(
                T::app(T::Global(501), T::Bound(1)),
                T::imp(
                    member(T::Bound(1), T::Bound(0)),
                    eq(read(singleton(T::Bound(1))), T::Bound(1)),
                ),
            ),
        ),
    );
    let prove = |result, arg, named, axioms: &[Axiom]| {
        check(
            eq(read(alias.clone()), result),
            &[lookup.clone(), rejected.clone(), law.clone()],
            &[
                eq(named, singleton(value.clone())),
                T::and(T::Truth, member(arg, domain.clone())),
            ],
            axioms,
            1024,
            1024,
        )
    };
    let run = |out, arg| prove(out, arg, alias.clone(), &RULES);
    assert!(run(value.clone(), value.clone()));
    assert!(!run(value.clone(), T::Global(777)));
    assert!(!run(T::Global(777), value.clone()));
    assert!(!prove(value.clone(), value.clone(), T::Global(778), &RULES));
    assert!(!prove(
        value.clone(),
        value.clone(),
        alias.clone(),
        &RULES[1..]
    ));
}

#[test]
fn membership_witness_must_satisfy_the_whole_goal_in_both_branches() {
    use Term::{And, Bound, Exists, Forall, Global, Or};
    let law = Forall(
        Set,
        T::eq_term(
            Prop,
            member(Bound(0), Global(5)),
            Exists(
                Set,
                And(
                    Or(
                        member(Bound(0), Global(7)).into(),
                        member(Bound(0), Global(8)).into(),
                    )
                    .into(),
                    eq(Bound(1), T::app(Global(500), Bound(0))).into(),
                )
                .into(),
            ),
        )
        .into(),
    );
    let target = |set| {
        Exists(
            Set,
            And(
                member(Bound(0), Global(set)).into(),
                eq(Global(33), T::app(Global(500), Bound(0))).into(),
            )
            .into(),
        )
    };
    let hyps = [member(Global(33), Global(5))];
    let axioms = [
        Axiom::PairSetCharacteristic,
        Axiom::FamilyUnionCharacteristic,
    ];
    let check_branches = |second, limit| {
        let definitions = [eq(Global(4), union(Global(7), Global(second))), law.clone()];
        check(target(4), &definitions, &hyps, &axioms, limit, 2048)
    };
    assert!(check_branches(8, 2048));
    assert!(!check_branches(9, 2048));
    assert!(!check_branches(8, 4));
}
