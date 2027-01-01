use super::*;
use crate::kernel_helpers::{
    empty, eq_prop, eq_set, family_union, foralls, member, ordered_pair, pair_set, subset_term,
};
use CanonicalTerm::{Bound, Global};
use CoreType::{Prop, Set};

fn operator(driver: &mut ModuleDriver, name: &str, result: CoreType) -> GlobalId {
    driver
        .register_global(
            name,
            CoreType::arrow(Set, CoreType::arrow(Set, result)),
            None,
        )
        .unwrap()
}

fn call(id: GlobalId, x: Term, y: Term) -> Term {
    Term::app(Term::app(Global(id), x), y)
}

fn publish(driver: &mut ModuleDriver, marker: &str, term: Term) -> Fact {
    let fact = felix_core::check_canonical_core(&driver.closure.global_typing(), &term).unwrap();
    driver.facts.insert(marker.into(), fact.clone());
    fact
}

fn classify(driver: &mut ModuleDriver, name: &str, rule: Term) {
    let fact = publish(driver, name, rule);
    let (p, c) = split_premise_and_conclusion_globals(fact.term());
    driver.push_classification(name.into(), p, c, fact);
}

fn application(space: GlobalId, eval: GlobalId) -> Term {
    foralls(
        4,
        Term::imp(
            member(Bound(3), call(space, Bound(2), Bound(1))),
            Term::imp(
                member(Bound(0), Bound(2)),
                member(call(eval, Bound(3), Bound(0)), Bound(1)),
            ),
        ),
    )
}

fn product(target: GlobalId) -> Term {
    foralls(
        4,
        Term::imp(
            member(Bound(3), Bound(2)),
            Term::imp(
                member(Bound(1), Bound(0)),
                member(
                    ordered_pair(Bound(3), Bound(1)),
                    call(target, Bound(2), Bound(0)),
                ),
            ),
        ),
    )
}

fn typing_names<'a>(driver: &'a ModuleDriver, ids: &[GlobalId]) -> Vec<&'a str> {
    driver
        .implicit_typing_rules(&ids.iter().copied().collect())
        .into_iter()
        .map(|(name, _)| name.as_str())
        .collect()
}

#[test]
fn consumer_order_applies_to_typing_definitions_and_cached_aliases() {
    let mut d = ModuleDriver::new();
    let mut ids = vec![];
    for (owner, label) in [(1, "first"), (7, "later")] {
        d.set_current_module_owner(owner);
        let op = operator(&mut d, label, Set);
        ids.push(op);
        let equation = foralls(
            2,
            eq_set(
                call(op, Bound(1), Bound(0)),
                family_union(pair_set(Bound(1), Bound(0))),
            ),
        );
        let fact = publish(&mut d, label, equation);
        d.definition_facts.insert(op, (label.into(), fact));
        classify(&mut d, &format!("{label}_type"), product(op));
    }
    d.enter_module(3, &[1, 7, 3]).unwrap();
    for (order, expected) in [
        ([1, 7, 3], ["first", "later"]),
        ([7, 1, 3], ["later", "first"]),
        ([1, 7, 3], ["first", "later"]),
    ] {
        d.set_search_order(&order).unwrap();
        assert_eq!(
            typing_names(&d, &ids),
            expected.map(|s| format!("{s}_type"))
        );
        let names: Vec<_> = d
            .primitive_set_definitions(&ids)
            .into_iter()
            .map(|(name, _)| name.as_str())
            .collect();
        assert_eq!(names, expected);
        let pairs = d.collect_transparent_alias_pairs(&ids);
        let (a, b) = if order[0] == 1 { (0, 1) } else { (1, 0) };
        assert_eq!(pairs, [(ids[a], ids[b])]);
        assert_eq!(
            d.transparent_alias_cache.borrow().canon_by_gid[&ids[b]],
            ids[a]
        );
    }
}

#[test]
fn typing_candidates_follow_renamed_symbols_and_visible_classifications_only() {
    let mut driver = ModuleDriver::new();
    driver.set_current_module_owner(7);
    let pair = operator(&mut driver, "crossed", Set);
    let eval = operator(&mut driver, "at", Set);
    let space = operator(&mut driver, "arrows", Set);
    let other = operator(&mut driver, "unused", Set);
    classify(&mut driver, "unrelated", product(other));
    classify(&mut driver, "build", product(pair));
    classify(&mut driver, "evaluate", application(space, eval));
    // A theorem with the same statement is not a classification.
    publish(&mut driver, "ordinary", application(space, eval));
    assert_eq!(typing_names(&driver, &[pair, space]), ["evaluate", "build"]);
    assert_eq!(typing_names(&driver, &[space]), ["evaluate"]);
    assert!(typing_names(&driver, &[eval]).is_empty());
    driver.rebuild_classification_indices();
    assert_eq!(typing_names(&driver, &[pair, space]), ["evaluate", "build"]);
    let seed = call(space, empty(), empty());
    let goal = Term::Truth;
    let selected = driver
        .collect_atp_premises(
            PremiseMode::Normal,
            None,
            true,
            false,
            [&goal, &seed].into_iter(),
        )
        .unwrap();
    assert!(selected.iter().any(|p| p.name == "evaluate"));
    for scope in [None, Some(&[][..])] {
        let explicit = driver
            .collect_atp_premises(
                PremiseMode::Normal,
                scope,
                false,
                false,
                [&goal, &seed].into_iter(),
            )
            .unwrap();
        assert!(!explicit.iter().any(|p| p.name == "evaluate"));
    }
    driver.apply_module_visibility_fast(8, Arc::new(ModuleMask::from_ids(&[8])));
    assert!(typing_names(&driver, &[pair, space]).is_empty());
}

#[test]
fn typing_edges_check_each_operand_and_its_actual_domain() {
    let mut driver = ModuleDriver::new();
    let carrier = operator(&mut driver, "family", Set);
    let eval = operator(&mut driver, "eval", Set);
    let first = member(Bound(3), call(carrier, Bound(2), Bound(1)));
    let second = member(Bound(0), Bound(2));
    let goal = member(call(eval, Bound(3), Bound(0)), Bound(1));
    classify(
        &mut driver,
        "missing",
        foralls(4, Term::imp(first.clone(), goal.clone())),
    );
    classify(
        &mut driver,
        "wrong_guard",
        foralls(
            4,
            Term::imp(
                first.clone(),
                Term::imp(member(Bound(0), Bound(1)), goal.clone()),
            ),
        ),
    );
    classify(
        &mut driver,
        "wrong_factor",
        foralls(
            4,
            Term::imp(
                Term::and(member(Bound(3), Bound(2)), member(Bound(1), Bound(0))),
                member(
                    ordered_pair(Bound(1), Bound(3)),
                    call(carrier, Bound(2), Bound(0)),
                ),
            ),
        ),
    );
    classify(
        &mut driver,
        "extra",
        foralls(
            4,
            Term::imp(
                first.clone(),
                Term::imp(
                    second.clone(),
                    Term::imp(member(Bound(1), Bound(2)), goal.clone()),
                ),
            ),
        ),
    );
    assert!(typing_names(&driver, &[carrier]).is_empty());
    classify(
        &mut driver,
        "combined",
        foralls(4, Term::imp(Term::and(second.clone(), first), goal.clone())),
    );
    classify(
        &mut driver,
        "interleaved",
        foralls(
            3,
            Term::imp(
                member(Bound(2), call(carrier, Bound(1), Bound(0))),
                foralls(1, Term::imp(second, goal)),
            ),
        ),
    );
    assert_eq!(
        typing_names(&driver, &[carrier]),
        ["combined", "interleaved"]
    );
}

#[test]
fn primitive_definitions_are_selected_by_equation_and_referenced_head() {
    let mut driver = ModuleDriver::new();
    let union = operator(&mut driver, "concat", Set);
    let subset = operator(&mut driver, "contained", Prop);
    let insert = operator(&mut driver, "attach", Set);
    let inter = operator(&mut driver, "common", Set);
    let minus = operator(&mut driver, "remove", Set);
    let opaque = operator(&mut driver, "outside", Set);
    let lhs = |id| call(id, Bound(1), Bound(0));
    let ext = |id, condition| {
        foralls(
            3,
            eq_prop(
                member(Bound(0), call(id, Bound(2), Bound(1))),
                Term::and(member(Bound(0), Bound(2)), condition),
            ),
        )
    };
    let defs = [
        (
            union,
            "mix",
            foralls(
                2,
                eq_set(lhs(union), family_union(pair_set(Bound(1), Bound(0)))),
            ),
        ),
        (
            subset,
            "ordered",
            foralls(2, eq_prop(lhs(subset), subset_term(Bound(1), Bound(0)))),
        ),
        (
            insert,
            "added",
            foralls(2, eq_set(lhs(insert), Term::set_insert(Bound(1), Bound(0)))),
        ),
        (inter, "shared", ext(inter, member(Bound(0), Bound(1)))),
        (
            minus,
            "left_only",
            ext(minus, Term::not(member(Bound(0), Bound(1)))),
        ),
        (
            opaque,
            "excluded",
            foralls(2, eq_set(lhs(opaque), lhs(union))),
        ),
    ];
    for (id, name, equation) in defs {
        let fact = publish(&mut driver, name, equation);
        driver.definition_facts.insert(id, (name.into(), fact));
    }
    let selected =
        driver.primitive_set_definitions(&[minus, insert, opaque, union, inter, subset, inter]);
    let names: Vec<_> = selected.iter().map(|d| d.0.as_str()).collect();
    assert_eq!(names, ["ordered", "added", "mix", "shared", "left_only"]);
    assert!(driver.primitive_set_definitions(&[opaque]).is_empty());
}

#[test]
fn mixed_authorization_is_rejected_before_trivial_proof_or_cache() {
    let mut driver = ModuleDriver::new();
    let ctx = ProofContext::root(driver.foundation.clone(), driver.closure.global_typing());
    let goal = ctx.scoped_term(&Term::Truth).unwrap();
    let mut imports = ProofImports::default();
    let result = driver.discharge_scoped_auto_full(
        "mixed",
        &ctx,
        &goal,
        Some(&[]),
        true,
        false,
        &mut imports,
    );
    assert!(matches!(result, Err(CheckingError::ProofStepMismatch(_))));
    assert!(imports.is_empty());
}
