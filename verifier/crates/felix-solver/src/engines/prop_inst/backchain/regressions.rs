use super::super::{
    definitions, projection,
    test_support::{check, check_using},
};
use super::*;
use felix_core::{checked_foundation, GlobalTyping};
use CanonicalTerm::{Bound, Global};
use CoreType::{Prop, Set};
mod aliases;
mod projections;
mod ranges;

type T = CanonicalTerm<u32>;
fn context(binders: usize) -> ProofContext<u32> {
    let types = GlobalTyping::from_lookup(|id: &u32| {
        Some(match id {
            0..=9 => CoreType::arrow(Set, Prop),
            10..=14 => CoreType::arrow(Set, CoreType::arrow(Set, Prop)),
            15..=18 => CoreType::arrow(Set, Set),
            19 => CoreType::arrow(Set, CoreType::arrow(Set, Set)),
            _ => Set,
        })
    });
    let ctx = ProofContext::root(checked_foundation().unwrap(), types);
    (0..binders).fold(ctx, |base, _| base.extend_binder(Set))
}
fn given(ctx: &ProofContext<u32>, t: T) -> ProofContext<u32> {
    ctx.extend_hypothesis(ctx.scoped_term(&t).unwrap())
}
fn unary(id: u32, x: T) -> T {
    T::app(Global(id), x)
}
fn binary(id: u32, x: T, y: T) -> T {
    T::app(unary(id, x), y)
}
fn eq(x: T, y: T) -> T {
    T::eq_term(Set, x, y)
}
fn all(n: usize, r: T) -> T {
    (0..n).fold(r, |body, _| T::forall(Set, body))
}

#[test]
fn cycle_selection_skips_shared_irrelevant_operands_and_replays_the_selected_law() {
    let ctx = given(&context(0), eq(unary(15, Global(20)), Global(21)));
    let ctx = given(&ctx, eq(unary(15, Global(21)), Global(20)));
    let mut operand = Global(23);
    for _ in 0..16 {
        let child = std::sync::Arc::new(operand);
        operand = T::App(T::App(Global(19).into(), child.clone()).into(), child);
    }
    let laws = [
        ("irrelevant", all(1, eq(operand.clone(), operand))),
        ("law", all(1, eq(unary(15, Bound(0)), Global(22)))),
    ];
    let goal = eq(unary(15, Global(21)), Global(22));
    assert!(check_using(
        &ctx,
        &laws,
        &goal,
        1024,
        super::super::orbit::try_prove
    ));
}

#[test]
fn disjunction_requires_the_case_theorem_the_fold_and_its_guard() {
    let ctx = context(1);
    let x = Bound(0);
    let fold = all(
        1,
        T::eq_term(
            Prop,
            unary(0, x),
            T::or(unary(1, Bound(0)), unary(2, Bound(0))),
        ),
    );
    let expanded = T::or(unary(1, Bound(0)), unary(2, Bound(0)));
    let rule = all(
        1,
        T::imp(unary(4, Bound(0)), T::or(unary(3, Bound(0)), expanded)),
    );
    let goal = T::or(unary(3, Bound(0)), unary(0, Bound(0)));
    let mut laws = vec![("renamed", fold)];
    laws.extend((0..512).map(|i| ("noise", unary(7, Global(i + 100)))));
    let guard = given(&ctx, unary(4, Bound(0)));
    let run = |ctx: &ProofContext<u32>, laws: &[(&str, T)], cap| {
        check_using(ctx, laws, &goal, cap, try_prove)
    };
    assert!(!run(&guard, &laws, 2048));
    laws.push(("different", rule));
    assert!(!run(&ctx, &laws, 2048));
    assert!(!run(&guard, &laws[1..], 2048));
    assert!(!run(&guard, &laws, 4));
    assert!(run(&guard, &laws, 2048));

    // Move the definition behind the same noise, leaving the case rule first.
    laws.reverse();
    assert!(!run(&ctx, &laws, 2048));
    assert!(!run(&guard, &laws[1..], 2048));
    assert!(!run(&guard, &laws, 128));
    assert!(run(&guard, &laws, 2048));
    let other = all(
        1,
        T::eq_term(
            Prop,
            unary(0, Bound(0)),
            T::or(unary(5, Bound(0)), unary(6, Bound(0))),
        ),
    );
    laws.insert(0, ("different expansion", other));
    assert!(!run(&guard, &laws[..laws.len() - 1], 2048));
    assert!(run(&guard, &laws, 2048));
}

#[test]
fn long_rule_checks_every_guard_even_after_all_parameters_are_bound() {
    let ctx = context(1);
    let result = T::and(unary(8, Bound(0)), unary(9, Bound(1)));
    let guard = unary(3, Bound(0));
    let mut rule = T::imp(unary(4, Bound(1)), result.clone());
    for _ in 0..30 {
        rule = T::imp(guard.clone(), rule);
    }
    let goal = all(1, T::imp(guard, result));
    let mut laws = vec![("irrelevant", T::Truth), ("renamed", all(2, rule))];
    let run = |ctx: &ProofContext<u32>, laws: &[(&str, T)], cap| {
        check_using(ctx, laws, &goal, cap, try_prove)
    };
    assert!(!run(&ctx, &laws, 2048));
    assert!(!run(&given(&ctx, unary(4, Global(20))), &laws, 2048));
    let valid = given(&ctx, unary(4, Bound(0)));
    assert!(!run(&valid, &laws, 2));
    assert!(run(&valid, &laws, 2048));
    laws.extend((0..512).map(|i| ("noise", unary(7, Global(i + 100)))));
    assert!(run(&valid, &laws, 2048));
    laws.reverse();
    assert!(!run(&ctx, &laws, 2048));
    assert!(!run(&valid, &laws, 128));
    assert!(run(&valid, &laws, 2048));
    // An earlier contract with an unsatisfied guard must not hide the match.
    let decoy = T::and(unary(8, Bound(0)), unary(9, Bound(1)));
    let decoy = (0..31).fold(decoy, |t, _| T::imp(unary(5, Bound(1)), t));
    laws.insert(0, ("wrong guard", all(2, decoy)));
    assert!(!run(&valid, &laws[..laws.len() - 2], 2048));
    assert!(run(&valid, &laws, 2048));
}

#[test]
fn conditional_equation_needs_the_entire_alias_chain() {
    let guard = binary(10, Bound(1), unary(15, unary(16, Bound(0))));
    let result = eq(Bound(1), unary(17, Bound(0)));
    let rule = all(2, T::imp(guard, result));
    let goal = eq(Bound(0), unary(17, Bound(3)));
    let laws = [("unrelated", T::Truth), ("conditional", rule)];
    let facts = [
        binary(10, Bound(0), Bound(1)),
        eq(Bound(1), unary(15, Bound(2))),
        eq(Bound(2), unary(16, Bound(3))),
    ];
    for shift in 0..facts.len() {
        let mut ctx = context(4);
        for n in 0..facts.len() {
            assert!(!check_using(
                &ctx,
                &laws,
                &goal,
                2048,
                projection::via_operands
            ));
            ctx = given(&ctx, facts[(shift + n) % facts.len()].clone());
        }
        assert!(check_using(
            &ctx,
            &laws,
            &goal,
            2048,
            projection::via_operands
        ));
    }
}

#[test]
fn nested_witnesses_check_the_pointwise_input_and_fold_beneath_binders() {
    let local = given(&context(1), unary(0, Global(30)));
    let guard = binary(10, Bound(0), Bound(1));
    let outputs = T::exists(
        Set,
        T::and(
            binary(11, Bound(0), Bound(1)),
            T::exists(
                Set,
                T::and(
                    binary(12, Bound(1), Bound(0)),
                    binary(13, Bound(0), unary(15, Bound(3))),
                ),
            ),
        ),
    );
    let law = all(
        1,
        T::eq_term(Prop, unary(0, Bound(0)), all(1, T::imp(guard, outputs))),
    );
    let goal = T::exists(
        Set,
        T::exists(
            Set,
            T::and(
                binary(11, Bound(1), Global(31)),
                T::and(
                    binary(12, Bound(1), Bound(0)),
                    binary(13, Bound(0), Bound(2)),
                ),
            ),
        ),
    );
    let laws = [("def", law)];
    let run =
        |ctx: &ProofContext<u32>| check_using(ctx, &laws, &goal, 2048, definitions::try_prove);
    let ctx = given(&local, eq(Bound(0), unary(15, Global(30))));
    assert!(!run(&ctx));
    assert!(!run(&given(&ctx, binary(10, Global(32), Global(30)))));
    let premise = binary(10, Global(31), Global(30));
    assert!(!run(&given(&local, premise.clone())));
    assert!(run(&given(&ctx, premise)));
}

#[test]
fn reassociation_must_transport_the_composite_guard_by_a_proved_equality() {
    let op = |x, y| binary(19, x, y);
    let p = |x| unary(0, x);
    let mut rule = eq(
        op(Bound(2), op(Bound(1), Bound(0))),
        op(op(Bound(2), Bound(1)), Bound(0)),
    );
    for i in 0..3 {
        rule = T::imp(p(Bound(i)), rule);
    }
    let reduce = all(
        1,
        T::imp(p(Bound(0)), eq(op(Bound(0), Global(30)), Bound(0))),
    );
    let laws = [("group", all(3, rule)), ("identity", reduce)];
    let operand = op(Global(41), Global(42));
    let goal = eq(
        op(operand.clone(), op(Global(43), Global(44))),
        op(op(operand.clone(), Global(43)), Global(44)),
    );
    let base = given(&given(&context(1), p(Global(43))), p(Global(44)));
    let alias = eq(Bound(0), operand);
    assert!(!check(&given(&base, alias.clone()), &laws, &goal, 2048));
    let typed = given(&base, p(Bound(0)));
    assert!(!check(&typed, &laws, &goal, 2048));
    assert!(check(&given(&typed, alias), &laws, &goal, 2048));
}

#[test]
fn empty_problem_premises_never_imports_from_reconstructor_under_forall_or_imp() {
    let ctx = context(0);
    let prem_term = all(1, T::imp(unary(0, Bound(0)), unary(1, Bound(0))));
    let goal_term = prem_term.clone();
    let prem_fact =
        felix_core::check_canonical_core(ctx.global_typing(), &prem_term).expect("prem");
    let prems = [crate::SolverPremise {
        name: "hidden_prem",
        fact: &prem_fact,
        source: crate::PremiseSource::Imported,
    }];
    let goal = ctx.scoped_term(&goal_term).expect("goal");
    let prob = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &[],
        task_mode: crate::SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut rec = ProofReconstructor::new(&ctx, &prems, 0, 2048);
    let mut budget = BudgetTracker::new(crate::SolverBudget::default());
    let mut work = 0usize;
    let res = try_prove(&prob, &mut budget, &mut rec, &mut work);
    assert!(
        res.is_none(),
        "try_prove with empty problem.premises must not import from rec.premises() under Forall/Imp"
    );
    assert!(
        rec.into_used_premises().is_empty(),
        "no premise may be imported when problem.premises is empty"
    );
}
