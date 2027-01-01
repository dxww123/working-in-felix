use super::*;
use crate::{PremiseSource, SolverBudget, SolverTaskMode};
use felix_core::{checked_foundation, GlobalTyping};
use felix_kernel::replay_derivation;
use CoreType::{Prop, Set};
use Term::{Bound, Global};

enum Case {
    Complete,
    MissingUnitCondition,
    MissingDomain,
    NamedGuard,
    DifferentGuard,
    Capturing,
}

// R(f,v) and h(x)=k*f(x) imply R(h,k*v) on a certified domain.
// k=1 occurs only under the pointwise binder. The desired R(h,v)
// additionally needs a proof that 1*v=v and a domain characterization.
fn check(case: Case, max_work: usize) -> bool {
    let arrow = CoreType::arrow;
    let types = GlobalTyping::from_lookup(move |i: &u32| match *i {
        0..=5 => Some(Set),
        6 | 7 | 11 | 13 => Some(arrow(Set, arrow(Set, Prop))),
        10 | 14 => Some(arrow(Set, Prop)),
        8 | 9 => Some(arrow(Set, arrow(Set, Set))),
        12 => Some(arrow(Set, Set)),
        _ => None,
    });
    let mut ctx = ProofContext::root(checked_foundation().unwrap(), types);
    let unary = |i, t| Term::app(Global(i), t);
    let binary = |i, a, b| Term::app(unary(i, a), b);
    let all = |p| Term::forall(Set, p);
    let eq = |a, b| Term::eq_term(Set, a, b);
    let pointwise = |h, k, f, domain| {
        all(Term::imp(
            binary(7, domain, Bound(0)),
            eq(binary(8, h, Bound(0)), binary(9, k, binary(8, f, Bound(0)))),
        ))
    };
    let output = binary(6, Bound(0), binary(9, Bound(1), Bound(2)));
    let guards = [
        binary(6, Bound(3), Bound(2)),
        unary(10, Bound(1)),
        binary(11, Bound(0), unary(12, Bound(0))),
        binary(13, Global(4), unary(12, Bound(0))),
        pointwise(Bound(1), Bound(2), Bound(4), Global(4)),
    ];
    let rule = guards
        .into_iter()
        .rev()
        .fold(output, |tail, g| Term::imp(g, tail));
    let rule = all(all(all(all(rule))));
    let domain = all(all(Term::eq_term(
        Prop,
        binary(11, Bound(0), Bound(1)),
        Term::and(unary(14, Bound(0)), eq(Bound(1), unary(12, Bound(0)))),
    )));
    let subset = all(binary(13, Bound(0), Global(5)));
    let unit = all(Term::imp(
        unary(10, Bound(0)),
        eq(binary(9, Global(2), Bound(0)), Bound(0)),
    ));
    let closed =
        [rule, domain, subset, unit].map(|term| ctx.scoped_term(&term).unwrap().close().unwrap());
    let premises = closed.each_ref().map(|fact| SolverPremise {
        name: "contract",
        fact,
        source: PremiseSource::Imported,
    });
    let coefficient = if matches!(case, Case::Capturing) {
        Bound(0)
    } else {
        Global(2)
    };
    let named = matches!(case, Case::NamedGuard | Case::DifferentGuard);
    let mut given = vec![
        binary(6, Global(0), Global(3)),
        unary(10, Global(2)),
        pointwise(
            Global(1),
            coefficient,
            Global(0),
            Global(if named { 5 } else { 4 }),
        ),
    ];
    if matches!(case, Case::NamedGuard) {
        given.push(eq(Global(5), Global(4)));
    }
    if !matches!(case, Case::MissingUnitCondition) {
        given.push(unary(10, Global(3)));
    }
    if !matches!(case, Case::MissingDomain) {
        given.push(binary(11, Global(1), Global(5)));
    }
    for h in given {
        ctx = ctx.extend_hypothesis(ctx.scoped_term(&h).unwrap());
    }
    let goal = ctx.scoped_term(&binary(6, Global(1), Global(3))).unwrap();
    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &premises,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut budget = BudgetTracker::new(SolverBudget {
        max_work,
        ..Default::default()
    });
    let mut rec = ProofReconstructor::new(&ctx, &premises, 0, 4096);
    let mut work = 0;
    let pf = attempt(&mut budget, &mut rec, &mut work, |b, r| {
        super::super::derive(&problem, b, r)
    });
    assert!(work > 0 && work <= max_work / 2);
    assert_eq!(work, max_work - budget.remaining_work());
    assert!(rec.rejection().is_none());
    let used = rec.into_used_premises();
    let Some(proof) = pf else {
        assert!(used.is_empty());
        return false;
    };
    assert_eq!(used.len(), 4);
    let imports: Vec<_> = used.iter().map(|&i| premises[i].fact.clone()).collect();
    let result = replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        &imports,
        ctx.types(),
        ctx.hypotheses(),
        proof.derivation(),
    )
    .unwrap();
    assert_eq!(result.term(), goal.term());
    true
}

#[test]
fn quantified_guard_and_output_transport_replay() {
    assert!(check(Case::Complete, 512))
}
#[test]
fn missing_side_conditions_leave_no_imports() {
    assert!(!check(Case::MissingUnitCondition, 512));
    assert!(!check(Case::MissingDomain, 512));
}
#[test]
fn a_different_pointwise_guard_requires_transport() {
    assert!(check(Case::NamedGuard, 512));
    assert!(!check(Case::DifferentGuard, 512));
}
#[test]
fn pointwise_binder_is_rigid() {
    assert!(!check(Case::Capturing, 512))
}
#[test]
fn exhausted_match_preserves_fallback() {
    assert!(!check(Case::Complete, 6))
}
