use super::*;
use crate::{PremiseSource, SolverBudget, SolverTaskMode};
use felix_core::{checked_foundation, GlobalTyping};
use felix_kernel::replay_derivation;
use Term::{Global, Intrinsic};

#[derive(Copy, Clone, PartialEq)]
enum Case {
    Complete,
    NoSourceType,
    NoArgumentType,
    NoConstantLaw,
    WrongPoint,
}

fn check(case: Case, max_work: usize) -> bool {
    let arrow = CoreType::arrow;
    let types = GlobalTyping::from_lookup(move |i: &u32| match *i {
        0..=10 => Some(Set),
        11..=15 => Some(arrow(Set, Set)),
        16 => Some(arrow(Set, CoreType::Prop)),
        17..=20 => Some(arrow(Set, arrow(Set, Set))),
        _ => None,
    });
    let close = ProofContext::root(checked_foundation().unwrap(), types);
    let mut ctx = close.extend_binder(Set);
    let app = Term::app;
    let unary = |i, t| app(Global(i), t);
    let binary = |i, x, y| app(unary(i, x), y);
    let mem = |x, y| app(app(Intrinsic(CoreIntrinsicTag::Member), x), y);
    let hom = |x, y| binary(17, x, y);
    let eval = |x, y| binary(18, x, y);
    let compose = |g, f| binary(19, g, f);
    let pair = |x, y| binary(20, x, y);
    let domain = |f| unary(14, f);
    let ok = |x| unary(16, x);
    let eq = |a, b| Term::eq_term(Set, a, b);
    let all = |t| Term::forall(Set, t);
    let imp = Term::imp;
    let and = Term::and;

    // The only type evidence for f is membership in a structure's
    // carrier. Its projection must be related to an actual function type.
    let fields = all(all(imp(
        eq(Bound(0), unary(11, Bound(1))),
        and(eq(unary(12, Bound(0)), unary(13, Bound(1))), ok(Bound(1))),
    )));
    let source = all(all(Term::eq_term(
        CoreType::Prop,
        mem(Bound(0), unary(13, Bound(1))),
        and(mem(Bound(0), hom(Bound(1), Global(6))), ok(Bound(1))),
    )));
    let typed = all(all(all(imp(
        mem(Bound(2), hom(Bound(1), Bound(0))),
        and(ok(Bound(2)), eq(domain(Bound(2)), Bound(1))),
    ))));
    let apply = all(all(all(imp(
        ok(Bound(2)),
        imp(
            ok(Bound(1)),
            imp(
                mem(Bound(0), domain(Bound(2))),
                eq(
                    eval(compose(Bound(1), Bound(2)), Bound(0)),
                    eval(Bound(1), eval(Bound(2), Bound(0))),
                ),
            ),
        ),
    ))));
    let first = all(imp(
        mem(Bound(0), Global(6)),
        eq(eval(Global(3), Bound(0)), unary(15, Bound(0))),
    ));
    let second = all(imp(
        mem(Bound(0), Global(7)),
        eq(eval(Global(4), Bound(0)), pair(Bound(0), Global(9))),
    ));
    let mut rules = vec![
        fields,
        typed,
        apply,
        first,
        second,
        mem(Global(3), hom(Global(6), Global(7))),
        mem(Global(4), hom(Global(7), Global(6))),
    ];
    if case != Case::NoSourceType {
        rules.push(source);
    }
    if case != Case::NoConstantLaw {
        rules.push(eq(Global(9), Global(10)));
    }

    let closed: Vec<_> = rules
        .iter()
        .map(|t| close.scoped_term(t).unwrap().close().unwrap())
        .collect();
    let premises: Vec<_> = closed
        .iter()
        .map(|fact| SolverPremise {
            name: "law",
            fact,
            source: PremiseSource::Imported,
        })
        .collect();
    let mut hyps = vec![
        eq(Global(0), unary(11, Global(1))),
        mem(Global(2), unary(12, Global(0))),
        eq(Bound(0), compose(Global(3), Global(2))),
        mem(Bound(0), hom(Global(1), Global(7))),
        mem(Global(5), Global(1)),
        eq(Global(8), unary(15, eval(Global(2), Global(5)))),
        mem(eval(Global(2), Global(5)), Global(6)),
    ];
    if case != Case::NoArgumentType {
        hyps.push(mem(Global(8), Global(7)));
    }
    for h in hyps {
        ctx = ctx.extend_hypothesis(ctx.scoped_term(&h).unwrap());
    }
    let point = if case == Case::WrongPoint {
        Global(6)
    } else {
        Global(5)
    };
    let goal = and(
        eq(eval(Bound(0), Global(5)), Global(8)),
        eq(
            eval(compose(Global(4), Bound(0)), point),
            pair(Global(8), Global(10)),
        ),
    );
    let goal = ctx.scoped_term(&goal).unwrap();
    let p = SolverProblem {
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
    let pf = if relevant(&p) {
        attempt(&mut budget, &mut rec, &mut work, |b, r| derive(&p, b, r))
    } else {
        None
    };
    assert_eq!(work, max_work - budget.remaining_work());
    assert!(work <= max_work / 2);
    assert!(rec.rejection().is_none());
    let used = rec.into_used_premises();
    let Some(pf) = pf else {
        assert!(used.is_empty());
        return false;
    };
    let imports: Vec<_> = used.iter().map(|&i| premises[i].fact.clone()).collect();
    let result = replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        &imports,
        ctx.types(),
        ctx.hypotheses(),
        pf.derivation(),
    )
    .unwrap();
    assert_eq!(result.term(), goal.term());
    true
}

#[test]
fn typed_composition_reuses_proved_inner_value() {
    assert!(check(Case::Complete, 512));
}
#[test]
fn all_map_inputs_require_proof() {
    assert!(!check(Case::NoSourceType, 512));
    assert!(!check(Case::NoArgumentType, 512));
}
#[test]
fn no_identification_of_different_endpoints() {
    assert!(!check(Case::NoConstantLaw, 512));
    assert!(!check(Case::WrongPoint, 512));
}
#[test]
fn bounded_composition_falls_back_cleanly() {
    assert!(!check(Case::Complete, 48));
}
