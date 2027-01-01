use super::*;
use crate::{PremiseSource, SolverBudget, SolverTaskMode};
use felix_core::{checked_foundation, GlobalTyping};
use felix_kernel::replay_derivation;
use Term::{Bound, Global, Intrinsic};

#[derive(Copy, Clone, PartialEq)]
enum Case {
    Complete,
    MissingDomain,
    MissingClosure,
    MissingLaw,
    MissingScalar,
    WrongPoint,
}

// No associativity or closure is built into the operation. Each use
// requires the supplied law and membership of its arguments.
fn check(case: Case, max_work: usize) -> bool {
    let arrow = CoreType::arrow;
    let types = GlobalTyping::from_lookup(move |i: &u32| match *i {
        0..=7 | 14 => Some(Set),
        8 => Some(arrow(Set, arrow(Set, Set))),
        9 => Some(arrow(Set, arrow(Set, arrow(Set, Set)))),
        10..=12 | 15 => Some(arrow(Set, Set)),
        13 => Some(arrow(Set, CoreType::Prop)),
        _ => None,
    });
    let mut ctx = ProofContext::root(checked_foundation().unwrap(), types);
    let app = Term::app;
    let apply = |i, x| app(Global(i), x);
    let eval = |f, t| app(apply(8, f), t);
    let op = |a, f, g| app(app(apply(9, a), f), g);
    let mem = |f, a| app(app(Intrinsic(CoreIntrinsicTag::Member), f), a);
    let carrier = |a| apply(10, a);
    let named = |a| apply(11, a);
    let points = |x| apply(12, x);
    let ok = |x| apply(13, x);
    let all = |a| Term::forall(Set, a);
    let eq = |a, b| Term::eq_term(Set, a, b);
    let imp = Term::imp;
    let and = Term::and;
    let pointwise = |a, f: Term<u32>, g: Term<u32>, t: Term<u32>| {
        eq(
            eval(op(a, f.clone(), g.clone()), t.clone()),
            op(Global(14), eval(f, t.clone()), eval(g, t)),
        )
    };
    let rule = all(all(all(imp(
        and(
            and(
                mem(Bound(2), carrier(Bound(3))),
                mem(Bound(1), carrier(Bound(3))),
            ),
            mem(Bound(0), points(Bound(4))),
        ),
        and(
            ok(Bound(4)),
            pointwise(Bound(3), Bound(2), Bound(1), Bound(0)),
        ),
    ))));
    let fields = all(all(imp(
        ok(Bound(1)),
        imp(
            eq(Bound(0), apply(15, Bound(1))),
            and(eq(carrier(Bound(0)), named(Bound(1))), rule),
        ),
    )));
    let scalar = |x| mem(x, carrier(Global(14)));
    let law = all(imp(
        scalar(Bound(0)),
        all(imp(
            scalar(Bound(0)),
            all(imp(
                scalar(Bound(0)),
                eq(
                    op(Global(14), Bound(2), op(Global(14), Bound(1), Bound(0))),
                    op(Global(14), op(Global(14), Bound(2), Bound(1)), Bound(0)),
                ),
            )),
        )),
    ));
    let mut laws = vec![fields];
    if case != Case::MissingLaw {
        laws.push(law);
    }
    let closed: Vec<_> = laws
        .iter()
        .map(|t| ctx.scoped_term(t).unwrap().close().unwrap())
        .collect();
    let premises: Vec<_> = closed
        .iter()
        .map(|fact| SolverPremise {
            name: "rule",
            fact,
            source: PremiseSource::Imported,
        })
        .collect();
    let domain = |x| mem(x, Global(3));
    let closure = all(imp(
        domain(Bound(0)),
        all(imp(
            domain(Bound(0)),
            and(ok(Global(0)), domain(op(Global(1), Bound(1), Bound(0)))),
        )),
    ));
    let mut facts = vec![
        ok(Global(0)),
        eq(Global(1), apply(15, Global(0))),
        mem(Global(4), points(Global(0))),
        and(domain(Global(5)), and(domain(Global(6)), domain(Global(7)))),
        and(
            pointwise(Global(1), Global(5), Global(6), Global(4)),
            pointwise(Global(1), Global(6), Global(7), Global(4)),
        ),
        scalar(eval(Global(5), Global(4))),
        scalar(eval(Global(6), Global(4))),
    ];
    if case != Case::MissingDomain {
        facts.push(eq(Global(3), named(Global(0))));
    }
    if case != Case::MissingClosure {
        facts.push(closure);
    }
    if case != Case::MissingScalar {
        facts.push(scalar(eval(Global(7), Global(4))));
    }
    for h in facts {
        ctx = ctx.extend_hypothesis(ctx.scoped_term(&h).unwrap());
    }
    let combine = |f, g| op(Global(1), f, g);
    let point = if case == Case::WrongPoint {
        Global(5)
    } else {
        Global(4)
    };
    let goal = eq(
        eval(combine(Global(5), combine(Global(6), Global(7))), Global(4)),
        eval(combine(combine(Global(5), Global(6)), Global(7)), point),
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
fn same_point_uses_both_domain_and_evaluation_projections() {
    assert!(check(Case::Complete, 512));
}
#[test]
fn a_missing_operand_guard_blocks_evaluation() {
    assert!(!check(Case::MissingDomain, 512));
    assert!(!check(Case::MissingClosure, 512));
}
#[test]
fn no_implicit_scalar_law_or_point_change() {
    assert!(!check(Case::MissingLaw, 512));
    assert!(!check(Case::MissingScalar, 512));
    assert!(!check(Case::WrongPoint, 512));
}
#[test]
fn a_short_budget_leaves_no_imports() {
    assert!(!check(Case::Complete, 48));
}
