use super::*;
use crate::{PremiseSource, SolverBudget, SolverTaskMode};
use felix_core::{checked_foundation, GlobalTyping};
use felix_kernel::replay_derivation;
use Term::Global;

#[derive(Copy, Clone, PartialEq)]
enum Case {
    Complete,
    Reversed,
    NoInclusion,
    NoInverse,
    NoGraph,
    NoClosure,
}

fn check(case: Case, max_work: usize) -> bool {
    let arrow = CoreType::arrow;
    let types = GlobalTyping::from_lookup(move |i: &u32| match *i {
        0..=4 => Some(Set),
        5..=7 | 11 => Some(arrow(Set, arrow(Set, Set))),
        8 | 9 => Some(arrow(Set, Set)),
        10 => Some(arrow(Set, Prop)),
        13 => Some(arrow(Set, arrow(Set, arrow(Set, Prop)))),
        14 | 15 => Some(arrow(Set, arrow(Set, Prop))),
        _ => None,
    });
    let mut ctx = ProofContext::root(checked_foundation().unwrap(), types);
    let app = Term::app;
    let unary = |i, t| app(Global(i), t);
    let binary = |i, x, y| app(unary(i, x), y);
    let mem = |x, y| app(app(Intrinsic(CoreIntrinsicTag::Member), x), y);
    let pair = |x, y| app(app(Intrinsic(CoreIntrinsicTag::OrderedPair), x), y);
    let pre = |x, y| binary(5, x, y);
    let eval = |x, y| binary(6, x, y);
    let comp = |x, y| binary(7, x, y);
    let identity = |x| unary(8, x);
    let dom = |x| unary(9, x);
    let fun = |x| unary(10, x);
    let hom = |x, y| binary(11, x, y);
    let typed = |f, x, y| app(binary(13, f, x), y);
    let subset = |x, y| binary(14, x, y);
    let open = |x, y| binary(15, x, y);
    let eq = |a, b| Term::eq_term(Set, a, b);
    let iff = |a, b| Term::eq_term(Prop, a, b);
    let all = |t| Term::forall(Set, t);
    let imp = Term::imp;
    let and = Term::and;
    let inclusion = |x, y| all(imp(mem(Bound(0), x), mem(Bound(0), y)));
    let ext = all(all(imp(
        inclusion(Bound(2), Bound(1)),
        imp(inclusion(Bound(1), Bound(2)), eq(Bound(1), Bound(0))),
    )));
    let definition = all(all(all(iff(
        mem(Bound(2), pre(Bound(1), Bound(0))),
        Term::exists(
            Set,
            and(
                mem(Bound(0), Bound(1)),
                mem(pair(Bound(3), Bound(0)), Bound(2)),
            ),
        ),
    ))));
    let graph = all(all(all(imp(
        fun(Bound(2)),
        iff(
            mem(pair(Bound(1), Bound(0)), Bound(2)),
            and(
                mem(Bound(1), dom(Bound(2))),
                eq(eval(Bound(2), Bound(1)), Bound(0)),
            ),
        ),
    ))));
    let mapping = all(all(all(imp(
        typed(Bound(2), Bound(1), Bound(0)),
        mem(Bound(2), hom(Bound(1), Bound(0))),
    ))));
    let closure = all(imp(
        mem(Bound(0), dom(Bound(3))),
        mem(eval(Bound(3), Bound(0)), Bound(1)),
    ));
    let total = if case == Case::NoClosure {
        fun(Bound(2))
    } else {
        and(fun(Bound(2)), closure)
    };
    let constraints = all(all(all(imp(
        mem(Bound(2), hom(Bound(1), Bound(0))),
        and(total, eq(Bound(1), dom(Bound(2)))),
    ))));
    let composition = all(all(all(imp(
        fun(Bound(2)),
        imp(
            fun(Bound(1)),
            imp(
                mem(Bound(0), dom(Bound(2))),
                eq(
                    eval(comp(Bound(1), Bound(2)), Bound(0)),
                    eval(Bound(1), eval(Bound(2), Bound(0))),
                ),
            ),
        ),
    ))));
    let id = all(all(imp(
        mem(Bound(1), Bound(0)),
        eq(eval(identity(Bound(0)), Bound(1)), Bound(1)),
    )));
    let sub = all(all(iff(
        subset(Bound(1), Bound(0)),
        inclusion(Bound(2), Bound(1)),
    )));
    let on = all(all(imp(
        open(Bound(1), Bound(0)),
        subset(Bound(1), Bound(0)),
    )));
    let mut laws = vec![
        ext,
        definition,
        mapping,
        constraints,
        composition,
        id,
        sub,
        on,
    ];
    if case != Case::NoGraph {
        laws.push(graph);
    }
    let closed: Vec<_> = laws
        .iter()
        .map(|t| ctx.scoped_term(t).unwrap().close().unwrap())
        .collect();
    let premises: Vec<_> = closed
        .iter()
        .map(|fact| SolverPremise {
            name: "law",
            fact,
            source: PremiseSource::Imported,
        })
        .collect();
    let mut hyps = vec![and(
        typed(Global(2), Global(1), Global(0)),
        typed(Global(3), Global(0), Global(1)),
    )];
    if case != Case::NoInverse {
        hyps.push(eq(comp(Global(3), Global(2)), identity(Global(1))));
    }
    if case != Case::NoInclusion {
        hyps.push(open(Global(4), Global(1)));
    }
    for h in hyps {
        ctx = ctx.extend_hypothesis(ctx.scoped_term(&h).unwrap());
    }
    let nested = pre(Global(2), pre(Global(3), Global(4)));
    let goal = if case == Case::Reversed {
        eq(Global(4), nested)
    } else {
        eq(nested, Global(4))
    };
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
fn double_preimage_replays_both_orientations() {
    assert!(check(Case::Complete, 896));
    assert!(check(Case::Reversed, 896));
}
#[test]
fn no_cancellation_without_graph_and_inverse() {
    assert!(!check(Case::NoGraph, 896));
    assert!(!check(Case::NoInverse, 896));
}
#[test]
fn no_inverse_outside_the_domain() {
    assert!(!check(Case::NoInclusion, 896));
    assert!(!check(Case::NoClosure, 896));
}
#[test]
fn short_preimage_budget_leaves_no_imports() {
    assert!(!check(Case::Complete, 24));
}
