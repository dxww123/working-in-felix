use super::*;
use crate::{PremiseSource, SolverBudget, SolverTaskMode};
use felix_core::{checked_foundation, GlobalTyping};
use felix_kernel::replay_derivation;
use Term::{Global, Intrinsic};

#[derive(Clone, Copy, PartialEq)]
enum Case {
    Complete,
    NoInclusion,
    WrongBase,
    NoMember,
    NoApply,
}

fn check(case: Case, max_work: usize) -> bool {
    let arrow = CoreType::arrow;
    let types = GlobalTyping::from_lookup(move |i: &u32| match *i {
        0..=8 => Some(Set),
        9 | 10 => Some(arrow(Set, arrow(Set, Set))),
        11 => Some(arrow(Set, arrow(Set, arrow(arrow(Set, Set), Set)))),
        12 => Some(arrow(Set, arrow(Set, CoreType::Prop))),
        13 => Some(arrow(Set, Set)),
        _ => None,
    });
    let mut ctx = ProofContext::root(checked_foundation().unwrap(), types);
    let app = Term::app;
    let mem = |x, d| app(app(Intrinsic(CoreIntrinsicTag::Member), x), d);
    let pair = |x, y| app(app(Intrinsic(CoreIntrinsicTag::OrderedPair), x), y);
    let eval = |f, x| app(app(Global(9), f), x);
    let fun = |d, c| app(app(Global(10), d), c);
    let graph = |d, c, f| app(app(app(Global(11), d), c), f);
    let subset = |d, c| app(app(Global(12), d), c);
    let scale = |m, x, y| eval(app(Global(13), m), pair(x, y));
    let eq = |a, b| Term::eq_term(Set, a, b);
    let all = |t| Term::forall(Set, t);
    let fam = |t| Term::forall(arrow(Set, Set), t);
    let imp = Term::imp;
    let and = Term::and;
    let closed = all(imp(
        mem(Bound(0), Bound(3)),
        mem(app(Bound(1), Bound(0)), Bound(2)),
    ));
    let typing = all(all(fam(imp(
        closed,
        mem(graph(Bound(2), Bound(1), Bound(0)), fun(Bound(2), Bound(1))),
    ))));
    let eval_type = all(all(all(all(imp(
        mem(Bound(3), fun(Bound(2), Bound(1))),
        imp(
            mem(Bound(0), Bound(2)),
            mem(eval(Bound(3), Bound(0)), Bound(1)),
        ),
    )))));
    let inc = all(all(Term::eq_term(
        Prop,
        subset(Bound(1), Bound(0)),
        all(imp(mem(Bound(0), Bound(2)), mem(Bound(0), Bound(1)))),
    )));
    let typed = all(all(imp(
        mem(Bound(1), Global(2)),
        imp(
            mem(Bound(0), Global(3)),
            mem(scale(Global(3), Bound(1), Bound(0)), Global(3)),
        ),
    )));
    let mut rules = vec![typing, typed, inc];
    if case != Case::NoApply {
        rules.push(eval_type);
    }
    let checked: Vec<_> = rules
        .iter()
        .map(|t| ctx.scoped_term(t).unwrap().close().unwrap())
        .collect();
    let premises: Vec<_> = checked
        .iter()
        .map(|fact| SolverPremise {
            name: "law",
            fact,
            source: PremiseSource::Imported,
        })
        .collect();
    let module_fun = fun(Global(0), Global(3));
    let def = |i, x, y| {
        eq(
            Global(i),
            graph(Global(0), Global(3), Term::lam(Set, scale(Global(3), x, y))),
        )
    };
    let mut hyps = vec![
        def(4, Global(8), eval(Global(6), Bound(0))),
        def(5, eval(Global(7), Bound(0)), eval(Global(6), Global(8))),
        mem(Global(6), module_fun.clone()),
        mem(Global(7), fun(Global(0), Global(2))),
        subset(Global(1), Global(2)),
    ];
    if case != Case::NoInclusion {
        hyps.push(subset(Global(0), Global(1)));
    }
    if case != Case::NoMember {
        hyps.push(mem(
            Global(8),
            if case == Case::WrongBase {
                Global(2)
            } else {
                Global(0)
            },
        ));
    }
    for h in hyps {
        ctx = ctx.extend_hypothesis(ctx.scoped_term(&h).unwrap());
    }
    let goal = ctx
        .scoped_term(&and(
            mem(Global(4), module_fun.clone()),
            mem(Global(5), module_fun),
        ))
        .unwrap();
    let p = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &premises,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut b = BudgetTracker::new(SolverBudget {
        max_work,
        ..Default::default()
    });
    let mut r = ProofReconstructor::new(&ctx, &premises, 0, 4096);
    let mut work = 0;
    assert!(super::super::relevant(&p));
    let result = attempt(&mut b, &mut r, &mut work, |b, r| {
        super::super::derive(&p, b, r)
    });
    assert_eq!(work, max_work - b.remaining_work());
    assert!(r.rejection().is_none());
    let used = r.into_used_premises();
    let Some(pf) = result else {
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
fn graph_closure_through_two_inclusions_replays() {
    assert!(check(Case::Complete, 512));
}
#[test]
fn both_inclusions_and_applied_function_are_needed() {
    assert!(!check(Case::NoInclusion, 512));
    assert!(!check(Case::NoApply, 512));
}
#[test]
fn non_member_and_wrong_domain_are_rejected() {
    assert!(!check(Case::NoMember, 512));
    assert!(!check(Case::WrongBase, 512));
}
#[test]
fn tiny_slice_discards_imports() {
    assert!(!check(Case::Complete, 18));
}
