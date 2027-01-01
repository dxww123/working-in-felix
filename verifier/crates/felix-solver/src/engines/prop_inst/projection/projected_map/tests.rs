use super::*;
use crate::{PremiseSource, SolverBudget, SolverTaskMode};
use felix_core::{checked_foundation, GlobalTyping};
use felix_kernel::replay_derivation;
use Term::{Bound, Global};

#[derive(Clone, Copy, PartialEq)]
enum Case {
    Complete,
    Reversed,
    NoDomain,
    NoSecond,
    NoField,
    Swapped,
}

fn check(case: Case, max_work: usize) -> bool {
    let arrow = CoreType::arrow;
    let types = GlobalTyping::from_lookup(move |i: &u32| match *i {
        0..=4 => Some(Set),
        5 | 6 | 8 | 9 => Some(arrow(Set, Set)),
        7 => Some(arrow(Set, arrow(Set, Set))),
        10 => Some(arrow(Set, arrow(arrow(Set, Set), Set))),
        _ => None,
    });
    let mut ctx = ProofContext::root(checked_foundation().unwrap(), types);
    let app = Term::app;
    let mk = |d| app(Global(5), d);
    let field = |t| app(Global(6), t);
    let apply = |f, x| app(app(Global(7), f), x);
    let first = |x| app(Global(8), x);
    let second = |x| app(Global(9), x);
    let graph = |d, f| app(app(Global(10), d), f);
    let pair = |x, y| app(app(Intrinsic(CoreIntrinsicTag::OrderedPair), x), y);
    let mem = |x, d| app(app(Intrinsic(CoreIntrinsicTag::Member), x), d);
    let eq = |x, y| Term::eq_term(Set, x, y);
    let all = |t| Term::forall(Set, t);
    let lam = |t| Term::lam(Set, t);
    let inner = |x, y| lam(pair(apply(x, Bound(0)), apply(y, Bound(0))));
    let nested = graph(Bound(1), inner(first(Bound(1)), second(Bound(1))));
    let record = all(eq(
        mk(Bound(0)),
        pair(Global(3), graph(Bound(0), lam(nested))),
    ));
    let project = all(all(eq(field(pair(Bound(1), Bound(0))), Bound(0))));
    let eval = all(Term::forall(
        arrow(Set, Set),
        all(Term::imp(
            mem(Bound(0), Bound(2)),
            eq(
                apply(graph(Bound(2), Bound(1)), Bound(0)),
                app(Bound(1), Bound(0)),
            ),
        )),
    ));
    let fst = all(all(eq(first(pair(Bound(1), Bound(0))), Bound(1))));
    let snd = all(all(eq(second(pair(Bound(1), Bound(0))), Bound(0))));
    let mut rules = vec![record, eval, fst];
    if case != Case::NoSecond {
        rules.push(snd);
    }
    if case != Case::NoField {
        rules.push(project);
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
    let arg = pair(Global(1), Global(2));
    let mut hyps = vec![eq(Global(4), mk(Global(0)))];
    if case != Case::NoDomain {
        hyps.push(mem(arg.clone(), Global(0)));
    }
    for h in hyps {
        ctx = ctx.extend_hypothesis(ctx.scoped_term(&h).unwrap());
    }
    let left = apply(field(Global(4)), arg);
    let body = if case == Case::Swapped {
        inner(Global(2), Global(1))
    } else {
        inner(Global(1), Global(2))
    };
    let right = graph(Global(0), body);
    let goal = if case == Case::Reversed {
        eq(right, left)
    } else {
        eq(left, right)
    };
    let goal = ctx.scoped_term(&goal).unwrap();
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
    let result = if relevant(&p) {
        attempt(&mut b, &mut r, &mut work, |b, r| derive(&p, b, r))
    } else {
        None
    };
    assert_eq!(work, max_work - b.remaining_work());
    if case == Case::NoField {
        assert_eq!(work, 0);
    }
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
fn projected_graph_replays_under_lambda() {
    assert!(check(Case::Complete, 896));
    assert!(check(Case::Reversed, 896));
}
#[test]
fn no_evaluation_without_graph_domain_or_projection() {
    assert!(!check(Case::NoDomain, 896));
    assert!(!check(Case::NoField, 896));
}
#[test]
fn pair_order_and_both_components_matter() {
    assert!(!check(Case::NoSecond, 896));
    assert!(!check(Case::Swapped, 896));
}
#[test]
fn short_attempt_discards_imports() {
    assert!(!check(Case::Complete, 8));
}
