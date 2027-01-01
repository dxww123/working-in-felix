use super::*;
use crate::{PremiseSource, SolverBudget, SolverTaskMode};
use felix_core::{checked_foundation, GlobalTyping};
use felix_kernel::replay_derivation;
use Term::{Global, Intrinsic};
#[derive(Clone, Copy, PartialEq)]
enum Case {
    Complete,
    Reversed,
    NoCover,
    NoMember,
    NoIff,
    NoRow,
}

fn check(case: Case, max_work: usize) -> bool {
    let types = GlobalTyping::from_lookup(move |i: &u32| match *i {
        0..=8 => Some(Set),
        9..=11 => Some(CoreType::arrow(Set, Set)),
        _ => None,
    });
    let mut ctx = ProofContext::root(checked_foundation().unwrap(), types);
    let app = Term::app;
    let mem = |x, d| app(app(Intrinsic(CoreIntrinsicTag::Member), x), Global(d));
    let eq = |x, y| Term::eq_term(Set, x, y);
    let zero = |x| eq(x, Global(5));
    let iff = |x, y| Term::eq_term(Prop, x, y);
    let and = Term::and;
    let or = Term::or;
    let all = |d, t| Term::forall(Set, Term::imp(mem(Bound(0), d), t));
    let f = |x| app(Global(9), x);
    let g = |x| app(Global(10), x);
    let shift = |x| app(Global(11), x);
    let a = Global(2);
    let b = Global(3);
    let d = Global(4);
    let x = shift(a.clone());
    let y = shift(b.clone());
    let big = all(
        0,
        or(
            or(eq(Bound(0), a.clone()), eq(Bound(0), x.clone())),
            or(eq(Bound(0), y.clone()), eq(Bound(0), d.clone())),
        ),
    );
    let small = all(1, or(eq(Bound(0), a.clone()), eq(Bound(0), b.clone())));
    let members = and(
        and(mem(a.clone(), 0), mem(x, 0)),
        and(mem(y, 0), mem(d.clone(), 0)),
    );
    let supplied = if case == Case::NoCover {
        and(big, members)
    } else {
        and(and(big, small), members)
    };
    let fact = ctx.scoped_term(&supplied).unwrap().close().unwrap();
    let premises = [SolverPremise {
        name: "cover",
        fact: &fact,
        source: PremiseSource::Imported,
    }];
    let mut hyps = vec![eq(f(a.clone()), Global(6)), eq(f(d), Global(8)), mem(a, 1)];
    if case != Case::NoMember {
        hyps.push(mem(b, 1));
    }
    if case != Case::NoIff {
        hyps.push(iff(zero(Global(6)), zero(Global(7))));
    }
    if case != Case::NoRow {
        hyps.push(all(1, eq(f(shift(Bound(0))), g(Bound(0)))));
    }
    for h in hyps {
        ctx = ctx.extend_hypothesis(ctx.scoped_term(&h).unwrap());
    }
    let left = all(0, zero(f(Bound(0))));
    let right = and(
        and(zero(Global(7)), all(1, zero(g(Bound(0))))),
        zero(Global(8)),
    );
    let goal = if case == Case::Reversed {
        iff(right, left)
    } else {
        iff(left, right)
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
    let result = try_prove(&p, &mut b, &mut r, &mut work);
    assert_eq!(work, max_work - b.remaining_work());
    if case == Case::NoCover {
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
fn shifted_rows_replay_in_both_directions() {
    assert!(check(Case::Complete, 768));
    assert!(check(Case::Reversed, 768));
}
#[test]
fn coverage_does_not_prove_membership() {
    assert!(!check(Case::NoMember, 768));
    assert!(!check(Case::NoCover, 768));
}
#[test]
fn all_row_equations_need_evidence() {
    assert!(!check(Case::NoIff, 768));
    assert!(!check(Case::NoRow, 768));
}
#[test]
fn unfinished_rows_discard_imports() {
    assert!(!check(Case::Complete, 56));
}
