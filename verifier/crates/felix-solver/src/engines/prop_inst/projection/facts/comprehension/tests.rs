use super::*;
use crate::{PremiseSource, SolverBudget, SolverTaskMode};
use felix_core::{checked_foundation, GlobalTyping};
use felix_kernel::replay_derivation;
use Term::Global;

fn check(forward: bool, missing: usize, max_work: usize) -> bool {
    let arrow = CoreType::arrow;
    let types = GlobalTyping::from_lookup(move |id: &u32| match id {
        0 => Some(arrow(Set, arrow(Set, Set))),
        1 | 2 => Some(arrow(Set, Prop)),
        _ => Some(Set),
    });
    let mut ctx = ProofContext::root(checked_foundation().unwrap(), types);
    let app = Term::app;
    let member = |x, s| app(app(Intrinsic(Member), x), s);
    let pred = |i, x| app(Global(i), x);
    let both = |x: Term<u32>| Term::and(pred(1, x.clone()), pred(2, x));
    let base = Global(3);
    let v = Global(4);
    let name = Global(5);
    let call = app(app(Global(0), base.clone()), Global(6));
    let sep = app(
        app(Intrinsic(Sep), Bound(1)),
        Term::lam(Set, both(Bound(0))),
    );
    let op = Term::lam(Set, Term::lam(Set, sep));
    let mut given = vec![
        Term::eq_term(Set, name.clone(), call),
        Term::eq_term(arrow(Set, arrow(Set, Set)), Global(0), op),
    ];
    let goal = if forward {
        given.push(member(v.clone(), name.clone()));
        both(v)
    } else {
        given.extend([
            member(v.clone(), base),
            pred(1, v.clone()),
            pred(2, v.clone()),
        ]);
        member(v, name)
    };
    for (i, h) in given.iter().enumerate() {
        if i != missing {
            ctx = ctx.extend_hypothesis(ctx.scoped_term(h).unwrap());
        }
    }
    let rule = ctx.scoped_term(&law()).unwrap().close().unwrap();
    let imports = [SolverPremise {
        name: "law",
        fact: &rule,
        source: PremiseSource::Imported,
    }];
    let premises = if missing == 8 {
        &imports[..0]
    } else {
        &imports[..]
    };
    let goal = ctx.scoped_term(&goal).unwrap();
    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut budget = BudgetTracker::new(SolverBudget {
        max_work,
        ..Default::default()
    });
    let mut rec = ProofReconstructor::new(&ctx, premises, 0, 4096);
    let mut work = 0;
    let proof = try_prove(&problem, &mut budget, &mut rec, &mut work);
    assert!(rec.rejection().is_none());
    assert_eq!(work, max_work - budget.remaining_work());
    let used = rec.into_used_premises();
    let Some(pf) = proof else {
        assert!(used.is_empty());
        return false;
    };
    assert_eq!(used, vec![0]);
    let replay = replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        &[rule.clone()],
        ctx.types(),
        ctx.hypotheses(),
        pf.derivation(),
    )
    .unwrap();
    assert_eq!(goal.term(), replay.term());
    true
}
#[test]
fn membership_replays_in_both_directions() {
    for f in [true, false] {
        assert!(check(f, 99, 512));
    }
}
#[test]
fn no_implicit_separation_or_definitions() {
    for f in [true, false] {
        for i in [0, 1, 2, 8] {
            assert!(!check(f, i, 512));
        }
    }
}
#[test]
fn cannot_omit_conjunct_or_exceed_work() {
    for i in [3, 4] {
        assert!(!check(false, i, 512));
    }
    for f in [true, false] {
        assert!(!check(f, 99, 4));
    }
}
