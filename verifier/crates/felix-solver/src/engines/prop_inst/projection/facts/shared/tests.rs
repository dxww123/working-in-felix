use super::*;
use crate::{PremiseSource, SolverBudget, SolverTaskMode};
use felix_core::{checked_foundation, GlobalTyping};
use felix_kernel::replay_derivation;
use Term::{Bound, Global};

fn check(missing: usize, limit: usize) -> bool {
    let arrow = CoreType::arrow;
    let types = GlobalTyping::from_lookup(move |id: &u32| match id {
        0 => Some(arrow(Set, arrow(Set, Prop))),
        1 | 2 | 3 | 4 => Some(arrow(Set, Prop)),
        5 => Some(arrow(Set, Set)),
        _ => Some(Set),
    });
    let mut ctx = ProofContext::root(checked_foundation().unwrap(), types);
    let app = Term::app;
    let at = |i, x| app(Global(i), x);
    let rel = |x, y| app(at(0, x), y);
    let all = |b| Term::forall(Set, b);
    let prop = |x| all(at(3, x));
    let eq = |x| Term::eq_term(Set, x, Global(9));
    let def = all(all(Term::eq_term(
        Prop,
        rel(Bound(1), Bound(0)),
        Term::and(
            Term::and(at(1, Bound(1)), at(2, Bound(0))),
            Term::and(eq(Bound(0)), prop(Bound(1))),
        ),
    )));
    let bundle = all(Term::imp(
        at(4, Bound(0)),
        Term::and(at(2, Bound(0)), at(3, Bound(0))),
    ));
    let x = at(5, Global(7));
    let y = Global(8);
    let contract = all(Term::imp(
        at(4, Bound(0)),
        Term::and(rel(at(5, Bound(0)), Global(6)), at(3, Bound(0))),
    ));
    let given = [
        contract,
        at(4, Global(7)),
        at(4, y.clone()),
        eq(y.clone()),
        prop(y.clone()),
    ];
    for (i, h) in given.iter().enumerate() {
        if i != missing {
            ctx = ctx.extend_hypothesis(ctx.scoped_term(h).unwrap());
        }
    }
    let facts = [def, bundle].map(|t| ctx.scoped_term(&t).unwrap().close().unwrap());
    let premises: Vec<_> = facts
        .iter()
        .enumerate()
        .filter(|(i, _)| i + 5 != missing)
        .map(|(_, fact)| SolverPremise {
            name: "law",
            fact,
            source: PremiseSource::Imported,
        })
        .collect();
    let goal = ctx.scoped_term(&rel(x, y)).unwrap();
    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &premises,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut budget = BudgetTracker::new(SolverBudget {
        max_work: limit,
        ..Default::default()
    });
    let mut rec = ProofReconstructor::new(&ctx, &premises, 0, 4096);
    let mut work = 0;
    let proof = try_prove(&problem, &mut budget, &mut rec, &mut work);
    assert!(rec.rejection().is_none());
    assert_eq!(work, limit - budget.remaining_work());
    let used = rec.into_used_premises();
    let Some(pf) = proof else {
        assert!(used.is_empty());
        return false;
    };
    let inputs = used
        .iter()
        .map(|&i| premises[i].fact.clone())
        .collect::<Vec<_>>();
    let replay = replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        &inputs,
        ctx.types(),
        ctx.hypotheses(),
        pf.derivation(),
    )
    .unwrap();
    assert_eq!(goal.term(), replay.term());
    true
}
#[test]
fn shared_and_new_fields_are_certified() {
    assert!(check(99, 512));
}
#[test]
fn no_transport_without_guards_or_target_contract() {
    for i in 0..7 {
        assert!(!check(i, 512), "missing {i}");
    }
    assert!(!check(99, 4));
}
