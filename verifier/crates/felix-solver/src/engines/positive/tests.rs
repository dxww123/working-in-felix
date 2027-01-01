use super::*;
use crate::{PremiseSource, SolverBudget, SolverPremise, SolverTaskMode};
use felix_core::{check_canonical_core, checked_foundation, GlobalTyping};
use felix_kernel::replay_derivation;

#[test]
fn uniqueness_requires_all_facts_for_the_same_parameter() {
    use CoreType::{Prop, Set};
    use Term::{Bound, Global};
    let typing = GlobalTyping::from_lookup(|id: &u32| match id {
        0 => Some(CoreType::arrow(Set, Prop)),
        1 => Some(CoreType::arrow(Set, CoreType::arrow(Set, Prop))),
        _ => Some(Set),
    });
    let ctx = Context::root(checked_foundation().unwrap(), typing);
    let guarded = |x| Term::app(Global(0), x);
    let relates = |x, y| Term::app(Term::app(Global(1), x), y);
    let law = Term::imp(
        guarded(Bound(2)),
        Term::imp(
            Term::And(
                relates(Bound(2), Bound(1)).into(),
                relates(Bound(2), Bound(0)).into(),
            ),
            Term::Eq(Set, Bound(1).into(), Bound(0).into()),
        ),
    );
    let law = (0..3).fold(law, |t, _| Term::forall(Set, t));
    let rule = check_canonical_core(ctx.global_typing(), &law).unwrap();
    let premises = [SolverPremise {
        name: "uniqueness",
        fact: &rule,
        source: PremiseSource::Imported,
    }];
    let run = |predicate, second, cap| {
        let first = relates(Global(2), Global(3));
        let next = relates(Global(second), Global(4));
        let pair = Term::And(first.into(), next.into());
        let lhs = Term::And(guarded(Global(predicate)).into(), pair.into());
        let conclusion = Term::Eq(Set, Global(3).into(), Global(4).into());
        let rhs = Term::And(lhs.clone().into(), conclusion.into());
        let goal = ctx
            .scoped_term(&Term::Eq(Prop, lhs.into(), rhs.into()))
            .unwrap();
        let problem = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &premises,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let mut rec = ProofReconstructor::new(&ctx, &premises, 0, 256);
        let mut budget = BudgetTracker::new(SolverBudget {
            max_work: cap,
            ..SolverBudget::default()
        });
        let EngineResult::Proved {
            proof, work_used, ..
        } = super::run(&problem, &mut budget, &mut rec)
        else {
            return false;
        };
        assert_eq!(work_used, cap - budget.remaining_work());
        assert_eq!(rec.into_used_premises(), vec![0]);
        let replayed = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            std::slice::from_ref(&rule),
            ctx.types(),
            ctx.hypotheses(),
            proof.derivation(),
        )
        .unwrap();
        assert_eq!(replayed.term(), goal.term());
        true
    };
    assert!(run(2, 2, 1024));
    assert!(!run(5, 2, 1024));
    assert!(!run(2, 5, 1024));
    assert!(!run(2, 2, 1));
}
