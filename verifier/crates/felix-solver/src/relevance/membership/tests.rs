use super::*;
use crate::{SolverBudget, SolverPremise, SolverTaskMode};
use felix_core::{checked_foundation, CoreType, FoundationAxiomTag, GlobalTyping};
use felix_kernel::replay_derivation;

type T = Term<u32>;

fn member(x: T, set: T) -> T {
    T::app(T::app(Intrinsic(Tag::Member), x), set)
}

#[test]
fn projected_context_closes_with_the_original_binders_and_slots() {
    let gt = GlobalTyping::from_lookup(|id| {
        Some(match id {
            1 => CoreType::arrow(Set, Set),
            2 => CoreType::arrow(Set, CoreType::arrow(Set, Prop)),
            _ => Set,
        })
    });
    let root = ProofContext::root(checked_foundation().unwrap(), gt);
    let property = |x, d| T::app(T::app(Global(2), x), d);
    let family = |d| T::app(Global(1), d);
    let rule = T::forall(
        Set,
        T::forall(
            Set,
            T::eq_term(
                Prop,
                member(Bound(0), family(Bound(1))),
                property(Bound(0), Bound(1)),
            ),
        ),
    );
    let rule = root.scoped_term(&rule).unwrap().close().unwrap();
    let tag = FoundationAxiomTag::EmptyCharacteristic;
    let unused = root.foundation().axiom_frozen(tag).eliminate_void::<u32>();
    let prefix = root.scoped_term(&Truth).unwrap().close().unwrap();
    let premises = [
        SolverPremise {
            source: PremiseSource::Foundation(tag),
            name: "irrelevant",
            fact: &unused,
        },
        SolverPremise {
            source: PremiseSource::Imported,
            name: "unspecified",
            fact: &rule,
        },
    ];
    let run = |subject| {
        let mut ctx = root
            .extend_binder(Set)
            .extend_binder(Set)
            .extend_binder(Set);
        let lam = T::Lam(Set, Bound(0).into());
        let higher = T::eq_term(CoreType::arrow(Set, Set), lam.clone(), lam);
        let source = T::forall(
            Set,
            T::eq_term(
                Prop,
                member(Bound(0), Bound(subject)),
                property(Bound(0), Bound(2)),
            ),
        );
        for t in [higher, source, member(Bound(2), Global(77)), Truth] {
            ctx = ctx.extend_hypothesis(ctx.scoped_term(&t).unwrap());
        }
        let goal = ctx
            .scoped_term(&T::forall(
                Set,
                T::eq_term(
                    Prop,
                    member(Bound(0), family(Bound(2))),
                    member(Bound(0), Bound(1)),
                ),
            ))
            .unwrap();
        let problem = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &premises,
            import_base: 1,
            task_mode: SolverTaskMode::Theorem,
        };
        let mut budget = BudgetTracker::new_tier2(SolverBudget::default());
        let start = budget.remaining_work();
        let mut totals = SolveStats::default();
        let result = attempt(&problem, true, &mut budget, 1024, &mut totals);
        assert_eq!(totals.work_used, start - budget.remaining_work());
        assert!(totals.work_used > 0);
        let Some(solution) = result else {
            return false;
        };
        assert_eq!(solution.used_premises, vec![1]);
        let actual = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &[prefix.clone(), rule.clone()],
            ctx.types(),
            ctx.hypotheses(),
            solution.proof.derivation(),
        )
        .unwrap();
        assert_eq!(actual, goal);
        true
    };
    assert!(run(1));
    assert!(!run(3));
}
