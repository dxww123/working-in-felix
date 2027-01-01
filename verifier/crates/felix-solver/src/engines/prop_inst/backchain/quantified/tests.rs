use super::*;
use crate::{PremiseSource, SolverBudget, SolverPremise, SolverTaskMode};
use felix_core::{
    checked_foundation,
    CoreType::{Prop, Set},
    GlobalTyping,
};
use felix_kernel::replay_derivation;

#[test]
fn quantified_guards_repack_conjunctions_without_swapping_witnesses() {
    type T = CanonicalTerm<u32>;
    use CanonicalTerm::{Bound, Global};
    let typing = GlobalTyping::from_lookup(|id| {
        Some(match *id {
            1..=3 => CoreType::arrow(Set, CoreType::arrow(Set, Prop)),
            4 | 5 => CoreType::arrow(Set, Prop),
            6 => CoreType::arrow(Set, Set),
            _ => Set,
        })
    });
    let root = ProofContext::root(checked_foundation().unwrap(), typing);
    let rel = |k, a, b| T::app(T::app(Global(k), a), b);
    let p = rel(1, Bound(3), Bound(1));
    let q = rel(2, Bound(2), Bound(0));
    let n = T::app(Global(4), Bound(0));
    let guard = rel(3, Bound(1), Bound(0));
    // F(f(x)) follows from a rule about two existential witnesses.
    let condition = T::forall(
        Set,
        T::imp(
            guard.clone(),
            T::exists(
                Set,
                T::exists(Set, T::and(p.clone(), T::and(q.clone(), n.clone()))),
            ),
        ),
    );
    let f = |a| T::app(Global(6), a);
    let property = |a| T::app(Global(5), a);
    let law = T::forall(Set, T::imp(condition, property(f(Bound(0)))));
    let law = root.scoped_term(&law).unwrap().close().unwrap();
    let run = |invalid: bool, reverse: bool, limit: usize| {
        let q = if invalid {
            rel(2, Bound(2), Bound(1))
        } else {
            q.clone()
        };
        let source = T::forall(
            Set,
            T::forall(
                Set,
                T::imp(
                    guard.clone(),
                    T::exists(Set, T::exists(Set, T::and(T::and(n.clone(), p.clone()), q))),
                ),
            ),
        );
        let local = root.extend_binder(Set);
        let alias = if reverse {
            T::eq_term(Set, f(Bound(0)), Global(7))
        } else {
            T::eq_term(Set, Global(7), f(Bound(0)))
        };
        let ctx = local
            .extend_hypothesis(local.scoped_term(&alias).unwrap())
            .extend_hypothesis(local.scoped_term(&source).unwrap());
        let goal = ctx.scoped_term(&property(Global(7))).unwrap();
        let premises = [SolverPremise {
            name: "unnamed_rule",
            fact: &law,
            source: PremiseSource::Imported,
        }];
        let problem = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &premises,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let mut rec = ProofReconstructor::new(&ctx, &premises, 0, limit);
        let mut budget = BudgetTracker::new(SolverBudget::default());
        let mut work = 0;
        let Some(proof) = try_prove(&problem, &mut budget, &mut rec, &mut work) else {
            assert_eq!(rec.proof_nodes(), 0);
            return false;
        };
        assert_eq!(
            work,
            SolverBudget::default().max_work - budget.remaining_work()
        );
        assert_eq!(rec.into_used_premises(), vec![0]);
        let checked = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            std::slice::from_ref(&law),
            ctx.types(),
            ctx.hypotheses(),
            proof.derivation(),
        )
        .unwrap();
        assert_eq!(checked, goal);
        true
    };
    assert!(run(false, false, 256));
    assert!(run(false, true, 256));
    assert!(!run(true, false, 256));
    assert!(!run(false, false, 1));
}
