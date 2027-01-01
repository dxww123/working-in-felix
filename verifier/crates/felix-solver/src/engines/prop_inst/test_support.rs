use super::*;
use crate::{PremiseSource, SolverBudget, SolverTaskMode};
use felix_kernel::replay_derivation;
type T = CanonicalTerm<u32>;
type Focused = fn(
    &SolverProblem<'_, u32>,
    &mut BudgetTracker,
    &mut ProofReconstructor<'_, u32>,
    &mut usize,
) -> Option<BuiltProof<u32>>;
/// Run a focused engine independently of the rest of the portfolio. Every
/// reported success must replay in the kernel with just its chosen imports.
pub(super) fn check(ctx: &ProofContext<u32>, laws: &[(&str, T)], goal: &T, cap: usize) -> bool {
    let engine: Focused = match goal {
        T::Eq(CoreType::Prop, ..) => reassociate::transport::try_prove,
        T::Eq(CoreType::Set, ..) => reassociate::try_prove,
        _ => projection::try_prove,
    };
    check_using(ctx, laws, goal, cap, engine)
}

pub(super) fn check_using(
    ctx: &ProofContext<u32>,
    laws: &[(&str, T)],
    goal: &T,
    cap: usize,
    engine: Focused,
) -> bool {
    let facts: Vec<_> = laws
        .iter()
        .map(|(_, t)| felix_core::check_canonical_core(ctx.global_typing(), t).unwrap())
        .collect();
    let premises: Vec<_> = laws
        .iter()
        .zip(&facts)
        .map(|((name, _), fact)| SolverPremise {
            name,
            fact,
            source: PremiseSource::Imported,
        })
        .collect();
    let goal = ctx.scoped_term(goal).unwrap();
    let problem = SolverProblem {
        ctx,
        goal: &goal,
        premises: &premises,
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut rec = ProofReconstructor::new(ctx, &premises, 0, 1024);
    let mut budget = BudgetTracker::new(SolverBudget {
        max_work: cap,
        ..SolverBudget::default()
    });
    let mut work = 0;
    let result = engine(&problem, &mut budget, &mut rec, &mut work);
    assert_eq!(work, cap - budget.remaining_work());
    let Some(proof) = result else {
        assert_eq!(rec.proof_nodes(), 0);
        assert!(rec.into_used_premises().is_empty());
        return false;
    };
    let imports: Vec<_> = rec
        .into_used_premises()
        .into_iter()
        .map(|i| facts[i].clone())
        .collect();
    let actual = replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        &imports,
        ctx.types(),
        ctx.hypotheses(),
        proof.derivation(),
    )
    .unwrap();
    assert_eq!(actual.term(), goal.term());
    true
}
