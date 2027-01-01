//! Exercise the real selection loop and independently replay its evidence.
use crate::engines::superposition::{
    avatar_loop::saturate_pass_avatar,
    clausify_problem, enter_refutation_context,
    ordering::{LitSelection, OrderingKind},
    reconstruct_refutation,
    search::{saturate_pass, SaturationOutcome, StrategySpec},
    term::SymTable,
};
use crate::{engines::BudgetTracker, ProofReconstructor, SolverBudget};
use felix_core::{checked_foundation, CanonicalTerm, CoreType, GlobalTyping};
use felix_kernel::{replay_derivation, ProofContext};

type Term = CanonicalTerm<u32>;

pub(crate) fn proof(avatar: bool) -> (usize, usize, usize, usize) {
    use CoreType::{Prop, Set};
    let mut ctx = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(|id: &u32| {
            Some(if *id == 0 {
                Set
            } else {
                CoreType::arrow(Set, Prop)
            })
        }),
    );
    let atom = |id| Term::app(Term::Global(id), Term::Bound(0));
    for formula in [
        Term::Or(atom(1).into(), atom(2).into()),
        Term::Imp(atom(1).into(), atom(3).into()),
        Term::Imp(atom(2).into(), atom(3).into()),
    ] {
        ctx = ctx.extend_hypothesis(ctx.scoped_term(&Term::forall(Set, formula)).unwrap());
    }
    let goal = Term::app(Term::Global(3), Term::Global(0));
    let (inner, wrappers) =
        enter_refutation_context(&ctx, &ctx.scoped_term(&goal).unwrap()).unwrap();
    let mut budget = BudgetTracker::new_tier2(SolverBudget {
        max_work: 16384,
        max_clauses: 2048,
        ..Default::default()
    });
    let mut table = SymTable::new();
    let (inputs, complete) = clausify_problem(&inner, &[], &mut table, &mut budget).unwrap();
    assert!(complete);
    let mut spec = StrategySpec::tier1(
        OrderingKind::Kbo,
        LitSelection::Maximal,
        true,
        false,
        false,
        0,
        0,
        false,
        false,
    );
    spec.use_avatar = avatar;
    let run = if avatar {
        saturate_pass_avatar
    } else {
        saturate_pass
    };
    let outcome = run(
        &inputs,
        &(0..inputs.len()).collect::<Vec<_>>(),
        &[],
        spec,
        &table.snapshot_meta(),
        &mut budget,
        8192,
    );
    let SaturationOutcome::Refuted {
        empty_clause,
        arena,
        work_used,
        clauses_generated,
    } = outcome
    else {
        panic!("expected a refutation")
    };
    let mut rec = ProofReconstructor::new(&ctx, &[], 0, 8192);
    let result = reconstruct_refutation(
        empty_clause,
        &arena,
        &inner,
        &wrappers,
        &table,
        &mut rec,
        &mut budget,
    )
    .unwrap();
    let statement = replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        &[],
        ctx.types(),
        ctx.hypotheses(),
        result.derivation(),
    )
    .unwrap();
    assert_eq!(statement.term(), &goal);
    (
        work_used,
        clauses_generated,
        budget.remaining_work(),
        rec.proof_nodes(),
    )
}
