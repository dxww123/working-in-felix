use super::*;
use crate::engines::prop_inst::test_support::check_using;
use felix_core::{checked_foundation, GlobalTyping};
use CanonicalTerm as Term;
use CoreType::{Prop, Set};

type T = Term<u32>;

fn context() -> ProofContext<u32> {
    let types = GlobalTyping::from_lookup(|id: &u32| match id {
        0 | 1 => Some(CoreType::arrow(Set, Prop)),
        2 | 3 => Some(Set),
        _ => Some(Prop),
    });
    ProofContext::root(checked_foundation().unwrap(), types)
}

fn given(ctx: &ProofContext<u32>, formula: T) -> ProofContext<u32> {
    ctx.extend_hypothesis(ctx.scoped_term(&formula).unwrap())
}

#[test]
fn shared_universal_trigger_completes_and_replays_in_a_small_budget() {
    for iff in [false, true] {
        let mut antecedent = T::Global(4);
        for _ in 0..16 {
            let t = Arc::new(antecedent);
            antecedent = if iff {
                T::Eq(Prop, t.clone(), t)
            } else {
                T::Or(t.clone(), t)
            };
        }
        let target = T::Global(5);
        let rule = T::forall(Set, T::imp(antecedent.clone(), target.clone()));
        let ctx = given(&given(&context(), rule), antecedent);
        assert!(check_using(&ctx, &[], &target, 128, prove));
    }
}

#[test]
fn invalid_import_stops_the_engine_and_all_later_attempts() {
    use crate::{PremiseSource, RejectionReason, SolverBudget, SolverTaskMode};
    let ctx = context();
    let goal = ctx.scoped_term(&T::Global(4)).unwrap();
    let fact = goal.clone().close().unwrap();
    let premises = [SolverPremise {
        name: "bad import",
        fact: &fact,
        source: PremiseSource::Imported,
    }];
    let problem = SolverProblem {
        ctx: &ctx,
        goal: &goal,
        premises: &premises,
        task_mode: SolverTaskMode::Theorem,
        import_base: usize::MAX,
    };
    let mut budget = BudgetTracker::new(SolverBudget {
        max_work: 128,
        ..Default::default()
    });
    let mut rec = ProofReconstructor::new(&ctx, &premises, problem.import_base, 128);
    let rejection = IncompleteReason::Rejected(RejectionReason::Premise);
    for expected in [2, 0] {
        let before = budget.remaining_work();
        let EngineResult::Incomplete {
            reason, work_used, ..
        } = run(&problem, &mut budget, &mut rec)
        else {
            panic!("a rejected import cannot be used for a proof");
        };
        assert_eq!(reason, rejection);
        assert_eq!(work_used, expected);
        assert_eq!(before - budget.remaining_work(), expected);
        assert_eq!(rec.rejection(), Some(rejection));
        assert_eq!(budget.rejection(), Some(rejection));
        assert_eq!(rec.proof_nodes(), 0);
    }
    assert!(rec.into_used_premises().is_empty());
}

#[test]
fn instantiation_replays_after_changing_premise_order() {
    let p = |x| Term::app(Term::Global(0), x);
    let q = |x| Term::app(Term::Global(1), x);
    let first = Term::forall(Set, Term::imp(p(Term::Bound(0)), q(Term::Bound(0))));
    let mut laws = [("other", Term::Global(5)), ("map", first)];
    let target = q(Term::Global(2));
    let ctx = given(&context(), p(Term::Global(2)));
    for _ in 0..2 {
        assert!(check_using(&ctx, &laws, &target, 512, prove));
        laws.reverse();
    }
}

#[test]
fn existential_elimination_shifts_the_ambient_variable() {
    let p = |x| Term::app(Term::Global(0), x);
    let q = |x| Term::app(Term::Global(1), x);
    let ctx = context().extend_binder(Set);
    let opened = Term::Exists(Set, p(Term::Bound(0)).into());
    let rule = Term::forall(Set, Term::imp(p(Term::Bound(0)), q(Term::Bound(1))));
    let ctx = given(&given(&ctx, rule), opened);
    assert!(check_using(&ctx, &[], &q(Term::Bound(0)), 1024, prove));
}

#[test]
fn disjunction_elimination_replays_two_independent_implications() {
    let a = Term::Global(4);
    let b = Term::Global(5);
    let goal = Term::Global(6);
    let ctx = given(&context(), Term::Or(a.clone().into(), b.clone().into()));
    let laws = [
        ("left", Term::imp(a, goal.clone())),
        ("right", Term::imp(b, goal.clone())),
    ];
    assert!(check_using(&ctx, &laws, &goal, 512, prove));
}

#[test]
fn a_negated_disjunction_justifies_contradiction() {
    let a = Term::Global(4);
    let either = Term::Or(a.clone().into(), Term::Global(5).into());
    let ctx = given(&given(&context(), a), Term::Not(either.into()));
    assert!(check_using(&ctx, &[], &Term::Global(6), 256, prove));
}

#[test]
fn exhausted_saturation_cannot_charge_for_failed_work() {
    let target = Term::Global(4);
    let ctx = given(&context(), target.clone());
    for cap in 0..2 {
        assert!(!check_using(&ctx, &[], &target, cap, prove));
    }
    assert!(check_using(&ctx, &[], &target, 2, prove));
}

#[test]
fn rollback_discards_cached_proofs_before_reusing_the_same_import_slot() {
    use crate::{PremiseSource, SolverBudget};
    use felix_kernel::replay_derivation;

    let ctx = context();
    let facts = [4, 5, 6].map(|id| ctx.scoped_term(&Term::Global(id)).unwrap().close().unwrap());
    let premises = facts.each_ref().map(|fact| SolverPremise {
        name: "premise",
        fact,
        source: PremiseSource::Imported,
    });
    let mut pool = FactPool::new();
    for (i, fact) in facts.iter().enumerate() {
        pool.insert(fact.term().clone(), FactOrigin::Premise(i));
    }
    let mut rec = ProofReconstructor::new(&ctx, &premises, 1, 3);
    let mut budget = BudgetTracker::new(SolverBudget {
        max_work: 3,
        ..Default::default()
    });
    let mut search = Search {
        premises: &premises,
        budget: &mut budget,
        rec: &mut rec,
    };
    pool.materialize(0, &ctx, search.rec).unwrap();
    let failed = search.attempt_in(&mut pool, |s, p| {
        assert!(s.budget.consume_work(1));
        p.materialize(1, &ctx, s.rec).unwrap();
        p.materialize(2, &ctx, s.rec).unwrap();
        None
    });
    assert!(failed.is_none());
    assert_eq!(search.budget.remaining_work(), 2);
    assert_eq!(search.rec.proof_nodes(), 1);
    assert_eq!(pool.cache_mark(), 1);
    let imports = [
        facts[1].clone(),
        facts[0].clone(),
        facts[2].clone(),
        facts[1].clone(),
    ];
    for i in [0, 2, 1] {
        let pf = pool.materialize(i, &ctx, search.rec).unwrap();
        let goal = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &imports,
            ctx.types(),
            ctx.hypotheses(),
            pf.derivation(),
        )
        .unwrap();
        assert_eq!(goal.term(), facts[i].term());
    }
    assert_eq!(rec.proof_nodes(), 3);
    assert_eq!(rec.into_used_premises(), [0, 2, 1]);
}

#[test]
fn failed_conjunction_and_failed_witness_leave_no_allocations() {
    let ctx = context();
    let p = Term::Global(4);
    let q = Term::Global(5);
    let term = Term::and(p.clone(), q.clone());
    assert!(!check_using(&ctx, &[("partial", p)], &term, 512, prove));
    let instance = Term::app(Term::Global(0), Term::Global(2));
    let goal = Term::Exists(
        Set,
        Term::and(Term::app(Term::Global(0), Term::Bound(0)), q).into(),
    );
    assert!(!check_using(
        &ctx,
        &[("partial", instance)],
        &goal,
        512,
        prove
    ));
}
