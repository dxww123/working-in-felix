use crate::engines::{superposition::run, BudgetTracker, EngineResult};
use crate::workload::clauses::{observe, Sampling};
use crate::{ProofReconstructor, SolverBudget, SolverProblem, SolverTaskMode};
use felix_core::{checked_foundation, CanonicalTerm, CoreType, GlobalTyping};
use felix_kernel::{replay_derivation, ProofContext};

type Term = CanonicalTerm<u32>;

fn prove(hypotheses: &[Term], goal: &Term) -> (usize, usize, usize, usize) {
    use CoreType::{Prop, Set};
    let mut ctx = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(|id: &u32| {
            Some(match id {
                0 => Set,
                1 => CoreType::arrow(Set, Set),
                _ => CoreType::arrow(Set, Prop),
            })
        }),
    );
    for h in hypotheses {
        ctx = ctx.extend_hypothesis(ctx.scoped_term(h).unwrap());
    }
    let problem = SolverProblem {
        ctx: &ctx,
        goal: &ctx.scoped_term(goal).unwrap(),
        premises: &[],
        task_mode: SolverTaskMode::Theorem,
        import_base: 0,
    };
    let mut b = BudgetTracker::new_tier2(SolverBudget {
        max_work: 16384,
        max_clauses: 2048,
        ..Default::default()
    });
    let mut rec = ProofReconstructor::new(&ctx, &[], 0, 8192);
    let EngineResult::Proved {
        proof,
        work_used,
        clauses_generated,
    } = run(&problem, &mut b, &mut rec)
    else {
        panic!("expected a proof")
    };
    let result = replay_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        &[],
        ctx.types(),
        ctx.hypotheses(),
        proof.derivation(),
    )
    .unwrap();
    assert_eq!(result.term(), goal);
    (
        work_used,
        clauses_generated,
        b.remaining_work(),
        rec.proof_nodes(),
    )
}

#[test]
fn stand_alone_probes_report_cost_without_sampling_or_changing_replay() {
    use CoreType::Set;
    let apply = |n, t| Term::app(Term::Global(n), t);
    let eq = |t: Term| Term::eq_term(Set, apply(1, t.clone()), t);
    let a = Term::Global(0);
    let hypotheses = vec![Term::forall(Set, eq(Term::Bound(0)))];
    let goal = eq(a.clone());
    let expected = prove(&hypotheses, &goal);
    let (actual, trace) = observe(Sampling::default(), || prove(&hypotheses, &goal));
    assert_eq!(actual, expected);
    assert_eq!(trace.probes.len(), 2);
    assert!(trace.rows.is_empty() && trace.strategies.is_empty());
    assert_eq!(trace.probes[0].engine, "ground_cdcl_euf");
    assert_eq!(trace.probes[1].engine, "unit_equality");
    assert_eq!(trace.probes[1].result, "refutation_candidate");
    for (i, p) in trace.probes.iter().enumerate() {
        assert_eq!((p.index, p.after_strategies, p.tier), (i, 0, 2));
        assert_eq!(p.reported, Some(p.remaining_before - p.remaining_after));
    }
    // Pure monadic Horn chain is solved directly by `epr_cdcl_euf`.
    let mut epr_horns = vec![apply(2, a.clone())];
    for n in 2..13 {
        let x = Term::Bound(0);
        epr_horns.push(Term::forall(
            Set,
            Term::Imp(apply(n, x.clone()).into(), apply(n + 1, x).into()),
        ));
    }
    let (_, epr_trace) = observe(Sampling::default(), || prove(&epr_horns, &apply(13, a.clone())));
    let epr_kinds: Vec<_> = epr_trace.probes.iter().map(|p| p.engine).collect();
    assert_eq!(epr_kinds, ["ground_cdcl_euf", "epr_cdcl_euf"]);
    assert_eq!(epr_trace.probes[1].result, "refutation_candidate");

    // Non-EPR Horn chain (contains arity-1 function `apply(1, _)`) exercises `positive_urr`.
    let mut horns = vec![apply(2, apply(1, a.clone()))];
    for n in 2..13 {
        let x = Term::Bound(0);
        horns.push(Term::forall(
            Set,
            Term::Imp(
                apply(n, apply(1, x.clone())).into(),
                apply(n + 1, apply(1, x)).into(),
            ),
        ));
    }
    let (_, trace) = observe(Sampling::default(), || prove(&horns, &apply(13, apply(1, a))));
    let kinds: Vec<_> = trace.probes.iter().map(|p| p.engine).collect();
    assert_eq!(kinds, ["ground_cdcl_euf", "guarded_ac", "positive_urr"]);
    assert_eq!(trace.probes[1].result, "no_candidate");
    assert_eq!(trace.probes[2].result, "refutation_candidate");
}
