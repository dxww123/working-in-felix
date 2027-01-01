//! Controlled strategy events exercise the production dispatcher, actual
//! bounded proof constructor and independent kernel replay.
use super::*;
use crate::{
    PremiseSource, ProofReconstructor, ReconstructError, RejectionReason, SolverBudget,
    SolverPremise,
};
use felix_core::{checked_foundation, CanonicalTerm, CoreType, GlobalTyping};
use felix_kernel::{replay_derivation, ProofContext};
use std::sync::Mutex;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Action {
    Limit(usize),
    Exhaust,
    Good,
    Complete,
    Kernel,
    Premise,
    Mismatch,
    Overrun,
    WorkerReject,
    Costly,
}

use Action::*;

#[derive(Debug)]
struct Observation {
    jobs: Vec<(usize, usize)>,
    trials: Vec<usize>,
    spent: usize,
    left: usize,
    failures: usize,
    result: Result<bool, RejectionReason>,
}

fn scenario(actions: &[Action], work: usize, paired: bool, all_clausified: bool) -> Observation {
    let ctx = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(|_: &u32| Some(CoreType::Prop)),
    );
    let fact = ctx
        .scoped_term(&CanonicalTerm::Global(0))
        .unwrap()
        .close()
        .unwrap();
    let premises = [SolverPremise {
        name: "unused",
        fact: &fact,
        source: PremiseSource::Imported,
    }];
    let mut rec = ProofReconstructor::new(&ctx, &premises, 0, 1);
    let mut budget = BudgetTracker::new_tier2(SolverBudget {
        max_work: work,
        ..Default::default()
    });
    let mut progress = Progress::new();
    let jobs = Mutex::new(Vec::new());
    let mut trials = Vec::new();
    let plan = Plan::schedule(
        (0..actions.len()).map(|i| (i, 1)).collect(),
        work,
        work,
        all_clausified,
        paired,
    );
    let proof = plan.run(
        &mut budget,
        &mut progress,
        |index, local, cap| {
            jobs.lock().unwrap().push((index, cap));
            let action = actions[index];
            let work_used = match action {
                Exhaust => cap,
                Good => 11,
                _ => 5,
            };
            assert!(local.consume_work(work_used));
            if action == WorkerReject {
                local.reject(RejectionReason::Premise);
            }
            let work_used = if action == Overrun {
                cap + 1
            } else {
                work_used
            };
            match action {
                Exhaust => SaturationOutcome::BudgetExhausted {
                    work_used,
                    clauses_generated: 0,
                    split_candidates: vec![],
                    demod_goals: vec![],
                },
                Complete => SaturationOutcome::Saturated {
                    work_used,
                    clauses_generated: 0,
                    complete: true,
                },
                _ => SaturationOutcome::Refuted {
                    arena: ClauseArena::new(),
                    empty_clause: ClauseId(index as u32),
                    work_used,
                    clauses_generated: if let Limit(count) = action { count } else { 1 },
                },
            }
        },
        |p, budget, _, id| {
            let i = id.0 as usize;
            trials.push(i);
            p.rebuild(&ctx, &mut rec, budget, |rec, budget| match actions[i] {
                Costly => {
                    budget.deduct(2000);
                    Err(ReconstructError::CoreCheck)
                }
                Limit(_) => {
                    rec.use_premise(0)?;
                    rec.prove_truth()
                }
                Good => rec.prove_truth(),
                Kernel => rec.use_hypothesis(0),
                Premise => rec.use_premise(4),
                Mismatch => Err(ReconstructError::Rejected(RejectionReason::GoalMismatch)),
                _ => unreachable!(),
            })
        },
        |_, _| false,
    );
    let result = proof.as_ref().map_err(|why| *why).map(|pf| match pf {
        None => false,
        Some(pf) => {
            let actual = replay_derivation(
                ctx.foundation(),
                ctx.global_typing(),
                &[],
                ctx.types(),
                ctx.hypotheses(),
                pf.derivation(),
            )
            .unwrap();
            assert_eq!(actual.term(), &CanonicalTerm::Truth);
            assert_eq!(pf.statement(), &actual);
            true
        }
    });
    assert_eq!(rec.proof_nodes(), usize::from(result == Ok(true)));
    assert!(rec.into_used_premises().is_empty());
    let mut jobs = jobs.into_inner().unwrap();
    jobs.sort_unstable();
    let left = budget.remaining_work();
    let spent = match progress.finish(proof.ok().flatten()) {
        crate::engines::EngineResult::Incomplete { work_used, .. }
        | crate::engines::EngineResult::Proved { work_used, .. } => work_used,
    };
    assert_eq!(spent + left, work);
    Observation {
        jobs,
        trials,
        spent,
        left,
        failures: progress.reconstruction_failures,
        result,
    }
}

#[test]
fn failed_candidate_cannot_discard_an_unissued_pair() {
    let trace = scenario(&[Limit(3), Exhaust, Good], 8192, true, true);
    assert_eq!(trace.jobs, [(0, 2730), (1, 2731), (2, 2731)]);
    assert_eq!(trace.trials, [0, 2]);
    assert_eq!((trace.spent, trace.left, trace.failures), (2747, 5445, 1));
    assert_eq!(trace.result, Ok(true));
}

#[test]
fn serial_limits_never_skip_a_shorter_proof_with_work_left() {
    for actions in [
        vec![Limit(1), Limit(1), Good],
        vec![Limit(2000), Good],
        vec![Limit(2001), Good],
    ] {
        let trace = scenario(&actions, 8192, false, true);
        assert_eq!(trace.result, Ok(true));
        assert_eq!(trace.trials.len(), actions.len());
    }
}

#[test]
fn both_sides_are_charged_before_the_first_success() {
    for actions in [[Good, Limit(3), Good], [Limit(3), Good, Good]] {
        let trace = scenario(&actions, 8192, true, true);
        assert_eq!(trace.result, Ok(true));
        assert_eq!((trace.spent, trace.jobs.len()), (16, 2));
        assert_eq!(trace.trials.len(), if actions[0] == Good { 1 } else { 2 });
    }
}

#[test]
fn actual_rejection_cannot_be_masked_by_a_sibling_or_later_strategy() {
    for (first, why) in [
        (Kernel, RejectionReason::Kernel),
        (Premise, RejectionReason::Premise),
        (Mismatch, RejectionReason::GoalMismatch),
    ] {
        for paired in [false, true] {
            let trace = scenario(&[first, Good, Good], 8192, paired, true);
            assert_eq!(trace.result, Err(why));
            assert_eq!(trace.spent, if paired { 16 } else { 5 });
            assert_eq!(trace.trials, [0]);
        }
    }
}

#[test]
fn only_complete_saturation_can_stop_a_later_group() {
    let jobs = [Complete, Exhaust, Good];
    assert_eq!(scenario(&jobs, 8192, true, true).result, Ok(false));
    assert_eq!(scenario(&jobs, 8192, true, false).result, Ok(true));
}

#[test]
fn the_next_group_cannot_spend_work_used_during_reconstruction() {
    let trace = scenario(&[Costly, Exhaust, Good], 4096, true, true);
    assert_eq!(trace.result, Ok(true));
    assert_eq!(trace.jobs, [(0, 1365), (1, 1365), (2, 726)]);
    assert_eq!(trace.spent, 3381);
    let trace = scenario(&[Costly, Good], 1024, false, true);
    assert_eq!(trace.jobs.len(), 1);
    assert_eq!(trace.left, 0);
    assert_eq!(trace.result, Ok(false));
}

#[test]
fn an_overrun_cannot_authorize_a_proof_or_consume_another_workers_slice() {
    let trace = scenario(&[Overrun, Good], 4096, true, true);
    assert_eq!(trace.result, Ok(true));
    assert_eq!(trace.trials, [1]);
    assert_eq!(trace.spent, 2059);
}

#[test]
fn a_sibling_integrity_error_stops_before_rebuilding_the_first_candidate() {
    let trace = scenario(&[Good, WorkerReject, Good], 4096, true, true);
    assert_eq!(trace.result, Err(RejectionReason::Premise));
    assert!(trace.trials.is_empty());
    assert_eq!(trace.spent, 16);
}

#[test]
fn mode_switch_at_the_portfolio_boundary_preserves_candidate_recovery() {
    for cap in [4095, 4096, 4097] {
        for paired in [true, false] {
            let trace = scenario(&[Limit(2001), Exhaust, Good], cap, paired, true);
            assert_eq!(trace.trials, [0, 2]);
            assert_eq!(trace.result, Ok(true));
        }
    }
}
