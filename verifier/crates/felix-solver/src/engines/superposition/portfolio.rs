//! Fixed pairs of independent strategies. The caller reconstructs results
//! in portfolio order. A scheduling race must never choose the proof or
//! change how much work remains for the next subgoal.
use super::calculus::ClauseArena;
use super::progress::{Progress, SearchResult};
use super::search::{DemodGoalCluster, SaturationOutcome, SplitComponent};
use super::term::ClauseId;
use crate::engines::BudgetTracker;
use crate::IncompleteReason;
use std::sync::OnceLock;

pub(super) fn enabled(budget: &BudgetTracker, len: usize) -> bool {
    static ENABLED: OnceLock<bool> = OnceLock::new();
    budget.is_tier2()
        && len >= 2
        && budget.remaining_work() >= 4096
        && *ENABLED.get_or_init(|| std::env::var_os("FELIX_SOLVER_NO_PAR_T2").is_none())
}

// Cumulative boundaries preserve remainders and never sum to more than
// the caller's budget, even when a single pass has a tiny weight.
fn allocate<T>(mut jobs: Vec<(T, usize)>, work: usize) -> Vec<(T, usize)> {
    let total = jobs.iter().map(|(_, w)| *w as u128).sum::<u128>().max(1);
    let mut used = 0;
    let mut weight = 0u128;
    for (_, w) in &mut jobs {
        weight += *w as u128;
        let end = (weight * work as u128 / total) as usize;
        *w = end - used;
        used = end;
    }
    jobs
}

/// Plan sequential passes once, before preprocessing changes the available
/// balance. A pass can use unused work from earlier strategies, but it can
/// never spend more than the actual balance after clausification and probes.
struct SerialPlan {
    entrance: usize,
    before_search: usize,
    weight_left: usize,
}

impl SerialPlan {
    fn new<T>(entrance: usize, before_search: usize, jobs: &[(T, usize)]) -> Self {
        Self {
            entrance,
            before_search,
            weight_left: jobs.iter().map(|(_, w)| *w).sum(),
        }
    }

    fn allocate(&mut self, weight: usize, remaining: usize, split_tail: bool) -> usize {
        if remaining == 0 || self.weight_left == 0 {
            return 0;
        }
        let total = self.weight_left;
        self.weight_left = total.saturating_sub(weight);
        if self.weight_left == 0 {
            // Leave the final split its share only if a real candidate exists.
            return if split_tail && remaining >= 1024 {
                crate::engines::percent(remaining, 40)
            } else {
                remaining
            };
        }
        let spent = self.before_search.saturating_sub(remaining);
        let planned = self.entrance.saturating_sub(spent);
        crate::engines::share(planned, weight, total as u128).clamp(1, remaining)
    }
}

/// A completed worker still owns the part of the parent's allowance it
/// borrowed. Settle the whole group before checking any candidate.
struct Completed {
    limit: usize,
    local: BudgetTracker,
    outcome: SaturationOutcome,
}

impl Completed {
    fn settle(
        self,
        budget: &mut BudgetTracker,
        progress: &mut Progress,
        all_clausified: bool,
    ) -> SaturationOutcome {
        let actual = budget.settle(self.limit, &self.local);
        let (reported, clauses_generated) = self.outcome.counts();
        let billed = reported.min(self.limit);
        budget.deduct(billed.saturating_sub(actual));
        progress.charge(actual.saturating_sub(billed), 0);
        let outcome = if reported > self.limit {
            SaturationOutcome::BudgetExhausted {
                work_used: self.limit,
                clauses_generated,
                split_candidates: Vec::new(),
                demod_goals: Vec::new(),
            }
        } else {
            self.outcome
        };
        progress.record_strategy(&outcome, all_clausified);
        outcome
    }
}

enum PlanMode {
    Serial(SerialPlan),
    PairedFixed,
    #[cfg(feature = "guidance")]
    ExplicitSequential,
}

/// Keep the unissued jobs until the coordinator has tried to reconstruct
/// the previous group's candidates. A raw refutation is never a stop event.
pub(super) struct Plan<T> {
    jobs: std::vec::IntoIter<(T, usize)>,
    mode: PlanMode,
    all_clausified: bool,
}

impl<T: Copy + Send> Plan<T> {
    pub(super) fn new(
        jobs: Vec<(T, usize)>,
        initial: usize,
        budget: &BudgetTracker,
        all_clausified: bool,
    ) -> Self {
        let paired = enabled(budget, jobs.len());
        Self::schedule(
            jobs,
            initial,
            budget.remaining_work(),
            all_clausified,
            paired,
        )
    }

    #[cfg(feature = "guidance")]
    pub(super) fn explicit(jobs: Vec<(T, usize)>, all_clausified: bool) -> Self {
        Self {
            jobs: jobs.into_iter(),
            mode: PlanMode::ExplicitSequential,
            all_clausified,
        }
    }

    fn schedule(
        jobs: Vec<(T, usize)>,
        initial: usize,
        remaining: usize,
        all_clausified: bool,
        paired: bool,
    ) -> Self {
        let mode = if paired {
            PlanMode::PairedFixed
        } else {
            PlanMode::Serial(SerialPlan::new(initial, remaining, &jobs))
        };
        let jobs = if paired {
            allocate(jobs, remaining)
        } else {
            jobs
        };
        Self {
            jobs: jobs.into_iter(),
            mode,
            all_clausified,
        }
    }

    /// Serial search explicitly reserves a share for semantic splitting.
    /// Fixed-weight workers have no reserved tail. Any unused allocation
    /// belongs to the surrounding proof search when a full view remains.
    pub(super) fn consider_splits(&self, budget: &BudgetTracker) -> bool {
        matches!(self.mode, PlanMode::Serial(_)) || !budget.has_full_fallback()
    }

    fn next(&mut self, available: usize, split_tail: bool) -> Option<(T, usize)> {
        if available == 0 {
            return None;
        }
        for (job, weight) in self.jobs.by_ref() {
            let cap = match &mut self.mode {
                PlanMode::Serial(plan) => plan.allocate(weight, available, split_tail),
                PlanMode::PairedFixed => weight.min(available),
                #[cfg(feature = "guidance")]
                PlanMode::ExplicitSequential => weight.min(available),
            };
            if cap > 0 {
                return Some((job, cap));
            }
        }
        None
    }

    pub(super) fn run<G>(
        self,
        budget: &mut BudgetTracker,
        progress: &mut Progress,
        execute: impl Fn(T, &mut BudgetTracker, usize) -> SaturationOutcome + Sync,
        mut reconstruct: impl FnMut(
            &mut Progress,
            &mut BudgetTracker,
            &ClauseArena,
            ClauseId,
        ) -> SearchResult<G>,
        mut offer: impl FnMut(&[SplitComponent], &[DemodGoalCluster]) -> bool,
    ) -> SearchResult<G> {
        let mut unit = ();
        self.run_with_early_probe(
            &mut unit,
            budget,
            progress,
            execute,
            |_, p, b, arena, empty| reconstruct(p, b, arena, empty),
            |_, splits, dgoals| offer(splits, dgoals),
            |_, _, _| Ok(None),
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn run_with_early_probe<G, C>(
        mut self,
        ctx: &mut C,
        budget: &mut BudgetTracker,
        progress: &mut Progress,
        execute: impl Fn(T, &mut BudgetTracker, usize) -> SaturationOutcome + Sync,
        mut reconstruct: impl FnMut(
            &mut C,
            &mut Progress,
            &mut BudgetTracker,
            &ClauseArena,
            ClauseId,
        ) -> SearchResult<G>,
        mut offer: impl FnMut(&mut C, &[SplitComponent], &[DemodGoalCluster]) -> bool,
        mut early_probe: impl FnMut(&mut C, &mut Progress, &mut BudgetTracker) -> SearchResult<G>,
    ) -> SearchResult<G> {
        let mut split_tail = false;
        let mut group_idx = 0usize;
        while let Some(first) = self.next(budget.remaining_work(), split_tail) {
            let second = if matches!(self.mode, PlanMode::PairedFixed) {
                self.next(budget.remaining_work() - first.1, false)
            } else {
                None
            };
            let attempt = |(spec, limit)| {
                let mut local = budget.with_work_cap(limit);
                let outcome = execute(spec, &mut local, limit);
                Completed {
                    limit,
                    local,
                    outcome,
                }
            };
            let (first, second) = run_group(first, second, attempt);
            let first = first.settle(budget, progress, self.all_clausified);
            let second = second.map(|r| r.settle(budget, progress, self.all_clausified));
            if let Some(IncompleteReason::Rejected(why)) = budget.rejection() {
                return Err(why);
            }
            for outcome in std::iter::once(first).chain(second) {
                match outcome {
                    SaturationOutcome::Refuted {
                        arena,
                        empty_clause,
                        ..
                    } => {
                        if let Some(proof) =
                            reconstruct(ctx, progress, budget, &arena, empty_clause)?
                        {
                            return Ok(Some(proof));
                        }
                    }
                    SaturationOutcome::BudgetExhausted {
                        split_candidates,
                        demod_goals,
                        ..
                    }
                    | SaturationOutcome::ClauseLimit {
                        split_candidates,
                        demod_goals,
                        ..
                    } => {
                        split_tail |= offer(ctx, &split_candidates, &demod_goals);
                    }
                    SaturationOutcome::Saturated { .. } => {}
                }
            }
            if progress.complete_sat {
                break;
            }
            if group_idx == 0 {
                if let Some(proof) = early_probe(ctx, progress, budget)? {
                    return Ok(Some(proof));
                }
            }
            group_idx += 1;
        }
        Ok(None)
    }
}

fn run_group<T: Copy + Send>(
    first: T,
    second: Option<T>,
    attempt: impl Fn(T) -> Completed + Sync,
) -> (Completed, Option<Completed>) {
    let Some(second) = second else {
        return (attempt(first), None);
    };
    std::thread::scope(|scope| {
        let run = &attempt;
        let job = move || run(second);
        #[cfg(feature = "workload")]
        let job = crate::workload::in_worker(job);
        #[cfg(feature = "workload")]
        let job = crate::workload::clauses::in_worker(job);
        #[cfg(feature = "guidance")]
        let job = crate::guidance::in_worker(job);
        let other = std::thread::Builder::new()
            .stack_size(16 * 1024 * 1024)
            .spawn_scoped(scope, job);
        let first = attempt(first);
        let second = match other {
            Ok(worker) => {
                let completed = worker
                    .join()
                    .unwrap_or_else(|e| std::panic::resume_unwind(e));
                #[cfg(feature = "workload")]
                let completed = crate::workload::clauses::join(completed);
                completed
            }
            Err(_) => attempt(second),
        };
        (first, Some(second))
    })
}

#[cfg(test)]
mod recovery;

#[cfg(test)]
mod tests {
    use super::*;
    #[cfg(feature = "guidance")]
    #[test]
    fn a_portfolio_group_inherits_guidance_only_inside_its_scope() {
        use crate::guidance::{self, Advisor, Guidance, ModelIdentity};
        struct Noop;
        impl Advisor for Noop {}
        let guide = Guidance::new(
            ModelIdentity {
                model: [1; 32],
                version: 1,
                configuration: [2; 32],
            },
            std::sync::Arc::new(Noop),
        );
        let pair = || {
            let (first, second) = run_group(1, Some(2), |limit| Completed {
                limit,
                local: BudgetTracker::new(crate::SolverBudget::default()),
                outcome: SaturationOutcome::Saturated {
                    complete: false,
                    work_used: usize::from(guidance::active()),
                    clauses_generated: 0,
                },
            });
            (first.outcome.counts().0, second.unwrap().outcome.counts().0)
        };
        assert_eq!(guidance::enter(&guide, pair), (1, 1));
        assert_eq!(pair(), (0, 0));
    }

    #[test]
    fn only_preallocated_probes_defer_the_optional_split() {
        let mut budget = BudgetTracker::new_tier2(crate::SolverBudget::default());
        let fixed = Plan::schedule(vec![(0, 1), (1, 1)], 8192, 8192, true, true);
        let serial = Plan::schedule(vec![(0, 1), (1, 1)], 8192, 8192, true, false);
        assert!(fixed.consider_splits(&budget));
        budget.reserve_full_fallback();
        assert!(!fixed.consider_splits(&budget));
        assert!(serial.consider_splits(&budget));
    }

    #[test]
    fn preprocessing_cost_is_paid_once_and_caps_the_portfolio_tail() {
        let jobs = [((), 3), ((), 2), ((), 3), ((), 2)];
        let mut plan = SerialPlan::new(1000, 940, &jobs);
        let mut left = 940;
        for ((_, w), expected) in jobs.into_iter().zip([300, 200, 300, 140]) {
            let cap = plan.allocate(w, left, false);
            assert_eq!(cap, expected);
            left -= cap;
        }
        assert_eq!(left, 0);
        for entrance in [1, 15, 256, 2048, usize::MAX] {
            for initial in [0, 1, entrance / 2, entrance] {
                let mut plan = SerialPlan::new(entrance, initial, &jobs);
                let mut remaining = initial;
                for (_, w) in jobs {
                    let cap = plan.allocate(w, remaining, true);
                    assert!(cap <= remaining);
                    remaining -= cap;
                }
            }
        }
    }

    #[test]
    fn weighted_portfolio_conserves_budget() {
        for work in [0, 1, 255, 4096, 131072, usize::MAX] {
            let jobs = allocate(vec![(0, 25), (1, 51), (2, 17), (3, 16)], work);
            assert_eq!(jobs.iter().map(|(_, w)| *w).sum::<usize>(), work);
            assert_eq!(jobs[0].1, (work as u128 * 25 / 109) as usize);
        }
    }
}
