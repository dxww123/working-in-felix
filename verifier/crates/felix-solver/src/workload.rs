//! Optional, per-thread observation of actual scheduler passes. The caller
//! owns the trace and cannot influence dispatch, resource limits or results.
pub mod clauses;

use crate::{engines, SolveOutcome, SolveStats, SolverConfig, SolverProblem};
use std::{
    cell::RefCell,
    sync::{
        atomic::{AtomicUsize, Ordering},
        Arc,
    },
    time::{Duration, Instant},
};

/// A single entry point for an offline measurement. A named engine may
/// still use its normal subroutines, but there is no portfolio fallback.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum Strategy {
    #[default]
    Default,
    Direct,
    Congruence,
    PropInst,
    Superposition,
    HoReduce,
    GoalSplit,
}

impl Strategy {
    pub const ALL: [Self; 7] = [
        Self::Default,
        Self::Direct,
        Self::Congruence,
        Self::PropInst,
        Self::Superposition,
        Self::HoReduce,
        Self::GoalSplit,
    ];

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Default => "default",
            Self::Direct => engines::direct::ENGINE_NAME,
            Self::Congruence => engines::congruence::ENGINE_NAME,
            Self::PropInst => engines::prop_inst::ENGINE_NAME,
            Self::Superposition => engines::superposition::ENGINE_NAME,
            Self::HoReduce => engines::ho_reduce::ENGINE_NAME,
            Self::GoalSplit => engines::goal_split::ENGINE_NAME,
        }
    }
}

impl std::str::FromStr for Strategy {
    type Err = String;

    fn from_str(name: &str) -> Result<Self, Self::Err> {
        Self::ALL
            .into_iter()
            .find(|s| s.as_str() == name)
            .ok_or_else(|| format!("unknown solver strategy {name:?}"))
    }
}

/// Isolate the first deployed action, including the scheduler's debit and
/// reservation for fallback. No follow-up pass can turn a miss into a hit.
#[cfg(feature = "guidance")]
pub fn run_deployment<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    config: &SolverConfig,
    strategy: Strategy,
    allocation: Option<usize>,
) -> Result<SolveOutcome<G>, &'static str> {
    let _scope = views::enter(problem);
    crate::strategy::guided::deployment(problem, config, strategy.as_str(), allocation)
}

/// Install one advisor for a measured native workload, including decoding
/// and independent replay. Nested scopes restore the previous policy.
#[cfg(feature = "guidance")]
pub fn with_guidance<T>(policy: &crate::guidance::Guidance, run: impl FnOnce() -> T) -> T {
    crate::guidance::enter(policy, run)
}

/// Use the scheduler's normal proof checks, accounting and pass observer
/// even for an isolated engine. Only Default uses the configured portfolio
/// and second tier. Every other strategy gets a single first-tier budget.
pub fn run_engine<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    config: &SolverConfig,
    strategy: Strategy,
) -> SolveOutcome<G> {
    // NativeProbe owns one distinct fact per slot. Keep this map only
    // while the borrowed problem is alive. It never enters the solver.
    let _scope = views::enter(problem);
    let run: crate::strategy::Run<G> = match strategy {
        Strategy::Default => return crate::solve(problem, config),
        Strategy::Direct => engines::direct::run,
        Strategy::Congruence => engines::congruence::run,
        Strategy::PropInst => engines::prop_inst::run,
        Strategy::Superposition => engines::superposition::run,
        Strategy::HoReduce => engines::ho_reduce::run,
        Strategy::GoalSplit => engines::goal_split::run,
    };
    if !config.enabled
        || problem.goal.core_type() != &felix_core::CoreType::Prop
        || problem
            .premises
            .iter()
            .any(|p| p.fact.core_type() != &felix_core::CoreType::Prop)
    {
        return crate::solve(problem, config);
    }
    let start = Instant::now();
    let pass = crate::strategy::Pass {
        name: strategy.as_str(),
        run,
        cap: config.budget.max_work,
    };
    let mut budget = engines::BudgetTracker::new(config.budget);
    let mut stats = SolveStats::default();
    match pass.try_proof(
        problem,
        &mut budget,
        config.budget.max_proof_nodes,
        &mut stats,
    ) {
        Ok(mut solved) => {
            solved.stats.elapsed = start.elapsed();
            SolveOutcome::Proved(solved)
        }
        Err(reason) => {
            stats.elapsed = start.elapsed();
            SolveOutcome::Incomplete { reason, stats }
        }
    }
}

#[derive(Clone, Debug)]
pub struct Pass {
    pub engine: &'static str,
    pub result: &'static str,
    pub remaining_before: usize,
    pub remaining_after: usize,
    pub tier: u8,
    pub cap: usize,
    pub clause_limit: usize,
    pub node_limit: usize,
    /// Indices in the experiment's selected premise sequence.
    pub view: Option<Vec<usize>>,
    pub reported: usize,
    pub clauses: usize,
    pub elapsed: Duration,
}

pub(crate) mod views;

thread_local! {
    static TRACE: RefCell<Option<Trace>> = const { RefCell::new(None) };
    static QUEUE: RefCell<Option<Arc<AtomicUsize>>> = const { RefCell::new(None) };
}

#[derive(Default, Clone, Debug)]
pub struct Trace {
    pub passes: Vec<Pass>,
    pub queue_peak: usize,
    pub clausify: Duration,
    pub reconstruct: Duration,
    pub candidates: usize,
    pub reconstruction_failures: usize,
}

/// Largest physical passive index, including lazy tombstones, in any one
/// saturation pass. Do not interpret this as the number of live clauses.
pub(crate) fn queue_size(size: usize) {
    QUEUE.with_borrow(|slot| {
        if let Some(peak) = slot {
            peak.fetch_max(size, Ordering::Relaxed);
        }
    });
}

pub(crate) fn in_worker<F: FnOnce() -> T, T>(f: F) -> impl FnOnce() -> T {
    let queue = QUEUE.with_borrow(Clone::clone);
    move || {
        QUEUE.set(queue);
        f()
    }
}

pub(crate) fn clausified(elapsed: Duration) {
    TRACE.with_borrow_mut(|t| {
        if let Some(t) = t {
            t.clausify += elapsed;
        }
    });
}

pub(crate) fn reconstructed(elapsed: Duration, failed: bool) {
    TRACE.with_borrow_mut(|t| {
        if let Some(t) = t {
            t.reconstruct += elapsed;
            t.candidates += 1;
            t.reconstruction_failures += usize::from(failed);
        }
    });
}

pub fn observe<T>(f: impl FnOnce() -> T) -> (T, Trace) {
    struct Restore(Option<Trace>, Option<Arc<AtomicUsize>>);
    impl Drop for Restore {
        fn drop(&mut self) {
            TRACE.set(self.0.take());
            QUEUE.set(self.1.take());
        }
    }
    let queue = Arc::new(AtomicUsize::new(0));
    let _restore = Restore(
        TRACE.replace(Some(Trace::default())),
        QUEUE.replace(Some(queue.clone())),
    );
    let outcome = f();
    let mut trace = TRACE.take().unwrap_or_default();
    trace.queue_peak = queue.load(Ordering::Relaxed);
    (outcome, trace)
}

pub(crate) fn record(pass: Pass) {
    TRACE.with_borrow_mut(|current| {
        if let Some(trace) = current {
            trace.passes.push(pass);
        }
    });
}

#[test]
fn named_engine_has_one_entry_budget_and_reports_the_selected_pass() {
    use crate::SolverTaskMode;
    use felix_core::{checked_foundation, CanonicalTerm, CoreType, GlobalTyping};
    use felix_kernel::ProofContext;
    let ctx = ProofContext::root(
        checked_foundation().unwrap(),
        GlobalTyping::from_lookup(|_: &u32| Some(CoreType::Prop)),
    );
    let target = ctx.scoped_term(&CanonicalTerm::Global(1)).unwrap();
    let problem = SolverProblem {
        ctx: &ctx,
        goal: &target,
        premises: &[],
        import_base: 0,
        task_mode: SolverTaskMode::Theorem,
    };
    let mut policy = SolverConfig::enabled_default();
    policy.budget.max_work = 64;
    assert!("unknown".parse::<Strategy>().is_err());
    for strategy in Strategy::ALL {
        assert_eq!(strategy.as_str().parse(), Ok(strategy));
        if strategy == Strategy::Default {
            continue;
        }
        let (outcome, trace) = observe(|| run_engine(&problem, &policy, strategy));
        let SolveOutcome::Incomplete { reason, stats } = outcome else {
            panic!("an unconstrained proposition cannot have a proof");
        };
        assert!(!reason.is_rejected());
        let entry = trace.passes.last().unwrap();
        assert_eq!(entry.engine, strategy.as_str());
        assert_eq!(entry.remaining_before, policy.budget.max_work);
        assert_eq!(
            entry.remaining_before - entry.remaining_after,
            stats.work_used
        );
        assert_eq!(entry.reported, stats.work_used);
        assert_eq!(entry.clauses, stats.clauses_generated);
    }
}
