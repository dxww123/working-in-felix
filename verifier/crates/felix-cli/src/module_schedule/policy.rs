//! Estimates influence dispatch only. They never grant access to an import,
//! a cached proof, or the hard budget for pending ATP text.
use super::plan::Plan;
use crate::resources::Snapshot;
use std::cmp::Reverse;
use std::collections::BTreeSet;
use std::time::{Duration, Instant};

const MIB: usize = 1 << 20;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Kind {
    Restore,
    Incremental,
    Replay,
    Check,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Task {
    kind: Kind,
    cost: u64,
    memory: usize,
}

impl Task {
    pub(crate) fn estimate(kind: Kind, bytes: usize, chunks: usize, imports: usize) -> Self {
        // Relative initial costs, in microseconds. Import reuse is much
        // cheaper than building a new driver with a large visible closure.
        let work = (bytes as u64 / 8)
            .saturating_add((chunks as u64).saturating_mul(200))
            .saturating_add((imports as u64).saturating_mul(40));
        let (base, factor, cost) = match kind {
            Kind::Restore => (2, 8, work / 32),
            Kind::Incremental => (24, 96, work / 2),
            Kind::Replay => (24, 128, work),
            Kind::Check => (32, 160, work.saturating_mul(2)),
        };
        let memory = (base * MIB)
            .saturating_add(bytes.saturating_mul(factor))
            .saturating_add(imports.saturating_mul(if kind == Kind::Restore {
                512
            } else {
                32 << 10
            }));
        Self {
            kind,
            cost: cost.saturating_add(100),
            memory,
        }
    }
}

// At most logarithmically many full updates. Clamp per-class ratios so that
// an atypically slow proof cannot eclipse the rest of the graph indefinitely.
#[derive(Default, Clone, Copy)]
struct Samples {
    count: usize,
    ratio: u64,
}

impl Samples {
    fn record(&mut self, task: Task, elapsed: Duration) {
        let observed = elapsed.as_micros().saturating_mul(1024) / task.cost as u128;
        self.ratio += observed.clamp(128, 8192) as u64;
        self.count += 1;
    }

    fn predict(&self, task: Task) -> u64 {
        // Four prior observations prevent early tiny modules dominating.
        task.cost.saturating_mul(self.ratio + 4096) / (1024 * (self.count as u64 + 4))
    }
}

type Rank = (Reverse<u64>, Reverse<usize>, usize);

pub(super) struct Queue {
    tasks: Vec<Task>,
    rank: Vec<Rank>,
    ready: BTreeSet<Rank>,
    samples: [Samples; 4],
    deferred: Option<(usize, usize)>,
    pub(super) peak: usize,
}

impl Queue {
    pub(super) fn new(plan: &Plan, tasks: Vec<Task>) -> Self {
        let mut result = Self {
            rank: vec![(Reverse(0), Reverse(0), 0); tasks.len()],
            tasks,
            ready: BTreeSet::new(),
            samples: Default::default(),
            deferred: None,
            peak: 0,
        };
        result.recompute(plan);
        for &i in &plan.order {
            if plan.indegrees[i] == 0 {
                result.insert(i);
            }
        }
        result
    }

    fn recompute(&mut self, plan: &Plan) {
        for &i in plan.order.iter().rev() {
            let task = self.tasks[i];
            let own = self.samples[task.kind as usize].predict(task);
            let tail = plan.children[i]
                .iter()
                .map(|&j| {
                    let (Reverse(cost), _, _) = self.rank[j];
                    cost
                })
                .max()
                .unwrap_or(0);
            self.rank[i] = (
                Reverse(own.saturating_add(tail)),
                Reverse(plan.critical_height[i]),
                i,
            );
        }
        self.ready = self.ready.iter().map(|&(_, _, i)| self.rank[i]).collect();
    }

    pub(super) fn observe(
        &mut self,
        plan: &Plan,
        index: usize,
        elapsed: Duration,
        completed: usize,
    ) {
        let task = self.tasks[index];
        self.samples[task.kind as usize].record(task, elapsed);
        if completed >= 8 && completed.is_power_of_two() && completed < self.tasks.len() {
            self.recompute(plan);
        }
    }

    pub(super) fn insert(&mut self, index: usize) {
        self.ready.insert(self.rank[index]);
        self.peak = self.peak.max(self.ready.len());
    }

    pub(super) fn is_empty(&self) -> bool {
        self.ready.is_empty()
    }

    pub(super) fn take(&mut self, memory: &mut Memory) -> Option<usize> {
        let &(_, _, first) = self.ready.first()?;
        let available = memory.allowance()?;
        let fits = |i: usize| self.tasks[i].memory <= available;
        // Once bypassed, the oldest waiting large task has first refusal.
        // After one wave of smaller tasks, drain enough workers to run it.
        let next = match self.deferred {
            Some((i, _)) if fits(i) => i,
            Some((_, skips)) if skips >= memory.jobs => return None,
            _ => self.ready.iter().map(|&(_, _, i)| i).find(|&i| fits(i))?,
        };
        match &mut self.deferred {
            Some((i, _)) if *i == next => self.deferred = None,
            Some((_, count)) => *count += 1,
            None if next != first => self.deferred = Some((first, 1)),
            None => {}
        }
        self.ready.remove(&self.rank[next]);
        memory.claim(self.tasks[next].memory);
        Some(next)
    }

    pub(super) fn release(&self, memory: &mut Memory, index: usize) {
        memory.release(self.tasks[index].memory);
    }
}

/// A single instance is protected by the dispatch mutex. Decisions and
/// outstanding estimates change together even when a sample is unchanged.
pub(super) struct Memory {
    jobs: usize,
    target: usize,
    active: usize,
    predicted: usize,
    reflected: usize,
    sample: Option<Snapshot>,
    healthy: u8,
    pub(super) peak_process: usize,
    pub(super) reductions: usize,
    pub(super) recoveries: usize,
    pub(super) source: &'static str,
    pub(super) stalled: Option<Instant>,
}

impl Memory {
    pub(super) fn new(jobs: usize) -> Self {
        Self {
            jobs,
            target: jobs,
            active: 0,
            predicted: 0,
            reflected: 0,
            sample: None,
            healthy: 0,
            peak_process: 0,
            reductions: 0,
            recoveries: 0,
            source: "fallback",
            stalled: None,
        }
    }

    pub(super) fn refresh(&mut self, sample: Option<Snapshot>) {
        let Some(next) = sample else {
            self.source = "fallback";
            self.reflected = 0;
            self.sample = None;
            self.healthy = 0;
            return;
        };
        if self.sample.is_some_and(|s| s.sampled_at >= next.sampled_at) {
            return;
        }
        if let Some(bytes) = next.process {
            self.peak_process = self.peak_process.max(bytes);
        }
        // Growth visible in the process counter was already deducted from
        // system headroom. Credit only outstanding work, never past tasks.
        let previous = self.sample.and_then(|s| s.process);
        let growth = previous
            .zip(next.process)
            .map_or(0, |(a, b)| b.saturating_sub(a));
        self.reflected = self.reflected.saturating_add(growth).min(self.predicted);
        self.source = next.source;
        self.sample = Some(next);
        let free = next.spare.saturating_sub(self.predicted - self.reflected);
        if free < 128 * MIB || growth > next.spare / 2 {
            self.healthy = 0;
            let lower = self.target.div_ceil(2);
            self.reductions += usize::from(lower < self.target);
            self.target = lower;
        } else if free >= 256 * MIB {
            self.healthy = self.healthy.saturating_add(1);
            if self.healthy >= 2 && self.target < self.jobs {
                self.target += 1;
                self.recoveries += 1;
            }
        } else {
            self.healthy = 0;
        }
    }

    fn allowance(&self) -> Option<usize> {
        if self.active >= self.target {
            return None;
        }
        let spare = self.sample.map_or(512 * MIB, |s| s.spare);
        // Below the reserve even one new driver may exhaust the system.
        // Above it, a lone overestimate must never hold up the whole graph.
        if self.active == 0 && spare >= 32 * MIB {
            return Some(usize::MAX);
        }
        if spare < 32 * MIB {
            return None;
        }
        Some(spare.saturating_sub(self.predicted - self.reflected))
    }

    fn claim(&mut self, bytes: usize) {
        self.active += 1;
        self.predicted = self.predicted.saturating_add(bytes);
        self.stalled = None;
    }

    fn release(&mut self, bytes: usize) {
        self.active -= 1;
        self.predicted = self.predicted.saturating_sub(bytes);
        self.reflected = self.reflected.saturating_sub(bytes);
    }

    pub(super) fn exhausted(&mut self, now: Instant) -> bool {
        self.active == 0
            && now.duration_since(*self.stalled.get_or_insert(now)) >= Duration::from_secs(2)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::module_schedule::plan::prepare;

    fn sample(at: Instant, mib: usize, process: usize) -> Option<Snapshot> {
        Some(Snapshot {
            sampled_at: at,
            spare: mib * MIB,
            process: Some(process * MIB),
            source: "test",
        })
    }

    #[test]
    fn costly_two_step_chain_precedes_three_cheap_steps() {
        let imports: &[&[usize]] = &[&[], &[0], &[1], &[], &[3], &[4], &[], &[6]];
        let visible: &[&[usize]] = &[&[], &[0], &[0, 1], &[], &[3], &[3, 4], &[], &[6]];
        let plan = prepare(imports, visible).unwrap();
        let mut tasks = vec![Task::estimate(Kind::Check, 0, 0, 0); 8];
        let mut memory = Memory::new(2);
        let mut uniform = Queue::new(&plan, tasks.clone());
        assert_eq!(uniform.take(&mut memory), Some(0));
        uniform.release(&mut memory, 0);
        tasks[6].cost *= 6;
        tasks[7].cost *= 6;
        let mut weighted = Queue::new(&plan, tasks);
        assert_eq!(weighted.take(&mut memory), Some(6));
        assert_eq!(weighted.take(&mut memory), Some(0));
        assert_eq!(weighted.take(&mut memory), None);
        weighted.release(&mut memory, 6);
        weighted.insert(7);
        assert_eq!(weighted.take(&mut memory), Some(7));
    }

    #[test]
    fn observations_can_reorder_ready_work_without_changing_the_graph() {
        let rows: &[&[usize]] = &[&[], &[]];
        let plan = prepare(rows, rows).unwrap();
        let mut queue = Queue::new(
            &plan,
            vec![
                Task::estimate(Kind::Restore, 0, 0, 0),
                Task::estimate(Kind::Replay, 0, 0, 0),
            ],
        );
        for _ in 0..8 {
            queue.samples[Kind::Replay as usize].record(queue.tasks[1], Duration::from_secs(1));
        }
        queue.recompute(&plan);
        assert_eq!(queue.take(&mut Memory::new(1)), Some(1));
    }

    #[test]
    fn backfill_does_not_starve_a_large_job() {
        let rows = [&[] as &[usize]; 6];
        let plan = prepare(&rows, &rows).unwrap();
        let mut tasks = vec![Task::estimate(Kind::Check, 0, 0, 0); 6];
        tasks[0].memory = 500 * MIB;
        let mut queue = Queue::new(&plan, tasks);
        let mut memory = Memory::new(2);
        memory.claim(32 * MIB);
        for i in 1..=2 {
            assert_eq!(queue.take(&mut memory), Some(i));
            queue.release(&mut memory, i);
        }
        assert_eq!(queue.take(&mut memory), None);
        memory.release(32 * MIB);
        assert_eq!(queue.take(&mut memory), Some(0));
    }

    #[test]
    fn no_double_spending_or_double_debit_with_stale_process_samples() {
        let mut memory = Memory::new(8);
        let t = Instant::now();
        memory.refresh(sample(t, 600, 100));
        memory.claim(200 * MIB);
        memory.refresh(sample(t, 600, 100));
        assert_eq!(memory.allowance(), Some(400 * MIB));
        memory.refresh(sample(t + Duration::from_secs(1), 500, 200));
        assert_eq!(memory.allowance(), Some(400 * MIB));
        memory.release(200 * MIB);
        assert_eq!(memory.reflected, 0);
        memory.refresh(None);
        memory.claim(2 * MIB);
        assert_eq!(memory.allowance(), Some(510 * MIB));
    }

    #[test]
    fn pressure_shrinks_immediately_but_grows_only_after_stable_samples() {
        let mut memory = Memory::new(8);
        let t = Instant::now();
        let at = |i| t + Duration::from_secs(i);
        memory.refresh(sample(t, 0, 100));
        assert_eq!(memory.target, 4);
        assert_eq!(memory.allowance(), None);
        assert!(!memory.exhausted(t));
        assert!(memory.exhausted(at(2)));
        memory.refresh(sample(t, 0, 100));
        assert_eq!(memory.target, 4);
        memory.refresh(sample(at(3), 300, 100));
        assert_eq!(memory.target, 4);
        memory.refresh(sample(at(4), 500, 100));
        assert_eq!(memory.target, 5);
        for i in 5..12 {
            memory.refresh(sample(at(i), 500, 100));
        }
        assert_eq!(memory.target, 8);
        memory.claim(1);
        assert!(memory.stalled.is_none());
    }
}
