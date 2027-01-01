//! Explicit, per-call sampling of given-clause decisions. The trace contains
//! search observations only. No proof or scheduling decision depends on it.
mod json;
#[cfg(test)]
mod tests;
pub use crate::clause_features::Candidate;
use std::cell::RefCell;

/// Zero interval or zero limit collects only strategy summaries. Otherwise
/// sample selections 0, every, 2*every, ... in each strategy. The row limit
/// applies to the entire observed call, including portfolio workers.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Sampling {
    pub every: usize,
    pub limit: usize,
    pub alternatives: usize,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Trace {
    pub sampling: Sampling,
    pub selections: usize,
    pub sampled: usize,
    pub truncated: bool,
    pub strategies: Vec<Strategy>,
    pub probes: Vec<Probe>,
    pub rows: Vec<Row>,
}

thread_local! {
    static CURRENT: RefCell<Option<Trace>> = const { RefCell::new(None) };
}

/// Collect only this invocation. Nested observations and panics restore the
/// enclosing scope. The ordinary pass observer can be used independently.
pub fn observe<T>(sampling: Sampling, f: impl FnOnce() -> T) -> (T, Trace) {
    struct Restore(Option<Trace>);
    impl Drop for Restore {
        fn drop(&mut self) {
            CURRENT.set(self.0.take());
        }
    }
    let _restore = Restore(CURRENT.replace(Some(Trace {
        sampling,
        ..Trace::default()
    })));
    let value = f();
    (value, CURRENT.take().unwrap_or_default())
}

/// A specialized attempt without a given-clause queue. Interleave probes
/// with strategy records by their position before strategy after_strategies.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Probe {
    pub index: usize,
    pub after_strategies: usize,
    pub engine: &'static str,
    pub tier: usize,
    pub input_count: usize,
    pub remaining_before: usize,
    pub remaining_after: usize,
    pub cap: Option<usize>,
    pub reported: Option<usize>,
    pub generated: Option<usize>,
    pub result: &'static str,
}

pub(crate) fn record_probe(mut probe: Probe) {
    CURRENT.with_borrow_mut(|slot| {
        if let Some(trace) = slot {
            probe.index = trace.probes.len();
            probe.after_strategies = trace.strategies.len();
            trace.probes.push(probe);
        }
    });
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Strategy {
    pub index: usize,
    pub engine: &'static str,
    pub tier: usize,
    pub input_count: usize,
    pub cap: usize,
    pub clause_limit: usize,
    pub work: usize,
    pub generated: usize,
    pub selections: usize,
    pub result: &'static str,
    pub specification: Specification,
    /// Sorted unique arena `ClauseId`s in the backward refutation DAG when
    /// `result == "refutation_candidate"` (empty otherwise).
    pub used_clauses: Vec<u32>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Specification(pub Vec<(&'static str, Parameter)>);

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Parameter {
    Flag(bool),
    Count(usize),
    Name(&'static str),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Row {
    pub strategy: usize,
    pub step: usize,
    pub queue: &'static str,
    pub active: usize,
    pub passive: usize,
    pub work_before: usize,
    pub work: usize,
    pub generated: usize,
    pub given: Candidate,
    pub alternatives: Vec<Candidate>,
    pub activated: Option<u32>,
    pub result: &'static str,
}

/// A worker builds an isolated, bounded trace. Join appends that trace in
/// dispatch order. Scheduling the second worker first cannot let it steal
/// the row limit, change strategy indices, or leak data into another call.
pub(crate) fn in_worker<T>(f: impl FnOnce() -> T) -> impl FnOnce() -> (T, Option<Trace>) {
    let active = sampling().map(|(mut sampling, room)| {
        // Later workers should not rebuild discarded rows once earlier
        // strategy groups have already filled the call's quota.
        sampling.limit = room;
        sampling
    });
    move || match active {
        None => (f(), None),
        Some(sampling) => {
            let (result, trace) = observe(sampling, f);
            (result, Some(trace))
        }
    }
}

pub(crate) fn join<T>((result, worker): (T, Option<Trace>)) -> T {
    if let Some(worker) = worker {
        CURRENT.with_borrow_mut(|t| {
            if let Some(trace) = t {
                trace.append(worker);
            }
        });
    }
    result
}

impl Trace {
    fn append(&mut self, mut worker: Trace) {
        let offset = self.strategies.len();
        let denied = self.sampling.every != 0
            && self.sampling.limit != 0
            && worker.sampling.limit == 0
            && worker.selections != 0;
        for strategy in &mut worker.strategies {
            strategy.index += offset;
        }
        for probe in &mut worker.probes {
            probe.index += self.probes.len();
            probe.after_strategies += offset;
        }
        self.selections = self.selections.saturating_add(worker.selections);
        self.strategies.append(&mut worker.strategies);
        self.probes.append(&mut worker.probes);
        self.append_rows(worker.rows, offset, worker.truncated || denied);
    }

    fn append_rows(&mut self, mut rows: Vec<Row>, offset: usize, truncated: bool) {
        let room = self.sampling.limit.saturating_sub(self.rows.len());
        self.truncated |= truncated || rows.len() > room;
        rows.truncate(room);
        for row in &mut rows {
            row.strategy += offset;
        }
        self.rows.append(&mut rows);
        self.sampled = self.rows.len();
    }
}

pub(crate) fn sampling() -> Option<(Sampling, usize)> {
    CURRENT.with_borrow(|t| {
        t.as_ref()
            .map(|t| (t.sampling, t.sampling.limit.saturating_sub(t.rows.len())))
    })
}

pub(crate) fn record(mut strategy: Strategy, rows: Vec<Row>, truncated: bool) {
    CURRENT.with_borrow_mut(|t| {
        let Some(trace) = t else {
            return;
        };
        strategy.index = trace.strategies.len();
        trace.selections = trace.selections.saturating_add(strategy.selections);
        trace.append_rows(rows, strategy.index, truncated);
        trace.strategies.push(strategy);
    });
}
