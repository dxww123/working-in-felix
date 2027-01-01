//! Optional per-run timeline. No event I/O or shared trace lock in the
//! timed worker loop. Only a single worker owns each active module.
use super::plan::Plan;
use std::sync::Mutex;
use std::time::{Duration, Instant};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Phase {
    Ready,
    Restore,
    Parse,
    Merge,
    Prefix,
    Check,
    Capacity,
    Finish,
    Publish,
    Done,
}

#[derive(Default)]
pub(crate) struct Timeline {
    start: Option<Instant>,
    events: Vec<Mutex<Vec<(Phase, Duration)>>>,
}

impl Timeline {
    pub(crate) fn new(count: usize, enabled: bool) -> Self {
        if !enabled {
            return Self::default();
        }
        Self {
            start: Some(Instant::now()),
            events: (0..count).map(|_| Mutex::default()).collect(),
        }
    }

    pub(crate) fn mark(&self, index: usize, phase: Phase) {
        if let Some(start) = self.start {
            self.events[index]
                .lock()
                .unwrap()
                .push((phase, start.elapsed()));
        }
    }

    pub(super) fn report(&self, plan: &Plan, profile: &Summary, name: impl Fn(usize) -> String) {
        if self.start.is_none() {
            return;
        }
        let mut checks = Vec::new();
        let mut chain = vec![Duration::ZERO; self.events.len()];
        let mut next = vec![None; self.events.len()];
        let mut longest_wait = (Duration::ZERO, 0);
        let mut work = Duration::ZERO;
        let mut capacity = Duration::ZERO;
        let mut check = Duration::ZERO;
        for &i in plan.order.iter().rev() {
            let row = self.events[i].lock().unwrap();
            let mut own = Duration::ZERO;
            for pair in row.windows(2) {
                let (phase, time) = pair[0];
                let end = pair[1].1;
                let delta = end - time;
                match phase {
                    Phase::Ready => longest_wait = longest_wait.max((delta, i)),
                    Phase::Capacity => capacity += delta,
                    _ => {
                        own += delta;
                        if phase == Phase::Check {
                            check += delta;
                            checks.extend([(time, 1isize), (end, -1)]);
                        }
                    }
                }
            }
            work += own;
            next[i] = plan.children[i].iter().copied().max_by_key(|&j| chain[j]);
            chain[i] = own + next[i].map_or(Duration::ZERO, |j| chain[j]);
            let phases = row
                .iter()
                .map(|(p, t)| format!("{p:?}={}", t.as_micros()))
                .collect::<Vec<_>>()
                .join(" ");
            diagnostic!(
                "[FELIX_PROFILE] timeline_us id={i} {phases} path={}",
                name(i)
            );
        }
        let peak = peak_checking(&mut checks);
        let start = (0..chain.len()).max_by_key(|&i| chain[i]);
        let path = std::iter::successors(start, |&i| next[i])
            .map(|i| i.to_string())
            .collect::<Vec<_>>()
            .join(",");
        diagnostic!("[FELIX_PROFILE] scheduler peak_checking={peak} workers={} peak_ready={} dependency_wait_us={} dispatch_wait_us={} capacity_wait_us={} check_us={} work_us={} longest_ready_us={} longest_ready_id={} process_peak_sample_bytes={} source={} reductions={} recoveries={} critical_us={} critical_path={path}",
            profile.workers, profile.peak_ready, profile.dependencies.as_micros(),
            profile.resources.as_micros(), capacity.as_micros(), check.as_micros(), work.as_micros(),
            longest_wait.0.as_micros(), longest_wait.1, profile.peak_process, profile.source,
            profile.reductions, profile.recoveries,
            start.map_or(Duration::ZERO, |i| chain[i]).as_micros());
    }
}

#[derive(Default)]
pub(super) struct Summary {
    pub(super) workers: usize,
    pub(super) peak_ready: usize,
    pub(super) dependencies: Duration,
    pub(super) resources: Duration,
    pub(super) peak_process: usize,
    pub(super) source: &'static str,
    pub(super) reductions: usize,
    pub(super) recoveries: usize,
}

fn peak_checking(events: &mut [(Duration, isize)]) -> isize {
    // End events sort before simultaneous starts. Zero-duration checks
    // therefore can't manufacture an overlap.
    events.sort_unstable();
    let mut active = 0;
    let mut peak = 0;
    for &(_, delta) in events.iter() {
        active += delta;
        peak = peak.max(active);
    }
    debug_assert_eq!(active, 0);
    peak
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn waiting_for_text_capacity_is_not_checking() {
        let t = Duration::from_micros;
        let mut intervals = [
            (t(4), 1),
            (t(6), -1),
            (t(1), 1),
            (t(3), -1),
            (t(3), 1),
            (t(4), -1),
        ];
        assert_eq!(peak_checking(&mut intervals), 1);
        intervals[2].0 = t(1);
        intervals[3].0 = t(5);
        assert_eq!(peak_checking(&mut intervals), 2);
    }
}
