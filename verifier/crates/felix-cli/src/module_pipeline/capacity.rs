//! Byte credits for the pending diagnostic queue, shared by one verification.
//! A worker has no credits until a proof needs an unresolved ATP diagnostic.
use felix_checking::declaration::{AtpBudget, AtpLimits, AtpReservation};
use felix_checking::CheckingError;
use std::collections::{HashMap, VecDeque};
use std::sync::{Arc, Condvar, Mutex, OnceLock};
use std::time::{Duration, Instant};

pub(crate) struct CapacityConfig {
    limits: AtpLimits,
    explicit: Option<usize>,
}

impl CapacityConfig {
    pub fn configured() -> Result<Self, String> {
        fn setting(key: &str) -> Result<Option<usize>, String> {
            std::env::var_os(key)
                .map(|s| {
                    s.to_str()
                        .and_then(|v| v.parse().ok())
                        .filter(|n| *n > 0)
                        .ok_or_else(|| format!("{key} must be a positive integer"))
                })
                .transpose()
        }
        let defaults = AtpLimits::default();
        let limits = AtpLimits {
            requests: setting("FELIX_ATP_MODULE_REQUESTS")?.unwrap_or(defaults.requests),
            bytes: setting("FELIX_ATP_MODULE_BYTES")?.unwrap_or(defaults.bytes),
        };
        Self::new(limits, setting("FELIX_ATP_TOTAL_BYTES")?)
    }

    fn new(limits: AtpLimits, explicit: Option<usize>) -> Result<Self, String> {
        if explicit.is_some_and(|total| total < limits.bytes) {
            return Err("FELIX_ATP_TOTAL_BYTES must accommodate FELIX_ATP_MODULE_BYTES".into());
        }
        Ok(Self { limits, explicit })
    }

    fn budget(&self, jobs: usize, spare: Option<usize>) -> (usize, &'static str) {
        let module = self.limits.bytes;
        let total = self.explicit.unwrap_or_else(|| {
            let target = spare.map_or(512 << 20, |n| n / 8);
            target.clamp(module, module.saturating_mul(jobs.max(1)))
        });
        let source = match (self.explicit, spare) {
            (Some(_), _) => "explicit",
            (_, Some(_)) => "auto",
            _ => "fallback",
        };
        (total, source)
    }

    pub fn build(self, jobs: usize, probe: Option<Arc<crate::resources::Probe>>) -> Arc<Capacity> {
        let pool = Arc::new(Capacity {
            limits: self.limits,
            budget: OnceLock::new(),
            config: self,
            jobs,
            probe,
            usage: Mutex::default(),
            changed: Condvar::new(),
        });
        // Use a startup sample if one is already available. Never delay a
        // hot hit waiting for a platform helper to start.
        if let Some(sample) = pool.probe.as_ref().and_then(|p| p.snapshot()) {
            pool.budget
                .get_or_init(|| pool.config.budget(jobs, Some(sample.spare)));
        }
        pool
    }
}

pub(crate) struct Capacity {
    pub(super) limits: AtpLimits,
    budget: OnceLock<(usize, &'static str)>,
    config: CapacityConfig,
    jobs: usize,
    probe: Option<Arc<crate::resources::Probe>>,
    usage: Mutex<Usage>,
    changed: Condvar,
}

#[derive(Default)]
struct Usage {
    // Includes short-lived construction allowances as well as retained text.
    held: HashMap<usize, usize>,
    reserved: usize,
    queued: usize,
    protected: Option<usize>,
    waiting: VecDeque<usize>,
    peak_reserved: usize,
    peak_queued: usize,
    waits: usize,
    waited: Duration,
}

impl Usage {
    fn bytes(&self, id: usize) -> usize {
        self.held.get(&id).copied().unwrap_or(0)
    }

    /// One active worker can always grow up to its full module limit M.
    /// Everyone else's aggregate credits (including staged text) fit in B-M.
    /// No worker awaits the release of its own existing snapshots.
    fn grant(&self, id: usize, bound: usize, pool: &Capacity) -> Option<usize> {
        let module = pool.limits.bytes;
        let (total, _) = pool.budget();
        let bytes = bound.min(module - self.bytes(id));
        let allowed = match self.protected {
            None => self.waiting.front().is_none_or(|next| *next == id),
            Some(p) if p == id => true,
            Some(p) => bytes <= (total - module) - (self.reserved - self.bytes(p)),
        };
        (allowed || bytes == 0).then_some(bytes)
    }

    fn acquire(&mut self, id: usize, bytes: usize) {
        if bytes > 0 {
            self.protected.get_or_insert(id);
            *self.held.entry(id).or_default() += bytes;
            self.reserved += bytes;
            self.peak_reserved = self.peak_reserved.max(self.reserved);
        }
    }

    fn release(&mut self, id: usize, bytes: usize) {
        if bytes > 0 {
            self.reserved -= bytes;
            let live = self.held.get_mut(&id).expect("active ATP lease");
            *live -= bytes;
            if *live == 0 {
                self.held.remove(&id);
                if self.protected == Some(id) {
                    self.protected = None;
                }
            }
        }
    }
}

impl Capacity {
    /// If the first sample arrived late, freeze the hard limit no later
    /// than the very first request. Never take credits back from a worker.
    fn budget(&self) -> (usize, &'static str) {
        *self.budget.get_or_init(|| {
            let spare = self
                .probe
                .as_ref()
                .and_then(|p| p.snapshot())
                .map(|s| s.spare);
            self.config.budget(self.jobs, spare)
        })
    }

    pub(super) fn module(
        self: &Arc<Self>,
        id: usize,
        on_wait: impl Fn(bool) + Send + Sync + 'static,
    ) -> Arc<Account> {
        Arc::new(Account {
            id,
            pool: Arc::clone(self),
            on_wait: Box::new(on_wait),
        })
    }

    pub(super) fn report(&self) {
        let (total, source) = self.budget();
        let u = self.usage.lock().unwrap();
        diagnostic!(
            "[FELIX_PROFILE] ATP peak_reserved_bytes={} peak_batch_bytes={} waits={} remaining_bytes={} budget_bytes={} source={} peak_held_bytes={} wait_us={}",
            u.peak_reserved, u.peak_queued, u.waits, u.reserved, total, source, u.peak_queued, u.waited.as_micros()
        );
    }
}

pub(super) struct Account {
    id: usize,
    pool: Arc<Capacity>,
    on_wait: Box<dyn Fn(bool) + Send + Sync>,
}

impl std::fmt::Debug for Account {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Account")
            .field("id", &self.id)
            .finish_non_exhaustive()
    }
}

impl AtpBudget for Account {
    fn reserve(self: Arc<Self>, bound: usize) -> Box<dyn AtpReservation> {
        let pool = &self.pool;
        let mut usage = pool.usage.lock().unwrap();
        let grant = |u: &Usage| u.grant(self.id, bound, pool);
        let mut waited = false;
        let bytes = if let Some(bytes) = grant(&usage) {
            bytes
        } else {
            // Trace callbacks may touch scheduler state. Never invoke them
            // while holding the capacity lock or with a dangling queue entry.
            drop(usage);
            (self.on_wait)(true);
            let start = Instant::now();
            usage = pool.usage.lock().unwrap();
            usage.waits += 1;
            usage.waiting.push_back(self.id);
            let bytes = loop {
                if let Some(bytes) = grant(&usage) {
                    break bytes;
                }
                usage = pool.changed.wait(usage).unwrap();
            };
            let index = usage.waiting.iter().position(|&id| id == self.id).unwrap();
            usage.waiting.remove(index);
            usage.waited += start.elapsed();
            waited = true;
            bytes
        };
        usage.acquire(self.id, bytes);
        drop(usage);
        let lease = Box::new(Reservation {
            account: self,
            bytes,
            queued: false,
        });
        if waited {
            (lease.account.on_wait)(false);
        }
        lease
    }
}

#[derive(Debug)]
struct Reservation {
    account: Arc<Account>,
    bytes: usize,
    queued: bool,
}

impl AtpReservation for Reservation {
    fn retain(&mut self, bytes: usize) -> Result<(), CheckingError> {
        assert!(!self.queued);
        let Account { pool, id, .. } = &*self.account;
        let mut u = pool.usage.lock().unwrap();
        if bytes > self.bytes {
            // A divergent snapshot may own extra text no longer visible
            // in this branch. Do not wait for the same worker to drop it.
            return Err(CheckingError::AtpLimitExceeded {
                resource: "module ATP bytes",
                requested: (u.bytes(*id) - self.bytes).saturating_add(bytes),
                limit: pool.limits.bytes,
            });
        }
        let returned = self.bytes - bytes;
        u.release(*id, returned);
        u.queued += bytes;
        u.peak_queued = u.peak_queued.max(u.queued);
        self.bytes = bytes;
        self.queued = true;
        drop(u);
        if returned > 0 {
            pool.changed.notify_all();
        }
        Ok(())
    }
}

impl Drop for Reservation {
    fn drop(&mut self) {
        if self.bytes > 0 {
            let Account { pool, id, .. } = &*self.account;
            let mut u = pool.usage.lock().unwrap();
            if self.queued {
                u.queued -= self.bytes;
            }
            u.release(*id, self.bytes);
            drop(u);
            pool.changed.notify_all();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::mpsc;
    const TIMEOUT: Duration = Duration::from_secs(10);

    fn config(bytes: usize, total: Option<usize>) -> Result<CapacityConfig, String> {
        CapacityConfig::new(
            AtpLimits {
                requests: 32,
                bytes,
            },
            total,
        )
    }

    fn idle(pool: &Capacity) {
        let u = pool.usage.lock().unwrap();
        assert_eq!((u.queued, u.reserved, u.protected), (0, 0, None));
        assert!(u.waiting.is_empty() && u.held.is_empty());
        assert!(u.peak_queued <= u.peak_reserved && u.peak_reserved <= pool.budget().0);
    }

    #[test]
    fn total_is_bounded_and_explicit_values_win() {
        let m = 128 << 20;
        let configured = |jobs, spare| config(m, None).unwrap().budget(jobs, spare).0;
        assert_eq!(configured(1, Some(usize::MAX)), m);
        assert_eq!(configured(32, Some(0)), m);
        assert_eq!(configured(32, None), 512 << 20);
        assert_eq!(configured(32, Some(m * 16)), 2 * m);
        assert_eq!(configured(usize::MAX, Some(usize::MAX)), usize::MAX / 8);
        assert_eq!(
            config(20, Some(42)).unwrap().budget(1, Some(0)),
            (42, "explicit")
        );
        assert!(config(m, Some(m - 1)).is_err());
    }

    #[test]
    fn all_small_valid_states_keep_one_completion_possible() {
        for m in 1..=4 {
            for total in m..=3 * m {
                let pool = config(m, Some(total)).unwrap().build(3, None);
                for primary in 1..=m {
                    for a in 0..=m {
                        for b in 0..=m {
                            if a + b > total - m {
                                continue;
                            }
                            let mut u = Usage::default();
                            u.acquire(0, primary);
                            u.acquire(1, a);
                            u.acquire(2, b);
                            assert_eq!(u.grant(0, m, &pool), Some(m - primary));
                            for id in 0..3 {
                                for request in 1..=m {
                                    let before = u.bytes(id);
                                    if let Some(allowed) = u.grant(id, request, &pool) {
                                        u.acquire(id, allowed);
                                        assert!(u.bytes(id) <= m);
                                        assert!(u.reserved - u.bytes(0) <= total - m);
                                        assert!(u.reserved <= total);
                                        u.release(id, allowed);
                                        assert_eq!(before, u.bytes(id));
                                    }
                                }
                            }
                            u.release(0, primary);
                            u.waiting.extend([2, 1]);
                            assert_eq!(u.grant(2, m, &pool), Some(m - b));
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn eight_competing_workers_can_all_grow_twice() {
        // Scale MiB to single bytes. Eight simultaneous 64-byte holdings
        // would strand every worker before the second growth.
        let pool = config(128, Some(512)).unwrap().build(8, None);
        let (started, first) = mpsc::channel();
        let (done, finished) = mpsc::channel();
        let mut workers = Vec::new();
        for id in 0..8 {
            let account = pool.module(id, |_| {});
            let (advance, next) = mpsc::channel();
            let started = started.clone();
            let done = done.clone();
            workers.push((
                advance,
                std::thread::spawn(move || {
                    let mut a = account.clone().reserve(64);
                    a.retain(64).unwrap();
                    started.send(()).unwrap();
                    next.recv_timeout(TIMEOUT).unwrap();
                    let mut b = account.reserve(64);
                    b.retain(64).unwrap();
                    drop((a, b));
                    done.send(()).unwrap();
                }),
            ));
        }
        for _ in 0..7 {
            first.recv_timeout(TIMEOUT).unwrap();
        }
        assert_eq!(pool.usage.lock().unwrap().reserved, 448);
        for (tx, _) in &workers {
            tx.send(()).unwrap();
        }
        for _ in 0..8 {
            finished.recv_timeout(TIMEOUT).unwrap();
        }
        for (_, worker) in workers {
            worker.join().unwrap();
        }
        idle(&pool);
    }

    #[test]
    fn one_module_budget_waits_and_recovers_from_unwind() {
        let pool = config(128, Some(128)).unwrap().build(4, None);
        let first = pool.module(0, |_| {});
        let mut pending = first.clone().reserve(128);
        pending.retain(12).unwrap();
        assert_eq!(pool.usage.lock().unwrap().reserved, 12);
        // Simulate a divergent snapshot that no longer sees these 12 bytes.
        let mut staging = first.reserve(128);
        assert!(matches!(
            staging.retain(117),
            Err(CheckingError::AtpLimitExceeded { requested: 129, .. })
        ));
        let (tx, rx) = mpsc::channel();
        let second = pool.module(1, move |waiting| tx.send(waiting).unwrap());
        let worker = std::thread::spawn(move || {
            let mut lease = second.clone().reserve(32);
            lease.retain(17).unwrap();
        });
        assert!(rx.recv_timeout(TIMEOUT).unwrap());
        let cancelled = std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || {
            let _in_flight = (pending, staging);
            panic!("simulated cancelled module")
        }));
        assert!(cancelled.is_err());
        assert!(!rx.recv_timeout(TIMEOUT).unwrap());
        worker.join().unwrap();
        let u = pool.usage.lock().unwrap();
        assert_eq!(u.waits, 1);
        assert_eq!(u.peak_queued, 17);
        drop(u);
        idle(&pool);
    }
}
