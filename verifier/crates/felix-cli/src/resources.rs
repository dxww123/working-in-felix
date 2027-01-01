//! Advisory memory samples. No OS queries or process creation on dispatch.
//! An absent or expired sample must never be interpreted as unlimited space.

#[cfg(any(target_os = "linux", test))]
mod linux;
#[cfg(windows)]
mod windows;

use std::sync::{mpsc, Arc, Mutex};
use std::time::{Duration, Instant};

const STALE: Duration = Duration::from_secs(3);

#[derive(Clone, Copy, Debug)]
pub(crate) struct Snapshot {
    pub spare: usize,
    pub process: Option<usize>,
    pub sampled_at: Instant,
    pub source: &'static str,
}

#[cfg(any(target_os = "linux", windows, test))]
impl Snapshot {
    // Both MemAvailable and cgroup or commit headroom already account for
    // Felix. The process figure is for tracking growth, not another debit.
    fn new(available: u64, limit: u64, process: Option<u64>, source: &'static str) -> Self {
        let headroom = (limit / 8).min(512 << 20);
        Self {
            spare: usize::try_from(available.saturating_sub(headroom)).unwrap_or(usize::MAX),
            process: process.and_then(|n| usize::try_from(n).ok()),
            sampled_at: Instant::now(),
            source,
        }
    }
}

type Latest = Arc<Mutex<Option<Snapshot>>>;

pub(crate) struct Probe {
    latest: Latest,
    stop: mpsc::Sender<()>,
    finished: Mutex<mpsc::Receiver<()>>,
}

impl Probe {
    pub(crate) fn start() -> Self {
        let latest = Latest::default();
        let (stop, shutdown) = mpsc::channel();
        let (finished, receiver) = mpsc::channel();
        let samples = Arc::clone(&latest);
        // Failure to spawn disconnects both channels, as does an unavailable
        // OS interface. Neither case prevents running the verifier.
        let _ = std::thread::Builder::new()
            .name("felix-memory".into())
            .spawn(move || {
                #[cfg(windows)]
                windows::watch(&samples, shutdown);
                #[cfg(target_os = "linux")]
                linux::watch(&samples, shutdown);
                #[cfg(not(any(windows, target_os = "linux")))]
                drop(shutdown);
                *samples.lock().unwrap() = None;
                drop(finished);
            });
        Self {
            latest,
            stop,
            finished: Mutex::new(receiver),
        }
    }

    pub(crate) fn snapshot(&self) -> Option<Snapshot> {
        self.latest
            .lock()
            .unwrap()
            .filter(|v| v.sampled_at.elapsed() < STALE)
    }
}

impl Drop for Probe {
    fn drop(&mut self) {
        // Give the helper time to exit, but never block verification on an
        // unresponsive system query, including during early cancellation.
        if self.stop.send(()).is_ok() {
            let _ = self
                .finished
                .get_mut()
                .unwrap()
                .recv_timeout(Duration::from_millis(200));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pressure_is_distinct_from_an_expired_or_missing_sample() {
        let probe = Probe {
            latest: Latest::default(),
            stop: mpsc::channel().0,
            finished: Mutex::new(mpsc::channel().1),
        };
        assert!(probe.snapshot().is_none());
        let mut value = Snapshot::new(10, 128, None, "test");
        *probe.latest.lock().unwrap() = Some(value);
        assert_eq!(probe.snapshot().unwrap().spare, 0);
        value.sampled_at -= STALE;
        *probe.latest.lock().unwrap() = Some(value);
        assert!(probe.snapshot().is_none());
        assert_eq!(Snapshot::new(100, 128, Some(25), "test").spare, 84);
        assert_eq!(
            Snapshot::new(1024 << 20, 8 << 30, None, "test").spare,
            512 << 20
        );
    }
}
