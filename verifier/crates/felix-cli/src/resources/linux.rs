use super::Snapshot;
use std::path::{Component, Path};

fn kib(data: &str, key: &str) -> Option<u64> {
    let mut fields = data
        .lines()
        .find_map(|line| line.strip_prefix(key))?
        .split_ascii_whitespace();
    let value: u64 = fields.next()?.parse().ok()?;
    (fields.next()? == "kB").then_some(())?;
    value.checked_mul(1024)
}

// A child can report "max" even when its parent is tightly constrained.
// Read current usage at the same level as each applicable limit.
fn constrain(
    mut available: u64,
    mut total: u64,
    membership: &str,
    read: impl Fn(&Path) -> Option<String>,
) -> Option<Snapshot> {
    let mut source = "linux-proc";
    for entry in membership.lines() {
        let mut fields = entry.splitn(3, ':');
        let id = fields.next()?;
        let controllers = fields.next()?;
        let (base, cap, usage) = if id == "0" && controllers.is_empty() {
            ("/sys/fs/cgroup", "memory.max", "memory.current")
        } else if controllers.split(',').any(|name| name == "memory") {
            (
                "/sys/fs/cgroup/memory",
                "memory.limit_in_bytes",
                "memory.usage_in_bytes",
            )
        } else {
            continue;
        };
        let path = Path::new(fields.next()?.strip_prefix('/')?);
        if !path.components().all(|c| matches!(c, Component::Normal(_))) {
            return None;
        }
        for ancestor in path.ancestors() {
            let dir = Path::new(base).join(ancestor);
            let Some(raw) = read(&dir.join(cap)) else {
                // Root cgroup v2 has no memory.max. A missing controller
                // elsewhere can also be legitimate when disabled, provided
                // this really is an accessible v2 hierarchy. For an unknown
                // mount layout fall back rather than budgeting the host.
                if id == "0" && read(&dir.join("cgroup.controllers")).is_some() {
                    continue;
                }
                return None;
            };
            if raw.trim() == "max" {
                continue;
            }
            let limit: u64 = raw.trim().parse().ok()?;
            let used = read(&dir.join(usage))?.trim().parse().ok()?;
            available = available.min(limit.saturating_sub(used));
            total = total.min(limit);
            source = "linux-cgroup";
        }
    }
    let rss = read(Path::new("/proc/self/status")).and_then(|data| kib(&data, "VmRSS:"));
    Some(Snapshot::new(available, total, rss, source))
}

fn sample(read: impl Fn(&Path) -> Option<String>) -> Option<Snapshot> {
    let info = read(Path::new("/proc/meminfo"))?;
    let mut available = kib(&info, "MemAvailable:")?;
    // Linux's nominal commit limit is binding only in strict overcommit mode.
    if read(Path::new("/proc/sys/vm/overcommit_memory")).is_some_and(|v| v.trim() == "2") {
        available =
            available.min(kib(&info, "CommitLimit:")?.saturating_sub(kib(&info, "Committed_AS:")?));
    }
    constrain(
        available,
        kib(&info, "MemTotal:")?,
        &read(Path::new("/proc/self/cgroup"))?,
        read,
    )
}

#[cfg(target_os = "linux")]
pub(super) fn watch(latest: &super::Latest, stop: super::mpsc::Receiver<()>) {
    loop {
        let reading = sample(|path| std::fs::read_to_string(path).ok());
        *latest.lock().unwrap() = reading;
        if stop.recv_timeout(super::Duration::from_secs(1))
            != Err(super::mpsc::RecvTimeoutError::Timeout)
        {
            return;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ancestor_pressure_and_rss_use_distinct_counters() {
        let v = sample(|path| {
            Some(
                match path.to_string_lossy().replace('\\', "/").as_str() {
                    "/proc/meminfo" => "MemAvailable: 3000 kB\nMemTotal: 4000 kB",
                    "/proc/self/status" => "VmRSS: 4 kB",
                    "/proc/self/cgroup" => "0::/parent/child\n",
                    "/sys/fs/cgroup/parent/child/memory.max" => "max",
                    "/sys/fs/cgroup/parent/memory.max" => "80000",
                    "/sys/fs/cgroup/parent/memory.current" => "60000",
                    "/sys/fs/cgroup/cgroup.controllers" => "cpu memory",
                    _ => return None,
                }
                .into(),
            )
        })
        .unwrap();
        assert_eq!(
            (v.spare, v.process, v.source),
            (10000, Some(4096), "linux-cgroup")
        );
    }

    #[test]
    fn v1_exhaustion_and_missing_usage_do_not_simulate_free_memory() {
        let v = constrain(100, 100, "2:cpu,memory:/", |path| {
            Some(
                if path.ends_with("memory.limit_in_bytes") {
                    "90"
                } else {
                    "92"
                }
                .into(),
            )
        })
        .unwrap();
        assert_eq!(v.spare, 0);
        assert!(constrain(100, 100, "0::/", |path| path
            .ends_with("memory.max")
            .then(|| "80".into()))
        .is_none());
        assert!(constrain(100, 100, "0::/../escape", |_| None).is_none());
        assert!(constrain(100, 100, "0::/unknown", |_| None).is_none());
        assert!(kib("VmRSS: 9999999999999999999 kB", "VmRSS:").is_none());
    }

    #[test]
    fn strict_commit_is_binding_but_ordinary_overcommit_is_not() {
        let with_mode = |mode: &str| {
            sample(|path| {
                let data = match path.to_str()? {
                    "/proc/meminfo" => "MemAvailable: 200 kB\nMemTotal: 800 kB\nCommitLimit: 800 kB\nCommitted_AS: 650 kB",
                    "/proc/sys/vm/overcommit_memory" => mode,
                    "/proc/self/cgroup" => "",
                    _ => return None,
                };
                Some(data.to_owned())
            }).unwrap().spare
        };
        assert_eq!(with_mode("2"), 50 * 1024);
        assert_eq!(with_mode("0"), 100 * 1024);
    }
}
