//! Query language-independent counters in one hidden helper per verification.
//! The helper exits on parent loss, and its owner can stop it even if WMI hangs.
use super::{mpsc, Arc, Duration, Instant, Latest, Snapshot, STALE};
use std::io::{BufRead, BufReader, Read};
use std::os::windows::process::CommandExt;
use std::process::{Child, Command, Stdio};

const SCRIPT: &str = r#"
$ErrorActionPreference = 'Stop'
$parent = [System.Diagnostics.Process]::GetProcessById($env:FELIX_MONITORED_PID)
$query = [WmiSearcher]'SELECT AvailableBytes,CommitLimit,CommittedBytes FROM Win32_PerfRawData_PerfOS_Memory'
while (!$parent.HasExited) {
    foreach ($v in $query.Get()) {
        $parent.Refresh()
        [Console]::WriteLine(('{0} {1} {2} {3}' -f $v.AvailableBytes,$v.CommitLimit,$v.CommittedBytes,$parent.PrivateMemorySize64))
    }
    if ($parent.WaitForExit(1000)) { break }
}
"#;

fn launch() -> std::io::Result<Child> {
    // Resolve the OS's SystemRoot link directly. Never search PATH, the
    // project directory, or a caller-supplied PowerShell module directory.
    let system = std::fs::canonicalize(r"\\?\GLOBALROOT\SystemRoot\System32")?;
    Command::new(system.join(r"WindowsPowerShell\v1.0\powershell.exe"))
        .current_dir(system)
        .args([
            "-NoLogo",
            "-NoProfile",
            "-NonInteractive",
            "-Command",
            SCRIPT,
        ])
        .env_remove("PSModulePath")
        .env("FELIX_MONITORED_PID", std::process::id().to_string())
        .creation_flags(0x0800_0000) // CREATE_NO_WINDOW
        .stdin(Stdio::null())
        .stderr(Stdio::null())
        .stdout(Stdio::piped())
        .spawn()
}

fn parse(line: &str) -> Option<Snapshot> {
    let mut fields = line.split_ascii_whitespace();
    let available: u64 = fields.next()?.parse().ok()?;
    let limit: u64 = fields.next()?.parse().ok()?;
    let committed = fields.next()?.parse().ok()?;
    let process = fields.next()?.parse().ok()?;
    if limit == 0 || fields.next().is_some() {
        return None;
    }
    Some(Snapshot::new(
        available.min(limit.saturating_sub(committed)),
        limit,
        Some(process),
        "windows-wmi",
    ))
}

fn read_samples(pipe: impl Read, latest: Latest) {
    let mut reader = BufReader::new(pipe);
    let mut line = String::new();
    loop {
        line.clear();
        if reader.by_ref().take(96).read_line(&mut line).is_err() || !line.ends_with('\n') {
            break;
        }
        let Some(sample) = parse(&line) else { break };
        *latest.lock().unwrap() = Some(sample);
    }
}

pub(super) fn watch(latest: &Latest, stop: mpsc::Receiver<()>) {
    if stop.try_recv() != Err(mpsc::TryRecvError::Empty) {
        return;
    }
    let Ok(mut child) = launch() else { return };
    let stdout = child.stdout.take().unwrap();
    let samples = Arc::clone(latest);
    let reader = std::thread::Builder::new()
        .name("felix-memory-pipe".into())
        .spawn(move || read_samples(stdout, samples));
    if let Ok(reader) = &reader {
        let start = Instant::now();
        while stop.recv_timeout(Duration::from_millis(500)) == Err(mpsc::RecvTimeoutError::Timeout)
        {
            let last = latest.lock().unwrap().map_or(start, |s| s.sampled_at);
            if reader.is_finished() || last.elapsed() >= STALE {
                break;
            }
        }
    }
    let _ = child.kill();
    let _ = child.wait();
    if let Ok(reader) = reader {
        let _ = reader.join();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn commit_headroom_and_available_memory_both_constrain_dispatch() {
        let v = parse("200 800 640 72\r\n").unwrap();
        assert_eq!((v.spare, v.process), (60, Some(72)));
        assert_eq!(parse("150 800 600 72").unwrap().spare, 50);
        assert_eq!(parse("200 800 900 72").unwrap().spare, 0);
        for invalid in ["10 20", "1 2 x 4", "1 0 3 4", "1 2 3 4 5"] {
            assert!(parse(invalid).is_none());
        }
    }

    #[test]
    fn reader_rejects_incomplete_and_overlong_lines() {
        let latest = Latest::default();
        read_samples(&b"1 2 3 4"[..], Arc::clone(&latest));
        assert!(latest.lock().unwrap().is_none());
        let data = format!("1 2 3 4{}\n1 2 3 4\n", " ".repeat(96));
        read_samples(data.as_bytes(), Arc::clone(&latest));
        assert!(latest.lock().unwrap().is_none());
    }
}
