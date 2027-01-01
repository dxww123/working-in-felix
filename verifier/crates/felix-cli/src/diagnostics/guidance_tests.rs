//! Two real CLI processes share only the source graph and certificate store.
//! The optional advisor is injected in memory, never configured by the CLI.
use super::*;
use felix_checking::{
    guidance::{Advisor, Allocation, Guidance, ModelIdentity, ScheduleRequest},
    SolverConfig, VerificationPolicy,
};
use std::sync::{
    atomic::{AtomicUsize, Ordering},
    Arc,
};

const CHILD: &str = "FELIX_TEST_GUIDANCE_PHASE";
const ID: ModelIdentity = ModelIdentity {
    model: [0x71; 32],
    version: 17,
    configuration: [0x42; 32],
};

#[derive(Default)]
struct Observer(AtomicUsize);

impl Advisor for Observer {
    fn schedule(&self, _: &ScheduleRequest<'_>) -> Option<Vec<Allocation>> {
        self.0.fetch_add(1, Ordering::Relaxed);
        None
    }
}

fn check(policy: &VerificationPolicy) -> Report {
    let opts = parse_args_from([
        "root.tex",
        "--store",
        "cache",
        "--diagnostic-format=jsonl",
        "-j",
        "2",
    ])
    .unwrap()
    .unwrap();
    let mut report = Report::new(&opts, "verify", None);
    let code = verify(opts, &mut report, None, policy);
    assert_eq!(code, ExitCode::SUCCESS);
    assert!(report.authority.is_some_and(AuthoritySummary::is_clean));
    assert_eq!(report.checked_modules, 3);
    assert_eq!(report.certificate_errors, 0);
    assert!(report.snapshot.is_some() && report.source_graph_id.is_some());
    report
}

fn cold(report: &Report) {
    assert_eq!(report.module_hits, 0);
    assert_eq!(report.certificate_hits, 0);
    assert!(report.solver_searches >= 2);
    assert!(report.replay_calls > report.builtin_replay_calls);
}

fn exercise(restarted: bool) {
    let plain = VerificationPolicy::new(SolverConfig::enabled_default());
    assert!(plain.guidance().is_none());
    let guided = |id| {
        let observer = Arc::new(Observer::default());
        let policy = plain
            .clone()
            .with_guidance(Guidance::new(id, observer.clone()));
        let report = check(&policy);
        let calls = observer.0.load(Ordering::Relaxed) as u64;
        if report.solver_searches == 0 {
            assert_eq!(calls, 0);
        } else {
            assert!(calls >= report.solver_searches);
        }
        report
    };

    let first = guided(ID);
    if restarted {
        assert_eq!(first.module_hits, 3);
        assert_eq!(first.certificate_hits, 0);
        assert_eq!(first.solver_searches, 0);
        assert_eq!(first.proof_hits, 0);
        assert_eq!(first.replay_calls, first.builtin_replay_calls);
    } else {
        cold(&first);
    }
    // A separate adapter instance with the same identity reuses the graph.
    let warm = guided(ID);
    assert_eq!(warm.snapshot, first.snapshot);
    assert_eq!(warm.module_hits, 3);
    assert_eq!(warm.replay_calls, 0);
    assert_eq!(warm.solver_searches, 0);
    assert!(!Path::new("capture.bin").exists());
    if !restarted {
        return;
    }

    for id in [
        ModelIdentity { version: 18, ..ID },
        ModelIdentity {
            configuration: [8; 32],
            ..ID
        },
        ModelIdentity {
            model: [9; 32],
            ..ID
        },
    ] {
        let changed = guided(id);
        cold(&changed);
        assert_ne!(changed.snapshot, first.snapshot);
        assert_eq!(changed.source_graph_id, first.source_graph_id);
    }
    assert!(!Path::new("capture.bin").exists());
    let ordinary = check(&plain);
    cold(&ordinary);
    assert_ne!(ordinary.snapshot, first.snapshot);
    assert_eq!(ordinary.source_graph_id, first.source_graph_id);
    #[cfg(feature = "workload")]
    let capture = std::fs::read("capture.bin").unwrap();
    // Only the latest successful policy survives in each module's slot.
    // Switching back to the initial policy requires one new check.
    let rechecked = guided(ID);
    assert_eq!(rechecked.snapshot, first.snapshot);
    cold(&rechecked);
    let restored = guided(ID);
    assert_eq!(restored.module_hits, 3);
    assert_eq!(restored.certificate_hits, 0);
    assert_eq!(restored.solver_searches, 0);
    #[cfg(feature = "workload")]
    {
        assert!(capture.starts_with(b"FLXWRK01") && capture.len() > 8);
        assert_eq!(std::fs::read("capture.bin").unwrap(), capture);
    }
}

#[test]
fn guided_cache_policy_isolation() {
    if let Ok(phase) = std::env::var(CHILD) {
        return exercise(phase == "restart");
    }
    let dir = std::env::temp_dir().join(format!(
        "felix-guidance-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::create_dir(&dir).unwrap();
    for leaf in ["left", "right"] {
        let theorem = r"\begin{theorem}\label{need}
            For all $x$ we have $x\not\in\emptyset$. \end{theorem}
            \begin{proof} Follows by \auto. \end{proof}";
        std::fs::write(
            dir.join(format!("{leaf}.tex")),
            theorem.replace("need", leaf),
        )
        .unwrap();
    }
    std::fs::write(dir.join("root.tex"), "\\import{left}\n\\import{right}\n").unwrap();
    for phase in ["cold", "restart"] {
        let mut child = std::process::Command::new(std::env::current_exe().unwrap());
        for (key, _) in std::env::vars_os() {
            if key
                .to_string_lossy()
                .to_ascii_uppercase()
                .starts_with("FELIX_")
            {
                child.env_remove(key);
            }
        }
        let result = child
            .current_dir(&dir)
            .args([
                "--exact",
                "diagnostics::guidance_tests::guided_cache_policy_isolation",
                "--nocapture",
            ])
            .env(CHILD, phase)
            .env("FELIX_WORKLOAD_FILE", "capture.bin")
            .output()
            .unwrap();
        assert!(result.status.success(), "{result:?}");
        assert!(String::from_utf8_lossy(&result.stdout).contains("1 passed"));
        #[cfg(feature = "workload")]
        assert!(String::from_utf8_lossy(&result.stderr)
            .contains("FELIX_WORKLOAD_ERROR: FLXWRK01 cannot record guided searches"));
    }
    std::fs::remove_dir_all(dir).unwrap();
}
