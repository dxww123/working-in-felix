//! Shared parse-only and document export workers. Retain source order, but
//! drop each plan and AST on the worker as soon as its consumer is finished.
use super::*;
use diagnostics::{ParseFailure, Record};
use std::sync::{
    atomic::{AtomicUsize, Ordering},
    Mutex,
};

pub(super) fn batch<T: Send>(
    plans: impl IntoIterator<Item = PlannedModuleLexicon>,
    workers: usize,
    consume: impl Fn(usize, &PlannedModuleLexicon, Vec<felix_syntax::Block>) -> T + Sync,
) -> Vec<Result<T, ParseFailure>> {
    let slots: Vec<_> = plans
        .into_iter()
        .map(|plan| (Mutex::new(Some(plan)), Mutex::new(None)))
        .collect();
    let next = AtomicUsize::new(0);
    let progress = env_flag_enabled("FELIX_ELAB_PROGRESS");
    let count = slots.len();
    let worker = || loop {
        let idx = next.fetch_add(1, Ordering::Relaxed);
        let Some((input, output)) = slots.get(idx) else {
            break;
        };
        let plan = input.lock().unwrap().take().expect("unique parse job");
        let start = Instant::now();
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            diagnostics::parse(&plan).map(|blocks| consume(idx, &plan, blocks))
        }))
        .unwrap_or_else(|_| {
            Err((
                Failure::Failed,
                Box::new(Record {
                    code: "WORKER_PANIC",
                    phase: "parse",
                    message: format!("{}: parser worker panicked", plan.path().display()),
                    ..Default::default()
                }),
            ))
        });
        let ms = start.elapsed().as_millis();
        if progress && (ms >= 2000 || (idx + 1).is_multiple_of(500)) {
            diagnostic!(
                "[parse {}/{}] {} ({ms}ms)",
                idx + 1,
                count,
                clean_path_string(plan.path())
            );
        }
        *output.lock().unwrap() = Some(result);
    };
    std::thread::scope(|scope| {
        for n in 0..workers.max(1).min(count) {
            if std::thread::Builder::new()
                .stack_size(32 * 1024 * 1024)
                .spawn_scoped(scope, worker)
                .is_err()
            {
                if n == 0 {
                    worker();
                }
                break;
            }
        }
    });
    slots
        .into_iter()
        .map(|(_, result)| result.into_inner().unwrap().expect("completed parse job"))
        .collect()
}

/// Merge results in source order, independently of worker count or batch size.
/// Even after the first rejection, a later operational failure changes the exit
/// status. KEEP_GOING only controls the verbosity of ordinary rejections.
pub(super) struct Failures {
    kind: Option<Failure>,
    keep_going: bool,
}

impl Failures {
    pub(super) fn new() -> Self {
        Self {
            kind: None,
            keep_going: keep_going_enabled(),
        }
    }

    pub(super) fn kind(&self) -> Option<Failure> {
        self.kind
    }

    pub(super) fn record(&mut self, (kind, record): ParseFailure, emit: impl FnOnce(Record)) {
        self.merge(kind, || emit(*record));
    }

    // Unlike a parse failure, independent annotation errors can be
    // diagnosed together, in source order, up to the report's normal cap.
    pub(super) fn notation(&mut self, issues: Vec<Record>, emit: impl FnMut(Record)) {
        if !issues.is_empty() {
            Failure::Rejected.accumulate(&mut self.kind);
            issues.into_iter().for_each(emit);
        }
    }

    pub(super) fn merge(&mut self, kind: Failure, emit: impl FnOnce()) {
        if self.keep_going || self.kind.is_none() || kind == Failure::Failed {
            emit();
        }
        kind.accumulate(&mut self.kind);
    }
}

pub(super) fn count_blocks(
    plans: Vec<PlannedModuleLexicon>,
    workers: usize,
    report: &mut diagnostics::Report,
) -> Result<usize, Failure> {
    let mut total = 0;
    let mut failures = Failures::new();
    let results = batch(plans, workers, |owner, plan, blocks| {
        let text = report.captured()[owner].text();
        (blocks.len(), notation::lint(text, plan.scan(), &blocks))
    });
    for (owner, result) in results.into_iter().enumerate() {
        match result {
            Ok((n, issues)) => {
                total += n;
                failures.notation(issues, |r| report.emit(owner, r));
            }
            Err(error) => failures.record(error, |record| report.emit(owner, record)),
        }
    }
    failures.kind().map_or(Ok(total), Err)
}
