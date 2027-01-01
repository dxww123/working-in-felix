//! Bounded DAG scheduling. A dependent is released only after every direct
//! import has completed successfully. Workers receive immutable import results.

mod plan;
mod policy;
mod profile;
use crate::resources::Probe;
pub(crate) use policy::{Kind, Task};
use policy::{Memory, Queue};
use profile::Summary;
pub(crate) use profile::{Phase, Timeline};
use std::collections::BTreeSet;
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant};

#[derive(Debug)]
pub enum ModuleOutcome<T, E> {
    Complete(Arc<T>),
    Failed(E),
    Blocked { dependency: usize },
    Cancelled,
    Panicked,
}

#[derive(Debug, Eq, PartialEq)]
pub enum ScheduleError {
    InvalidDependency { module: usize, dependency: usize },
    CyclicImports,
    ThreadSpawn(String),
    MemoryPressure,
}

struct State<T, E> {
    ready: Queue,
    memory: Memory,
    remaining_dependencies: Vec<usize>,
    outcomes: Vec<Option<ModuleOutcome<T, E>>>,
    completed: usize,
    stopped: bool,
    exhausted: bool,
    summary: Summary,
}

pub(crate) struct Schedule<'a> {
    pub jobs: usize,
    pub tasks: Vec<Task>,
    pub probe: Option<&'a Probe>,
    pub timeline: &'a Timeline,
}

/// Both compact and explicit rows must match the independently computed
/// transitive closure before any worker can run.
pub(crate) trait Visibility: Sync {
    fn len(&self) -> usize;
    fn members(&self) -> impl Iterator<Item = usize> + '_;
}
#[cfg(test)]
impl Visibility for &[usize] {
    fn len(&self) -> usize {
        <[usize]>::len(self)
    }
    fn members(&self) -> impl Iterator<Item = usize> + '_ {
        self.iter().copied()
    }
}

/// Direct imports control scheduling. Visible imports are the exact closure
/// supplied to the checker. Results always follow source graph order.
pub(crate) fn run<T, E, F>(
    direct_imports: &[&[usize]],
    visible_imports: &[impl Visibility],
    schedule: Schedule<'_>,
    keep_going: bool,
    name: impl Fn(usize) -> String,
    check: F,
) -> Result<Vec<ModuleOutcome<T, E>>, ScheduleError>
where
    T: Send + Sync,
    E: Send,
    F: Fn(usize, Vec<(usize, Arc<T>)>) -> Result<T, E> + Sync,
{
    let plan = plan::prepare(direct_imports, visible_imports)?;
    let count = direct_imports.len();
    if count == 0 {
        return Ok(Vec::new());
    }
    let Schedule {
        jobs,
        tasks,
        probe,
        timeline,
    } = schedule;
    let roots = plan.indegrees.iter().filter(|&&n| n == 0).count();
    // Each completion consumes one ready item and can add at most outdegree
    // new ones. In particular, a long pure chain needs just one worker.
    let width_bound = roots
        + plan
            .children
            .iter()
            .map(|v| v.len().saturating_sub(1))
            .sum::<usize>();
    let workers = jobs.clamp(1, count).min(width_bound);
    for (i, degree) in plan.indegrees.iter().enumerate() {
        if *degree == 0 {
            timeline.mark(i, Phase::Ready);
        }
    }
    let shared = (
        Mutex::new(State {
            ready: Queue::new(&plan, tasks),
            memory: Memory::new(workers),
            remaining_dependencies: plan.indegrees.clone(),
            outcomes: (0..count).map(|_| None).collect(),
            completed: 0,
            stopped: false,
            exhausted: false,
            summary: Summary::default(),
        }),
        Condvar::new(),
    );

    let worker = || loop {
        let (lock, changed) = &shared;
        let (module, inputs, blocked) = {
            let mut state = lock.lock().unwrap();
            loop {
                if state.stopped || state.completed == count {
                    return;
                }
                let waiting_for_imports = state.ready.is_empty();
                if !waiting_for_imports {
                    // The probe publishes snapshots from a separate thread.
                    // Never call the OS or wait for a sample under this lock.
                    state.memory.refresh(probe.and_then(Probe::snapshot));
                    let State { ready, memory, .. } = &mut *state;
                    if let Some(module) = ready.take(memory) {
                        let mut inputs = Vec::with_capacity(visible_imports[module].len());
                        let mut blocked = None;
                        for dependency in visible_imports[module].members() {
                            match state.outcomes[dependency].as_ref() {
                                Some(ModuleOutcome::Complete(value)) => {
                                    inputs.push((dependency, Arc::clone(value)))
                                }
                                _ => {
                                    blocked = Some(dependency);
                                    break;
                                }
                            }
                        }
                        break (module, inputs, blocked);
                    }
                    if state.memory.exhausted(Instant::now()) {
                        state.stopped = true;
                        state.exhausted = true;
                        changed.notify_all();
                        return;
                    }
                }
                let start = Instant::now();
                if waiting_for_imports {
                    state = changed.wait(state).unwrap();
                    state.summary.dependencies += start.elapsed();
                } else {
                    // A pressure recovery may be the only event that can
                    // resume dispatch, including when no worker is active.
                    state = changed
                        .wait_timeout(state, Duration::from_millis(200))
                        .unwrap()
                        .0;
                    state.summary.resources += start.elapsed();
                }
            }
        };
        let started = Instant::now();
        timeline.mark(module, Phase::Restore);
        let outcome = if let Some(dependency) = blocked {
            ModuleOutcome::Blocked { dependency }
        } else {
            match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| check(module, inputs))) {
                Ok(Ok(value)) => ModuleOutcome::Complete(Arc::new(value)),
                Ok(Err(error)) => ModuleOutcome::Failed(error),
                Err(_) => ModuleOutcome::Panicked,
            }
        };
        timeline.mark(module, Phase::Done);
        let elapsed = started.elapsed();
        let mut state = lock.lock().unwrap();
        let succeeded = matches!(outcome, ModuleOutcome::Complete(_));
        if !keep_going && !succeeded {
            state.stopped = true;
        }
        state.outcomes[module] = Some(outcome);
        state.completed += 1;
        let State {
            ready,
            memory,
            completed,
            ..
        } = &mut *state;
        ready.release(memory, module);
        if succeeded {
            ready.observe(&plan, module, elapsed, *completed);
        }
        for &child in &plan.children[module] {
            state.remaining_dependencies[child] -= 1;
            if state.remaining_dependencies[child] == 0 {
                timeline.mark(child, Phase::Ready);
                state.ready.insert(child);
            }
        }
        changed.notify_all();
    };
    let spawned = std::thread::scope(|scope| {
        let mut spawned = 0;
        for index in 0..workers {
            let thread = std::thread::Builder::new()
                .name(format!("felix-module-{index}"))
                .stack_size(32 * 1024 * 1024)
                .spawn_scoped(scope, worker);
            match thread {
                Ok(_) => spawned += 1,
                Err(_) if spawned > 0 => break,
                Err(error) => return Err(ScheduleError::ThreadSpawn(error.to_string())),
            }
        }
        Ok(spawned)
    })?;
    let state = shared.0.into_inner().unwrap();
    timeline.report(
        &plan,
        &Summary {
            workers: spawned,
            peak_ready: state.ready.peak,
            peak_process: state.memory.peak_process,
            source: state.memory.source,
            reductions: state.memory.reductions,
            recoveries: state.memory.recoveries,
            ..state.summary
        },
        name,
    );
    if state.exhausted {
        return Err(ScheduleError::MemoryPressure);
    }
    Ok(state
        .outcomes
        .into_iter()
        .map(|outcome| outcome.unwrap_or(ModuleOutcome::Cancelled))
        .collect())
}

#[cfg(test)]
pub(crate) fn check_dag<T, E, F>(
    direct: &[&[usize]],
    visible: &[impl Visibility],
    jobs: usize,
    keep_going: bool,
    check: F,
) -> Result<Vec<ModuleOutcome<T, E>>, ScheduleError>
where
    T: Send + Sync,
    E: Send,
    F: Fn(usize, Vec<(usize, Arc<T>)>) -> Result<T, E> + Sync,
{
    let schedule = Schedule {
        jobs,
        tasks: vec![Task::estimate(Kind::Check, 0, 0, 0); direct.len()],
        probe: None,
        timeline: &Timeline::default(),
    };
    run(
        direct,
        visible,
        schedule,
        keep_going,
        |_| String::new(),
        check,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Barrier;

    #[test]
    fn panic_releases_work_and_fail_fast_cancels_unclaimed_tasks() {
        let rows = [&[] as &[usize]; 3];
        let outcomes = check_dag(&rows, &rows, 1, false, |_, _| -> Result<(), ()> {
            panic!("checker failed")
        })
        .unwrap();
        assert!(matches!(
            outcomes.as_slice(),
            [
                ModuleOutcome::Panicked,
                ModuleOutcome::Cancelled,
                ModuleOutcome::Cancelled
            ]
        ));
    }

    #[test]
    fn independent_branches_overlap_and_join_only_sees_imports() {
        let barrier = Barrier::new(2);
        let dependencies: &[&[usize]] = &[&[], &[], &[0], &[0, 1], &[2, 3]];
        let visible: &[&[usize]] = &[&[], &[], &[0], &[0, 1], &[0, 1, 2, 3]];
        let results = check_dag(dependencies, visible, 2, true, |module, imports| {
            if module < 2 {
                barrier.wait();
            }
            assert_eq!(
                imports.iter().map(|(i, _)| *i).collect::<Vec<_>>(),
                visible[module]
            );
            for (id, result) in imports {
                assert_eq!(*result, id);
            }
            Ok::<_, ()>(module)
        })
        .unwrap();
        assert!(results
            .into_iter()
            .all(|result| matches!(result, ModuleOutcome::Complete(_))));
    }

    #[test]
    fn failed_import_blocks_dependents_but_not_independent_modules() {
        let results = check_dag(
            &[&[], &[0], &[]],
            &[&[] as &[usize], &[0], &[]],
            2,
            true,
            |id, _| {
                assert_ne!(id, 1);
                if id == 0 {
                    Err("rejected")
                } else {
                    Ok(id)
                }
            },
        )
        .unwrap();
        assert!(matches!(results[0], ModuleOutcome::Failed("rejected")));
        assert!(matches!(
            results[1],
            ModuleOutcome::Blocked { dependency: 0 }
        ));
        assert!(matches!(results[2], ModuleOutcome::Complete(_)));
    }

    #[test]
    fn visibility_must_consume_every_ancestor_once_even_with_out_of_order_indices() {
        let direct: &[&[usize]] = &[&[1], &[2, 2], &[], &[]];
        let good: &[&[usize]] = &[&[2, 1], &[2], &[], &[]];
        assert!(plan::prepare(direct, good).is_ok());
        for bad in [&[1][..], &[2], &[2, 1, 2], &[1, 3], &[1, 4], &[1, 0]] {
            assert!(matches!(
                plan::prepare(direct, &[bad, &[2], &[], &[]]),
                Err(ScheduleError::InvalidDependency { module: 0, .. })
            ));
        }
    }

    #[test]
    fn rejects_cycles_and_extra_sibling_visibility_before_running() {
        let no_check =
            |_: usize, _: Vec<(usize, Arc<()>)>| -> Result<(), ()> { panic!("invalid graph ran") };
        assert!(matches!(
            check_dag(
                &[&[1], &[0]],
                &[&[1usize] as &[usize], &[0]],
                2,
                true,
                no_check
            ),
            Err(ScheduleError::CyclicImports)
        ));
        assert!(matches!(
            check_dag(&[&[], &[]], &[&[] as &[usize], &[0]], 2, true, no_check),
            Err(ScheduleError::InvalidDependency {
                module: 1,
                dependency: 0
            })
        ));
    }
}
