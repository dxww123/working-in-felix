use super::super::fixture::replay::proof;
use crate::workload::clauses::{self, Sampling};

fn sample() -> Sampling {
    Sampling {
        every: 1,
        limit: 512,
        alternatives: 2,
    }
}

#[test]
fn both_policies_replay_with_and_without_sampling() {
    for avatar in [false, true] {
        let reference = proof(avatar);
        let (observed, trace) = clauses::observe(sample(), || proof(avatar));
        assert_eq!(reference, observed);
        assert_eq!(trace.strategies.len(), 1);
        let strategy = &trace.strategies[0];
        assert_eq!(strategy.specification.0.len(), 29);
        assert_eq!(strategy.work, reference.0);
        assert_eq!(strategy.generated, reference.1);
        assert_eq!(strategy.result, "refutation_candidate");
        assert!(
            strategy.used_clauses.len() >= 2,
            "refutation must expose its proof-used clause DAG"
        );
        assert!(strategy.used_clauses.windows(2).all(|w| w[0] < w[1]));
        assert!(
            trace
                .rows
                .iter()
                .any(|r| strategy.used_clauses.binary_search(&r.given.id).is_ok()),
            "at least one selected given clause must appear in used_clauses"
        );
        assert_eq!(strategy.selections, trace.selections);
        assert_eq!(trace.sampled, trace.rows.len());
        assert_eq!(trace.rows.len(), trace.selections);
        assert!(!trace.truncated);
        assert!(trace.selections >= 2);
        for (i, row) in trace.rows.iter().enumerate() {
            assert_eq!(row.step, i);
            assert_eq!(row.strategy, 0);
            assert!(row.work_before + row.work <= strategy.work);
            assert!(row.active + row.passive <= strategy.clause_limit);
            assert!(row.passive > 0);
            assert_eq!(row.alternatives.len(), (row.passive - 1).min(2));
            assert!(!row.given.syntax.is_empty());
            assert!(row.alternatives.iter().all(|c| c.id != row.given.id));
        }
        let (coarse, summary) = clauses::observe(Sampling::default(), || proof(avatar));
        assert_eq!(coarse, observed);
        assert_eq!(summary.strategies, trace.strategies);
        assert!(summary.rows.is_empty() && !summary.truncated);
    }
}

#[test]
fn thinning_limits_the_entire_call_and_preserves_dispatched_order() {
    let two = Sampling {
        every: 2,
        limit: 2,
        alternatives: 0,
    };
    let (_, serial) = clauses::observe(two, || {
        proof(false);
        proof(true);
    });
    assert_eq!(serial.sampled, 2);
    assert!(serial.truncated);
    assert!(serial
        .rows
        .iter()
        .all(|r| r.step % 2 == 0 && r.alternatives.is_empty()));
    let (_, parallel) = clauses::observe(two, || {
        // Force the second pass to finish first. The caller joins its
        // trace only after recording the first pass.
        let job = clauses::in_worker(|| proof(true));
        let second = std::thread::spawn(job).join().unwrap();
        proof(false);
        clauses::join(second);
    });
    assert_eq!(parallel, serial);
    assert_eq!(parallel.strategies[1].index, 1);
    let (_, full) = clauses::observe(sample(), || {
        proof(false);
        clauses::join(clauses::in_worker(|| proof(true))());
    });
    assert!(full.rows.iter().any(|r| r.strategy == 1 && r.step == 0));
    let mut bytes = vec![];
    full.write_json(&mut bytes).unwrap();
    assert!(!bytes.contains(&b'\n'));
    assert!(!bytes.contains(&b'\r'));
    let text = String::from_utf8(bytes).unwrap();
    assert!(text.contains("\"specification\":{\"ordering\":\"kbo\""));
    assert!(text.contains("\"engine\":\"superposition_avatar\""));
    assert!(text.contains("\"syntax\":[["));
}

#[test]
fn nested_observations_and_unwinding_do_not_leak() {
    let (_, outer) = clauses::observe(sample(), || {
        proof(true);
        let (_, inner) = clauses::observe(
            Sampling {
                every: 0,
                ..sample()
            },
            || proof(false),
        );
        assert!(inner.rows.is_empty() && !inner.strategies.is_empty());
        let aborted = std::panic::catch_unwind(|| {
            clauses::observe(sample(), || {
                proof(false);
                panic!("simulated cancellation")
            })
        });
        assert!(aborted.is_err());
        proof(true);
    });
    assert_eq!(outer.strategies.len(), 2);
    assert!(outer
        .strategies
        .iter()
        .all(|s| s.engine == "superposition_avatar"));
    let (_, empty) = clauses::observe(sample(), || ());
    assert!(empty.strategies.is_empty() && empty.rows.is_empty());
    assert!(clauses::sampling().is_none());
}
