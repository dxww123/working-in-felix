//! Exercise ENIGMA-style global neural priority queue scoring, observer parity,
//! Age fairness, and independent kernel replay.
use super::super::{
    fixture::{fixture, literal, replay::proof},
    Queue,
};
use crate::engines::superposition::calculus::StepOrigin;
use crate::guidance::{self, Advisor, Candidate, ClauseRequest, Guidance, ModelIdentity};
use std::sync::{Arc, Mutex};

#[derive(Clone, Debug, PartialEq, Eq)]
struct Request {
    step: usize,
    queue: &'static str,
    active: usize,
    passive: usize,
    work: usize,
    ids: Vec<Candidate>,
}

#[derive(Clone, Copy)]
enum Reply {
    Abstain,
    Tie,
    Invalid,
    Panic,
    PreferHighestId,
}

struct Mock {
    calls: Mutex<Vec<Request>>,
    reply: Reply,
}

impl Advisor for Mock {
    fn clauses(&self, r: &ClauseRequest<'_>) -> Option<Vec<i32>> {
        self.calls.lock().unwrap().push(Request {
            step: r.step,
            queue: r.queue,
            active: r.active,
            passive: r.passive,
            work: r.work_before,
            ids: r.candidates.to_vec(),
        });
        match self.reply {
            Reply::Abstain => None,
            Reply::Tie => Some(vec![0; r.candidates.len()]),
            Reply::Invalid => Some(vec![42; r.candidates.len() + 1]),
            Reply::Panic => panic!("mock inference failed"),
            Reply::PreferHighestId => Some(r.candidates.iter().map(|c| c.id as i32).collect()),
        }
    }
}

fn advised<T>(reply: Reply, run: impl FnOnce() -> T) -> (T, Vec<Request>) {
    let mock = Arc::new(Mock {
        calls: Mutex::default(),
        reply,
    });
    let policy = Guidance::new(
        ModelIdentity {
            model: [7; 32],
            version: 1,
            configuration: [2; 32],
        },
        mock.clone(),
    );
    let value = guidance::enter(&policy, run);
    assert!(!guidance::active());
    let calls = std::mem::take(&mut *mock.calls.lock().unwrap());
    (value, calls)
}

#[test]
fn global_neural_queue_scores_beyond_window_and_preserves_age_fairness() {
    for avatar in [true, false] {
        fixture(avatar, 64, |pass| {
            let active = pass.unit(1);
            pass.seed_for_test(active);
            let mut ids = Vec::new();
            let ((), calls) = advised(Reply::PreferHighestId, || {
                for n in 2..22u32 {
                    let cid = pass.unit(n);
                    ids.push(cid);
                    pass.enqueue(cid, false).unwrap();
                }
                pass.charge(2).unwrap();
                let before = pass.work.budget.remaining_work();
                pass.flush_neural_scores(3);
                assert_eq!(pass.work.budget.remaining_work(), before);
            });
            assert_eq!(calls.len(), 1);
            assert_eq!(calls[0].queue, "neural");
            assert_eq!((calls[0].step, calls[0].work), (3, 2));
            assert_eq!((calls[0].active, calls[0].passive), (1, 20));
            assert_eq!(calls[0].ids.len(), 20);
            // Global neural queue pops the 20th clause (far past old WINDOW = 5)!
            assert_eq!(pass.live.residence.select(Queue::Neural), Some(*ids.last().unwrap()));
            pass.live.residence.discard_given();
            // Age queue preserves strict fairness (oldest clause `ids[0]`).
            assert_eq!(pass.live.residence.select(Queue::Age), Some(ids[0]));
            pass.live.residence.discard_given();
            assert_eq!(pass.live.residence.retained(), 19);
        });
    }
}

#[test]
fn no_callback_on_exhaustion_or_unbounded_width() {
    fixture(false, 16, |pass| {
        let (_, calls) = advised(Reply::PreferHighestId, || {
            let wide = pass
                .arena
                .alloc(vec![literal(2); 65], StepOrigin::GroundEufLemma, 0, 0);
            pass.enqueue(wide, false).unwrap();
            pass.flush_neural_scores(0);
            let a = pass.unit(3);
            pass.work.cap = 0;
            pass.enqueue(a, false).unwrap();
            pass.flush_neural_scores(0);
            pass.work.cap = 8;
            let b = pass.unit(4);
            pass.work.budget.deduct(usize::MAX);
            pass.enqueue(b, false).unwrap();
            pass.flush_neural_scores(0);
        });
        assert!(calls.is_empty());
        assert!(!pass.live.residence.has_neural());
        assert_eq!(pass.live.residence.passive_count(), 3);
    });
}

#[test]
fn both_policies_preserve_fallback_accounting_and_replay_altered_searches() {
    for avatar in [false, true] {
        let plain = proof(avatar);
        for reply in [Reply::Abstain, Reply::Invalid, Reply::Panic] {
            let (out, calls) = advised(reply, || proof(avatar));
            assert_eq!(out, plain);
            // Abstaining / invalid / panicking advisors disable neural scoring after at most 2 probes.
            assert!(!calls.is_empty() && calls.len() <= 2);
        }
        let tie = advised(Reply::Tie, || proof(avatar));
        assert_eq!(advised(Reply::Tie, || proof(avatar)), tie);
        let first = advised(Reply::PreferHighestId, || proof(avatar));
        assert_eq!(advised(Reply::PreferHighestId, || proof(avatar)), first);
        assert!(first.1.iter().all(|r| r.queue == "neural"));
    }
}

#[cfg(feature = "workload")]
#[test]
fn sampled_features_reflect_neural_queue_selections_and_unchanged_abstention() {
    use crate::workload::clauses::{observe, Sampling};
    let sampling = Sampling {
        every: 1,
        limit: 512,
        alternatives: 4,
    };
    for avatar in [false, true] {
        let plain = observe(sampling, || proof(avatar));
        let (observed, calls) = advised(Reply::Abstain, || observe(sampling, || proof(avatar)));
        assert_eq!(plain, observed);
        assert!(!calls.is_empty());

        let ((result, trace), changed) =
            advised(Reply::PreferHighestId, || observe(sampling, || proof(avatar)));
        assert_eq!(result, advised(Reply::PreferHighestId, || proof(avatar)).0);
        assert!(!changed.is_empty());
        assert!(
            trace.rows.iter().any(|row| row.queue == "neural"),
            "expected at least one `neural` queue selection in workload trace (avatar={avatar})"
        );
    }
}
