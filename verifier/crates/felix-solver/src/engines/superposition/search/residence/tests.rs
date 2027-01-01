use super::*;
use crate::engines::superposition::search::saturation::fixture::fixture;
use std::collections::BTreeSet;

#[cfg(feature = "guidance")]
#[test]
fn global_neural_queue_pops_highest_score_across_all_passive_and_preserves_age_fairness() {
    let mut r = Residence::default();
    // Insert 30 clauses with high weights for later IDs so Weight/Goal would ignore id=27,
    // while Neural gives id=27 the top global score (far beyond old WINDOW = 5).
    for id in 0..30u32 {
        let ticket = r
            .insert(ClauseId(id), false, id as usize + 1, id as usize + 1, 1)
            .unwrap();
        let score = if id == 27 {
            10_000
        } else if id == 19 {
            5_000
        } else {
            -(id as i32)
        };
        r.cache_and_push_neural(ClauseId(id), ticket, 1, score);
    }
    assert!(r.has_neural());
    // Neural pops global best id=27 first, then id=19, regardless of position in passive.
    assert_eq!(r.select(Queue::Neural), Some(ClauseId(27)));
    r.activate(ClauseId(27));
    assert_eq!(r.select(Queue::Neural), Some(ClauseId(19)));
    r.discard_given();
    // Age queue still strictly pops oldest id=0 for fairness.
    assert_eq!(r.select(Queue::Age), Some(ClauseId(0)));
    r.discard_given();
    // Re-inserting id=19 with cached score restores it cleanly into neural without stale tickets.
    let t19 = r.insert(ClauseId(19), false, 100, 100, 1).unwrap();
    let cached = r.cached_neural_score(ClauseId(19)).unwrap();
    assert_eq!(cached, 5_000);
    r.push_neural(t19, 1, cached);
    assert_eq!(r.select(Queue::Neural), Some(ClauseId(19)));
    r.discard_given();
    // Verify `evict_with` compacts `unscored` and stale `neural` entries, and `select(Neural)`
    // falls back safely to `Weight` when `neural` drains while unscored clauses remain.
    let mut r2 = Residence::default();
    let mut tickets = Vec::new();
    for id in 0..80u32 {
        let t = r2
            .insert(ClauseId(id), false, id as usize + 1, id as usize + 1, 1)
            .unwrap();
        tickets.push((ClauseId(id), t));
        if id < 70 {
            r2.cache_and_push_neural(ClauseId(id), t, 1, id as i32);
        } else {
            r2.buffer_unscored(ClauseId(id), t, 1, false);
        }
    }
    assert!(r2.evict_with(|_| true, |_| {}));
    // `evict_with` removes `(80 / 4).max(32) = 32` heaviest clauses (id 48..80), compacting `unscored` to empty!
    assert!(!r2.has_unscored());
    assert_eq!(r2.passive_count(), 48);
    // Add one unscored wide clause (id=80) and drain all remaining entries via Neural (falling back to Weight):
    r2.insert(ClauseId(80), false, 999, 999, 100);
    let mut popped = 0;
    while r2.select(Queue::Neural).is_some() {
        r2.discard_given();
        popped += 1;
    }
    assert_eq!(popped, 49);
    assert_eq!(r2.passive_count(), 0);
}

#[cfg(feature = "guidance")]
#[test]
fn neural_queue_rotation_always_preserves_age_fairness() {
    use crate::engines::superposition::ordering::{LitSelection, OrderingKind};
    let mut default_spec = StrategySpec::tier1(
        OrderingKind::Kbo,
        LitSelection::Lookahead,
        true,
        true,
        true,
        0,
        20,
        false,
        false,
    );
    // Unguided (`has_neural = false`) never emits Queue::Neural.
    for step in 0..24 {
        assert_ne!(
            Queue::choose(&default_spec, true, false, step, false),
            Queue::Neural
        );
    }
    // Guided (`has_neural = true`) rotates Neural with Weight/Goal and keeps Age every 6 steps.
    let mut saw_neural = 0;
    let mut saw_age = 0;
    let mut saw_weight = 0;
    let mut saw_goal = 0;
    for step in 0..24 {
        match Queue::choose(&default_spec, true, false, step, true) {
            Queue::Neural => saw_neural += 1,
            Queue::Age => saw_age += 1,
            Queue::Weight => saw_weight += 1,
            Queue::Goal => saw_goal += 1,
            Queue::Horn | Queue::SineClose | Queue::FoOnly => {}
        }
    }
    assert_eq!((saw_neural, saw_age, saw_weight, saw_goal), (12, 4, 4, 4));
    // Custom AWR ratio preserves exact age slots (`phase < awr_age`).
    default_spec.awr_age = 1;
    default_spec.awr_weight = 4;
    let mut awr_age = 0;
    let mut awr_neural = 0;
    for step in 0..20 {
        match Queue::choose(&default_spec, true, false, step, true) {
            Queue::Age => awr_age += 1,
            Queue::Neural => awr_neural += 1,
            _ => {}
        }
    }
    assert_eq!(awr_age, 4);
    assert!(awr_neural >= 8);
}

#[test]
fn stale_tickets_never_revive_an_old_priority() {
    let mut live = Residence::default();
    let a = ClauseId(0);
    let b = ClauseId(1);
    live.insert(a, true, 0, 0, 1);
    live.insert(b, false, 5, 5, 1);
    assert_eq!(live.select(Queue::Age), Some(a));
    live.discard_given();
    live.insert(a, false, 9, 9, 1);
    assert_eq!(live.select(Queue::Weight), Some(b));
    live.activate(b);
    assert_eq!(live.select(Queue::Goal), Some(a));
    live.discard_given();
    assert_eq!(live.retained(), 1);
}

#[test]
fn preemption_releases_exactly_the_elected_members_and_signatures() {
    for (size, removed) in [(63, 0), (64, 32), (65, 32), (192, 48)] {
        fixture(false, 512, |pass| {
            let mut seen = SeenTable::default();
            for i in 0..size {
                let id = pass.unit(i as u32 + 1);
                assert!(seen.insert(id, &pass.arena));
                pass.live.residence.insert(id, false, i, i, 1);
            }
            let r = &mut pass.live.residence;
            assert_eq!(r.evict(&mut seen, &pass.arena), removed != 0);
            assert_eq!(r.retained(), size - removed);
            for i in 0..size {
                let id = ClauseId(i as u32);
                assert_eq!(seen.insert(id, &pass.arena), i >= size - removed);
            }
            assert_eq!(r.drain_passive().len(), size - removed);
            assert_eq!(r.retained(), 0);
        });
    }
}

#[test]
fn replay_random_events_against_independent_membership_sets() {
    let mut r = Residence::default();
    let mut passive = BTreeSet::new();
    let mut active = BTreeSet::new();
    let mut rng = 0x2d7b575f_u32;
    for _ in 0..12_000 {
        rng = rng.wrapping_mul(1664525).wrapping_add(1013904223);
        let id = ClauseId((rng >> 8) % 128);
        match rng % 11 {
            0 if active.remove(&id) => r.deactivate(id),
            1 if (rng >> 24) < 24 => {
                assert_eq!(
                    r.drain_passive(),
                    passive.iter().copied().collect::<Vec<_>>()
                );
                passive.clear();
            }
            2..=4 => {
                #[cfg(feature = "guidance")]
                let queue = if (rng >> 16).is_multiple_of(3) {
                    Queue::Neural
                } else {
                    [Queue::Age, Queue::Goal, Queue::Weight][(rng % 11 - 2) as usize]
                };
                #[cfg(not(feature = "guidance"))]
                let queue = [Queue::Age, Queue::Goal, Queue::Weight][(rng % 11 - 2) as usize];
                if let Some(given) = r.select(queue) {
                    assert!(passive.remove(&given));
                    assert_eq!(r.retained(), passive.len() + active.len() + 1);
                    if rng.is_multiple_of(2) {
                        active.insert(given);
                        r.activate(given);
                    } else {
                        r.discard_given();
                    }
                } else {
                    assert!(passive.is_empty());
                }
            }
            _ => {
                if !active.contains(&id) {
                    passive.insert(id);
                }
                let inserted = r.insert(id, false, rng as usize, rng as usize % 13, 1);
                #[cfg(feature = "guidance")]
                if let Some(ticket) = inserted {
                    if (rng >> 20).is_multiple_of(2) {
                        r.cache_and_push_neural(id, ticket, 1, (rng as i32) % 97);
                    }
                }
                #[cfg(not(feature = "guidance"))]
                let _ = inserted;
            }
        }
        assert_eq!(r.retained(), passive.len() + active.len());
        assert_eq!(r.passive_count(), passive.len());
        assert_eq!(
            r.contains(id),
            passive.contains(&id) || active.contains(&id)
        );
    }
}

#[test]
fn sine_to_age_min_heap_and_pos_lit_split_queue_select_correctly() {
    use crate::engines::superposition::calculus::{ClauseArena, StepOrigin};
    use crate::engines::superposition::ordering::{LitSelection, OrderingKind};
    use crate::engines::superposition::term::{FoAtom, FoLit, SymId};
    use crate::engines::superposition::search::ProblemAnalysis;

    let mut arena = ClauseArena::new();
    let p_lit = |s: u32, pos: bool| FoLit {
        positive: pos,
        atom: FoAtom::pred(SymId(s), []),
    };
    // Clause 0: distant non-conjecture axiom (age 6, multi-positive non-Horn)
    let c_far = arena.alloc(
        vec![p_lit(1, true), p_lit(2, true)],
        StepOrigin::GroundEufLemma,
        6,
        3,
    );
    // Clause 1: conjecture clause (age 0, all-negative Horn goal denial)
    let c_conj = arena.alloc(
        vec![p_lit(1, false)],
        StepOrigin::GroundEufLemma,
        0,
        0,
    );
    // Clause 2: derived depth-1 clause (age 1, Horn: 1 positive + 1 negative)
    let c_d1 = arena.alloc(
        vec![p_lit(2, false), p_lit(3, true)],
        StepOrigin::GroundEufLemma,
        1,
        1,
    );

    let mut spec = StrategySpec::tier1(
        OrderingKind::Lpo,
        LitSelection::BestNegEq,
        true,
        true,
        true,
        0,
        20,
        false,
        false,
    );
    spec.awr_age = 1;
    spec.awr_weight = 5;
    spec.sine_to_age = true;
    spec.pos_lit_split_queue = true;

    let analysis = ProblemAnalysis::compute(&[], &crate::engines::superposition::term::SymTable::<u32>::new().snapshot_meta());
    let mut r = Residence::default();
    r.enqueue(c_far, false, &arena, &analysis, false, &spec);
    r.enqueue(c_conj, false, &arena, &analysis, false, &spec);
    r.enqueue(c_d1, false, &arena, &analysis, false, &spec);

    // `s2a` min-heap pops strictly by `cl.age`: `c_conj` (age 0) -> `c_d1` (age 1) -> `c_far` (age 6),
    // even though `c_far` was enqueued FIRST!
    assert_eq!(r.select(Queue::Age), Some(c_conj));
    r.discard_given();
    assert_eq!(r.select(Queue::Age), Some(c_d1));
    r.discard_given();
    assert_eq!(r.select(Queue::Age), Some(c_far));
    r.discard_given();

    // `plsq` selects Horn/negative clauses (`pos_lits <= 1`) first via `Queue::Horn`, then falls back cleanly!
    r.enqueue(c_far, false, &arena, &analysis, false, &spec);
    r.enqueue(c_d1, false, &arena, &analysis, false, &spec);
    assert_eq!(r.select(Queue::Horn), Some(c_d1));
    r.discard_given();
    // After Horn queue drains, `Queue::Horn` falls back cleanly to remaining non-Horn `c_far`.
    assert_eq!(r.select(Queue::Horn), Some(c_far));
    r.discard_given();

    // Verify `Queue::choose` with single `pos_lit_split_queue = true` selects `Queue::Horn` at
    // balanced 1:1 ratio (15 of 30 non-Age steps, zero Goal/Weight starvation).
    let mut horn_cnt = 0usize;
    let mut non_age_cnt = 0usize;
    for step in 0..36 {
        #[cfg(feature = "guidance")]
        let q = Queue::choose(&spec, true, false, step, false);
        #[cfg(not(feature = "guidance"))]
        let q = Queue::choose(&spec, true, false, step);
        if q != Queue::Age {
            non_age_cnt += 1;
            if q == Queue::Horn {
                horn_cnt += 1;
            }
        }
    }
    assert_eq!(non_age_cnt, 30);
    assert_eq!(horn_cnt, 15, "single plsq must pick Queue::Horn at 1:1 ratio (15 of 30 non-Age steps)");
}

#[test]
fn s2a_keeps_zero_input_age_and_multi_split_queues_slsq_hsq_plsq0_route_cleanly() {
    use crate::engines::superposition::calculus::{ClauseArena, StepOrigin};
    use crate::engines::superposition::cnf::{
        CnfStep, InputClauseMeta, InputSource, RawInputClause,
    };
    use crate::engines::superposition::ordering::{LitSelection, OrderingKind};
    use crate::engines::superposition::search::ProblemAnalysis;
    use crate::engines::superposition::term::{FoAtom, FoLit, FoTerm, SymTable, VarId, SORT_SET};
    use felix_core::{CanonicalTerm, CoreType};
    use std::sync::Arc;

    // Build an HO `SymTable` with `HoApp` + conjecture so `has_conjecture && has_ho_app()` are true.
    let mut table: SymTable<u32> = SymTable::new();
    let _ = table.intern_sort(&CoreType::arrow(CoreType::Set, CoreType::Set));
    let ho_app = table.intern_ho_app(SORT_SET, SORT_SET);
    let p_fo = table.intern(CanonicalTerm::Global(1), 1);
    let q_fo = table.intern(CanonicalTerm::Global(2), 1);
    let c_a = table.intern(CanonicalTerm::Global(3), 0);
    let meta = table.snapshot_meta();
    let conj_input = RawInputClause {
        lits: vec![FoLit {
            positive: false,
            atom: FoAtom::pred(p_fo, [FoTerm::constant(c_a)]),
        }],
        meta: InputClauseMeta {
            source: InputSource::Hyp(0),
            root_source: InputSource::Hyp(0),
            step: Arc::new(CnfStep::Leaf),
            is_conjecture: true,
        },
    };
    let analysis = ProblemAnalysis::compute(&[conj_input], &meta);
    assert!(analysis.has_conjecture);
    assert!(analysis.has_ho_app());

    let mut arena = ClauseArena::new();
    // Rigid `HoApp(c_a, c_a)` is flex-free (`hasAppliedVariable == false`), whereas
    // flex `HoApp(Var(0), c_a)` HAS an applied variable (`clause_has_flex_ho_app == true`)!
    let rigid_ho_term = FoTerm::app(ho_app, [FoTerm::constant(c_a), FoTerm::constant(c_a)]);
    let flex_ho_term = FoTerm::app(ho_app, [FoTerm::Var(VarId(0)), FoTerm::constant(c_a)]);
    // c_far_flex: dist 3 (s2a age 6), flex HoApp, 1 pos lit (NOT all-neg, NOT sine-close, NOT flex-free)
    let c_far_flex = arena.alloc(
        vec![FoLit {
            positive: true,
            atom: FoAtom::pred(q_fo, [flex_ho_term.clone()]),
        }],
        StepOrigin::GroundEufLemma,
        6,
        3,
    );
    // c_d1_rigid: dist 1 (s2a age 2), rigid HoApp only (flex-free!), 1 pos + 1 neg (sine-close & FoOnly, NOT plsq(0))
    let c_d1_rigid = arena.alloc(
        vec![
            FoLit {
                positive: false,
                atom: FoAtom::pred(p_fo, [rigid_ho_term]),
            },
            FoLit {
                positive: true,
                atom: FoAtom::pred(q_fo, [FoTerm::constant(c_a)]),
            },
        ],
        StepOrigin::GroundEufLemma,
        2,
        1,
    );
    // c_conj_neg_flex: dist 0 (s2a age 0), flex HoApp, 0 pos lits (all-negative for plsq(0) & sine-close, NOT FoOnly)
    let c_conj_neg_flex = arena.alloc(
        vec![FoLit {
            positive: false,
            atom: FoAtom::pred(p_fo, [flex_ho_term]),
        }],
        StepOrigin::GroundEufLemma,
        0,
        0,
    );
    assert!(analysis.clause_has_flex_ho_app(&arena.get(c_far_flex).lits));
    assert!(!analysis.clause_has_flex_ho_app(&arena.get(c_d1_rigid).lits));
    assert!(analysis.clause_has_flex_ho_app(&arena.get(c_conj_neg_flex).lits));

    let mut spec = StrategySpec::tier1(
        OrderingKind::Lpo,
        LitSelection::BestNegEq,
        true,
        true,
        true,
        0,
        20,
        false,
        false,
    );
    spec.awr_age = 1;
    spec.awr_weight = 5;
    spec.sine_to_age = true;
    spec.pos_lit_split_queue = true;
    spec.pos_lit_split_cutoff = 0;
    spec.sine_level_split_queue = true;
    spec.ho_split_queue = true;

    // 1. `s2a` orders clauses strictly by `cl.age` min-heap: 0 -> 2 -> 6!
    let mut r = Residence::default();
    r.enqueue(c_far_flex, false, &arena, &analysis, false, &spec);
    r.enqueue(c_d1_rigid, false, &arena, &analysis, false, &spec);
    r.enqueue(c_conj_neg_flex, false, &arena, &analysis, false, &spec);
    assert_eq!(arena.get(c_far_flex).age, 6);
    assert_eq!(r.select(Queue::Age), Some(c_conj_neg_flex));
    r.discard_given();
    assert_eq!(r.select(Queue::Age), Some(c_d1_rigid));
    r.discard_given();
    assert_eq!(r.select(Queue::Age), Some(c_far_flex));
    r.discard_given();

    // 2. Flex-only `FoOnly`, `Horn(cutoff=0)`, and `SineClose` route to exact subsets & fall back cleanly!
    r.enqueue(c_far_flex, false, &arena, &analysis, false, &spec);
    r.enqueue(c_d1_rigid, false, &arena, &analysis, false, &spec);
    r.enqueue(c_conj_neg_flex, false, &arena, &analysis, false, &spec);
    // Rigid-HoApp `c_d1_rigid` is flex-free -> `Queue::FoOnly` pops `c_d1_rigid` first!
    assert_eq!(r.select(Queue::FoOnly), Some(c_d1_rigid));
    r.discard_given();
    // Only `c_conj_neg_flex` has 0 positive literals (`pos_lit_split_cutoff = 0`) -> `Queue::Horn` pops it!
    assert_eq!(r.select(Queue::Horn), Some(c_conj_neg_flex));
    r.discard_given();
    // Both `SineClose` clauses are gone; `Queue::SineClose` falls back cleanly to remaining `c_far_flex`!
    assert_eq!(r.select(Queue::SineClose), Some(c_far_flex));
    r.discard_given();
    assert_eq!(r.drain_passive().len(), 0);

    // 3. Non-starving `Queue::choose` with `awr = 1:5 + slsq + hsq + plsq(0)`:
    //    - On HO (`has_ho_app = true`): 60 steps = 10 Age + 50 non-Age (10 FoOnly, 5 SineClose, 5 Horn, 30 Goal = 60% general!).
    //    - On FOF (`has_ho_app = false`): 60 steps = 10 Age + 50 non-Age (0 FoOnly, 10 SineClose, 10 Horn, 30 Goal = 60% general!).
    let (mut age, mut fo, mut sl, mut horn, mut goal) = (0, 0, 0, 0, 0);
    for step in 0..60 {
        #[cfg(feature = "guidance")]
        let q = Queue::choose(&spec, true, true, step, false);
        #[cfg(not(feature = "guidance"))]
        let q = Queue::choose(&spec, true, true, step);
        match q {
            Queue::Age => age += 1,
            Queue::FoOnly => fo += 1,
            Queue::SineClose => sl += 1,
            Queue::Horn => horn += 1,
            Queue::Goal => goal += 1,
            _ => panic!("unexpected queue {q:?}"),
        }
    }
    assert_eq!((age, fo, sl, horn, goal), (10, 10, 5, 5, 30));

    let (mut f_age, mut f_fo, mut f_sl, mut f_horn, mut f_goal) = (0, 0, 0, 0, 0);
    for step in 0..60 {
        #[cfg(feature = "guidance")]
        let q = Queue::choose(&spec, true, false, step, false);
        #[cfg(not(feature = "guidance"))]
        let q = Queue::choose(&spec, true, false, step);
        match q {
            Queue::Age => f_age += 1,
            Queue::FoOnly => f_fo += 1,
            Queue::SineClose => f_sl += 1,
            Queue::Horn => f_horn += 1,
            Queue::Goal => f_goal += 1,
            _ => panic!("unexpected FOF queue {q:?}"),
        }
    }
    assert_eq!((f_age, f_fo, f_sl, f_horn, f_goal), (10, 0, 10, 10, 30));
}
