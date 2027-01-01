use super::*;
use crate::SolverBudget;
use CoreType::{Prop, Set};
type T = CanonicalTerm<u32>;

fn budget(max_work: usize) -> BudgetTracker {
    BudgetTracker::new(SolverBudget {
        max_work,
        ..SolverBudget::default()
    })
}

fn nested(t: T, n: usize) -> T {
    (0..n).fold(t, |t, _| T::not(t))
}

fn shared(root: T, n: usize) -> T {
    (0..n).fold(root, |t, _| {
        let child = Arc::new(t);
        T::Or(child.clone(), child)
    })
}

#[test]
fn independent_shared_graphs_visit_linearly_many_pairs() {
    for height in [8, 16, 64, 128] {
        let p = shared(T::Global(1), height);
        let t = shared(T::Global(1), height);
        let mut calls = 0;
        assert!(matches((&p, &t, 0), 1, &mut [None], &mut || {
            calls += 1;
            calls <= 4 * height + 2 * SHORT_MATCH
        }));
        let mut ample = budget(64);
        assert_eq!(match_trigger(&p, &t, &mut [None], &mut ample), Some(true));
        assert_eq!(
            64 - ample.remaining_work(),
            (calls - SHORT_MATCH).div_ceil(32)
        );
        assert_eq!(match_trigger(&p, &t, &mut [None], &mut budget(0)), None);
    }
}

#[test]
fn each_extra_block_is_prepaid_before_the_next_visit() {
    for units in [0, 1, 2] {
        let t = nested(T::Truth, SHORT_MATCH + units * 32 - 1);
        let mut exact = budget(units);
        assert_eq!(match_trigger(&t, &t, &mut [None], &mut exact), Some(true));
        assert_eq!(exact.remaining_work(), 0);
        let t = T::not(t);
        assert_eq!(match_trigger(&t, &t, &mut [None], &mut budget(units)), None);
    }
    let closed = shared(T::Global(3), 32);
    let mut slots = [Some(shared(T::Global(3), 32))];
    assert_eq!(
        match_trigger(&T::Bound(0), &closed, &mut slots, &mut budget(0)),
        None
    );
    let pattern = T::forall(Prop, T::Bound(1));
    let target = T::forall(Prop, closed);
    assert_eq!(
        match_trigger(&pattern, &target, &mut [None], &mut budget(0)),
        None
    );
}

#[test]
fn shared_occurrences_at_different_depths_bind_distinct_slots() {
    fn twice(x: T) -> T {
        let edge = Arc::new(x);
        nested(
            T::And(edge.clone(), Arc::new(T::Forall(Prop, edge))),
            SHORT_MATCH,
        )
    }
    let pattern = twice(T::Bound(1));
    let target = twice(T::Bound(2));
    let mut slots = [None, None];
    assert!(match_pattern(&pattern, &target, 2, 0, &mut slots));
    assert_eq!(slots, [Some(T::Bound(2)), Some(T::Bound(1))]);
    assert!(!match_pattern(
        &twice(T::Bound(0)),
        &twice(T::Global(7)),
        1,
        0,
        &mut [None]
    ));
}

#[test]
fn prebound_slots_rigid_indices_and_capture_are_distinct() {
    let p = T::and(T::Bound(0), T::Bound(0));
    let mut slots = [Some(T::Global(1))];
    assert!(match_pattern(
        &p,
        &T::and(T::Global(1), T::Global(1)),
        1,
        0,
        &mut slots
    ));
    assert!(!match_pattern(
        &p,
        &T::and(T::Global(1), T::Global(2)),
        1,
        0,
        &mut slots
    ));
    assert_eq!(slots, [Some(T::Global(1))]);
    assert!(match_pattern(&T::Bound(2), &T::Bound(1), 1, 1, &mut [None]));
    assert!(match_pattern(&T::Bound(0), &T::Bound(0), 1, 1, &mut [None]));
    for binder in [T::forall, T::exists, T::lam] {
        let p = binder(Set, T::Bound(1));
        assert!(!match_pattern(
            &p,
            &binder(Set, T::Bound(0)),
            1,
            0,
            &mut [None]
        ));
        assert!(!match_pattern(
            &p,
            &binder(Prop, T::Bound(2)),
            1,
            0,
            &mut [None]
        ));
        let mut slots = [None];
        let closed = T::lam(Set, T::Bound(0));
        assert!(match_pattern(
            &p,
            &binder(Set, closed.clone()),
            1,
            0,
            &mut slots
        ));
        assert_eq!(slots, [Some(closed)]);
    }
}

#[test]
fn lowering_shares_changed_edges_and_preserves_local_indices() {
    let term = shared(T::and(T::Bound(1), T::Bound(3)), 48);
    assert!(!contains_bound_below(&term, 1));
    assert!(contains_bound_below(&term, 2));
    let lowered = unshift_canonical(2, 1, &term);
    let mut node = &lowered;
    for _ in 0..48 {
        let T::Or(a, b) = node else {
            panic!("lost a connective")
        };
        assert!(Arc::ptr_eq(a, b));
        node = a;
    }
    assert_eq!(node, &T::and(T::Bound(1), T::Bound(1)));
    let inside = T::exists(Set, T::and(T::Bound(0), T::Bound(2)));
    assert_eq!(
        unshift_canonical(1, 0, &inside),
        T::exists(Set, T::and(T::Bound(0), T::Bound(1)))
    );
}
