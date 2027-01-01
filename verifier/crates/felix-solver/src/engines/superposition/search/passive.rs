//! URR uses one-shot IDs and never reactivates a clause.
use super::super::term::ClauseId;
use super::mark_popped;
use std::cmp::Reverse;
use std::collections::{BinaryHeap, VecDeque};
pub(in crate::engines::superposition) fn pop_from_age(
    by_age: &mut VecDeque<ClauseId>,
    popped: &mut Vec<bool>,
) -> Option<ClauseId> {
    while let Some(cid) = by_age.pop_front() {
        if mark_popped(popped, cid) {
            return Some(cid);
        }
    }
    None
}

pub(in crate::engines::superposition) fn pop_from_heap(
    heap: &mut BinaryHeap<Reverse<(usize, usize, u32)>>,
    popped: &mut Vec<bool>,
) -> Option<ClauseId> {
    while let Some(Reverse((_, _, raw))) = heap.pop() {
        let cid = ClauseId(raw);
        if mark_popped(popped, cid) {
            return Some(cid);
        }
    }
    None
}
