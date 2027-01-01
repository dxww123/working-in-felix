//! Exact, per-comparison pair memo. Addresses select fast slots only.
//! A collision never evicts a completed answer or changes the cost of a
//! subsequent lookup. The comparison's visit limit bounds the spill table.

use super::FoTerm;
use std::collections::HashMap;

type Pair = (*const FoTerm, *const FoTerm);

pub(super) struct Memo<const N: usize> {
    inline: [Option<(Pair, bool)>; N],
    overflow: Option<HashMap<Pair, bool>>,
}

impl<const N: usize> Memo<N> {
    pub(super) fn new() -> Self {
        const { assert!(N.is_power_of_two()) }
        Self {
            inline: [None; N],
            overflow: None,
        }
    }

    #[inline]
    fn slot((left, right): Pair) -> usize {
        let l = (left.addr() >> 4).wrapping_mul(0x9e37_79b9);
        let r = (right.addr() >> 4).wrapping_mul(0x85eb_ca6b);
        ((l ^ r) >> 3) & (N - 1)
    }

    #[inline]
    pub(super) fn get(&self, pair: Pair) -> Option<bool> {
        let first = Self::slot(pair);
        for index in [first, (first + 1) & (N - 1)] {
            let (key, value) = self.inline[index]?;
            if key == pair {
                return Some(value);
            }
        }
        self.overflow.as_ref()?.get(&pair).copied()
    }

    #[inline]
    pub(super) fn insert(&mut self, pair: Pair, value: bool) {
        let first = Self::slot(pair);
        for index in [first, (first + 1) & (N - 1)] {
            if self.inline[index].is_none() {
                self.inline[index] = Some((pair, value));
                return;
            }
        }
        self.overflow
            .get_or_insert_with(HashMap::new)
            .insert(pair, value);
    }
}
