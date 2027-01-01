//! Group candidate atoms by rigid predicate head. A failed match consumes
//! the same search work as a successful one, and leaves no partial slots.
use super::*;
use std::collections::BTreeMap;

type Head<'a, G> = Option<&'a CanonicalTerm<G>>;
type Bucket<'a, G> = Vec<&'a CanonicalTerm<G>>;
pub(in crate::engines::prop_inst) struct AtomIndex<'a, G> {
    buckets: BTreeMap<Head<'a, G>, Bucket<'a, G>>,
    entries: usize,
}

fn head<G>(term: &CanonicalTerm<G>) -> Head<'_, G> {
    let mut cursor = term;
    while let CanonicalTerm::App(f, _) = cursor {
        cursor = f;
    }
    match cursor {
        CanonicalTerm::Intrinsic(_) | CanonicalTerm::Global(_) => Some(cursor),
        _ => None,
    }
}

impl<'a, G: Clone + Ord> AtomIndex<'a, G> {
    pub(in crate::engines::prop_inst) fn new() -> Self {
        Self {
            buckets: BTreeMap::new(),
            entries: 0,
        }
    }

    pub(in crate::engines::prop_inst) fn insert(
        &mut self,
        fact: &'a CanonicalTerm<G>,
        budget: &mut BudgetTracker,
    ) -> Option<()> {
        if self.entries >= 128 || !budget.consume_work(1) {
            return None;
        }
        self.entries += 1;
        self.buckets.entry(head(fact)).or_default().push(fact);
        Some(())
    }

    pub(in crate::engines::prop_inst) fn matching(
        &self,
        pattern: &CanonicalTerm<G>,
        slots: &mut [Option<CanonicalTerm<G>>],
        budget: &mut BudgetTracker,
    ) -> Option<&'a CanonicalTerm<G>> {
        if !budget.consume_work(1) {
            return None;
        }
        for &fact in self.buckets.get(&head(pattern))? {
            if !budget.consume_work(1) {
                return None;
            }
            let mut candidate = slots.to_vec();
            if match_pattern(pattern, fact, slots.len(), 0, &mut candidate) {
                slots.clone_from_slice(&candidate);
                return Some(fact);
            }
        }
        None
    }
}
