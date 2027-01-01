//! Search order is a view of the current consumer, never an object identity.
//! Legacy callers with no ordered graph keep the original increasing-slot order.
use super::*;
use std::collections::HashMap;

/// A monotone postorder needs no table, even with gaps in the owner space.
/// For other orders, share one sparse table across the active driver's indices.
#[derive(Debug, Clone, Default)]
pub(super) struct SearchOrder(Option<Arc<HashMap<u32, u32>>>);

impl ModuleDriver {
    /// Install a checked permutation of the existing visible owners, in the
    /// order a standalone traversal of this consumer would finish them.
    /// Call after assembling imports (including any seed), before checking.
    /// This cannot grant access to additional declarations.
    pub fn set_search_order(&mut self, postorder: &[u32]) -> Result<(), CheckingError> {
        let invalid = || CheckingError::ModuleArtifact("invalid consumer search order".into());
        let mask = self.visible_modules.as_deref().ok_or_else(invalid)?;
        if postorder.last() != Some(&self.current_module)
            || postorder.contains(&BUILTIN_MODULE_ID)
            || ModuleMask::from_ids(postorder) != *mask
        {
            return Err(invalid());
        }
        self.search_order = if postorder.windows(2).all(|pair| pair[0] < pair[1]) {
            SearchOrder::default()
        } else {
            let mut ranks = HashMap::with_capacity(postorder.len());
            for (rank, &owner) in postorder.iter().enumerate() {
                if ranks.insert(owner, rank as u32).is_some() {
                    return Err(invalid());
                }
            }
            SearchOrder(Some(Arc::new(ranks)))
        };
        // The same classification buckets feed elaboration, recursion,
        // structural checking and proof search. Keep indices into the
        // original declaration vector valid across seed restoration.
        for bucket in self.classifications_by_concl.values_mut() {
            if bucket.len() > 1 {
                bucket.sort_unstable_by_key(|&i| {
                    (self.search_order.owner(self.classifications[i].0), i)
                });
            }
        }
        self.compositions
            .sort_by_key(|(owner, _)| self.search_order.owner(*owner));
        Ok(())
    }
}

impl SearchOrder {
    pub(super) fn same_view(&self, previous: &Self) -> bool {
        match (&self.0, &previous.0) {
            (None, None) => true,
            (Some(a), Some(b)) => Arc::ptr_eq(a, b),
            _ => false,
        }
    }

    #[inline]
    pub(super) fn owner(&self, owner: u32) -> u32 {
        self.0
            .as_ref()
            .and_then(|map| map.get(&owner))
            .copied()
            .unwrap_or(owner)
    }

    /// Globals are ordered by module postorder then by declaration number.
    /// Builtins occupy a separate namespace and already have stable keys.
    #[inline]
    pub(super) fn global(&self, id: GlobalId) -> u64 {
        if self.0.is_none() || id.0 >= 1 << 63 {
            return id.0;
        }
        let owner = self.owner((id.0 >> 32) as u32);
        (u64::from(owner) << 32) | (id.0 & u64::from(u32::MAX))
    }

    pub(super) fn globals(&self, ids: &BTreeSet<GlobalId>) -> Vec<GlobalId> {
        let mut out: Vec<_> = ids.iter().copied().collect();
        if self.0.is_some() {
            out.sort_unstable_by_key(|&g| self.global(g));
        }
        out
    }

    /// Avoid allocating for the usual owner-monotone case. For reordered
    /// consumers, traverse each side of a reachability edge in source order.
    pub(super) fn enqueue(
        &self,
        queue: &mut Vec<GlobalId>,
        seen: &mut BTreeSet<GlobalId>,
        ids: &BTreeSet<GlobalId>,
    ) {
        let start = queue.len();
        queue.extend(ids.iter().copied().filter(|&g| seen.insert(g)));
        if self.0.is_some() {
            queue[start..].sort_unstable_by_key(|&g| self.global(g));
        }
    }

    /// A seed and its deltas may contribute rows in either order. Preserve
    /// the declaration order of rows belonging to the same module.
    pub(super) fn rows<'a, T>(&self, rows: &'a [T], owner: impl Fn(&T) -> u32) -> Vec<&'a T> {
        let mut ordered: Vec<_> = rows.iter().collect();
        ordered.sort_by_key(|row| self.owner(owner(row)));
        ordered
    }

    pub(super) fn fields<'a, T>(
        &self,
        table: &'a BTreeMap<(GlobalId, GlobalId), T>,
        head: GlobalId,
        active: &BTreeSet<GlobalId>,
    ) -> Vec<&'a T> {
        let mut rows: Vec<_> = table
            .range((head, GlobalId(0))..=(head, GlobalId(u64::MAX)))
            .filter(|((_, field), _)| active.contains(field))
            .collect();
        if self.0.is_some() {
            rows.sort_unstable_by_key(|((_, field), _)| self.global(*field));
        }
        rows.into_iter().map(|(_, laws)| laws).collect()
    }
}
