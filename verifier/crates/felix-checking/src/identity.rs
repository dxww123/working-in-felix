//! Compact global object identities and validated object-closure typing snapshots
//! (`Felix.Checking.Identity`).

use std::borrow::Borrow;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

use felix_core::{CoreType, FrozenCheckedCore, GlobalTyping};

/// Sentinel module owner for compiler builtins (`record`, `onesorted_structure`,
/// canonical field selectors/projections, datatype pair basis) that are visible
/// in every module regardless of its import closure.
pub const BUILTIN_MODULE_ID: u32 = u32::MAX;

/// Upper bound (exclusive) for the O(1) dense inline bitset in `ModuleMask`.
/// Larger module IDs are stored sparsely in `high` so a large module ID (e.g. `1 << 30`)
/// never triggers a multi-hundred-MiB dense bitvec allocation.
pub(crate) const DENSE_MASK_LIMIT: u32 = 4096;

/// Compact O(1)-lookup bitset (with sparse overflow for large IDs) representing
/// the transitive import closure (including self) of the currently checked module.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ModuleMask {
    pub(crate) bits: Vec<u64>,
    pub(crate) high: BTreeSet<u32>,
}

impl ModuleMask {
    pub fn from_ids(ids: &[u32]) -> Self {
        let mut mask = Self::default();
        for &id in ids {
            mask.insert(id);
        }
        mask
    }

    pub(crate) fn trim_trailing_zeros(&mut self) {
        while self.bits.last() == Some(&0) {
            self.bits.pop();
        }
    }

    pub fn insert(&mut self, id: u32) {
        if id == BUILTIN_MODULE_ID {
            return;
        }
        if id < DENSE_MASK_LIMIT {
            let word = (id as usize) >> 6;
            if word >= self.bits.len() {
                self.bits.resize(word + 1, 0);
            }
            self.bits[word] |= 1u64 << (id & 63);
        } else {
            self.high.insert(id);
        }
    }

    pub fn union_with(&mut self, other: &ModuleMask) {
        if self.bits.len() < other.bits.len() {
            self.bits.resize(other.bits.len(), 0);
        }
        for (dst, &src) in self.bits.iter_mut().zip(other.bits.iter()) {
            *dst |= src;
        }
        self.trim_trailing_zeros();
        self.high.extend(other.high.iter().copied());
    }

    #[inline]
    pub fn contains(&self, id: u32) -> bool {
        if id == BUILTIN_MODULE_ID {
            return true;
        }
        if id < DENSE_MASK_LIMIT {
            let word = (id as usize) >> 6;
            self.bits
                .get(word)
                .is_some_and(|w| (w & (1u64 << (id & 63))) != 0)
        } else {
            self.high.contains(&id)
        }
    }

    /// True iff every module ID in `self` is also present in `other` (`R18-G7-P1-2`).
    pub fn is_subset_of(&self, other: &ModuleMask) -> bool {
        for (i, &w) in self.bits.iter().enumerate() {
            if w != 0 {
                let ow = other.bits.get(i).copied().unwrap_or(0);
                if (w & !ow) != 0 {
                    return false;
                }
            }
        }
        self.high.iter().all(|id| other.high.contains(id))
    }
}

/// True iff `owner` is visible under optional module visibility mask `mask`.
#[inline]
pub fn is_owner_visible(mask: Option<&ModuleMask>, owner: u32) -> bool {
    match mask {
        Some(m) => m.contains(owner),
        None => true,
    }
}

/// Visibility-scoped key-value map supporting O(1) module switching without cloning.
///
/// Multiple unrelated modules can define identically named entries without colliding;
/// every lookup and iteration exposes only entries whose owning module is in the
/// active `visible_modules` mask (or `BUILTIN_MODULE_ID`).
#[derive(Clone, Debug)]
pub struct ScopedTable<K, V> {
    pub(crate) entries: BTreeMap<K, Vec<(u32, V)>>,
    pub(crate) current_module: u32,
    pub(crate) visible_modules: Option<Arc<ModuleMask>>,
}

impl<K, V> Default for ScopedTable<K, V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K, V> ScopedTable<K, V> {
    pub fn new() -> Self {
        Self {
            entries: BTreeMap::new(),
            current_module: 0,
            visible_modules: None,
        }
    }

    pub fn set_current_module(&mut self, module_id: u32) {
        self.current_module = module_id;
    }

    pub fn set_module_visibility(&mut self, module_id: u32, mask: Option<Arc<ModuleMask>>) {
        self.current_module = module_id;
        self.visible_modules = mask;
    }

    #[inline]
    fn owner_visible(&self, owner: u32) -> bool {
        is_owner_visible(self.visible_modules.as_deref(), owner)
    }
}

impl<K: Ord, V> ScopedTable<K, V> {
    /// Detect ambiguous imported bindings before installing a new module scope.
    /// Repeated imports of the same owner occupy only one bucket entry.
    pub fn first_conflict_in(&self, mask: &ModuleMask) -> Option<(&K, u32, u32)> {
        self.entries.iter().find_map(|(key, bucket)| {
            let mut owners = bucket.iter().filter(|(owner, _)| mask.contains(*owner));
            let first = owners.next()?.0;
            let second = owners.next()?.0;
            Some((key, first, second))
        })
    }

    /// Targeted O(|keys| log N) conflict check over only the keys touched by newly merged
    /// delta modules (`R19-G7-P1-1`).
    pub fn first_conflict_for_keys_in<'a, I>(
        &self,
        keys: I,
        mask: &ModuleMask,
    ) -> Option<(&K, u32, u32)>
    where
        I: IntoIterator<Item = &'a K>,
        K: 'a,
    {
        for key in keys {
            if let Some((stored, bucket)) = self.entries.get_key_value(key) {
                let mut owners = bucket.iter().filter(|(owner, _)| mask.contains(*owner));
                if let (Some((first, _)), Some((second, _))) = (owners.next(), owners.next()) {
                    return Some((stored, *first, *second));
                }
            }
        }
        None
    }

    pub fn get_with_owner<Q>(&self, key: &Q) -> Option<(u32, &V)>
    where
        K: Borrow<Q>,
        Q: Ord + ?Sized,
    {
        self.entries
            .get(key)?
            .iter()
            .rev()
            .find(|(owner, _)| self.owner_visible(*owner))
            .map(|(owner, value)| (*owner, value))
    }

    pub fn insert(&mut self, key: K, val: V) {
        let owner = self.current_module;
        self.insert_owned(owner, key, val);
    }

    pub fn insert_owned(&mut self, owner: u32, key: K, val: V) {
        let bucket = self.entries.entry(key).or_default();
        if let Some(pos) = bucket.iter().position(|(o, _)| *o == owner) {
            bucket.remove(pos);
        }
        bucket.push((owner, val));
    }

    pub fn remove_current<Q>(&mut self, key: &Q) -> Option<V>
    where
        K: Borrow<Q>,
        Q: Ord + ?Sized,
    {
        let owner = self.current_module;
        let bucket = self.entries.get_mut(key)?;
        let pos = bucket.iter().rposition(|(o, _)| *o == owner)?;
        let (_, val) = bucket.remove(pos);
        if bucket.is_empty() {
            self.entries.remove(key);
        }
        Some(val)
    }

    pub fn get<Q>(&self, key: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
        Q: Ord + ?Sized,
    {
        let bucket = self.entries.get(key)?;
        bucket
            .iter()
            .rev()
            .find(|(o, _)| self.owner_visible(*o))
            .map(|(_, v)| v)
    }

    pub fn get_mut<Q>(&mut self, key: &Q) -> Option<&mut V>
    where
        K: Borrow<Q>,
        Q: Ord + ?Sized,
    {
        let mask = self.visible_modules.clone();
        let bucket = self.entries.get_mut(key)?;
        bucket
            .iter_mut()
            .rev()
            .find(|(o, _)| is_owner_visible(mask.as_deref(), *o))
            .map(|(_, v)| v)
    }

    pub fn contains_key<Q>(&self, key: &Q) -> bool
    where
        K: Borrow<Q>,
        Q: Ord + ?Sized,
    {
        self.get(key).is_some()
    }

    pub fn iter(&self) -> impl Iterator<Item = (&K, &V)> {
        let mask = self.visible_modules.as_deref();
        self.entries.iter().filter_map(move |(k, bucket)| {
            bucket
                .iter()
                .rev()
                .find(|(o, _)| is_owner_visible(mask, *o))
                .map(|(_, v)| (k, v))
        })
    }

    pub fn values(&self) -> impl Iterator<Item = &V> {
        self.iter().map(|(_, v)| v)
    }

    pub fn keys(&self) -> impl Iterator<Item = &K> {
        self.iter().map(|(k, _)| k)
    }

    pub fn len(&self) -> usize {
        if self.visible_modules.is_none() {
            self.entries.len()
        } else {
            self.iter().count()
        }
    }

    pub fn is_empty(&self) -> bool {
        if self.visible_modules.is_none() {
            self.entries.is_empty()
        } else {
            self.iter().next().is_none()
        }
    }

    pub fn to_visible_map(&self) -> BTreeMap<K, V>
    where
        K: Clone,
        V: Clone,
    {
        self.iter().map(|(k, v)| (k.clone(), v.clone())).collect()
    }

    /// Export exactly one owner's entries, irrespective of the active scope.
    pub fn clone_owned_by(&self, owner: u32) -> Self
    where
        K: Clone,
        V: Clone,
    {
        let entries = self
            .entries
            .iter()
            .filter_map(|(key, bucket)| {
                let owned: Vec<_> = bucket
                    .iter()
                    .filter(|(id, _)| *id == owner)
                    .cloned()
                    .collect();
                (!owned.is_empty()).then(|| (key.clone(), owned))
            })
            .collect();
        Self {
            entries,
            current_module: owner,
            visible_modules: None,
        }
    }

    /// Validate repeated exports before publishing any entries. Distinct owners
    /// remain separate; their simultaneous visibility is checked at scope entry.
    /// Single-pass validated merge for private candidate builders (`from_imports_inner`,
    /// `R16-G7-P2-3`): performs conflict validation and insertion in one `BTreeMap::entry`
    /// lookup per key instead of two full tree lookups. On error, `self` may be partially
    /// mutated and must be discarded by the caller.
    pub(crate) fn merge_from_on_candidate(&mut self, other: &Self) -> Result<(), IdentityMergeError>
    where
        K: Clone + std::fmt::Debug,
        V: Clone + PartialEq,
    {
        for (key, incoming) in &other.entries {
            for (position, (owner, value)) in incoming.iter().enumerate() {
                if incoming[..position]
                    .iter()
                    .any(|(o, v)| o == owner && v != value)
                {
                    return Err(IdentityMergeError::ConflictingEntry {
                        key: format!("{key:?}"),
                        owner: *owner,
                    });
                }
            }
            match self.entries.entry(key.clone()) {
                std::collections::btree_map::Entry::Vacant(vac) => {
                    vac.insert(incoming.clone());
                }
                std::collections::btree_map::Entry::Occupied(mut occ) => {
                    let target = occ.get_mut();
                    for (owner, value) in incoming {
                        if let Some((_, existing)) = target
                            .iter()
                            .find(|(existing_owner, _)| existing_owner == owner)
                        {
                            if existing != value {
                                return Err(IdentityMergeError::ConflictingEntry {
                                    key: format!("{key:?}"),
                                    owner: *owner,
                                });
                            }
                        } else {
                            target.push((*owner, value.clone()));
                        }
                    }
                }
            }
        }
        Ok(())
    }

    pub fn merge_from(&mut self, other: &Self) -> Result<(), IdentityMergeError>
    where
        K: Clone + std::fmt::Debug,
        V: Clone + PartialEq,
    {
        self.validate_merge(other)?;
        for (key, bucket) in &other.entries {
            if let Some(target) = self.entries.get_mut(key) {
                for (owner, value) in bucket {
                    if !target.iter().any(|(existing, _)| existing == owner) {
                        target.push((*owner, value.clone()));
                    }
                }
            } else {
                self.entries.insert(key.clone(), bucket.clone());
            }
        }
        Ok(())
    }

    pub(crate) fn merge_from_validated(&mut self, other: &Self)
    where
        K: Clone,
        V: Clone + PartialEq,
    {
        for (key, incoming) in &other.entries {
            if let Some(target) = self.entries.get_mut(key) {
                for (owner, value) in incoming {
                    if !target.iter().any(|(existing_owner, existing)| {
                        existing_owner == owner && existing == value
                    }) {
                        target.push((*owner, value.clone()));
                    }
                }
            } else {
                self.entries.insert(key.clone(), incoming.clone());
            }
        }
    }

    pub(crate) fn validate_merge(&self, other: &Self) -> Result<(), IdentityMergeError>
    where
        K: std::fmt::Debug,
        V: PartialEq,
    {
        for (key, incoming) in &other.entries {
            for (position, (owner, value)) in incoming.iter().enumerate() {
                let conflict = incoming[..position]
                    .iter()
                    .chain(self.entries.get(key).into_iter().flatten())
                    .any(|(existing_owner, existing)| existing_owner == owner && existing != value);
                if conflict {
                    return Err(IdentityMergeError::ConflictingEntry {
                        key: format!("{key:?}"),
                        owner: *owner,
                    });
                }
            }
        }
        Ok(())
    }
}

#[derive(Debug)]
pub struct ScopedTableIter<'a, K, V> {
    inner: std::collections::btree_map::Iter<'a, K, Vec<(u32, V)>>,
    mask: Option<&'a ModuleMask>,
}

impl<'a, K, V> Iterator for ScopedTableIter<'a, K, V> {
    type Item = (&'a K, &'a V);

    fn next(&mut self) -> Option<Self::Item> {
        for (k, bucket) in self.inner.by_ref() {
            if let Some((_, v)) = bucket
                .iter()
                .rev()
                .find(|(o, _)| is_owner_visible(self.mask, *o))
            {
                return Some((k, v));
            }
        }
        None
    }
}

impl<'a, K: Ord, V> IntoIterator for &'a ScopedTable<K, V> {
    type Item = (&'a K, &'a V);
    type IntoIter = ScopedTableIter<'a, K, V>;

    fn into_iter(self) -> Self::IntoIter {
        ScopedTableIter {
            inner: self.entries.iter(),
            mask: self.visible_modules.as_deref(),
        }
    }
}

/// Visibility-scoped set of keys supporting O(1) module switching.
#[derive(Clone, Debug)]
pub struct ScopedSet<K> {
    pub(crate) entries: BTreeMap<K, Vec<u32>>,
    pub(crate) current_module: u32,
    pub(crate) visible_modules: Option<Arc<ModuleMask>>,
}

impl<K> Default for ScopedSet<K> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K> ScopedSet<K> {
    pub fn new() -> Self {
        Self {
            entries: BTreeMap::new(),
            current_module: 0,
            visible_modules: None,
        }
    }

    pub fn set_current_module(&mut self, module_id: u32) {
        self.current_module = module_id;
    }

    pub fn set_module_visibility(&mut self, module_id: u32, mask: Option<Arc<ModuleMask>>) {
        self.current_module = module_id;
        self.visible_modules = mask;
    }
}

impl<K: Ord> ScopedSet<K> {
    pub fn insert(&mut self, key: K) {
        let owner = self.current_module;
        let owners = self.entries.entry(key).or_default();
        if !owners.contains(&owner) {
            owners.push(owner);
        }
    }

    pub fn contains<Q>(&self, key: &Q) -> bool
    where
        K: Borrow<Q>,
        Q: Ord + ?Sized,
    {
        let mask = self.visible_modules.as_deref();
        self.entries
            .get(key)
            .is_some_and(|owners| owners.iter().any(|&o| is_owner_visible(mask, o)))
    }

    pub fn iter(&self) -> impl Iterator<Item = &K> {
        let mask = self.visible_modules.as_deref();
        self.entries.iter().filter_map(move |(k, owners)| {
            owners
                .iter()
                .any(|&o| is_owner_visible(mask, o))
                .then_some(k)
        })
    }

    pub fn clone_owned_by(&self, owner: u32) -> Self
    where
        K: Clone,
    {
        let entries = self
            .entries
            .iter()
            .filter(|(_, owners)| owners.contains(&owner))
            .map(|(key, _)| (key.clone(), vec![owner]))
            .collect();
        Self {
            entries,
            current_module: owner,
            visible_modules: None,
        }
    }

    pub fn merge_from(&mut self, other: &Self) -> Result<(), IdentityMergeError>
    where
        K: Clone,
    {
        for (key, owners) in &other.entries {
            let target = self.entries.entry(key.clone()).or_default();
            for owner in owners {
                if !target.contains(owner) {
                    target.push(*owner);
                }
            }
        }
        Ok(())
    }
}

/// Stable compact global identifier within a checked theory.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct GlobalId(pub u64);

impl GlobalId {
    /// Contiguous inclusive `GlobalId` range owned by `owner` (including `BUILTIN_MODULE_ID`),
    /// enabling `O(log N + |owned|)` `BTreeMap::range` queries instead of full scans (`R19-G7-P1-2`).
    #[inline]
    pub fn owner_range(owner: u32) -> std::ops::RangeInclusive<Self> {
        if owner == BUILTIN_MODULE_ID {
            Self(BUILTIN_NAMESPACE)..=Self(u64::MAX)
        } else {
            let base = u64::from(owner) << 32;
            Self(base)..=Self(base | u64::from(u32::MAX))
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GlobalObjectInfo {
    pub id: GlobalId,
    pub name: String,
    pub core_type: CoreType,
    pub definition: Option<FrozenCheckedCore<GlobalId>>,
    pub owner: u32,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum IdentityMergeError {
    ConflictingEntry { key: String, owner: u32 },
    ConflictingGlobal { id: GlobalId },
    InvalidOwner(u32),
    ExhaustedOwner(u32),
    InvalidGlobalIdentity { id: GlobalId, owner: u32 },
    DefinitionTypeMismatch { id: GlobalId },
    ExhaustedTypingSequence,
}

impl std::fmt::Display for IdentityMergeError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "incompatible module identities: {self:?}")
    }
}

impl std::error::Error for IdentityMergeError {}

const BUILTIN_NAMESPACE: u64 = 1 << 63;

/// Fast zero-dependency deterministic hasher for `GlobalId` typing lookups (`R20-G7-P1-5`).
#[derive(Default)]
struct GlobalIdFxHasher(u64);

impl std::hash::Hasher for GlobalIdFxHasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 = (self.0.rotate_left(5) ^ u64::from(b)).wrapping_mul(0x517cc1b727220a95);
        }
    }
    #[inline]
    fn write_u64(&mut self, i: u64) {
        self.0 = (self.0.rotate_left(5) ^ i).wrapping_mul(0x517cc1b727220a95);
    }
}

type TypingEntries =
    HashMap<GlobalId, (CoreType, u32, usize), std::hash::BuildHasherDefault<GlobalIdFxHasher>>;

/// Names are complete semantic keys supplied by compiler builtin constructors.
/// The truncated digest selects a slot only: full names, types and checked
/// definitions are still compared before any slot is reused.
fn builtin_id(name: &str) -> GlobalId {
    let mut key = b"felix-builtin-global-v1\0".to_vec();
    key.extend_from_slice(name.as_bytes());
    let digest = felix_store::ContentHash::sha256(&key).0;
    let mut bytes = [0u8; 8];
    bytes.copy_from_slice(&digest[..8]);
    GlobalId(u64::from_be_bytes(bytes) | BUILTIN_NAMESPACE)
}

/// Validated closure of visible global objects, owning `GlobalTyping<GlobalId>` snapshots.
#[derive(Debug)]
pub struct ObjectClosure {
    objects: BTreeMap<GlobalId, GlobalObjectInfo>,
    by_name: ScopedTable<String, GlobalId>,
    /// Copy-on-write lock-free sparse typing table (`R20-G7-P1-5`): `global_typing()` takes an
    /// O(1) `Arc::clone` with zero `RwLock` contention on lookup, and mutations copy only when
    /// an active snapshot shares the map.
    entries_sparse: Arc<TypingEntries>,
    current_module: u32,
    visible_modules: Option<Arc<ModuleMask>>,
    next_ordinals: BTreeMap<u32, u64>,
    next_sequence: usize,
}

impl Default for ObjectClosure {
    fn default() -> Self {
        Self::new()
    }
}

impl Clone for ObjectClosure {
    fn clone(&self) -> Self {
        Self {
            objects: self.objects.clone(),
            by_name: self.by_name.clone(),
            entries_sparse: Arc::clone(&self.entries_sparse),
            current_module: self.current_module,
            visible_modules: self.visible_modules.clone(),
            next_ordinals: self.next_ordinals.clone(),
            next_sequence: self.next_sequence,
        }
    }
}

impl ObjectClosure {
    pub fn new() -> Self {
        Self {
            objects: BTreeMap::new(),
            by_name: ScopedTable::new(),
            entries_sparse: Arc::new(TypingEntries::default()),
            current_module: 0,
            visible_modules: None,
            next_ordinals: BTreeMap::new(),
            next_sequence: 0,
        }
    }

    pub fn set_current_module(&mut self, module_id: u32) {
        self.current_module = module_id;
        self.by_name.set_current_module(module_id);
    }

    pub fn set_module_visibility(&mut self, module_id: u32, mask: Option<Arc<ModuleMask>>) {
        self.current_module = module_id;
        self.visible_modules = mask.clone();
        self.by_name.set_module_visibility(module_id, mask);
    }

    pub fn is_global_visible(&self, id: GlobalId) -> bool {
        self.objects
            .get(&id)
            .is_some_and(|info| is_owner_visible(self.visible_modules.as_deref(), info.owner))
    }

    /// Canonical aliases (notably shared field projections) may have several
    /// owners, but one visible name must never denote different object IDs.
    pub fn first_name_conflict_in(&self, mask: &ModuleMask) -> Option<(&String, u32, u32)> {
        self.by_name.entries.iter().find_map(|(name, bucket)| {
            let mut entries = bucket.iter().filter(|(owner, _)| mask.contains(*owner));
            let (first_owner, first_id) = entries.next()?;
            entries
                .find(|(_, id)| id != first_id)
                .map(|(owner, _)| (name, *first_owner, *owner))
        })
    }

    pub fn first_name_conflict_for_keys_in<'a, I>(
        &self,
        names: I,
        mask: &ModuleMask,
    ) -> Option<(&String, u32, u32)>
    where
        I: IntoIterator<Item = &'a String>,
    {
        for name in names {
            if let Some((stored, bucket)) = self.by_name.entries.get_key_value(name) {
                let mut entries = bucket.iter().filter(|(owner, _)| mask.contains(*owner));
                if let Some((first_owner, first_id)) = entries.next() {
                    if let Some((second_owner, _)) = entries.find(|(_, id)| id != first_id) {
                        return Some((stored, *first_owner, *second_owner));
                    }
                }
            }
        }
        None
    }

    fn try_register_with_owner(
        &mut self,
        owner: u32,
        name: String,
        core_type: CoreType,
        definition: Option<FrozenCheckedCore<GlobalId>>,
        bind_name: bool,
    ) -> Result<GlobalId, IdentityMergeError> {
        let id = if owner == BUILTIN_MODULE_ID {
            builtin_id(&name)
        } else {
            if owner >= (1 << 31) {
                return Err(IdentityMergeError::InvalidOwner(owner));
            }
            let ordinal = self.next_ordinals.get(&owner).copied().unwrap_or(0);
            let ordinal =
                u32::try_from(ordinal).map_err(|_| IdentityMergeError::ExhaustedOwner(owner))?;
            GlobalId((u64::from(owner) << 32) | u64::from(ordinal))
        };
        let info = GlobalObjectInfo {
            id,
            name,
            core_type,
            definition,
            owner,
        };
        Self::validate_object(&info)?;
        if let Some(existing) = self.objects.get(&id) {
            if owner != BUILTIN_MODULE_ID || existing != &info {
                return Err(IdentityMergeError::ConflictingGlobal { id });
            }
            if bind_name {
                self.by_name.insert_owned(owner, info.name, id);
            }
            return Ok(id);
        }
        let next_sequence = self
            .next_sequence
            .checked_add(1)
            .ok_or(IdentityMergeError::ExhaustedTypingSequence)?;
        if bind_name {
            self.by_name.insert_owned(owner, info.name.clone(), id);
        }
        Arc::make_mut(&mut self.entries_sparse)
            .insert(id, (info.core_type.clone(), owner, self.next_sequence));
        self.next_sequence = next_sequence;
        if owner != BUILTIN_MODULE_ID {
            self.next_ordinals
                .insert(owner, (id.0 & u64::from(u32::MAX)) + 1);
        }
        self.objects.insert(id, info);
        Ok(id)
    }

    pub fn register(
        &mut self,
        name: impl Into<String>,
        core_type: CoreType,
        definition: Option<FrozenCheckedCore<GlobalId>>,
    ) -> GlobalId {
        self.try_register(name, core_type, definition)
            .expect("global registration must preserve module identity")
    }

    pub fn try_register(
        &mut self,
        name: impl Into<String>,
        core_type: CoreType,
        definition: Option<FrozenCheckedCore<GlobalId>>,
    ) -> Result<GlobalId, IdentityMergeError> {
        self.try_register_with_owner(
            self.current_module,
            name.into(),
            core_type,
            definition,
            true,
        )
    }

    /// Register a module-owned `GlobalId` without binding its surface name in `by_name`
    /// (used for nominal per-structure field selectors and projections so unrelated
    /// structures declaring the same field symbol never collide).
    pub fn try_register_id_only(
        &mut self,
        name: impl Into<String>,
        core_type: CoreType,
        definition: Option<FrozenCheckedCore<GlobalId>>,
    ) -> Result<GlobalId, IdentityMergeError> {
        self.try_register_with_owner(
            self.current_module,
            name.into(),
            core_type,
            definition,
            false,
        )
    }

    /// Register a compiler-internal builtin visible across all modules.
    pub fn register_builtin(
        &mut self,
        name: impl Into<String>,
        core_type: CoreType,
        definition: Option<FrozenCheckedCore<GlobalId>>,
    ) -> GlobalId {
        self.try_register_builtin(name, core_type, definition)
            .expect("builtin registration must preserve semantic identity")
    }

    pub fn try_register_builtin(
        &mut self,
        name: impl Into<String>,
        core_type: CoreType,
        definition: Option<FrozenCheckedCore<GlobalId>>,
    ) -> Result<GlobalId, IdentityMergeError> {
        self.try_register_with_owner(BUILTIN_MODULE_ID, name.into(), core_type, definition, true)
    }

    /// Register a canonical builtin `GlobalId` (typed in every module's `GlobalTyping`)
    /// without binding its surface name globally; declaring modules expose the name
    /// in their own scope via `alias_name`.
    pub fn register_builtin_id_only(
        &mut self,
        name: impl Into<String>,
        core_type: CoreType,
        definition: Option<FrozenCheckedCore<GlobalId>>,
    ) -> GlobalId {
        self.try_register_builtin_id_only(name, core_type, definition)
            .expect("builtin registration must preserve semantic identity")
    }

    pub fn try_register_builtin_id_only(
        &mut self,
        name: impl Into<String>,
        core_type: CoreType,
        definition: Option<FrozenCheckedCore<GlobalId>>,
    ) -> Result<GlobalId, IdentityMergeError> {
        self.try_register_with_owner(BUILTIN_MODULE_ID, name.into(), core_type, definition, false)
    }

    fn validate_object(info: &GlobalObjectInfo) -> Result<(), IdentityMergeError> {
        let valid_id = if info.owner == BUILTIN_MODULE_ID {
            info.id == builtin_id(&info.name)
        } else {
            info.owner < (1 << 31) && (info.id.0 >> 32) == u64::from(info.owner)
        };
        if !valid_id {
            return Err(IdentityMergeError::InvalidGlobalIdentity {
                id: info.id,
                owner: info.owner,
            });
        }
        if info
            .definition
            .as_ref()
            .is_some_and(|definition| definition.core_type() != &info.core_type)
        {
            return Err(IdentityMergeError::DefinitionTypeMismatch { id: info.id });
        }
        Ok(())
    }

    /// Explicitly isolate a worker's append-only typing arena from its parent.
    pub fn deep_clone(&self) -> Self {
        self.clone()
    }

    pub fn clone_owned_by(&self, owner: u32) -> Self {
        let objects = self
            .objects
            .range(GlobalId::owner_range(owner))
            .filter(|(_, info)| info.owner == owner)
            .map(|(id, info)| (*id, info.clone()))
            .collect();
        Self::from_cache_parts(objects, self.by_name.clone_owned_by(owner), owner, None)
            .expect("filtering a validated closure preserves object identities")
    }

    /// Single-pass validated merge for private candidate builders (`from_imports_inner`,
    /// `R16-G7-P2-3`): avoids double `BTreeMap` lookups on `by_name` while validating every
    /// newly imported `GlobalObjectInfo`. On error, `self` may be partially mutated and must
    /// be discarded by the caller.
    pub(crate) fn merge_from_on_candidate(
        &mut self,
        other: &Self,
    ) -> Result<(), IdentityMergeError> {
        let mut to_insert: Vec<(GlobalId, &GlobalObjectInfo)> = Vec::new();
        for (id, info) in &other.objects {
            if let Some(existing) = self.objects.get(id) {
                if existing != info {
                    return Err(IdentityMergeError::ConflictingGlobal { id: *id });
                }
                continue;
            }
            Self::validate_object(info)?;
            if id != &info.id {
                return Err(IdentityMergeError::InvalidGlobalIdentity {
                    id: *id,
                    owner: info.owner,
                });
            }
            to_insert.push((*id, info));
        }
        self.next_sequence
            .checked_add(to_insert.len())
            .ok_or(IdentityMergeError::ExhaustedTypingSequence)?;
        self.by_name.merge_from_on_candidate(&other.by_name)?;
        if !to_insert.is_empty() {
            let entries = Arc::make_mut(&mut self.entries_sparse);
            for (id, info) in to_insert {
                entries.insert(id, (info.core_type.clone(), info.owner, self.next_sequence));
                self.next_sequence += 1;
                if info.owner != BUILTIN_MODULE_ID {
                    let next = (id.0 & u64::from(u32::MAX)) + 1;
                    let ordinal = self.next_ordinals.entry(info.owner).or_default();
                    *ordinal = (*ordinal).max(next);
                }
                self.objects.insert(id, info.clone());
            }
        }
        Ok(())
    }

    /// Merge module exports transactionally. Repeated owners must describe the
    /// exact same objects and aliases; a digest collision can never select one.
    pub fn merge_from(&mut self, other: &Self) -> Result<(), IdentityMergeError> {
        self.by_name.validate_merge(&other.by_name)?;
        let mut to_insert: Vec<(GlobalId, &GlobalObjectInfo)> = Vec::new();
        for (id, info) in &other.objects {
            if let Some(existing) = self.objects.get(id) {
                if existing != info {
                    return Err(IdentityMergeError::ConflictingGlobal { id: *id });
                }
                continue;
            }
            // Only validate (and SHA-256 hash builtin names) for genuinely new objects
            // not already validated inside `self.objects` (`R14-G7-P1-3`).
            Self::validate_object(info)?;
            if id != &info.id {
                return Err(IdentityMergeError::InvalidGlobalIdentity {
                    id: *id,
                    owner: info.owner,
                });
            }
            to_insert.push((*id, info));
        }
        self.next_sequence
            .checked_add(to_insert.len())
            .ok_or(IdentityMergeError::ExhaustedTypingSequence)?;
        // All fallible validation precedes mutation, including the alias table (`R13-G7-P3-5`).
        self.by_name.merge_from_validated(&other.by_name);
        if !to_insert.is_empty() {
            let entries = Arc::make_mut(&mut self.entries_sparse);
            for (id, info) in to_insert {
                entries.insert(id, (info.core_type.clone(), info.owner, self.next_sequence));
                self.next_sequence += 1;
                if info.owner != BUILTIN_MODULE_ID {
                    let next = (id.0 & u64::from(u32::MAX)) + 1;
                    let ordinal = self.next_ordinals.entry(info.owner).or_default();
                    *ordinal = (*ordinal).max(next);
                }
                self.objects.insert(id, info.clone());
            }
        }
        Ok(())
    }

    /// Rebuild a decoded or owner-filtered closure without trusting serialized
    /// counters or typing arenas. Cache decoding must separately admit checked
    /// definitions against the complete decoded dependency typing snapshot.
    pub(crate) fn from_cache_parts(
        objects: BTreeMap<GlobalId, GlobalObjectInfo>,
        by_name: ScopedTable<String, GlobalId>,
        current_module: u32,
        visible_modules: Option<Arc<ModuleMask>>,
    ) -> Result<Self, IdentityMergeError> {
        if current_module != BUILTIN_MODULE_ID && current_module >= (1 << 31) {
            return Err(IdentityMergeError::InvalidOwner(current_module));
        }
        let mut closure = Self::new();
        closure.by_name.merge_from(&by_name)?;
        let mut entries = TypingEntries::with_capacity_and_hasher(
            objects.len(),
            std::hash::BuildHasherDefault::default(),
        );
        for (id, info) in &objects {
            Self::validate_object(info)?;
            if id != &info.id {
                return Err(IdentityMergeError::InvalidGlobalIdentity {
                    id: *id,
                    owner: info.owner,
                });
            }
            entries.insert(
                *id,
                (info.core_type.clone(), info.owner, closure.next_sequence),
            );
            closure.next_sequence = closure
                .next_sequence
                .checked_add(1)
                .ok_or(IdentityMergeError::ExhaustedTypingSequence)?;
            if info.owner != BUILTIN_MODULE_ID {
                let next = (id.0 & u64::from(u32::MAX)) + 1;
                let ordinal = closure.next_ordinals.entry(info.owner).or_default();
                *ordinal = (*ordinal).max(next);
            }
        }
        closure.objects = objects;
        closure.entries_sparse = Arc::new(entries);
        closure.set_module_visibility(current_module, visible_modules);
        Ok(closure)
    }

    pub fn alias_name(&mut self, alias: impl Into<String>, id: GlobalId) {
        self.by_name.insert(alias.into(), id);
    }

    pub fn lookup_name(&self, name: &str) -> Option<&GlobalObjectInfo> {
        let id = self.by_name.get(name)?;
        let info = self.objects.get(id)?;
        if is_owner_visible(self.visible_modules.as_deref(), info.owner) {
            Some(info)
        } else {
            None
        }
    }

    pub fn lookup_id(&self, id: GlobalId) -> Option<&GlobalObjectInfo> {
        self.objects.get(&id)
    }

    pub fn objects(&self) -> &BTreeMap<GlobalId, GlobalObjectInfo> {
        &self.objects
    }

    pub(crate) fn by_name(&self) -> &ScopedTable<String, GlobalId> {
        &self.by_name
    }

    pub fn global_typing(&self) -> GlobalTyping<GlobalId> {
        let snapshot_sequence = self.next_sequence;
        let entries = Arc::clone(&self.entries_sparse);
        let mask = self.visible_modules.clone();
        GlobalTyping::from_lookup(move |id: &GlobalId| {
            let (ty, owner, sequence) = entries.get(id)?;
            (*sequence < snapshot_sequence && is_owner_visible(mask.as_deref(), *owner))
                .then(|| ty.clone())
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use felix_core::{check_canonical_core, CanonicalTerm};

    #[test]
    fn global_ids_are_independent_of_worker_and_merge_order() {
        let mut a = ObjectClosure::new();
        a.set_current_module(7);
        let a0 = a.register("a", CoreType::Set, None);
        let a1 = a.register("a_next", CoreType::Prop, None);
        let mut b = ObjectClosure::new();
        b.set_current_module(3);
        let b0 = b.register("b", CoreType::Set, None);
        assert_eq!(a0, GlobalId(7u64 << 32));
        assert_eq!(a1, GlobalId((7u64 << 32) | 1));
        assert_eq!(b0, GlobalId(3u64 << 32));
        let mut ab = a.deep_clone();
        ab.merge_from(&b).unwrap();
        let mut ba = b.deep_clone();
        ba.merge_from(&a).unwrap();
        assert_eq!(ab.objects(), ba.objects());
        ab.merge_from(&a).unwrap();
        assert_eq!(ab.objects(), ba.objects());
        ab.set_current_module(7);
        assert_eq!(
            ab.register("continued", CoreType::Set, None),
            GlobalId((7u64 << 32) | 2)
        );
    }

    #[test]
    fn sparse_typing_snapshots_keep_their_exact_prefix_and_visibility() {
        let mut closure = ObjectClosure::new();
        closure.set_module_visibility(9, Some(Arc::new(ModuleMask::from_ids(&[9]))));
        let existing = closure.register("old", CoreType::Set, None);
        let old = closure.global_typing();
        let mut worker = closure.deep_clone();
        worker.set_current_module(9);
        let later = worker.register("later", CoreType::Prop, None);
        let mut earlier_owner = ObjectClosure::new();
        earlier_owner.set_current_module(1);
        let lower_id = earlier_owner.register("lower", CoreType::Set, None);
        closure.merge_from(&earlier_owner).unwrap();
        assert_eq!(old.lookup(&existing), Some(CoreType::Set));
        assert_eq!(old.lookup(&lower_id), None);
        assert_eq!(old.lookup(&later), None);
        assert_eq!(closure.global_typing().lookup(&later), None);
        assert_eq!(closure.global_typing().lookup(&lower_id), None);
        closure.set_module_visibility(9, Some(Arc::new(ModuleMask::from_ids(&[1, 9]))));
        assert_eq!(
            closure.global_typing().lookup(&lower_id),
            Some(CoreType::Set)
        );
        assert_eq!(old.lookup(&lower_id), None);
        closure.merge_from(&worker).unwrap();
        assert_eq!(closure.global_typing().lookup(&later), Some(CoreType::Prop));
        assert_eq!(old.lookup(&later), None);
    }

    #[test]
    fn builtin_identity_reuse_checks_name_type_and_definition() {
        let mut a = ObjectClosure::new();
        let false_def = check_canonical_core(&a.global_typing(), &CanonicalTerm::Falsum).unwrap();
        let true_def = check_canonical_core(
            &a.global_typing(),
            &CanonicalTerm::imp(CanonicalTerm::Falsum, CanonicalTerm::Falsum),
        )
        .unwrap();
        let key = a
            .try_register_builtin("key", CoreType::Prop, Some(false_def.clone()))
            .unwrap();
        assert_ne!(key.0 & BUILTIN_NAMESPACE, 0);
        let original = a.objects.clone();
        assert_eq!(
            a.try_register_builtin("key", CoreType::Prop, Some(false_def.clone())),
            Ok(key)
        );
        assert!(matches!(
            a.try_register_builtin("key", CoreType::Prop, Some(true_def)),
            Err(IdentityMergeError::ConflictingGlobal { .. })
        ));
        assert!(matches!(
            a.try_register_builtin("key", CoreType::Set, None),
            Err(IdentityMergeError::ConflictingGlobal { .. })
        ));
        assert_eq!(a.objects, original);

        let mut b = ObjectClosure::new();
        b.register_builtin("unrelated", CoreType::Set, None);
        assert_eq!(
            b.try_register_builtin("key", CoreType::Prop, Some(false_def)),
            Ok(key)
        );
        a.merge_from(&b).unwrap();

        // Exercise an occupied digest slot with a different full semantic key.
        // No real hash collision needs to be brute-forced for this boundary.
        let collided_id = builtin_id("different-key");
        let mut collided = a.objects[&key].clone();
        collided.id = collided_id;
        a.objects.insert(collided_id, collided);
        let before = a.objects.clone();
        assert!(matches!(
            a.try_register_builtin("different-key", CoreType::Prop, None),
            Err(IdentityMergeError::ConflictingGlobal { .. })
        ));
        assert_eq!(a.objects, before);
    }

    #[test]
    fn failed_import_does_not_publish_objects_or_types() {
        let mut target = ObjectClosure::new();
        target.set_current_module(9);
        let id = target.register("same", CoreType::Set, None);
        let old = target.global_typing();
        let mut source = ObjectClosure::new();
        source.set_current_module(1);
        let new_id = source.register("new", CoreType::Set, None);
        source.set_current_module(9);
        source.register("same", CoreType::Prop, None);
        assert!(target.merge_from(&source).is_err());
        assert_eq!(target.objects.len(), 1);
        assert_eq!(target.global_typing().lookup(&new_id), None);
        assert_eq!(target.lookup_name("new").map(|info| info.id), None);
        assert_eq!(old.lookup(&id), Some(CoreType::Set));
        assert_eq!(target.global_typing().lookup(&id), Some(CoreType::Set));
    }

    #[test]
    fn owner_exports_filter_aliases_and_merge_repeated_owners_exactly() {
        let mut table = ScopedTable::new();
        table.insert_owned(1, "same".to_string(), 10u32);
        table.insert_owned(2, "same".to_string(), 20u32);
        let one = table.clone_owned_by(1);
        assert_eq!(one.get("same"), Some(&10));
        let mut merged = one.clone();
        merged.merge_from(&one).unwrap();
        assert!(merged
            .first_conflict_in(&ModuleMask::from_ids(&[1]))
            .is_none());
        merged.merge_from(&table.clone_owned_by(2)).unwrap();
        assert!(merged
            .first_conflict_in(&ModuleMask::from_ids(&[1, 2]))
            .is_some());
        let mut bad = one.clone();
        bad.insert_owned(1, "earlier".to_string(), 3);
        bad.insert_owned(1, "same".to_string(), 11);
        assert!(merged.merge_from(&bad).is_err());
        assert_eq!(merged.get("earlier"), None);

        let mut closure = ObjectClosure::new();
        let builtin = closure.register_builtin_id_only("projection", CoreType::Set, None);
        closure.set_current_module(1);
        let owned = closure.register("owned", CoreType::Set, None);
        closure.alias_name("field", builtin);
        closure.set_current_module(2);
        closure.register("unrelated", CoreType::Set, None);
        let exported = closure.clone_owned_by(1);
        assert_eq!(
            exported.objects.keys().copied().collect::<Vec<_>>(),
            [owned]
        );
        assert_eq!(exported.by_name.get("field"), Some(&builtin));
        let mut restored = closure.clone_owned_by(BUILTIN_MODULE_ID);
        restored.merge_from(&exported).unwrap();
        assert_eq!(
            restored.lookup_name("field").map(|info| info.id),
            Some(builtin)
        );
        assert!(restored.lookup_name("unrelated").is_none());

        let mut set = ScopedSet::new();
        set.set_current_module(1);
        set.insert("one");
        set.set_current_module(2);
        set.insert("two");
        let mut one = set.clone_owned_by(1);
        one.merge_from(&one.clone()).unwrap();
        assert_eq!(one.iter().copied().collect::<Vec<_>>(), ["one"]);
    }

    #[test]
    fn exhausted_and_reserved_owner_ids_fail_without_wrapping() {
        let mut closure = ObjectClosure::new();
        closure.set_current_module(1);
        closure.next_ordinals.insert(1, u64::from(u32::MAX));
        assert_eq!(
            closure.try_register("last", CoreType::Set, None),
            Ok(GlobalId((1u64 << 32) | u64::from(u32::MAX)))
        );
        assert_eq!(
            closure.try_register("overflow", CoreType::Set, None),
            Err(IdentityMergeError::ExhaustedOwner(1))
        );
        closure.set_current_module(1 << 31);
        assert_eq!(
            closure.try_register("reserved", CoreType::Set, None),
            Err(IdentityMergeError::InvalidOwner(1 << 31))
        );
        assert_eq!(closure.objects.len(), 1);
    }

    #[test]
    fn cache_restore_checks_builtin_digest_and_owner_partition() {
        let mut closure = ObjectClosure::new();
        let id = closure.register_builtin("builtin", CoreType::Set, None);
        let mut objects = closure.objects.clone();
        objects.get_mut(&id).unwrap().name = "forged-semantic-key".into();
        assert!(ObjectClosure::from_cache_parts(objects, ScopedTable::new(), 0, None).is_err());
        let mut local = ObjectClosure::new();
        local.set_current_module(7);
        let local_id = local.register("local", CoreType::Set, None);
        let mut objects = local.objects.clone();
        objects.get_mut(&local_id).unwrap().owner = 8;
        assert!(ObjectClosure::from_cache_parts(objects, ScopedTable::new(), 0, None).is_err());
    }
}
