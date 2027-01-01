//! Serialized across processes by store.lock. Both heads count as one
//! path owner for every block in their union. Publishing the new manifest
//! atomically switches its proofs and index. Publishing a complete manifest
//! also invalidates every older draft, even before physical cleanup.
use super::format::take;
use super::*;
use crate::publication::Publication;

const CLOCK: ContentHash = ContentHash([1; 32]);
const PENDING: ContentHash = ContentHash([2; 32]);

thread_local! {
    static PUBLISHED_BLOCK_BYTES: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// Cumulative proof payload bytes physically published by this thread.
/// Excludes reused blocks, envelopes, indices and manifest bookkeeping.
pub fn published_block_bytes() -> u64 {
    PUBLISHED_BLOCK_BYTES.get()
}

#[derive(Debug)]
struct Change {
    slot: ContentHash,
    generation: u64,
    kind: Kind,
    new_index: Option<ContentHash>,
    retired_indices: Vec<ContentHash>,
    added: BTreeSet<ContentHash>,
    removed: BTreeSet<ContentHash>,
}

fn hashes(data: &[u8]) -> Result<BTreeSet<ContentHash>, StoreError> {
    if !data.len().is_multiple_of(32) {
        return Err(invalid());
    }
    Ok(data
        .chunks_exact(32)
        .map(|key| ContentHash(key.try_into().unwrap()))
        .collect())
}

impl Change {
    fn encode(&self) -> Vec<u8> {
        let mut bytes = Vec::new();
        bytes.extend_from_slice(&self.slot.0);
        bytes.extend_from_slice(&self.generation.to_be_bytes());
        // An impossible legacy block count ensures older binaries refuse
        // to recover a transaction whose side effects they cannot undo.
        bytes.extend_from_slice(&u32::MAX.to_be_bytes());
        bytes.push(u8::from(self.kind == Kind::Draft));
        bytes.push(u8::from(self.new_index.is_some()));
        bytes.push(self.retired_indices.len() as u8);
        for k in self.new_index.iter().chain(&self.retired_indices) {
            bytes.extend_from_slice(&k.0);
        }
        bytes.extend_from_slice(&(self.added.len() as u32).to_be_bytes());
        for k in self.added.iter().chain(&self.removed) {
            bytes.extend_from_slice(&k.0);
        }
        bytes
    }

    fn decode(mut bytes: &[u8]) -> Result<Self, StoreError> {
        let slot = ContentHash(take(&mut bytes)?);
        let generation = u64::from_be_bytes(take(&mut bytes)?);
        let mut n = u32::from_be_bytes(take(&mut bytes)?);
        let mut kind = Kind::Complete;
        let mut new_index = None;
        let mut retired_indices = Vec::new();
        if n == u32::MAX {
            let [draft, indexed, retired] = take(&mut bytes)?;
            if draft > 1 || indexed > 1 || retired > 2 - draft {
                return Err(invalid());
            }
            if draft == 1 {
                kind = Kind::Draft;
            }
            if indexed == 1 {
                new_index = Some(ContentHash(take(&mut bytes)?));
            }
            for _ in 0..retired {
                retired_indices.push(ContentHash(take(&mut bytes)?));
            }
            n = u32::from_be_bytes(take(&mut bytes)?);
        }
        let (added, removed) = bytes
            .split_at_checked((n as usize).checked_mul(32).ok_or_else(invalid)?)
            .ok_or_else(invalid)?;
        Ok(Self {
            slot,
            generation,
            kind,
            new_index,
            retired_indices,
            added: hashes(added)?,
            removed: hashes(removed)?,
        })
    }
}

impl ContentAddressedStore {
    /// Reserve an ordered generation per invocation, before source capture.
    pub fn begin_verification(&self) -> Result<u64, StoreError> {
        verify_store_root_real(&self.root)?;
        let mut writer = self.publication()?;
        self.recover_locked(&mut writer)?;
        // Every v2 writer stages only under this exclusive lock. No live
        // transaction can own a v2 temporary file at this point. Other store
        // namespaces can stage optimistically, so leave their files alone.
        let tmp = self.root.join("tmp");
        ensure_real_dir_entry(&tmp, "store tmp directory", true)?;
        for item in fs::read_dir(tmp).map_err(io)? {
            let item = item.map_err(io)?;
            let name = item.file_name();
            if let Some(name) = name.to_str() {
                if matches!(
                    name.split('.').next(),
                    Some(HEADS | DRAFTS | INDICES | BLOCKS | REFS | META)
                ) && is_felix_tmp_filename(name)
                    && item.file_type().map_err(io)?.is_file()
                {
                    fs::remove_file(item.path()).map_err(io)?;
                }
            }
        }
        let prev = match self.get_locked(META, &CLOCK)? {
            Some(data) => u64::from_be_bytes(data.try_into().map_err(|_| invalid())?),
            None => 0,
        };
        let now = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap_or_default()
            .as_nanos() as u64;
        let generation = now.max(prev.checked_add(1).ok_or_else(invalid)?);
        writer.publish(self.stage_object(META, &CLOCK, &generation.to_be_bytes())?)?;
        Ok(generation)
    }

    /// Remove only a known, regular managed object. Never traverse an
    /// unexpected namespace, shard or symlink during rollback or cleanup.
    pub(super) fn unlink_locked(&self, ns: &str, key: &ContentHash) -> Result<(), StoreError> {
        let path = self.object_path(ns, key);
        for dir in path
            .ancestors()
            .skip(1)
            .take(3)
            .collect::<Vec<_>>()
            .iter()
            .rev()
        {
            match fs::symlink_metadata(dir) {
                Ok(meta) if meta.is_dir() && !meta.is_symlink() => {}
                Ok(_) => return Err(invalid()),
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(()),
                Err(e) => return Err(io(e)),
            }
        }
        match fs::symlink_metadata(&path) {
            Ok(meta) if meta.is_file() && !meta.is_symlink() => fs::remove_file(path).map_err(io),
            Ok(_) => Err(invalid()),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
            Err(e) => Err(io(e)),
        }
    }

    fn owner_locked(
        &self,
        writer: &mut Publication<'_>,
        key: &ContentHash,
        slot: &ContentHash,
        add: bool,
    ) -> Result<(), StoreError> {
        let (mut owners, rebuilt) = match self.get_locked(REFS, key) {
            Ok(Some(bytes))
                if bytes.starts_with(&key.0)
                    && bytes.len() > 32
                    && bytes.len().is_multiple_of(32) =>
            {
                (hashes(&bytes[32..])?, false)
            }
            Ok(None) if self.open_object_locked(BLOCKS, key)?.is_none() => (BTreeSet::new(), false),
            Err(e @ (StoreError::Io(_) | StoreError::Admission(_))) => return Err(e),
            // A missing or corrupt reverse index does not mean that the
            // remaining block is unowned. Reconstruct from authoritative
            // head prefixes only on this exceptional path.
            _ => (self.rebuild_owners_locked(key)?, true),
        };
        let changed = if add {
            owners.insert(*slot)
        } else {
            owners.remove(slot)
        };
        if !changed && !rebuilt {
            return Ok(());
        }
        if owners.is_empty() {
            // Keep the last owner until the block is gone. Retrying either
            // removal after a crash is harmless.
            self.unlink_locked(BLOCKS, key)?;
            #[cfg(test)]
            tests::checkpoint(self, tests::Point::Reclaiming);
            return self.unlink_locked(REFS, key);
        }
        let mut data = key.0.to_vec();
        for owner in owners {
            data.extend_from_slice(&owner.0);
        }
        let stage = self.stage_object(REFS, key, &data)?;
        writer.publish(stage)
    }

    fn rebuild_owners_locked(
        &self,
        key: &ContentHash,
    ) -> Result<BTreeSet<ContentHash>, StoreError> {
        let mut owners = BTreeSet::new();
        for kind in [Kind::Complete, Kind::Draft] {
            self.find_owners_locked(kind, key, &mut owners)?;
        }
        Ok(owners)
    }

    fn find_owners_locked(
        &self,
        kind: Kind,
        key: &ContentHash,
        owners: &mut BTreeSet<ContentHash>,
    ) -> Result<(), StoreError> {
        let heads = self.root.join("objects").join(kind.namespace());
        match fs::symlink_metadata(&heads) {
            Ok(m) if m.is_dir() && !m.is_symlink() => {}
            Ok(_) => return Err(invalid()),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(()),
            Err(e) => return Err(io(e)),
        }
        for shard in fs::read_dir(heads).map_err(io)? {
            let shard = shard.map_err(io)?;
            if !shard.file_type().map_err(io)?.is_dir() {
                return Err(invalid());
            }
            for entry in fs::read_dir(shard.path()).map_err(io)? {
                let path = entry.map_err(io)?.path();
                let stem = path
                    .file_stem()
                    .and_then(|s| s.to_str())
                    .ok_or_else(invalid)?;
                if !stem.is_ascii() || stem.len() != 64 {
                    return Err(invalid());
                }
                let mut slot = ContentHash([0; 32]);
                for (i, byte) in slot.0.iter_mut().enumerate() {
                    *byte =
                        u8::from_str_radix(&stem[2 * i..2 * i + 2], 16).map_err(|_| invalid())?;
                }
                if self.object_path(kind.namespace(), &slot) != path {
                    return Err(invalid());
                }
                if self
                    .head_locked(&slot, kind)?
                    .ok_or_else(invalid)?
                    .keys()
                    .contains(key)
                {
                    owners.insert(slot);
                }
            }
        }
        Ok(())
    }

    fn finish_locked(
        &self,
        writer: &mut Publication<'_>,
        change: &Change,
        committed: bool,
    ) -> Result<(), StoreError> {
        let obsolete = if committed {
            // Drop the obsolete manifest before any reference rebuild.
            if change.kind == Kind::Complete {
                self.unlink_locked(DRAFTS, &change.slot)?;
            }
            for key in &change.retired_indices {
                self.retire_index_locked(*key)?;
            }
            &change.removed
        } else {
            if let Some(key) = change.new_index {
                self.retire_index_locked(key)?;
            }
            &change.added
        };
        for key in obsolete {
            self.owner_locked(writer, key, &change.slot, false)?;
        }
        self.unlink_locked(META, &PENDING)
    }

    fn recover_locked(&self, writer: &mut Publication<'_>) -> Result<(), StoreError> {
        if let Some(data) = self.get_locked(META, &PENDING)? {
            let change = Change::decode(&data)?;
            let committed = match self.head_locked(&change.slot, change.kind) {
                Ok(head) => head.is_some_and(|h| h.generation == change.generation),
                Err(
                    StoreError::CorruptEnvelope(_)
                    | StoreError::DigestMismatch
                    | StoreError::EpochMismatch { .. },
                ) => {
                    // Independent corruption makes the commit point unknowable.
                    // Keep both sets of blocks. A later publication can still
                    // replace this unreadable head without trusting its contents.
                    eprintln!(
                        "felix: retaining blocks for unreadable module {}",
                        change.slot.to_hex()
                    );
                    return self.unlink_locked(META, &PENDING);
                }
                Err(e) => return Err(e),
            };
            self.finish_locked(writer, &change, committed)?;
        }
        Ok(())
    }

    /// Publish a complete version or leave the last committed version visible.
    /// False means this invocation or a newer one already committed the slot.
    pub fn publish_module(&self, req: ModuleUpdate<'_>) -> Result<bool, StoreError> {
        self.publish_module_with_prefix(req, &[])
    }

    /// Publish the complete module, optional declaration index and proofs
    /// together, superseding its previous success and any incomplete draft.
    pub fn publish_module_with_prefix(
        &self,
        req: ModuleUpdate<'_>,
        index: &[u8],
    ) -> Result<bool, StoreError> {
        let (head, blocks) = Head::build(self, &req)?;
        self.publish_head(head, blocks, req.export, index, req.fresh)
    }

    /// Replace only the last incomplete prefix. A newer commit of either
    /// kind wins, independent of the length of its checked prefix.
    pub fn publish_draft(&self, req: DraftUpdate<'_>) -> Result<bool, StoreError> {
        let (head, blocks) = Head::draft(self, &req)?;
        self.publish_head(head, blocks, &[], req.index, req.fresh)
    }

    fn publish_head(
        &self,
        head: Head,
        blocks: format::Blocks<'_>,
        export: &[u8],
        index: &[u8],
        fresh: bool,
    ) -> Result<bool, StoreError> {
        let payload = head.encode(export)?;
        format::admit(self, index.len(), 0)?;
        let new_index =
            (!index.is_empty()).then(|| ContentHash(payload[4..PREFIX].try_into().unwrap()));
        verify_store_root_real(&self.root)?;
        let mut writer = self.publication()?;
        self.recover_locked(&mut writer)?;
        let mut before = BTreeSet::new();
        let mut after = head.keys();
        let mut retired_indices = Vec::new();
        for kind in [Kind::Complete, Kind::Draft] {
            // Never follow a broken manifest to decide what may be deleted.
            let Some(previous) = optional(self.head_locked(&head.slot, kind))? else {
                continue;
            };
            if previous.generation >= head.generation {
                return Ok(false);
            }
            let keys = previous.keys();
            if head.kind == Kind::Draft && kind == Kind::Complete {
                after.extend(&keys);
            } else {
                retired_indices.push(previous.index_key()?);
            }
            before.extend(keys);
        }
        let staged = self.stage_object(head.kind.namespace(), &head.slot, &payload)?;
        #[cfg(test)]
        tests::checkpoint(self, tests::Point::StagedHead);
        let change = Change {
            slot: head.slot,
            generation: head.generation,
            kind: head.kind,
            new_index,
            retired_indices,
            added: after.difference(&before).copied().collect(),
            removed: before.difference(&after).copied().collect(),
        };
        let journal = change.new_index.is_some()
            || !change.retired_indices.is_empty()
            || !change.added.is_empty()
            || !change.removed.is_empty();
        if journal {
            writer.publish(self.stage_object(META, &PENDING, &change.encode())?)?;
        }
        let publish = (|| {
            if let Some(key) = new_index {
                self.publish_index_locked(&mut writer, key, index)?;
            }
            for (key, bytes) in blocks {
                if change.added.contains(&key) {
                    self.owner_locked(&mut writer, &key, &head.slot, true)?;
                }
                if !fresh {
                    // The key was just computed from these exact new bytes.
                    // Comparing them directly avoids hashing a second time.
                    match self.read_raw_locked(BLOCKS, &key) {
                        Ok(Some(previous))
                            if self.envelope_digest(&previous) == Ok(key)
                                && &previous[STORE_HEADER_LEN..] == bytes =>
                        {
                            continue
                        }
                        Err(err @ StoreError::Io(_)) => return Err(err),
                        _ => {}
                    }
                }
                writer.publish(self.stage_chunk(&key, bytes)?)?;
                PUBLISHED_BLOCK_BYTES
                    .set(published_block_bytes().saturating_add(bytes.len() as u64));
                #[cfg(test)]
                tests::checkpoint(self, tests::Point::PublishedChunk);
            }
            #[cfg(test)]
            tests::checkpoint(self, tests::Point::BeforeHead);
            let result = writer.publish(staged);
            #[cfg(test)]
            tests::checkpoint(self, tests::Point::AfterHead);
            result
        })();
        if journal {
            // Interrupted cleanup is retried under the same lock on the next
            // begin or commit. The head alone determines visibility.
            if let Err(error) = self.finish_locked(&mut writer, &change, publish.is_ok()) {
                if publish.is_ok() {
                    return Err(StoreError::CommittedMaintenance(format!(
                        "module committed, cleanup pending: {error:?}"
                    )));
                }
            }
        }
        publish.map(|()| true)
    }
}
