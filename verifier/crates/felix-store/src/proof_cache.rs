//! One complete module and up to one newer incomplete draft per source.
//! Only the complete head embeds an export, so a hot hit still needs just
//! one open. Declaration indices are separate from both exports and proofs.
use super::*;
use std::collections::{BTreeMap, BTreeSet};

mod commit;
mod format;
mod index;
pub use commit::published_block_bytes;
use format::{Group, Head, Kind, PREFIX, TARGET};

pub(super) const HEADS: &str = "v2heads";
pub(super) const DRAFTS: &str = "v2drafts";
pub(super) const INDICES: &str = "v2indices";
pub(super) const BLOCKS: &str = "v2blocks";
pub(super) const REFS: &str = "v2refs";
pub(super) const META: &str = "v2meta";

#[derive(Debug)]
pub struct ModuleCertificate {
    pub search: Vec<u8>,
    pub generated: Vec<u8>,
}

/// An opaque declaration index and the matching immutable proof manifest.
/// The caller validates the index against the current module, dependencies
/// and parsed declarations before requesting a certificate prefix.
#[derive(Debug)]
pub struct PrefixCandidate {
    pub draft: bool,
    pub index: Vec<u8>,
    head: Head,
}

impl PrefixCandidate {
    /// Read only the chosen prefix. A newer publication may have retired
    /// these blocks since selection. Never consult a replacement manifest
    /// or salvage damaged frames as independent replay can do.
    pub fn read_certificate(
        &self,
        store: &ContentAddressedStore,
        search_bytes: u32,
        generated_bytes: u32,
    ) -> Result<Option<ModuleCertificate>, StoreError> {
        let (a, b) = (search_bytes as usize, generated_bytes as usize);
        if a > self.head.search.iter().map(|g| g.len).sum::<usize>()
            || b > self.head.generated.iter().map(|g| g.len).sum::<usize>()
        {
            return Ok(None);
        }
        format::admit(store, a, b)?;
        let _snapshot = store.lock_store_shared()?;
        let Some(search) = optional(store.prefix_stream_locked(&self.head.search, a))? else {
            return Ok(None);
        };
        let Some(generated) = optional(store.prefix_stream_locked(&self.head.generated, b))? else {
            return Ok(None);
        };
        Ok(Some(ModuleCertificate { search, generated }))
    }
}

/// Only completed declarations from an unsuccessful check. Drafts have
/// neither export bytes nor a key for independent whole-module replay.
#[derive(Debug)]
pub struct DraftUpdate<'a> {
    pub slot: ContentHash,
    pub generation: u64,
    pub index: &'a [u8],
    pub search: &'a [u8],
    pub generated: &'a [u8],
    pub fresh: bool,
}

/// All inputs are from one fully checked, clean module. The slot is a
/// replacement address, never sufficient evidence of a cache hit.
#[derive(Debug)]
pub struct ModuleUpdate<'a> {
    pub slot: ContentHash,
    pub version: ContentHash,
    pub proof_key: ContentHash,
    pub generation: u64,
    pub export: &'a [u8],
    pub search: &'a [u8],
    pub generated: &'a [u8],
    /// Overwrite even matching chunks without consulting existing proof data.
    pub fresh: bool,
}

fn invalid() -> StoreError {
    StoreError::CorruptEnvelope("invalid v2 module metadata".into())
}

fn io(err: std::io::Error) -> StoreError {
    StoreError::Io(err.to_string())
}

fn exact(file: &mut File, bytes: &mut [u8]) -> Result<(), StoreError> {
    file.read_exact(bytes).map_err(|e| match e.kind() {
        std::io::ErrorKind::UnexpectedEof => invalid(),
        _ => io(e),
    })
}

impl ContentAddressedStore {
    /// Read exactly the manifest, never the following verified export. The
    /// outer digest protects the entire hot record; the inner one protects
    /// just this prefix so an export failure need not destroy good proofs.
    fn head_locked(&self, slot: &ContentHash, kind: Kind) -> Result<Option<Head>, StoreError> {
        let Some((mut file, len)) = self.open_object_locked(kind.namespace(), slot)? else {
            return Ok(None);
        };
        let mut header = [0; STORE_HEADER_LEN + PREFIX];
        exact(&mut file, &mut header)?;
        let outer = self.envelope_digest(&header)?;
        let prefix = &header[STORE_HEADER_LEN..];
        let size = format::metadata_len(prefix)?;
        if size as u64 > len.saturating_sub(header.len() as u64) {
            return Err(invalid());
        }
        let mut meta = vec![0; size];
        exact(&mut file, &mut meta)?;
        if kind == Kind::Draft {
            // There is no export following a draft manifest.
            let mut digest = Sha256::new();
            digest.update(prefix);
            digest.update(&meta);
            if len != (header.len() + size) as u64 || outer != digest.finalize() {
                return Err(StoreError::DigestMismatch);
            }
        }
        Head::decode(self, kind, slot, prefix, &meta).map(Some)
    }

    pub fn read_verified(
        &self,
        slot: &ContentHash,
        version: &ContentHash,
    ) -> Result<Option<Vec<u8>>, StoreError> {
        let Some(mut payload) = self.get(HEADS, slot)? else {
            return Ok(None);
        };
        let n = format::metadata_len(&payload)?;
        let meta = payload.get(PREFIX..PREFIX + n).ok_or_else(invalid)?;
        let head = Head::decode(self, Kind::Complete, slot, &payload[..PREFIX], meta)?;
        if head.version != *version {
            return Ok(None);
        }
        payload.drain(..PREFIX + n);
        Ok(Some(payload))
    }

    pub fn read_proofs(
        &self,
        slot: &ContentHash,
        proof_key: &ContentHash,
    ) -> Result<Option<ModuleCertificate>, StoreError> {
        Ok(self
            .read_proofs_with_status(slot, proof_key)?
            .map(|(proofs, _)| proofs))
    }

    /// The flag reports damaged blocks. A missing search frame becomes an
    /// empty candidate, preserving the positions of later independent goals.
    /// A generated transcript can safely restart from its last intact prefix.
    pub fn read_proofs_with_status(
        &self,
        slot: &ContentHash,
        proof_key: &ContentHash,
    ) -> Result<Option<(ModuleCertificate, bool)>, StoreError> {
        let _snapshot = self.lock_store_shared()?;
        let Some(head) = self.head_locked(slot, Kind::Complete)? else {
            return Ok(None);
        };
        #[cfg(test)]
        tests::checkpoint(self, tests::Point::ReadManifest);
        if head.proof_key != *proof_key {
            return Ok(None);
        }
        self.certificate_locked(&head).map(Some)
    }

    fn certificate_locked(&self, head: &Head) -> Result<(ModuleCertificate, bool), StoreError> {
        let mut damaged = false;
        let search = self.stream_locked(&head.search, true, &mut damaged)?;
        let generated = self.stream_locked(&head.generated, false, &mut damaged)?;
        Ok((ModuleCertificate { search, generated }, damaged))
    }

    /// Snapshot both manifests and indices without opening proof blocks.
    /// A damaged draft does not invalidate the last success.
    pub fn read_prefixes(&self, slot: &ContentHash) -> Result<Vec<PrefixCandidate>, StoreError> {
        let _snapshot = self.lock_store_shared()?;
        let mut candidates = Vec::new();
        let mut complete_generation = None;
        for kind in [Kind::Complete, Kind::Draft] {
            let Some(head) = optional(self.head_locked(slot, kind))? else {
                continue;
            };
            // A crash can leave an obsolete draft awaiting final cleanup.
            if complete_generation.is_some_and(|g| g >= head.generation) {
                continue;
            }
            if kind == Kind::Complete {
                complete_generation = Some(head.generation);
            }
            if let Some(index) = optional(self.read_index_locked(head.index_key()?))? {
                candidates.push(PrefixCandidate {
                    draft: kind == Kind::Draft,
                    index,
                    head,
                });
            }
        }
        Ok(candidates)
    }

    fn checked_part_locked(&self, group: &Group, i: usize) -> Result<Option<Vec<u8>>, StoreError> {
        let digest = &group.parts[i];
        let Some(bytes) = self.read_raw_locked(BLOCKS, digest)? else {
            return Ok(None);
        };
        if bytes.len() != STORE_HEADER_LEN + TARGET.min(group.len - i * TARGET)
            || self.envelope_digest(&bytes) != Ok(*digest)
            || ContentHash::sha256(&bytes[STORE_HEADER_LEN..]) != *digest
        {
            return Ok(None);
        }
        Ok(Some(bytes))
    }

    fn prefix_stream_locked(
        &self,
        groups: &[Group],
        limit: usize,
    ) -> Result<Option<Vec<u8>>, StoreError> {
        let mut out = Vec::with_capacity(limit);
        for group in groups {
            for i in 0..group.parts.len() {
                let remaining = limit - out.len();
                if remaining == 0 {
                    return Ok(Some(out));
                }
                // Check the entire last block before taking only its prefix.
                let Some(bytes) = self.checked_part_locked(group, i)? else {
                    return Ok(None);
                };
                let part = &bytes[STORE_HEADER_LEN..];
                out.extend_from_slice(&part[..remaining.min(part.len())]);
            }
        }
        Ok((out.len() == limit).then_some(out))
    }

    fn stream_locked(
        &self,
        groups: &[Group],
        solver: bool,
        damaged: &mut bool,
    ) -> Result<Vec<u8>, StoreError> {
        let mut out = Vec::new();
        for (index, group) in groups.iter().enumerate() {
            let start = out.len();
            for i in 0..group.parts.len() {
                let bytes = match self.checked_part_locked(group, i) {
                    Ok(Some(bytes)) => bytes,
                    Err(err @ (StoreError::Io(_) | StoreError::Admission(_))) => return Err(err),
                    _ => break,
                };
                out.extend_from_slice(&bytes[STORE_HEADER_LEN..]);
            }
            if out.len() - start != group.len {
                *damaged = true;
                out.truncate(start);
                if !solver || group.frames == 0 {
                    break;
                }
                if index == 0 {
                    out.extend_from_slice(format::SOLVER);
                }
                out.resize(out.len() + group.frames * 4, 0);
            }
        }
        Ok(out)
    }
}

/// Missing, incompatible or damaged cache data is a miss. Real filesystem
/// failures remain operational errors, including when reading drafts.
fn optional<T>(result: Result<Option<T>, StoreError>) -> Result<Option<T>, StoreError> {
    match result {
        Err(
            StoreError::CorruptEnvelope(_)
            | StoreError::DigestMismatch
            | StoreError::EpochMismatch { .. }
            | StoreError::Admission(_),
        ) => Ok(None),
        other => other,
    }
}

#[cfg(test)]
mod tests;
