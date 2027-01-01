//! Joint checkpoints for the two proof streams. Only the checker can choose
//! a commit point: the solver has finished and the last DAG batch is closed.
//! The store binds these checkpoints to the source and mathematical state.
//! They carry bytes forward as evidence, never as a replay receipt.

use super::{CURRENT, HEADER, MAX_BYTES};
use crate::{certificates, ModuleDriver};
use felix_store::Sha256;
use std::rc::Rc;
use std::sync::Arc;

#[cfg(test)]
mod tests;

/// Exclusive offsets from the start of each stream, including its header.
/// Counts are logical records, independent of physical chunks, DAG batches,
/// route hints and the number of attempts needed to find a solver proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProofBoundary {
    pub search_bytes: u32,
    pub generated_bytes: u32,
    pub search_records: u32,
    pub generated_records: u32,
    pub digest: [u8; 32],
}

impl Default for ProofBoundary {
    fn default() -> Self {
        Transcript::default()
            .advance(certificates::MAGIC, HEADER, 0, 0)
            .expect("empty proof streams")
    }
}

/// Hash each byte once while recording or restoring many checkpoints. Two
/// running hashes let us verify an individual checkpoint on a failed run
/// without retaining the previous checkpoint or any extra proof buffers.
#[derive(Clone, Default)]
pub(super) struct Transcript {
    search: Sha256,
    generated: Sha256,
    search_end: usize,
    generated_end: usize,
}

impl Transcript {
    fn advance(
        &mut self,
        search: &[u8],
        generated: &[u8],
        search_records: usize,
        generated_records: usize,
    ) -> Option<ProofBoundary> {
        let search_bytes = u32::try_from(search.len()).ok()?;
        let generated_bytes = u32::try_from(generated.len()).ok()?;
        let search_records = u32::try_from(search_records).ok()?;
        let generated_records = u32::try_from(generated_records).ok()?;
        let new_search = search.get(self.search_end..)?;
        let new_generated = generated.get(self.generated_end..)?;
        self.search.update(new_search);
        self.generated.update(new_generated);
        self.search_end = search.len();
        self.generated_end = generated.len();
        let mut digest = Sha256::new();
        digest.update(b"felix-proof-boundary-v1\0");
        for value in [
            search_bytes,
            generated_bytes,
            search_records,
            generated_records,
        ] {
            digest.update(&value.to_be_bytes());
        }
        digest.update(&self.search.clone().finalize().0);
        digest.update(&self.generated.clone().finalize().0);
        Some(ProofBoundary {
            search_bytes,
            generated_bytes,
            search_records,
            generated_records,
            digest: digest.finalize().0,
        })
    }
}

impl ProofBoundary {
    fn matches(self, hashes: &mut Transcript, search: &[u8], generated: &[u8]) -> Option<()> {
        let search = search.get(..self.search_bytes as usize)?;
        let generated = generated.get(..self.generated_bytes as usize)?;
        if search.len() > certificates::MAX_JOURNAL_BYTES
            || generated.len() > MAX_BYTES
            || !search.starts_with(certificates::MAGIC)
            || !generated.starts_with(HEADER)
        {
            return None;
        }
        let measured = hashes.advance(
            search,
            generated,
            self.search_records as usize,
            self.generated_records as usize,
        )?;
        (self == measured).then_some(())
    }

    /// Remove all evidence produced by a failing or untrusted suffix. Check
    /// both ends before changing either stream, including any hints between
    /// generated proofs that are invisible to record counts.
    #[must_use]
    pub fn truncate(self, search: &mut Vec<u8>, generated: &mut Vec<u8>) -> bool {
        if self
            .matches(&mut Transcript::default(), search, generated)
            .is_none()
        {
            return false;
        }
        self.cut(search, generated);
        true
    }

    fn cut(self, search: &mut Vec<u8>, generated: &mut Vec<u8>) {
        search.truncate(self.search_bytes as usize);
        generated.truncate(self.generated_bytes as usize);
    }
}

/// Proof output for the selected mathematical prefix. Never pass this to
/// independent replay, which must instead start at the two stream headers.
pub struct ProofPrefix {
    search: Vec<u8>,
    generated: Vec<u8>,
    end: ProofBoundary,
    hashes: Transcript,
}

impl std::fmt::Debug for ProofPrefix {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("ProofPrefix")
            .field("end", &self.end)
            .finish_non_exhaustive()
    }
}

impl ProofPrefix {
    /// Supply only the checkpoints selected by the current source and import
    /// context. Do not decode, replay, or even hash an obsolete suffix.
    pub fn new(
        mut search: Vec<u8>,
        mut generated: Vec<u8>,
        boundaries: &[ProofBoundary],
    ) -> Option<Self> {
        let end = *boundaries.last()?;
        let mut hashes = Transcript::default();
        let mut counts = (0, 0);
        for &boundary in boundaries {
            if boundary.search_records < counts.0 || boundary.generated_records < counts.1 {
                return None;
            }
            boundary.matches(&mut hashes, &search, &generated)?;
            counts = (boundary.search_records, boundary.generated_records);
        }
        end.cut(&mut search, &mut generated);
        Some(Self {
            search,
            generated,
            end,
            hashes,
        })
    }
}

impl ModuleDriver {
    /// Capture at the same post-declaration commit as the mathematical
    /// environment. A missing or failed recorder cannot produce a checkpoint.
    pub fn proof_boundary(&self) -> Option<ProofBoundary> {
        let (search, records) = self.certificates.committed_search()?;
        CURRENT.with_borrow_mut(|slot| {
            let writer = slot.as_mut()?;
            if writer.probing {
                return None;
            }
            writer.flush();
            if writer.failed.is_some() {
                return None;
            }
            Rc::make_mut(&mut writer.boundaries).advance(
                search,
                writer.bytes.get(..writer.verified)?,
                records,
                writer.records,
            )
        })
    }

    /// Call once inside a fresh recording scope, before checking the suffix.
    /// A resume adds no solver, Obvious or kernel work to this run's counters.
    pub fn resume_proofs(&mut self, prefix: ProofPrefix) {
        CURRENT.with_borrow_mut(|slot| {
            let writer = slot.as_mut().expect("recording generated proofs");
            assert!(!writer.matching && writer.records == 0 && writer.verified == HEADER.len());
            self.certificates
                .resume_search(prefix.search, prefix.end.search_records as usize);
            writer.verified = prefix.generated.len();
            writer.bytes = Arc::new(prefix.generated);
            writer.records = prefix.end.generated_records as usize;
            writer.boundaries = Rc::new(prefix.hashes);
        });
    }
}
