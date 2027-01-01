//! Module-scoped transcript for deterministic proofs constructed by checking.
//!
//! The caller reconstructs the derivations and dependencies from the source.
//! Deterministic roots are compared with the freshly replayed transcript.
//! Local search candidates have a separate frame tag and must be authorized
//! and replayed against the current source obligation before reuse.
//! Search proofs have their own replay path in `certificates`.

use std::cell::{Cell, RefCell};
use std::rc::Rc;
use std::sync::Arc;

pub(crate) mod local;
mod prefix;
pub use prefix::{ProofBoundary, ProofPrefix};

use crate::{certificates::GlobalNames, GlobalId};
use felix_core::{
    CheckedFoundation, CoreContext, DecoderLimits, FrozenCheckedCore, GlobalTyping,
    ScopedCheckedCore,
};
use felix_kernel::{
    certificate::{self, CertificateError, ProofRecord},
    BuiltProof, DerivationReplayError, KernelDerivation, ProofContext,
};

const HEADER: &[u8] = b"FLXCLO01";
const MAX_BYTES: usize = 256 * 1024 * 1024;
const BATCH: usize = 16;
const LIMITS: DecoderLimits = DecoderLimits {
    maximum_depth: 2048,
    ..DecoderLimits::standard()
};

#[derive(Debug)]
pub struct Archive {
    pub bytes: Vec<u8>,
    pub hit: bool,
    pub records: usize,
    /// Positions calculated during this check. Never read from a certificate.
    pub declarations: Vec<DeclarationStart>,
    pub obvious_hits: usize,
    pub obvious_searches: usize,
}

/// A declaration and its optional proof share a range. An obligation is
/// addressed by canonical module path, marker, occurrence of that marker,
/// stream and offset within the declaration. These are lookup coordinates,
/// not validity keys. Prefix reuse uses separate proof boundaries.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeclarationStart {
    pub marker: String,
    pub block: usize,
    pub solver: usize,
    pub generated: usize,
}

pub(crate) fn start_declaration(marker: &str, block: usize, solver: usize) {
    CURRENT.with_borrow_mut(|slot| {
        if let Some(writer) = slot {
            // A deterministic DAG may share nodes within a declaration, but
            // never across a point at which a new suffix can be attached.
            // Keep this convention even for ledger-only and replay passes.
            writer.flush();
            Arc::make_mut(&mut writer.declarations).push(DeclarationStart {
                marker: marker.to_owned(),
                block,
                solver,
                generated: writer.records,
            });
        }
    });
}

thread_local! {
    static CURRENT: RefCell<Option<Writer>> = const { RefCell::new(None) };
    static OBVIOUS_SEARCHES: Cell<usize> = const { Cell::new(0) };
}

/// Actual search invocations on the current thread, including abandoned
/// branches and checks without an archive. Snapshot around a synchronous check.
/// A nested archive still maintains its own independent hit/miss accounting.
pub fn obvious_search_count() -> usize {
    OBVIOUS_SEARCHES.get()
}

struct Restore(Option<Writer>);

impl Drop for Restore {
    fn drop(&mut self) {
        CURRENT.set(self.0.take());
    }
}

/// Run one synchronous module check. Nested checks and unwinding restore the
/// enclosing observer. An archive failure cannot change the checker's result.
pub fn with_archive<T>(
    names: Arc<GlobalNames>,
    existing: Option<&[u8]>,
    f: impl FnOnce() -> T,
) -> (T, Result<Archive, String>) {
    let existing = existing
        .filter(|data| data.len() <= MAX_BYTES)
        .map(<[u8]>::to_vec);
    with_owned_archive(names, existing, f)
}

/// Compare with an owned cache buffer in place. A full hit requires no second
/// module-sized allocation, and mismatches reuse the verified prefix.
pub fn with_owned_archive<T>(
    names: Arc<GlobalNames>,
    existing: Option<Vec<u8>>,
    f: impl FnOnce() -> T,
) -> (T, Result<Archive, String>) {
    let _restore = Restore(CURRENT.replace(Some(Writer::new(names, existing))));
    let result = f();
    let writer = CURRENT.take().expect("module archive scope");
    (result, writer.finish())
}

#[derive(Clone)]
struct Writer {
    names: Arc<GlobalNames>,
    bytes: Arc<Vec<u8>>,
    probing: bool,
    verified: usize,
    matching: bool,
    pending: Vec<ProofRecord<GlobalId>>,
    records: usize,
    // Trial routes do not commit declarations. Keep the hash state shared
    // across their nested writer snapshots.
    boundaries: Rc<prefix::Transcript>,
    declarations: Arc<Vec<DeclarationStart>>,
    obvious_hits: usize,
    // Discarding a speculative branch rolls back frames, but the search work
    // already happened. All trials in this thread-local module share its count.
    obvious_searches: Rc<Cell<usize>>,
    failed: Option<String>,
}

impl Writer {
    fn new(names: Arc<GlobalNames>, existing: Option<Vec<u8>>) -> Self {
        let existing =
            existing.filter(|bytes| bytes.len() <= MAX_BYTES && bytes.starts_with(HEADER));
        Self {
            names,
            matching: existing.is_some(),
            verified: HEADER.len(),
            bytes: Arc::new(existing.unwrap_or_else(|| HEADER.to_vec())),
            probing: false,
            pending: Vec::new(),
            records: 0,
            boundaries: Rc::default(),
            declarations: Arc::default(),
            obvious_hits: 0,
            obvious_searches: Rc::default(),
            failed: None,
        }
    }

    fn push(&mut self, record: ProofRecord<GlobalId>) {
        self.pending.push(record);
        self.records += 1;
        if self.pending.len() >= BATCH {
            self.flush();
        }
    }

    fn flush(&mut self) {
        if self.pending.is_empty() {
            return;
        }
        let batch = std::mem::take(&mut self.pending);
        if let Err(error) = self.write_frames(&batch) {
            self.bytes = Arc::default();
            self.failed = Some(error);
        }
    }

    // Bounded batches preserve DAG sharing across adjacent roots. Bisect only
    // on admission limits, so a large valid proof can occupy a frame by itself.
    fn write_frames(&mut self, batch: &[ProofRecord<GlobalId>]) -> Result<(), String> {
        let frame = match certificate::encode(batch, |id| self.names.encode(id), LIMITS) {
            Ok(frame) => frame,
            Err(CertificateError::Limit(_)) if batch.len() > 1 => {
                let (left, right) = batch.split_at(batch.len() / 2);
                self.write_frames(left)?;
                return self.write_frames(right);
            }
            Err(error) => return Err(error.to_string()),
        };
        let length = u32::try_from(frame.len()).map_err(|_| "proof frame too large")?;
        if frame.len() + 4 > MAX_BYTES.saturating_sub(self.verified) {
            return Err("module proof archive exceeds 256 MiB".into());
        }
        self.append(&length.to_le_bytes());
        self.append(&frame);
        Ok(())
    }

    fn append(&mut self, checked: &[u8]) {
        let end = self.verified + checked.len();
        if !self.matching || self.bytes.get(self.verified..end) != Some(checked) {
            self.matching = false;
            if self.probing {
                return;
            }
            let bytes = Arc::make_mut(&mut self.bytes);
            bytes.truncate(self.verified);
            bytes.extend_from_slice(checked);
        }
        self.verified = end;
    }

    fn finish(mut self) -> Result<Archive, String> {
        self.flush();
        if let Some(error) = self.failed {
            return Err(error);
        }
        let obvious_searches = self.obvious_searches.get();
        let hit = self.matching && self.verified == self.bytes.len() && obvious_searches == 0;
        let mut bytes = Arc::unwrap_or_clone(self.bytes);
        bytes.truncate(self.verified);
        Ok(Archive {
            hit,
            bytes,
            records: self.records,
            declarations: Arc::unwrap_or_clone(self.declarations),
            obvious_hits: self.obvious_hits,
            obvious_searches,
        })
    }
}

fn observe(
    imports: &[FrozenCheckedCore<GlobalId>],
    derivation: &KernelDerivation<GlobalId>,
    hypotheses: &[ScopedCheckedCore<GlobalId>],
    goal: impl FnOnce() -> ScopedCheckedCore<GlobalId>,
) {
    CURRENT.with_borrow_mut(|active| {
        let Some(writer) = active.as_mut() else {
            return;
        };
        if writer.failed.is_some() {
            return;
        }
        // Keep original slot numbers for dependency attribution. Any suffix
        // after the last referenced slot is irrelevant, even in a long module.
        let width = if imports.is_empty() {
            0
        } else {
            derivation
                .used_imports_and_external_hypotheses()
                .0
                .last()
                .map_or(0, |ix| ix.0 + 1)
        };
        if width > imports.len()
            || width as u64 > LIMITS.maximum_list_elements
            || hypotheses.len() as u64 > LIMITS.maximum_list_elements
        {
            writer.pending.clear();
            writer.bytes = Arc::default();
            writer.failed = Some("proof premise table exceeds archive limits".into());
            return;
        }
        let goal = goal();
        writer.push(ProofRecord {
            derivation: derivation.clone(),
            imports: imports[..width].to_vec(),
            context: goal.context().clone(),
            hypotheses: hypotheses.to_vec(),
            goal,
        });
    });
}

pub(crate) fn replay_closed_derivation(
    foundation: &CheckedFoundation,
    gt: &GlobalTyping<GlobalId>,
    imports: &[FrozenCheckedCore<GlobalId>],
    derivation: &KernelDerivation<GlobalId>,
    expected: &FrozenCheckedCore<GlobalId>,
) -> Result<FrozenCheckedCore<GlobalId>, DerivationReplayError> {
    let result =
        felix_kernel::replay_closed_derivation(foundation, gt, imports, derivation, expected)?;
    observe(imports, derivation, &[], || {
        expected.embed_in_context(CoreContext::empty())
    });
    Ok(result)
}

/// Called after both the kernel result and the builder's statement were
/// checked against the independently supplied expected goal.
pub(crate) fn record_scoped(
    ctx: &ProofContext<GlobalId>,
    imports: &[FrozenCheckedCore<GlobalId>],
    built: &BuiltProof<GlobalId>,
    expected: &ScopedCheckedCore<GlobalId>,
) {
    observe(imports, built.derivation(), ctx.hypotheses(), || {
        expected.clone()
    });
}

#[cfg(test)]
mod tests {
    use super::*;
    use felix_core::{checked_foundation, CanonicalTerm, CoreType};
    use felix_kernel::{
        equality_reflexivity_proof, imported_proof, replay_counters, truth_introduction_proof,
        ImportIx,
    };

    fn context() -> ProofContext<GlobalId> {
        ProofContext::root(
            checked_foundation().unwrap(),
            GlobalTyping::from_lookup(|_: &GlobalId| Some(CoreType::Prop)),
        )
    }

    fn replay(
        ctx: &ProofContext<GlobalId>,
        imports: &[FrozenCheckedCore<GlobalId>],
        proof: &BuiltProof<GlobalId>,
    ) {
        let expected = proof.statement().close().unwrap();
        let actual = replay_closed_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            imports,
            proof.derivation(),
            &expected,
        )
        .unwrap();
        assert_eq!(actual, expected);
    }

    #[test]
    fn hits_still_replay_all_roots_and_repair_corrupt_bytes() {
        let ctx = context();
        let proof = truth_introduction_proof(&ctx).unwrap();
        let names = Arc::new(GlobalNames::default());
        let run = |existing: Option<&[u8]>| {
            let before = replay_counters().0;
            let (_, archive) = with_archive(names.clone(), existing, || {
                for _ in 0..BATCH + 1 {
                    replay(&ctx, &[], &proof);
                }
            });
            let archive = archive.unwrap();
            assert_eq!(archive.records, BATCH + 1);
            assert_eq!(replay_counters().0 - before, archive.records as u64);
            archive
        };
        let cold = run(None);
        assert!(!cold.hit);
        assert!(run(Some(&cold.bytes)).hit);
        let mut trailing = cold.bytes.clone();
        trailing.push(0);
        let fixed = run(Some(&trailing));
        assert!(!fixed.hit);
        assert_eq!(fixed.bytes, cold.bytes);
        assert!(!run(Some(&cold.bytes[..HEADER.len()])).hit);
        let mut damaged = cold.bytes.clone();
        *damaged.last_mut().unwrap() ^= 1;
        let repaired = run(Some(&damaged));
        assert!(!repaired.hit);
        assert_eq!(repaired.bytes, cold.bytes);

        let mut data = cold.bytes.strip_prefix(HEADER).unwrap();
        for count in [BATCH, 1] {
            let length = u32::from_le_bytes(data[..4].try_into().unwrap()) as usize;
            let (frame, tail) = data[4..].split_at(length);
            let candidates = certificate::decode(
                frame,
                ctx.global_typing(),
                |bytes| names.decode(bytes),
                LIMITS,
            )
            .unwrap();
            assert_eq!(candidates.len(), count);
            for candidate in candidates {
                candidate
                    .replay(
                        ctx.foundation(),
                        ctx.global_typing(),
                        &[],
                        ctx.types(),
                        &[],
                        proof.statement(),
                    )
                    .unwrap();
            }
            data = tail;
        }
        assert!(data.is_empty());
    }

    #[test]
    fn searches_are_counted_even_without_an_archive_or_after_encoding_failure() {
        let ctx = context();
        let goal = ctx.scoped_term(&CanonicalTerm::Truth).unwrap();
        let search = || crate::obvious::obvious_prove(&ctx, &goal, Default::default()).unwrap();
        let before = obvious_search_count();
        search();
        assert_eq!(obvious_search_count() - before, 1);
        let (_, outer) = with_archive(Arc::default(), Some(HEADER), || {
            let (_, broken) = with_archive(Arc::default(), None, || {
                search();
                CURRENT.with_borrow_mut(|slot| {
                    slot.as_mut().unwrap().failed = Some("encoding failed".into());
                });
            });
            assert!(broken.is_err());
        });
        assert_eq!(obvious_search_count() - before, 2);
        // The failed nested observer does not consume the outer transcript.
        assert!(outer.unwrap().hit);
    }

    #[test]
    fn identical_frames_after_unrecorded_search_are_not_a_full_hit() {
        let ctx = context();
        let goal = ctx.scoped_term(&CanonicalTerm::Truth).unwrap();
        let search = || crate::obvious::obvious_prove(&ctx, &goal, Default::default()).unwrap();
        let ((), archive) = with_archive(Arc::default(), Some(HEADER), || {
            search();
        });
        let archive = archive.unwrap();
        assert_eq!(archive.bytes, HEADER);
        assert_eq!(archive.obvious_searches, 1);
        assert!(!archive.hit);

        // Even a raw search inside a discarded route is real work. Consume
        // the same hint again to ensure the final transcript still matches.
        let kind = local::Kind::AutoLocal;
        let (_, hints) = with_archive(Arc::default(), None, || local::record_alternative(kind));
        let bytes = hints.unwrap().bytes;
        let ((), archive) = with_archive(Arc::default(), Some(&bytes), || {
            let trial: Option<()> = local::try_alternative(kind, || {
                search();
                Err(local::missing_candidate())
            })
            .unwrap();
            assert!(trial.is_none());
            local::record_alternative(kind);
        });
        let archive = archive.unwrap();
        assert_eq!(archive.bytes, bytes);
        assert_eq!(archive.obvious_searches, 1);
        assert!(!archive.hit);
    }

    #[test]
    fn different_dependencies_cannot_reuse_the_same_statement() {
        let ctx = context();
        let fact = ctx
            .scoped_term(&CanonicalTerm::Truth)
            .unwrap()
            .close()
            .unwrap();
        let imports = [fact.clone(), fact.clone()];
        let run = |index, existing: Option<&[u8]>| {
            let proof = imported_proof(&ctx, ImportIx(index), &fact);
            with_archive(Arc::default(), existing, || replay(&ctx, &imports, &proof))
                .1
                .unwrap()
        };
        let first = run(0, None);
        assert!(!run(1, Some(&first.bytes)).hit);
        assert!(run(0, Some(&first.bytes)).hit);
    }

    #[test]
    fn nested_scope_and_panic_do_not_leak_between_modules() {
        let ctx = context();
        let proof = truth_introduction_proof(&ctx).unwrap();
        let (_, outer) = with_archive(Arc::default(), None, || {
            replay(&ctx, &[], &proof);
            let failed = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                with_archive(Arc::default(), None, || {
                    replay(&ctx, &[], &proof);
                    panic!("interrupted module");
                })
            }));
            assert!(failed.is_err());
            replay(&ctx, &[], &proof);
            let (_, next) = with_archive(Arc::default(), None, || ());
            assert_eq!(next.unwrap().records, 0);
        });
        assert_eq!(outer.unwrap().records, 2);
        assert!(CURRENT.with_borrow(Option::is_none));
    }

    #[test]
    fn portable_names_survive_reordered_module_ids() {
        let ctx = context();
        let run = |left: u32, right: u32, existing: Option<&[u8]>| {
            let names = GlobalNames::new([(left, [1; 32]), (right, [2; 32])]).unwrap();
            let global = |id: u32| Arc::new(CanonicalTerm::Global(GlobalId((id as u64) << 32)));
            let term = ctx
                .scoped_term(&CanonicalTerm::Imp(global(left), global(right)))
                .unwrap();
            let proof = equality_reflexivity_proof(term).unwrap();
            with_archive(Arc::new(names), existing, || replay(&ctx, &[], &proof))
                .1
                .unwrap()
        };
        let first = run(2, 5, None);
        assert!(run(11, 1, Some(&first.bytes)).hit);
    }
}
