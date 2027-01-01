//! Declaration-level hot reuse. The current parser owns all source positions.
//! This layer joins a single ordered stream of AST digests with the checker's
//! state edits and two certificate streams at exactly the same cut.
use super::*;
use felix_checking::{
    declaration::{DeclarationEnd, DeclarationJournal},
    proof_archive::{self, ProofBoundary, ProofPrefix},
};
use felix_store::{ModuleCertificate, Sha256};

const MAGIC: &[u8; 8] = b"FLXPRE01";
const HEADER: usize = 48;
const ROW: usize = 96;

#[derive(Default)]
pub(super) struct Stats {
    pub entry: Option<diagnostics::DeclarationCache>,
    reads: usize,
    searches: usize,
    replays: u64,
    pub parse: Duration,
    pub restore: Duration,
    pub check: Duration,
    pub publish: Duration,
    pub index_bytes: usize,
    pub certificate_bytes: usize,
    pub draft: bool,
    written: u64,
}

impl Stats {
    pub fn parsing(parse: Duration) -> Self {
        Self {
            parse,
            ..Self::default()
        }
    }
    pub fn module(count: usize) -> Self {
        Self {
            entry: Some(diagnostics::DeclarationCache {
                total: count,
                reused: 0,
                rechecked: 0,
                source: "module",
                reason: "exact",
            }),
            ..Self::default()
        }
    }
    pub fn report(&self) {
        let entry = self.entry.unwrap_or(diagnostics::DeclarationCache {
            total: 0,
            reused: 0,
            rechecked: 0,
            source: "none",
            reason: "not_checked",
        });
        diagnostic!("declarations={} reused={} rechecked={} prefix_source={} prefix_reason={} prefix_searches={} prefix_replays={} prefix_us={} suffix_us={} parse_us={} publish_us={} prefix_read_bytes={} prefix_index_bytes={} certificate_bytes={} certificate_written_bytes={}",
            entry.total, entry.reused, entry.rechecked, entry.source, entry.reason,
            self.searches,self.replays,self.restore.as_micros(),self.check.as_micros(),
            self.parse.as_micros(),self.publish.as_micros(),self.reads,self.index_bytes,self.certificate_bytes,self.written);
    }
}

pub(super) struct Run {
    context: ContentHash,
    digests: Vec<ContentHash>,
    pub journal: DeclarationJournal,
    pub proofs: Option<ProofPrefix>,
}

impl Run {
    pub fn prepare(
        request: &Verification<'_>,
        entry: &disk::Entry<'_>,
        driver: &mut ModuleDriver,
        plan: &PlannedModuleLexicon,
        blocks: &[felix_syntax::Block],
        stats: &mut Stats,
    ) -> Result<Self, String> {
        let started = Instant::now();
        let context = entry.prefix_context(request);
        let mut digests = Vec::new();
        let mut prev = context;
        plan.encode_declarations(blocks, |_, bytes| {
            let mut hash = Sha256::new();
            hash.update(&prev.0);
            hash.update(bytes);
            prev = hash.finalize();
            digests.push(prev);
        });
        let mut summary = diagnostics::DeclarationCache {
            total: digests.len(),
            reused: 0,
            rechecked: 0,
            source: "none",
            reason: request.disk.mode.label(),
        };
        let owner = entry.index as u32;
        let mut selected = None;
        if request.disk.mode.reads_exports() && !request.ledger && !digests.is_empty() {
            summary.reason = "miss";
            let candidates = entry
                .store
                .read_prefixes(&request.sources[entry.index].path_hash)
                .map_err(|e| format!("{e:?}"))?;
            let mut choices = Vec::new();
            for candidate in candidates {
                stats.reads += candidate.index.len();
                match matching(&candidate.index, &context, &digests) {
                    Ok((offset, ends)) => choices.push((ends, candidate, offset)),
                    Err(reason) => summary.reason = reason,
                }
            }
            choices.sort_by_key(|(ends, c, _)| (std::cmp::Reverse(ends.len()), c.draft));
            for (ends, candidate, offset) in choices {
                summary.reason = "invalid";
                let last = ends.last().expect("nonempty prefix");
                let Some(certificate) = candidate
                    .read_certificate(
                        entry.store,
                        last.proofs.search_bytes,
                        last.proofs.generated_bytes,
                    )
                    .map_err(|e| format!("{e:?}"))?
                else {
                    continue;
                };
                stats.reads += certificate.search.len() + certificate.generated.len();
                let boundaries: Vec<_> = ends.iter().map(|end| end.proofs).collect();
                let Some(proofs) =
                    ProofPrefix::new(certificate.search, certificate.generated, &boundaries)
                else {
                    continue;
                };
                let length = last.state_end;
                let Some(state) = candidate.index[offset..].get(..length) else {
                    continue;
                };
                let before = felix_kernel::replay_counters().0;
                let obvious = proof_archive::obvious_search_count();
                let calls = driver.internal_solver_telemetry().calls;
                let result = DeclarationJournal::restore(
                    driver,
                    &entry.imports,
                    state,
                    ends,
                    entry.store.limits(),
                );
                stats.replays += felix_kernel::replay_counters().0.saturating_sub(before);
                stats.searches += proof_archive::obvious_search_count().saturating_sub(obvious)
                    + driver
                        .internal_solver_telemetry()
                        .calls
                        .saturating_sub(calls);
                match result {
                    Ok(journal) => {
                        summary.reused = journal.reused();
                        summary.source = if candidate.draft { "draft" } else { "official" };
                        summary.reason = if summary.reused == summary.total {
                            "all"
                        } else {
                            "changed"
                        };
                        selected = Some((journal, Some(proofs)));
                        break;
                    }
                    Err(e) => {
                        if profile_enabled() {
                            diagnostic!("Invalid local prefix: {e:?}");
                        }
                    }
                }
            }
        }
        let (journal, proofs) = match selected {
            Some(pair) => pair,
            None => (
                DeclarationJournal::new(owner, &entry.imports).map_err(|e| format!("{e:?}"))?,
                None,
            ),
        };
        stats.entry = Some(summary);
        stats.restore = started.elapsed();
        Ok(Self {
            context,
            digests,
            journal,
            proofs,
        })
    }

    pub fn encode(&self) -> Result<Vec<u8>, String> {
        let ends = self.journal.ends();
        let state = self
            .journal
            .bytes()
            .map_err(|e| format!("declaration journal: {e:?}"))?;
        let mut out = Vec::with_capacity(HEADER + ROW * ends.len() + state.len());
        out.extend_from_slice(MAGIC);
        out.extend_from_slice(&self.context.0);
        out.extend_from_slice(&(ends.len() as u64).to_be_bytes());
        for (digest, end) in self.digests.iter().zip(ends) {
            out.extend_from_slice(&digest.0);
            out.extend_from_slice(&(end.state_end as u64).to_be_bytes());
            out.extend_from_slice(&(end.obligations as u64).to_be_bytes());
            let p = end.proofs;
            for n in [
                p.search_bytes,
                p.generated_bytes,
                p.search_records,
                p.generated_records,
            ] {
                out.extend_from_slice(&n.to_be_bytes());
            }
            out.extend_from_slice(&p.digest);
        }
        out.extend_from_slice(state);
        Ok(out)
    }

    pub fn publish(
        &self,
        entry: &disk::Entry<'_>,
        request: &Verification<'_>,
        module: Option<(&ModuleArtifact, usize)>,
        mut proof: Option<ModuleCertificate>,
        stats: &mut Stats,
    ) -> Option<disk::Publication> {
        let ends = self.journal.ends();
        if module.is_none() && ends.len() <= self.journal.reused() && self.journal.bytes().is_ok() {
            return None;
        }
        let started = Instant::now();
        let before = felix_store::published_block_bytes();
        let result = (|| -> Result<disk::Publication, String> {
            let index = self.encode()?;
            stats.index_bytes = index.len();
            let proof = proof.as_mut().ok_or("proof certificate encoding failed")?;
            if let Some((artifact, obligations)) = module {
                if ends.len() != self.digests.len() {
                    return Err("incomplete declaration journal".into());
                }
                stats.certificate_bytes = proof.search.len() + proof.generated.len();
                Ok(entry.publish(request, artifact, obligations, proof, &index, ends.len()))
            } else {
                stats.draft = true;
                if !ends
                    .last()
                    .is_some_and(|e| e.proofs.truncate(&mut proof.search, &mut proof.generated))
                {
                    return Err("incomplete draft proofs".into());
                }
                stats.certificate_bytes = proof.search.len() + proof.generated.len();
                Ok(disk::Publication::from_store(entry.store.publish_draft(
                    felix_store::DraftUpdate {
                        slot: request.sources[entry.index].path_hash,
                        generation: request.disk.generation,
                        index: &index,
                        search: &proof.search,
                        generated: &proof.generated,
                        fresh: request.disk.mode == CacheMode::Fresh,
                    },
                )))
            }
        })();
        stats.written = felix_store::published_block_bytes().saturating_sub(before);
        stats.publish = started.elapsed();
        Some(result.unwrap_or_else(disk::Publication::Failed))
    }
}

fn matching(
    bytes: &[u8],
    context: &ContentHash,
    digests: &[ContentHash],
) -> Result<(usize, Vec<DeclarationEnd>), &'static str> {
    let header = bytes.get(..HEADER).ok_or("invalid")?;
    if &header[..8] != MAGIC || header[8..40] != context.0 {
        return Err("context");
    }
    let count = usize::try_from(u64::from_be_bytes(header[40..].try_into().unwrap()))
        .map_err(|_| "invalid")?;
    let offset = count
        .checked_mul(ROW)
        .and_then(|n| HEADER.checked_add(n))
        .ok_or("invalid")?;
    let rows = bytes.get(HEADER..offset).ok_or("invalid")?;
    let mut ends = Vec::new();
    for (row, digest) in rows.chunks_exact(ROW).zip(digests) {
        if row[..32] != digest.0 {
            break;
        }
        let n = |i: usize| u32::from_be_bytes(row[i..i + 4].try_into().unwrap());
        let size = |i: usize| {
            usize::try_from(u64::from_be_bytes(row[i..i + 8].try_into().unwrap()))
                .map_err(|_| "invalid")
        };
        let end = DeclarationEnd {
            state_end: size(32)?,
            obligations: size(40)?,
            proofs: ProofBoundary {
                search_bytes: n(48),
                generated_bytes: n(52),
                search_records: n(56),
                generated_records: n(60),
                digest: row[64..].try_into().unwrap(),
            },
        };
        if end.obligations > u32::MAX as usize
            || end.state_end > bytes.len() - offset
            || ends.last().is_some_and(|e: &DeclarationEnd| {
                e.state_end >= end.state_end || e.obligations > end.obligations
            })
        {
            return Err("invalid");
        }
        ends.push(end);
    }
    if ends.is_empty() {
        return Err("changed");
    }
    Ok((offset, ends))
}
