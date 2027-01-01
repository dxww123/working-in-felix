//! Local, verified module exports. A key commits to the current graph and
//! executable. As for a compiler's incremental state, the user must trust the
//! cache directory. Never discover a store relative to untrusted input files.
use super::*;

const FORMAT: &[u8; 8] = b"FLXHOT02";

pub(crate) fn default_store() -> PathBuf {
    PathBuf::from(".cache").join("store")
}

pub(crate) struct DiskPlan {
    pub(super) mode: CacheMode,
    pub(super) generation: u64,
    prefix_tag: Option<ContentHash>,
    pub(super) paths: Vec<Option<ContentHash>>,
    keys: Vec<Option<ContentHash>>,
    prefetched: Vec<Mutex<Option<ReadResult>>>,
    pub(super) metrics: Metrics,
}

type ReadResult = Result<Option<Vec<u8>>, felix_store::StoreError>;

impl DiskPlan {
    /// A hint for scheduling only. Admission always rechecks the entry and its imports.
    pub(super) fn staged(&self, index: usize) -> bool {
        self.prefetched
            .get(index)
            .is_some_and(|slot| matches!(slot.lock().unwrap().as_ref(), Some(Ok(Some(_)))))
    }

    pub(crate) fn new(
        graph: &ResolvedSourceGraph,
        sources: &[ModuleSource],
        policy: &[u8],
        mode: CacheMode,
        generation: u64,
    ) -> Self {
        let mut paths = if sources.is_empty() {
            vec![]
        } else {
            sources::logical_paths(graph)
        };
        let mut keys = Vec::new();
        let mut prefix_tag = None;
        if mode.writes() {
            // A module outside the logical mount is still cacheable locally.
            // Match the physical fallback used by the proof name resolver.
            for (path, source) in paths.iter_mut().zip(sources) {
                path.get_or_insert(source.path_hash);
            }
            let binary = current_binary_fingerprint();
            // A missing toolchain identity must never match another build.
            if !binary.is_empty() {
                let tag = [FORMAT.as_slice(), &binary, policy].concat();
                prefix_tag = Some(ContentHash::sha256(&tag));
                keys = sources::portable_keys(sources, &tag, &paths);
            }
        }
        Self {
            mode,
            generation,
            prefix_tag,
            paths,
            keys,
            prefetched: Vec::new(),
            metrics: Metrics::default(),
        }
    }

    /// Overlap file I/O with lexicon planning. This only stages bytes. The
    /// scheduler still admits an entry after all its imports have succeeded.
    pub(crate) fn plan_lexicons(
        &mut self,
        graph: ResolvedSourceGraph,
        sources: &[ModuleSource],
        store: Option<&ContentAddressedStore>,
        jobs: usize,
    ) -> Result<Vec<PlannedModuleLexicon>, GraphLexiconError> {
        let Some(store) = store.filter(|_| self.mode.reads_exports() && self.keys.len() >= 64)
        else {
            return plan_graph_lexicons(graph);
        };
        let readers = jobs.clamp(1, 2);
        let chunk = self.keys.len().div_ceil(readers);
        self.prefetched.resize_with(self.keys.len(), Mutex::default);
        let metrics = &self.metrics;
        std::thread::scope(|scope| {
            for ((keys, entries), batch) in self
                .keys
                .chunks(chunk)
                .zip(self.prefetched.chunks_mut(chunk))
                .zip(sources.chunks(chunk))
            {
                // Failure to start an optional reader just leaves on-demand I/O.
                let _ = std::thread::Builder::new().spawn_scoped(scope, move || {
                    let mut remaining = (32 << 20) / readers;
                    for ((key, entry), source) in keys.iter().zip(entries).zip(batch) {
                        let Some(key) = key else { continue };
                        let result = metrics.read_entry(store, &source.path_hash, key);
                        if let Ok(Some(bytes)) = &result {
                            let Some(left) = remaining.checked_sub(bytes.len()) else {
                                break;
                            };
                            remaining = left;
                        }
                        *entry.get_mut().unwrap() = Some(result);
                    }
                });
            }
            plan_graph_lexicons(graph)
        })
    }
}

#[derive(Default)]
pub(super) struct Metrics {
    pub(super) export_reads: AtomicU64,
    read: AtomicU64,
    decode: AtomicU64,
    merge: AtomicU64,
    check: AtomicU64,
    write: AtomicU64,
    rejected: AtomicU64,
}

fn add(time: &AtomicU64, elapsed: Duration) {
    time.fetch_add(elapsed.as_micros() as u64, Ordering::Relaxed);
}

impl Metrics {
    fn read_entry(
        &self,
        store: &ContentAddressedStore,
        slot: &ContentHash,
        key: &ContentHash,
    ) -> ReadResult {
        let started = Instant::now();
        self.export_reads.fetch_add(1, Ordering::Relaxed);
        let result = store.read_verified(slot, key);
        add(&self.read, started.elapsed());
        result
    }
    pub(super) fn merge(&self, elapsed: Duration) {
        add(&self.merge, elapsed);
    }
    pub(super) fn check(&self, elapsed: Duration) {
        add(&self.check, elapsed);
    }

    pub(super) fn report(&self) {
        let ms = |time: &AtomicU64| time.load(Ordering::Relaxed) / 1000;
        diagnostic!(
            "Worker totals (ms): read={} decode={} merge={} check={} write={} rejected_entries={}",
            ms(&self.read),
            ms(&self.decode),
            ms(&self.merge),
            ms(&self.check),
            ms(&self.write),
            self.rejected.load(Ordering::Relaxed)
        );
    }
}

pub(super) struct Entry<'a> {
    pub(super) store: &'a ContentAddressedStore,
    key: ContentHash,
    pub(super) index: usize,
    pub(super) imports: Vec<&'a ModuleArtifact>,
}

pub(super) enum Publication {
    Published,
    Superseded,
    Failed(String),
    CleanupFailed(String),
}

impl Verification<'_> {
    pub(super) fn disk_entry<'a>(
        &'a self,
        index: usize,
        imported: &'a Dependencies,
        clean: bool,
    ) -> Option<Entry<'a>> {
        if !clean {
            return None;
        }
        let store = self.store?;
        let keys = &self.disk.keys;
        let key = (*keys.get(index)?)?;
        // Wire slots refer to this order, never to the surrounding graph's
        // scheduler slots. A sibling may have changed all the latter.
        let mut parents = imported
            .iter()
            .map(|(i, m)| Some((keys[*i]?, &m.artifact)))
            .collect::<Option<Vec<_>>>()?;
        parents.sort_unstable_by_key(|p| p.0);
        if parents.windows(2).any(|w| w[0].0 == w[1].0) {
            return None;
        }
        let imports = parents.into_iter().map(|(_, artifact)| artifact).collect();
        Some(Entry {
            store,
            key,
            index,
            imports,
        })
    }
}

impl Entry<'_> {
    /// Bind every input of the complete key except this module's file bytes.
    pub(super) fn prefix_context(&self, request: &Verification<'_>) -> ContentHash {
        let disk = &request.disk;
        let source = &request.sources[self.index];
        let mut hash = felix_store::Sha256::new();
        hash.update(b"felix-prefix-v1\0");
        hash.update(&felix_store::STORE_EPOCH.to_be_bytes());
        hash.update(&disk.prefix_tag.expect("portable key").0);
        hash.update(&disk.paths[self.index].expect("portable path").0);
        hash.update(&source.path_hash.0);
        hash.update(&[source.prelude as u8]);
        for &i in &source.direct_imports {
            hash.update(&request.sources[i].key.0);
            hash.update(&disk.keys[i].expect("portable import").0);
        }
        hash.finalize()
    }
    pub(super) fn restore(
        &self,
        request: &Verification<'_>,
    ) -> Result<Option<(ModuleArtifact, usize, usize)>, ModuleFailure> {
        let metrics = &request.disk.metrics;
        let result = request
            .disk
            .prefetched
            .get(self.index)
            .and_then(|entry| entry.lock().unwrap().take())
            .unwrap_or_else(|| {
                metrics.read_entry(
                    self.store,
                    &request.sources[self.index].path_hash,
                    &self.key,
                )
            });
        let reject = |reason: &dyn std::fmt::Debug| {
            metrics.rejected.fetch_add(1, Ordering::Relaxed);
            diagnostic!(
                "{}: unusable local exports: {reason:?}",
                request.sources[self.index].path.display()
            );
            Ok(None)
        };
        let bytes = match result {
            Ok(Some(b)) => b,
            Ok(None) => return Ok(None),
            Err(felix_store::StoreError::Io(error)) => {
                return Err(request.cache_read_failure(self.index, error));
            }
            Err(e) => return reject(&e),
        };
        // The store checksum covers the payload. Bind it to the requested
        // key as well so swapping two otherwise valid files is a cache miss.
        let Some(header) = bytes.get(..56) else {
            return reject(&"truncated header");
        };
        if &header[..8] != FORMAT || header[8..40] != self.key.0 {
            return reject(&"unexpected key or version");
        }
        let obligations = u64::from_be_bytes(header[40..48].try_into().unwrap());
        let Ok(obligations) = usize::try_from(obligations) else {
            return reject(&"invalid count");
        };
        if obligations > u32::MAX as usize {
            return reject(&"invalid count");
        }
        let started = Instant::now();
        let result = ModuleArtifact::restore_verified_exports(
            &bytes[56..],
            self.index as u32,
            &self.imports,
            self.store.limits(),
        );
        add(&metrics.decode, started.elapsed());
        match result {
            Ok(artifact) => Ok(Some((
                artifact,
                obligations,
                u64::from_be_bytes(header[48..56].try_into().unwrap()) as usize,
            ))),
            Err(e) => reject(&e),
        }
    }

    pub(super) fn publish(
        &self,
        request: &Verification<'_>,
        artifact: &ModuleArtifact,
        obligations: usize,
        certificate: &felix_store::ModuleCertificate,
        index: &[u8],
        count: usize,
    ) -> Publication {
        let started = Instant::now();
        let result = match artifact.encode_verified_exports(&self.imports) {
            Err(e) => Publication::Failed(format!("export encoding failed: {e:?}")),
            Ok(payload) => {
                let mut record = Vec::with_capacity(56 + payload.len());
                record.extend_from_slice(FORMAT);
                record.extend_from_slice(&self.key.0);
                record.extend_from_slice(&(obligations as u64).to_be_bytes());
                record.extend_from_slice(&(count as u64).to_be_bytes());
                record.extend_from_slice(&payload);
                let source = &request.sources[self.index];
                Publication::from_store(self.store.publish_module_with_prefix(
                    felix_store::ModuleUpdate {
                        slot: source.path_hash,
                        version: self.key,
                        proof_key: source.key,
                        generation: request.disk.generation,
                        export: &record,
                        search: &certificate.search,
                        generated: &certificate.generated,
                        fresh: request.disk.mode == CacheMode::Fresh,
                    },
                    index,
                ))
            }
        };
        add(&request.disk.metrics.write, started.elapsed());
        result
    }
}

impl Publication {
    pub(super) fn from_store(result: Result<bool, felix_store::StoreError>) -> Self {
        match result {
            Ok(true) => Self::Published,
            Ok(false) => Self::Superseded,
            Err(felix_store::StoreError::CommittedMaintenance(e)) => Self::CleanupFailed(e),
            Err(e) => Self::Failed(format!("{e:?}")),
        }
    }
}
