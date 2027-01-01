//! Zero-C content-addressed binary verification store with strict decoder
//! admission limits, SHA-256 content hashing, and atomic temp-file publication.

use std::fs::{self, File, OpenOptions};
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use felix_core::{DecoderBudget, DecoderLimitFailure, DecoderLimits};

mod ownership;
mod sha256;
use ownership::*;
pub use sha256::Sha256;
mod module_cache;
mod proof_cache;
mod publication;
pub use module_cache::{module_artifact_key, MODULE_ARTIFACT_NAMESPACE};
pub use proof_cache::{
    published_block_bytes, DraftUpdate, ModuleCertificate, ModuleUpdate, PrefixCandidate,
};

/// Store format epoch. Bump whenever serialized binary layouts change.
pub const STORE_EPOCH: u32 = 1;
const STORE_MAGIC: [u8; 8] = *b"FLXRNST1";
const STORE_HEADER_LEN: usize = 8 + 4 + 32;

/// Legacy ATP index filename/magic retained solely so `ownership.rs` recognizes
/// pre-existing `.cache/store` directories and `refresh()` removes stale files.
const ATP_INDEX_FILE: &str = "atp_index.bin";
const ATP_INDEX_MAGIC: [u8; 8] = *b"FLXATPI1";
const LEGACY_ATP_NAMESPACE: &str = "atp";
const LEGACY_GRAPH_STAMP_NAMESPACE: &str = "graph";

// This file is never removed, including by refresh. Its OS lock coordinates
// independent store handles and processes; its contents identify refreshes.
const STORE_LOCK_FILE: &str = "store.lock";

/// Store ownership marker proving a directory belongs to `felix-store`.
const STORE_MARKER_FILE: &str = ".felix-store";
const STORE_MARKER_CONTENT: &[u8] = b"FLXRNST1-STORE-V1\n";

/// Clean module exports bound to the local verifier build and import graph.
pub const VERIFIED_EXPORT_NAMESPACE: &str = "verified";

static TMP_SEQUENCE: AtomicU64 = AtomicU64::new(0);
static TMP_SEED: std::sync::OnceLock<u64> = std::sync::OnceLock::new();

/// Generate a collision-resistant, pure-ASCII-digit temporary filename token (`R13-G5-2`).
fn next_tmp_token() -> u64 {
    let seed = *TMP_SEED.get_or_init(|| {
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0u128, |d| d.as_nanos());
        let mut x = (nanos as u64)
            ^ ((nanos >> 64) as u64)
            ^ (u64::from(std::process::id()).wrapping_mul(0x9e37_79b9_7f4a_7c15));
        let stack_addr = (&x as *const u64 as usize) as u64;
        x ^= stack_addr.rotate_left(17);
        // SplitMix64 finalizer
        x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        x ^ (x >> 31)
    });
    seed.wrapping_add(TMP_SEQUENCE.fetch_add(1, Ordering::Relaxed))
}

/// 32-byte SHA-256 content digest (pure std FIPS 180-4 implementation).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct ContentHash(pub [u8; 32]);

impl ContentHash {
    pub fn sha256(data: &[u8]) -> Self {
        let mut hasher = Sha256::new();
        hasher.update(data);
        hasher.finalize()
    }

    /// Stream-hash all bytes from `reader` in 64 KiB chunks without allocating a
    /// full-file copy (`R13-G5-8`, `R13-G7-P2-14`, `R13-G7-P2-15`).
    pub fn sha256_reader<R: Read>(reader: &mut R) -> std::io::Result<Self> {
        let mut hasher = Sha256::new();
        let mut buf = [0u8; 64 * 1024];
        loop {
            let n = reader.read(&mut buf)?;
            if n == 0 {
                break;
            }
            hasher.update(&buf[..n]);
        }
        Ok(hasher.finalize())
    }

    pub fn to_hex(&self) -> String {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        let mut out = String::with_capacity(64);
        for &b in &self.0 {
            out.push(HEX[(b >> 4) as usize] as char);
            out.push(HEX[(b & 0x0f) as usize] as char);
        }
        out
    }
}

/// Compute the domain-separated SHA-256 stamp key for an ordered transitive
/// module graph bound to a checker/binary fingerprint tag (`binary_tag`).
/// Any edit to any transitive module, import structure, store epoch, or
/// compiler binary produces a distinct key.
pub fn graph_stamp_key_with_tag(
    binary_tag: &[u8],
    modules: &[(&str, bool, ContentHash)],
) -> ContentHash {
    let mut h = Sha256::new();
    h.update(b"felix-graph-stamp-v2\0");
    h.update(&STORE_EPOCH.to_be_bytes());
    h.update(&(binary_tag.len() as u64).to_be_bytes());
    h.update(binary_tag);
    h.update(&(modules.len() as u64).to_be_bytes());
    for (path, is_prelude, source_hash) in modules {
        h.update(&(path.len() as u64).to_be_bytes());
        h.update(path.as_bytes());
        h.update(&[u8::from(*is_prelude)]);
        h.update(&source_hash.0);
    }
    h.finalize()
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum StoreError {
    Io(String),
    Admission(DecoderLimitFailure),
    CorruptEnvelope(String),
    EpochMismatch {
        expected: u32,
        actual: u32,
    },
    DigestMismatch,
    /// The new head is visible, but its journal still needs to be retired.
    CommittedMaintenance(String),
}

#[derive(Clone, Debug)]
pub struct ContentAddressedStore {
    root: PathBuf,
    limits: DecoderLimits,
}

impl ContentAddressedStore {
    pub fn open(root: impl Into<PathBuf>) -> Result<Self, StoreError> {
        Self::with_limits(root, DecoderLimits::standard())
    }

    pub fn with_limits(
        root: impl Into<PathBuf>,
        limits: DecoderLimits,
    ) -> Result<Self, StoreError> {
        let root = normalize_and_validate_store_root(&root.into())?;
        ensure_store_ownership(&root)?;
        ensure_real_dir_entry(&root.join("objects"), "store objects directory", true)?;
        ensure_real_dir_entry(&root.join("tmp"), "store tmp directory", true)?;
        Ok(Self { root, limits })
    }

    pub fn limits(&self) -> DecoderLimits {
        self.limits
    }

    fn open_lock_file_inner(&self, verify_root: bool) -> Result<File, StoreError> {
        if verify_root {
            verify_store_root_real(&self.root)?;
        }
        let lock_path = self.root.join(STORE_LOCK_FILE);
        if let Ok(meta) = fs::symlink_metadata(&lock_path) {
            if meta.file_type().is_symlink() || !meta.is_file() {
                return Err(StoreError::CorruptEnvelope(
                    "store lock file is not a regular file".into(),
                ));
            }
        }
        OpenOptions::new()
            .create(true)
            .truncate(false)
            .read(true)
            .write(true)
            .open(&lock_path)
            .map_err(|e| StoreError::Io(e.to_string()))
    }

    fn open_lock_file(&self) -> Result<File, StoreError> {
        self.open_lock_file_inner(true)
    }

    fn lock_store(&self) -> Result<File, StoreError> {
        let file = self.open_lock_file()?;
        file.lock().map_err(|e| StoreError::Io(e.to_string()))?;
        // Closing this independently opened handle releases its OS lock.
        Ok(file)
    }

    /// Acquire the exclusive store lock after the caller has already run
    /// `verify_store_root_real(&self.root)` in the same operation (`R15-G7-P3-1`).
    fn lock_store_unchecked_root(&self) -> Result<File, StoreError> {
        let file = self.open_lock_file_inner(false)?;
        file.lock().map_err(|e| StoreError::Io(e.to_string()))?;
        Ok(file)
    }

    fn lock_store_shared(&self) -> Result<File, StoreError> {
        let file = self.open_lock_file()?;
        file.lock_shared()
            .map_err(|e| StoreError::Io(e.to_string()))?;
        Ok(file)
    }

    /// Read `(generation, committed_atp_index_len)` from `store.lock`.
    /// Accepts 0-byte (fresh), legacy 8-byte (`[gen]`), and 16-byte (`[gen][committed_len]`).
    fn store_lock_state(lock: &mut File) -> Result<(u64, u64), StoreError> {
        let len = lock
            .metadata()
            .map_err(|e| StoreError::Io(e.to_string()))?
            .len();
        if len == 0 {
            return Ok((0, 0));
        }
        if len == 8 {
            let mut bytes = [0u8; 8];
            lock.seek(SeekFrom::Start(0))
                .and_then(|_| lock.read_exact(&mut bytes))
                .map_err(|e| StoreError::Io(e.to_string()))?;
            return Ok((u64::from_be_bytes(bytes), 0));
        }
        if len == 16 {
            let mut bytes = [0u8; 16];
            lock.seek(SeekFrom::Start(0))
                .and_then(|_| lock.read_exact(&mut bytes))
                .map_err(|e| StoreError::Io(e.to_string()))?;
            let gen = u64::from_be_bytes(bytes[0..8].try_into().unwrap());
            let committed_len = u64::from_be_bytes(bytes[8..16].try_into().unwrap());
            return Ok((gen, committed_len));
        }
        Err(StoreError::CorruptEnvelope(
            "invalid store generation".into(),
        ))
    }

    fn allocate_next_store_generation(prev: Option<u64>) -> u64 {
        static GEN_COUNTER: AtomicU64 = AtomicU64::new(1);
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let pid = u64::from(std::process::id());
        let seq = GEN_COUNTER.fetch_add(1, Ordering::Relaxed);
        let mut seed = Vec::with_capacity(48);
        seed.extend_from_slice(b"felix-store-gen-v1:");
        seed.extend_from_slice(&nanos.to_be_bytes());
        seed.extend_from_slice(&pid.to_be_bytes());
        seed.extend_from_slice(&seq.to_be_bytes());
        if let Some(p) = prev {
            seed.extend_from_slice(&p.to_be_bytes());
        }
        let digest = ContentHash::sha256(&seed).0;
        let mut candidate = u64::from_be_bytes([
            digest[0], digest[1], digest[2], digest[3], digest[4], digest[5], digest[6], digest[7],
        ]);
        // Tag the high bit so freshly allocated / healed refresh epochs never collide
        // with `0`, `1`, or small sequential counters, and stay strictly below `u64::MAX`.
        candidate |= 1u64 << 63;
        if candidate == u64::MAX {
            candidate -= 1;
        }
        if Some(candidate) == prev {
            candidate = if candidate == u64::MAX - 1 {
                candidate - 1
            } else {
                candidate ^ 1
            };
        }
        candidate
    }

    fn write_store_lock_state(
        lock: &mut File,
        generation: u64,
        committed_len: u64,
    ) -> Result<u64, StoreError> {
        // Overwrite in place without passing through length 0 so a crash
        // mid-write never leaves a 0-byte `store.lock` misinterpreted as gen 0.
        let mut buf = [0u8; 16];
        buf[0..8].copy_from_slice(&generation.to_be_bytes());
        buf[8..16].copy_from_slice(&committed_len.to_be_bytes());
        lock.seek(SeekFrom::Start(0))
            .and_then(|_| lock.write_all(&buf))
            .and_then(|_| lock.set_len(16))
            .and_then(|_| lock.sync_all())
            .map_err(|e| StoreError::Io(e.to_string()))?;
        Ok(generation)
    }

    fn bump_or_heal_store_generation(
        lock: &mut File,
        committed_len: u64,
    ) -> Result<u64, StoreError> {
        let prev = match Self::store_lock_state(lock) {
            Ok((generation, _)) => Some(generation),
            Err(StoreError::CorruptEnvelope(_)) => None,
            Err(other) => return Err(other),
        };
        let next = Self::allocate_next_store_generation(prev);
        Self::write_store_lock_state(lock, next, committed_len)
    }

    pub fn refresh(&self) -> Result<(), StoreError> {
        let mut lock = self.lock_store()?;
        if !verify_store_marker(&self.root)? {
            return Err(StoreError::CorruptEnvelope(
                "refusing to refresh directory without valid Felix store ownership marker".into(),
            ));
        }
        let _generation = Self::bump_or_heal_store_generation(&mut lock, 0)?;
        let index_path = self.root.join(ATP_INDEX_FILE);
        match fs::symlink_metadata(&index_path) {
            Ok(meta) if !meta.file_type().is_symlink() && meta.is_file() => {
                fs::remove_file(&index_path).map_err(|e| StoreError::Io(e.to_string()))?;
            }
            Ok(_) => {
                return Err(StoreError::Io(
                    "ATP index path exists and is not a regular file".into(),
                ));
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => return Err(StoreError::Io(e.to_string())),
        }
        let objects = self.root.join("objects");
        if objects.exists() || fs::symlink_metadata(&objects).is_ok() {
            ensure_real_dir_entry(&objects, "store objects directory", false)?;
            clean_managed_objects(&objects)?;
        }
        ensure_real_dir_entry(&objects, "store objects directory", true)?;
        let tmp_dir = self.root.join("tmp");
        if tmp_dir.exists() || fs::symlink_metadata(&tmp_dir).is_ok() {
            ensure_real_dir_entry(&tmp_dir, "store tmp directory", false)?;
            clean_managed_tmp(&tmp_dir)?;
        }
        ensure_real_dir_entry(&tmp_dir, "store tmp directory", true)?;
        Ok(())
    }

    pub fn root(&self) -> &Path {
        &self.root
    }

    fn validate_namespace(namespace: &str) -> Result<(), StoreError> {
        // Lowercase ASCII only to prevent case-insensitive NTFS/APFS collisions (`R13-G5-5`).
        if namespace.is_empty()
            || !namespace
                .bytes()
                .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_' || b == b'-')
        {
            return Err(StoreError::CorruptEnvelope(format!(
                "invalid store namespace: {namespace:?}"
            )));
        }
        Ok(())
    }

    fn object_path(&self, namespace: &str, key: &ContentHash) -> PathBuf {
        let hex = key.to_hex();
        self.root
            .join("objects")
            .join(namespace)
            .join(&hex[..2])
            .join(format!("{hex}.bin"))
    }

    /// Read and integrity-check a payload under `(namespace, key)`, enforcing
    /// `DecoderBudget` admission limits both before allocation and after read.
    /// Uses a shared OS reader lock and releases it before SHA-256 verification
    /// (`R13-G7-P2-16`).
    pub fn get(&self, namespace: &str, key: &ContentHash) -> Result<Option<Vec<u8>>, StoreError> {
        Self::validate_namespace(namespace)?;
        let raw = {
            let _lock = self.lock_store_shared()?;
            self.read_raw_locked(namespace, key)?
        };
        match raw {
            None => Ok(None),
            Some(bytes) => self.verify_and_unwrap_envelope(bytes),
        }
    }

    fn read_raw_locked(
        &self,
        namespace: &str,
        key: &ContentHash,
    ) -> Result<Option<Vec<u8>>, StoreError> {
        let Some((file, len)) = self.open_object_locked(namespace, key)? else {
            return Ok(None);
        };
        let mut bytes = Vec::with_capacity(usize::try_from(len).unwrap_or(0));
        file.take(self.limits.maximum_input_bytes.saturating_add(1))
            .read_to_end(&mut bytes)
            .map_err(|e| StoreError::Io(e.to_string()))?;
        Ok(Some(bytes))
    }

    // Metadata-only reads (e.g. replay) must not load trusted module exports.
    fn open_object_locked(
        &self,
        namespace: &str,
        key: &ContentHash,
    ) -> Result<Option<(File, u64)>, StoreError> {
        Self::validate_namespace(namespace)?;
        let objects_dir = self.root.join("objects");
        let ns_dir = objects_dir.join(namespace);
        let hex = key.to_hex();
        let shard_dir = ns_dir.join(&hex[..2]);
        for (dir, desc) in [
            (&objects_dir, "store objects directory"),
            (&ns_dir, "store namespace directory"),
            (&shard_dir, "store shard directory"),
        ] {
            match fs::symlink_metadata(dir) {
                Ok(m) if !m.file_type().is_symlink() && m.is_dir() => {}
                Ok(_) => {
                    return Err(StoreError::CorruptEnvelope(format!(
                        "{desc} is a symlink or not a directory"
                    )));
                }
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
                Err(e) => return Err(StoreError::Io(e.to_string())),
            }
        }
        let path = shard_dir.join(format!("{hex}.bin"));
        let meta = match fs::symlink_metadata(&path) {
            Ok(m) => m,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(StoreError::Io(e.to_string())),
        };
        if meta.file_type().is_symlink() || !meta.is_file() {
            return Err(StoreError::Io(
                "store object path exists and is not a regular file".into(),
            ));
        }
        let mut pre_budget = DecoderBudget::new(self.limits);
        pre_budget
            .admit_input(u128::from(meta.len()))
            .map_err(StoreError::Admission)?;

        let file = File::open(&path).map_err(|e| StoreError::Io(e.to_string()))?;
        Ok(Some((file, meta.len())))
    }

    // Admit the complete envelope before interpreting any payload. For a
    // content-addressed chunk, first match this digest to the manifest, then
    // hash the copied payload outside the shared lock.
    fn envelope_digest(&self, bytes: &[u8]) -> Result<ContentHash, StoreError> {
        let mut budget = DecoderBudget::new(self.limits);
        budget
            .admit_input(bytes.len() as u128)
            .map_err(StoreError::Admission)?;
        if bytes.len() < STORE_HEADER_LEN {
            return Err(StoreError::CorruptEnvelope("truncated header".into()));
        }
        if bytes[..8] != STORE_MAGIC {
            return Err(StoreError::CorruptEnvelope("bad magic".into()));
        }
        let epoch = u32::from_be_bytes([bytes[8], bytes[9], bytes[10], bytes[11]]);
        if epoch != STORE_EPOCH {
            return Err(StoreError::EpochMismatch {
                expected: STORE_EPOCH,
                actual: epoch,
            });
        }
        let mut expected_digest = [0u8; 32];
        expected_digest.copy_from_slice(&bytes[12..44]);
        Ok(ContentHash(expected_digest))
    }

    fn verify_and_unwrap_envelope(
        &self,
        mut bytes: Vec<u8>,
    ) -> Result<Option<Vec<u8>>, StoreError> {
        let expected_digest = self.envelope_digest(&bytes)?;
        let actual = ContentHash::sha256(&bytes[STORE_HEADER_LEN..]);
        if actual != expected_digest {
            return Err(StoreError::DigestMismatch);
        }
        bytes.drain(..STORE_HEADER_LEN);
        Ok(Some(bytes))
    }

    fn get_locked(
        &self,
        namespace: &str,
        key: &ContentHash,
    ) -> Result<Option<Vec<u8>>, StoreError> {
        match self.read_raw_locked(namespace, key)? {
            None => Ok(None),
            Some(bytes) => self.verify_and_unwrap_envelope(bytes),
        }
    }
}

#[cfg(test)]
mod tests;
