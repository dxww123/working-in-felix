use super::*;
use std::cell::{Cell, RefCell};
use std::io::{BufRead, BufReader};
use std::process::{Child, Command, Stdio};

mod prefixes;

const KEY: ContentHash = ContentHash([41; 32]);
const OTHER: ContentHash = ContentHash([82; 32]);
const OLD: &[u8] = b"old";
const NEW: &[u8] = b"new";
const CHILD_MODE: &str = "FELIX_STORE_TEST_CERTIFICATE_WORKER";
const BLOCKED: &str = "worker waiting for certificate";

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Point {
    PublishedChunk,
    StagedHead,
    Reclaiming,
    ReadManifest,
    BeforeHead,
    AfterHead,
}

type Action = fn(&ContentAddressedStore);
thread_local! {
    static NEXT: Cell<Option<(Point, Action)>> = const { Cell::new(None) };
    static WORKER: RefCell<Option<Child>> = const { RefCell::new(None) };
}

pub(super) fn checkpoint(store: &ContentAddressedStore, point: Point) {
    if let Some((expected, action)) = NEXT.get() {
        if expected == point {
            NEXT.set(None);
            action(store);
        }
    }
}

struct Fixture(ContentAddressedStore);

impl Fixture {
    fn new() -> Self {
        Self(ContentAddressedStore::open(crate::tests::unique_test_dir("transaction")).unwrap())
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        fs::remove_dir_all(self.0.root()).unwrap();
    }
}

fn update(slot: ContentHash, generation: u64, content: &[u8]) -> ModuleUpdate<'_> {
    ModuleUpdate {
        slot,
        generation,
        version: ContentHash::sha256(content),
        proof_key: slot,
        export: content,
        search: content,
        generated: b"common",
        fresh: false,
    }
}

fn assert_version(store: &ContentAddressedStore, slot: ContentHash, content: &[u8]) {
    let export = store
        .read_verified(&slot, &ContentHash::sha256(content))
        .unwrap()
        .unwrap();
    assert_eq!(export, content);
    let (proofs, damaged) = store
        .read_proofs_with_status(&slot, &slot)
        .unwrap()
        .unwrap();
    assert!(!damaged);
    assert_eq!(proofs.search, content);
    assert_eq!(proofs.generated, b"common");
}

fn limited_store(dir: &Path, maximum_input_bytes: u64) -> ContentAddressedStore {
    let mut limits = felix_core::DecoderLimits::standard();
    limits.maximum_input_bytes = maximum_input_bytes;
    ContentAddressedStore::with_limits(dir, limits).unwrap()
}

#[test]
fn small_store_rejects_larger_chunked_replacements_before_publication() {
    let Fixture(ref st) = Fixture::new();
    st.publish_module(update(KEY, 1, OLD)).unwrap();
    let store = limited_store(st.root(), 4096);
    let bytes = vec![42; 4096];
    let mut request = update(KEY, 2, NEW);
    request.search = &bytes;
    assert!(matches!(
        store.publish_module(request),
        Err(StoreError::Admission(_))
    ));
    assert_version(st, KEY, OLD);
    assert_eq!(fs::read_dir(st.root.join("tmp")).unwrap().count(), 0);
    let mut req = update(KEY, 3, NEW);
    req.search = &bytes;
    st.publish_module(req).unwrap();
    assert!(matches!(
        store.read_proofs(&KEY, &KEY),
        Err(StoreError::Admission(_))
    ));
}

#[test]
fn logical_limit_counts_every_reference_before_any_chunk_read() {
    let Fixture(ref st) = Fixture::new();
    let group = Group {
        len: 256 << 20,
        frames: 0,
        parts: vec![OTHER; (256 << 20) / TARGET],
    };
    let mut head = Head::build(st, &update(KEY, 1, OLD)).unwrap().0;
    head.search = vec![group];
    st.put(HEADS, &KEY, &head.encode(OLD).unwrap()).unwrap();
    let store = limited_store(st.root(), 8 << 20);
    assert!(
        matches!(store.read_proofs(&KEY,&KEY),Err(StoreError::Admission(err))
        if err.requested == (256<<20)+6 && err.limit == (256<<20))
    );
    let mut manifest = st.get(HEADS, &KEY).unwrap().unwrap();
    manifest[..4].copy_from_slice(&u32::MAX.to_be_bytes());
    st.put(HEADS, &KEY, &manifest).unwrap();
    assert!(st.read_verified(&KEY, &head.version).is_err());
    assert!(st.read_proofs(&KEY, &KEY).is_err());
}

#[test]
fn proof_manifest_binds_key_and_requires_all_chunks() {
    let Fixture(ref store) = Fixture::new();
    let bytes = vec![3; TARGET + 17];
    let mut req = update(KEY, 1, OLD);
    req.search = &bytes;
    store.publish_module(req).unwrap();
    assert_eq!(
        store.read_proofs(&KEY, &KEY).unwrap().unwrap().search,
        bytes
    );
    assert!(store.read_proofs(&KEY, &OTHER).unwrap().is_none());
    assert!(store.read_verified(&KEY, &OTHER).unwrap().is_none());
    store
        .put(HEADS, &OTHER, &store.get(HEADS, &KEY).unwrap().unwrap())
        .unwrap();
    assert!(store.read_proofs(&OTHER, &OTHER).is_err());
    let key = ContentHash::sha256(&bytes[TARGET..]);
    store.put(BLOCKS, &key, &[4; 17]).unwrap();
    let (partial, damaged) = store.read_proofs_with_status(&KEY, &KEY).unwrap().unwrap();
    assert!(damaged && partial.search.is_empty());
    assert_eq!(partial.generated, b"common");
    let path = store.object_path(BLOCKS, &key);
    let mut raw = fs::read(&path).unwrap();
    raw[12..STORE_HEADER_LEN].copy_from_slice(&key.0);
    fs::write(&path, raw).unwrap();
    assert!(
        store
            .read_proofs_with_status(&KEY, &KEY)
            .unwrap()
            .unwrap()
            .1
    );
    fs::remove_file(path).unwrap();
    assert!(
        store
            .read_proofs_with_status(&KEY, &KEY)
            .unwrap()
            .unwrap()
            .1
    );
}

#[test]
fn shared_chunk_across_streams_and_modules_lives_until_last_reference() {
    let Fixture(ref store) = Fixture::new();
    let mut req = update(KEY, 1, OLD);
    req.generated = OLD;
    store.publish_module(req).unwrap();
    let key = ContentHash::sha256(OLD);
    assert_eq!(
        store.read_proofs(&KEY, &KEY).unwrap().unwrap().generated,
        OLD
    );
    store.publish_module(update(OTHER, 2, OLD)).unwrap();
    store.publish_module(update(KEY, 3, NEW)).unwrap();
    assert_version(store, OTHER, OLD);
    assert_version(store, KEY, NEW);
    store.publish_module(update(OTHER, 4, NEW)).unwrap();
    for ns in [BLOCKS, REFS] {
        assert!(!store.object_path(ns, &key).exists());
    }
    assert!(!store.publish_module(update(OTHER, 2, OLD)).unwrap());
    assert_version(store, OTHER, NEW);
    #[cfg(windows)]
    {
        use std::os::windows::fs::OpenOptionsExt;
        let _pinned = OpenOptions::new()
            .read(true)
            .share_mode(0)
            .open(store.object_path(HEADS, &KEY))
            .unwrap();
        assert!(store.refresh().is_err());
    }
    assert_version(store, KEY, NEW);
}

#[test]
fn independent_read_ignores_bad_export_and_repair_replaces_bad_blocks() {
    let Fixture(ref store) = Fixture::new();
    store.publish_module(update(KEY, 1, OLD)).unwrap();
    let path = store.object_path(HEADS, &KEY);
    let mut data = fs::read(&path).unwrap();
    *data.last_mut().unwrap() ^= 1;
    fs::write(path, &data).unwrap();
    assert!(store
        .read_verified(&KEY, &ContentHash::sha256(OLD))
        .is_err());
    assert_eq!(store.read_proofs(&KEY, &KEY).unwrap().unwrap().search, OLD);
    let key = ContentHash::sha256(OLD);
    store.put(BLOCKS, &key, b"bad").unwrap();
    let mut req = update(KEY, 2, OLD);
    req.fresh = true;
    store.publish_module(req).unwrap();
    assert_version(store, KEY, OLD);
}

#[test]
fn one_bad_search_group_preserves_prior_and_later_solver_slots() {
    let Fixture(ref store) = Fixture::new();
    let frame = |id| {
        let n = TARGET / 600;
        let mut bytes = (n as u32).to_be_bytes().to_vec();
        bytes.resize(4 + n, id);
        bytes
    };
    let mut search = format::SOLVER.to_vec();
    for i in 0..1000 {
        if i == 499 {
            search.extend_from_slice(&(TARGET as u32).to_be_bytes());
            search.extend(vec![9; TARGET]);
        } else {
            search.extend(frame(i as u8));
        }
    }
    let mut req = update(KEY, 1, OLD);
    req.search = &search;
    store.publish_module(req).unwrap();
    let head = store.head_locked(&KEY, Kind::Complete).unwrap().unwrap();
    assert_eq!(head.search.len(), 3);
    assert_eq!(head.search[1].frames, 1);
    assert_eq!(
        store.read_proofs(&KEY, &KEY).unwrap().unwrap().search,
        search
    );
    fs::remove_file(store.object_path(BLOCKS, &head.search[1].parts[0])).unwrap();
    let (proofs, bad) = store.read_proofs_with_status(&KEY, &KEY).unwrap().unwrap();
    assert!(bad);
    let mut data = &proofs.search[8..];
    let mut hits = 0;
    for i in 0..1000 {
        let n = u32::from_be_bytes(format::take(&mut data).unwrap()) as usize;
        if i == 499 {
            assert_eq!(n, 0);
        } else {
            assert_eq!(data[..n], frame(i as u8)[4..]);
            hits += 1;
        }
        data = &data[n..];
    }
    assert_eq!(hits, 999);
    assert!(data.is_empty());
    let mut req = update(KEY, 2, OLD);
    req.search = &search;
    store.publish_module(req).unwrap();
    assert!(
        !store
            .read_proofs_with_status(&KEY, &KEY)
            .unwrap()
            .unwrap()
            .1
    );
}

fn worker_store() -> ContentAddressedStore {
    let dir = std::env::current_dir().unwrap();
    assert!(dir
        .file_name()
        .unwrap()
        .to_string_lossy()
        .starts_with("felix_store_test_transaction_"));
    ContentAddressedStore::open(dir).unwrap()
}

fn spawn(store: &ContentAddressedStore, mode: &str) -> Child {
    Command::new(std::env::current_exe().unwrap())
        .current_dir(store.root())
        .env(CHILD_MODE, mode)
        .args([
            "--exact",
            "proof_cache::tests::transaction_worker",
            "--nocapture",
        ])
        .stderr(Stdio::piped())
        .stdout(Stdio::null())
        .spawn()
        .unwrap()
}

fn launch_worker(store: &ContentAddressedStore, mode: &str) {
    let mut child = spawn(store, mode);
    let mut reply = String::new();
    BufReader::new(child.stderr.as_mut().unwrap())
        .read_line(&mut reply)
        .unwrap();
    assert_eq!(reply.trim(), BLOCKED);
    WORKER.set(Some(child));
}

#[test]
fn transaction_worker() {
    let Ok(mode) = std::env::var(CHILD_MODE) else {
        return;
    };
    let store = worker_store();
    let (action, phase) = mode.split_once('-').unwrap_or(("module", &mode));
    if matches!(phase, "before" | "after" | "chunk" | "staged" | "reclaim") {
        let point = match phase {
            "staged" => Point::StagedHead,
            "reclaim" => Point::Reclaiming,
            "chunk" => Point::PublishedChunk,
            "before" => Point::BeforeHead,
            _ => Point::AfterHead,
        };
        NEXT.set(Some((point, |_| std::process::exit(73))));
        match action {
            "draft" => store.publish_draft(prefixes::draft(3, NEW)),
            "promote" => store.publish_module_with_prefix(update(KEY, 3, NEW), NEW),
            _ => store.publish_module(update(KEY, 2, NEW)),
        }
        .unwrap();
        panic!("worker missed crash point");
    }
    let lock = store.open_lock_file().unwrap();
    assert!(matches!(lock.try_lock(), Err(fs::TryLockError::WouldBlock)));
    if mode == "read" {
        lock.try_lock_shared().unwrap();
    } else {
        assert!(matches!(
            lock.try_lock_shared(),
            Err(fs::TryLockError::WouldBlock)
        ));
    }
    drop(lock);
    eprintln!("{BLOCKED}");
    if mode == "replace" {
        store.publish_module(update(KEY, 2, NEW)).unwrap();
    } else {
        store.refresh().unwrap();
    }
}

#[test]
fn refresh_waits_for_entire_transaction() {
    let Fixture(ref store) = Fixture::new();
    NEXT.set(Some((Point::PublishedChunk, |s| launch_worker(s, "write"))));
    store.publish_module(update(KEY, 1, OLD)).unwrap();
    assert!(WORKER.take().unwrap().wait().unwrap().success());
    assert!(store.read_proofs(&KEY, &KEY).unwrap().is_none());
    store.publish_module(update(KEY, 2, NEW)).unwrap();
    NEXT.set(Some((Point::ReadManifest, |s| launch_worker(s, "read"))));
    assert_eq!(store.read_proofs(&KEY, &KEY).unwrap().unwrap().search, NEW);
    assert!(WORKER.take().unwrap().wait().unwrap().success());
    assert!(store.read_proofs(&KEY, &KEY).unwrap().is_none());
}

#[test]
fn concurrent_writers_share_chunks_and_publish_one_complete_version() {
    let Fixture(ref store) = Fixture::new();
    NEXT.set(Some((Point::BeforeHead, |s| launch_worker(s, "replace"))));
    store.publish_module(update(KEY, 1, OLD)).unwrap();
    assert!(WORKER.take().unwrap().wait().unwrap().success());
    assert_version(store, KEY, NEW);
    assert_eq!(fs::read_dir(store.root.join("tmp")).unwrap().count(), 0);
}

#[test]
fn process_death_before_or_after_replace_recovers_without_mixing_versions() {
    for mode in ["staged", "chunk", "before", "after", "reclaim"] {
        let Fixture(ref store) = Fixture::new();
        store.publish_module(update(KEY, 1, OLD)).unwrap();
        assert_eq!(spawn(store, mode).wait().unwrap().code(), Some(73));
        let (expected, retired) = if matches!(mode, "after" | "reclaim") {
            (NEW, OLD)
        } else {
            (OLD, NEW)
        };
        let reader = ContentAddressedStore::open(store.root()).unwrap();
        assert_version(&reader, KEY, expected);
        let g = reader.begin_verification().unwrap();
        assert!(reader.begin_verification().unwrap() > g);
        assert_version(&reader, KEY, expected);
        for ns in [BLOCKS, REFS] {
            assert!(!reader
                .object_path(ns, &ContentHash::sha256(retired))
                .exists());
        }
        assert_eq!(fs::read_dir(store.root.join("tmp")).unwrap().count(), 0);
    }
}

#[test]
fn missing_reverse_index_does_not_orphan_a_shared_block() {
    let Fixture(ref store) = Fixture::new();
    store.publish_module(update(KEY, 1, OLD)).unwrap();
    let key = ContentHash::sha256(OLD);
    fs::remove_file(store.object_path(REFS, &key)).unwrap();
    store.publish_module(update(OTHER, 2, OLD)).unwrap();
    store.publish_module(update(OTHER, 3, NEW)).unwrap();
    assert_version(store, KEY, OLD);
    assert!(!store.publish_module(update(KEY, 1, NEW)).unwrap());
    store.publish_module(update(KEY, 4, NEW)).unwrap();
    assert!(!store.object_path(BLOCKS, &key).exists());
}

#[test]
fn broken_head_after_interruption_does_not_prevent_fresh_publication() {
    let Fixture(ref store) = Fixture::new();
    store.publish_module(update(KEY, 1, OLD)).unwrap();
    assert_eq!(spawn(store, "before").wait().unwrap().code(), Some(73));
    fs::write(store.object_path(HEADS, &KEY), b"bad").unwrap();
    let mut req = update(KEY, store.begin_verification().unwrap(), NEW);
    req.fresh = true;
    store.publish_module(req).unwrap();
    assert_version(store, KEY, NEW);
}

#[cfg(windows)]
#[test]
fn windows_denied_replace_and_post_commit_cleanup_have_distinct_outcomes() {
    use std::os::windows::fs::OpenOptionsExt;
    let Fixture(ref store) = Fixture::new();
    store.publish_module(update(KEY, 1, OLD)).unwrap();
    // Permit readers and writers, but deny delete/rename.
    let pin = |path| {
        OpenOptions::new()
            .read(true)
            .share_mode(3)
            .open(path)
            .unwrap()
    };
    let held = pin(store.object_path(HEADS, &KEY));
    assert!(matches!(
        store.publish_module(update(KEY, 2, NEW)),
        Err(StoreError::Io(_))
    ));
    drop(held);
    assert_version(store, KEY, OLD);
    let path = store.object_path(BLOCKS, &ContentHash::sha256(OLD));
    let held = pin(path.clone());
    assert!(matches!(
        store.publish_module(update(KEY, 3, NEW)),
        Err(StoreError::CommittedMaintenance(_))
    ));
    assert_version(store, KEY, NEW);
    drop(held);
    store.begin_verification().unwrap();
    assert!(!path.exists());
    assert_version(store, KEY, NEW);
}

#[test]
fn disk_full_during_staging_preserves_previous_version_and_allows_retry() {
    for ns in [HEADS, META, REFS, BLOCKS] {
        let Fixture(ref store) = Fixture::new();
        store.publish_module(update(KEY, 1, OLD)).unwrap();
        crate::publication::simulate_disk_full(ns);
        let err = store.publish_module(update(KEY, 2, NEW)).unwrap_err();
        assert!(matches!(err, StoreError::Io(_)), "{ns}: {err:?}");
        assert_version(store, KEY, OLD);
        assert_eq!(fs::read_dir(store.root.join("tmp")).unwrap().count(), 0);
        let next = store.begin_verification().unwrap();
        assert!(store.publish_module(update(KEY, next, NEW)).unwrap());
        assert_version(store, KEY, NEW);
    }
}

#[test]
fn failed_chunk_commit_preserves_previous_root_and_reclaims_staging() {
    let Fixture(ref store) = Fixture::new();
    store.publish_module(update(KEY, 1, OLD)).unwrap();
    let blocked = store.object_path(BLOCKS, &ContentHash::sha256(NEW));
    fs::create_dir_all(&blocked).unwrap();
    assert!(store.publish_module(update(KEY, 2, NEW)).is_err());
    assert_version(store, KEY, OLD);
    assert_eq!(fs::read_dir(store.root.join("tmp")).unwrap().count(), 0);
    fs::remove_dir(&blocked).unwrap();
    store.begin_verification().unwrap();
    store.publish_module(update(KEY, 3, NEW)).unwrap();
    assert_version(store, KEY, NEW);
}

#[test]
fn empty_proofs_and_tail_reuse_do_not_accumulate() {
    let Fixture(ref store) = Fixture::new();
    let mut req = update(KEY, 1, OLD);
    req.search = &[];
    req.generated = &[];
    store.publish_module(req).unwrap();
    assert!(store
        .read_proofs(&KEY, &KEY)
        .unwrap()
        .unwrap()
        .search
        .is_empty());
    let mut bytes = vec![1; TARGET + 17];
    let shared = ContentHash::sha256(&bytes[..TARGET]);
    for generation in 2..=21 {
        bytes[TARGET] = generation as u8;
        let mut req = update(KEY, generation, NEW);
        req.search = &bytes;
        store.publish_module(req).unwrap();
        assert!(store.object_path(BLOCKS, &shared).exists());
        let n = |ns: &str| {
            fs::read_dir(store.root.join("objects").join(ns))
                .unwrap()
                .map(|s| fs::read_dir(s.unwrap().path()).unwrap().count())
                .sum::<usize>()
        };
        assert_eq!(n(HEADS), 1);
        assert_eq!(n(BLOCKS), 3);
        assert_eq!(n(REFS), 3);
    }
}
