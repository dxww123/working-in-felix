use std::sync::Arc;

use super::*;

pub(super) fn unique_test_dir(tag: &str) -> PathBuf {
    let seq = TMP_SEQUENCE.fetch_add(1, Ordering::Relaxed);
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../target/tmp")
        .join(format!(
            "felix_store_test_{tag}_{}_{seq}",
            std::process::id()
        ))
}

#[test]
fn sha256_matches_nist_vector() {
    assert_eq!(
        ContentHash::sha256(b"abc").to_hex(),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
}

#[test]
fn store_put_get_and_corruption_detection() {
    let dir = unique_test_dir("basic");
    let _ = fs::remove_dir_all(&dir);
    let store = ContentAddressedStore::open(&dir).unwrap();
    let key = ContentHash::sha256(b"proof-request-1");
    store.put("proof", &key, b"validated").unwrap();
    assert_eq!(
        store.get("proof", &key).unwrap(),
        Some(b"validated".to_vec())
    );

    // Tamper with the stored payload and verify digest check fails.
    let path = store.object_path("proof", &key);
    let mut raw = fs::read(&path).unwrap();
    let last = raw.len() - 1;
    raw[last] ^= 0xff;
    fs::write(&path, &raw).unwrap();
    assert_eq!(store.get("proof", &key), Err(StoreError::DigestMismatch));

    store.refresh().unwrap();
    assert_eq!(store.get("proof", &key).unwrap(), None);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn store_enforces_decoder_budget_on_read() {
    let dir = unique_test_dir("budget");
    let _ = fs::remove_dir_all(&dir);
    let store = ContentAddressedStore::open(&dir).unwrap();
    let key = ContentHash::sha256(b"budget-read-key");
    store.put("proof", &key, b"validated").unwrap();
    assert_eq!(
        store.get("proof", &key).unwrap(),
        Some(b"validated".to_vec())
    );

    // Re-open with a tiny input budget smaller than the 44-byte envelope + payload.
    let mut tiny = DecoderLimits::standard();
    tiny.maximum_input_bytes = 16;
    let strict_store = ContentAddressedStore::with_limits(&dir, tiny).unwrap();
    assert!(matches!(
        strict_store.get("proof", &key),
        Err(StoreError::Admission(_))
    ));
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn object_budget_includes_the_envelope_on_both_write_and_read() {
    let dir = unique_test_dir("envelope_budget");
    let mut limits = DecoderLimits::standard();
    limits.maximum_input_bytes = 64;
    let store = ContentAddressedStore::with_limits(&dir, limits).unwrap();
    let key = ContentHash::sha256(b"exact object limit");
    let payload = vec![7u8; 64 - STORE_HEADER_LEN];
    store.put("proof", &key, &payload).unwrap();
    assert_eq!(store.get("proof", &key).unwrap(), Some(payload.clone()));
    assert_eq!(
        fs::metadata(store.object_path("proof", &key))
            .unwrap()
            .len(),
        64
    );

    let oversized = vec![8u8; payload.len() + 1];
    assert!(matches!(
        store.put("proof", &key, &oversized),
        Err(StoreError::Admission(DecoderLimitFailure {
            resource: felix_core::DecoderResource::InputBytes,
            requested: 65,
            limit: 64,
        }))
    ));
    // Rejection occurs before publication and preserves an existing entry.
    assert_eq!(store.get("proof", &key).unwrap(), Some(payload));

    limits.maximum_input_bytes = STORE_HEADER_LEN as u64;
    let header_only = ContentAddressedStore::with_limits(&dir, limits).unwrap();
    let empty_key = ContentHash::sha256(b"empty payload");
    header_only.put("proof", &empty_key, &[]).unwrap();
    assert_eq!(
        header_only.get("proof", &empty_key).unwrap(),
        Some(Vec::new())
    );
    limits.maximum_input_bytes -= 1;
    let too_small = ContentAddressedStore::with_limits(&dir, limits).unwrap();
    assert!(matches!(
        too_small.put("proof", &empty_key, &[]),
        Err(StoreError::Admission(_))
    ));
    assert!(matches!(
        too_small.get("proof", &empty_key),
        Err(StoreError::Admission(_))
    ));
    fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn graph_stamp_key_with_tag_invalidates_on_binary_or_source_change() {
    let h_prelude = ContentHash::sha256(b"prelude source v1");
    let h_mod_v1 = ContentHash::sha256(b"module-bytes-v1");
    let h_mod_v2 = ContentHash::sha256(b"module-bytes-v2");
    let k_bin1 = graph_stamp_key_with_tag(
        b"bin-v1",
        &[
            ("prelude.tex", true, h_prelude),
            ("set.tex", false, h_mod_v1),
        ],
    );
    let k_bin2 = graph_stamp_key_with_tag(
        b"bin-v2",
        &[
            ("prelude.tex", true, h_prelude),
            ("set.tex", false, h_mod_v1),
        ],
    );
    let k_src2 = graph_stamp_key_with_tag(
        b"bin-v1",
        &[
            ("prelude.tex", true, h_prelude),
            ("set.tex", false, h_mod_v2),
        ],
    );
    let k_bin1_again = graph_stamp_key_with_tag(
        b"bin-v1",
        &[
            ("prelude.tex", true, h_prelude),
            ("set.tex", false, h_mod_v1),
        ],
    );
    assert_eq!(k_bin1, k_bin1_again);
    assert_ne!(k_bin1, k_bin2);
    assert_ne!(k_bin1, k_src2);
}

#[test]
fn store_ownership_refuses_foreign_dirs_and_refresh_preserves_foreign_files() {
    // 1. Existing directory containing unrelated data must be refused by `open`.
    let foreign_dir = unique_test_dir("foreign_dir");
    let _ = fs::remove_dir_all(&foreign_dir);
    fs::create_dir_all(foreign_dir.join("objects")).unwrap();
    let user_file = foreign_dir.join("objects").join("user_data.txt");
    fs::write(&user_file, b"important user data").unwrap();
    assert!(matches!(
        ContentAddressedStore::open(&foreign_dir),
        Err(StoreError::CorruptEnvelope(_))
    ));
    assert_eq!(fs::read(&user_file).unwrap(), b"important user data");
    assert!(!foreign_dir.join(STORE_MARKER_FILE).exists());
    let _ = fs::remove_dir_all(&foreign_dir);

    // 2. Inside a real Felix store, `refresh` removes Felix-managed objects
    //    but preserves any unexpected foreign file placed inside `objects/`.
    let store_dir = unique_test_dir("safe_refresh");
    let _ = fs::remove_dir_all(&store_dir);
    let store = ContentAddressedStore::open(&store_dir).unwrap();
    let key = ContentHash::sha256(b"managed");
    store.put("proof", &key, b"payload").unwrap();
    let stray = store_dir.join("objects").join("keep_me.txt");
    let stray_nested = store_dir.join("objects").join("proof").join("notes.txt");
    fs::write(&stray, b"do not delete").unwrap();
    fs::write(&stray_nested, b"also keep").unwrap();

    store.refresh().unwrap();
    assert_eq!(store.get("proof", &key).unwrap(), None);
    assert_eq!(fs::read(&stray).unwrap(), b"do not delete");
    assert_eq!(fs::read(&stray_nested).unwrap(), b"also keep");
    let _ = fs::remove_dir_all(&store_dir);
}

#[test]
fn legacy_store_layout_adopts_cleanly_and_refresh_removes_stale_atp_index() {
    let dir = unique_test_dir("legacy_layout_upgrade");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("objects").join(LEGACY_ATP_NAMESPACE)).unwrap();
    fs::create_dir_all(dir.join("objects").join(LEGACY_GRAPH_STAMP_NAMESPACE)).unwrap();
    fs::create_dir_all(dir.join("tmp")).unwrap();
    fs::write(dir.join("tmp").join("atp_index.1.0.tmp"), b"stale").unwrap();
    let mut hdr = Vec::from(ATP_INDEX_MAGIC);
    hdr.extend_from_slice(&STORE_EPOCH.to_be_bytes());
    let idx_path = dir.join(ATP_INDEX_FILE);
    fs::write(&idx_path, &hdr).unwrap();
    fs::write(dir.join(STORE_LOCK_FILE), 7u64.to_be_bytes()).unwrap();

    let store = ContentAddressedStore::open(&dir)
        .expect("pre-existing unmarked legacy store layout must open cleanly");
    assert!(dir.join(STORE_MARKER_FILE).is_file());
    {
        let mut lock = store.lock_store().unwrap();
        assert_eq!(
            ContentAddressedStore::store_lock_state(&mut lock).unwrap(),
            (7, 0)
        );
    }

    store.refresh().unwrap();
    assert!(
        !idx_path.exists(),
        "refresh must remove stale atp_index.bin from upgraded stores"
    );
    assert_eq!(fs::metadata(dir.join(STORE_LOCK_FILE)).unwrap().len(), 16);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn h13_concurrent_open_has_no_toctou_race_and_rejects_foreign_dirs_cleanly() {
    use std::sync::Barrier;

    // 1. Concurrent `open()` on a brand-new directory from 8 threads simultaneously.
    let dir = unique_test_dir("h13_concurrent_fresh");
    let _ = fs::remove_dir_all(&dir);
    let barrier = Arc::new(Barrier::new(8));
    let mut handles = Vec::new();
    for _ in 0..8 {
        let d = dir.clone();
        let b = Arc::clone(&barrier);
        handles.push(std::thread::spawn(move || {
            b.wait();
            ContentAddressedStore::open(&d).expect("concurrent fresh open must succeed")
        }));
    }
    for h in handles {
        let _ = h.join().unwrap();
    }
    let _ = fs::remove_dir_all(&dir);

    // 2. Concurrent `open()` on an unmarked existing directory with transient `.tmp` files.
    let legacy = unique_test_dir("h13_concurrent_legacy");
    let _ = fs::remove_dir_all(&legacy);
    fs::create_dir_all(legacy.join("tmp")).unwrap();
    fs::write(legacy.join("tmp").join("atp_index.1.0.tmp"), b"x").unwrap();
    let barrier2 = Arc::new(Barrier::new(8));
    let mut handles2 = Vec::new();
    for i in 0..8 {
        let d = legacy.clone();
        let b = Arc::clone(&barrier2);
        handles2.push(std::thread::spawn(move || {
            b.wait();
            if i == 0 {
                let _ = fs::remove_file(d.join("tmp").join("atp_index.1.0.tmp"));
            }
            ContentAddressedStore::open(&d).expect("concurrent legacy open must succeed")
        }));
    }
    for h in handles2 {
        let _ = h.join().unwrap();
    }
    let _ = fs::remove_dir_all(&legacy);

    // 3. Foreign directory must be rejected WITHOUT creating `store.lock` or `.felix-store`.
    let foreign = unique_test_dir("h13_foreign");
    let _ = fs::remove_dir_all(&foreign);
    fs::create_dir_all(&foreign).unwrap();
    fs::write(foreign.join("notes.txt"), b"user document").unwrap();
    assert!(ContentAddressedStore::open(&foreign).is_err());
    assert!(!foreign.join(STORE_LOCK_FILE).exists());
    assert!(!foreign.join(STORE_MARKER_FILE).exists());
    let _ = fs::remove_dir_all(&foreign);
}

#[test]
fn p3_store_namespace_validation_tmp_cleanup_and_corrupt_lock_refresh() {
    let dir = unique_test_dir("p3_store_hardening");
    let _ = fs::remove_dir_all(&dir);
    let store = ContentAddressedStore::open(&dir).unwrap();
    let key = ContentHash::sha256(b"p3-store-key");

    // 1. Path-traversal and malformed namespaces must be rejected on both `put` and `get`.
    for bad_ns in ["", "../escape", "a/b", r"a\b", ".", "..", "ns with space"] {
        assert!(
            matches!(
                store.put(bad_ns, &key, b"x"),
                Err(StoreError::CorruptEnvelope(_))
            ),
            "put must reject invalid namespace {bad_ns:?}"
        );
        assert!(
            matches!(store.get(bad_ns, &key), Err(StoreError::CorruptEnvelope(_))),
            "get must reject invalid namespace {bad_ns:?}"
        );
    }

    // 2. Failed `put` rename must clean up its `.tmp` file instead of leaking it.
    let dest = store.object_path("leaktest", &key);
    fs::create_dir_all(&dest).unwrap(); // directory at target path forces rename failure
    assert!(store.put("leaktest", &key, b"payload").is_err());
    let leftover_tmps: Vec<_> = fs::read_dir(dir.join("tmp"))
        .unwrap()
        .collect::<std::io::Result<_>>()
        .expect("all temporary directory entries must be readable");
    assert!(
        leftover_tmps.is_empty(),
        "failed put must not leak tmp files: {leftover_tmps:?}"
    );
    fs::remove_dir(&dest).unwrap();

    // 3. Corrupt `store.lock` fails generation read, and `refresh()` self-heals it cleanly.
    let lock_path = dir.join(STORE_LOCK_FILE);
    fs::write(&lock_path, b"corrupt-lock-13").unwrap();
    {
        let mut lock = store.lock_store().unwrap();
        assert!(matches!(
            ContentAddressedStore::store_lock_state(&mut lock),
            Err(StoreError::CorruptEnvelope(_))
        ));
    }
    store
        .refresh()
        .expect("refresh must self-heal a corrupt store.lock when marker is valid");
    assert_eq!(fs::metadata(&lock_path).unwrap().len(), 16);
    {
        let mut lock = store.lock_store().unwrap();
        let (gen, committed) = ContentAddressedStore::store_lock_state(&mut lock).unwrap();
        assert_ne!(gen, 0);
        assert_ne!(gen, u64::MAX);
        assert_eq!(committed, 0);
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn r1_group5_store_empty_path_corrupt_refresh_concurrent_open_and_budget() {
    // 1. G5-4: Empty store path must be rejected before creating `store.lock` in CWD.
    assert!(matches!(
        ContentAddressedStore::open(""),
        Err(StoreError::CorruptEnvelope(_))
    ));

    // 2. G5-5: `refresh()` must clean magic-corrupted and 0-byte truncated objects
    //    under valid namespaces while leaving foreign files intact.
    let dir = unique_test_dir("r1_g5_corrupt_refresh");
    let _ = fs::remove_dir_all(&dir);
    let store = ContentAddressedStore::open(&dir).unwrap();
    let k_magic = ContentHash::sha256(b"corrupt-magic-key");
    let k_trunc = ContentHash::sha256(b"corrupt-trunc-key");
    store.put("graph", &k_magic, b"payload-1").unwrap();
    store.put("module", &k_trunc, b"payload-2").unwrap();

    let magic_path = store.object_path("graph", &k_magic);
    let mut raw = fs::read(&magic_path).unwrap();
    raw[0] ^= 0xFF;
    fs::write(&magic_path, &raw).unwrap();

    let trunc_path = store.object_path("module", &k_trunc);
    fs::write(&trunc_path, b"").unwrap();

    let foreign_root = dir.join("objects").join("keep_me.txt");
    let foreign_ns = dir.join("objects").join("graph").join("notes.txt");
    fs::write(&foreign_root, b"user-file-1").unwrap();
    fs::write(&foreign_ns, b"user-file-2").unwrap();

    assert!(matches!(
        store.get("graph", &k_magic),
        Err(StoreError::CorruptEnvelope(_))
    ));
    assert!(matches!(
        store.get("module", &k_trunc),
        Err(StoreError::CorruptEnvelope(_))
    ));

    store.refresh().unwrap();
    assert_eq!(store.get("graph", &k_magic).unwrap(), None);
    assert_eq!(store.get("module", &k_trunc).unwrap(), None);
    assert_eq!(fs::read(&foreign_root).unwrap(), b"user-file-1");
    assert_eq!(fs::read(&foreign_ns).unwrap(), b"user-file-2");

    // 3. G5-8: Overwriting an existing key atomically succeeds and non-regular object path errors.
    let k_over = ContentHash::sha256(b"atomic-overwrite");
    store.put("proof", &k_over, b"v1").unwrap();
    store.put("proof", &k_over, b"v2-longer").unwrap();
    assert_eq!(
        store.get("proof", &k_over).unwrap(),
        Some(b"v2-longer".to_vec())
    );

    let k_dir = ContentHash::sha256(b"dir-at-object-path");
    let dir_obj = store.object_path("proof", &k_dir);
    fs::create_dir_all(&dir_obj).unwrap();
    assert!(matches!(store.get("proof", &k_dir), Err(StoreError::Io(_))));
    let _ = fs::remove_dir(&dir_obj);

    let _ = fs::remove_dir_all(&dir);

    // 4. G5-6: Concurrent `open()` + `put()` + `refresh()` on a fresh unmarked dir must not race.
    let race_dir = unique_test_dir("r1_g5_concurrent_open_refresh");
    let _ = fs::remove_dir_all(&race_dir);
    fs::create_dir_all(&race_dir).unwrap();
    let mut handles = Vec::new();
    for tid in 0..8usize {
        let p = race_dir.clone();
        handles.push(std::thread::spawn(move || {
            for iter in 0..4usize {
                let s = ContentAddressedStore::open(&p).expect("concurrent open must succeed");
                let k = ContentHash::sha256(format!("t{tid}-i{iter}").as_bytes());
                s.put("proof", &k, b"ok")
                    .expect("concurrent put must succeed");
                if tid % 2 == 0 && iter == 1 {
                    s.refresh().expect("concurrent refresh must succeed");
                }
            }
        }));
    }
    for h in handles {
        h.join().unwrap();
    }
    let _ = fs::remove_dir_all(&race_dir);
}

#[test]
fn r2_group5_store_generation_heal_oversized_marker_and_volume_root() {
    // 1. R2-G5-1: Corrupting `store.lock` (wrong length OR `u64::MAX`) followed by `refresh()`
    //    must heal cleanly to a fresh non-colliding epoch.
    let dir = unique_test_dir("r2_g5_gen_heal");
    let _ = fs::remove_dir_all(&dir);
    let store = ContentAddressedStore::open(&dir).unwrap();
    store.refresh().unwrap();

    fs::write(dir.join(STORE_LOCK_FILE), b"corrupt-lock!").unwrap();
    store.refresh().unwrap();
    let gen1 = {
        let mut lock = store.lock_store().unwrap();
        ContentAddressedStore::store_lock_state(&mut lock)
            .unwrap()
            .0
    };
    assert_ne!(gen1, 0);
    assert_ne!(gen1, u64::MAX);

    fs::write(dir.join(STORE_LOCK_FILE), u64::MAX.to_be_bytes()).unwrap();
    store.refresh().unwrap();
    let gen2 = {
        let mut lock = store.lock_store().unwrap();
        ContentAddressedStore::store_lock_state(&mut lock)
            .unwrap()
            .0
    };
    assert_ne!(gen2, 0);
    assert_ne!(gen2, u64::MAX);
    assert_ne!(gen2, gen1);
    let _ = fs::remove_dir_all(&dir);

    // 2. R2-G5-2: Volume / filesystem root is rejected before touching disk.
    #[cfg(windows)]
    let vol_root = PathBuf::from(r"C:\");
    #[cfg(not(windows))]
    let vol_root = PathBuf::from("/");
    assert!(matches!(
        ContentAddressedStore::open(&vol_root),
        Err(StoreError::CorruptEnvelope(_))
    ));

    // 3. R2-G5-3: Oversized `.felix-store` marker is rejected via metadata length without full read.
    let big_marker_dir = unique_test_dir("r2_g5_big_marker");
    let _ = fs::remove_dir_all(&big_marker_dir);
    fs::create_dir_all(&big_marker_dir).unwrap();
    fs::write(big_marker_dir.join(STORE_MARKER_FILE), vec![b'X'; 4096]).unwrap();
    assert!(matches!(
        ContentAddressedStore::open(&big_marker_dir),
        Err(StoreError::CorruptEnvelope(_))
    ));
    let _ = fs::remove_dir_all(&big_marker_dir);
}

#[test]
fn r3_group5_store_root_normalization_and_crash_safe_generation() {
    // 1. R3-G5-1: Reject `.`, `./`, `..`, `sub/.`, `sub/..`, and `vol/sub/..`!
    let bad_paths = [
        PathBuf::from(""),
        PathBuf::from("."),
        PathBuf::from("./"),
        PathBuf::from(".."),
        PathBuf::from("sub/."),
        PathBuf::from("sub/.."),
        #[cfg(windows)]
        PathBuf::from(r"C:\Windows\.."),
        #[cfg(not(windows))]
        PathBuf::from("/tmp/.."),
    ];
    for bad in bad_paths {
        assert!(
            matches!(
                ContentAddressedStore::open(&bad),
                Err(StoreError::CorruptEnvelope(_))
            ),
            "R3-G5-1: store root `{bad:?}` must be rejected"
        );
    }

    // Positive: trailing separator on a real store dir is normalized cleanly!
    let base_dir = unique_test_dir("r3_g5_trailing_slash");
    let _ = fs::remove_dir_all(&base_dir);
    let with_slash = PathBuf::from(format!("{}/", base_dir.display()));
    let store = ContentAddressedStore::open(&with_slash)
        .expect("R3-G5-1 positive: real store dir with trailing slash must open cleanly");
    assert_eq!(store.root, base_dir);
    let _ = fs::remove_dir_all(&base_dir);

    // 2. R3-G5-2: `allocate_next_store_generation` NEVER yields `u64::MAX`, `0`, or `prev`.
    for _ in 0..64 {
        let g = ContentAddressedStore::allocate_next_store_generation(Some(u64::MAX - 1));
        assert_ne!(g, 0);
        assert_ne!(g, u64::MAX);
        assert_ne!(g, u64::MAX - 1);
    }
}

#[test]
fn r8_group5_store_symlink_dir_rejection() {
    // R8-G5-2: Symlinked `objects/<ns>` or `objects/<ns>/<shard>` MUST be rejected
    // by `get()` even after `refresh()`!
    let dir_a = unique_test_dir("r8_g5_2_ext");
    let dir_b = unique_test_dir("r8_g5_2_victim");
    let _ = fs::remove_dir_all(&dir_a);
    let _ = fs::remove_dir_all(&dir_b);
    let store_a = ContentAddressedStore::open(&dir_a).unwrap();
    let store_b = ContentAddressedStore::open(&dir_b).unwrap();
    let key = ContentHash::sha256(b"r8-g5-2-graph-key");
    store_a.put("graph", &key, b"external-payload").unwrap();

    let victim_ns = dir_b.join("objects").join("graph");
    let _ = fs::remove_dir_all(&victim_ns);
    fs::create_dir_all(dir_b.join("objects")).unwrap();
    let target_ns = dir_a.join("objects").join("graph");
    #[cfg(windows)]
    let mk_junction = |link: &Path, target: &Path| -> bool {
        if std::os::windows::fs::symlink_dir(target, link).is_ok() {
            return true;
        }
        let parent_abs = fs::canonicalize(link.parent().unwrap()).unwrap();
        let target_abs = fs::canonicalize(target).unwrap();
        let strip_unc = |p: &Path| {
            let s = p.to_string_lossy().replace('/', "\\");
            s.strip_prefix(r"\\?\").unwrap_or(&s).to_string()
        };
        let link_win = format!(
            "{}\\{}",
            strip_unc(&parent_abs),
            link.file_name().unwrap().to_string_lossy()
        );
        let target_win = strip_unc(&target_abs);
        std::process::Command::new("cmd")
            .args(["/C", "mklink", "/J", &link_win, &target_win])
            .output()
            .is_ok_and(|o| o.status.success())
    };
    #[cfg(unix)]
    let linked = std::os::unix::fs::symlink(&target_ns, &victim_ns).is_ok();
    #[cfg(windows)]
    let linked = mk_junction(&victim_ns, &target_ns);
    assert!(
        linked,
        "R8-G5-2: test must create symlink/junction to exercise get_locked check"
    );
    store_b.refresh().unwrap();
    let res = store_b.get("graph", &key);
    assert!(
        matches!(res, Err(StoreError::CorruptEnvelope(_))),
        "R8-G5-2: get() must reject symlinked/junctioned objects/<ns>, got {res:?}"
    );
    // Also test symlinked shard directory `objects/graph/<shard>`.
    let _ = fs::remove_dir(&victim_ns);
    let _ = fs::remove_file(&victim_ns);
    fs::create_dir_all(&victim_ns).unwrap();
    let shard = &key.to_hex()[..2];
    let victim_shard = victim_ns.join(shard);
    let target_shard = target_ns.join(shard);
    #[cfg(unix)]
    let shard_linked = std::os::unix::fs::symlink(&target_shard, &victim_shard).is_ok();
    #[cfg(windows)]
    let shard_linked = mk_junction(&victim_shard, &target_shard);
    assert!(
        shard_linked,
        "R8-G5-2: test must create symlink/junction for shard dir"
    );
    store_b.refresh().unwrap();
    let shard_res = store_b.get("graph", &key);
    assert!(
        matches!(shard_res, Err(StoreError::CorruptEnvelope(_))),
        "R8-G5-2: get() must reject symlinked/junctioned objects/<ns>/<shard>, got {shard_res:?}"
    );
    // Also verify non-symlinked shard works normally after removing the symlink.
    let _ = fs::remove_dir(&victim_shard);
    let _ = fs::remove_file(&victim_shard);
    assert_eq!(store_b.get("graph", &key).unwrap(), None);
    store_b.put("graph", &key, b"local-payload").unwrap();
    assert_eq!(
        store_b.get("graph", &key).unwrap().as_deref(),
        Some(b"local-payload".as_slice())
    );
    let _ = fs::remove_dir_all(&dir_b);
    let _ = fs::remove_dir_all(&dir_a);
}

#[test]
fn r12_group5_store_foreign_dir_and_tmp_filename_validation() {
    // R12-G5-8: Foreign dirs with arbitrary `tmp/*.tmp`, git-like empty `objects/info`,
    // or invalid namespace dir names must be rejected without touching user files.
    let f_tmp = unique_test_dir("r12_g5_8_foreign_tmp");
    let _ = fs::remove_dir_all(&f_tmp);
    fs::create_dir_all(f_tmp.join("tmp")).unwrap();
    let precious = f_tmp.join("tmp").join("precious.tmp");
    fs::write(&precious, b"user-backup").unwrap();
    assert!(matches!(
        ContentAddressedStore::open(&f_tmp),
        Err(StoreError::CorruptEnvelope(_))
    ));
    assert_eq!(fs::read(&precious).unwrap(), b"user-backup");
    let _ = fs::remove_dir_all(&f_tmp);

    let f_git = unique_test_dir("r12_g5_8_foreign_git");
    let _ = fs::remove_dir_all(&f_git);
    fs::create_dir_all(f_git.join("objects").join("info")).unwrap();
    fs::create_dir_all(f_git.join("objects").join("pack")).unwrap();
    assert!(matches!(
        ContentAddressedStore::open(&f_git),
        Err(StoreError::CorruptEnvelope(_))
    ));
    let _ = fs::remove_dir_all(&f_git);

    let f_badns = unique_test_dir("r12_g5_8_foreign_badns");
    let _ = fs::remove_dir_all(&f_badns);
    fs::create_dir_all(f_badns.join("objects").join("bad ns")).unwrap();
    assert!(matches!(
        ContentAddressedStore::open(&f_badns),
        Err(StoreError::CorruptEnvelope(_))
    ));
    let _ = fs::remove_dir_all(&f_badns);

    // Positive: `is_felix_tmp_filename` accepts exact Felix naming grammar and rejects others.
    let valid_hex = ContentHash::sha256(b"x").to_hex();
    assert!(is_felix_tmp_filename("atp_index.123.0.tmp"));
    assert!(is_felix_tmp_filename("felix-store-marker.99.4.tmp"));
    assert!(is_felix_tmp_filename(&format!(
        "module.{valid_hex}.1.2.tmp"
    )));
    assert!(!is_felix_tmp_filename("precious.tmp"));
    assert!(!is_felix_tmp_filename("atp_index.abc.0.tmp"));
    assert!(!is_felix_tmp_filename("atp_index.1.tmp"));
    assert!(!is_felix_tmp_filename("module.deadbeef.1.2.tmp"));
}

#[test]
fn r14_store_concurrent_open_regression() {
    // G5: concurrent `ContentAddressedStore::open` on a brand-new directory must all
    // succeed via `O_EXCL` marker retry without racing to failure.
    let race_dir = unique_test_dir("r14_concurrent_open");
    let _ = fs::remove_dir_all(&race_dir);
    let barrier = Arc::new(std::sync::Barrier::new(6));
    let handles: Vec<_> = (0..6)
        .map(|_| {
            let d = race_dir.clone();
            let b = Arc::clone(&barrier);
            std::thread::spawn(move || {
                b.wait();
                ContentAddressedStore::open(&d).expect("concurrent store open must succeed")
            })
        })
        .collect();
    for h in handles {
        let _ = h.join().unwrap();
    }
    let _ = fs::remove_dir_all(&race_dir);
}
