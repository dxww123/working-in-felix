use super::*;

const PARTIAL: &[u8] = b"first draft";

pub(super) fn draft(generation: u64, data: &[u8]) -> DraftUpdate<'_> {
    DraftUpdate {
        slot: KEY,
        generation,
        index: data,
        search: data,
        generated: b"common",
        fresh: false,
    }
}

fn seed(store: &ContentAddressedStore) {
    assert!(store
        .publish_module_with_prefix(update(KEY, 1, OLD), OLD)
        .unwrap());
    assert!(store.publish_draft(draft(2, PARTIAL)).unwrap());
}

fn count(store: &ContentAddressedStore, ns: &str) -> usize {
    let dir = store.root.join("objects").join(ns);
    if !dir.exists() {
        return 0;
    }
    fs::read_dir(dir)
        .unwrap()
        .map(|s| fs::read_dir(s.unwrap().path()).unwrap().count())
        .sum()
}

fn check_prefixes(store: &ContentAddressedStore, expected: &[(bool, &[u8])]) {
    let results = store.read_prefixes(&KEY).unwrap();
    assert_eq!(results.len(), expected.len());
    for (found, &(is_draft, data)) in results.iter().zip(expected) {
        assert_eq!(found.draft, is_draft);
        assert_eq!(found.index, data);
        let proof = found
            .read_certificate(store, data.len() as u32, 6)
            .unwrap()
            .unwrap();
        assert_eq!(proof.search, data);
        assert_eq!(proof.generated, b"common");
    }
}

#[test]
fn draft_cannot_be_imported_or_replayed_as_a_finished_module() {
    let Fixture(ref store) = Fixture::new();
    store.publish_draft(draft(1, PARTIAL)).unwrap();
    let zero = ContentHash([0; 32]);
    assert!(store.read_verified(&KEY, &zero).unwrap().is_none());
    assert!(store.read_proofs(&KEY, &zero).unwrap().is_none());
    check_prefixes(store, &[(true, PARTIAL)]);
    let bytes = store.get(DRAFTS, &KEY).unwrap().unwrap();
    store.put(HEADS, &KEY, &bytes).unwrap();
    assert!(store.read_verified(&KEY, &zero).is_err());
    assert!(store.read_proofs(&KEY, &zero).is_err());
    store.publish_module(update(KEY, 2, NEW)).unwrap();
    assert_version(store, KEY, NEW);
    check_prefixes(store, &[]);
    assert_eq!(count(store, INDICES), 0);
}

#[test]
fn one_generation_order_and_one_reference_per_path_cover_both_heads() {
    let Fixture(ref store) = Fixture::new();
    seed(store);
    assert!(!store.publish_module(update(KEY, 2, NEW)).unwrap());
    for g in 3..15 {
        let bytes = [g as u8];
        assert!(store.publish_draft(draft(g, &bytes)).unwrap());
        assert!(!store.publish_draft(draft(g - 1, PARTIAL)).unwrap());
        assert!(!store.publish_module(update(KEY, g - 1, NEW)).unwrap());
        assert_version(store, KEY, OLD);
        check_prefixes(store, &[(false, OLD), (true, &bytes)]);
        assert_eq!(count(store, HEADS), 1);
        assert_eq!(count(store, DRAFTS), 1);
        assert_eq!(count(store, INDICES), 2);
        assert_eq!(count(store, BLOCKS), 3);
        assert_eq!(count(store, REFS), 3);
        let key = ContentHash::sha256(b"common");
        assert_eq!(
            store.get(REFS, &key).unwrap().unwrap(),
            [key.0, KEY.0].concat()
        );
    }
    assert!(store
        .publish_module_with_prefix(update(KEY, 15, NEW), NEW)
        .unwrap());
    assert!(!store.publish_draft(draft(14, PARTIAL)).unwrap());
    check_prefixes(store, &[(false, NEW)]);
    assert_eq!(count(store, DRAFTS), 0);
    assert_eq!(count(store, INDICES), 1);
    assert_eq!(count(store, BLOCKS), 2);
    assert_eq!(count(store, REFS), 2);
}

#[test]
fn rebuilding_missing_owners_finds_drafts_and_reuses_unchanged_chunks() {
    let Fixture(ref store) = Fixture::new();
    let mut data = vec![0; TARGET + 8];
    store.publish_draft(draft(1, &data)).unwrap();
    let first = ContentHash::sha256(&data[..TARGET]);
    fs::remove_file(store.object_path(REFS, &first)).unwrap();
    data[TARGET] = 42;
    store.publish_module(update(OTHER, 2, &data)).unwrap();
    assert_eq!(count(store, BLOCKS), 4);
    store.publish_module(update(OTHER, 3, NEW)).unwrap();
    data[TARGET] = 0;
    check_prefixes(store, &[(true, &data)]);
    store.publish_module(update(KEY, 4, NEW)).unwrap();
    for ns in [BLOCKS, REFS] {
        assert!(!store.object_path(ns, &first).exists());
        assert_eq!(count(store, ns), 2);
    }
}

#[test]
fn damaged_candidates_are_skipped_and_never_suppress_the_other_version() {
    let Fixture(ref store) = Fixture::new();
    seed(store);
    let path = |kind| {
        let head = store.head_locked(&KEY, kind).unwrap().unwrap();
        store.object_path(INDICES, &head.index_key().unwrap())
    };
    let success = path(Kind::Complete);
    let draft_index = path(Kind::Draft);
    let original = fs::read(&draft_index).unwrap();
    fs::copy(&success, &draft_index).unwrap();
    check_prefixes(store, &[(false, OLD)]);
    fs::write(&draft_index, original).unwrap();
    fs::remove_file(&success).unwrap();
    check_prefixes(store, &[(true, PARTIAL)]);
    fs::create_dir(&success).unwrap();
    assert!(matches!(store.read_prefixes(&KEY), Err(StoreError::Io(_))));
    // Neither full hits nor independent replay should even open the index.
    assert_version(store, KEY, OLD);
    fs::remove_dir(success).unwrap();
    let key = ContentHash::sha256(PARTIAL);
    store.put(BLOCKS, &key, b"bad").unwrap();
    let candidates = store.read_prefixes(&KEY).unwrap();
    assert_eq!(candidates.len(), 1);
    assert!(candidates[0]
        .read_certificate(store, 1, 6)
        .unwrap()
        .is_none());
    let mut req = draft(3, PARTIAL);
    req.fresh = true;
    store.publish_draft(req).unwrap();
    check_prefixes(store, &[(true, PARTIAL)]);
    fs::write(store.object_path(DRAFTS, &KEY), b"truncated").unwrap();
    check_prefixes(store, &[]);
    assert_version(store, KEY, OLD);
}

#[test]
fn failed_staging_leaves_both_candidates_untouched() {
    let Fixture(ref store) = Fixture::new();
    seed(store);
    for ns in [INDICES, META, DRAFTS, BLOCKS, REFS] {
        crate::publication::simulate_disk_full(ns);
        assert!(matches!(
            store.publish_draft(draft(3, NEW)),
            Err(StoreError::Io(_))
        ));
        check_prefixes(store, &[(false, OLD), (true, PARTIAL)]);
        assert_eq!(count(store, INDICES), 2);
        assert_eq!(count(store, BLOCKS), 3);
        assert_eq!(fs::read_dir(store.root.join("tmp")).unwrap().count(), 0);
    }
}

#[test]
fn crash_during_draft_update_or_promotion_recovers_the_whole_snapshot() {
    for action in ["draft", "promote"] {
        for phase in ["staged", "chunk", "before", "after", "reclaim"] {
            let Fixture(ref store) = Fixture::new();
            seed(store);
            let mut child = spawn(store, &format!("{action}-{phase}"));
            assert_eq!(child.wait().unwrap().code(), Some(73));
            let expected: &[(bool, &[u8])] = match (action, phase) {
                ("promote", "after" | "reclaim") => &[(false, NEW)],
                ("draft", "after" | "reclaim") => &[(false, OLD), (true, NEW)],
                _ => &[(false, OLD), (true, PARTIAL)],
            };
            let reader = ContentAddressedStore::open(store.root()).unwrap();
            check_prefixes(&reader, expected);
            reader.begin_verification().unwrap();
            check_prefixes(&reader, expected);
            assert_version(&reader, KEY, expected[0].1);
            assert_eq!(count(store, INDICES), expected.len());
            assert_eq!(count(store, DRAFTS), expected.len() - 1);
            assert_eq!(count(store, BLOCKS), expected.len() + 1);
            assert_eq!(count(store, REFS), expected.len() + 1);
            assert_eq!(fs::read_dir(store.root.join("tmp")).unwrap().count(), 0);
        }
    }
}

#[test]
fn a_legacy_head_and_journal_have_no_implicit_prefix() {
    let Fixture(ref store) = Fixture::new();
    store.publish_module(update(KEY, 1, OLD)).unwrap();
    let mut journal = KEY.0.to_vec();
    journal.extend_from_slice(&1u64.to_be_bytes());
    journal.extend_from_slice(&0u32.to_be_bytes());
    let pending = ContentHash([2; 32]);
    store.put(META, &pending, &journal).unwrap();
    store.begin_verification().unwrap();
    assert!(store.get(META, &pending).unwrap().is_none());
    assert_version(store, KEY, OLD);
    check_prefixes(store, &[]);
    store.publish_draft(draft(2, PARTIAL)).unwrap();
    check_prefixes(store, &[(true, PARTIAL)]);
}

#[test]
fn large_index_crosses_the_single_object_limit_and_retires_all_parts() {
    let Fixture(ref store) = Fixture::new();
    let mut index = vec![7; (16 << 20) + 1];
    index[8 << 20] = 8;
    index[16 << 20] = 9;
    store
        .publish_module_with_prefix(update(KEY, 1, OLD), &index)
        .unwrap();
    assert_eq!(count(store, INDICES), 3);
    assert_eq!(store.read_prefixes(&KEY).unwrap()[0].index, index);
    store.publish_module(update(KEY, 2, NEW)).unwrap();
    assert_eq!(count(store, INDICES), 0);
}

#[test]
fn selected_prefix_skips_later_blocks_and_validates_the_entire_boundary_block() {
    let Fixture(ref store) = Fixture::new();
    let mut search = format::SOLVER.to_vec();
    for id in 1..=3 {
        let len = TARGET / 2;
        search.extend_from_slice(&(len as u32).to_be_bytes());
        search.resize(search.len() + len, id);
    }
    let mut request = update(KEY, 1, OLD);
    request.search = &search;
    store.publish_module_with_prefix(request, OLD).unwrap();
    store.publish_draft(draft(2, PARTIAL)).unwrap();
    let head = store.head_locked(&KEY, Kind::Complete).unwrap().unwrap();
    assert_eq!(head.search.len(), 3);
    // Neither the unselected draft nor the suffix may even be opened.
    for key in [ContentHash::sha256(PARTIAL), head.search[2].parts[0]] {
        let path = store.object_path(BLOCKS, &key);
        fs::remove_file(&path).unwrap();
        fs::create_dir(path).unwrap();
    }
    let choices = store.read_prefixes(&KEY).unwrap();
    assert_eq!(choices.len(), 2);
    let selected = &choices[0];
    let limit = head.search[0].len as u32 + 3;
    let proof = selected.read_certificate(store, limit, 2).unwrap().unwrap();
    assert_eq!(proof.search, search[..limit as usize]);
    assert_eq!(proof.generated, b"co");
    assert!(selected
        .read_certificate(store, u32::MAX, 0)
        .unwrap()
        .is_none());
    assert!(selected
        .read_certificate(store, limit, 7)
        .unwrap()
        .is_none());
    assert!(matches!(
        choices[1].read_certificate(store, 1, 0),
        Err(StoreError::Io(_))
    ));
    let path = store.object_path(BLOCKS, &head.search[1].parts[0]);
    let mut raw = fs::read(&path).unwrap();
    *raw.last_mut().unwrap() ^= 1;
    fs::write(path, raw).unwrap();
    assert!(selected
        .read_certificate(store, limit, 0)
        .unwrap()
        .is_none());
    assert!(selected
        .read_certificate(store, limit - 3, 0)
        .unwrap()
        .is_some());
}

#[test]
fn cached_manifest_survives_replacement_only_while_its_required_blocks_exist() {
    let Fixture(ref store) = Fixture::new();
    let mut search = vec![3; TARGET + 8];
    store.publish_draft(draft(1, &search)).unwrap();
    let candidate = store.read_prefixes(&KEY).unwrap().pop().unwrap();
    search[TARGET] = 4;
    let mut next = update(KEY, 2, NEW);
    next.search = &search;
    store.publish_module_with_prefix(next, NEW).unwrap();
    assert_eq!(count(store, DRAFTS), 0);
    let proof = candidate
        .read_certificate(store, TARGET as u32, 6)
        .unwrap()
        .unwrap();
    assert_eq!(proof.search, search[..TARGET]);
    // The new tail exists and has the right length, but it is not the
    // tail committed by the selected draft.
    assert!(candidate
        .read_certificate(store, TARGET as u32 + 1, 6)
        .unwrap()
        .is_none());
    store.publish_module(update(KEY, 3, NEW)).unwrap();
    assert!(candidate.read_certificate(store, 1, 0).unwrap().is_none());
    let empty = candidate.read_certificate(store, 0, 0).unwrap().unwrap();
    assert!(empty.search.is_empty() && empty.generated.is_empty());
}

#[test]
fn published_bytes_exclude_hits_and_count_repairs_and_forced_rewrites() {
    let Fixture(ref store) = Fixture::new();
    let publish = |generation, fresh| {
        let mut req = update(KEY, generation, OLD);
        req.fresh = fresh;
        let before = published_block_bytes();
        store.publish_module_with_prefix(req, OLD).unwrap();
        published_block_bytes() - before
    };
    assert_eq!(publish(1, false), 9);
    assert_eq!(publish(2, false), 0);
    let path = store.object_path(BLOCKS, &ContentHash::sha256(OLD));
    for (generation, byte) in [(3, 12), (4, STORE_HEADER_LEN)] {
        let mut raw = fs::read(&path).unwrap();
        raw[byte] ^= 1;
        fs::write(&path, raw).unwrap();
        assert_eq!(publish(generation, false), 3);
        assert_version(store, KEY, OLD);
    }
    assert_eq!(publish(5, true), 9);
}
