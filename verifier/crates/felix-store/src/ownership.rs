//! Validate the store root and ownership marker, admit old directory
//! layouts, and restrict cleanup to managed objects and temporary files.
use super::*;

fn is_lowercase_hex(s: &str, expected_len: usize) -> bool {
    s.len() == expected_len
        && s.bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

fn is_ascii_digits_nonempty(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit())
}

/// Match Felix's exact temporary-file naming grammar in `<store>/tmp/`:
/// - `felix-store-marker.<pid>.<seq>.tmp`
/// - `atp_index.<pid>.<seq>.tmp`
/// - `<ns>.<64hex>.<pid>.<seq>.tmp`
pub(super) fn is_felix_tmp_filename(name: &str) -> bool {
    let Some(stem) = name.strip_suffix(".tmp") else {
        return false;
    };
    let mut parts = stem.split('.');
    let (Some(p1), Some(p2), Some(p3)) = (parts.next(), parts.next(), parts.next()) else {
        return false;
    };
    match (parts.next(), parts.next()) {
        (None, _) => {
            matches!(p1, "felix-store-marker" | "atp_index")
                && is_ascii_digits_nonempty(p2)
                && is_ascii_digits_nonempty(p3)
        }
        (Some(p4), None) => {
            ContentAddressedStore::validate_namespace(p1).is_ok()
                && is_lowercase_hex(p2, 64)
                && is_ascii_digits_nonempty(p3)
                && is_ascii_digits_nonempty(p4)
        }
        _ => false,
    }
}

fn file_starts_with_magic(
    path: &Path,
    magic: &[u8],
    tolerate_not_found: bool,
) -> Result<bool, StoreError> {
    let mut file = match File::open(path) {
        Ok(f) => f,
        Err(e) if tolerate_not_found && e.kind() == std::io::ErrorKind::NotFound => {
            return Ok(true);
        }
        Err(e) => return Err(StoreError::Io(e.to_string())),
    };
    let mut buf = vec![0u8; magic.len()];
    match file.read_exact(&mut buf) {
        Ok(()) => Ok(buf == magic),
        Err(e) if e.kind() == std::io::ErrorKind::UnexpectedEof => Ok(false),
        Err(e) => Err(StoreError::Io(e.to_string())),
    }
}

fn is_felix_object_filename(path: &Path, expected_shard: &str) -> Result<bool, StoreError> {
    let meta = fs::symlink_metadata(path).map_err(|e| StoreError::Io(e.to_string()))?;
    if !meta.is_file() {
        return Ok(false);
    }
    let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
        return Ok(false);
    };
    let Some(stem) = name.strip_suffix(".bin") else {
        return Ok(false);
    };
    Ok(is_lowercase_hex(stem, 64) && stem.starts_with(expected_shard))
}

fn is_felix_object_file(
    entry: &fs::DirEntry,
    expected_shard: &str,
    tolerate_races: bool,
) -> Result<bool, StoreError> {
    let ftype = match entry.file_type() {
        Ok(t) => t,
        Err(e) if tolerate_races && e.kind() == std::io::ErrorKind::NotFound => return Ok(true),
        Err(e) => return Err(StoreError::Io(e.to_string())),
    };
    if !ftype.is_file() {
        return Ok(false);
    }
    let fname = entry.file_name();
    let Some(name) = fname.to_str() else {
        return Ok(false);
    };
    let Some(stem) = name.strip_suffix(".bin") else {
        return Ok(false);
    };
    if !is_lowercase_hex(stem, 64) || !stem.starts_with(expected_shard) {
        return Ok(false);
    }
    file_starts_with_magic(&entry.path(), &STORE_MAGIC, tolerate_races)
}

fn is_valid_legacy_objects_dir(objects: &Path, tolerate_races: bool) -> Result<bool, StoreError> {
    let meta = match fs::symlink_metadata(objects) {
        Ok(m) => m,
        Err(e) if tolerate_races && e.kind() == std::io::ErrorKind::NotFound => return Ok(true),
        Err(e) => return Err(StoreError::Io(e.to_string())),
    };
    if !meta.is_dir() {
        return Ok(false);
    }
    let ns_entries = match fs::read_dir(objects) {
        Ok(rd) => rd,
        Err(e) if tolerate_races && e.kind() == std::io::ErrorKind::NotFound => return Ok(true),
        Err(e) => return Err(StoreError::Io(e.to_string())),
    };
    for ns_entry in ns_entries {
        let ns_entry = match ns_entry {
            Ok(e) => e,
            Err(e) if tolerate_races && e.kind() == std::io::ErrorKind::NotFound => continue,
            Err(e) => return Err(StoreError::Io(e.to_string())),
        };
        let ns_ftype = match ns_entry.file_type() {
            Ok(t) => t,
            Err(e) if tolerate_races && e.kind() == std::io::ErrorKind::NotFound => continue,
            Err(e) => return Err(StoreError::Io(e.to_string())),
        };
        if !ns_ftype.is_dir() {
            return Ok(false);
        }
        let Some(ns_name) = ns_entry.file_name().to_str().map(str::to_owned) else {
            return Ok(false);
        };
        if ContentAddressedStore::validate_namespace(&ns_name).is_err() {
            return Ok(false);
        }
        let is_known_ns = matches!(
            ns_name.as_str(),
            LEGACY_ATP_NAMESPACE
                | LEGACY_GRAPH_STAMP_NAMESPACE
                | VERIFIED_EXPORT_NAMESPACE
                | crate::module_cache::MODULE_ARTIFACT_NAMESPACE
                | "proofs"
                | "proof_parts"
                | proof_cache::HEADS
                | proof_cache::DRAFTS
                | proof_cache::INDICES
                | proof_cache::BLOCKS
                | proof_cache::REFS
                | proof_cache::META
        );
        let mut saw_felix_object = false;
        let ns_path = ns_entry.path();
        let shard_entries = match fs::read_dir(&ns_path) {
            Ok(rd) => rd,
            Err(e) if tolerate_races && e.kind() == std::io::ErrorKind::NotFound => continue,
            Err(e) => return Err(StoreError::Io(e.to_string())),
        };
        for shard_entry in shard_entries {
            let shard_entry = match shard_entry {
                Ok(e) => e,
                Err(e) if tolerate_races && e.kind() == std::io::ErrorKind::NotFound => continue,
                Err(e) => return Err(StoreError::Io(e.to_string())),
            };
            let shard_ftype = match shard_entry.file_type() {
                Ok(t) => t,
                Err(e) if tolerate_races && e.kind() == std::io::ErrorKind::NotFound => continue,
                Err(e) => return Err(StoreError::Io(e.to_string())),
            };
            let Some(shard_name) = shard_entry.file_name().to_str().map(str::to_owned) else {
                return Ok(false);
            };
            if !shard_ftype.is_dir() || !is_lowercase_hex(&shard_name, 2) {
                return Ok(false);
            }
            let shard_path = shard_entry.path();
            let obj_entries = match fs::read_dir(&shard_path) {
                Ok(rd) => rd,
                Err(e) if tolerate_races && e.kind() == std::io::ErrorKind::NotFound => continue,
                Err(e) => return Err(StoreError::Io(e.to_string())),
            };
            for obj_entry in obj_entries {
                let obj_entry = match obj_entry {
                    Ok(e) => e,
                    Err(e) if tolerate_races && e.kind() == std::io::ErrorKind::NotFound => {
                        continue
                    }
                    Err(e) => return Err(StoreError::Io(e.to_string())),
                };
                if !is_felix_object_file(&obj_entry, &shard_name, tolerate_races)? {
                    return Ok(false);
                }
                saw_felix_object = true;
            }
        }
        if !is_known_ns && !saw_felix_object {
            return Ok(false);
        }
    }
    Ok(true)
}

fn is_valid_legacy_tmp_dir(tmp: &Path) -> Result<bool, StoreError> {
    let meta = match fs::symlink_metadata(tmp) {
        Ok(m) => m,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(true),
        Err(e) => return Err(StoreError::Io(e.to_string())),
    };
    if !meta.is_dir() {
        return Ok(false);
    }
    let entries = match fs::read_dir(tmp) {
        Ok(rd) => rd,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(true),
        Err(e) => return Err(StoreError::Io(e.to_string())),
    };
    for entry in entries {
        let entry = match entry {
            Ok(e) => e,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
            Err(e) => return Err(StoreError::Io(e.to_string())),
        };
        let is_tmp = entry
            .file_name()
            .to_str()
            .is_some_and(is_felix_tmp_filename);
        if !is_tmp {
            return Ok(false);
        }
        // Use `entry.file_type()` instead of `symlink_metadata(&path)` so a `.tmp`
        // file concurrently being unlinked on Windows NTFS (DELETE_PENDING) never
        // triggers a spurious `ERROR_ACCESS_DENIED (os error 5)`.
        let ftype = match entry.file_type() {
            Ok(t) => t,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
            Err(e) => return Err(StoreError::Io(e.to_string())),
        };
        if !ftype.is_file() {
            return Ok(false);
        }
    }
    Ok(true)
}

fn validate_unmarked_store_entries(root: &Path, tolerate_races: bool) -> Result<(), StoreError> {
    for entry in fs::read_dir(root).map_err(|e| StoreError::Io(e.to_string()))? {
        let entry = match entry {
            Ok(e) => e,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
            Err(e) => return Err(StoreError::Io(e.to_string())),
        };
        let path = entry.path();
        let Some(name) = entry.file_name().to_str().map(str::to_owned) else {
            return Err(StoreError::CorruptEnvelope(
                "refusing to open non-Felix directory as store".into(),
            ));
        };
        let ok = match name.as_str() {
            STORE_MARKER_FILE => {
                if verify_store_marker(root)? {
                    return Ok(());
                }
                false
            }
            STORE_LOCK_FILE => match fs::symlink_metadata(&path) {
                Ok(m) => m.is_file() && (m.len() == 0 || m.len() == 8 || m.len() == 16),
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => true,
                Err(e) => return Err(StoreError::Io(e.to_string())),
            },
            ATP_INDEX_FILE => match fs::symlink_metadata(&path) {
                Ok(m) => {
                    m.is_file()
                        && (m.len() == 0
                            || file_starts_with_magic(&path, &ATP_INDEX_MAGIC, tolerate_races)?)
                }
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => true,
                Err(e) => return Err(StoreError::Io(e.to_string())),
            },
            "objects" => is_valid_legacy_objects_dir(&path, tolerate_races)?,
            "tmp" => is_valid_legacy_tmp_dir(&path)?,
            _ => false,
        };
        if !ok {
            return Err(StoreError::CorruptEnvelope(format!(
                "refusing to open non-Felix directory as store (unexpected entry `{name}`)"
            )));
        }
    }
    Ok(())
}

pub(super) fn verify_store_marker(root: &Path) -> Result<bool, StoreError> {
    let marker_path = root.join(STORE_MARKER_FILE);
    match fs::symlink_metadata(&marker_path) {
        Ok(meta) => {
            if !meta.is_file() {
                return Err(StoreError::CorruptEnvelope(
                    "store ownership marker is not a regular file".into(),
                ));
            }
            if meta.len() != STORE_MARKER_CONTENT.len() as u64 {
                return Err(StoreError::CorruptEnvelope(
                    "directory is not a Felix store (invalid ownership marker)".into(),
                ));
            }
            let file = File::open(&marker_path).map_err(|e| StoreError::Io(e.to_string()))?;
            let mut bytes = Vec::with_capacity(STORE_MARKER_CONTENT.len() + 1);
            file.take(STORE_MARKER_CONTENT.len() as u64 + 1)
                .read_to_end(&mut bytes)
                .map_err(|e| StoreError::Io(e.to_string()))?;
            if bytes != STORE_MARKER_CONTENT {
                return Err(StoreError::CorruptEnvelope(
                    "directory is not a Felix store (invalid ownership marker)".into(),
                ));
            }
            Ok(true)
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(false),
        Err(e) => Err(StoreError::Io(e.to_string())),
    }
}

pub(super) fn ensure_real_dir_entry(
    path: &Path,
    label: &str,
    create_if_missing: bool,
) -> Result<(), StoreError> {
    match fs::symlink_metadata(path) {
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                return Err(StoreError::CorruptEnvelope(format!(
                    "{label} cannot be a symbolic link"
                )));
            }
            if !meta.is_dir() {
                return Err(StoreError::CorruptEnvelope(format!(
                    "{label} exists and is not a directory"
                )));
            }
            Ok(())
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound && create_if_missing => {
            match fs::create_dir(path) {
                Ok(()) => Ok(()),
                Err(ce) if ce.kind() == std::io::ErrorKind::AlreadyExists => {
                    let meta =
                        fs::symlink_metadata(path).map_err(|e| StoreError::Io(e.to_string()))?;
                    if meta.file_type().is_symlink() || !meta.is_dir() {
                        return Err(StoreError::CorruptEnvelope(format!(
                            "{label} is not a real directory"
                        )));
                    }
                    Ok(())
                }
                Err(ce) => Err(StoreError::Io(ce.to_string())),
            }
        }
        Err(e) => Err(StoreError::Io(e.to_string())),
    }
}

pub(super) fn verify_store_root_real(root: &Path) -> Result<(), StoreError> {
    let meta = fs::symlink_metadata(root).map_err(|e| StoreError::Io(e.to_string()))?;
    if meta.file_type().is_symlink() {
        return Err(StoreError::CorruptEnvelope(
            "store path cannot be a symbolic link".into(),
        ));
    }
    if !meta.is_dir() {
        return Err(StoreError::CorruptEnvelope(
            "store path exists and is not a directory".into(),
        ));
    }
    if !verify_store_marker(root)? {
        return Err(StoreError::CorruptEnvelope(
            "store ownership marker is missing or invalid".into(),
        ));
    }
    Ok(())
}

/// Normalize and validate a caller-supplied store root path before touching
/// the filesystem or storing `self.root`:
/// - Reject empty paths, filesystem/volume roots (`/` or `C:\`), bare `.`,
///   and paths ending in `.` or `..` (which would hide symlinks from
///   `symlink_metadata` or resolve onto parent/volume roots).
/// - Strip trailing separators so `symlink/` is checked as `symlink` by
///   `symlink_metadata` rather than silently dereferenced.
/// - Verify via nearest existing ancestor canonicalization that the resolved
///   target is never a filesystem or volume root.
pub(super) fn normalize_and_validate_store_root(root: &Path) -> Result<PathBuf, StoreError> {
    use std::path::Component;
    if root.as_os_str().is_empty() {
        return Err(StoreError::CorruptEnvelope(
            "store path cannot be empty".into(),
        ));
    }
    // Check raw trailing `.` segments BEFORE `Path::components()` normalizes them
    // away (Rust's `Path::components()` silently drops non-leading `.` segments!).
    let raw_bytes = root.as_os_str().as_encoded_bytes();
    let trimmed_bytes = raw_bytes
        .iter()
        .rposition(|&b| b != b'/' && b != b'\\')
        .map(|i| &raw_bytes[..=i])
        .unwrap_or(&[]);
    if trimmed_bytes == b"." || trimmed_bytes.ends_with(b"/.") || trimmed_bytes.ends_with(b"\\.") {
        return Err(StoreError::CorruptEnvelope(
            "store path cannot be '.' or end in '.'".into(),
        ));
    }
    let comps: Vec<Component<'_>> = root.components().collect();
    if comps.is_empty() || !matches!(comps.last(), Some(Component::Normal(_))) {
        return Err(StoreError::CorruptEnvelope(
            "store path cannot be a filesystem root or end in '.' or '..'".into(),
        ));
    }
    // Rebuilding from `components()` strips trailing separators cleanly.
    let clean: PathBuf = comps.into_iter().collect();
    if clean.file_name().is_none() || clean.parent().is_none() {
        return Err(StoreError::CorruptEnvelope(
            "store path cannot be a filesystem or volume root".into(),
        ));
    }
    // Verify the target itself is not a symlink BEFORE resolving any ancestor.
    match fs::symlink_metadata(&clean) {
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                return Err(StoreError::CorruptEnvelope(
                    "store path cannot be a symbolic link".into(),
                ));
            }
            if !meta.is_dir() {
                return Err(StoreError::CorruptEnvelope(
                    "store path exists and is not a directory".into(),
                ));
            }
            let canon = fs::canonicalize(&clean).map_err(|e| StoreError::Io(e.to_string()))?;
            if canon.parent().is_none() || canon.file_name().is_none() {
                return Err(StoreError::CorruptEnvelope(
                    "store path cannot be a filesystem or volume root".into(),
                ));
            }
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            // Walk up to the nearest existing ancestor and verify appending
            // the missing normal tail cannot land on a filesystem/volume root.
            let mut probe = clean.as_path();
            let mut tail = Vec::new();
            while !probe.exists() {
                let Some(name) = probe.file_name() else {
                    break;
                };
                tail.push(name.to_os_string());
                match probe.parent() {
                    Some(p) if !p.as_os_str().is_empty() => probe = p,
                    _ => {
                        probe = Path::new(".");
                        break;
                    }
                }
            }
            if probe.exists() {
                let mut resolved =
                    fs::canonicalize(probe).map_err(|e| StoreError::Io(e.to_string()))?;
                for seg in tail.into_iter().rev() {
                    resolved.push(seg);
                }
                if resolved.parent().is_none() || resolved.file_name().is_none() {
                    return Err(StoreError::CorruptEnvelope(
                        "store path cannot be a filesystem or volume root".into(),
                    ));
                }
            }
        }
        Err(e) => return Err(StoreError::Io(e.to_string())),
    }
    Ok(clean)
}

pub(super) fn ensure_store_ownership(root: &Path) -> Result<(), StoreError> {
    if root.as_os_str().is_empty() {
        return Err(StoreError::CorruptEnvelope(
            "store path cannot be empty".into(),
        ));
    }
    if root.parent().is_none() || root.file_name().is_none() {
        return Err(StoreError::CorruptEnvelope(
            "store path cannot be a filesystem or volume root".into(),
        ));
    }
    let mut existed = match fs::symlink_metadata(root) {
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                return Err(StoreError::CorruptEnvelope(
                    "store path cannot be a symbolic link".into(),
                ));
            }
            if !meta.is_dir() {
                return Err(StoreError::CorruptEnvelope(
                    "store path exists and is not a directory".into(),
                ));
            }
            true
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => false,
        Err(e) => return Err(StoreError::Io(e.to_string())),
    };

    if !existed {
        if let Some(parent) = root.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).map_err(|e| StoreError::Io(e.to_string()))?;
            }
        }
        match fs::create_dir(root) {
            Ok(()) => {}
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                let meta = fs::symlink_metadata(root).map_err(|e| StoreError::Io(e.to_string()))?;
                if meta.file_type().is_symlink() {
                    return Err(StoreError::CorruptEnvelope(
                        "store path cannot be a symbolic link".into(),
                    ));
                }
                if !meta.is_dir() {
                    return Err(StoreError::CorruptEnvelope(
                        "store path exists and is not a directory".into(),
                    ));
                }
                existed = true;
            }
            Err(e) => return Err(StoreError::Io(e.to_string())),
        }
    }

    if existed {
        if verify_store_marker(root)? {
            return Ok(());
        }
        // Pre-validate BEFORE creating `store.lock` so we never write any file
        // into an unrelated user directory. If a concurrent opener adopts the
        // store and begins mutating/refreshing it while we scan unlocked, fall
        // back to `verify_store_marker` before failing.
        if let Err(err) = validate_unmarked_store_entries(root, true) {
            if verify_store_marker(root)? {
                return Ok(());
            }
            return Err(err);
        }
    }

    // Serialize ownership adoption and marker creation under `store.lock` so
    // concurrent `open()` calls on a fresh or legacy store never race.
    let lock = OpenOptions::new()
        .create(true)
        .truncate(false)
        .read(true)
        .write(true)
        .open(root.join(STORE_LOCK_FILE))
        .map_err(|e| StoreError::Io(e.to_string()))?;
    lock.lock().map_err(|e| StoreError::Io(e.to_string()))?;

    if verify_store_marker(root)? {
        return Ok(());
    }
    validate_unmarked_store_entries(root, false)?;

    // Atomically write `.felix-store` via a temp file inside `tmp/` so concurrent
    // openers scanning `root` never observe an unexpected root entry or partial marker.
    let tmp_dir = root.join("tmp");
    ensure_real_dir_entry(&tmp_dir, "store tmp directory", true)?;
    let marker_path = root.join(STORE_MARKER_FILE);
    let mut created: Option<(PathBuf, File)> = None;
    for _ in 0..64 {
        let seq = next_tmp_token();
        let tmp_marker = tmp_dir.join(format!(
            "felix-store-marker.{}.{}.tmp",
            std::process::id(),
            seq
        ));
        match OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&tmp_marker)
        {
            Ok(file) => {
                created = Some((tmp_marker, file));
                break;
            }
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(StoreError::Io(e.to_string())),
        }
    }
    let (tmp_marker, mut f) = created.ok_or_else(|| {
        StoreError::Io("unable to allocate unique temporary store marker file".into())
    })?;
    let write_res = f.write_all(STORE_MARKER_CONTENT).and_then(|_| f.sync_all());
    drop(f);
    if let Err(e) = write_res {
        let _ = fs::remove_file(&tmp_marker);
        return Err(StoreError::Io(e.to_string()));
    }
    match fs::hard_link(&tmp_marker, &marker_path) {
        Ok(()) => {
            let _ = fs::remove_file(&tmp_marker);
        }
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
            let _ = fs::remove_file(&tmp_marker);
            if !verify_store_marker(root)? {
                return Err(StoreError::CorruptEnvelope(
                    "store ownership marker disappeared during open".into(),
                ));
            }
        }
        Err(_) => {
            // Fallback for filesystems without hard links (e.g. FAT/certain mounts).
            if let Err(err) = fs::rename(&tmp_marker, &marker_path) {
                let _ = fs::remove_file(&tmp_marker);
                if !verify_store_marker(root)? {
                    return Err(StoreError::Io(err.to_string()));
                }
            }
        }
    }
    drop(lock);
    Ok(())
}

/// Remove only Felix-managed object files (`<valid_ns>/<2hex>/<64hex>.bin`,
/// including corrupted or truncated envelopes whose magic header was damaged)
/// and prune empty shard/namespace directories, leaving any unexpected foreign
/// files untouched. Called only after `.felix-store` ownership is verified
/// under the exclusive `store.lock`.
pub(super) fn clean_managed_objects(objects: &Path) -> Result<(), StoreError> {
    let meta = match fs::symlink_metadata(objects) {
        Ok(m) => m,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(()),
        Err(e) => return Err(StoreError::Io(e.to_string())),
    };
    if !meta.is_dir() {
        return Err(StoreError::CorruptEnvelope(
            "store objects path is not a directory".into(),
        ));
    }
    // Always unlink every manifest before deleting any referenced parts,
    // even if refresh stops midway (for example, a read-only manifest).
    let mut deferred = Vec::new();
    for ns_entry in fs::read_dir(objects).map_err(|e| StoreError::Io(e.to_string()))? {
        let ns_entry = ns_entry.map_err(|e| StoreError::Io(e.to_string()))?;
        let ns_path = ns_entry.path();
        let ns_meta = fs::symlink_metadata(&ns_path).map_err(|e| StoreError::Io(e.to_string()))?;
        let Some(ns_name) = ns_entry.file_name().to_str().map(str::to_owned) else {
            continue;
        };
        if !ns_meta.is_dir() || ContentAddressedStore::validate_namespace(&ns_name).is_err() {
            continue;
        }
        if matches!(
            ns_name.as_str(),
            "proof_parts" | proof_cache::BLOCKS | proof_cache::REFS | proof_cache::META
        ) {
            deferred.push(ns_path);
        } else {
            clean_namespace(&ns_path)?;
        }
    }
    for path in deferred {
        clean_namespace(&path)?;
    }
    Ok(())
}

fn clean_namespace(ns_path: &Path) -> Result<(), StoreError> {
    for shard_entry in fs::read_dir(ns_path).map_err(|e| StoreError::Io(e.to_string()))? {
        let shard_entry = shard_entry.map_err(|e| StoreError::Io(e.to_string()))?;
        let shard_path = shard_entry.path();
        let shard_meta =
            fs::symlink_metadata(&shard_path).map_err(|e| StoreError::Io(e.to_string()))?;
        let Some(shard_name) = shard_entry.file_name().to_str().map(str::to_owned) else {
            continue;
        };
        if !shard_meta.is_dir() || !is_lowercase_hex(&shard_name, 2) {
            continue;
        }
        for obj_entry in fs::read_dir(&shard_path).map_err(|e| StoreError::Io(e.to_string()))? {
            let obj_entry = obj_entry.map_err(|e| StoreError::Io(e.to_string()))?;
            let obj_path = obj_entry.path();
            if is_felix_object_filename(&obj_path, &shard_name)? {
                fs::remove_file(&obj_path).map_err(|e| StoreError::Io(e.to_string()))?;
            }
        }
        let _ = fs::remove_dir(&shard_path);
    }
    let _ = fs::remove_dir(ns_path);
    Ok(())
}

pub(super) fn clean_managed_tmp(tmp: &Path) -> Result<(), StoreError> {
    let meta = match fs::symlink_metadata(tmp) {
        Ok(m) => m,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(()),
        Err(e) => return Err(StoreError::Io(e.to_string())),
    };
    if !meta.is_dir() {
        return Ok(());
    }
    let entries = match fs::read_dir(tmp) {
        Ok(rd) => rd,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(()),
        Err(e) => return Err(StoreError::Io(e.to_string())),
    };
    for entry in entries {
        let entry = match entry {
            Ok(e) => e,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
            Err(e) => return Err(StoreError::Io(e.to_string())),
        };
        let is_tmp = entry
            .file_name()
            .to_str()
            .is_some_and(is_felix_tmp_filename);
        if !is_tmp {
            continue;
        }
        let ft = match entry.file_type() {
            Ok(ft) => ft,
            Err(e)
                if e.kind() == std::io::ErrorKind::NotFound
                    || e.kind() == std::io::ErrorKind::PermissionDenied =>
            {
                continue;
            }
            Err(e) => return Err(StoreError::Io(e.to_string())),
        };
        if ft.is_file() && !ft.is_symlink() {
            let _ = fs::remove_file(entry.path());
        }
    }
    Ok(())
}
