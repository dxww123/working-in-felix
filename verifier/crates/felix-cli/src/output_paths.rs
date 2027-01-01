use super::*;

/// Strip trailing platform path separators without lossy UTF-8 conversion (`R16-G5-P2-2`,
/// `R17-G5-P2`, `R17-G5-P3`). Preserves literal `\` on Unix, preserves non-UTF-8 `OsStr`
/// bytes losslessly, and never rewrites Windows drive-relative `C:` into `C:\`.
pub(super) fn strip_trailing_separators(path: &std::path::Path) -> PathBuf {
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        let bytes = path.as_os_str().as_bytes();
        let mut end = bytes.len();
        while end > 0 && bytes[end - 1] == b'/' {
            end -= 1;
        }
        if end == 0 {
            return path.to_path_buf();
        }
        PathBuf::from(std::ffi::OsStr::from_bytes(&bytes[..end]))
    }
    #[cfg(windows)]
    {
        use std::os::windows::ffi::{OsStrExt, OsStringExt};
        let units: Vec<u16> = path.as_os_str().encode_wide().collect();
        let mut end = units.len();
        while end > 0 && (units[end - 1] == b'/' as u16 || units[end - 1] == b'\\' as u16) {
            end -= 1;
        }
        if end == 0 {
            return path.to_path_buf();
        }
        // Only preserve `X:\` if the original path actually had a separator after `X:`.
        if end == 2 && units[1] == b':' as u16 && end < units.len() {
            let mut root = units[..2].to_vec();
            root.push(b'\\' as u16);
            return PathBuf::from(OsString::from_wide(&root));
        }
        PathBuf::from(OsString::from_wide(&units[..end]))
    }
    #[cfg(not(any(unix, windows)))]
    {
        path.to_path_buf()
    }
}

/// True iff the raw path ends with a `.` or `..` segment (including Windows drive-relative
/// `C:.` / `C:..` and trailing platform separators), which would cause `symlink_metadata` to
/// dereference a symlink target (`R16-G5-P2-2`, `R17-G5-P2`, `R17-G5-P3`).
pub(super) fn ends_with_dot_segment(path: &std::path::Path) -> bool {
    let trimmed = strip_trailing_separators(path);
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        let bytes = trimmed.as_os_str().as_bytes();
        let last = bytes.rsplit(|&b| b == b'/').next().unwrap_or(b"");
        last == b"." || last == b".."
    }
    #[cfg(windows)]
    {
        use std::os::windows::ffi::OsStrExt;
        let units: Vec<u16> = trimmed.as_os_str().encode_wide().collect();
        let last = units
            .rsplit(|&u| u == b'/' as u16 || u == b'\\' as u16)
            .next()
            .unwrap_or(&[]);
        // Handle drive-relative `C:.` / `C:..` where the segment starts with `X:`.
        let seg = if last.len() >= 2 && last[1] == b':' as u16 {
            &last[2..]
        } else {
            last
        };
        seg == [b'.' as u16] || seg == [b'.' as u16, b'.' as u16]
    }
    #[cfg(not(any(unix, windows)))]
    {
        matches!(
            trimmed.components().last(),
            Some(std::path::Component::CurDir | std::path::Component::ParentDir)
        )
    }
}

/// Resolve path identity incrementally left-to-right, resolving symlinks on every
/// existing component BEFORE applying `..` (matching `Felix/OutputPlan.hs:286-300`,
/// `R16-G5-P2-1`), so `<other>/<symlink_to_store_subdir>/../<new_dir>` cannot evade
/// `--dump` / `--store` overlap detection.
pub(super) fn normalize_dir_for_overlap(path: &std::path::Path) -> Result<PathBuf, String> {
    let abs = if path.is_absolute() {
        path.to_path_buf()
    } else {
        std::env::current_dir()
            .map_err(|e| format!("unable to determine current directory: {e}"))?
            .join(path)
    };
    let mut resolved = PathBuf::new();
    let mut missing_depth: usize = 0;
    for comp in abs.components() {
        match comp {
            std::path::Component::Prefix(p) => {
                resolved.push(p.as_os_str());
            }
            std::path::Component::RootDir => {
                resolved.push(comp.as_os_str());
            }
            std::path::Component::CurDir => {}
            std::path::Component::ParentDir => {
                if missing_depth > 0 {
                    resolved.pop();
                    missing_depth -= 1;
                } else {
                    if let Ok(canon) = std::fs::canonicalize(&resolved) {
                        resolved = canon;
                    }
                    resolved.pop();
                }
            }
            std::path::Component::Normal(seg) => {
                resolved.push(seg);
                if missing_depth > 0 {
                    missing_depth += 1;
                } else {
                    match std::fs::symlink_metadata(&resolved) {
                        Ok(meta) => {
                            if meta.file_type().is_symlink() {
                                if let Ok(canon) = std::fs::canonicalize(&resolved) {
                                    resolved = canon;
                                }
                            }
                        }
                        Err(_) => {
                            missing_depth = 1;
                        }
                    }
                }
            }
        }
    }
    let mut existing = resolved.as_path();
    let mut tail: Vec<OsString> = Vec::new();
    while std::fs::symlink_metadata(existing).is_err() {
        let Some(name) = existing.file_name() else {
            break;
        };
        tail.push(name.to_os_string());
        let Some(parent) = existing.parent() else {
            break;
        };
        existing = parent;
    }
    let mut base = std::fs::canonicalize(existing).unwrap_or_else(|_| existing.to_path_buf());
    for name in tail.into_iter().rev() {
        base.push(name);
    }
    #[cfg(windows)]
    {
        let s = base.to_string_lossy().to_lowercase();
        let stripped = s.strip_prefix(r"\\?\").unwrap_or(&s).to_string();
        Ok(PathBuf::from(stripped))
    }
    #[cfg(not(windows))]
    {
        Ok(base)
    }
}

pub(super) fn is_link(metadata: &std::fs::Metadata) -> bool {
    #[cfg(windows)]
    {
        use std::os::windows::fs::MetadataExt;
        // Reject all reparse points, including directory junctions.
        metadata.file_attributes() & 0x400 != 0
    }
    #[cfg(not(windows))]
    metadata.file_type().is_symlink()
}

/// A directory destination must name an ordinary directory outside the active store.
pub(super) fn validate_output_dir(
    flag: &str,
    path: &std::path::Path,
    store: Option<&std::path::Path>,
) -> Result<PathBuf, String> {
    use std::path::Component;
    let clean = strip_trailing_separators(path);
    if ends_with_dot_segment(path)
        || !matches!(clean.components().next_back(), Some(Component::Normal(_)))
    {
        return Err(format!("{flag} directory path must name a concrete directory (not a root, drive prefix, or dot segment): {}", clean_path_string(path)));
    }
    validate_directory_components(flag, &clean)?;
    if let Some(store) = store {
        ensure_disjoint(flag, &clean, "--store", store)?;
    }
    Ok(clean)
}

/// Check components in order before resolving any parent segments. A file
/// may live directly in the working directory or at a filesystem root.
pub(super) fn validate_directory_components(
    flag: &str,
    path: &std::path::Path,
) -> Result<(), String> {
    use std::path::Component;
    let mut prefix = PathBuf::new();
    let mut missing = false;
    for comp in path.components() {
        prefix.push(comp.as_os_str());
        match comp {
            Component::ParentDir if missing => {
                return Err(format!(
                    "{flag} path must not traverse '..' after a nonexistent component: {}",
                    clean_path_string(path)
                ));
            }
            Component::Normal(_) if !missing => match std::fs::symlink_metadata(&prefix) {
                Ok(meta) if is_link(&meta) => {
                    return Err(format!(
                        "{flag} path must not traverse or target a symlink: {}",
                        clean_path_string(&prefix)
                    ))
                }
                Ok(meta) if !meta.is_dir() => {
                    return Err(format!(
                        "{flag} path exists and is not a directory: {}",
                        clean_path_string(&prefix)
                    ))
                }
                Ok(_) => {}
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => missing = true,
                Err(e) => {
                    return Err(format!(
                        "cannot inspect {flag} path component {}: {e}",
                        clean_path_string(&prefix)
                    ))
                }
            },
            _ => {}
        }
    }
    Ok(())
}

pub(super) fn ensure_disjoint(
    flag: &str,
    path: &std::path::Path,
    other_flag: &str,
    other: &std::path::Path,
) -> Result<(), String> {
    let a = normalize_dir_for_overlap(path)?;
    let b = normalize_dir_for_overlap(other)?;
    if a.starts_with(&b) || b.starts_with(&a) {
        return Err(format!(
            "{flag} directory ({}) must not overlap with {other_flag} directory ({})",
            clean_path_string(path),
            clean_path_string(other)
        ));
    }
    Ok(())
}

pub(super) fn validate_dump_dir(
    dump_dir: &std::path::Path,
    store_dir: Option<&std::path::Path>,
) -> Result<PathBuf, String> {
    let clean = validate_output_dir("--dump", dump_dir, store_dir)?;
    match std::fs::read_dir(&clean) {
        Ok(mut entries) => {
            if entries
                .next()
                .transpose()
                .map_err(|e| {
                    format!(
                        "cannot read --dump directory {}: {e}",
                        clean_path_string(&clean)
                    )
                })?
                .is_some()
            {
                return Err(format!(
                    "--dump directory must be empty: {}",
                    clean_path_string(&clean)
                ));
            }
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => {
            return Err(format!(
                "cannot inspect --dump directory {}: {e}",
                clean_path_string(&clean)
            ))
        }
    }
    Ok(clean)
}
