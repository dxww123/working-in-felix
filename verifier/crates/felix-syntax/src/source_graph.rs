//! Physical source graph resolution and topological import ordering
//! (`Felix.Source.Graph`).

use std::collections::{HashMap, HashSet};
use std::io::Read;
use std::path::{Component, Path, PathBuf};
use std::sync::{Arc, Mutex};

use crate::lexicon::Lexicon;
use crate::limits::{Budget, ResourceLimit};
use crate::location::SourceDescriptor;
use crate::scan::{scan_complete_verification_text, ScanError, VerificationScan};

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SourceGraphError {
    Io {
        path: PathBuf,
        message: String,
    },
    Scan {
        path: PathBuf,
        error: ScanError,
    },
    InvalidImport {
        path: PathBuf,
        import: String,
        message: String,
    },
    ImportCycle(Vec<PathBuf>),
    ResourceLimit(ResourceLimit),
}

impl From<ResourceLimit> for SourceGraphError {
    fn from(limit: ResourceLimit) -> Self {
        Self::ResourceLimit(limit)
    }
}

/// Limits apply to the entire import closure, including the root and implicit prelude.
/// Count import directives before deduplication to bound path resolution work as well.
#[derive(Clone, Copy, Debug)]
pub struct SourceGraphLimits {
    pub modules: usize,
    pub module_bytes: usize,
    pub total_bytes: usize,
    pub imports: usize,
    pub chunks: usize,
    pub tokens: usize,
}

impl Default for SourceGraphLimits {
    fn default() -> Self {
        Self {
            modules: 65_536,
            module_bytes: 2 << 20,
            total_bytes: 1 << 30,
            imports: 524_288,
            chunks: 1_000_000,
            tokens: 200_000_000,
        }
    }
}

type ModuleScan = (Vec<u8>, VerificationScan);

#[derive(Default)]
struct GraphCache {
    canonical: HashMap<PathBuf, PathBuf>,
    entry_present: HashMap<PathBuf, bool>,
    is_file: HashMap<PathBuf, bool>,
    scans: HashMap<PathBuf, ModuleScan>,
}

/// All workers within a pass debit the same counters.
/// Only the reservations are serialized. No I/O or scanning holds the lock.
struct GraphReader {
    module_limit: ResourceLimit,
    module_bytes: ResourceLimit,
    remaining: Mutex<GraphBudget>,
}

struct GraphBudget {
    modules: Budget,
    bytes: Budget,
    imports: Budget,
    chunks: Budget,
    tokens: Budget,
}

// Authorization resolves aliases first. All workers then read an ordinary
// file at that exact canonical path. The checkout and ancestors must remain
// controlled by the caller; metadata checks cannot pin a mutable directory.
struct SourceFile {
    file: std::fs::File,
    metadata: std::fs::Metadata,
}

impl SourceFile {
    fn open(canon: &Path) -> std::io::Result<Self> {
        let invalid = || std::io::Error::other("expected an unchanged regular source file");
        let before = std::fs::symlink_metadata(canon)?;
        if !before.is_file() {
            return Err(invalid());
        }
        let mut options = std::fs::File::options();
        options.read(true);
        #[cfg(windows)]
        {
            use std::os::windows::fs::OpenOptionsExt;
            // Open the final reparse point itself and only share for reading.
            options.custom_flags(0x0020_0000).share_mode(1);
        }
        let file = options.open(canon)?;
        let metadata = file.metadata()?;
        if !metadata.is_file()
            || before.len() != metadata.len()
            || before.modified().ok() != metadata.modified().ok()
            || canon.canonicalize()? != canon
        {
            return Err(invalid());
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            if (before.dev(), before.ino()) != (metadata.dev(), metadata.ino()) {
                return Err(invalid());
            }
        }
        #[cfg(windows)]
        {
            use std::os::windows::fs::MetadataExt;
            if (before.file_attributes() | metadata.file_attributes()) & 0x400 != 0 {
                return Err(invalid());
            }
        }
        Ok(Self { file, metadata })
    }

    fn read(self) -> std::io::Result<String> {
        let mut text = String::new();
        let mut reader = self.file.take(self.metadata.len());
        let read = reader.read_to_string(&mut text)?;
        let mut file = reader.into_inner();
        let after = file.metadata()?;
        if read as u64 != self.metadata.len()
            || file.read(&mut [0])? != 0
            || after.len() != self.metadata.len()
            || after.modified().ok() != self.metadata.modified().ok()
        {
            return Err(std::io::Error::other("source file changed during read"));
        }
        Ok(text)
    }
}

impl GraphReader {
    fn new(limits: SourceGraphLimits) -> Self {
        let module_limit = ResourceLimit::new("source graph modules", limits.modules);
        Self {
            module_limit,
            module_bytes: ResourceLimit::new("source module bytes", limits.module_bytes),
            remaining: Mutex::new(GraphBudget {
                modules: module_limit.budget(),
                bytes: ResourceLimit::new("source graph bytes", limits.total_bytes).budget(),
                imports: ResourceLimit::new("source graph imports", limits.imports).budget(),
                chunks: ResourceLimit::new("source graph chunks", limits.chunks).budget(),
                tokens: ResourceLimit::new("source graph tokens", limits.tokens).budget(),
            }),
        }
    }

    fn read_and_scan(&self, canon: &Path) -> Result<ModuleScan, SourceGraphError> {
        self.remaining.lock().unwrap().modules.consume(1)?;
        let io = |error: std::io::Error| SourceGraphError::Io {
            path: canon.to_path_buf(),
            message: error.to_string(),
        };
        let source = SourceFile::open(canon).map_err(io)?;
        let len = usize::try_from(source.metadata.len()).map_err(|_| self.module_bytes)?;
        self.module_bytes.check(len)?;
        self.remaining.lock().unwrap().bytes.consume(len)?;

        let text = source.read().map_err(io)?;
        let clean_label = strip_verbatim_prefix(canon).to_string_lossy().into_owned();
        let desc = SourceDescriptor::new(clean_label);
        let scan = scan_complete_verification_text(desc, &text).map_err(|error| {
            SourceGraphError::Scan {
                path: canon.to_path_buf(),
                error,
            }
        })?;
        // Bound retained results before caching them or constructing candidates.
        let tokens = scan.chunks.iter().map(Vec::len).sum();
        let mut remaining = self.remaining.lock().unwrap();
        remaining.imports.consume(scan.imports.len())?;
        remaining.chunks.consume(scan.chunks.len())?;
        remaining.tokens.consume(tokens)?;
        Ok((text.into_bytes(), scan))
    }
}

/// Strip Windows verbatim prefix (`\\?\` / case-insensitive `\\?\UNC\`) before
/// joining relative import segments so `./` and `../` normalize identically on
/// Windows and Unix. Operates on raw UTF-16 code units on Windows (`R13-G2-F9`)
/// so unpaired surrogates are never collapsed to `U+FFFD`.
fn strip_verbatim_prefix(path: &Path) -> PathBuf {
    #[cfg(windows)]
    {
        use std::os::windows::ffi::{OsStrExt, OsStringExt};
        let wide: Vec<u16> = path.as_os_str().encode_wide().collect();
        let eq_ascii_ci = |slice: &[u16], lit: &[u8]| -> bool {
            slice.len() == lit.len()
                && slice
                    .iter()
                    .zip(lit.iter())
                    .all(|(&w, &b)| w <= 0x7F && (w as u8).eq_ignore_ascii_case(&b))
        };
        if wide.len() >= 8 && eq_ascii_ci(&wide[..8], br"\\?\UNC\") {
            let rest = &wide[8..];
            // Never rewrite `\\?\UNC\.\...` or `\\?\UNC\?\...` into Win32 device namespace (`R13-G2-F6`).
            let server_end = rest
                .iter()
                .position(|&w| w == b'\\' as u16 || w == b'/' as u16)
                .unwrap_or(rest.len());
            let server = &rest[..server_end];
            if server.is_empty() || server == [b'.' as u16] || server == [b'?' as u16] {
                return path.to_path_buf();
            }
            let mut out = Vec::with_capacity(2 + rest.len());
            out.push(b'\\' as u16);
            out.push(b'\\' as u16);
            out.extend_from_slice(rest);
            return PathBuf::from(std::ffi::OsString::from_wide(&out));
        }
        if wide.len() >= 7
            && wide[0] == b'\\' as u16
            && wide[1] == b'\\' as u16
            && wide[2] == b'?' as u16
            && wide[3] == b'\\' as u16
            && wide[4] <= 0x7F
            && (wide[4] as u8).is_ascii_alphabetic()
            && wide[5] == b':' as u16
            && wide[6] == b'\\' as u16
        {
            return PathBuf::from(std::ffi::OsString::from_wide(&wide[4..]));
        }
        path.to_path_buf()
    }
    #[cfg(not(windows))]
    {
        let raw = path.to_string_lossy();
        if raw
            .as_bytes()
            .get(..8)
            .is_some_and(|p| p.eq_ignore_ascii_case(br"\\?\UNC\"))
        {
            let rest = &raw[8..];
            let server = rest.split(['\\', '/']).next().unwrap_or("");
            if server.is_empty() || server == "." || server == "?" {
                return path.to_path_buf();
            }
            PathBuf::from(format!(r"\\{rest}"))
        } else if let Some(rest) = raw.strip_prefix(r"\\?\") {
            let rb = rest.as_bytes();
            if rb.len() >= 3 && rb[0].is_ascii_alphabetic() && rb[1] == b':' && rb[2] == b'\\' {
                PathBuf::from(rest)
            } else {
                path.to_path_buf()
            }
        } else {
            path.to_path_buf()
        }
    }
}

/// Check whether a path segment base name is a Windows reserved device name
/// (including Windows superscript aliases `COM¹`/`COM²`/`COM³`/`LPT¹`/`LPT²`/`LPT³`).
pub(crate) fn is_windows_reserved_device_name(seg: &str) -> bool {
    let base = seg.split('.').next().unwrap_or(seg).trim_end();
    matches!(
        base.to_uppercase().as_str(),
        "CON"
            | "CONIN$"
            | "CONOUT$"
            | "PRN"
            | "AUX"
            | "NUL"
            | "COM1"
            | "COM2"
            | "COM3"
            | "COM4"
            | "COM5"
            | "COM6"
            | "COM7"
            | "COM8"
            | "COM9"
            | "COM\u{00B9}"
            | "COM\u{00B2}"
            | "COM\u{00B3}"
            | "LPT1"
            | "LPT2"
            | "LPT3"
            | "LPT4"
            | "LPT5"
            | "LPT6"
            | "LPT7"
            | "LPT8"
            | "LPT9"
            | "LPT\u{00B9}"
            | "LPT\u{00B2}"
            | "LPT\u{00B3}"
    )
}

/// Syntactically validate an `\import{...}` specifier BEFORE touching the
/// filesystem, blocking empty paths, control characters, Windows-forbidden
/// filename characters, backslashes / UNC shares, drive prefixes, absolute paths,
/// empty segments, trailing dots/whitespace, Windows reserved device names, and
/// non-`.tex` extensions.
fn validate_import_spec(importer: &Path, raw: &str) -> Result<PathBuf, SourceGraphError> {
    let invalid = |msg: &str| SourceGraphError::InvalidImport {
        path: importer.to_path_buf(),
        import: raw.to_string(),
        message: msg.to_string(),
    };
    if raw.is_empty() || raw.trim().is_empty() {
        return Err(invalid("import path cannot be empty"));
    }
    if raw != raw.trim() {
        return Err(invalid(
            "import path cannot have leading or trailing whitespace",
        ));
    }
    if raw.chars().any(char::is_control) {
        return Err(invalid("import path contains control characters"));
    }
    if raw
        .chars()
        .any(|c| matches!(c, '<' | '>' | '"' | '|' | '?' | '*'))
    {
        return Err(invalid(
            "import path contains forbidden filename characters (< > \" | ? *)",
        ));
    }
    if raw.contains('\\') {
        return Err(invalid(
            "import path must use forward slashes (backslashes and UNC paths are disallowed)",
        ));
    }
    if raw.starts_with('/') {
        return Err(invalid("import path must be relative, not absolute"));
    }
    if raw.ends_with('/') {
        return Err(invalid("import path cannot end with '/'"));
    }
    if raw.contains(':') {
        return Err(invalid(
            "import path cannot contain drive prefixes or colons",
        ));
    }
    let mut last_seg = "";
    for seg in raw.split('/') {
        if seg.is_empty() {
            return Err(invalid("import path contains empty path segment"));
        }
        if seg != "." && seg != ".." {
            if seg.starts_with('.') {
                return Err(invalid("import path segment cannot have an empty stem"));
            }
            if seg.ends_with('.') || seg.ends_with(char::is_whitespace) {
                return Err(invalid(
                    "import path segment cannot end with '.' or whitespace",
                ));
            }
            if is_windows_reserved_device_name(seg) {
                return Err(invalid("import path uses a Windows reserved device name"));
            }
        }
        last_seg = seg;
    }
    if last_seg == "." || last_seg == ".." {
        return Err(invalid("import path must name a file"));
    }
    let mut path = PathBuf::from(raw);
    let mut saw_normal = false;
    for comp in path.components() {
        match comp {
            Component::Prefix(_) | Component::RootDir => {
                return Err(invalid("import path must be relative"));
            }
            Component::Normal(_) => saw_normal = true,
            Component::CurDir | Component::ParentDir => {}
        }
    }
    if !saw_normal {
        return Err(invalid("import path must name a file"));
    }
    if let Some(ext) = path.extension() {
        if !ext.eq_ignore_ascii_case("tex") {
            return Err(invalid("import path must have .tex extension"));
        }
    } else {
        path.set_extension("tex");
    }
    Ok(path)
}

/// Lexically normalize `base.join(rel)` after stripping any Windows verbatim
/// prefix so `./` and `../` resolve reliably before canonicalization.
fn join_normalized(base: &Path, rel: &Path) -> Option<PathBuf> {
    let mut out = strip_verbatim_prefix(base);
    for comp in rel.components() {
        match comp {
            Component::CurDir => {}
            Component::Normal(part) => out.push(part),
            Component::ParentDir => {
                if !out.pop() {
                    return None;
                }
            }
            Component::Prefix(_) | Component::RootDir => return None,
        }
    }
    Some(out)
}

/// Exact prefix comparison for canonicalized paths. On Windows,
/// `std::fs::canonicalize` returns exact on-disk UTF-16 casing via
/// `GetFinalPathNameByHandleW`, so exact `OsStr` comparison preserves NTFS
/// per-directory case sensitivity and never collapses unpaired UTF-16
/// surrogates via `to_string_lossy()` (`R13-G2-F9`).
fn path_starts_with_canonical(path: &Path, base: &Path) -> bool {
    path.starts_with(base)
}

/// Lexical prefix comparison for pre-canonicalization checks (ASCII-folds
/// `Component::Prefix` and `Component::Normal` segments on Windows over raw
/// UTF-16 code units without `to_string_lossy()`; use `path_starts_with_canonical`
/// on already-canonicalized paths).
fn path_starts_with_platform(path: &Path, base: &Path) -> bool {
    #[cfg(windows)]
    {
        // Strip Win32 verbatim prefixes (`\\?\`) before comparing components so canonicalized
        // and lexically-normalized paths match reliably (`R18-G2-P1-2`).
        let path_clean = strip_verbatim_prefix(path);
        let base_clean = strip_verbatim_prefix(base);
        let mut p_it = path_clean.components();
        for b_comp in base_clean.components() {
            let Some(p_comp) = p_it.next() else {
                return false;
            };
            match (p_comp, b_comp) {
                (Component::Prefix(pp), Component::Prefix(bp)) => {
                    use std::os::windows::ffi::OsStrExt;
                    let pw: Vec<u16> = pp.as_os_str().encode_wide().collect();
                    let bw: Vec<u16> = bp.as_os_str().encode_wide().collect();
                    if pw.len() != bw.len()
                        || !pw.iter().zip(bw.iter()).all(|(&a, &b)| {
                            a == b
                                || (a <= 0x7F
                                    && b <= 0x7F
                                    && (a as u8).eq_ignore_ascii_case(&(b as u8)))
                        })
                    {
                        return false;
                    }
                }
                (Component::Normal(pn), Component::Normal(bn)) => {
                    use std::os::windows::ffi::OsStrExt;
                    let pw: Vec<u16> = pn.encode_wide().collect();
                    let bw: Vec<u16> = bn.encode_wide().collect();
                    if pw.len() != bw.len()
                        || !pw.iter().zip(bw.iter()).all(|(&a, &b)| {
                            a == b
                                || (a <= 0x7F
                                    && b <= 0x7F
                                    && (a as u8).eq_ignore_ascii_case(&(b as u8)))
                        })
                    {
                        return false;
                    }
                }
                _ => {
                    if p_comp.as_os_str() != b_comp.as_os_str() {
                        return false;
                    }
                }
            }
        }
        true
    }
    #[cfg(not(windows))]
    {
        path.starts_with(base)
    }
}

/// Detect Win32 device-namespace (`\\.\`, `//./`, `\/./`, `/\./`) and non-standard
/// or GLOBALROOT verbatim prefixes (`//?/`, `\\?\GLOBALROOT\`, `\\?\UNC\.\...`,
/// `\\?\UNC\?\...`), which bypass normal filesystem path canonicalization and
/// confinement rules.
fn is_disallowed_win32_device_namespace(path: &Path) -> bool {
    let raw = path.to_string_lossy();
    let norm: String = raw
        .chars()
        .take(24)
        .map(|c| if c == '/' { '\\' } else { c })
        .collect();
    if norm.starts_with(r"\\.\") {
        return true;
    }
    if norm
        .as_bytes()
        .get(..15)
        .is_some_and(|p| p.eq_ignore_ascii_case(br"\\?\GLOBALROOT\"))
    {
        return true;
    }
    // Forward or mixed slashes with `?` (`//?/`, `\/?/`, `/\?/`) are NOT canonical
    // `\\?\` verbatim paths and route through Win32 device-namespace parsing.
    if norm.starts_with(r"\\?\") && !raw.starts_with(r"\\?\") {
        return true;
    }
    // Reject all non-disk, non-UNC Win32 verbatim NT prefixes (e.g. `\\?\Volume{...}\`,
    // `\\?\GLOBAL\`, `\\?\PIPE\`, `\\?\HarddiskVolume1\`, `\\?\CON`, `\\?\GLOBALROOT\`)
    // AND malformed `\\?\UNC\` server names (`""`, `"."`, `"?"`) that would rewrite into
    // `\\.\...` or `\\?\...` device-namespace paths (`R12-G2-6`, `R13-G2-F6`).
    if let Some(rest) = raw.strip_prefix(r"\\?\") {
        let rb = rest.as_bytes();
        let is_disk =
            rb.len() >= 3 && rb[0].is_ascii_alphabetic() && rb[1] == b':' && rb[2] == b'\\';
        let is_unc = rb
            .get(..4)
            .is_some_and(|p| p.eq_ignore_ascii_case(br"UNC\"));
        if !is_disk && !is_unc {
            return true;
        }
        if is_unc {
            let after_unc = &rest[4..];
            let server = after_unc.split(['\\', '/']).next().unwrap_or("");
            if server.is_empty() || server == "." || server == "?" {
                return true;
            }
        }
    }
    if let Some(Component::Prefix(prefix)) = path.components().next() {
        match prefix.kind() {
            std::path::Prefix::DeviceNS(_) | std::path::Prefix::Verbatim(_) => return true,
            std::path::Prefix::VerbatimUNC(server, _) => {
                let s = server.to_string_lossy();
                if s.is_empty() || s == "." || s == "?" {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn lexical_normalize_abs(path: &Path) -> Result<PathBuf, SourceGraphError> {
    if is_disallowed_win32_device_namespace(path) {
        return Err(SourceGraphError::InvalidImport {
            path: path.to_path_buf(),
            import: path.to_string_lossy().into_owned(),
            message: "Win32 device-namespace paths are disallowed".to_string(),
        });
    }
    let stripped = strip_verbatim_prefix(path);
    if is_disallowed_win32_device_namespace(&stripped) {
        return Err(SourceGraphError::InvalidImport {
            path: path.to_path_buf(),
            import: path.to_string_lossy().into_owned(),
            message: "Win32 device-namespace paths are disallowed".to_string(),
        });
    }
    let abs = if stripped.is_absolute() {
        stripped
    } else {
        // `std::path::absolute` resolves drive-relative Windows paths (`C:sub\file.tex`)
        // and root-relative paths (`\sub\file.tex`) via `GetFullPathNameW` WITHOUT
        // following symlinks, preserving lexical symlink confinement checks.
        std::path::absolute(&stripped).map_err(|e| SourceGraphError::Io {
            path: path.to_path_buf(),
            message: e.to_string(),
        })?
    };
    let abs = strip_verbatim_prefix(&abs);
    if is_disallowed_win32_device_namespace(&abs) {
        return Err(SourceGraphError::InvalidImport {
            path: path.to_path_buf(),
            import: path.to_string_lossy().into_owned(),
            message: "Win32 device-namespace paths are disallowed".to_string(),
        });
    }
    let mut out = PathBuf::new();
    for comp in abs.components() {
        match comp {
            Component::Prefix(p) => out.push(p.as_os_str()),
            Component::RootDir => out.push(comp.as_os_str()),
            Component::CurDir => {}
            Component::Normal(part) => out.push(part),
            Component::ParentDir => {
                if matches!(out.components().next_back(), Some(Component::Normal(_))) {
                    out.pop();
                }
            }
        }
    }
    Ok(out)
}

fn is_within_allowed_roots(canon: &Path, allowed_roots: &[PathBuf]) -> bool {
    allowed_roots
        .iter()
        .any(|root| path_starts_with_canonical(canon, root))
}

/// Inspect a candidate path without following symlinks first (`R12-G2-8`, `R13-G2-F10`):
/// returns `Ok(true)` if an existing file or symlink resides at `cand` (even if
/// the symlink is broken/looping/unreadable so callers fail closed instead of
/// falling through to a lower-precedence shadowed candidate), `Ok(false)` if
/// `cand` genuinely does not exist (`NotFound` / Unix `NotADirectory`) or is a
/// plain directory.
fn candidate_entry_present(cand: &Path) -> Result<bool, std::io::Error> {
    candidate_entry_metadata(cand).map(|entry| entry.is_some())
}

/// Shared candidate precedence for verification and the confined library
/// index. A link reserves the candidate even if its target is missing.
/// Callers must enforce their own boundary and link policy before opening.
pub fn candidate_entry_metadata(cand: &Path) -> std::io::Result<Option<std::fs::Metadata>> {
    match std::fs::symlink_metadata(cand) {
        Ok(meta) => Ok((meta.file_type().is_symlink() || meta.is_file()).then_some(meta)),
        Err(err)
            if matches!(
                err.kind(),
                std::io::ErrorKind::NotFound | std::io::ErrorKind::NotADirectory
            ) =>
        {
            Ok(None)
        }
        Err(err) => Err(err),
    }
}

fn import_candidates(
    mount_canon: &Path,
    sibling_parent_canon: Option<&Path>,
    local_dir: Option<&Path>,
    import_name: &Path,
) -> Vec<PathBuf> {
    let mut candidates = Vec::with_capacity(3);
    if let Some(c) = join_normalized(mount_canon, import_name) {
        candidates.push(c);
    }
    if let Some(parent) = sibling_parent_canon {
        if let Some(c) = join_normalized(parent, import_name) {
            candidates.push(c);
        }
    }
    if let Some(local) = local_dir {
        if let Some(c) = join_normalized(local, import_name) {
            candidates.push(c);
        }
    }
    candidates
}

/// Candidate paths in resolution order for an index scanning a *single* library
/// mount. This deliberately performs no opens or authorization. Callers must
/// reject links and match against their confined inventory of regular files.
pub fn library_import_candidates(
    mount: &Path,
    importer: &Path,
    raw: &str,
) -> Result<Vec<PathBuf>, SourceGraphError> {
    let spec = validate_import_spec(importer, raw)?;
    let base = strip_verbatim_prefix(mount);
    Ok(import_candidates(mount, None, importer.parent(), &spec)
        .into_iter()
        .filter_map(|path| path.strip_prefix(&base).ok().map(|rel| mount.join(rel)))
        .collect())
}

fn is_untrusted_ancestor_root(
    dir: &Path,
    temp_norm: Option<&Path>,
    home_norm: Option<&Path>,
) -> bool {
    if dir.parent().is_none() {
        return true;
    }
    if let Some(t) = temp_norm {
        if path_starts_with_platform(t, dir) && path_starts_with_platform(dir, t) {
            return true;
        }
    }
    // Never adopt `$HOME`/`USERPROFILE` or any ancestor above it (`/Users`, `/home`, `C:\Users`)
    // when climbing past a subdirectory for `prelude.tex` (`R17-G2-P1-2`).
    if let Some(h) = home_norm {
        if path_starts_with_platform(h, dir) {
            return true;
        }
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        if dir == Path::new("/tmp") || dir == Path::new("/var/tmp") {
            return true;
        }
        if let Ok(meta) = std::fs::symlink_metadata(dir) {
            if (meta.permissions().mode() & 0o002) != 0 {
                return true;
            }
        }
    }
    #[cfg(windows)]
    {
        let lower = dir.to_string_lossy().to_ascii_lowercase();
        if lower.ends_with(r":\windows\temp") || lower.ends_with(r":\temp") {
            return true;
        }
    }
    false
}

fn is_lexically_within_allowed_roots(normalized: &Path, allowed_roots: &[PathBuf]) -> bool {
    allowed_roots
        .iter()
        .any(|root| path_starts_with_platform(normalized, &strip_verbatim_prefix(root)))
}

#[derive(Clone, Debug)]
pub struct ResolvedModule {
    pub path: PathBuf,
    pub canonical_path: PathBuf,
    /// Mount role and canonical relative path, captured when resolving imports.
    /// Synthetic graphs (for example the search index) need not supply one.
    /// This is an identity only. Never open it as a filesystem path.
    pub logical_path: Option<PathBuf>,
    /// True iff this module is the canonical `prelude.tex` at the graph's mount root.
    pub is_prelude: bool,
    pub imports: Vec<PathBuf>,
    /// Exact raw UTF-8 source bytes that were scanned into `scan` so callers
    /// (such as content-addressed graph stamps) hash the verified snapshot
    /// without re-reading disk (eliminating TOCTOU races).
    pub source_bytes: Vec<u8>,
    pub scan: VerificationScan,
}

#[derive(Clone, Debug)]
pub struct ResolvedSourceGraph {
    /// Modules in topological dependency order (dependencies before dependents).
    pub modules: Vec<ResolvedModule>,
}

/// Resolve `root_file` and all transitive `\import{...}` dependencies into a
/// cycle-free topological order.
pub fn resolve_source_graph(root_file: &Path) -> Result<ResolvedSourceGraph, SourceGraphError> {
    resolve_source_graph_with_limits(root_file, SourceGraphLimits::default())
}

/// Resolve with automatic mount discovery and a caller-selected resource budget.
pub fn resolve_source_graph_with_limits(
    root_file: &Path,
    limits: SourceGraphLimits,
) -> Result<ResolvedSourceGraph, SourceGraphError> {
    // Discover the enclosing workspace/library root from the lexical path BEFORE
    // following symlinks so a symlinked `root_file` inside a workspace cannot
    // abandon the workspace's `prelude.tex` and hijack an external `prelude.tex`.
    let lexical_root = lexical_normalize_abs(root_file)?;
    let mut mount_root = lexical_root
        .parent()
        .unwrap_or_else(|| Path::new("."))
        .to_path_buf();
    // Walk up through trusted ancestors selecting the outermost enclosing library
    // root (so a nested decoy `sub/prelude.tex` inside a workspace cannot hijack
    // `is_prelude`), stopping at `cwd` when `root_file` is inside `cwd` and never
    // adopting filesystem roots or shared/world-writable temp dirs (`R13-G2-F5`).
    // Use `candidate_entry_present` (`symlink_metadata`) so broken/unreadable
    // `prelude.tex` symlinks fail closed instead of silently disappearing.
    let norm_boundary = |p: &Path| -> Option<PathBuf> {
        #[cfg(windows)]
        {
            std::fs::canonicalize(p)
                .ok()
                .map(|c| strip_verbatim_prefix(&c))
                .or_else(|| lexical_normalize_abs(p).ok())
        }
        #[cfg(not(windows))]
        {
            lexical_normalize_abs(p).ok()
        }
    };
    let same_dir = |a: &Path, b: &Path| -> bool {
        #[cfg(windows)]
        {
            if let (Ok(ca), Ok(cb)) = (std::fs::canonicalize(a), std::fs::canonicalize(b)) {
                return path_starts_with_canonical(&ca, &cb)
                    && path_starts_with_canonical(&cb, &ca);
            }
        }
        path_starts_with_platform(a, b) && path_starts_with_platform(b, a)
    };
    // Keep `cwd_boundary` lexical (without canonicalizing `lexical_root`) so a symlinked
    // `root_file` pointing outside `cwd` cannot clear `cwd_boundary` and climb past `cwd`
    // (`R15-G2-P2-5`). When `root_file` genuinely resides inside `cwd` (non-escaping) and
    // no `prelude.tex` was found inside `cwd` (e.g. `cd felix/library/set && felix finite.tex`),
    // allow climbing past `cwd` up to the nearest enclosing `prelude.tex` (still strictly
    // bounded by `is_untrusted_ancestor_root` / `$TEMP` / `$HOME` / filesystem root).
    let temp_norm = norm_boundary(&std::env::temp_dir());
    let home_norm = std::env::var_os("HOME")
        .or_else(|| std::env::var_os("USERPROFILE"))
        .map(PathBuf::from)
        .and_then(|h| norm_boundary(&h));
    let cwd_boundary = std::env::current_dir()
        .ok()
        .and_then(|c| lexical_normalize_abs(&c).ok())
        .filter(|cwd| {
            path_starts_with_platform(&lexical_root, cwd)
                || lexical_root
                    .parent()
                    .into_iter()
                    .flat_map(Path::ancestors)
                    .any(|a| same_dir(a, cwd))
        });
    // Canonical symlink escape check (`R17-G2-P1-2`): if `root_file` is lexically inside `cwd`
    // but canonicalizes outside `cwd` (or fails to canonicalize), refuse to climb past `cwd`.
    let canon_escapes_cwd = cwd_boundary.as_ref().is_some_and(|cwd| {
        let Ok(root_canon) = std::fs::canonicalize(root_file) else {
            return true;
        };
        let Ok(cwd_canon) = std::fs::canonicalize(cwd) else {
            return true;
        };
        !path_starts_with_canonical(&root_canon, &cwd_canon)
    });
    let mut passed_cwd = false;
    let mut chosen_root: Option<PathBuf> = None;
    let mut probe = Some(mount_root.as_path());
    while let Some(dir) = probe {
        let is_file_dir = dir == mount_root.as_path();
        if !is_file_dir
            && (is_untrusted_ancestor_root(dir, temp_norm.as_deref(), home_norm.as_deref())
                || temp_norm.as_deref().is_some_and(|t| same_dir(dir, t))
                || home_norm.as_deref().is_some_and(|h| same_dir(dir, h)))
        {
            break;
        }
        let lib_prelude = dir.join("library").join("prelude.tex");
        let direct_prelude = dir.join("prelude.tex");
        let has_lib = candidate_entry_present(&lib_prelude).map_err(|e| SourceGraphError::Io {
            path: lib_prelude,
            message: e.to_string(),
        })?;
        let has_direct =
            candidate_entry_present(&direct_prelude).map_err(|e| SourceGraphError::Io {
                path: direct_prelude,
                message: e.to_string(),
            })?;
        if has_lib && !has_direct {
            chosen_root = Some(dir.to_path_buf());
        } else if has_direct {
            // Preserve an already-matched `<dir>/library` mount when `<dir>/prelude.tex` also
            // exists so `resolve_source_graph_with_root` does not shadow `library/prelude.tex`
            // (`R17-G2-P3`).
            let keeping_nested_lib = has_lib
                && chosen_root
                    .as_deref()
                    .is_some_and(|c| same_dir(c, &dir.join("library")));
            if !keeping_nested_lib {
                chosen_root = Some(dir.to_path_buf());
            }
        }
        if passed_cwd && chosen_root.is_some() {
            break;
        }
        if let Some(ref cwd) = cwd_boundary {
            if same_dir(cwd, dir) {
                if chosen_root.is_some() || canon_escapes_cwd {
                    break;
                }
                passed_cwd = true;
            }
        }
        probe = dir.parent();
    }
    if let Some(root) = chosen_root {
        mount_root = root;
    }
    resolve_source_graph_with_root_and_limits(root_file, &mount_root, limits)
}

pub fn resolve_source_graph_with_root(
    root_file: &Path,
    mount_root: &Path,
) -> Result<ResolvedSourceGraph, SourceGraphError> {
    resolve_source_graph_with_root_and_limits(root_file, mount_root, SourceGraphLimits::default())
}

/// Resolve using an explicit mount and a fresh budget shared by all graph workers.
pub fn resolve_source_graph_with_root_and_limits(
    root_file: &Path,
    mount_root: &Path,
    limits: SourceGraphLimits,
) -> Result<ResolvedSourceGraph, SourceGraphError> {
    let mut visited: HashMap<PathBuf, usize> = HashMap::new();
    let mut visiting: Vec<PathBuf> = Vec::new();
    let mut visiting_set: HashSet<PathBuf> = HashSet::new();
    let mut modules: Vec<ResolvedModule> = Vec::new();
    let mut canonical_cache: HashMap<PathBuf, PathBuf> = HashMap::new();

    fn canonicalize_cached(
        path: &Path,
        cache: &mut HashMap<PathBuf, PathBuf>,
    ) -> Result<PathBuf, SourceGraphError> {
        if let Some(c) = cache.get(path) {
            return Ok(c.clone());
        }
        let c = std::fs::canonicalize(path).map_err(|e| SourceGraphError::Io {
            path: path.to_path_buf(),
            message: e.to_string(),
        })?;
        cache.insert(path.to_path_buf(), c.clone());
        Ok(c)
    }

    let lexical_root = lexical_normalize_abs(root_file)?;
    let lexical_mount = lexical_normalize_abs(mount_root)?;
    let root_canon = canonicalize_cached(root_file, &mut canonical_cache)?;
    if !root_canon.is_file() {
        return Err(SourceGraphError::InvalidImport {
            path: root_file.to_path_buf(),
            import: root_file.to_string_lossy().into_owned(),
            message: "root module path does not point to a regular file".to_string(),
        });
    }
    let raw_mount_canon = canonicalize_cached(mount_root, &mut canonical_cache)?;
    // Walk existing ancestor prefixes of `lexical_root` upward and canonicalize each
    // so non-canonical path aliases (ancestor symlink, Unicode NTFS case folding,
    // Windows 8.3 short names, macOS case-insensitive APFS) cannot bypass mount-root
    // confinement for an in-mount directory symlink (`R12-G2-5`).
    let mut ancestor_in_mount = false;
    let mut anc_opt = lexical_root.parent();
    while let Some(anc) = anc_opt {
        if let Ok(anc_canon) = canonicalize_cached(anc, &mut canonical_cache) {
            if path_starts_with_canonical(&anc_canon, &raw_mount_canon) {
                ancestor_in_mount = true;
                break;
            }
        }
        anc_opt = anc.parent();
    }
    let root_lexically_in_mount = ancestor_in_mount
        || path_starts_with_platform(&lexical_root, &lexical_mount)
        || path_starts_with_platform(&lexical_root, &strip_verbatim_prefix(&raw_mount_canon));
    if root_lexically_in_mount && !path_starts_with_canonical(&root_canon, &raw_mount_canon) {
        return Err(SourceGraphError::InvalidImport {
            path: root_file.to_path_buf(),
            import: root_file.to_string_lossy().into_owned(),
            message: "root file resolves outside its mount root".to_string(),
        });
    }
    let external_root_parent_canon = if !root_lexically_in_mount {
        let lex_parent = lexical_root.parent().unwrap_or_else(|| Path::new("."));
        let lex_parent_canon = canonicalize_cached(lex_parent, &mut canonical_cache)?;
        if !path_starts_with_canonical(&root_canon, &lex_parent_canon) {
            return Err(SourceGraphError::InvalidImport {
                path: root_file.to_path_buf(),
                import: root_file.to_string_lossy().into_owned(),
                message: "root file symlink resolves outside its enclosing directory".to_string(),
            });
        }
        Some(lex_parent_canon)
    } else {
        None
    };

    // Resolve and boundary-check `prelude.tex` up front so a symlinked
    // `prelude.tex` escaping its library mount root is never silently trusted.
    // When callers pass the enclosing repository root (`<root>/library/prelude.tex`),
    // promote `<root>/library` as the effective library mount while retaining `<root>`
    // as `sibling_parent_canon`.
    let direct_prelude = strip_verbatim_prefix(&raw_mount_canon).join("prelude.tex");
    let nested_library_dir = strip_verbatim_prefix(&raw_mount_canon).join("library");
    let nested_prelude = nested_library_dir.join("prelude.tex");
    let direct_prelude_present =
        candidate_entry_present(&direct_prelude).map_err(|e| SourceGraphError::Io {
            path: direct_prelude.clone(),
            message: e.to_string(),
        })?;
    let nested_lib_is_symlink = std::fs::symlink_metadata(&nested_library_dir)
        .map(|m| m.file_type().is_symlink())
        .unwrap_or(false);
    let nested_prelude_present = if direct_prelude_present {
        false
    } else if nested_lib_is_symlink {
        let lib_canon = canonicalize_cached(&nested_library_dir, &mut canonical_cache)?;
        if !path_starts_with_canonical(&lib_canon, &raw_mount_canon) {
            return Err(SourceGraphError::InvalidImport {
                path: root_canon,
                import: "library/prelude.tex".to_string(),
                message: "library directory resolves outside the mount root".to_string(),
            });
        }
        candidate_entry_present(&nested_prelude).map_err(|e| SourceGraphError::Io {
            path: nested_prelude.clone(),
            message: e.to_string(),
        })?
    } else {
        candidate_entry_present(&nested_prelude).map_err(|e| SourceGraphError::Io {
            path: nested_prelude.clone(),
            message: e.to_string(),
        })?
    };
    let (mount_canon, sibling_parent_canon, prelude_canon) = if direct_prelude_present {
        let p_canon = canonicalize_cached(&direct_prelude, &mut canonical_cache)?;
        if !path_starts_with_canonical(&p_canon, &raw_mount_canon) {
            return Err(SourceGraphError::InvalidImport {
                path: root_canon,
                import: "prelude.tex".to_string(),
                message: "auto-imported prelude.tex resolves outside its library mount root"
                    .to_string(),
            });
        }
        if !p_canon.is_file() {
            return Err(SourceGraphError::InvalidImport {
                path: root_canon,
                import: "prelude.tex".to_string(),
                message: "auto-imported prelude.tex symlink does not point to a regular file"
                    .to_string(),
            });
        }
        // Never widen a caller-confined mount root to its parent directory just
        // because the directory happens to be named `library`.
        (raw_mount_canon, None, Some(p_canon))
    } else if nested_prelude_present {
        let lib_canon = canonicalize_cached(&nested_library_dir, &mut canonical_cache)?;
        if !path_starts_with_canonical(&lib_canon, &raw_mount_canon) {
            return Err(SourceGraphError::InvalidImport {
                path: root_canon,
                import: "library/prelude.tex".to_string(),
                message: "library directory resolves outside the mount root".to_string(),
            });
        }
        let p_canon = canonicalize_cached(&nested_prelude, &mut canonical_cache)?;
        if !path_starts_with_canonical(&p_canon, &lib_canon) {
            return Err(SourceGraphError::InvalidImport {
                path: root_canon,
                import: "library/prelude.tex".to_string(),
                message: "auto-imported prelude.tex resolves outside its library mount root"
                    .to_string(),
            });
        }
        if !p_canon.is_file() {
            return Err(SourceGraphError::InvalidImport {
                path: root_canon,
                import: "library/prelude.tex".to_string(),
                message:
                    "auto-imported library/prelude.tex symlink does not point to a regular file"
                        .to_string(),
            });
        }
        (lib_canon, Some(raw_mount_canon), Some(p_canon))
    } else {
        (raw_mount_canon, None, None)
    };

    let mut allowed_roots: Vec<PathBuf> = vec![mount_canon.clone()];
    if let Some(parent) = &sibling_parent_canon {
        if !allowed_roots.contains(parent) {
            allowed_roots.push(parent.clone());
        }
    }
    if let Some(ext_parent) = &external_root_parent_canon {
        if !allowed_roots
            .iter()
            .any(|r| path_starts_with_canonical(ext_parent, r))
        {
            allowed_roots.push(ext_parent.clone());
        }
    }

    // Haskell `Felix.Prelude` (`Prelude.hs:205, 314`, `FinalPrelude.hs:1006-1010`,
    // `R16-G6-P2-1`): `prelude.tex` MUST NOT contain `\import{...}` directives
    // (`PreludeImportNotSupported`). Therefore the prelude closure is strictly `{prelude.tex}`.
    let mut prelude_closure: HashSet<PathBuf> = HashSet::new();
    if let Some(p_canon) = &prelude_canon {
        prelude_closure.insert(p_canon.clone());
    }

    struct DfsFrame {
        path: PathBuf,
        canon: PathBuf,
        source_bytes: Vec<u8>,
        scan: VerificationScan,
        pending_prelude: Option<PathBuf>,
        next_import_idx: usize,
        import_indices: Vec<usize>,
    }

    #[allow(clippy::too_many_arguments)]
    fn enter_module(
        path: &Path,
        allowed_roots: &[PathBuf],
        prelude_canon: Option<&Path>,
        prelude_closure: &HashSet<PathBuf>,
        visited: &HashMap<PathBuf, usize>,
        visiting: &mut Vec<PathBuf>,
        visiting_set: &mut HashSet<PathBuf>,
        cache: &mut GraphCache,
        reader: &GraphReader,
    ) -> Result<Result<DfsFrame, usize>, SourceGraphError> {
        let canon = canonicalize_cached(path, &mut cache.canonical)?;
        if !is_within_allowed_roots(&canon, allowed_roots) {
            return Err(SourceGraphError::InvalidImport {
                path: path.to_path_buf(),
                import: path.to_string_lossy().into_owned(),
                message: "module resolves outside the workspace/library root".to_string(),
            });
        }
        if let Some(&index) = visited.get(&canon) {
            return Ok(Err(index));
        }
        if visiting_set.contains(&canon) {
            let mut cycle = visiting.clone();
            cycle.push(canon);
            return Err(SourceGraphError::ImportCycle(cycle));
        }

        visiting.push(canon.clone());
        visiting_set.insert(canon.clone());

        let (source_bytes, scan) = match cache.scans.remove(&canon) {
            Some(scanned) => scanned,
            None => reader.read_and_scan(&canon)?,
        };
        if prelude_canon.is_some_and(|p| p == canon) && !scan.imports.is_empty() {
            return Err(SourceGraphError::InvalidImport {
                path: canon,
                import: scan.imports[0].value.clone(),
                message:
                    "prelude.tex cannot contain \\import directives (PreludeImportNotSupported)"
                        .to_string(),
            });
        }
        let pending_prelude = prelude_canon
            .filter(|_| !prelude_closure.contains(&canon))
            .map(Path::to_path_buf);
        let import_indices =
            Vec::with_capacity(scan.imports.len() + usize::from(pending_prelude.is_some()));
        Ok(Ok(DfsFrame {
            path: path.to_path_buf(),
            canon,
            source_bytes,
            scan,
            pending_prelude,
            next_import_idx: 0,
            import_indices,
        }))
    }

    /// Speculatively discover, canonicalize, read, and scan the reachable import graph
    /// in parallel using one persistent bounded worker pool. The root is
    /// always read first. Return None for any failure after that point.
    fn prefetch_graph_parallel(
        root_canon: &Path,
        prelude_canon: Option<&Path>,
        mount_canon: &Path,
        sibling_parent_canon: Option<&Path>,
        allowed_roots: &[PathBuf],
        reader: &GraphReader,
    ) -> Result<Option<GraphCache>, SourceGraphError> {
        use std::collections::VecDeque;
        use std::sync::Condvar;

        let root = reader.read_and_scan(root_canon)?;
        let mut cache = GraphCache::default();
        // DFS rejects prelude imports before resolving their paths. Prefetch
        // must not charge the graph for modules which DFS cannot visit.
        if prelude_canon == Some(root_canon)
            || (root.1.imports.is_empty() && prelude_canon.is_none())
        {
            cache.scans.insert(root_canon.to_owned(), root);
            return Ok(Some(cache));
        }

        enum Work<'a> {
            RootImport(&'a str),
            Module(PathBuf),
        }

        struct BfsState {
            next_seed: usize,
            queue: VecDeque<PathBuf>,
            queued: HashSet<PathBuf>,
            active: usize,
            module_limit: ResourceLimit,
            stopped: bool,
            cache: GraphCache,
        }

        impl BfsState {
            fn enqueue(&mut self, node: PathBuf) {
                if self.stopped || self.queued.contains(&node) {
                    return;
                }
                if self.queued.len() >= self.module_limit.limit {
                    self.stopped = true;
                    return;
                }
                self.queued.insert(node.clone());
                self.queue.push_back(node);
            }
        }

        let mut initial = BfsState {
            next_seed: 0,
            queue: VecDeque::new(),
            queued: HashSet::from([root_canon.to_owned()]),
            active: 0,
            module_limit: reader.module_limit,
            stopped: false,
            cache,
        };
        if let Some(p_canon) = prelude_canon {
            initial.enqueue(p_canon.to_owned());
        }
        let bfs = Mutex::new(initial);
        let cvar = Condvar::new();

        // Generate candidates lazily for both direct and transitive imports.
        // A failed lookup stops speculation and lets DFS diagnose the first
        // error in source order. Never hold the worker lock over filesystem I/O.
        let discover = |importer: &Path, raw: &str| -> Option<()> {
            let name = validate_import_spec(importer, raw).ok()?;
            for cand in
                import_candidates(mount_canon, sibling_parent_canon, importer.parent(), &name)
            {
                if !is_lexically_within_allowed_roots(&cand, allowed_roots) {
                    continue;
                }
                if !candidate_entry_present(&cand).ok()? {
                    bfs.lock()
                        .unwrap()
                        .cache
                        .entry_present
                        .entry(cand)
                        .or_insert(false);
                    continue;
                }
                let canon = std::fs::canonicalize(&cand).ok()?;
                if !is_within_allowed_roots(&canon, allowed_roots) || !canon.is_file() {
                    return None;
                }
                let mut state = bfs.lock().unwrap();
                state
                    .cache
                    .entry_present
                    .entry(cand.clone())
                    .or_insert(true);
                state
                    .cache
                    .canonical
                    .entry(cand)
                    .or_insert_with(|| canon.clone());
                state.cache.is_file.entry(canon.clone()).or_insert(true);
                state.enqueue(canon);
                if state.stopped {
                    return None;
                }
                cvar.notify_one();
                return Some(());
            }
            None
        };

        let workers = std::thread::available_parallelism()
            .map(|n| n.get().clamp(2, 8))
            .unwrap_or(4);
        std::thread::scope(|scope| {
            for _ in 0..workers {
                scope.spawn(|| loop {
                    let work = {
                        let mut state = bfs.lock().unwrap();
                        loop {
                            if state.stopped {
                                return;
                            }
                            if let Some(seed) = root.1.imports.get(state.next_seed) {
                                state.next_seed += 1;
                                state.active += 1;
                                break Work::RootImport(&seed.value);
                            }
                            if let Some(path) = state.queue.pop_front() {
                                state.active += 1;
                                break Work::Module(path);
                            }
                            if state.active == 0 {
                                return;
                            }
                            state = cvar.wait(state).unwrap();
                        }
                    };

                    let complete = match work {
                        Work::RootImport(raw) => discover(root_canon, raw).is_some(),
                        Work::Module(canon) => match reader.read_and_scan(&canon) {
                            Ok(scanned) => {
                                let complete = prelude_canon == Some(canon.as_path())
                                    || scanned
                                        .1
                                        .imports
                                        .iter()
                                        .all(|imp| discover(&canon, &imp.value).is_some());
                                bfs.lock().unwrap().cache.scans.insert(canon, scanned);
                                complete
                            }
                            Err(_) => false,
                        },
                    };

                    let mut state = bfs.lock().unwrap();
                    state.active -= 1;
                    state.stopped |= !complete;
                    if state.stopped || state.active == 0 {
                        cvar.notify_all();
                    }
                });
            }
        });

        let mut state = bfs.into_inner().unwrap();
        if state.stopped {
            return Ok(None);
        }
        state.cache.scans.insert(root_canon.to_owned(), root);
        Ok(Some(state.cache))
    }

    let mut reader = GraphReader::new(limits);
    let mut cache = prefetch_graph_parallel(
        &root_canon,
        prelude_canon.as_deref(),
        &mount_canon,
        sibling_parent_canon.as_deref(),
        &allowed_roots,
        &reader,
    )?
    .unwrap_or_else(|| {
        // Discard all speculative reservations with the incomplete cache.
        // A single bounded DFS now admits modules and reports errors in order.
        reader = GraphReader::new(limits);
        GraphCache::default()
    });
    cache.canonical.extend(canonical_cache);

    let mut stack: Vec<DfsFrame> = Vec::new();
    if let Ok(root_frame) = enter_module(
        root_file,
        &allowed_roots,
        prelude_canon.as_deref(),
        &prelude_closure,
        &visited,
        &mut visiting,
        &mut visiting_set,
        &mut cache,
        &reader,
    )? {
        stack.push(root_frame);
    }

    while let Some(frame) = stack.last_mut() {
        let next_dep: Option<PathBuf> = if let Some(p_canon) = frame.pending_prelude.take() {
            Some(p_canon)
        } else if frame.next_import_idx < frame.scan.imports.len() {
            let imp = &frame.scan.imports[frame.next_import_idx];
            frame.next_import_idx += 1;
            let import_name = validate_import_spec(&frame.canon, &imp.value)?;
            let candidates = import_candidates(
                &mount_canon,
                sibling_parent_canon.as_deref(),
                frame.canon.parent(),
                &import_name,
            );

            let mut resolved_dep: Option<PathBuf> = None;
            let mut in_root_candidates: Vec<PathBuf> = Vec::with_capacity(candidates.len());
            let mut escaped_root = false;
            for cand in candidates {
                if !is_lexically_within_allowed_roots(&cand, &allowed_roots) {
                    escaped_root = true;
                    continue;
                }
                let present = if let Some(&cached) = cache.entry_present.get(&cand) {
                    Ok(cached)
                } else {
                    candidate_entry_present(&cand).inspect(|&v| {
                        cache.entry_present.insert(cand.clone(), v);
                    })
                };
                match present {
                    Ok(true) => {
                        let cand_canon = canonicalize_cached(&cand, &mut cache.canonical)?;
                        if !is_within_allowed_roots(&cand_canon, &allowed_roots) {
                            // Fail closed immediately rather than falling through past an
                            // escaping higher-precedence symlink to a shadowed local file.
                            return Err(SourceGraphError::InvalidImport {
                                path: frame.canon.clone(),
                                import: imp.value.clone(),
                                message: "import resolves outside the workspace/library root"
                                    .to_string(),
                            });
                        }
                        let is_reg = *cache
                            .is_file
                            .entry(cand_canon.clone())
                            .or_insert_with(|| cand_canon.is_file());
                        if !is_reg {
                            return Err(SourceGraphError::InvalidImport {
                                path: frame.canon.clone(),
                                import: imp.value.clone(),
                                message: "import symlink does not point to a regular file"
                                    .to_string(),
                            });
                        }
                        resolved_dep = Some(cand_canon);
                        break;
                    }
                    Ok(false) => {
                        in_root_candidates.push(cand);
                    }
                    Err(e) => {
                        return Err(SourceGraphError::Io {
                            path: cand,
                            message: e.to_string(),
                        });
                    }
                }
            }
            let dep = match resolved_dep {
                Some(found) => found,
                None => {
                    if import_name
                        .components()
                        .any(|c| matches!(c, Component::ParentDir))
                    {
                        let local_outside = frame
                            .canon
                            .parent()
                            .and_then(|d| join_normalized(d, &import_name))
                            .map(|p| !is_lexically_within_allowed_roots(&p, &allowed_roots))
                            .unwrap_or(true);
                        if local_outside {
                            return Err(SourceGraphError::InvalidImport {
                                path: frame.canon.clone(),
                                import: imp.value.clone(),
                                message: "import path escapes the workspace/library root"
                                    .to_string(),
                            });
                        }
                    }
                    if escaped_root && in_root_candidates.is_empty() {
                        return Err(SourceGraphError::InvalidImport {
                            path: frame.canon.clone(),
                            import: imp.value.clone(),
                            message: "import path escapes the workspace/library root".to_string(),
                        });
                    }
                    match in_root_candidates.into_iter().next() {
                        Some(in_root) => in_root,
                        None => {
                            return Err(SourceGraphError::InvalidImport {
                                path: frame.canon.clone(),
                                import: imp.value.clone(),
                                message: "import path escapes the workspace/library root"
                                    .to_string(),
                            });
                        }
                    }
                }
            };
            Some(dep)
        } else {
            None
        };

        if let Some(dep) = next_dep {
            match enter_module(
                &dep,
                &allowed_roots,
                prelude_canon.as_deref(),
                &prelude_closure,
                &visited,
                &mut visiting,
                &mut visiting_set,
                &mut cache,
                &reader,
            )? {
                Ok(child_frame) => {
                    stack.push(child_frame);
                }
                Err(index) => frame.import_indices.push(index),
            }
        } else {
            let done = stack.pop().expect("completed frame");
            visiting.pop();
            visiting_set.remove(&done.canon);
            let index = modules.len();
            visited.insert(done.canon.clone(), index);
            // Keep first-import order without a linear path search per edge
            // or a copy of the canonical path for every repeated directive.
            let mut seen = HashSet::new();
            let imports = done
                .import_indices
                .into_iter()
                .filter(|&id| seen.insert(id))
                .map(|id| modules[id].canonical_path.clone())
                .collect();
            // Use the effective library mount even when it was discovered via
            // a surrounding workspace. A sibling can have the same relative
            // name as a library file, so the role is part of the identity.
            let logical_path = [
                ("library", Some(&mount_canon)),
                ("workspace", sibling_parent_canon.as_ref()),
                ("external", external_root_parent_canon.as_ref()),
            ]
            .into_iter()
            .find_map(|(role, base)| {
                let relative = done.canon.strip_prefix(base?).ok()?;
                Some(Path::new(role).join(relative))
            });
            modules.push(ResolvedModule {
                path: done.path,
                logical_path,
                is_prelude: prelude_canon.as_deref() == Some(done.canon.as_path()),
                canonical_path: done.canon,
                imports,
                source_bytes: done.source_bytes,
                scan: done.scan,
            });
            if let Some(parent) = stack.last_mut() {
                parent.import_indices.push(index);
            }
        }
    }

    Ok(ResolvedSourceGraph { modules })
}

/// Exact declaration site of one side of a lexicon syntax conflict.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LexiconConflictSource {
    pub path: PathBuf,
    pub location: crate::location::Location,
}

/// Two-sided provenance for a lexicon syntax conflict.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct LexiconConflictProvenance {
    /// Earlier user-module declaration matching the existing syntax entry, or
    /// `None` when the existing entry is built-in/reserved syntax or introduced
    /// within the same chunk.
    pub existing: Option<LexiconConflictSource>,
    /// Incoming conflicting user-module declaration.
    pub incoming: Option<LexiconConflictSource>,
}

/// Failure while resolving per-module lexicons across a topologically ordered
/// `ResolvedSourceGraph`.
#[derive(Debug)]
pub enum GraphLexiconError {
    Import {
        path: PathBuf,
        error: crate::lexicon::LexiconMergeError,
        /// Exact two-sided provenance of the conflicting imported declarations.
        conflict: Box<LexiconConflictProvenance>,
    },
    Adapt {
        path: PathBuf,
        location: Option<Box<crate::location::Location>>,
        error: Box<crate::adapt::SyntaxAdaptError>,
        /// Exact two-sided provenance when `error` is a syntax conflict
        /// (`SyntaxAdaptError::Conflict` or `SyntaxAdaptError::FixityOnExistingSyntax`).
        conflict: Option<Box<LexiconConflictProvenance>>,
    },
}

impl GraphLexiconError {
    pub fn path(&self) -> &Path {
        match self {
            Self::Import { path, .. } | Self::Adapt { path, .. } => path.as_path(),
        }
    }

    pub fn conflict(&self) -> Option<&LexiconConflictProvenance> {
        match self {
            Self::Import { conflict, .. } => Some(conflict),
            Self::Adapt { conflict, .. } => conflict.as_deref(),
        }
    }
}

fn find_chunk_location_for_entry(
    module: &ResolvedModule,
    chunk_limit: usize,
    surface: &crate::abstract_ast::Pattern,
    expected: &crate::lexicon::LexicalEntry<'_>,
) -> Option<crate::location::Location> {
    let limit = chunk_limit.min(module.scan.chunks.len());
    for cidx in 0..limit {
        let chunk = &module.scan.chunks[cidx];
        let fixity = module.scan.chunk_fixities.get(cidx).copied().flatten();
        let delta = crate::adapt::extract_chunk_lexicon_delta_for_diagnostics(chunk, fixity);
        if delta.contains_entry_for_surface(surface, expected) {
            return chunk.first().map(|t| t.location.clone());
        }
    }
    None
}

fn find_entry_source_in_bits(
    graph: &ResolvedSourceGraph,
    local_deltas: &[Lexicon],
    local_delta_modules: &[usize],
    bits: &[u64],
    surface: &crate::abstract_ast::Pattern,
    expected: &crate::lexicon::LexicalEntry<'_>,
) -> Option<(usize, LexiconConflictSource)> {
    for (w, &word) in bits.iter().enumerate() {
        let mut mask = word;
        while mask != 0 {
            let tz = mask.trailing_zeros() as usize;
            let delta_id = w * 64 + tz;
            if let (Some(delta), Some(&mod_idx)) = (
                local_deltas.get(delta_id),
                local_delta_modules.get(delta_id),
            ) {
                if delta.contains_entry_for_surface(surface, expected) {
                    let module = &graph.modules[mod_idx];
                    let location = find_chunk_location_for_entry(
                        module,
                        module.scan.chunks.len(),
                        surface,
                        expected,
                    )
                    .or_else(|| {
                        module
                            .scan
                            .chunks
                            .first()
                            .and_then(|c| c.first())
                            .map(|t| t.location.clone())
                    })
                    .unwrap_or_else(|| crate::location::Location::anonymous(1, 1));
                    return Some((
                        delta_id,
                        LexiconConflictSource {
                            path: module.path.clone(),
                            location,
                        },
                    ));
                }
            }
            mask &= mask - 1;
        }
    }
    None
}

fn resolve_import_conflict(
    graph: &ResolvedSourceGraph,
    local_deltas: &[Lexicon],
    local_delta_modules: &[usize],
    cur_bits: &[u64],
    seed_bits: &[u64],
    seed_lexicon: &Lexicon,
    error: &mut crate::lexicon::LexiconMergeError,
) -> LexiconConflictProvenance {
    let surface = &error.surface;

    // Replay `Lexicon::index_surfaces` over `cur_bits & !seed_bits` to recover
    // the exact conflicting `LexicalEntry` pair without matching on surface alone.
    let mut first_missing: Option<(usize, crate::lexicon::LexicalEntry<'_>)> = None;
    let mut missing_conflict: Option<(
        crate::lexicon::LexicalEntry<'_>,
        crate::lexicon::LexicalEntry<'_>,
    )> = None;
    for (w, &union_word) in cur_bits.iter().enumerate() {
        let seed_word = seed_bits.get(w).copied().unwrap_or(0);
        let mut diff = union_word & !seed_word;
        while diff != 0 {
            let tz = diff.trailing_zeros() as usize;
            let delta_id = w * 64 + tz;
            if let Some(entry) = local_deltas
                .get(delta_id)
                .and_then(|d| d.entry_for_surface(surface))
            {
                if let Some((_, ref prev_entry)) = first_missing {
                    if prev_entry != &entry {
                        missing_conflict = Some((prev_entry.clone(), entry));
                        break;
                    }
                } else {
                    first_missing = Some((delta_id, entry));
                }
            }
            diff &= diff - 1;
        }
        if missing_conflict.is_some() {
            break;
        }
    }

    let (existing_hit, incoming_hit) =
        if let Some((existing_entry, incoming_entry)) = missing_conflict {
            (
                find_entry_source_in_bits(
                    graph,
                    local_deltas,
                    local_delta_modules,
                    cur_bits,
                    surface,
                    &existing_entry,
                ),
                find_entry_source_in_bits(
                    graph,
                    local_deltas,
                    local_delta_modules,
                    cur_bits,
                    surface,
                    &incoming_entry,
                ),
            )
        } else if let Some((_, incoming_entry)) = first_missing {
            let existing_hit = seed_lexicon
                .entry_for_surface(surface)
                .and_then(|ex_entry| {
                    find_entry_source_in_bits(
                        graph,
                        local_deltas,
                        local_delta_modules,
                        seed_bits,
                        surface,
                        &ex_entry,
                    )
                });
            let incoming_hit = find_entry_source_in_bits(
                graph,
                local_deltas,
                local_delta_modules,
                cur_bits,
                surface,
                &incoming_entry,
            );
            (existing_hit, incoming_hit)
        } else {
            (None, None)
        };

    // Normalize into deterministic topological/import order so the internal
    // `best_pop` seeding heuristic never reverses `existing` and `incoming`.
    match (existing_hit, incoming_hit) {
        (Some((ex_id, ex_src)), Some((in_id, in_src))) if ex_id > in_id => {
            std::mem::swap(&mut error.existing, &mut error.incoming);
            LexiconConflictProvenance {
                existing: Some(in_src),
                incoming: Some(ex_src),
            }
        }
        (ex, inc) => LexiconConflictProvenance {
            existing: ex.map(|(_, s)| s),
            incoming: inc.map(|(_, s)| s),
        },
    }
}

#[allow(clippy::too_many_arguments)]
fn resolve_adapt_conflict(
    graph: &ResolvedSourceGraph,
    module: &ResolvedModule,
    cidx: usize,
    chunk_location: Option<&crate::location::Location>,
    local_deltas: &[Lexicon],
    local_delta_modules: &[usize],
    cur_bits: &[u64],
    current_lexicon: &Lexicon,
    error: &crate::adapt::SyntaxAdaptError,
) -> Option<Box<LexiconConflictProvenance>> {
    let surface = match error {
        crate::adapt::SyntaxAdaptError::Conflict(merge_err) => &merge_err.surface,
        crate::adapt::SyntaxAdaptError::FixityOnExistingSyntax { pattern } => pattern,
        _ => return None,
    };
    let existing = current_lexicon
        .entry_for_surface(surface)
        .and_then(|ex_entry| {
            find_entry_source_in_bits(
                graph,
                local_deltas,
                local_delta_modules,
                cur_bits,
                surface,
                &ex_entry,
            )
            .map(|(_, src)| src)
            .or_else(|| {
                find_chunk_location_for_entry(module, cidx, surface, &ex_entry).map(|location| {
                    LexiconConflictSource {
                        path: module.path.clone(),
                        location,
                    }
                })
            })
        });
    let incoming = chunk_location.map(|loc| LexiconConflictSource {
        path: module.path.clone(),
        location: loc.clone(),
    });
    Some(Box::new(LexiconConflictProvenance { existing, incoming }))
}

/// Per-module lexicon resolution result produced by [`resolve_graph_lexicons`].
#[derive(Clone, Debug)]
pub struct ResolvedModuleLexicon {
    /// Full imported lexicon for the module (`builtins` + all transitive dependency deltas).
    pub imported: std::sync::Arc<crate::lexicon::Lexicon>,
    /// Non-empty validated chunk deltas `(chunk_index, delta)` produced by this module's
    /// own formal blocks, so downstream parsing avoids re-running `adapt_lexicon_*`.
    pub chunk_deltas: Vec<(usize, crate::lexicon::Lexicon)>,
}

#[derive(Debug, Default)]
struct LexiconRecipe {
    seed: Option<usize>,
    extra_imports: Vec<usize>,
    local: Option<usize>,
}

#[derive(Debug, Default)]
struct LexiconReconstruction {
    recipes: Vec<LexiconRecipe>,
    local_deltas: Vec<Lexicon>,
}

impl LexiconReconstruction {
    fn imported(&self, module: usize) -> Lexicon {
        let mut chain = vec![module];
        let mut seed = self.recipes[module].seed;
        while let Some(index) = seed {
            chain.push(index);
            seed = self.recipes[index].seed;
        }
        let mut deltas = Vec::new();
        for index in chain.into_iter().rev() {
            let recipe = &self.recipes[index];
            deltas.extend(
                recipe
                    .extra_imports
                    .iter()
                    .map(|&id| &self.local_deltas[id]),
            );
            if index != module {
                deltas.extend(recipe.local.map(|id| &self.local_deltas[id]));
            }
        }
        let mut lexicon = Lexicon::builtins();
        lexicon
            .merge_from_many(&deltas)
            .expect("validated lexicon recipe");
        lexicon
    }
}

/// A scanned module and its imported syntax, prepared for deferred parsing.
///
/// The ordinary parse uses a token-filtered lexicon. If it fails, the original
/// unfiltered lexicon is reconstructed using the validated import order.
#[derive(Debug)]
pub struct PlannedModuleLexicon {
    path: PathBuf,
    scan: VerificationScan,
    filtered: Lexicon,
    chunk_deltas: Vec<(usize, Lexicon)>,
    module: usize,
    reconstruction: Arc<LexiconReconstruction>,
}

impl PlannedModuleLexicon {
    pub fn path(&self) -> &Path {
        &self.path
    }

    pub fn scan(&self) -> &VerificationScan {
        &self.scan
    }

    /// Full local syntax introduced by each chunk, before parser filtering.
    pub fn chunk_deltas(&self) -> &[(usize, Lexicon)] {
        &self.chunk_deltas
    }

    pub fn parse_chunks(
        &self,
    ) -> Result<Vec<crate::abstract_ast::Block>, (usize, crate::concrete::ParseChunkError)> {
        self.parse_chunks_observed(&mut None)
    }

    /// On an ambiguous full parse, also report the shortest memoized
    /// ambiguous token span, relative to the failing chunk.
    pub fn parse_chunks_observed(
        &self,
        ambiguity: &mut Option<std::ops::Range<usize>>,
    ) -> Result<Vec<crate::abstract_ast::Block>, (usize, crate::concrete::ParseChunkError)> {
        self.parse_selected_chunks(ambiguity, |_| true)
    }

    /// Parse only selected chunks in source order for presentation consumers.
    /// All lexicon deltas still apply at their original positions. Returned
    /// errors name the original chunk. This is not a verification parse.
    pub fn parse_selected_chunks(
        &self,
        ambiguity: &mut Option<std::ops::Range<usize>>,
        include: impl Fn(usize) -> bool,
    ) -> Result<Vec<crate::abstract_ast::Block>, (usize, crate::concrete::ParseChunkError)> {
        *ambiguity = None;
        parse_module_chunks_observed(
            ambiguity,
            &self.scan.chunks,
            self.filtered.clone(),
            &self.chunk_deltas,
            || self.reconstruction.imported(self.module),
            include,
        )
    }
}

/// Validate a source graph's full lexicons and retain only the syntax needed for
/// its ordinary parses, together with shared data for unfiltered diagnostic retries.
pub fn plan_graph_lexicons(
    graph: ResolvedSourceGraph,
) -> Result<Vec<PlannedModuleLexicon>, GraphLexiconError> {
    let mut outputs = Vec::with_capacity(graph.modules.len());
    let mut reconstruction = LexiconReconstruction {
        recipes: Vec::with_capacity(graph.modules.len()),
        ..LexiconReconstruction::default()
    };
    resolve_graph_lexicons_inner(&graph, true, Some(&mut reconstruction), |idx, lexicon| {
        let chunks = &graph.modules[idx].scan.chunks;
        let filtered = if chunks.is_empty() {
            Lexicon::empty()
        } else {
            lexicon.imported.filter_for_chunks(chunks)
        };
        outputs.push((filtered, lexicon.chunk_deltas));
    })?;
    let reconstruction = Arc::new(reconstruction);
    Ok(graph
        .modules
        .into_iter()
        .zip(outputs)
        .enumerate()
        .map(
            |(module, (source, (filtered, chunk_deltas)))| PlannedModuleLexicon {
                path: source.path,
                scan: source.scan,
                filtered,
                chunk_deltas,
                module,
                reconstruction: Arc::clone(&reconstruction),
            },
        )
        .collect())
}

/// Resolve imported/exported lexicons across `graph` using compact per-module local
/// delta lexicons and transitive dependency bitsets.
///
/// When `keep_module_outputs` is `false`, returns an empty `Vec` while evicting
/// parent exported lexicons as soon as their last direct importer finishes.
pub fn resolve_graph_lexicons(
    graph: &ResolvedSourceGraph,
    keep_module_outputs: bool,
) -> Result<Vec<ResolvedModuleLexicon>, GraphLexiconError> {
    let mut outputs = if keep_module_outputs {
        Vec::with_capacity(graph.modules.len())
    } else {
        Vec::new()
    };
    resolve_graph_lexicons_inner(graph, keep_module_outputs, None, |_, lexicon| {
        outputs.push(lexicon);
    })?;
    Ok(outputs)
}

fn resolve_graph_lexicons_inner(
    graph: &ResolvedSourceGraph,
    keep_module_outputs: bool,
    mut reconstruction: Option<&mut LexiconReconstruction>,
    mut output: impl FnMut(usize, ResolvedModuleLexicon),
) -> Result<(), GraphLexiconError> {
    use crate::adapt::adapt_lexicon_cow_delta_with_fixity;

    let n = graph.modules.len();
    let mut path_to_idx: HashMap<&Path, usize> = HashMap::with_capacity(n);
    for (idx, m) in graph.modules.iter().enumerate() {
        path_to_idx.insert(m.canonical_path.as_path(), idx);
    }
    let mut importer_counts = vec![0usize; n];
    let mut dep_indices: Vec<Vec<usize>> = Vec::with_capacity(n);
    for m in &graph.modules {
        let mut deps = Vec::with_capacity(m.imports.len());
        for dep in &m.imports {
            if let Some(&di) = path_to_idx.get(dep.as_path()) {
                importer_counts[di] += 1;
                deps.push(di);
            }
        }
        dep_indices.push(deps);
    }

    let builtins = Arc::new(Lexicon::builtins());
    let mut syntax = crate::lexicon::SyntaxBudget::new();
    syntax
        .charge(&builtins)
        .expect("built-in syntax fits the grammar limits");
    let mut exported_lexicons: Vec<Option<Arc<Lexicon>>> = vec![None; n];
    // Sparse bitset over modules that introduce a non-empty local syntax delta.
    let mut local_deltas: Vec<Lexicon> = Vec::new();
    let mut local_delta_modules: Vec<usize> = Vec::new();
    let mut exported_bits: Vec<Vec<u64>> = vec![Vec::new(); n];

    for (idx, module) in graph.modules.iter().enumerate() {
        let deps = &dep_indices[idx];
        let mut present: Vec<(usize, Arc<Lexicon>)> = Vec::with_capacity(deps.len());
        for &di in deps {
            let rem = &mut importer_counts[di];
            *rem = rem.saturating_sub(1);
            let arc = if *rem == 0 {
                exported_lexicons[di].take()
            } else {
                exported_lexicons[di].clone()
            };
            if let Some(a) = arc {
                present.push((di, a));
            }
        }

        let word_len = local_deltas.len().div_ceil(64);
        let mut cur_bits = vec![0u64; word_len];
        let mut recipe = LexiconRecipe::default();
        let imported_arc = if present.is_empty() {
            Arc::clone(&builtins)
        } else if present.len() == 1 {
            let (di, arc) = present.pop().expect("single dep");
            recipe.seed = Some(di);
            let src = &exported_bits[di];
            cur_bits[..src.len()].copy_from_slice(src);
            arc
        } else {
            // Seed from the direct import carrying the largest transitive delta count
            // and batch-merge ONLY the ancestor local deltas absent from that seed.
            let mut best_pos = 0usize;
            let mut best_pop = 0u32;
            for (pos, (di, _)) in present.iter().enumerate() {
                let src = &exported_bits[*di];
                let mut pop = 0u32;
                for (w, &bits) in src.iter().enumerate() {
                    cur_bits[w] |= bits;
                    pop += bits.count_ones();
                }
                if pop > best_pop {
                    best_pop = pop;
                    best_pos = pos;
                }
            }
            let (best_di, seed_arc) = present.swap_remove(best_pos);
            recipe.seed = Some(best_di);
            let seed_bits = &exported_bits[best_di];
            let mut missing_deltas: Vec<&Lexicon> = Vec::new();
            for (w, &union_word) in cur_bits.iter().enumerate() {
                let seed_word = seed_bits.get(w).copied().unwrap_or(0);
                let mut diff = union_word & !seed_word;
                while diff != 0 {
                    let tz = diff.trailing_zeros() as usize;
                    let delta_id = w * 64 + tz;
                    missing_deltas.push(&local_deltas[delta_id]);
                    if reconstruction.is_some() {
                        recipe.extra_imports.push(delta_id);
                    }
                    diff &= diff - 1;
                }
            }
            drop(present);
            if missing_deltas.is_empty() {
                seed_arc
            } else {
                let mut imported = Arc::try_unwrap(seed_arc).unwrap_or_else(|arc| (*arc).clone());
                if let Err(mut error) = imported.merge_from_many(&missing_deltas) {
                    let conflict = resolve_import_conflict(
                        graph,
                        &local_deltas,
                        &local_delta_modules,
                        &cur_bits,
                        seed_bits,
                        &imported,
                        &mut error,
                    );
                    return Err(GraphLexiconError::Import {
                        path: module.path.clone(),
                        error,
                        conflict: Box::new(conflict),
                    });
                }
                Arc::new(imported)
            }
        };

        let mut exported_opt: Option<Lexicon> = None;
        let mut chunk_deltas: Vec<(usize, Lexicon)> = Vec::new();
        let mut combined_local: Option<Lexicon> = None;
        let need_local_delta = importer_counts[idx] > 0;
        for (cidx, chunk) in module.scan.chunks.iter().enumerate() {
            let fixity = module.scan.chunk_fixities.get(cidx).copied().flatten();
            let chunk_loc = || chunk.first().map(|t| Box::new(t.location.clone()));
            if let Some(delta) =
                adapt_lexicon_cow_delta_with_fixity(&imported_arc, &mut exported_opt, chunk, fixity)
                    .map_err(|error| {
                        let location = chunk_loc();
                        let current_lex = exported_opt.as_ref().unwrap_or(&imported_arc);
                        let conflict = resolve_adapt_conflict(
                            graph,
                            module,
                            cidx,
                            location.as_deref(),
                            &local_deltas,
                            &local_delta_modules,
                            &cur_bits,
                            current_lex,
                            &error,
                        );
                        GraphLexiconError::Adapt {
                            path: module.path.clone(),
                            location,
                            error: Box::new(error),
                            conflict,
                        }
                    })?
            {
                syntax
                    .charge(&delta)
                    .map_err(|limit| GraphLexiconError::Adapt {
                        path: module.path.clone(),
                        location: chunk_loc(),
                        error: Box::new(crate::adapt::SyntaxAdaptError::ResourceLimit(limit)),
                        conflict: None,
                    })?;
                if need_local_delta {
                    if let Some(ref mut acc) = combined_local {
                        acc.merge_from(&delta).map_err(|error| {
                            let location = chunk_loc();
                            let adapt_err = crate::adapt::SyntaxAdaptError::Conflict(error);
                            let conflict = resolve_adapt_conflict(
                                graph,
                                module,
                                cidx,
                                location.as_deref(),
                                &local_deltas,
                                &local_delta_modules,
                                &cur_bits,
                                acc,
                                &adapt_err,
                            );
                            GraphLexiconError::Adapt {
                                path: module.path.clone(),
                                location,
                                error: Box::new(adapt_err),
                                conflict,
                            }
                        })?;
                    } else if keep_module_outputs {
                        combined_local = Some(delta.clone());
                    } else {
                        combined_local = Some(delta);
                        continue;
                    }
                }
                if keep_module_outputs {
                    chunk_deltas.push((cidx, delta));
                }
            }
        }

        if need_local_delta {
            if let Some(local_delta) = combined_local {
                let bit_id = local_deltas.len();
                local_deltas.push(local_delta);
                local_delta_modules.push(idx);
                recipe.local = Some(bit_id);
                let w = bit_id / 64;
                if cur_bits.len() <= w {
                    cur_bits.resize(w + 1, 0);
                }
                cur_bits[w] |= 1u64 << (bit_id % 64);
            }
            exported_bits[idx] = cur_bits;
            exported_lexicons[idx] = Some(match exported_opt {
                Some(exp) => Arc::new(exp),
                None => Arc::clone(&imported_arc),
            });
        }

        if let Some(ref mut reconstruction) = reconstruction {
            reconstruction.recipes.push(recipe);
        }
        if keep_module_outputs {
            output(
                idx,
                ResolvedModuleLexicon {
                    imported: imported_arc,
                    chunk_deltas,
                },
            );
        }
    }

    if let Some(reconstruction) = reconstruction {
        reconstruction.local_deltas = local_deltas;
    }
    Ok(())
}

/// Parse all formal block chunks in a module using a pre-resolved `imported` lexicon
/// and its validated `chunk_deltas` (without re-running `adapt_lexicon_*`), filtering
/// the compiled Earley grammar to entries whose required literal tokens occur in
/// `chunks` and falling back to the unfiltered lexicon on ordinary syntax errors
/// (`R15-G7-P1-5`, `R15-G7-P2-6`).
pub fn parse_module_chunks_with_deltas(
    chunks: &[Vec<crate::location::Located<crate::token::Token>>],
    imported: &crate::lexicon::Lexicon,
    chunk_deltas: &[(usize, crate::lexicon::Lexicon)],
) -> Result<Vec<crate::abstract_ast::Block>, (usize, crate::concrete::ParseChunkError)> {
    // Public callers may supply lexicons not produced by the graph resolver.
    // Validate those before filtering or expanding any of their surfaces.
    use crate::concrete::ParseChunkError;
    for (idx, chunk) in chunks.iter().enumerate() {
        crate::limits::BLOCK_TOKENS
            .check(chunk.len())
            .map_err(|e| (idx, ParseChunkError::ResourceLimit(e)))?;
    }
    let mut syntax = crate::lexicon::SyntaxBudget::new();
    syntax
        .charge(imported)
        .map_err(|e| (0, ParseChunkError::ResourceLimit(e)))?;
    let mut last = 0;
    for (idx, delta) in chunk_deltas {
        if *idx < last || *idx >= chunks.len() {
            return Err((
                *idx,
                ParseChunkError::InvalidSyntax("invalid or out-of-order syntax delta".into()),
            ));
        }
        last = *idx;
        syntax
            .charge(delta)
            .map_err(|e| (*idx, ParseChunkError::ResourceLimit(e)))?;
    }
    // Validate even surfaces absent from this input. The graph resolver already
    // does this for its own deltas, but callers of this public API need not.
    imported
        .validate_deltas(chunk_deltas)
        .map_err(|(idx, err)| (idx, ParseChunkError::InvalidSyntax(err.to_string())))?;
    parse_module_chunks_from_filtered(
        chunks,
        imported.filter_for_chunks(chunks),
        chunk_deltas,
        || imported.clone(),
    )
}

fn parse_module_chunks_from_filtered(
    chunks: &[Vec<crate::location::Located<crate::token::Token>>],
    filtered_lex: Lexicon,
    chunk_deltas: &[(usize, Lexicon)],
    unfiltered: impl Fn() -> Lexicon,
) -> Result<Vec<crate::abstract_ast::Block>, (usize, crate::concrete::ParseChunkError)> {
    parse_module_chunks_observed(
        &mut None,
        chunks,
        filtered_lex,
        chunk_deltas,
        unfiltered,
        |_| true,
    )
}

fn parse_module_chunks_observed(
    ambiguity: &mut Option<std::ops::Range<usize>>,
    chunks: &[Vec<crate::location::Located<crate::token::Token>>],
    mut filtered_lex: Lexicon,
    chunk_deltas: &[(usize, Lexicon)],
    unfiltered: impl Fn() -> Lexicon,
    include: impl Fn(usize) -> bool,
) -> Result<Vec<crate::abstract_ast::Block>, (usize, crate::concrete::ParseChunkError)> {
    use crate::concrete::{FelixParser, ParseChunkError};
    use crate::limits::{MODULE_GRAMMAR, MODULE_WORK};

    // Diagnostic fallback and all syntax changes share the module budgets.
    let mut builds = MODULE_GRAMMAR.budget();
    let mut work = MODULE_WORK.budget();
    let mut remaining_tokens: usize = chunks.iter().map(Vec::len).sum();
    let mut parser = None;
    let mut delta_pos = 0usize;
    let mut blocks = Vec::with_capacity(chunks.len());

    for (idx, chunk) in chunks.iter().enumerate() {
        while delta_pos < chunk_deltas.len() && chunk_deltas[delta_pos].0 == idx {
            let delta = &chunk_deltas[delta_pos].1;
            delta_pos += 1;
            work.consume(remaining_tokens)
                .map_err(|e| (idx, ParseChunkError::ResourceLimit(e)))?;
            let relevant = delta.filter_for_chunks(&chunks[idx..]);
            if !relevant.is_empty() {
                filtered_lex
                    .merge_from(&relevant)
                    .map_err(|err| (idx, ParseChunkError::InvalidSyntax(err.to_string())))?;
                parser = None;
            }
        }
        remaining_tokens -= chunk.len();
        if !include(idx) {
            continue;
        }
        let active_parser =
            parser.get_or_insert_with(|| FelixParser::build(&filtered_lex, &mut builds));
        match active_parser.parse_with_budget(chunk, &mut work) {
            Ok(block) => blocks.push(block),
            Err(e @ ParseChunkError::ResourceLimit(_)) => return Err((idx, e)),
            Err(_) => {
                // Rebuild the exact unfiltered lexicon up to `idx` so diagnostics
                // match the full grammar verbatim.
                let mut full_lex = unfiltered();
                for (d_idx, delta) in chunk_deltas {
                    if *d_idx > idx {
                        break;
                    }
                    full_lex
                        .merge_from(delta)
                        .map_err(|err| (*d_idx, ParseChunkError::InvalidSyntax(err.to_string())))?;
                }
                let full_parser = FelixParser::build(&full_lex, &mut builds);
                let block = full_parser
                    .parse_observed(chunk, &mut work, ambiguity)
                    .map_err(|e| (idx, e))?;
                blocks.push(block);
                filtered_lex = full_lex;
                parser = Some(full_parser);
            }
        }
    }
    Ok(blocks)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tests::temp_root;

    fn lexicon_fixture(path: &str, imports: &[&str], text: &str) -> ResolvedModule {
        ResolvedModule {
            path: path.into(),
            canonical_path: path.into(),
            logical_path: None,
            is_prelude: false,
            imports: imports.iter().map(PathBuf::from).collect(),
            source_bytes: text.as_bytes().to_vec(),
            scan: scan_complete_verification_text(SourceDescriptor::new(path), text).unwrap(),
        }
    }

    #[test]
    fn resource_limits_do_not_retry_with_a_larger_grammar() {
        use crate::limits::SYNTAX_ENTRIES;
        let mut lexicon = Lexicon::empty();
        lexicon.struct_funs = (0..=SYNTAX_ENTRIES.limit)
            .map(|i| crate::StructSymbol(format!("field{i}")))
            .collect();
        let result = parse_module_chunks_from_filtered(&[vec![]], lexicon, &[], || {
            panic!("resource exhaustion must bypass diagnostic fallback")
        });
        assert!(matches!(
            result,
            Err((0, crate::ParseChunkError::ResourceLimit(SYNTAX_ENTRIES)))
        ));
    }

    #[test]
    fn compact_lexicon_preserves_diamond_import_order_and_parse_diagnostics() {
        let graph = ResolvedSourceGraph {
            modules: vec![
                lexicon_fixture(
                    "base.tex",
                    &[],
                    r"\begin{definition}\label{base}
                    %! infixl 1
                    $x \baseop y = x$.
                    \end{definition}",
                ),
                lexicon_fixture(
                    "left.tex",
                    &["base.tex"],
                    r"\begin{definition}\label{left}
                    %! infixl 1
                    $x \leftop y = x \baseop y$.
                    \end{definition}",
                ),
                lexicon_fixture(
                    "right.tex",
                    &["base.tex"],
                    r"\begin{definition}\label{right}
                    %! infixl 1
                    $x \rightop y = x \baseop y$.
                    \end{definition}",
                ),
                lexicon_fixture(
                    "join.tex",
                    &["right.tex", "left.tex"],
                    r"\begin{definition}\label{combined}
                    %! infixl 1
                    $x \joinop y = x \leftop y$.
                    \end{definition}",
                ),
                lexicon_fixture(
                    "broken.tex",
                    &["join.tex"],
                    r"\begin{proposition}\label{broken}
                    $x \joinop y = \unknownoperation$.
                    \end{proposition}",
                ),
            ],
        };
        let baseline = resolve_graph_lexicons(&graph, true).unwrap();
        let planned = plan_graph_lexicons(graph).unwrap();
        for (index, (plan, full)) in planned.iter().zip(&baseline).enumerate() {
            assert_eq!(&plan.reconstruction.imported(index), full.imported.as_ref());
            if index + 1 != planned.len() {
                let previous = parse_module_chunks_with_deltas(
                    &plan.scan().chunks,
                    &full.imported,
                    &full.chunk_deltas,
                )
                .unwrap();
                assert_eq!(plan.parse_chunks().unwrap(), previous);
            }
        }
        let plan = planned.last().unwrap();
        let baseline = baseline.last().unwrap();
        let (expected_index, expected) = parse_module_chunks_with_deltas(
            &plan.scan().chunks,
            &baseline.imported,
            &baseline.chunk_deltas,
        )
        .unwrap_err();
        let (actual_index, actual) = plan.parse_chunks().unwrap_err();
        assert_eq!(actual_index, expected_index);
        let crate::concrete::ParseChunkError::NoParse(expected) = expected else {
            panic!("expected a syntax error from the unfiltered lexicon")
        };
        let crate::concrete::ParseChunkError::NoParse(actual) = actual else {
            panic!("expected the compact plan to report the same syntax error")
        };
        assert_eq!(actual, expected);
    }

    #[test]
    fn compact_plan_checks_conflicts_even_when_the_surface_is_unused() {
        let graph = ResolvedSourceGraph {
            modules: vec![
                lexicon_fixture(
                    "first.tex",
                    &[],
                    r"\begin{definition}\label{first}
                    %! infixl 1
                    $x \sharedop y = x$.
                    \end{definition}",
                ),
                lexicon_fixture(
                    "second.tex",
                    &[],
                    r"\begin{definition}\label{second}
                    %! infixl 1
                    $x \sharedop y = y$.
                    \end{definition}",
                ),
                lexicon_fixture("join.tex", &["first.tex", "second.tex"], ""),
            ],
        };
        let baseline = resolve_graph_lexicons(&graph, true).unwrap_err();
        let planned = plan_graph_lexicons(graph).unwrap_err();
        match (baseline, planned) {
            (
                GraphLexiconError::Import {
                    path: a, error: x, ..
                },
                GraphLexiconError::Import {
                    path: b, error: y, ..
                },
            ) => {
                assert_eq!(a, b);
                assert_eq!(x, y);
            }
            errors => panic!("expected the same import conflict, got {errors:?}"),
        }
    }

    #[test]
    fn source_handle_rejects_non_files_and_changed_inputs() {
        let root = temp_root();
        let dir = root.0.canonicalize().unwrap();
        assert!(SourceFile::open(&dir).is_err());
        let path = dir.join("entry.tex");
        std::fs::write(&path, "initial").unwrap();
        let canon = path.canonicalize().unwrap();
        let opened = SourceFile::open(&canon).unwrap();
        match std::fs::write(&path, "longer contents") {
            Ok(()) => assert!(opened.read().is_err()),
            Err(err) if cfg!(windows) && err.raw_os_error() == Some(32) => {
                assert_eq!(opened.read().unwrap(), "initial")
            }
            Err(e) => panic!("{e}"),
        }
        #[cfg(unix)]
        {
            let alias = dir.join("alias.tex");
            std::os::unix::fs::symlink(&path, &alias).unwrap();
            assert!(SourceFile::open(&alias).is_err());
            assert!(SourceFile::open(&alias.canonicalize().unwrap()).is_ok());
        }
    }

    #[test]
    fn graph_limits_count_the_prelude_and_shared_modules_once() {
        let temp = temp_root();
        let root = &temp.0;
        let main = root.join("main.tex");
        let imports = "\\import{left}\n\\import{right}\n\\import{left.tex}\n";
        let edge = "\\import{shared}\n";
        let claim = "\\begin{theorem}\\label{shared} $x = x$. \\end{theorem}\n";
        std::fs::write(&main, imports).unwrap();
        std::fs::write(root.join("prelude.tex"), "%\n").unwrap();
        std::fs::write(root.join("left.tex"), edge).unwrap();
        std::fs::write(root.join("right.tex"), edge).unwrap();
        std::fs::write(root.join("shared.tex"), claim).unwrap();

        let scan =
            scan_complete_verification_text(SourceDescriptor::new("shared.tex"), claim).unwrap();
        let exact = SourceGraphLimits {
            modules: 5,
            module_bytes: claim.len(),
            total_bytes: imports.len() + 2 * edge.len() + claim.len() + 2,
            imports: 5,
            chunks: 1,
            tokens: scan.chunks[0].len(),
        };
        let graph = resolve_source_graph_with_limits(&main, exact).unwrap();
        assert_eq!(graph.modules.len(), 5);
        assert!(graph.modules[0].is_prelude);
        assert_eq!(graph.modules[1].source_bytes, claim.as_bytes());
        let dependencies: Vec<_> = graph.modules[4]
            .imports
            .iter()
            .map(|p| p.file_name().unwrap().to_str().unwrap())
            .collect();
        assert_eq!(dependencies, ["prelude.tex", "left.tex", "right.tex"]);

        let reject = |resource: &str, tighten: fn(&mut SourceGraphLimits)| {
            let mut limits = exact;
            tighten(&mut limits);
            let error = resolve_source_graph_with_root_and_limits(&main, root, limits).unwrap_err();
            assert!(
                matches!(&error, SourceGraphError::ResourceLimit(hit) if hit.resource == resource),
                "expected {resource}, got {error:?}"
            );
        };
        reject("source graph modules", |l| l.modules -= 1);
        reject("source module bytes", |l| l.module_bytes -= 1);
        reject("source graph bytes", |l| l.total_bytes -= 1);
        reject("source graph imports", |l| l.imports -= 1);
        reject("source graph chunks", |l| l.chunks -= 1);
        reject("source graph tokens", |l| l.tokens -= 1);
    }

    #[test]
    fn graph_prefetch_errors_preserve_dfs_order_and_budget() {
        let temp = temp_root();
        let main = temp.0.join("main.tex");
        let first = temp.0.join("first.tex");
        let imports = "\\import{first}\n\\import{missing}\n";
        std::fs::write(&main, imports).unwrap();
        std::fs::write(&first, [0xff]).unwrap();
        // A failed lookup may cancel prefetch before the first module is read.
        // DFS must still honor the same admission limits in either schedule.
        let mut limits = SourceGraphLimits {
            modules: 2,
            total_bytes: imports.len() + 1,
            ..SourceGraphLimits::default()
        };
        let error = resolve_source_graph_with_limits(&main, limits).unwrap_err();
        assert!(matches!(
            error, SourceGraphError::Io { path, .. } if path == std::fs::canonicalize(&first).unwrap()
        ));
        limits.total_bytes -= 1;
        let error = resolve_source_graph_with_limits(&main, limits).unwrap_err();
        assert!(matches!(
            error,
            SourceGraphError::ResourceLimit(ResourceLimit {
                resource: "source graph bytes",
                ..
            })
        ));
    }

    #[test]
    fn speculative_limits_cannot_mask_an_earlier_dfs_error() {
        let temp = temp_root();
        let root = &temp.0;
        let main = root.join("main.tex");
        let large = root.join("large.tex");
        let first = root.join("first.tex");
        let bad = root.join("bad.tex");
        std::fs::write(&large, [b' '; 65]).unwrap();
        std::fs::write(&first, r"\import{bad}").unwrap();
        std::fs::write(&bad, r"\begin{theorem}").unwrap();
        let limits = SourceGraphLimits {
            module_bytes: 64,
            ..SourceGraphLimits::default()
        };
        let error = |imports, limits| {
            std::fs::write(&main, imports).unwrap();
            resolve_source_graph_with_root_and_limits(&main, root, limits).unwrap_err()
        };

        // A cycle is detected only in DFS. The worker handling the later
        // oversized file is guaranteed to encounter its limit first.
        assert_eq!(
            error("\\import{main}\n\\import{large}", limits),
            error("\\import{main}", limits)
        );
        let expected_scan = error("\\import{first}", limits);
        assert!(matches!(&expected_scan, SourceGraphError::Scan { path, .. }
            if path == &bad.canonicalize().unwrap()));
        assert_eq!(
            error("\\import{first}\n\\import{large}", limits),
            expected_scan
        );
        let expected_limit = error("\\import{large}", limits);
        assert!(matches!(
            &expected_limit,
            SourceGraphError::ResourceLimit(ResourceLimit {
                resource: "source module bytes",
                limit: 64
            })
        ));
        assert_eq!(
            error("\\import{large}\n\\import{first}", limits),
            expected_limit
        );

        // Give DFS exactly enough modules or bytes to reach the scan error.
        // Any reservations for later siblings must have been discarded.
        let imports = "\\import{first}\n\\import{large}\n\\import{bad}";
        for budget in [
            SourceGraphLimits {
                modules: 3,
                ..SourceGraphLimits::default()
            },
            SourceGraphLimits {
                total_bytes: imports.len() + r"\import{bad}".len() + r"\begin{theorem}".len(),
                ..SourceGraphLimits::default()
            },
        ] {
            assert_eq!(error(imports, budget), expected_scan);
        }
    }

    #[test]
    fn prefetch_does_not_charge_prohibited_prelude_imports() {
        let temp = temp_root();
        let prelude = temp.0.join("prelude.tex");
        let main = temp.0.join("main.tex");
        std::fs::write(&prelude, r"\import{unreachable.tex}").unwrap();
        std::fs::write(&main, "").unwrap();
        std::fs::write(temp.0.join("unreachable.tex"), "").unwrap();
        for (root, modules) in [(&main, 2), (&prelude, 1)] {
            let limits = SourceGraphLimits {
                modules,
                ..SourceGraphLimits::default()
            };
            assert!(matches!(
                resolve_source_graph_with_limits(root, limits),
                Err(SourceGraphError::InvalidImport { .. })
            ));
        }
    }

    #[test]
    fn graph_rejects_oversized_files_before_reading_or_scanning() {
        let temp = temp_root();
        let main = temp.0.join("main.tex");
        // Invalid UTF-8 would give an I/O error if the resolver read the file.
        std::fs::write(&main, [0xff]).unwrap();
        let file = std::fs::OpenOptions::new().write(true).open(&main).unwrap();
        file.set_len(SourceGraphLimits::default().module_bytes as u64 + 1)
            .unwrap();
        drop(file);
        let error = resolve_source_graph(&main).unwrap_err();
        assert!(matches!(
            error,
            SourceGraphError::ResourceLimit(ResourceLimit {
                resource: "source module bytes",
                ..
            })
        ));
    }

    #[test]
    fn extensionless_imports_use_local_and_sibling_fallbacks() {
        let temp = temp_root();
        let root = &temp.0;
        let mount = root.join("library");
        let sub = mount.join("sub");
        let sibling = root.join("support");
        std::fs::create_dir_all(&sub).unwrap();
        std::fs::create_dir(&sibling).unwrap();
        std::fs::write(mount.join("prelude.tex"), "").unwrap();
        std::fs::write(sub.join("helper.tex"), "").unwrap();
        std::fs::write(sibling.join("shared.tex"), "").unwrap();
        let main = sub.join("main.tex");
        std::fs::write(&main, "\\import{helper}\n\\import{support/shared}\n").unwrap();

        let graph = resolve_source_graph(&main).unwrap();
        assert_eq!(graph.modules.len(), 4);
        let local_path = std::fs::canonicalize(sub.join("helper.tex")).unwrap();
        let sibling_path = std::fs::canonicalize(sibling.join("shared.tex")).unwrap();
        assert!(graph
            .modules
            .iter()
            .any(|module| module.canonical_path == local_path));
        assert!(graph
            .modules
            .iter()
            .any(|module| module.canonical_path == sibling_path));

        std::fs::write(
            &main,
            "\\import{helper.tex}\n\\import{support/shared.tex}\n",
        )
        .unwrap();
        let explicit = resolve_source_graph(&main).unwrap();
        assert_eq!(
            graph
                .modules
                .iter()
                .map(|module| &module.canonical_path)
                .collect::<Vec<_>>(),
            explicit
                .modules
                .iter()
                .map(|module| &module.canonical_path)
                .collect::<Vec<_>>()
        );
    }

    #[test]
    fn h11_import_security_relative_normalization_and_prelude_import_chain() {
        let temp = temp_root();
        let root = &temp.0;

        let workspace = root.join("workspace");
        let sub = workspace.join("sub");
        std::fs::create_dir_all(&sub).unwrap();
        std::fs::write(root.join("secret.tex"), "").unwrap();
        std::fs::write(workspace.join("base.tex"), "").unwrap();
        // Haskell `PreludeImportNotSupported` (`R16-G6-P2-1`): `prelude.tex` with `\import` is rejected.
        std::fs::write(workspace.join("prelude.tex"), "\\import{base.tex}\n").unwrap();
        let main = sub.join("main.tex");
        std::fs::write(&main, "").unwrap();
        let prelude_imp_err = resolve_source_graph_with_root(&main, &workspace)
            .expect_err("prelude.tex containing \\import must be rejected");
        assert!(matches!(
            prelude_imp_err,
            SourceGraphError::InvalidImport { .. }
        ));
        std::fs::write(workspace.join("prelude.tex"), "").unwrap();
        std::fs::write(workspace.join("shared.tex"), "").unwrap();
        std::fs::write(sub.join("helper.tex"), "").unwrap();

        // Positive: `./helper.tex` and `../shared.tex` staying inside workspace succeed on Windows too.
        std::fs::write(&main, "\\import{./helper.tex}\n\\import{../shared.tex}\n").unwrap();
        let graph = resolve_source_graph_with_root(&main, &workspace).unwrap();
        assert_eq!(graph.modules.len(), 4);

        // Negative: absolute paths, UNC shares, Windows drive prefixes, empty import, and root escapes fail.
        for bad_imp in [
            "/etc/passwd",
            r"\\attacker\share\a.tex",
            r"C:\Windows\win.ini",
            "../../secret.tex",
            "",
            "   ",
        ] {
            let bad = sub.join("bad.tex");
            std::fs::write(&bad, format!("\\import{{{bad_imp}}}\n")).unwrap();
            let err = resolve_source_graph_with_root(&bad, &workspace)
                .expect_err(&format!("import `{bad_imp}` must be rejected"));
            assert!(
                matches!(
                    err,
                    SourceGraphError::InvalidImport { .. } | SourceGraphError::Scan { .. }
                ),
                "unexpected error for `{bad_imp}`: {err:?}"
            );
        }

        // From `workspace/bad_root.tex`, `../secret.tex` genuinely escapes `workspace` (`InvalidImport`).
        let bad_root = workspace.join("bad_root.tex");
        std::fs::write(&bad_root, "\\import{../secret.tex}\n").unwrap();
        let root_escape_err = resolve_source_graph_with_root(&bad_root, &workspace)
            .expect_err("root-level ../secret.tex must be rejected as InvalidImport");
        assert!(
            matches!(root_escape_err, SourceGraphError::InvalidImport { .. }),
            "expected InvalidImport for root-level ../secret.tex, got {root_escape_err:?}"
        );

        // R19 G2-P3-3: from `workspace/sub/bad.tex`, `../secret.tex` resolves inside `workspace`
        // (`workspace/secret.tex`, missing on disk) -> `Io` (not misclassified as root-escape
        // `InvalidImport`, and must NOT resolve to the out-of-root `root/secret.tex`).
        let missing_in_root = sub.join("bad.tex");
        std::fs::write(&missing_in_root, "\\import{../secret.tex}\n").unwrap();
        let missing_err = resolve_source_graph_with_root(&missing_in_root, &workspace)
            .expect_err("missing in-root ../secret.tex must fail");
        assert!(
            matches!(missing_err, SourceGraphError::Io { .. }),
            "missing in-root ../secret.tex should report Io, got {missing_err:?}"
        );

        // Genuine explicit cycle: `shared.tex` importing `sub/helper.tex` while `helper.tex` imports `shared.tex`.
        std::fs::write(workspace.join("shared.tex"), "\\import{sub/helper.tex}\n").unwrap();
        std::fs::write(sub.join("helper.tex"), "\\import{shared.tex}\n").unwrap();
        let err = resolve_source_graph_with_root(&main, &workspace).unwrap_err();
        assert!(matches!(err, SourceGraphError::ImportCycle(_)));
    }

    #[test]
    fn r16_g2_subdir_root_and_haskell_prose_parity() {
        use crate::scan::scan_complete_verification_text;
        use crate::SourceDescriptor;

        // 1. Haskell `Scan.hs` parity: arbitrary LaTeX prose, macros, and math commentary
        //    outside formal environments are skipped without rejecting valid LaTeX.
        let prose_src = "Recall $\\exp{x}$, $\\overset{?}{=}$, \\emph{note}, and \\footnote{ok}.\n\
\\begin{theorem}\\label{ok_t}\n$x = x$.\n\\end{theorem}\n";
        let scan =
            scan_complete_verification_text(SourceDescriptor::new("prose.tex"), prose_src).unwrap();
        assert_eq!(scan.chunks.len(), 1);

        // 2. Standalone subdirectory check: target inside `library/set/finite.tex` climbs to `library/prelude.tex`.
        let temp = temp_root();
        let base = &temp.0;
        let lib = base.join("library");
        let set_dir = lib.join("set");
        std::fs::create_dir_all(&set_dir).unwrap();
        std::fs::write(lib.join("prelude.tex"), "% root prelude\n").unwrap();
        std::fs::write(set_dir.join("cons.tex"), "% cons\n").unwrap();
        std::fs::write(set_dir.join("finite.tex"), "\\import{set/cons.tex}\n").unwrap();
        let graph = resolve_source_graph(&set_dir.join("finite.tex"))
            .expect("R16 subdir standalone check must climb to enclosing prelude.tex");
        assert_eq!(graph.modules.len(), 3);
    }

    #[test]
    fn r17_g2_nested_prose_linear_time_and_dual_prelude_precedence() {
        use crate::{scan_complete_verification_text, SourceDescriptor};

        // 1. Deeply nested prose math must scan linearly in O(N) time and O(N) memory.
        let k = 10_000usize;
        let nested_math = format!("{}{}", "$\\alpha\\text{".repeat(k), "}$".repeat(k));
        let t0 = std::time::Instant::now();
        let scan = scan_complete_verification_text(
            SourceDescriptor::new("nested_prose_math.tex"),
            &nested_math,
        )
        .expect("10k nested prose math must scan cleanly");
        assert!(scan.chunks.is_empty());
        assert!(
            t0.elapsed().as_secs() < 5,
            "nested prose math took {:?}, possible quadratic regression",
            t0.elapsed()
        );

        // 2. When BOTH `<root>/prelude.tex` and `<root>/library/prelude.tex` exist,
        //    resolving `<root>/library/foo.tex` must keep `<root>/library/prelude.tex`!
        let temp = temp_root();
        let base = &temp.0;
        let lib = base.join("library");
        let sub = lib.join("sub");
        std::fs::create_dir_all(&sub).unwrap();
        std::fs::write(base.join("prelude.tex"), "% outer prelude\n").unwrap();
        std::fs::write(lib.join("prelude.tex"), "% library prelude\n").unwrap();
        std::fs::write(sub.join("bar.tex"), "% bar\n").unwrap();
        std::fs::write(lib.join("foo.tex"), "\\import{sub/bar.tex}\n").unwrap();
        let graph = resolve_source_graph(&lib.join("foo.tex")).expect(
            "R17-G2-P3: library/foo.tex must resolve sub/bar.tex under library/prelude.tex",
        );
        assert_eq!(graph.modules.len(), 3);
        assert!(
            graph.modules[0].is_prelude
                && graph.modules[0]
                    .canonical_path
                    .ends_with(std::path::Path::new("library").join("prelude.tex")),
            "R17-G2-P3: must bind library/prelude.tex, got {:?}",
            graph.modules[0].canonical_path
        );
    }

    #[test]
    fn r18_g2_prose_linear_time_bounded_begin_and_windows_userprofile_root() {
        use crate::scan::scan_complete_verification_text;
        use crate::SourceDescriptor;

        // 1. 40,000 consecutive tokens inside prose must scan in O(N) (< 2s in Debug).
        let mut big_prose = String::with_capacity(320_000);
        big_prose.push('$');
        for _ in 0..40_000 {
            big_prose.push_str("\\alpha ");
        }
        big_prose.push_str("$\n");
        let t0 = std::time::Instant::now();
        let scan =
            scan_complete_verification_text(SourceDescriptor::new("big_prose.tex"), &big_prose)
                .expect("big prose must scan cleanly");
        assert!(scan.chunks.is_empty());
        assert!(
            t0.elapsed().as_secs() < 3,
            "40k prose tokens took {:?}, possible quadratic regression",
            t0.elapsed()
        );

        // 2. 40,000 unclosed `\begin{` inside prose must scan linearly.
        let mut unclosed_begin = String::with_capacity(400_000);
        unclosed_begin.push_str("$\\alpha");
        for _ in 0..40_000 {
            unclosed_begin.push_str(" \\begin{");
        }
        unclosed_begin.push_str("$\n");
        let t1 = std::time::Instant::now();
        let _ = scan_complete_verification_text(
            SourceDescriptor::new("unclosed_begin.tex"),
            &unclosed_begin,
        );
        assert!(
            t1.elapsed().as_secs() < 3,
            "40k unclosed \\begin{{ took {:?}, possible quadratic regression",
            t1.elapsed()
        );

        // 3. Windows verbatim prefix `\\?\` must be stripped before comparing ancestor paths.
        #[cfg(windows)]
        {
            assert!(
                path_starts_with_platform(
                    Path::new(r"\\?\C:\Fixture\base\proj\a.tex"),
                    Path::new(r"C:\Fixture\base"),
                ),
                "R18-G2-P1-2: verbatim path must match non-verbatim Windows ancestor"
            );
            assert!(
                path_starts_with_platform(
                    Path::new(r"c:\fixture\base\proj\a.tex"),
                    Path::new(r"\\?\C:\Fixture\base"),
                ),
                "R18-G2-P1-2: non-verbatim path must match verbatim Windows ancestor (case-insensitive)"
            );
            assert!(
                !path_starts_with_platform(
                    Path::new(r"\\?\C:\Fixture\base_other\a.tex"),
                    Path::new(r"C:\Fixture\base"),
                ),
                "R18-G2-P1-2: prefix check must respect path component boundaries"
            );
        }
    }

    #[test]
    fn import_conflict_provenance_tracks_exact_conflicting_entries_across_five_modules() {
        let def_foo_a =
            "\n\n\\begin{definition}\\label{foo_a}\n    $\\Foo{x} = x$.\n\\end{definition}";
        let def_foo_e =
            "\n\n\n\\begin{definition}\\label{foo_e}\n    $\\Foo{x} = x$.\n\\end{definition}";
        let graph = ResolvedSourceGraph {
            modules: vec![
                lexicon_fixture("a.tex", &[], def_foo_a),
                lexicon_fixture("b.tex", &[], def_foo_a),
                lexicon_fixture("c.tex", &[], def_foo_a),
                lexicon_fixture("d.tex", &[], def_foo_a),
                lexicon_fixture("e.tex", &[], def_foo_e),
                lexicon_fixture(
                    "join.tex",
                    &["a.tex", "b.tex", "c.tex", "d.tex", "e.tex"],
                    "",
                ),
            ],
        };

        let baseline = resolve_graph_lexicons(&graph, true).unwrap_err();
        let planned = plan_graph_lexicons(graph).unwrap_err();
        for err in [baseline, planned] {
            match err {
                GraphLexiconError::Import {
                    path,
                    error,
                    conflict,
                } => {
                    assert_eq!(path, PathBuf::from("join.tex"));
                    assert!(
                        error.existing.contains("foo_a"),
                        "expected existing foo_a, got: {}",
                        error.existing
                    );
                    assert!(
                        error.incoming.contains("foo_e"),
                        "expected incoming foo_e, got: {}",
                        error.incoming
                    );
                    let existing = conflict
                        .existing
                        .expect("must locate existing foo_a source");
                    let incoming = conflict
                        .incoming
                        .expect("must locate incoming foo_e source");
                    assert_eq!(existing.path, PathBuf::from("a.tex"));
                    assert_eq!(existing.location.line, 3);
                    assert_eq!(incoming.path, PathBuf::from("e.tex"));
                    assert_eq!(incoming.location.line, 4);
                }
                other => panic!("expected Import conflict, got {other:?}"),
            }
        }
    }

    #[test]
    fn import_conflict_provenance_is_independent_of_seed_heuristic() {
        // `e.tex` has more transitive dependencies than `a..d`, so `e.tex` is selected
        // as the internal `best_pop` seed, yet `existing` must still point to `a.tex`
        // (`foo_a`) and `incoming` to `e.tex` (`foo_e`).
        let def_foo_a = "\\begin{definition}\\label{foo_a}\n$\\Foo{x} = x$.\n\\end{definition}";
        let def_helper =
            "\\begin{definition}\\label{helper}\n$\\Helper{x} = x$.\n\\end{definition}";
        let def_foo_e = "\\begin{definition}\\label{foo_e}\n$\\Foo{x} = x$.\n\\end{definition}";
        let graph = ResolvedSourceGraph {
            modules: vec![
                lexicon_fixture("a.tex", &[], def_foo_a),
                lexicon_fixture("b.tex", &[], def_foo_a),
                lexicon_fixture("c.tex", &[], def_foo_a),
                lexicon_fixture("d.tex", &[], def_foo_a),
                lexicon_fixture("helper.tex", &[], def_helper),
                lexicon_fixture("e.tex", &["helper.tex"], def_foo_e),
                lexicon_fixture(
                    "join.tex",
                    &["a.tex", "b.tex", "c.tex", "d.tex", "e.tex"],
                    "",
                ),
            ],
        };
        let err = resolve_graph_lexicons(&graph, true).unwrap_err();
        let GraphLexiconError::Import {
            error, conflict, ..
        } = err
        else {
            panic!("expected Import conflict, got {err:?}");
        };
        assert!(
            error.existing.contains("foo_a"),
            "existing={}",
            error.existing
        );
        assert!(
            error.incoming.contains("foo_e"),
            "incoming={}",
            error.incoming
        );
        assert_eq!(
            conflict.existing.as_ref().map(|s| s.path.as_path()),
            Some(Path::new("a.tex"))
        );
        assert_eq!(
            conflict.incoming.as_ref().map(|s| s.path.as_path()),
            Some(Path::new("e.tex"))
        );
    }

    #[test]
    fn adapt_conflict_provenance_handles_same_module_and_cross_module_conflicts() {
        // 1. Same-module prefix conflict with an unrelated chunk before both conflicting chunks.
        let same_prefix = r"\begin{definition}\label{other}
    $\Other{x} = x$.
\end{definition}

\begin{definition}\label{foo_a}
    $\Foo{x} = x$.
\end{definition}

\begin{definition}\label{foo_b}
    $\Foo{x} = x$.
\end{definition}";
        let graph_same_prefix = ResolvedSourceGraph {
            modules: vec![lexicon_fixture("same.tex", &[], same_prefix)],
        };
        let err = resolve_graph_lexicons(&graph_same_prefix, true).unwrap_err();
        let GraphLexiconError::Adapt {
            path,
            location,
            error,
            conflict,
        } = err
        else {
            panic!("expected Adapt conflict, got {err:?}");
        };
        assert_eq!(path, PathBuf::from("same.tex"));
        assert!(matches!(
            *error,
            crate::adapt::SyntaxAdaptError::Conflict(_)
        ));
        let conflict = conflict.expect("conflict provenance must be present");
        let existing = conflict
            .existing
            .expect("earlier conflicting chunk in same module must be reported");
        let incoming = conflict
            .incoming
            .expect("later conflicting chunk in same module must be reported");
        assert_eq!(existing.path, PathBuf::from("same.tex"));
        assert_eq!(existing.location.line, 5);
        assert_eq!(incoming.path, PathBuf::from("same.tex"));
        assert_eq!(incoming.location.line, 9);
        assert_eq!(location.as_deref(), Some(&incoming.location));

        // 2. Same-module infix conflict with fixity pragmas (`FixityOnExistingSyntax`).
        let same_infix = r"\begin{definition}\label{op_a}
    %! infixl 1
    $x \myop y = x$.
\end{definition}

\begin{definition}\label{op_b}
    %! infixr 2
    $x \myop y = y$.
\end{definition}";
        let graph_same_infix = ResolvedSourceGraph {
            modules: vec![lexicon_fixture("same_infix.tex", &[], same_infix)],
        };
        let err = resolve_graph_lexicons(&graph_same_infix, true).unwrap_err();
        let GraphLexiconError::Adapt {
            error, conflict, ..
        } = err
        else {
            panic!("expected Adapt FixityOnExistingSyntax, got {err:?}");
        };
        assert!(matches!(
            *error,
            crate::adapt::SyntaxAdaptError::FixityOnExistingSyntax { .. }
        ));
        let conflict = conflict.expect("FixityOnExistingSyntax must carry conflict provenance");
        assert_eq!(
            conflict
                .existing
                .as_ref()
                .map(|s| (&s.path, s.location.line)),
            Some((&PathBuf::from("same_infix.tex"), 1))
        );
        assert_eq!(
            conflict
                .incoming
                .as_ref()
                .map(|s| (&s.path, s.location.line)),
            Some((&PathBuf::from("same_infix.tex"), 6))
        );

        // 3. Cross-module Adapt conflict: `a..d = foo_a`, `e` imports `a..d` and defines `foo_e`.
        let def_foo_a = "\\begin{definition}\\label{foo_a}\n$\\Foo{x} = x$.\n\\end{definition}";
        let def_foo_e = "\n\\begin{definition}\\label{foo_e}\n$\\Foo{x} = x$.\n\\end{definition}";
        let graph_cross_adapt = ResolvedSourceGraph {
            modules: vec![
                lexicon_fixture("a.tex", &[], def_foo_a),
                lexicon_fixture("b.tex", &[], def_foo_a),
                lexicon_fixture("c.tex", &[], def_foo_a),
                lexicon_fixture("d.tex", &[], def_foo_a),
                lexicon_fixture("e.tex", &["a.tex", "b.tex", "c.tex", "d.tex"], def_foo_e),
            ],
        };
        let err = resolve_graph_lexicons(&graph_cross_adapt, true).unwrap_err();
        let GraphLexiconError::Adapt { path, conflict, .. } = err else {
            panic!("expected Adapt conflict, got {err:?}");
        };
        assert_eq!(path, PathBuf::from("e.tex"));
        let conflict = conflict.expect("cross-module adapt conflict must carry provenance");
        assert_eq!(
            conflict
                .existing
                .as_ref()
                .map(|s| (&s.path, s.location.line)),
            Some((&PathBuf::from("a.tex"), 1))
        );
        assert_eq!(
            conflict
                .incoming
                .as_ref()
                .map(|s| (&s.path, s.location.line)),
            Some((&PathBuf::from("e.tex"), 2))
        );

        // 4. Non-conflict Adapt error (`MissingSyntaxPragma`) has `conflict: None`.
        let missing_pragma = r"\begin{definition}\label{nopragma}
    $x \nopragma y = x$.
\end{definition}";
        let graph_missing = ResolvedSourceGraph {
            modules: vec![lexicon_fixture("missing.tex", &[], missing_pragma)],
        };
        let err = resolve_graph_lexicons(&graph_missing, true).unwrap_err();
        let GraphLexiconError::Adapt {
            error, conflict, ..
        } = err
        else {
            panic!("expected Adapt MissingSyntaxPragma, got {err:?}");
        };
        assert!(matches!(
            *error,
            crate::adapt::SyntaxAdaptError::MissingSyntaxPragma { .. }
        ));
        assert!(conflict.is_none());
    }

    #[test]
    fn import_conflict_describes_typed_constant_type_difference() {
        let const_set = r"\begin{signature}\label{myconst}
    $\MyConst : \Set$.
\end{signature}";
        let const_prop = r"\begin{signature}\label{myconst}
    $\MyConst : \Prop$.
\end{signature}";
        let graph = ResolvedSourceGraph {
            modules: vec![
                lexicon_fixture("a.tex", &[], const_set),
                lexicon_fixture("b.tex", &[], const_prop),
                lexicon_fixture("join.tex", &["a.tex", "b.tex"], ""),
            ],
        };
        let err = resolve_graph_lexicons(&graph, true).unwrap_err();
        let GraphLexiconError::Import {
            error, conflict, ..
        } = err
        else {
            panic!("expected Import conflict, got {err:?}");
        };
        assert_eq!(error.existing, "constant `myconst` (type Set)");
        assert_eq!(error.incoming, "constant `myconst` (type Prop)");
        assert_eq!(
            conflict.existing.as_ref().map(|s| s.path.as_path()),
            Some(Path::new("a.tex"))
        );
        assert_eq!(
            conflict.incoming.as_ref().map(|s| s.path.as_path()),
            Some(Path::new("b.tex"))
        );

        // Also verify arrow-type formatting (right-associative vs parenthesized domain).
        let const_arrow_a = r"\begin{signature}\label{myfn}
    $\MyFn : (\Set \to \Prop) \to \Set$.
\end{signature}";
        let const_arrow_b = r"\begin{signature}\label{myfn}
    $\MyFn : \Set \to \Prop \to \Set$.
\end{signature}";
        let arrow_graph = ResolvedSourceGraph {
            modules: vec![
                lexicon_fixture("a.tex", &[], const_arrow_a),
                lexicon_fixture("b.tex", &[], const_arrow_b),
                lexicon_fixture("join.tex", &["a.tex", "b.tex"], ""),
            ],
        };
        let err = resolve_graph_lexicons(&arrow_graph, true).unwrap_err();
        let GraphLexiconError::Import {
            error, conflict, ..
        } = err
        else {
            panic!("expected Import conflict for arrow typed constants, got {err:?}");
        };
        assert_eq!(
            error.existing,
            "constant `myfn` (type (Set -> Prop) -> Set)"
        );
        assert_eq!(error.incoming, "constant `myfn` (type Set -> Prop -> Set)");
        assert_eq!(
            conflict.existing.as_ref().map(|s| s.path.as_path()),
            Some(Path::new("a.tex"))
        );
        assert_eq!(
            conflict.incoming.as_ref().map(|s| s.path.as_path()),
            Some(Path::new("b.tex"))
        );
    }

    #[test]
    fn import_conflict_distinguishes_entries_with_identical_display_descriptions() {
        // Two relations with the exact same label (`myrel`) and command (`\myrel`),
        // differing in parameter arity (`0` vs `1`), share the bare surface `_ \myrel _`
        // and format identically via `LexicalEntry::describe()` (`relation `myrel``).
        // Provenance must still distinguish `a.tex` vs `b.tex` by actual `LexicalEntry` identity.
        let rel_plain = r"\begin{definition}\label{myrel}
    $x \myrel y$ iff $x = y$.
\end{definition}";
        let rel_param = r"\begin{definition}\label{myrel}
    $x \myrel{k} y$ iff $x = y$.
\end{definition}";
        let graph = ResolvedSourceGraph {
            modules: vec![
                lexicon_fixture("a.tex", &[], rel_plain),
                lexicon_fixture("b.tex", &[], rel_param),
                lexicon_fixture("join.tex", &["a.tex", "b.tex"], ""),
            ],
        };
        let err = resolve_graph_lexicons(&graph, true).unwrap_err();
        let GraphLexiconError::Import {
            error, conflict, ..
        } = err
        else {
            panic!("expected Import conflict, got {err:?}");
        };
        assert_eq!(error.existing, error.incoming);
        assert_eq!(
            conflict.existing.as_ref().map(|s| s.path.as_path()),
            Some(Path::new("a.tex"))
        );
        assert_eq!(
            conflict.incoming.as_ref().map(|s| s.path.as_path()),
            Some(Path::new("b.tex"))
        );
    }
}
