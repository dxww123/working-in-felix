//! A private, replace-on-success search snapshot. Neither these files nor
//! their checksums are a source of proof authority.
use super::*;
use std::io::{self, Read, Write};
use std::sync::atomic::{AtomicUsize, Ordering};

// Private binary format shared by catalog.bin and observed.bin. Keep the
// user-facing JSONL protocol and cache directory stable across rebuilds.
const FORMAT: &[u8] = b"felix-search-v2\0";
const MAX_BYTES: usize = 192 << 20;
const MAX_LIST: usize = 500_000;
const MAX_STRING: usize = 2 << 20;
pub(super) const CATALOG: &str = "catalog.bin";
pub(super) const HISTORY: &str = "observed.bin";

pub(super) fn hash(bytes: impl AsRef<[u8]>) -> String {
    ContentHash::sha256(bytes.as_ref()).to_hex()
}

pub(super) fn snapshot(
    path: &str,
    source: &str,
    prelude: bool,
    imports: impl ExactSizeIterator<Item = impl AsRef<str>>,
) -> String {
    fn field(packet: &mut Vec<u8>, value: &str) {
        packet.extend_from_slice(&(value.len() as u64).to_le_bytes());
        packet.extend_from_slice(value.as_bytes());
    }
    let mut packet = Vec::from(b"felix-index-snapshot-v2\0".as_slice());
    field(&mut packet, path);
    packet.push(u8::from(prelude));
    // Unreadable drafts have no source digest. The digest of an empty file
    // is a present, nonempty hash and must remain distinguishable.
    packet.push(u8::from(!source.is_empty()));
    if !source.is_empty() {
        field(&mut packet, source);
    }
    packet.extend_from_slice(&(imports.len() as u64).to_le_bytes());
    for import in imports {
        field(&mut packet, import.as_ref());
    }
    hash(packet)
}

pub(super) fn library_of(path: &Path) -> Option<PathBuf> {
    let path = std::path::absolute(path).ok()?;
    for p in path.ancestors().skip(1) {
        if p.file_name().is_some_and(|name| name == "library")
            || p.join("prelude.tex").is_file()
            || p.join(".cache/felix-index-v1/catalog.bin").is_file()
        {
            return p.canonicalize().ok();
        }
    }
    None
}

pub(super) fn relative(root: &Path, path: &Path) -> Option<String> {
    let rel = path.strip_prefix(root).ok()?;
    let mut parts = Vec::new();
    for component in rel.components() {
        let std::path::Component::Normal(part) = component else {
            return None;
        };
        let text = part.to_str()?;
        if text.contains(['\\', ':']) {
            return None;
        }
        parts.push(text);
    }
    (!parts.is_empty()).then(|| parts.join("/"))
}

fn invalid() -> io::Error {
    io::Error::new(
        io::ErrorKind::InvalidData,
        "invalid or incompatible search snapshot",
    )
}

pub(super) fn plain(meta: &fs::Metadata) -> bool {
    #[cfg(windows)]
    {
        use std::os::windows::fs::MetadataExt;
        if meta.file_attributes() & 0x400 != 0 {
            return false;
        }
    }
    !meta.is_symlink()
}

/// Both directories are explicitly owned by the index protocol. No symlinks
/// are followed, including the shared .cache parent.
pub(super) fn directory(root: &Path, create: bool) -> io::Result<PathBuf> {
    let mut dir = if root.file_name().is_some_and(|name| name == "library") {
        root.parent().ok_or_else(invalid)?.to_owned()
    } else {
        root.to_owned()
    };
    for part in [".cache", "felix-index-v1"] {
        dir.push(part);
        if create {
            match fs::create_dir(&dir) {
                Ok(()) => (),
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => (),
                Err(e) => return Err(e),
            }
        }
        let meta = dir.symlink_metadata()?;
        if !plain(&meta) || !meta.is_dir() {
            return Err(invalid());
        }
    }
    Ok(dir)
}

pub(super) fn exists(root: &Path) -> bool {
    directory(root, false).is_ok_and(|dir| {
        dir.join(CATALOG)
            .symlink_metadata()
            .is_ok_and(|m| plain(&m) && m.is_file())
    })
}

pub(super) trait Field: Sized {
    fn write(&self, out: &mut Vec<u8>) -> io::Result<()>;
    fn read(input: &mut &[u8]) -> Option<Self>;
}

impl Field for usize {
    fn write(&self, out: &mut Vec<u8>) -> io::Result<()> {
        let value = u32::try_from(*self).map_err(|_| invalid())?;
        out.extend_from_slice(&value.to_le_bytes());
        Ok(())
    }
    fn read(input: &mut &[u8]) -> Option<Self> {
        Some(u32::from_le_bytes(input.split_off(..4)?.try_into().ok()?) as usize)
    }
}

impl Field for String {
    fn write(&self, out: &mut Vec<u8>) -> io::Result<()> {
        if self.len() > MAX_STRING || out.len() > MAX_BYTES {
            return Err(invalid());
        }
        self.len().write(out)?;
        out.extend_from_slice(self.as_bytes());
        Ok(())
    }
    fn read(input: &mut &[u8]) -> Option<Self> {
        let len = usize::read(input)?;
        if len > MAX_STRING {
            return None;
        }
        Some(
            std::str::from_utf8(input.split_off(..len)?)
                .ok()?
                .to_owned(),
        )
    }
}

impl<T: Field> Field for Vec<T> {
    fn write(&self, out: &mut Vec<u8>) -> io::Result<()> {
        if self.len() > MAX_LIST {
            return Err(invalid());
        }
        self.len().write(out)?;
        for item in self {
            item.write(out)?;
        }
        Ok(())
    }
    fn read(input: &mut &[u8]) -> Option<Self> {
        let n = usize::read(input)?;
        if n > MAX_LIST || n > input.len() / 4 {
            return None;
        }
        // Never allocate from an untrusted count.
        let mut result = Vec::new();
        for _ in 0..n {
            result.push(T::read(input)?);
        }
        Some(result)
    }
}

macro_rules! fields {
    ($name:ident, $($field:ident),+) => {
        impl Field for $name {
            fn write(&self, out: &mut Vec<u8>) -> io::Result<()> {
                $(self.$field.write(out)?;)+
                Ok(())
            }
            fn read(input: &mut &[u8]) -> Option<Self> {
                Some(Self { $($field: Field::read(input)?,)+ })
            }
        }
    }
}

fields!(
    Module,
    path,
    source,
    snapshot,
    imports,
    dependencies,
    issue,
    declarations,
    usages
);
fields!(
    Declaration,
    marker,
    kind,
    line,
    column,
    through_line,
    through_column,
    statement,
    premises,
    conclusion,
    notation,
    parameters,
    shape,
    omitted
);
fields!(Usage, marker, owner, command, line, column);
fields!(Observation, path, snapshot, verifier, prover, facts);
fields!(Fact, marker, shape);

fn header(root: &Path, file: &str) -> Vec<u8> {
    let mut out = Vec::from(FORMAT);
    out.extend_from_slice(file.as_bytes());
    out.extend_from_slice(&ContentHash::sha256(root.as_os_str().as_encoded_bytes()).0);
    out
}

pub(super) fn read<T: Field>(root: &Path, file: &str) -> io::Result<T> {
    let path = directory(root, false)?.join(file);
    let meta = path.symlink_metadata()?;
    if !plain(&meta) || !meta.is_file() || meta.len() > MAX_BYTES as u64 {
        return Err(invalid());
    }
    let mut bytes = Vec::with_capacity(meta.len() as usize);
    fs::File::open(path)?
        .take(MAX_BYTES as u64 + 1)
        .read_to_end(&mut bytes)?;
    if bytes.len() < 32 || bytes.len() > MAX_BYTES {
        return Err(invalid());
    }
    let (digest, payload) = bytes.split_at(32);
    if ContentHash::sha256(payload).0 != digest {
        return Err(invalid());
    }
    let mut data = payload
        .strip_prefix(header(root, file).as_slice())
        .ok_or_else(invalid)?;
    let value = T::read(&mut data).ok_or_else(invalid)?;
    if !data.is_empty() {
        return Err(invalid());
    }
    Ok(value)
}

pub(super) fn write(root: &Path, file: &str, data: &impl Field) -> io::Result<()> {
    let mut bytes = header(root, file);
    data.write(&mut bytes)?;
    if bytes.len() > MAX_BYTES - 32 {
        return Err(invalid());
    }
    let dir = directory(root, file == CATALOG)?;
    let path = dir.join(file);
    if let Ok(m) = path.symlink_metadata() {
        if !plain(&m) || !m.is_file() {
            return Err(invalid());
        }
    }
    static SEQ: AtomicUsize = AtomicUsize::new(0);
    let temp = dir.join(format!(
        ".{}-{}.tmp",
        std::process::id(),
        SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    let mut writer = fs::File::create_new(&temp)?;
    let result = (|| {
        writer.write_all(&ContentHash::sha256(&bytes).0)?;
        writer.write_all(&bytes)?;
        writer.sync_all()?;
        drop(writer);
        fs::rename(&temp, path)
    })();
    if result.is_err() {
        let _ = fs::remove_file(temp);
    }
    result
}

#[test]
fn snapshot_separates_missing_source_and_import_boundaries() {
    let key = |src: &str, deps: &[&str]| snapshot("a.tex", src, false, deps.iter());
    let digest = "a".repeat(64);
    assert_ne!(key(&digest, &[]), key("", &[&digest]));
    assert_ne!(key("a", &["bc"]), key("ab", &["c"]));
    assert_ne!(key("", &["a", "bc"]), key("", &["ab", "c"]));
    assert_ne!(key("a", &[]), key("a", &[""]));
    assert_ne!(key("a", &["x", "y"]), key("a", &["y", "x"]));
}
