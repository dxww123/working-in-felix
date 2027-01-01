//! Stage an export next to its destination. The caller owns the parent directory.
//! Never merge generated files into an existing tree, even on a retry.

use std::collections::hash_map::RandomState;
use std::fs::{self, File};
use std::hash::BuildHasher;
use std::io::{self, BufWriter, Write};
use std::path::{Path, PathBuf};

use crate::{
    clean_path_string, ends_with_dot_segment, is_link, strip_trailing_separators,
    validate_directory_components, validate_output_dir,
};

pub(crate) fn require_new_destination(path: &Path) -> Result<(), String> {
    match fs::symlink_metadata(path) {
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(format!("cannot inspect {}: {e}", clean_path_string(path))),
        Ok(_) => Err(format!(
            "--emit-doc-ir requires a new directory: {}",
            clean_path_string(path)
        )),
    }
}

pub(super) struct StagingDir {
    path: PathBuf,
    destination: PathBuf,
}

impl StagingDir {
    pub(super) fn new(destination: &Path) -> Result<Self, String> {
        let destination = validate_output_dir("--emit-doc-ir", destination, None)?;
        require_new_destination(&destination)?;
        let parent = destination.parent().unwrap_or(Path::new("."));
        fs::create_dir_all(parent)
            .map_err(|e| format!("cannot create doc-ir parent directory: {e}"))?;
        validate_output_dir("--emit-doc-ir", &destination, None)?;
        let nonce = RandomState::new().hash_one(&destination);
        let path = parent.join(format!(".felix-doc-ir-{nonce:016x}"));
        let mut builder = fs::DirBuilder::new();
        builder.recursive(false);
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            builder.mode(0o700);
        }
        builder
            .create(&path)
            .map_err(|e| format!("cannot stage doc-ir: {e}"))?;
        Ok(Self { path, destination })
    }

    pub(super) fn path(&self) -> &Path {
        &self.path
    }

    pub(super) fn publish(mut self) -> Result<(), String> {
        require_new_destination(&self.destination)?;
        fs::rename(&self.path, &self.destination).map_err(|e| {
            format!(
                "cannot publish doc-ir at {}: {e}",
                clean_path_string(&self.destination)
            )
        })?;
        self.path.clear();
        Ok(())
    }
}

impl Drop for StagingDir {
    fn drop(&mut self) {
        if !self.path.as_os_str().is_empty() {
            let _ = fs::remove_dir_all(&self.path);
        }
    }
}

struct StagedFile(PathBuf);

impl Drop for StagedFile {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

/// Install a complete file in a caller-controlled directory. The hard link is
/// the only operation on the destination. It fails if *any* name is already
/// present, including a dangling symlink or a competing writer's publication.
/// A filesystem without hard links must fail rather than risk an overwrite.
pub(super) fn publish_new_file(
    destination: &Path,
    write: impl FnOnce(&mut BufWriter<File>) -> io::Result<()>,
) -> io::Result<()> {
    if destination.file_name().is_none()
        || ends_with_dot_segment(destination)
        || strip_trailing_separators(destination).as_os_str() != destination.as_os_str()
    {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "preview output must name a file",
        ));
    }
    let parent = destination.parent().unwrap_or(Path::new("."));
    let check_parent =
        || validate_directory_components("preview", parent).map_err(io::Error::other);
    check_parent()?;
    fs::create_dir_all(parent)?;
    check_parent()?;
    let nonce = RandomState::new().hash_one(destination);
    let path = parent.join(format!(".felix-preview-{nonce:016x}.tmp"));
    let file = File::create_new(&path)?;
    let staged = StagedFile(path);
    {
        let mut writer = BufWriter::new(file);
        write(&mut writer)?;
        writer.flush()?;
        writer.get_ref().sync_all()?;
    }
    fs::hard_link(&staged.0, destination)
}

/// Only an absent lexicon is optional. Copy from the same handle we validated.
pub(super) fn open_lexicon(root: &Path) -> io::Result<Option<File>> {
    let path = root.join("lexicon.tsv");
    let before = match fs::symlink_metadata(&path) {
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
        other => other?,
    };
    let invalid = || {
        io::Error::new(
            io::ErrorKind::InvalidData,
            "expected a regular file directly inside the library root, without symlinks",
        )
    };
    if is_link(&before) || !before.is_file() || path.canonicalize()?.parent() != Some(root) {
        return Err(invalid());
    }
    let mut options = File::options();
    options.read(true);
    #[cfg(windows)]
    {
        use std::os::windows::fs::OpenOptionsExt;
        // FILE_FLAG_OPEN_REPARSE_POINT, FILE_SHARE_READ
        options.custom_flags(0x0020_0000).share_mode(1);
    }
    // O_NOFOLLOW | O_NONBLOCK on the supported Unix ABIs. Rust's standard
    // library exposes custom_flags but not these constants. The handle identity
    // check below is independent of the availability of either flag.
    #[cfg(any(target_os = "linux", target_os = "android"))]
    {
        #[cfg(any(
            target_arch = "x86",
            target_arch = "x86_64",
            target_arch = "riscv64",
            target_arch = "s390x",
            target_arch = "loongarch64"
        ))]
        std::os::unix::fs::OpenOptionsExt::custom_flags(&mut options, 0x20000 | 0x800);
        #[cfg(any(target_arch = "arm", target_arch = "aarch64"))]
        std::os::unix::fs::OpenOptionsExt::custom_flags(&mut options, 0x8000 | 0x800);
    }
    #[cfg(any(
        target_vendor = "apple",
        target_os = "freebsd",
        target_os = "openbsd",
        target_os = "netbsd",
        target_os = "dragonfly"
    ))]
    std::os::unix::fs::OpenOptionsExt::custom_flags(&mut options, 0x100 | 4);
    let file = options.open(path)?;
    let after = file.metadata()?;
    if is_link(&after) || !after.is_file() {
        return Err(invalid());
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        if (before.dev(), before.ino()) != (after.dev(), after.ino()) {
            return Err(invalid());
        }
    }
    Ok(Some(file))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn preview_cleans_up_partial_writes_and_preserves_late_arrivals() {
        let nonce = RandomState::new().hash_one(std::process::id());
        let dir = std::env::temp_dir().join(format!("felix-preview-output-{nonce:016x}"));
        fs::create_dir(&dir).unwrap();
        let dest = dir.join("preview.json");
        let partial = publish_new_file(&dest, |writer| {
            writer.write_all(b"partial")?;
            writer.flush()?;
            assert!(!dest.exists());
            Err(io::Error::other("injected write failure"))
        });
        assert_eq!(partial.unwrap_err().to_string(), "injected write failure");
        assert_eq!(fs::read_dir(&dir).unwrap().count(), 0);

        let collision = publish_new_file(&dest, |writer| {
            writer.write_all(b"staged")?;
            File::create_new(&dest)?.write_all(b"winner")
        });
        assert!(collision.is_err());
        assert_eq!(fs::read(&dest).unwrap(), b"winner");
        fs::remove_file(dest).unwrap();
        fs::remove_dir(dir).unwrap();
    }
}
