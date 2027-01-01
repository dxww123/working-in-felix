//! Staging creates a temporary file. Only publication changes the object
//! namespace. Module transactions also hold the writer lock while staging.
use super::*;

#[cfg(test)]
pub(super) fn simulate_disk_full(namespace: &'static str) {
    DISK_FULL.set(Some(namespace));
}

#[cfg(test)]
thread_local! {
    static DISK_FULL: std::cell::Cell<Option<&'static str>> = const { std::cell::Cell::new(None) };
}

pub(super) struct StagedObject<'a> {
    namespace: &'a str,
    hex: String,
    digest: ContentHash,
    payload: &'a [u8],
    tmp: Option<PathBuf>,
}

impl Drop for StagedObject<'_> {
    fn drop(&mut self) {
        if let Some(path) = self.tmp.take() {
            let _ = fs::remove_file(path);
        }
    }
}

impl StagedObject<'_> {
    fn stage(&mut self, root: &Path) -> Result<(), StoreError> {
        let dir = root.join("tmp");
        ensure_real_dir_entry(&dir, "store tmp directory", true)?;
        for _ in 0..64 {
            let path = dir.join(format!(
                "{}.{}.{}.{}.tmp",
                self.namespace,
                self.hex,
                std::process::id(),
                next_tmp_token()
            ));
            let mut file = match File::create_new(&path) {
                Ok(file) => file,
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(StoreError::Io(e.to_string())),
            };
            // The guard cleans up on every failure, including errors while
            // staging another object or waiting for the store lock.
            self.tmp = Some(path);
            return self
                .write_envelope(&mut file)
                .map_err(|e| StoreError::Io(e.to_string()));
        }
        Err(StoreError::Io(
            "unable to allocate unique temporary store file".into(),
        ))
    }

    fn write_envelope(&self, file: &mut File) -> std::io::Result<()> {
        file.write_all(&STORE_MAGIC)?;
        file.write_all(&STORE_EPOCH.to_be_bytes())?;
        file.write_all(&self.digest.0)?;
        #[cfg(test)]
        if DISK_FULL.get() == Some(self.namespace) {
            DISK_FULL.set(None);
            return Err(std::io::ErrorKind::StorageFull.into());
        }
        file.write_all(self.payload)?;
        file.sync_all()
    }

    fn rename(&mut self, dest: &Path) -> Result<(), std::io::Error> {
        let tmp = self
            .tmp
            .as_ref()
            .expect("object is staged before publication");
        fs::rename(tmp, dest)?;
        self.tmp = None;
        Ok(())
    }
}

/// An exclusive writer across all files in one logical entry. Nested calls
/// to put() or get() here would try to lock the same store a second time.
pub(super) struct Publication<'a> {
    store: &'a ContentAddressedStore,
    _lock: File,
    objects: PathBuf,
}

impl ContentAddressedStore {
    /// Atomically publish one payload under (namespace, key).
    /// The input limit covers the complete envelope, matching get().
    pub fn put(
        &self,
        namespace: &str,
        key: &ContentHash,
        payload: &[u8],
    ) -> Result<(), StoreError> {
        let staged = self.stage_object(namespace, key, payload)?;
        self.publication()?.publish(staged)
    }

    pub(super) fn stage_object<'a>(
        &self,
        namespace: &'a str,
        key: &ContentHash,
        payload: &'a [u8],
    ) -> Result<StagedObject<'a>, StoreError> {
        Self::validate_namespace(namespace)?;
        self.admit_object(payload)?;
        self.stage_envelope(namespace, key, payload, ContentHash::sha256(payload))
    }

    /// Chunk keys are already the SHA-256 of their payload. Keep both the
    /// manifest reference and the transport checksum bound to that digest.
    pub(super) fn stage_chunk<'a>(
        &self,
        digest: &ContentHash,
        payload: &'a [u8],
    ) -> Result<StagedObject<'a>, StoreError> {
        self.admit_object(payload)?;
        self.stage_envelope(proof_cache::BLOCKS, digest, payload, *digest)
    }

    fn admit_object(&self, payload: &[u8]) -> Result<(), StoreError> {
        DecoderBudget::new(self.limits)
            .admit_input(STORE_HEADER_LEN as u128 + payload.len() as u128)
            .map_err(StoreError::Admission)?;
        verify_store_root_real(&self.root)
    }

    fn stage_envelope<'a>(
        &self,
        namespace: &'a str,
        key: &ContentHash,
        payload: &'a [u8],
        digest: ContentHash,
    ) -> Result<StagedObject<'a>, StoreError> {
        let mut object = StagedObject {
            namespace,
            hex: key.to_hex(),
            payload,
            digest,
            tmp: None,
        };
        object.stage(&self.root)?;
        Ok(object)
    }

    pub(super) fn publication(&self) -> Result<Publication<'_>, StoreError> {
        // Staging already verified the root before touching tmp/.
        let _lock = self.lock_store_unchecked_root()?;
        let objects = self.root.join("objects");
        ensure_real_dir_entry(&objects, "store objects directory", true)?;
        Ok(Publication {
            store: self,
            _lock,
            objects,
        })
    }
}

impl Publication<'_> {
    pub(super) fn publish(&mut self, mut object: StagedObject<'_>) -> Result<(), StoreError> {
        let namespace = object.namespace;
        let dir = self.objects.join(namespace);
        ensure_real_dir_entry(&dir, "store namespace directory", true)?;
        let shard = dir.join(&object.hex[..2]);
        ensure_real_dir_entry(&shard, "store shard directory", true)?;
        let dest = shard.join(format!("{}.bin", object.hex));
        // The rename itself checks that the staged file survived a refresh.
        // Restore a swept file once, still inside this publication. Never
        // release the writer lock between restoring a chunk and its manifest.
        if let Err(e) = object.rename(&dest) {
            let swept = e.kind() == std::io::ErrorKind::NotFound
                || (e.kind() == std::io::ErrorKind::PermissionDenied
                    && object.tmp.as_ref().is_some_and(|path| !path.exists()));
            if !swept {
                return Err(StoreError::Io(e.to_string()));
            }
            object.stage(&self.store.root)?;
            object
                .rename(&dest)
                .map_err(|e| StoreError::Io(e.to_string()))?;
        }
        Ok(())
    }
}
