//! Module receipts use the same trusted local cache boundary as graph stamps.
//! A checksum is corruption detection, not a proof certificate or authentication
//! for artifacts received from another user or machine.

use crate::{ContentAddressedStore, ContentHash, StoreError, STORE_EPOCH};

pub const MODULE_ARTIFACT_NAMESPACE: &str = "module";
const RECEIPT_MAGIC: &[u8; 8] = b"FLXMOD01";
const HEADER_LEN: usize = 48;

/// Bind a module to the exact checker/configuration, source snapshot, owner ID,
/// and ordered direct dependency receipts. Dependency keys recursively bind the
/// complete import closure. Scheduling settings should not enter `checker_tag`.
pub fn module_artifact_key(
    checker_tag: &[u8],
    canonical_path: &str,
    owner: u32,
    is_prelude: bool,
    source_hash: ContentHash,
    imports: &[ContentHash],
) -> ContentHash {
    let mut bytes = b"felix-module-artifact-v1\0".to_vec();
    bytes.extend_from_slice(&STORE_EPOCH.to_be_bytes());
    bytes.extend_from_slice(&(checker_tag.len() as u64).to_be_bytes());
    bytes.extend_from_slice(checker_tag);
    bytes.extend_from_slice(&(canonical_path.len() as u64).to_be_bytes());
    bytes.extend_from_slice(canonical_path.as_bytes());
    bytes.extend_from_slice(&owner.to_be_bytes());
    bytes.push(u8::from(is_prelude));
    bytes.extend_from_slice(&source_hash.0);
    bytes.extend_from_slice(&(imports.len() as u64).to_be_bytes());
    for dependency in imports {
        bytes.extend_from_slice(&dependency.0);
    }
    ContentHash::sha256(&bytes)
}

impl ContentAddressedStore {
    /// Read a previously verified module receipt. The checking layer must still
    /// decode and validate the artifact against its exact imported environment.
    /// Both the expected key and the full payload are covered by the envelope.
    pub fn get_verified_module_artifact(
        &self,
        key: &ContentHash,
    ) -> Result<Option<Vec<u8>>, StoreError> {
        let Some(bytes) = self.get(MODULE_ARTIFACT_NAMESPACE, key)? else {
            return Ok(None);
        };
        if bytes.len() < HEADER_LEN || &bytes[..8] != RECEIPT_MAGIC {
            return Err(StoreError::CorruptEnvelope("invalid module receipt".into()));
        }
        if bytes[8..40] != key.0 {
            return Err(StoreError::CorruptEnvelope(
                "module receipt key mismatch".into(),
            ));
        }
        let size = u64::from_be_bytes(bytes[40..48].try_into().unwrap());
        if size != (bytes.len() - HEADER_LEN) as u64 {
            return Err(StoreError::CorruptEnvelope(
                "module receipt size mismatch".into(),
            ));
        }
        Ok(Some(bytes[HEADER_LEN..].to_vec()))
    }

    /// Publish only after this module and every dependency have completed all
    /// checking and external obligations successfully. Deferred/dry-run results
    /// must never call this method. Publication is atomic with store refreshes.
    pub fn record_verified_module_artifact(
        &self,
        key: &ContentHash,
        artifact: &[u8],
    ) -> Result<(), StoreError> {
        let mut bytes = Vec::with_capacity(HEADER_LEN.saturating_add(artifact.len()));
        bytes.extend_from_slice(RECEIPT_MAGIC);
        bytes.extend_from_slice(&key.0);
        bytes.extend_from_slice(&(artifact.len() as u64).to_be_bytes());
        bytes.extend_from_slice(artifact);
        self.put(MODULE_ARTIFACT_NAMESPACE, key, &bytes)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn module_keys_invalidate_only_changed_dependency_closures() {
        let h = ContentHash::sha256;
        let make = |name, owner, source, deps: &[ContentHash]| {
            module_artifact_key(b"checker+policy", name, owner, false, h(source), deps)
        };
        let a1 = make("a.tex", 0, b"a1", &[]);
        let a2 = make("a.tex", 0, b"a2", &[]);
        let b = make("b.tex", 1, b"b", &[]);
        let c1 = make("c.tex", 2, b"c", &[a1, b]);
        let c2 = make("c.tex", 2, b"c", &[a2, b]);
        assert_ne!(a1, a2);
        assert_ne!(c1, c2);
        assert_eq!(b, make("b.tex", 1, b"b", &[]));
        assert_ne!(c1, make("c.tex", 2, b"c", &[b, a1]));
        assert_ne!(a1, make("a.tex", 1, b"a1", &[]));
        assert_ne!(
            a1,
            module_artifact_key(b"new checker", "a.tex", 0, false, h(b"a1"), &[])
        );
        assert_ne!(
            a1,
            module_artifact_key(b"checker+policy", "a.tex", 0, true, h(b"a1"), &[])
        );
    }

    #[test]
    fn module_receipt_is_bound_to_key_and_integrity_and_refresh() {
        let dir = crate::tests::unique_test_dir("module_receipt");
        let store = ContentAddressedStore::open(&dir).unwrap();
        let key = ContentHash::sha256(b"one module");
        let other = ContentHash::sha256(b"another module");
        store
            .record_verified_module_artifact(&key, b"checked artifact")
            .unwrap();
        assert_eq!(
            store.get_verified_module_artifact(&key).unwrap(),
            Some(b"checked artifact".to_vec())
        );
        // Even a valid store envelope copied under another key is rejected.
        let envelope = store.get(MODULE_ARTIFACT_NAMESPACE, &key).unwrap().unwrap();
        store
            .put(MODULE_ARTIFACT_NAMESPACE, &other, &envelope)
            .unwrap();
        assert!(store.get_verified_module_artifact(&other).is_err());
        let path = store.object_path(MODULE_ARTIFACT_NAMESPACE, &key);
        let mut raw = std::fs::read(&path).unwrap();
        *raw.last_mut().unwrap() ^= 1;
        std::fs::write(path, raw).unwrap();
        assert_eq!(
            store.get_verified_module_artifact(&key),
            Err(StoreError::DigestMismatch)
        );
        store.refresh().unwrap();
        assert_eq!(store.get_verified_module_artifact(&key).unwrap(), None);
        std::fs::remove_dir_all(dir).unwrap();
    }
}
