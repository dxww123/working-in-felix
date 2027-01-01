//! Each manifest owns its declaration index. Its digest binds the path,
//! generation, role and exact proof streams. Large indices use multiple
//! independently checked objects under the same transaction.
use super::*;
use crate::publication::Publication;

const PART: usize = 8 << 20;
const MAX_PARTS: usize = format::MAX_STREAM.div_ceil(PART);

fn part_key(root: ContentHash, i: usize) -> ContentHash {
    if i == 0 {
        return root;
    }
    let mut hash = Sha256::new();
    hash.update(b"felix-index-part-v1\0");
    hash.update(&root.0);
    hash.update(&(i as u32).to_be_bytes());
    hash.finalize()
}

impl ContentAddressedStore {
    pub(super) fn publish_index_locked(
        &self,
        writer: &mut Publication<'_>,
        root: ContentHash,
        index: &[u8],
    ) -> Result<(), StoreError> {
        for (i, part) in index.chunks(PART).enumerate() {
            let key = part_key(root, i);
            let mut data = Vec::with_capacity(36 + part.len());
            data.extend_from_slice(&key.0);
            data.extend_from_slice(&(index.len() as u32).to_be_bytes());
            data.extend_from_slice(part);
            writer.publish(self.stage_object(INDICES, &key, &data)?)?;
        }
        Ok(())
    }

    pub(super) fn read_index_locked(
        &self,
        root: ContentHash,
    ) -> Result<Option<Vec<u8>>, StoreError> {
        let mut index = Vec::new();
        let mut total = 0;
        for i in 0..MAX_PARTS {
            let key = part_key(root, i);
            let Some(mut data) = self.get_locked(INDICES, &key)? else {
                return Ok(None);
            };
            let mut body = data.as_slice();
            let tag = ContentHash(format::take(&mut body)?);
            let n = u32::from_be_bytes(format::take(&mut body)?) as usize;
            if i == 0 {
                format::admit(self, n, 0)?;
                total = n;
            }
            if tag != key || n != total || n == 0 || body.len() != PART.min(total - index.len()) {
                return Err(invalid());
            }
            if i == 0 {
                data.drain(..36);
                index = data;
            } else {
                index.extend_from_slice(body);
            }
            if index.len() == total {
                return Ok(Some(index));
            }
        }
        Err(invalid())
    }

    pub(super) fn retire_index_locked(&self, root: ContentHash) -> Result<(), StoreError> {
        // Writes run forwards and deletion runs backwards. Even an
        // interrupted transaction thus leaves only a contiguous prefix.
        // Probe for additional files without consuming any cached bytes.
        let mut n = 1;
        while n < MAX_PARTS {
            match self.open_object_locked(INDICES, &part_key(root, n)) {
                Ok(None) => break,
                Ok(Some(_)) | Err(StoreError::Admission(_)) => n += 1,
                Err(e) => return Err(e),
            }
        }
        for i in (0..n).rev() {
            self.unlink_locked(INDICES, &part_key(root, i))?;
        }
        Ok(())
    }
}
