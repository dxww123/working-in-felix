//! Encoding and bounded decoding of the manifest. The verifier owns the
//! proof format; framing here is only a hint for packing and recovering spans.
use super::*;

pub(super) const SOLVER: &[u8; 8] = b"FLXSOL02";
const GENERATED: &[u8; 8] = b"FLXCLO01";
pub(super) const MAX_STREAM: usize = 256 << 20;
pub(super) const TARGET: usize = 256 << 10;
pub(super) const PREFIX: usize = 4 + 32;
const MAX_METADATA: usize = 1 << 20;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Kind {
    Complete,
    Draft,
}

impl Kind {
    pub fn namespace(self) -> &'static str {
        match self {
            Self::Complete => HEADS,
            Self::Draft => DRAFTS,
        }
    }

    fn magic(self) -> &'static [u8; 8] {
        match self {
            Self::Complete => b"FLXHEAD2",
            Self::Draft => b"FLXDRAF1",
        }
    }
}

#[derive(Debug)]
pub(super) struct Group {
    pub len: usize,
    pub frames: usize,
    pub parts: Vec<ContentHash>,
}

#[derive(Debug)]
pub(super) struct Head {
    pub kind: Kind,
    pub slot: ContentHash,
    pub generation: u64,
    pub version: ContentHash,
    pub proof_key: ContentHash,
    pub search: Vec<Group>,
    pub generated: Vec<Group>,
}

pub(super) type Blocks<'a> = BTreeMap<ContentHash, &'a [u8]>;

fn frame_len(bytes: &[u8], solver: bool) -> Option<usize> {
    let word = bytes.get(..4)?.try_into().ok()?;
    if solver {
        return 4usize.checked_add(u32::from_be_bytes(word) as usize);
    }
    match u32::from_le_bytes(word) {
        u32::MAX => match bytes.get(4..8)? {
            b"OBV1" => {
                12usize.checked_add(u32::from_le_bytes(bytes.get(8..12)?.try_into().ok()?) as usize)
            }
            b"SLV1" => Some(8),
            b"ALT1" => Some(9),
            _ => None,
        },
        len => 4usize.checked_add(len as usize),
    }
}

fn group<'a>(data: &'a [u8], frames: usize, blocks: &mut Blocks<'a>) -> Group {
    let parts = data
        .chunks(TARGET)
        .map(|chunk| {
            let key = ContentHash::sha256(chunk);
            blocks.insert(key, chunk);
            key
        })
        .collect();
    Group {
        len: data.len(),
        frames,
        parts,
    }
}

fn pack<'a>(data: &'a [u8], solver: bool, blocks: &mut Blocks<'a>) -> Vec<Group> {
    if data.is_empty() {
        return Vec::new();
    }
    let magic = if solver { SOLVER } else { GENERATED };
    if !data.starts_with(magic) {
        return vec![group(data, 0, blocks)];
    }
    let mut groups = Vec::new();
    let (mut start, mut pos, mut frames) = (0, magic.len(), 0);
    while pos < data.len() {
        let Some(len) = frame_len(&data[pos..], solver).filter(|n| *n <= data.len() - pos) else {
            // Treat an unknown extension as opaque. It must still round-trip.
            groups.push(group(&data[start..], 0, blocks));
            return groups;
        };
        if frames > 0 && pos + len - start > TARGET {
            groups.push(group(&data[start..pos], frames, blocks));
            start = pos;
            frames = 0;
        }
        pos += len;
        frames += 1;
    }
    groups.push(group(&data[start..], frames, blocks));
    groups
}

pub(super) fn admit(store: &ContentAddressedStore, a: usize, b: usize) -> Result<(), StoreError> {
    if a > MAX_STREAM || b > MAX_STREAM {
        return Err(invalid());
    }
    let mut limits = store.limits;
    limits.maximum_input_bytes = limits
        .maximum_input_bytes
        .saturating_mul(32)
        .min((2 * MAX_STREAM) as u64);
    DecoderBudget::new(limits)
        .admit_input((a + b) as u128)
        .map_err(StoreError::Admission)?;
    Ok(())
}

pub(super) fn take<const N: usize>(input: &mut &[u8]) -> Result<[u8; N], StoreError> {
    let (field, rest) = input.split_at_checked(N).ok_or_else(invalid)?;
    *input = rest;
    Ok(field.try_into().unwrap())
}

fn size(input: &mut &[u8]) -> Result<usize, StoreError> {
    Ok(u32::from_be_bytes(take(input)?) as usize)
}

pub(super) fn metadata_len(mut prefix: &[u8]) -> Result<usize, StoreError> {
    let n = size(&mut prefix)?;
    if n > MAX_METADATA {
        return Err(invalid());
    }
    Ok(n)
}

fn unpack(input: &mut &[u8], solver: bool) -> Result<(Vec<Group>, usize), StoreError> {
    let n = size(input)?;
    if n > input.len() / 40 || n > 2 * MAX_STREAM / TARGET + 2 {
        return Err(invalid());
    }
    let mut groups = Vec::with_capacity(n);
    let mut total = 0usize;
    for i in 0..n {
        let len = size(input)?;
        let frames = size(input)?;
        let header = usize::from(solver && i == 0 && frames != 0) * SOLVER.len();
        if len == 0 || len > MAX_STREAM - total || frames > len.saturating_sub(header) / 4 {
            return Err(invalid());
        }
        total += len;
        let count = len.div_ceil(TARGET);
        if count > input.len() / 32 {
            return Err(invalid());
        }
        let mut parts = Vec::with_capacity(count);
        for _ in 0..count {
            parts.push(ContentHash(take(input)?));
        }
        groups.push(Group { len, frames, parts });
    }
    Ok((groups, total))
}

impl Head {
    pub fn build<'a>(
        store: &ContentAddressedStore,
        req: &ModuleUpdate<'a>,
    ) -> Result<(Self, Blocks<'a>), StoreError> {
        admit(store, req.search.len(), req.generated.len())?;
        let mut blocks = Blocks::new();
        let head = Self {
            kind: Kind::Complete,
            slot: req.slot,
            generation: req.generation,
            version: req.version,
            proof_key: req.proof_key,
            search: pack(req.search, true, &mut blocks),
            generated: pack(req.generated, false, &mut blocks),
        };
        Ok((head, blocks))
    }

    pub fn draft<'a>(
        store: &ContentAddressedStore,
        req: &DraftUpdate<'a>,
    ) -> Result<(Self, Blocks<'a>), StoreError> {
        if req.index.is_empty() {
            return Err(invalid());
        }
        admit(store, req.search.len(), req.generated.len())?;
        let mut blocks = Blocks::new();
        let head = Self {
            kind: Kind::Draft,
            slot: req.slot,
            generation: req.generation,
            version: ContentHash([0; 32]),
            proof_key: ContentHash([0; 32]),
            search: pack(req.search, true, &mut blocks),
            generated: pack(req.generated, false, &mut blocks),
        };
        Ok((head, blocks))
    }

    pub fn keys(&self) -> BTreeSet<ContentHash> {
        self.search
            .iter()
            .chain(&self.generated)
            .flat_map(|g| g.parts.iter().copied())
            .collect()
    }

    /// The digest commits to slot, generation, role and both exact streams.
    /// An old complete head without a matching index offers no prefix.
    pub fn index_key(&self) -> Result<ContentHash, StoreError> {
        Ok(ContentHash::sha256(&self.metadata()?))
    }

    fn metadata(&self) -> Result<Vec<u8>, StoreError> {
        let mut out = Vec::new();
        out.extend_from_slice(self.kind.magic());
        out.extend_from_slice(&self.slot.0);
        out.extend_from_slice(&self.generation.to_be_bytes());
        out.extend_from_slice(&self.version.0);
        out.extend_from_slice(&self.proof_key.0);
        for groups in [&self.search, &self.generated] {
            out.extend_from_slice(&(groups.len() as u32).to_be_bytes());
            for g in groups {
                out.extend_from_slice(&(g.len as u32).to_be_bytes());
                out.extend_from_slice(&(g.frames as u32).to_be_bytes());
                for k in &g.parts {
                    out.extend_from_slice(&k.0);
                }
            }
        }
        if out.len() > MAX_METADATA {
            return Err(invalid());
        }
        Ok(out)
    }

    pub fn encode(&self, export: &[u8]) -> Result<Vec<u8>, StoreError> {
        let meta = self.metadata()?;
        let mut out = Vec::with_capacity(PREFIX + meta.len() + export.len());
        out.extend_from_slice(&(meta.len() as u32).to_be_bytes());
        out.extend_from_slice(&ContentHash::sha256(&meta).0);
        out.extend_from_slice(&meta);
        out.extend_from_slice(export);
        Ok(out)
    }

    pub fn decode(
        store: &ContentAddressedStore,
        kind: Kind,
        key: &ContentHash,
        prefix: &[u8],
        mut data: &[u8],
    ) -> Result<Self, StoreError> {
        if ContentHash::sha256(data).0 != prefix[4..PREFIX] {
            return Err(StoreError::DigestMismatch);
        }
        if &take::<8>(&mut data)? != kind.magic() || take::<32>(&mut data)? != key.0 {
            return Err(invalid());
        }
        let generation = u64::from_be_bytes(take(&mut data)?);
        let version = ContentHash(take(&mut data)?);
        let proof_key = ContentHash(take(&mut data)?);
        if kind == Kind::Draft && (version.0 != [0; 32] || proof_key.0 != [0; 32]) {
            return Err(invalid());
        }
        let (search, a) = unpack(&mut data, true)?;
        let (generated, b) = unpack(&mut data, false)?;
        if !data.is_empty() {
            return Err(invalid());
        }
        admit(store, a, b)?;
        Ok(Self {
            kind,
            slot: *key,
            generation,
            version,
            proof_key,
            search,
            generated,
        })
    }
}
