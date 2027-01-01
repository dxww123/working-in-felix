//! Local declaration journal. Only the projection owned by this module is
//! compared. Each record describes the edits to that projection, never a
//! cumulative import environment. Rebuild derived indices once at admission.
use super::*;
use crate::declaration::ModuleDriver;
use crate::proof_archive::ProofBoundary;

// The journal is a bounded stream of frames, sharded by the store. The
// selected export must still fit the ordinary single-object limits.
const STREAM_LIMIT: u64 = 256 << 20;

/// Maps record removals and complete replacement rows. Ordered registrations
/// record a common length and a new tail. Terms share a DAG *within* a frame:
/// a pointer from a previous (already dropped) projection is never a wire ID.
trait Delta {
    fn encode(&self, old: &Self, out: &mut Encoder);
    fn apply(&mut self, input: &mut Decoder<'_>) -> Result<()>;
}

impl<K: Wire + Ord, V: Wire + PartialEq> Delta for BTreeMap<K, V> {
    fn encode(&self, old: &Self, out: &mut Encoder) {
        // Most declarations leave almost all resource tables unchanged.
        // Keep the empty patch to one byte, including in large libraries.
        let changed = self != old;
        out.write(&changed);
        if !changed {
            return;
        }
        let removed = old
            .keys()
            .filter(|k| !self.contains_key(k))
            .collect::<Vec<_>>();
        out.write(&removed.len());
        for k in removed {
            out.write(k);
        }
        let changed = self
            .iter()
            .filter(|(k, v)| old.get(k) != Some(*v))
            .collect::<Vec<_>>();
        out.write(&changed.len());
        for (k, v) in changed {
            out.write(k);
            out.write(v);
        }
    }
    fn apply(&mut self, input: &mut Decoder<'_>) -> Result<()> {
        if !input.read::<bool>()? {
            return Ok(());
        }
        for _ in 0..input.width()? {
            if self.remove(&input.read::<K>()?).is_none() {
                return Err(invalid("unknown deleted row"));
            }
        }
        self.extend(input.read::<Self>()?);
        Ok(())
    }
}

impl<T: Wire + PartialEq> Delta for Vec<T> {
    fn encode(&self, old: &Self, out: &mut Encoder) {
        let common = self.iter().zip(old).take_while(|(a, b)| a == b).count();
        let changed = common != self.len() || common != old.len();
        out.write(&changed);
        if !changed {
            return;
        }
        out.write(&common);
        out.write(&(self.len() - common));
        for item in &self[common..] {
            out.write(item);
        }
    }
    fn apply(&mut self, input: &mut Decoder<'_>) -> Result<()> {
        if !input.read::<bool>()? {
            return Ok(());
        }
        let keep = input.read::<usize>()?;
        if keep > self.len() {
            return Err(invalid("invalid registration range"));
        }
        self.truncate(keep);
        self.extend(input.read::<Self>()?);
        Ok(())
    }
}

impl<T: Wire + PartialEq> Delta for Option<T> {
    fn encode(&self, old: &Self, out: &mut Encoder) {
        out.write(&(self != old));
        if self != old {
            out.write(self);
        }
    }
    fn apply(&mut self, input: &mut Decoder<'_>) -> Result<()> {
        if input.read::<bool>()? {
            *self = input.read()?;
        }
        Ok(())
    }
}

impl Delta for bool {
    fn encode(&self, _: &Self, out: &mut Encoder) {
        out.write(self);
    }
    fn apply(&mut self, input: &mut Decoder<'_>) -> Result<()> {
        *self = input.read()?;
        Ok(())
    }
}

impl Delta for ObjectClosure {
    fn encode(&self, old: &Self, out: &mut Encoder) {
        // Published global IDs are immutable and never recycled. Names may
        // also alias an object in an earlier frame or in an import.
        if old
            .objects()
            .iter()
            .any(|(id, v)| self.objects().get(id) != Some(v))
        {
            out.failure = Some(invalid("a committed global changed"));
            return;
        }
        let names = &self.by_name().entries;
        let prior = &old.by_name().entries;
        if prior.iter().any(|(k, v)| names.get(k) != Some(v)) {
            out.failure = Some(invalid("a committed global alias changed"));
            return;
        }
        let changed = old.objects().is_empty()
            || self.objects().len() != old.objects().len()
            || names.len() != prior.len();
        out.write(&changed);
        if changed {
            out.write(&(self.objects().len() - old.objects().len()));
            for (id, info) in self.objects() {
                if !old.objects().contains_key(id) {
                    write_object(info, out);
                }
            }
            out.write(&(names.len() - prior.len()));
            for (name, rows) in names {
                if !prior.contains_key(name) {
                    out.write(name);
                    out.write(rows);
                }
            }
        }
    }
    fn apply(&mut self, input: &mut Decoder<'_>) -> Result<()> {
        if input.read::<bool>()? {
            let delta = input.read::<Self>()?;
            self.merge_from_on_candidate(&delta)
                .map_err(|e| invalid(format!("global delta: {e:?}")))?;
        }
        Ok(())
    }
}

macro_rules! fields {
    ($($field:ident),+ $(,)?) => {
        fn encode(&self, old:&Self, out:&mut Encoder) {
            $(self.$field.encode(&old.$field,out);)+
        }
        fn apply(&mut self, input:&mut Decoder<'_>) -> Result<()> {
            $(self.$field.apply(input)?;)+
            Ok(())
        }
    };
}

impl<K: Wire + Ord, V: Wire + PartialEq> Delta for ScopedTable<K, V> {
    fields!(entries);
}
impl<K: Wire + Ord> Delta for ScopedSet<K> {
    fields!(entries);
}
impl Delta for NotionRegistry {
    fields!(rules, subseteq_elim);
}
impl Delta for StructureRegistry {
    fields!(
        schemas,
        field_resources,
        field_modules,
        selector_distinct,
        ext_by_selectors
    );
}
macro_rules! durable_delta {
    ($a:ident,$b:ident; $($field:ident),*) => {fields!($($field),*);};
}
impl Delta for ExportedModuleState {
    durable_fields!(durable_delta, state, stream);
}

fn empty() -> Box<ExportedModuleState> {
    Box::new(ModuleDriver::new().into_exported())
}

/// A declaration boundary pairs one state offset with both proof offsets.
#[derive(Clone, Copy, Debug)]
pub struct DeclarationEnd {
    pub state_end: usize,
    pub obligations: usize,
    pub proofs: ProofBoundary,
}

/// Only for a trusted local store. A journal is neither a module artifact nor
/// a certificate. Its rows are admitted only against matching source hashes.
pub struct DeclarationJournal {
    state: Box<ExportedModuleState>,
    output: Encoder,
    ends: Vec<DeclarationEnd>,
    restored: usize,
    base_obligations: usize,
    stopped: bool,
    attempted: usize,
}

impl std::fmt::Debug for DeclarationJournal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("DeclarationJournal")
            .field("restored", &self.restored)
            .field("committed", &self.ends.len())
            .finish_non_exhaustive()
    }
}
impl DeclarationJournal {
    pub fn new(owner: u32, imports: &[&ModuleArtifact]) -> Result<Self> {
        check_shape(owner, imports)?;
        let mut slots = HashMap::with_capacity(imports.len() + 1);
        for (slot, dep) in imports.iter().enumerate() {
            if dep.owner == owner || slots.insert(dep.owner, slot as u32).is_some() {
                return Err(invalid("duplicate prefix owner"));
            }
        }
        slots.insert(owner, imports.len() as u32);
        Ok(Self {
            state: empty(),
            output: Encoder {
                slots: Some(slots),
                stream_limit: Some(STREAM_LIMIT),
                ..Default::default()
            },
            ends: Vec::new(),
            restored: 0,
            base_obligations: 0,
            stopped: false,
            attempted: 0,
        })
    }

    pub fn ends(&self) -> &[DeclarationEnd] {
        &self.ends
    }
    pub fn reused(&self) -> usize {
        self.restored
    }
    pub fn attempted(&self) -> usize {
        self.attempted
    }
    pub fn base_obligations(&self) -> usize {
        self.base_obligations
    }
    pub fn bytes(&self) -> Result<&[u8]> {
        if let Some(e) = &self.output.failure {
            return Err(e.clone());
        }
        Ok(&self.output.bytes)
    }
    pub(in crate::declaration) fn start(&mut self) {
        self.attempted += 1;
    }

    pub(in crate::declaration) fn commit(&mut self, driver: &ModuleDriver) {
        if self.stopped || self.output.failure.is_some() {
            return;
        }
        if !driver.ready_for_publication()
            || driver.has_escape_authorities
            || !driver.direct_escapes.is_empty()
            || !driver.safety_by_fact.is_empty()
            || !driver.pending_header_provenance.0.is_clean()
            || !driver.pending_header_provenance.1.is_empty()
        {
            self.stopped = true;
            return;
        }
        let Some(proofs) = driver.proof_boundary() else {
            self.output.failure = Some(invalid("missing proof boundary"));
            return;
        };
        let owner = driver.current_module;
        let state = match driver.local_export_state(owner) {
            Ok(state) => Box::new(state),
            Err(e) => {
                self.output.failure = Some(invalid(format!("local projection: {e:?}")));
                return;
            }
        };
        if let Err(e) = check_clean(owner, &state) {
            self.output.failure = Some(e);
            return;
        }
        self.output.terms.clear();
        state.encode(&self.state, &mut self.output);
        self.output.write(&driver.next_anonymous_authority_seq);
        self.state = state;
        if self.output.failure.is_none() {
            self.ends.push(DeclarationEnd {
                state_end: self.output.bytes.len(),
                obligations: self.base_obligations + driver.internal_solver_telemetry.calls,
                proofs,
            });
        }
    }

    /// Install exactly the chosen frames in a private candidate. Never include
    /// the current module among its own imports, or issue a publication here.
    /// The caller must authenticate the manifest and match all AST digests
    /// (including the imports and checker policy) before this operation.
    pub fn restore(
        driver: &mut ModuleDriver,
        imports: &[&ModuleArtifact],
        bytes: &[u8],
        ends: Vec<DeclarationEnd>,
        limits: DecoderLimits,
    ) -> Result<Self> {
        let owner = driver.current_module;
        let mut journal = Self::new(owner, imports)?;
        let stream_limits = DecoderLimits {
            maximum_input_bytes: limits
                .maximum_input_bytes
                .saturating_mul(32)
                .min(STREAM_LIMIT),
            ..limits
        };
        let (mut input, publication) = decoder(bytes, owner, imports, stream_limits)?;
        let mut seq = 0;
        for end in &ends {
            input.terms.clear();
            journal.state.apply(&mut input)?;
            seq = input.read::<u64>()?;
            if input.position != end.state_end {
                return Err(invalid("declaration frame misaligned"));
            }
        }
        validate_decoded(&journal.state, &mut input)?;
        let last = ends
            .last()
            .ok_or_else(|| invalid("empty declaration prefix"))?;
        // Delta rows contain only primary data. Run the normal bounded export
        // admission once on the selected projection to validate bucket owners,
        // reconstruct all search indices, and check final scopes and references.
        // Nothing from a later declaration is decoded or made visible.
        journal.state.publication = publication;
        let local = ModuleArtifact {
            owner,
            state: Arc::from(journal.state),
        };
        let encoded = local.encode_verified_exports(imports)?;
        let admitted = ModuleArtifact::restore_verified_exports(&encoded, owner, imports, limits)?;
        let mut candidate = driver.clone();
        let mask = candidate
            .visible_modules
            .clone()
            .ok_or_else(|| invalid("missing import mask"))?;
        // A leaf without a supplying import installed these before its first
        // declaration. Export packing puts the shared builtin rows last, so
        // establish their original search precedence before merging the rest.
        if admitted.state.builtin_structures_installed {
            candidate
                .ensure_builtin_structures()
                .map_err(|e| invalid(format!("prefix builtin structures: {e:?}")))?;
        }
        let start = candidate.classifications.len();
        candidate
            .merge_exported_state(&admitted.state, true)
            .map_err(|e| invalid(format!("prefix merge: {e:?}")))?;
        candidate
            .enter_module_mask(owner, mask)
            .map_err(|e| invalid(format!("prefix visibility: {e:?}")))?;
        candidate
            .validate_composition_law_overlaps_for_deltas(&std::collections::HashSet::from([owner]))
            .map_err(|e| invalid(format!("prefix composition: {e:?}")))?;
        candidate.index_classifications_from(start);
        candidate.next_anonymous_authority_seq = seq;
        journal.state =
            Box::new(Arc::try_unwrap(admitted.state).map_err(|_| invalid("shared prefix"))?);
        journal.restored = ends.len();
        journal.base_obligations = last.obligations;
        journal.ends = ends;
        journal.output.bytes.extend_from_slice(bytes);
        *driver = candidate;
        Ok(journal)
    }
}

#[cfg(test)]
mod tests;
