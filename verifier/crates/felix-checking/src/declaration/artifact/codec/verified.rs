//! Rehydrate only the exports from a previously verified, clean module.
//! The store binds the enclosing record to the checker and source graph.
//! The wire format uses graph-relative slots, never process-local identities.

use super::super::origins::Publication;
use super::*;

const VERIFIED_MAGIC: &[u8; 8] = b"FLXEXP01";

/// Keep only handles to imported modules. Looking up globals by their owner
/// avoids rebuilding the entire cumulative typing table at each cache hit.
pub(super) struct Imports<'a> {
    pub(super) slots: &'a [&'a ModuleArtifact],
    pub(super) by_owner: Arc<HashMap<u32, ModuleArtifact>>,
}

impl Imports<'_> {
    pub(super) fn lookup(&self, id: &GlobalId) -> Option<&GlobalObjectInfo> {
        let module = self.by_owner.get(&((id.0 >> 32) as u32))?;
        module.state.closure.lookup_id(*id)
    }
}

fn check_shape(owner: u32, imports: &[&ModuleArtifact]) -> Result<()> {
    if owner >= 1 << 31 || imports.len() >= 1 << 31 {
        return Err(invalid("invalid module export owner or import count"));
    }
    Ok(())
}

fn check_clean(owner: u32, state: &ExportedModuleState) -> Result<()> {
    if !state.direct_escapes.is_empty()
        || !state.direct_escape_owners.is_empty()
        || !state.safety_by_fact.is_empty()
        || !state.requests_by_fact.is_empty()
        || state.has_escape_authorities
        || state
            .authorities
            .entries
            .values()
            .flatten()
            .any(|(_, auth)| {
                !auth.safety.is_clean()
                    || auth.has_pending_requests()
                    || matches!(
                        auth.authorization,
                        DirectAuthorization::OmittedAuthorization
                            | DirectAuthorization::SourceAxiomAuthorization
                    )
            })
    {
        return Err(invalid("module has an escape or unresolved authority"));
    }
    if !super::super::only_owned_rows(owner, state)
        || state.final_prelude.is_some() != state.saw_prelude
        || state.final_prelude_owner != state.final_prelude.as_ref().map(|_| owner)
    {
        return Err(invalid("inconsistent module ownership"));
    }
    for (marker, entries) in &state.facts.entries {
        let Some(auths) = state.authorities.entries.get(marker) else {
            return Err(invalid("cached fact without an authority"));
        };
        for (source, fact) in entries {
            if fact.core_type() != &CoreType::Prop
                || !auths
                    .iter()
                    .any(|(id, auth)| id == source && &auth.marker == marker)
            {
                return Err(invalid("cached fact authority mismatch"));
            }
        }
    }
    Ok(())
}

// Construct a local state without allocating a driver or initializing solver
// resources. Publication handles and provenance flags are never read from disk.
macro_rules! read_verified {
    ($state:ident, $input:ident; $($field:ident),*) => {
        let $state = ExportedModuleState {
            publication: Publication::default(),
            has_escape_authorities: false,
            $($field: $input.read()?,)*
        };
    };
}

impl ModuleArtifact {
    /// Persist this module's clean local exports. Supply the complete import
    /// closure in stable module-key order, with each dependency present once.
    /// A caller must store this only after successful verification and bind
    /// it to the exact checker, policy, source and ordered dependency keys.
    pub fn encode_verified_exports(&self, imports: &[&ModuleArtifact]) -> Result<Vec<u8>> {
        check_shape(self.owner, imports)?;
        let state = self.state.as_ref();
        check_clean(self.owner, state)?;
        let mut slots = HashMap::with_capacity(imports.len() + 1);
        for (slot, import) in imports.iter().enumerate() {
            if import.owner == self.owner || slots.insert(import.owner, slot as u32).is_some() {
                return Err(invalid("duplicate export owner"));
            }
        }
        if !state
            .publication
            .matches_dependencies(|owner| slots.get(&owner).map(|&i| imports[i as usize]))
        {
            return Err(invalid("exports do not match these dependency versions"));
        }
        slots.insert(self.owner, imports.len() as u32);
        let mut out = Encoder {
            slots: Some(slots),
            ..Encoder::default()
        };
        out.bytes.extend_from_slice(VERIFIED_MAGIC);
        out.write(&imports.len());
        durable_fields!(write_fields, state, out);
        if let Some(error) = out.failure {
            return Err(error);
        }
        Ok(out.bytes)
    }

    /// Restore a matching entry from the trusted local verified-module store.
    ///
    /// This does not replay proofs. The caller must first check the record's
    /// integrity and exact source, checker, policy and dependency keys, then
    /// supply that same validated import closure in stable module-key order.
    /// Never use this for arbitrary bytes or untrusted proof certificates.
    pub fn restore_verified_exports(
        bytes: &[u8],
        owner: u32,
        imports: &[&ModuleArtifact],
        limits: DecoderLimits,
    ) -> Result<Self> {
        let (mut input, publication) = decoder(bytes, owner, imports, limits)?;
        if input.take(VERIFIED_MAGIC.len())? != VERIFIED_MAGIC
            || input.read::<usize>()? != imports.len()
        {
            return Err(invalid("invalid verified module export header"));
        }
        durable_fields!(read_verified, state, input);
        validate_decoded(&state, &mut input)?;

        // Pin this fresh publication to the exact live objects currently
        // supplying its imports. Never resurrect an address from another run.
        let mut state = state;
        state.publication = publication;
        seal_local_scope(state, owner)
    }
}

fn decoder<'a>(
    bytes: &'a [u8],
    owner: u32,
    imports: &'a [&'a ModuleArtifact],
    limits: DecoderLimits,
) -> Result<(Decoder<'a>, Publication)> {
    check_shape(owner, imports)?;
    let mut budget = DecoderBudget::new(limits);
    budget.admit_input(bytes.len() as u128)?;
    let mut input = Decoder {
        bytes,
        position: 0,
        budget,
        depth: 0,
        terms: Vec::new(),
        last_term_height: 0,
        typing: GlobalTyping::from_lookup(|_| None),
        imports: None,
        imported_objects: HashMap::new(),
        local_objects: BTreeMap::new(),
        references: BTreeSet::new(),
        owner,
    };
    let mut by_owner = HashMap::with_capacity(imports.len());
    for &module in imports {
        if module.owner == owner || by_owner.insert(module.owner, module.clone()).is_some() {
            return Err(invalid("duplicate verified module owner"));
        }
        if module.state.has_escape_authorities || !module.state.direct_escapes.is_empty() {
            return Err(invalid("unclean verified module dependency"));
        }
        // Builtin IDs have no single module owner. Check duplicate builtin
        // definitions even when they arrive along independent branches.
        for (&id, info) in module
            .state
            .closure
            .objects()
            .range(GlobalId::owner_range(BUILTIN_MODULE_ID))
        {
            if input
                .imported_objects
                .insert(id, info)
                .is_some_and(|old| old != info)
            {
                return Err(invalid("conflicting imported builtin"));
            }
        }
    }
    let publication = Publication::from_verified_imports(&by_owner)
        .ok_or_else(|| invalid("missing or mismatched verified module dependency"))?;
    input.imports = Some(Imports {
        slots: imports,
        by_owner: Arc::new(by_owner),
    });
    Ok((input, publication))
}

fn validate_decoded(state: &ExportedModuleState, input: &mut Decoder<'_>) -> Result<()> {
    if input.position != input.bytes.len()
        || input.references.iter().any(|id| !input.contains_object(id))
    {
        return Err(invalid("trailing bytes or unresolved export reference"));
    }
    check_clean(input.owner, state)?;
    validate_raw_scopes(state, input)
}

mod prefix;
pub use prefix::{DeclarationEnd, DeclarationJournal};
