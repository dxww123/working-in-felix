//! In-process module artifacts. Workers own their checker state; imported
//! artifacts expose only immutable, successfully completed local exports.

use super::*;
pub use codec::{DeclarationEnd, DeclarationJournal, ModuleArtifactCodecError};

mod codec;
mod composition;
mod origins;
pub(super) use origins::ModuleOrigins;

/// Composition work performed while validating one cache entry, including retries.
#[derive(Default, Debug)]
pub struct RestoreWork {
    pub compiled: u64,
    pub candidates: u64,
    pub comparisons: u64,
}

/// Strictly immutable, lock-free (`Send + Sync`) durable exports of a verified module.
/// Separating durable exports from `ModuleDriver`'s transient `RefCell` caches removes
/// the `Mutex` around `ModuleArtifact.state` without any `unsafe` code (`R13-G7-P3-3`).
#[derive(Clone, Debug)]
pub(super) struct ExportedModuleState {
    /// Local publication identity, intentionally never restored from bytes.
    publication: origins::Publication,
    pub(super) closure: ObjectClosure,
    pub(super) notions: NotionRegistry,
    pub(super) structures: StructureRegistry,
    pub(super) facts: ScopedTable<String, FrozenCheckedCore<GlobalId>>,
    pub(super) authorities: ScopedTable<String, FactAuthority>,
    pub(super) abbreviation_facts: BTreeMap<GlobalId, (String, FrozenCheckedCore<GlobalId>)>,
    pub(super) inline_abbreviations: BTreeMap<GlobalId, FrozenCheckedCore<GlobalId>>,
    pub(super) contextual_abbreviations: BTreeMap<GlobalId, ContextualRequirements>,
    pub(super) definition_facts: BTreeMap<GlobalId, (String, FrozenCheckedCore<GlobalId>)>,
    pub(super) compositions: Vec<(u32, felix_syntax::Marker)>,
    pub(super) classifications: Vec<ClassificationEntry>,
    pub(super) struct_ext_laws: BTreeMap<GlobalId, String>,
    pub(super) struct_parent_laws: BTreeMap<GlobalId, Vec<StructParentLawEntry>>,
    pub(super) struct_admissibility_laws: BTreeMap<GlobalId, Vec<StructParentLawEntry>>,
    pub(super) struct_construction_laws:
        ScopedTable<GlobalId, (String, FrozenCheckedCore<GlobalId>)>,
    pub(super) struct_construction_proj_laws:
        BTreeMap<(GlobalId, GlobalId), ConstructionProjLawList>,
    pub(super) set_construction_ext_facts:
        BTreeMap<GlobalId, (String, FrozenCheckedCore<GlobalId>)>,
    pub(super) pred_forward_views: BTreeMap<GlobalId, Vec<StructParentLawEntry>>,
    pub(super) struct_field_spec_laws: BTreeMap<(GlobalId, GlobalId), FieldSpecLawList>,
    pub(super) struct_globals: BTreeMap<GlobalId, String>,
    pub(super) struct_adjectives: ScopedSet<String>,
    pub(super) struct_nouns: ScopedSet<String>,
    pub(super) current_module_lemmas: Vec<CurrentModuleLemmaEntry>,
    pub(super) datatype_basis: Option<DatatypeBasisResources>,
    pub(super) datatypes: BTreeMap<GlobalId, DatatypeDescriptor>,
    pub(super) recursive_equation_laws:
        BTreeMap<GlobalId, Vec<(String, FrozenCheckedCore<GlobalId>)>>,
    pub(super) recursive_datatype_carriers: BTreeMap<GlobalId, GlobalId>,
    pub(super) recursive_preconditions: BTreeMap<GlobalId, RecursivePrecondition>,
    pub(super) formation_contracts: BTreeMap<GlobalId, RecursivePrecondition>,
    pub(super) direct_escapes: Vec<(crate::authority::EscapeKind, felix_syntax::Location)>,
    pub(super) direct_escape_owners: Vec<u32>,
    pub(super) requests_by_fact:
        BTreeMap<FrozenCheckedCore<GlobalId>, BTreeMap<u32, PreparedRequestSet>>,
    pub(super) safety_by_fact:
        BTreeMap<FrozenCheckedCore<GlobalId>, BTreeMap<u32, crate::authority::AuthoritySafety>>,
    pub(super) final_prelude: Option<SealedFinalPrelude>,
    pub(super) final_prelude_owner: Option<u32>,
    pub(super) saw_prelude: bool,
    pub(super) builtin_structures_installed: bool,
    pub(super) has_escape_authorities: bool,
}

/// Local exports tied to their checked import versions. Clone a published
/// artifact to share that version between branches of a dependency graph.
#[derive(Clone, Debug)]
pub struct ModuleArtifact {
    pub(super) owner: u32,
    pub(super) state: Arc<ExportedModuleState>,
}

/// Pre-merged cumulative state snapshot after checking a module (`R18-G7-P1-2`),
/// enabling downstream dependents to seed from their largest direct import and merge
/// only the missing delta artifacts instead of re-merging all transitive ancestors.
#[derive(Clone, Debug)]
pub struct ModuleSeedSnapshot {
    pub(super) owner: u32,
    origins: ModuleOrigins,
    pub(super) visible_mask: Arc<ModuleMask>,
    pub(super) state: Arc<ExportedModuleState>,
    pub(super) ground_classifications: Arc<Vec<usize>>,
    pub(super) classifications_by_concl: Arc<BTreeMap<GlobalId, Vec<usize>>>,
    typing_index: Arc<atp::TypingIndex>,
    pub(super) transparent_alias_cache: Arc<TransparentAliasCache>,
    pub(super) eligible_lemma_index: Arc<EligibleLemmaIndex>,
}

impl ModuleSeedSnapshot {
    pub fn owner(&self) -> u32 {
        self.owner
    }

    pub fn visible_mask(&self) -> &ModuleMask {
        &self.visible_mask
    }
}

impl ModuleArtifact {
    fn ensure_no_pending(&self) -> Result<(), CheckingError> {
        if !self.state.requests_by_fact.is_empty()
            || self
                .state
                .authorities
                .entries
                .values()
                .flatten()
                .any(|(_, a)| a.has_pending_requests())
        {
            return Err(artifact_error("module contains pending proof obligations"));
        }
        Ok(())
    }

    pub fn owner(&self) -> u32 {
        self.owner
    }

    /// Inspect the local export surface without exposing imported or mutable
    /// state. Unresolved modules cannot be sealed into artifacts.
    pub fn local_facts(&self) -> impl Iterator<Item = (&str, &FrozenCheckedCore<GlobalId>)> {
        self.state
            .facts
            .entries
            .iter()
            .filter_map(|(name, bucket)| {
                bucket
                    .iter()
                    .find(|(owner, _)| *owner == self.owner)
                    .map(|(_, fact)| (name.as_str(), fact))
            })
    }

    /// Count facts owned by this artifact without cloning (`R13-G7-P3-3`).
    pub fn local_fact_count(&self) -> usize {
        self.state
            .facts
            .entries
            .values()
            .filter(|bucket| bucket.iter().any(|(o, _)| *o == self.owner))
            .count()
    }

    pub fn direct_escapes(&self) -> Vec<(crate::authority::EscapeKind, felix_syntax::Location)> {
        self.state
            .direct_escapes
            .iter()
            .zip(&self.state.direct_escape_owners)
            .filter(|(_, owner)| **owner == self.owner)
            .map(|(escape, _)| escape.clone())
            .collect()
    }
}

fn artifact_error(message: impl Into<String>) -> CheckingError {
    CheckingError::ModuleArtifact(message.into())
}

fn merge_map<K: Ord + Clone, V: PartialEq + Clone>(
    target: &mut BTreeMap<K, V>,
    source: &BTreeMap<K, V>,
    field: &str,
) -> Result<(), CheckingError> {
    use std::collections::btree_map::Entry;
    for (key, value) in source {
        match target.entry(key.clone()) {
            Entry::Occupied(occ) => {
                if occ.get() != value {
                    return Err(artifact_error(format!("incompatible imported {field}")));
                }
            }
            Entry::Vacant(vac) => {
                vac.insert(value.clone());
            }
        }
    }
    Ok(())
}

/// Both import paths already deduplicate artifacts by owner. In a seed merge
/// every delta owner is also known to be absent from the seed.
fn only_owned_rows(owner: u32, state: &ExportedModuleState) -> bool {
    let is_owner_or_builtin = |o: u32| o == owner || o == BUILTIN_MODULE_ID;
    state
        .compositions
        .iter()
        .all(|(o, _)| is_owner_or_builtin(*o))
        && state
            .classifications
            .iter()
            .all(|(o, _, _, _, _)| is_owner_or_builtin(*o))
        && state
            .current_module_lemmas
            .iter()
            .all(|(o, _, _, _)| is_owner_or_builtin(*o))
        && state.direct_escape_owners.iter().all(|o| *o == owner)
}

/// A new owner contributes new local rows, but separate branches can each
/// supply part of the builtin tables. Deduplicate those by the entire row.
fn append_owned_rows<T: Clone + PartialEq>(
    target: &mut Vec<T>,
    source: &[T],
    disjoint_owner: bool,
    owner: impl Fn(&T) -> u32,
) {
    for row in source {
        if (disjoint_owner && owner(row) != BUILTIN_MODULE_ID) || !target.contains(row) {
            target.push(row.clone());
        }
    }
}

fn append_unique<T: Clone + PartialEq>(target: &mut Vec<T>, source: &[T]) {
    for value in source {
        if !target.contains(value) {
            target.push(value.clone());
        }
    }
}

fn append_unique_ord<T: Clone + Ord>(target: &mut Vec<T>, source: &[T]) {
    if source.is_empty() {
        return;
    }
    if target.len().saturating_add(source.len()) <= 16 {
        append_unique(target, source);
        return;
    }
    let mut seen: BTreeSet<&T> = target.iter().collect();
    let mut to_add = Vec::new();
    for value in source {
        if seen.insert(value) {
            to_add.push(value.clone());
        }
    }
    target.extend(to_add);
}

fn merge_lists<K: Ord + Clone, V: Ord + Clone>(
    target: &mut BTreeMap<K, Vec<V>>,
    source: &BTreeMap<K, Vec<V>>,
) {
    for (key, values) in source {
        append_unique_ord(target.entry(key.clone()).or_default(), values);
    }
}

impl ModuleDriver {
    /// Merge identities and tables after the caller has checked admission.
    fn assemble_imports(
        module_id: u32,
        mask: &Arc<ModuleMask>,
        imports: &[&ModuleArtifact],
        include_search_indices: bool,
    ) -> Result<Self, CheckingError> {
        if module_id >= (1 << 31) || !mask.contains(module_id) {
            return Err(artifact_error("invalid module identity or visibility mask"));
        }
        let mut candidate = Self::new();
        candidate.current_module = module_id;
        let mut unique = BTreeMap::<u32, &ModuleArtifact>::new();
        for artifact in imports {
            if artifact.owner == module_id || !mask.contains(artifact.owner) {
                return Err(artifact_error(
                    "artifact is outside the requested import closure",
                ));
            }
            if let Some(previous) = unique.insert(artifact.owner, artifact) {
                if !Arc::ptr_eq(&previous.state, &artifact.state) {
                    return Err(artifact_error(
                        "distinct artifacts claim the same module identity",
                    ));
                }
            }
        }
        candidate.origins.admit(&unique)?;
        for (&owner, artifact) in &unique {
            let state = artifact.state.as_ref();
            candidate.merge_exported_state_opts(
                state,
                only_owned_rows(owner, state),
                include_search_indices,
            )?;
            candidate.loaded_owners.insert(owner);
        }
        candidate.loaded_owners.insert(module_id);
        candidate.imported_builtin_structures = candidate.builtin_structures_installed;
        candidate.imported_datatype_basis = candidate.datatype_basis.is_some();
        Ok(candidate)
    }

    // The seed has already checked every pair within its own scope.
    fn validate_composition_law_overlaps_for_deltas(
        &self,
        delta_owners: &std::collections::HashSet<u32>,
    ) -> Result<(), CheckingError> {
        if !self
            .compositions
            .iter()
            .any(|(o, _)| delta_owners.contains(o))
        {
            return Ok(());
        }
        composition::validate_driver(
            self,
            |owner| u8::from(!delta_owners.contains(&owner)),
            &mut RestoreWork::default(),
        )
    }

    fn validate_composition_law_overlaps(
        &self,
        work: &mut RestoreWork,
    ) -> Result<(), CheckingError> {
        composition::validate_driver(self, |_| 0, work)
    }

    fn from_seed_snapshot(seed: ModuleSeedSnapshot) -> Self {
        let mut driver = Self::new();
        // Zero-clone O(1) ownership handoff when this is the sole/final consumer of
        // the snapshot (`R18-G7-P1-2`); falls back to cloning only when siblings share it.
        driver.loaded_owners = Arc::unwrap_or_clone(seed.visible_mask);
        driver.origins = seed.origins;
        let st = Arc::unwrap_or_clone(seed.state);
        driver.closure = st.closure;
        driver.notions = st.notions;
        driver.structures = st.structures;
        driver.facts = st.facts;
        driver.authorities = st.authorities;
        driver.abbreviation_facts = st.abbreviation_facts;
        driver.inline_abbreviations = st.inline_abbreviations;
        driver.contextual_abbreviations = st.contextual_abbreviations;
        driver.definition_facts = st.definition_facts;
        driver.compositions = st.compositions;
        driver.classifications = st.classifications;
        driver.ground_classifications = Arc::unwrap_or_clone(seed.ground_classifications);
        driver.classifications_by_concl = Arc::unwrap_or_clone(seed.classifications_by_concl);
        driver.typing_index = Arc::unwrap_or_clone(seed.typing_index);
        driver.transparent_alias_cache =
            std::cell::RefCell::new(Arc::unwrap_or_clone(seed.transparent_alias_cache));
        driver.eligible_lemma_index =
            std::cell::RefCell::new(Arc::unwrap_or_clone(seed.eligible_lemma_index));
        driver.struct_ext_laws = st.struct_ext_laws;
        driver.struct_parent_laws = st.struct_parent_laws;
        driver.struct_admissibility_laws = st.struct_admissibility_laws;
        driver.struct_construction_laws = st.struct_construction_laws;
        driver.struct_construction_proj_laws = st.struct_construction_proj_laws;
        driver.set_construction_ext_facts = st.set_construction_ext_facts;
        driver.pred_forward_views = st.pred_forward_views;
        driver.struct_field_spec_laws = st.struct_field_spec_laws;
        driver.struct_globals = st.struct_globals;
        driver.struct_adjectives = st.struct_adjectives;
        driver.struct_nouns = st.struct_nouns;
        driver.current_module_lemmas = st.current_module_lemmas;
        driver.datatype_basis = st.datatype_basis;
        driver.datatypes = st.datatypes;
        driver.recursive_equation_laws = st.recursive_equation_laws;
        driver.recursive_datatype_carriers = st.recursive_datatype_carriers;
        driver.recursive_preconditions = st.recursive_preconditions;
        driver.formation_contracts = st.formation_contracts;
        driver.direct_escapes = st.direct_escapes;
        driver.direct_escape_owners = st.direct_escape_owners;
        driver.requests_by_fact = st.requests_by_fact;
        driver.safety_by_fact = st.safety_by_fact;
        driver.final_prelude = st.final_prelude;
        driver.final_prelude_owner = st.final_prelude_owner;
        driver.saw_prelude = st.saw_prelude;
        driver.builtin_structures_installed = st.builtin_structures_installed;
        driver.has_escape_authorities = st.has_escape_authorities;
        driver.imported_builtin_structures = driver.builtin_structures_installed;
        driver.imported_datatype_basis = driver.datatype_basis.is_some();
        driver
    }

    /// Build an independent worker by seeding from a pre-merged direct import's
    /// `ModuleSeedSnapshot` and merging ONLY the missing `delta_imports` (`R18-G7-P1-2`).
    /// Semantically identical to `from_imports`, avoiding `O(sum |visible_imports|)`
    /// full re-merges across deep DAGs, and taking ownership without cloning when
    /// `seed` has refcount 1.
    pub fn from_seed_and_deltas(
        module_id: u32,
        mask: Arc<ModuleMask>,
        seed: Arc<ModuleSeedSnapshot>,
        delta_imports: &[&ModuleArtifact],
    ) -> Result<Self, CheckingError> {
        if module_id >= (1 << 31) || !mask.contains(module_id) {
            return Err(artifact_error("invalid module identity or visibility mask"));
        }
        if seed.visible_mask.contains(module_id) || !seed.visible_mask.is_subset_of(&mask) {
            return Err(artifact_error(
                "seed snapshot visibility mask is not contained in requested import closure",
            ));
        }
        let mut unique = BTreeMap::<u32, &ModuleArtifact>::new();
        for artifact in delta_imports {
            artifact.ensure_no_pending()?;
            if artifact.owner == module_id || !mask.contains(artifact.owner) {
                return Err(artifact_error(
                    "artifact is outside the requested import closure",
                ));
            }
            if seed.visible_mask.contains(artifact.owner) {
                return Err(artifact_error(
                    "delta artifact is already contained in seed snapshot visibility mask",
                ));
            }
            if let Some(previous) = unique.insert(artifact.owner, artifact) {
                if !Arc::ptr_eq(&previous.state, &artifact.state) {
                    return Err(artifact_error(
                        "distinct artifacts claim the same module identity",
                    ));
                }
            }
        }
        // The snapshot itself contains only shared handles. Reject mismatched
        // versions before a sibling worker would need to copy the actual tables.
        let mut seed = Arc::unwrap_or_clone(seed);
        seed.origins.admit(&unique)?;
        let mut candidate = Self::from_seed_snapshot(seed);
        if unique.is_empty() {
            // Single-parent chain: zero delta merges, zero overlap checks, zero index rebuilds!
            candidate.apply_module_visibility_fast(module_id, mask);
            candidate.visible_inline_abbreviations = None;
            return Ok(candidate);
        }
        let prev_class_len = candidate.classifications.len();
        let mut delta_owners = std::collections::HashSet::<u32>::with_capacity(unique.len());
        for (&owner, artifact) in &unique {
            let state = artifact.state.as_ref();
            candidate.merge_exported_state(state, only_owned_rows(owner, state))?;
            candidate.loaded_owners.insert(owner);
            delta_owners.insert(owner);
        }
        candidate.imported_builtin_structures = candidate.builtin_structures_installed;
        candidate.imported_datatype_basis = candidate.datatype_basis.is_some();
        // Targeted O(|delta|) conflict check before activating `mask` (`R19-G7-P1-1`),
        // since `seed` is guaranteed conflict-free and strictly contained in `seed.visible_mask ⊆ mask`.
        for artifact in unique.values() {
            let st = artifact.state.as_ref();
            if let Some((marker, first_module, second_module)) = candidate
                .facts
                .first_conflict_for_keys_in(st.facts.entries.keys(), &mask)
            {
                return Err(CheckingError::ConflictingFactAlias {
                    marker: marker.clone(),
                    first_module,
                    second_module,
                });
            }
            if let Some((marker, first_module, second_module)) = candidate
                .authorities
                .first_conflict_for_keys_in(st.authorities.entries.keys(), &mask)
            {
                return Err(CheckingError::ConflictingFactAlias {
                    marker: marker.clone(),
                    first_module,
                    second_module,
                });
            }
            if let Some((name, first_module, second_module)) = candidate
                .closure
                .first_name_conflict_for_keys_in(st.closure.by_name().entries.keys(), &mask)
            {
                return Err(CheckingError::ConflictingGlobalName {
                    name: name.clone(),
                    first_module,
                    second_module,
                });
            }
        }
        // Activate `mask` BEFORE validating composition-law overlaps (`R19-G4-P1-5`) so
        // `candidate.facts.get` sees every newly merged delta composition law!
        candidate.apply_module_visibility_fast(module_id, mask);
        {
            let mut alias_cache = candidate.transparent_alias_cache.borrow_mut();
            if alias_cache.indexed_visible_ptr != usize::MAX {
                for &owner in &delta_owners {
                    if !alias_cache.dirty_owners.contains(&owner) {
                        alias_cache.dirty_owners.push(owner);
                    }
                }
            }
        }
        candidate.visible_inline_abbreviations = None;
        candidate.validate_composition_law_overlaps_for_deltas(&delta_owners)?;
        candidate.index_classifications_from(prev_class_len);
        Ok(candidate)
    }

    /// Build an independent worker from the complete transitive list of imports.
    /// Supply the exact checked versions used by dependent artifacts, in any
    /// order. Rechecking a module independently creates a new version.
    /// Readiness is a scheduler concern; unrelated completed modules are never
    /// copied into this state. Failure drops the candidate without publication.
    pub fn from_imports(
        module_id: u32,
        mask: Arc<ModuleMask>,
        imports: &[&ModuleArtifact],
    ) -> Result<Self, CheckingError> {
        for artifact in imports {
            artifact.ensure_no_pending()?;
        }
        let mut candidate = Self::assemble_imports(module_id, &mask, imports, true)?;
        candidate.validate_composition_law_overlaps(&mut RestoreWork::default())?;
        // Rebuild classification indices ONCE after all transitive imports are merged
        // instead of per-import (`O(M³)` -> `O(M²)`, `R12-G7-6`).
        candidate.rebuild_classification_indices();
        candidate.enter_module_mask(module_id, mask)?;
        Ok(candidate)
    }

    fn validate_finalizable(&mut self, verb: &str) -> Result<u32, CheckingError> {
        if !self.ready_for_publication() {
            return Err(artifact_error(format!(
                "cannot {verb} a failed or pending module"
            )));
        }
        let owner = self.current_module;
        if owner >= (1 << 31) {
            return Err(artifact_error("invalid module identity"));
        }
        if self.saw_prelude && self.final_prelude.is_none() {
            self.seal_final_prelude()?;
        }
        Ok(owner)
    }

    /// Validate that a leaf module with zero downstream consumers and no cache write
    /// completed cleanly without copying or indexing an exported `ModuleArtifact` (`R15-G7-P2-3`).
    /// Returns `(local_fact_count, direct_escapes)` matching `ModuleArtifact`.
    pub fn finalize_leaf(
        mut self,
    ) -> Result<
        (
            usize,
            Vec<(crate::authority::EscapeKind, felix_syntax::Location)>,
        ),
        CheckingError,
    > {
        let owner = self.validate_finalizable("finalize")?;
        let local_fact_count = self
            .facts
            .entries
            .values()
            .filter(|bucket| bucket.iter().any(|(o, _)| *o == owner))
            .count();
        let direct_escapes = self.local_direct_escapes();
        Ok((local_fact_count, direct_escapes))
    }

    /// Seal local exports AND retain a cumulative `ModuleSeedSnapshot` so downstream direct
    /// dependents can seed from this module and merge only missing deltas (`R18-G7-P1-2`).
    pub fn finish_module_with_seed(
        mut self,
    ) -> Result<(ModuleArtifact, ModuleSeedSnapshot), CheckingError> {
        let owner = self.validate_finalizable("export")?;
        let visible_mask = self
            .visible_modules
            .clone()
            .unwrap_or_else(|| Arc::new(ModuleMask::from_ids(&[owner])));
        if self.scope_narrowed || !self.loaded_owners.is_subset_of(&visible_mask) {
            return Err(artifact_error(
                "cannot create ModuleSeedSnapshot from a scope-narrowed driver with out-of-mask state",
            ));
        }
        let artifact = self.publish_local(owner)?;
        self.origins
            .include_publication(owner, &artifact.state.publication);
        let ground_classifications = Arc::new(std::mem::take(&mut self.ground_classifications));
        let classifications_by_concl = Arc::new(std::mem::take(&mut self.classifications_by_concl));
        let typing_index = Arc::new(std::mem::take(&mut self.typing_index));
        let transparent_alias_cache = Arc::new(std::mem::take(
            &mut *self.transparent_alias_cache.borrow_mut(),
        ));
        let eligible_lemma_index =
            Arc::new(std::mem::take(&mut *self.eligible_lemma_index.borrow_mut()));
        let seed = ModuleSeedSnapshot {
            owner,
            origins: std::mem::take(&mut self.origins),
            visible_mask,
            state: Arc::new(self.into_exported()),
            ground_classifications,
            classifications_by_concl,
            typing_index,
            transparent_alias_cache,
            eligible_lemma_index,
        };
        Ok((artifact, seed))
    }

    /// Seal local exports only after all obligations have been discharged.
    /// A diagnostic request has no operation that can promote it to a proof.
    pub fn finish_module(mut self) -> Result<ModuleArtifact, CheckingError> {
        let owner = self.validate_finalizable("export")?;
        self.publish_local(owner)
    }

    fn publish_local(&mut self, owner: u32) -> Result<ModuleArtifact, CheckingError> {
        let mut state = self.local_export_state(owner)?;
        state.publication = self.origins.publication(owner)?;
        let artifact = ModuleArtifact {
            owner,
            state: Arc::new(state),
        };
        artifact.ensure_no_pending()?;
        Ok(artifact)
    }

    fn local_export_state(&self, owner: u32) -> Result<ExportedModuleState, CheckingError> {
        let mut exported = self.export_owned_state(owner);
        // Only export canonical `BUILTIN_MODULE_ID` state from the module that first introduces
        // builtin structures or datatype basis; downstream modules inherit them via their
        // transitive import closure (`R15-G7-P1-6`).
        let introduced_structs =
            self.builtin_structures_installed && !self.imported_builtin_structures;
        let introduced_dt = self.datatype_basis.is_some() && !self.imported_datatype_basis;
        if introduced_structs || introduced_dt {
            let builtins = self.export_owned_state(BUILTIN_MODULE_ID).into_exported();
            exported.merge_exported_state(&builtins, false)?;
        }
        exported.builtin_structures_installed = introduced_structs;
        if !introduced_dt {
            exported.datatype_basis = None;
        }
        exported.enter_module(owner, &[owner])?;
        Ok(exported.into_exported())
    }

    pub(super) fn into_exported(self) -> ExportedModuleState {
        ExportedModuleState {
            publication: origins::Publication::default(),
            closure: self.closure,
            notions: self.notions,
            structures: self.structures,
            facts: self.facts,
            authorities: self.authorities,
            abbreviation_facts: self.abbreviation_facts,
            inline_abbreviations: self.inline_abbreviations,
            contextual_abbreviations: self.contextual_abbreviations,
            definition_facts: self.definition_facts,
            compositions: self.compositions,
            classifications: self.classifications,
            struct_ext_laws: self.struct_ext_laws,
            struct_parent_laws: self.struct_parent_laws,
            struct_admissibility_laws: self.struct_admissibility_laws,
            struct_construction_laws: self.struct_construction_laws,
            struct_construction_proj_laws: self.struct_construction_proj_laws,
            set_construction_ext_facts: self.set_construction_ext_facts,
            pred_forward_views: self.pred_forward_views,
            struct_field_spec_laws: self.struct_field_spec_laws,
            struct_globals: self.struct_globals,
            struct_adjectives: self.struct_adjectives,
            struct_nouns: self.struct_nouns,
            current_module_lemmas: self.current_module_lemmas,
            datatype_basis: self.datatype_basis,
            datatypes: self.datatypes,
            recursive_equation_laws: self.recursive_equation_laws,
            recursive_datatype_carriers: self.recursive_datatype_carriers,
            recursive_preconditions: self.recursive_preconditions,
            formation_contracts: self.formation_contracts,
            direct_escapes: self.direct_escapes,
            direct_escape_owners: self.direct_escape_owners,
            requests_by_fact: self.requests_by_fact,
            safety_by_fact: self.safety_by_fact,
            final_prelude: self.final_prelude,
            final_prelude_owner: self.final_prelude_owner,
            saw_prelude: self.saw_prelude,
            builtin_structures_installed: self.builtin_structures_installed,
            has_escape_authorities: self.has_escape_authorities,
        }
    }

    /// Select declarations by provenance, never by name or visibility alone.
    pub(super) fn export_owned_state(&self, owner: u32) -> Self {
        let mut selected = Self::new();
        selected.current_module = owner;
        selected.closure = self.closure.clone_owned_by(owner);
        selected.facts = self.facts.clone_owned_by(owner);
        selected.authorities = self.authorities.clone_owned_by(owner);
        selected.notions = self.notions.clone_owned_by(owner);
        selected.structures = self.structures.clone_owned_by(owner);
        selected.struct_construction_laws = self.struct_construction_laws.clone_owned_by(owner);
        selected.struct_adjectives = self.struct_adjectives.clone_owned_by(owner);
        selected.struct_nouns = self.struct_nouns.clone_owned_by(owner);
        let owner_range = GlobalId::owner_range(owner);
        let owns = |id: &GlobalId| {
            self.closure
                .lookup_id(*id)
                .is_some_and(|info| info.owner == owner)
        };
        macro_rules! owned_maps {
            ($($field:ident),* $(,)?) => { $(
                selected.$field = self.$field.range(owner_range.clone()).filter(|(id, _)| owns(id))
                    .map(|(id, value)| (*id, value.clone())).collect();
            )* };
        }
        owned_maps!(
            abbreviation_facts,
            inline_abbreviations,
            contextual_abbreviations,
            definition_facts,
            struct_ext_laws,
            set_construction_ext_facts,
            struct_globals,
            datatypes,
            recursive_equation_laws,
            recursive_datatype_carriers,
            recursive_preconditions,
            formation_contracts
        );
        macro_rules! owner_lists {
            ($($field:ident),* $(,)?) => { $(
                selected.$field = self.$field.iter().filter_map(|(key, values)| {
                    let kept: Vec<_> = values.iter().filter(|entry| entry.0 == owner).cloned().collect();
                    (!kept.is_empty()).then(|| (key.clone(), kept))
                }).collect();
            )* };
        }
        owner_lists!(
            struct_parent_laws,
            struct_admissibility_laws,
            struct_construction_proj_laws,
            pred_forward_views,
            struct_field_spec_laws
        );
        selected.compositions = self
            .compositions
            .iter()
            .filter(|e| e.0 == owner)
            .cloned()
            .collect();
        selected.classifications = self
            .classifications
            .iter()
            .filter(|e| e.0 == owner)
            .cloned()
            .collect();
        selected.current_module_lemmas = self
            .current_module_lemmas
            .iter()
            .filter(|e| e.0 == owner)
            .cloned()
            .collect();
        for (fact, by_owner) in &self.requests_by_fact {
            if let Some(requests) = by_owner.get(&owner) {
                selected
                    .requests_by_fact
                    .insert(fact.clone(), BTreeMap::from([(owner, requests.clone())]));
            }
        }
        for (fact, by_owner) in &self.safety_by_fact {
            if let Some(safety) = by_owner.get(&owner) {
                selected
                    .safety_by_fact
                    .insert(fact.clone(), BTreeMap::from([(owner, *safety)]));
            }
        }
        for (escape, escape_owner) in self.direct_escapes.iter().zip(&self.direct_escape_owners) {
            if *escape_owner == owner {
                selected.direct_escapes.push(escape.clone());
                selected.direct_escape_owners.push(owner);
            }
        }
        if self.final_prelude_owner == Some(owner) {
            selected.final_prelude = self.final_prelude.clone();
            selected.final_prelude_owner = Some(owner);
            selected.saw_prelude = true;
        }
        // This basis and these schemas are canonical checked builtin resources.
        if owner == BUILTIN_MODULE_ID {
            selected.datatype_basis = self.datatype_basis.clone();
            selected.builtin_structures_installed = self.builtin_structures_installed;
        }
        selected.has_escape_authorities = selected
            .authorities
            .iter()
            .any(|(_, auth)| !auth.safety.is_clean())
            || !selected.safety_by_fact.is_empty();
        // Derived classification indices are discarded by `into_exported()` (`R14-G7-P1-3`).
        selected
    }

    pub(super) fn rebuild_classification_indices(&mut self) {
        self.ground_classifications.clear();
        self.classifications_by_concl.clear();
        self.typing_index = atp::TypingIndex::default();
        self.index_classifications_from(0);
    }

    pub(super) fn index_classifications_from(&mut self, start: usize) {
        for (offset, (_, _, premise_globals, conclusion_globals, fact)) in
            self.classifications[start..].iter().enumerate()
        {
            let index = start + offset;
            self.typing_index.add(index, fact.term());
            if premise_globals.is_empty()
                && !matches!(
                    fact.term(),
                    CanonicalTerm::Forall(_, _) | CanonicalTerm::Imp(_, _)
                )
                && !conclusion_globals.is_empty()
            {
                self.ground_classifications.push(index);
            }
            for global in conclusion_globals {
                self.classifications_by_concl
                    .entry(*global)
                    .or_default()
                    .push(index);
            }
        }
    }

    /// Called only on a private candidate. All conflicts discard that candidate.
    pub(super) fn merge_exported_state(
        &mut self,
        source: &ExportedModuleState,
        disjoint_owner: bool,
    ) -> Result<(), CheckingError> {
        self.merge_exported_state_opts(source, disjoint_owner, true)
    }

    pub(super) fn merge_exported_state_opts(
        &mut self,
        source: &ExportedModuleState,
        disjoint_owner: bool,
        include_search_indices: bool,
    ) -> Result<(), CheckingError> {
        self.closure
            .merge_from_on_candidate(&source.closure)
            .map_err(|error| artifact_error(format!("closure: {error:?}")))?;
        macro_rules! scoped_tables {
            ($($field:ident),* $(,)?) => { $(self.$field.merge_from_on_candidate(&source.$field)
                .map_err(|error| artifact_error(format!("{}: {error:?}", stringify!($field))))?;)* };
        }
        scoped_tables!(facts, authorities, struct_construction_laws);
        self.struct_adjectives
            .merge_from(&source.struct_adjectives)
            .map_err(|error| artifact_error(format!("struct_adjectives: {error:?}")))?;
        self.struct_nouns
            .merge_from(&source.struct_nouns)
            .map_err(|error| artifact_error(format!("struct_nouns: {error:?}")))?;
        self.structures
            .merge_from(&source.structures)
            .map_err(artifact_error)?;
        if include_search_indices {
            self.notions.merge_from(&source.notions);
        }
        macro_rules! maps {
            ($($field:ident),* $(,)?) => { $(merge_map(&mut self.$field, &source.$field, stringify!($field))?;)* };
        }
        maps!(
            abbreviation_facts,
            inline_abbreviations,
            contextual_abbreviations,
            definition_facts,
            struct_ext_laws,
            set_construction_ext_facts,
            struct_globals,
            datatypes,
            recursive_equation_laws,
            recursive_datatype_carriers,
            recursive_preconditions,
            formation_contracts
        );
        // Always merge `compositions` even when `include_search_indices == false` so cache
        // validation enforces cross-module composition overlap unconditionally (`R15-G4-P2-6`).
        append_owned_rows(
            &mut self.compositions,
            &source.compositions,
            disjoint_owner,
            |row| row.0,
        );
        if include_search_indices {
            macro_rules! lists {
                ($($field:ident),* $(,)?) => { $(merge_lists(&mut self.$field, &source.$field);)* };
            }
            lists!(
                struct_parent_laws,
                struct_admissibility_laws,
                struct_construction_proj_laws,
                pred_forward_views,
                struct_field_spec_laws
            );
            append_owned_rows(
                &mut self.classifications,
                &source.classifications,
                disjoint_owner,
                |row| row.0,
            );
            append_owned_rows(
                &mut self.current_module_lemmas,
                &source.current_module_lemmas,
                disjoint_owner,
                |row| row.0,
            );
        }
        for (fact, owners) in &source.requests_by_fact {
            merge_map(
                self.requests_by_fact.entry(fact.clone()).or_default(),
                owners,
                "ATP provenance",
            )?;
        }
        for (fact, owners) in &source.safety_by_fact {
            merge_map(
                self.safety_by_fact.entry(fact.clone()).or_default(),
                owners,
                "escape provenance",
            )?;
        }
        if disjoint_owner {
            self.direct_escapes
                .extend(source.direct_escapes.iter().cloned());
            self.direct_escape_owners
                .extend(source.direct_escape_owners.iter().copied());
        } else {
            for (escape, owner) in source
                .direct_escapes
                .iter()
                .zip(&source.direct_escape_owners)
            {
                if !self
                    .direct_escapes
                    .iter()
                    .zip(&self.direct_escape_owners)
                    .any(|(old_escape, old_owner)| old_escape == escape && old_owner == owner)
                {
                    self.direct_escapes.push(escape.clone());
                    self.direct_escape_owners.push(*owner);
                }
            }
        }
        if let Some(prelude) = &source.final_prelude {
            if self
                .final_prelude
                .as_ref()
                .is_some_and(|old| old != prelude)
                || self
                    .final_prelude_owner
                    .is_some_and(|old| Some(old) != source.final_prelude_owner)
            {
                return Err(artifact_error("incompatible final prelude"));
            }
            self.final_prelude = Some(prelude.clone());
            self.final_prelude_owner = source.final_prelude_owner;
        }
        if let Some(basis) = &source.datatype_basis {
            if self.datatype_basis.as_ref().is_some_and(|old| old != basis) {
                return Err(artifact_error("incompatible datatype basis"));
            }
            self.datatype_basis = Some(basis.clone());
        }
        self.saw_prelude |= source.saw_prelude;
        self.builtin_structures_installed |= source.builtin_structures_installed;
        self.has_escape_authorities |= source.has_escape_authorities;
        self.escape_authority_cache.borrow_mut().take();
        Ok(())
    }
}
