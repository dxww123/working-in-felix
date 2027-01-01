//! Structure schemas, extensional record field resources, aggregates, reducts,
//! reconstructions, instances, and constructions (`Felix.Checking.Structure`,
//! `Felix.Checking.Record`, `Felix.Checking.Instance`).

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::Arc;

use felix_core::{CanonicalTerm, FrozenCheckedCore};
use felix_syntax::abstract_ast::StructDecl;
use felix_syntax::StructAggregateEntry;

use crate::identity::{is_owner_visible, GlobalId, ModuleMask, ScopedTable};
use crate::record_proofs::{record_aggregate, record_reduct};

/// Nominal identity of a structure field, scoped to its originating module,
/// originating structure marker, and field command name.
///
/// Unrelated structures declaring the same field symbol (in the same module or
/// across distinct modules) receive distinct `FieldKey`s, selectors, and
/// projections. Child structures inheriting a field from a parent reuse the
/// parent's originating `FieldKey`.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct FieldKey {
    pub owner_module: u32,
    pub origin_struct: String,
    pub name: String,
}

impl FieldKey {
    pub fn new(
        owner_module: u32,
        origin_struct: impl Into<String>,
        name: impl Into<String>,
    ) -> Self {
        Self {
            owner_module,
            origin_struct: origin_struct.into(),
            name: name.into(),
        }
    }
}

/// Result of collecting inherited + own fields, nominal field owners `(owner_module, origin_struct)`,
/// and parent markers.
pub type CollectedStructFields = (Vec<String>, BTreeMap<String, (u32, String)>, Vec<String>);

/// Kernel-verified selector and projection resources for one nominal record field.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FieldResources {
    pub key: FieldKey,
    pub digest: [u8; 32],
    pub selector_id: GlobalId,
    pub selector_def: FrozenCheckedCore<GlobalId>,
    pub projection_id: GlobalId,
    pub projection_def: FrozenCheckedCore<GlobalId>,
    pub projection_mem: FrozenCheckedCore<GlobalId>,
    pub projection_entry: FrozenCheckedCore<GlobalId>,
    pub projection_agree: FrozenCheckedCore<GlobalId>,
}

/// Registered mathematical structure schema.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StructureSchema {
    pub marker: String,
    /// Canonical list of all field command names sorted by ascending `FieldResources::digest`
    /// (used for `record_aggregate`, `record_reduct`, `record_open_shape`, and extensionality laws).
    pub fields: Vec<String>,
    /// Presentation / positional list of all field command names (inherited parent
    /// `positional_fields` in declaration order, then own fields), used exclusively to
    /// map `StructAggregateEntry::Positional` arguments.
    pub positional_fields: Vec<String>,
    /// Map from each field command name to the originating `(owner_module, struct_marker)`
    /// that introduced it (used for nominal field identity and to reject field overrides
    /// and incompatible diamond inheritance).
    pub field_owners: BTreeMap<String, (u32, String)>,
    /// Parent structure markers.
    pub parents: Vec<String>,
    /// Number of structure parameters beyond the subject `S`.
    pub param_count: usize,
    /// Predicate global ID `M : Set -> ... -> Prop` once registered.
    pub pred_id: Option<GlobalId>,
    /// Transparent defining equation of `M`.
    pub pred_def: Option<FrozenCheckedCore<GlobalId>>,
    /// Flattened admissibility + inherited + own field-spec + axiom requirements
    /// in scope `[S = Bound(param_count), p_1 = Bound(param_count - 1), ..., p_k = Bound(0)]`
    /// (excluding `recordOpenShape`, which is built from `fields`).
    pub requirements: Vec<CanonicalTerm<GlobalId>>,
    /// Number of leading admissibility assumptions in `requirements` (from header `assumptions`).
    pub admissibility_count: usize,
    /// Kernel-replayed `{M}aggregateexact` fact.
    pub agg_exact: Option<FrozenCheckedCore<GlobalId>>,
    /// Kernel-replayed `{M}aggregateprojection_{field}` facts in `fields` order.
    pub agg_projs: Vec<FrozenCheckedCore<GlobalId>>,
    /// Kernel-replayed `{M}reductprojection_{field}` facts in `fields` order.
    pub reduct_projs: Vec<FrozenCheckedCore<GlobalId>>,
    /// Name of `{M}projectionextensionality` fact.
    pub ext_law_name: Option<String>,
}

impl StructureSchema {
    /// Index of a field symbol in this structure's ordered field layout.
    pub fn field_index(&self, field: &str) -> Option<usize> {
        self.fields.iter().position(|f| f == field)
    }

    /// Return the nominal `FieldKey` of `field` in this schema, if present.
    pub fn field_key(&self, field: &str) -> Option<FieldKey> {
        if !self.fields.iter().any(|f| f == field) {
            return None;
        }
        let (owner_module, origin_struct) = self.field_owners.get(field)?;
        Some(FieldKey {
            owner_module: *owner_module,
            origin_struct: origin_struct.clone(),
            name: field.to_string(),
        })
    }
}

/// Registry of all visible structure schemas, nominal field selector/projection resources,
/// and cached selector-distinctness proofs.
#[derive(Clone, Debug)]
pub struct StructureRegistry {
    pub(crate) schemas: ScopedTable<String, StructureSchema>,
    pub(crate) field_resources: BTreeMap<FieldKey, FieldResources>,
    /// Modules that declared/inherited each nominal field (controls visibility of
    /// field resources for untagged aggregates and projections).
    pub(crate) field_modules: BTreeMap<FieldKey, Vec<u32>>,
    /// Cached kernel-replayed `¬(sel_a = sel_b)`, oriented by the field
    /// names of the exported pair law. The key records that exact direction.
    pub(crate) selector_distinct: BTreeMap<(GlobalId, GlobalId), FrozenCheckedCore<GlobalId>>,
    /// Reverse lookup from ordered selector list to `(struct_marker, ext_law_name, proj_ids)`.
    pub(crate) ext_by_selectors: ScopedTable<Vec<GlobalId>, (String, String, Vec<GlobalId>)>,
    /// Reverse lookup indices for O(1) elaboration & ATP hot-path queries (`R18-G7-P3-8`).
    pub(crate) pred_id_index: HashMap<GlobalId, Vec<(u32, String, usize)>>,
    pub(crate) field_name_index: HashMap<String, Vec<FieldKey>>,
    pub(crate) boundary_globals: HashSet<GlobalId>,
    pub(crate) current_module: u32,
    pub(crate) visible_modules: Option<Arc<ModuleMask>>,
    pub(crate) boundary_epoch: u64,
}

impl Default for StructureRegistry {
    fn default() -> Self {
        Self::new()
    }
}

impl StructureRegistry {
    pub(crate) fn clone_owned_by(&self, owner: u32) -> Self {
        let mut field_modules = BTreeMap::new();
        for (key, owners) in &self.field_modules {
            if owners.contains(&owner) {
                let kept: Vec<u32> = owners.iter().copied().filter(|o| *o == owner).collect();
                field_modules.insert(key.clone(), kept);
            }
        }
        let mut field_resources = BTreeMap::new();
        let mut selectors = BTreeSet::new();
        for key in field_modules.keys() {
            if let Some(field) = self.field_resources.get(key) {
                selectors.insert(field.selector_id);
                field_resources.insert(key.clone(), field.clone());
            }
        }
        let selector_distinct = if selectors.is_empty() {
            BTreeMap::new()
        } else {
            self.selector_distinct
                .iter()
                .filter(|((a, b), _)| selectors.contains(a) && selectors.contains(b))
                .map(|(k, v)| (*k, v.clone()))
                .collect()
        };
        let mut out = Self {
            schemas: self.schemas.clone_owned_by(owner),
            ext_by_selectors: self.ext_by_selectors.clone_owned_by(owner),
            field_resources,
            field_modules,
            selector_distinct,
            pred_id_index: HashMap::new(),
            field_name_index: HashMap::new(),
            boundary_globals: HashSet::new(),
            current_module: owner,
            visible_modules: None,
            boundary_epoch: self.boundary_epoch.wrapping_add(1),
        };
        out.rebuild_indices();
        out
    }

    /// Rebuild `pred_id_index`, `field_name_index`, and `boundary_globals` from the
    /// authoritative `schemas` and `field_resources` tables (`R18-G7-P3-8`).
    pub(crate) fn rebuild_indices(&mut self) {
        self.pred_id_index.clear();
        self.field_name_index.clear();
        self.boundary_globals.clear();
        for (marker, bucket) in &self.schemas.entries {
            for (owner, schema) in bucket {
                if let Some(pid) = schema.pred_id {
                    self.boundary_globals.insert(pid);
                    self.pred_id_index.entry(pid).or_default().push((
                        *owner,
                        marker.clone(),
                        schema.param_count,
                    ));
                }
            }
        }
        for (key, res) in &self.field_resources {
            self.boundary_globals.insert(res.selector_id);
            self.boundary_globals.insert(res.projection_id);
            self.field_name_index
                .entry(key.name.clone())
                .or_default()
                .push(key.clone());
        }
    }

    /// Resolve a registered structure projection or selector global ID to a
    /// compact display label for diagnostics (`(is_selector, label)`).
    /// Returns `<field>` when unambiguous, or `<origin_struct>.<field>` when
    /// multiple distinct structures share the same field command name.
    pub(crate) fn display_field_global(&self, id: GlobalId) -> Option<(bool, String)> {
        if !self.boundary_globals.contains(&id) {
            return None;
        }
        for res in self.field_resources.values() {
            if res.projection_id == id || res.selector_id == id {
                let is_selector = res.selector_id == id;
                let ambiguous = self
                    .field_name_index
                    .get(&res.key.name)
                    .is_some_and(|keys| keys.len() > 1);
                let label = if ambiguous {
                    format!("{}.{}", res.key.origin_struct, res.key.name)
                } else {
                    res.key.name.clone()
                };
                return Some((is_selector, label));
            }
        }
        None
    }

    fn index_schema(&mut self, owner: u32, schema: &StructureSchema) {
        if let Some(pid) = schema.pred_id {
            self.boundary_globals.insert(pid);
            let bucket = self.pred_id_index.entry(pid).or_default();
            if !bucket
                .iter()
                .any(|(o, m, p)| *o == owner && m == &schema.marker && *p == schema.param_count)
            {
                bucket.push((owner, schema.marker.clone(), schema.param_count));
            }
        }
    }

    fn index_field_resource(&mut self, key: &FieldKey, res: &FieldResources) {
        self.boundary_globals.insert(res.selector_id);
        self.boundary_globals.insert(res.projection_id);
        let bucket = self.field_name_index.entry(key.name.clone()).or_default();
        if !bucket.contains(key) {
            bucket.push(key.clone());
        }
    }

    pub fn boundary_epoch(&self) -> u64 {
        self.boundary_epoch
    }

    pub(crate) fn merge_from(&mut self, other: &Self) -> Result<(), String> {
        // Validate all incoming tables read-only BEFORE mutating `self` so partial
        // conflicts never leak half-merged state without `O(M^3)` map cloning
        // (`R2-G3-11`, `R13-G7-P2-6`).
        self.schemas
            .validate_merge(&other.schemas)
            .map_err(|e| format!("{e:?}"))?;
        self.ext_by_selectors
            .validate_merge(&other.ext_by_selectors)
            .map_err(|e| format!("{e:?}"))?;
        for (key, field) in &other.field_resources {
            if self
                .field_resources
                .get(key)
                .is_some_and(|existing| existing != field)
            {
                return Err(format!(
                    "incompatible nominal field `{}` of `{}` (module {})",
                    key.name, key.origin_struct, key.owner_module
                ));
            }
        }
        for (key, fact) in &other.selector_distinct {
            if self
                .selector_distinct
                .get(key)
                .is_some_and(|existing| existing != fact)
            {
                return Err(format!("incompatible selector law {key:?}"));
            }
        }
        self.schemas.merge_from_validated(&other.schemas);
        for (marker, bucket) in &other.schemas.entries {
            for (owner, schema) in bucket {
                if let Some(pid) = schema.pred_id {
                    self.boundary_globals.insert(pid);
                    let entry = self.pred_id_index.entry(pid).or_default();
                    if !entry
                        .iter()
                        .any(|(o, m, p)| *o == *owner && m == marker && *p == schema.param_count)
                    {
                        entry.push((*owner, marker.clone(), schema.param_count));
                    }
                }
            }
        }
        self.ext_by_selectors
            .merge_from_validated(&other.ext_by_selectors);
        for (key, field) in &other.field_resources {
            if !self.field_resources.contains_key(key) {
                self.field_resources.insert(key.clone(), field.clone());
                self.index_field_resource(key, field);
            }
        }
        for (key, fact) in &other.selector_distinct {
            if !self.selector_distinct.contains_key(key) {
                self.selector_distinct.insert(*key, fact.clone());
            }
        }
        for (key, owners) in &other.field_modules {
            if let Some(target) = self.field_modules.get_mut(key) {
                for owner in owners {
                    if !target.contains(owner) {
                        target.push(*owner);
                    }
                }
            } else {
                self.field_modules.insert(key.clone(), owners.clone());
            }
        }
        self.boundary_epoch = self.boundary_epoch.wrapping_add(1);
        Ok(())
    }

    /// Initialize with empty schema table (builtin `record` and `onesorted_structure`
    /// are installed by `ModuleDriver::new` together with their kernel-replayed laws).
    pub fn new() -> Self {
        Self {
            schemas: ScopedTable::new(),
            field_resources: BTreeMap::new(),
            field_modules: BTreeMap::new(),
            selector_distinct: BTreeMap::new(),
            ext_by_selectors: ScopedTable::new(),
            pred_id_index: HashMap::new(),
            field_name_index: HashMap::new(),
            boundary_globals: HashSet::new(),
            current_module: 0,
            visible_modules: None,
            boundary_epoch: 1,
        }
    }

    pub fn set_current_module(&mut self, module_id: u32) {
        self.current_module = module_id;
        self.schemas.set_current_module(module_id);
        self.ext_by_selectors.set_current_module(module_id);
        self.boundary_epoch = self.boundary_epoch.wrapping_add(1);
    }

    pub fn set_module_visibility(&mut self, module_id: u32, mask: Option<Arc<ModuleMask>>) {
        self.current_module = module_id;
        self.visible_modules = mask.clone();
        self.schemas.set_module_visibility(module_id, mask.clone());
        self.ext_by_selectors.set_module_visibility(module_id, mask);
        self.boundary_epoch = self.boundary_epoch.wrapping_add(1);
    }

    pub fn mark_field_declared_in(&mut self, key: &FieldKey, owner: u32) {
        let owners = self.field_modules.entry(key.clone()).or_default();
        if !owners.contains(&owner) {
            owners.push(owner);
            self.boundary_epoch = self.boundary_epoch.wrapping_add(1);
        }
    }

    pub fn is_field_key_visible(&self, key: &FieldKey) -> bool {
        let mask = self.visible_modules.as_deref();
        match self.field_modules.get(key) {
            Some(owners) => owners.iter().any(|&o| is_owner_visible(mask, o)),
            None => mask.is_none() && self.field_resources.contains_key(key),
        }
    }

    pub fn register_field_resources(&mut self, res: FieldResources) {
        self.mark_field_declared_in(&res.key, self.current_module);
        self.index_field_resource(&res.key, &res);
        self.field_resources.insert(res.key.clone(), res);
        self.boundary_epoch = self.boundary_epoch.wrapping_add(1);
    }

    /// Lookup cached nominal field resources by exact `FieldKey`.
    pub fn field_resources_by_key(&self, key: &FieldKey) -> Option<&FieldResources> {
        self.field_resources.get(key)
    }

    /// Visibility-checked lookup of nominal field resources by exact `FieldKey`.
    pub fn visible_field_resources_by_key(&self, key: &FieldKey) -> Option<&FieldResources> {
        if !self.is_field_key_visible(key) {
            return None;
        }
        self.field_resources.get(key)
    }

    /// Lookup nominal field resources for `field` inside a specific visible `schema_marker`.
    pub fn field_resources_in_schema(
        &self,
        schema_marker: &str,
        field: &str,
    ) -> Option<&FieldResources> {
        let key = self.field_key_in_schema(schema_marker, field)?;
        self.field_resources.get(&key)
    }

    /// Visibility-checked lookup by bare field symbol name, returning `Some` ONLY
    /// when a unique visible nominal `FieldKey` matches `field_name`.
    pub fn visible_field_resources(&self, field_name: &str) -> Option<&FieldResources> {
        let key = self.resolve_unique_field_key(field_name).ok()?;
        self.visible_field_resources_by_key(&key)
    }

    /// True iff `gid` is any registered structure selector, field projection, or schema predicate.
    #[inline]
    pub fn is_boundary_global(&self, gid: GlobalId) -> bool {
        self.boundary_globals.contains(&gid)
    }

    /// Return all visible structure predicate, field selector, and field projection
    /// `GlobalId`s (used by `StructureSoundness` to recognize authorized record boundaries).
    pub fn structure_boundary_ids(&self) -> (BTreeSet<GlobalId>, BTreeSet<GlobalId>) {
        let (selectors, field_projs, schema_preds) = self.structure_boundary_sets();
        let mut excluded = field_projs;
        excluded.extend(schema_preds);
        (selectors, excluded)
    }

    /// Return disjoint authorized structure boundary sets:
    /// `(field_selectors, field_projections, schema_predicates)`.
    pub fn structure_boundary_sets(
        &self,
    ) -> (BTreeSet<GlobalId>, BTreeSet<GlobalId>, BTreeSet<GlobalId>) {
        let mut selectors = BTreeSet::new();
        let mut field_projs = BTreeSet::new();
        let mut schema_preds = BTreeSet::new();
        for (_, schema) in self.schemas.iter() {
            if let Some(pred_id) = schema.pred_id {
                schema_preds.insert(pred_id);
            }
        }
        for (key, res) in &self.field_resources {
            if self.is_field_key_visible(key) {
                selectors.insert(res.selector_id);
                field_projs.insert(res.projection_id);
            }
        }
        (selectors, field_projs, schema_preds)
    }

    /// True iff `term` is a full application `M(subject, p_1, ..., p_k)` of a visible
    /// registered structure predicate `M` (mirrors Haskell `Declaration.hs:3424-3450`,
    /// `resolveVisibleStructurePredicateApplicationLowering`).
    pub fn is_visible_structure_predicate_application(
        &self,
        term: &CanonicalTerm<GlobalId>,
    ) -> bool {
        let (CanonicalTerm::Global(pred_id), args) = term.application_spine() else {
            return false;
        };
        if args.is_empty() {
            return false;
        }
        let param_len = args.len() - 1;
        let mask = self.visible_modules.as_deref();
        self.pred_id_index.get(pred_id).is_some_and(|entries| {
            entries
                .iter()
                .any(|(owner, _, p_cnt)| *p_cnt == param_len && is_owner_visible(mask, *owner))
        })
    }

    /// Return a map from each visible field projection `GlobalId` to its
    /// corresponding nominal field selector `GlobalId`.
    pub fn projection_to_selector_map(&self) -> BTreeMap<GlobalId, GlobalId> {
        let mut map = BTreeMap::new();
        for (key, res) in &self.field_resources {
            if self.is_field_key_visible(key) {
                map.insert(res.projection_id, res.selector_id);
            }
        }
        map
    }

    /// Return all visible nominal field projection `GlobalId`s.
    pub fn visible_field_projection_ids(&self) -> BTreeSet<GlobalId> {
        let mut projs = BTreeSet::new();
        for (key, res) in &self.field_resources {
            if self.is_field_key_visible(key) {
                projs.insert(res.projection_id);
            }
        }
        projs
    }

    pub fn get_selector_distinct(
        &self,
        a: GlobalId,
        b: GlobalId,
    ) -> Option<(&FrozenCheckedCore<GlobalId>, bool)> {
        self.selector_distinct
            .get(&(a, b))
            .map(|fact| (fact, false))
            .or_else(|| self.selector_distinct.get(&(b, a)).map(|fact| (fact, true)))
    }

    pub fn insert_selector_distinct(
        &mut self,
        a: GlobalId,
        b: GlobalId,
        fact: FrozenCheckedCore<GlobalId>,
    ) {
        self.selector_distinct.insert((a, b), fact);
    }

    pub fn register_ext_for_selectors(
        &mut self,
        selectors: Vec<GlobalId>,
        marker: String,
        ext_law_name: String,
        projections: Vec<GlobalId>,
    ) {
        if !self.ext_by_selectors.contains_key(&selectors) {
            self.ext_by_selectors
                .insert(selectors, (marker, ext_law_name, projections));
        }
    }

    pub fn lookup_ext_by_selectors(
        &self,
        selectors: &[GlobalId],
    ) -> Option<&(String, String, Vec<GlobalId>)> {
        self.ext_by_selectors.get(selectors)
    }

    pub fn register_schema(&mut self, schema: StructureSchema) {
        self.index_schema(self.current_module, &schema);
        self.schemas.insert(schema.marker.clone(), schema);
        self.boundary_epoch = self.boundary_epoch.wrapping_add(1);
    }

    pub fn remove_schema(&mut self, marker: &str) -> Option<StructureSchema> {
        self.boundary_epoch = self.boundary_epoch.wrapping_add(1);
        let removed = self.schemas.remove_current(marker);
        if removed.is_some() {
            self.rebuild_indices();
        }
        removed
    }

    pub fn get_mut(&mut self, marker: &str) -> Option<&mut StructureSchema> {
        self.boundary_epoch = self.boundary_epoch.wrapping_add(1);
        self.schemas.get_mut(marker)
    }

    /// Look up the visible structure schema marker whose predicate global ID is
    /// `pred_id` and whose total argument count (`subject + param_count`) matches
    /// `total_args`.
    pub fn schema_marker_for_pred_id(&self, pred_id: GlobalId, total_args: usize) -> Option<&str> {
        let mask = self.visible_modules.as_deref();
        self.pred_id_index
            .get(&pred_id)?
            .iter()
            .find_map(|(owner, marker, param_count)| {
                (*param_count + 1 == total_args && is_owner_visible(mask, *owner))
                    .then_some(marker.as_str())
            })
    }

    /// Compute inherited + own field names, nominal originating field owners
    /// `(owner_module, origin_struct)`, and parent markers from a `StructDecl`,
    /// rejecting field overrides and incompatible diamond inheritance
    /// (`Felix.Checking.Elaboration` `ElaborationStructureFieldAlreadyInherited` /
    /// `ElaborationStructureFieldConflict`).
    pub fn collect_struct_fields_and_parents(
        &self,
        self_marker: &str,
        decl: &StructDecl,
    ) -> Result<CollectedStructFields, String> {
        let mut fields = Vec::new();
        let mut field_owners: BTreeMap<String, (u32, String)> = BTreeMap::new();
        let mut parents = Vec::new();
        let mut seen_parents = BTreeSet::new();
        for (parent_app, _) in &decl.parents {
            let parent_marker = parent_app.phrase.marker.0.clone();
            let Some((parent_mod, parent_schema)) = self.schemas.get_with_owner(&parent_marker)
            else {
                return Err(format!(
                    "structure `{self_marker}` inherits from unknown parent `{parent_marker}`"
                ));
            };
            // Distinct labeled applications of the same parameterized parent schema (e.g.
            // `tagged_over(A)` and `tagged_over(B)`) are allowed (`R18-G6-P1-4`, Haskell
            // `Schema.hs:784, 826-829, 891-895`); nullary duplicates are always exact duplicates,
            // and parameterized exact duplicates `(parent_gid, p_args)` are rejected in `blocks.rs`.
            if !seen_parents.insert(parent_marker.clone()) {
                if parent_schema.param_count == 0 {
                    return Err(format!(
                        "structure `{self_marker}` lists duplicate parent `{parent_marker}`"
                    ));
                }
                continue;
            }
            parents.push(parent_marker.clone());
            let parent_order = if parent_schema.positional_fields.is_empty() {
                &parent_schema.fields
            } else {
                &parent_schema.positional_fields
            };
            for f in parent_order {
                let owner = parent_schema
                    .field_owners
                    .get(f)
                    .cloned()
                    .unwrap_or_else(|| (parent_mod, parent_marker.clone()));
                if let Some(existing_owner) = field_owners.get(f) {
                    if existing_owner != &owner {
                        return Err(format!(
                            "structure `{self_marker}` has incompatible diamond inheritance for field `\\{f}` (originating in both `{}` and `{}`)",
                            existing_owner.1, owner.1
                        ));
                    }
                } else {
                    field_owners.insert(f.clone(), owner);
                    fields.push(f.clone());
                }
            }
        }
        let self_owner = (self.current_module, self_marker.to_string());
        for field in &decl.fields {
            let fname = &field.symbol.0;
            // Match Haskell `Structure/Schema.hs:488, 611-613` (`LocalStructureReservedCarrier`):
            // user-declared structures cannot declare a nominal `\carrier` field (`R13-G6-B31`).
            if fname == "carrier" && self.current_module != crate::identity::BUILTIN_MODULE_ID {
                return Err(format!(
                    "structure `{self_marker}` cannot declare reserved field `\\carrier`"
                ));
            }
            if let Some(existing_owner) = field_owners.get(fname) {
                if existing_owner == &self_owner {
                    return Err(format!(
                        "structure `{self_marker}` declares duplicate field `\\{fname}`"
                    ));
                }
                return Err(format!(
                    "structure `{self_marker}` cannot override inherited field `\\{fname}` from `{}`",
                    existing_owner.1
                ));
            }
            field_owners.insert(fname.clone(), self_owner.clone());
            fields.push(fname.clone());
        }
        Ok((fields, field_owners, parents))
    }

    /// Register a parsed `StructDecl`, inheriting all parent fields in presentation order.
    pub fn register_struct_decl(
        &mut self,
        marker: &str,
        decl: &StructDecl,
    ) -> Result<StructureSchema, String> {
        let (positional_fields, field_owners, parents) =
            self.collect_struct_fields_and_parents(marker, decl)?;
        let schema = StructureSchema {
            marker: marker.to_string(),
            fields: positional_fields.clone(),
            positional_fields,
            field_owners,
            parents,
            param_count: 0,
            pred_id: None,
            pred_def: None,
            requirements: Vec::new(),
            admissibility_count: 0,
            agg_exact: None,
            agg_projs: Vec::new(),
            reduct_projs: Vec::new(),
            ext_law_name: None,
        };
        self.register_schema(schema.clone());
        Ok(schema)
    }

    pub fn get(&self, marker: &str) -> Option<&StructureSchema> {
        self.schemas.get(marker)
    }

    /// Return the nominal `FieldKey` of `field` within `schema_marker`, or `None` if
    /// `schema_marker` is unknown or does not carry `field`.
    pub fn field_key_in_schema(&self, schema_marker: &str, field: &str) -> Option<FieldKey> {
        let schema = self.schemas.get(schema_marker)?;
        schema.field_key(field)
    }

    /// True iff `schema_marker` carries `expected.name` with the exact same nominal
    /// originating identity `expected`.
    pub fn schema_has_field_with_key(&self, schema_marker: &str, expected: &FieldKey) -> bool {
        self.field_key_in_schema(schema_marker, &expected.name)
            .as_ref()
            == Some(expected)
    }

    /// Resolve the unique nominal `FieldKey` declaring `field` across all visible
    /// structure schemas. Fails if no visible structure declares `field` or if two
    /// distinct originating structures introduce `field` (matching Haskell
    /// `resolveUniqueStructureField`).
    pub fn resolve_unique_field_key(&self, field: &str) -> Result<FieldKey, String> {
        let mut keys: Vec<FieldKey> = Vec::new();
        if let Some(cands) = self.field_name_index.get(field) {
            for key in cands {
                if self.is_field_key_visible(key) && !keys.contains(key) {
                    keys.push(key.clone());
                }
            }
        }
        match keys.len() {
            0 => Err(format!("unknown structure field `\\{field}`")),
            1 => Ok(keys.into_iter().next().unwrap()),
            _ => {
                let names: Vec<&str> = keys.iter().map(|k| k.origin_struct.as_str()).collect();
                Err(format!(
                    "structure field `\\{field}` is ambiguous between structures {}",
                    names.join(", ")
                ))
            }
        }
    }

    /// Return true iff any visible structure schema declares or inherits `field`.
    pub fn has_any_visible_field(&self, field: &str) -> bool {
        self.field_name_index
            .get(field)
            .is_some_and(|cands| cands.iter().any(|k| self.is_field_key_visible(k)))
    }

    /// Return the ordered selector `GlobalId`s for a registered structure schema.
    pub fn schema_selectors(&self, marker: &str) -> Option<Vec<GlobalId>> {
        let schema = self.schemas.get(marker)?;
        let mut out = Vec::with_capacity(schema.fields.len());
        for f in &schema.fields {
            let key = schema.field_key(f)?;
            out.push(self.field_resources.get(&key)?.selector_id);
        }
        Some(out)
    }

    /// Return the ordered projection `GlobalId`s for a registered structure schema.
    pub fn schema_projections(&self, marker: &str) -> Option<Vec<GlobalId>> {
        let schema = self.schemas.get(marker)?;
        let mut out = Vec::with_capacity(schema.fields.len());
        for f in &schema.fields {
            let key = schema.field_key(f)?;
            out.push(self.field_resources.get(&key)?.projection_id);
        }
        Some(out)
    }

    /// Project a field by its resolved nominal `FieldKey` from a record term.
    pub fn project_field_by_key(
        &self,
        key: &FieldKey,
        record: CanonicalTerm<GlobalId>,
    ) -> Option<CanonicalTerm<GlobalId>> {
        let res = self.visible_field_resources_by_key(key)?;
        Some(CanonicalTerm::app(
            CanonicalTerm::Global(res.projection_id),
            record,
        ))
    }

    /// Build a `record_reduct` term for `schema_marker` applied to `target`.
    pub fn build_reduct_term(
        &self,
        schema_marker: &str,
        target: CanonicalTerm<GlobalId>,
    ) -> Result<CanonicalTerm<GlobalId>, String> {
        let sels = self
            .schema_selectors(schema_marker)
            .ok_or_else(|| format!("unknown structure schema `{schema_marker}`"))?;
        let sel_terms: Vec<CanonicalTerm<GlobalId>> =
            sels.into_iter().map(CanonicalTerm::Global).collect();
        Ok(record_reduct(&sel_terms, target))
    }

    /// Order named/positional aggregate entries according to a target `StructureSchema`
    /// and encode as a functional record set `{(sel_0, v_0), ..., (sel_{n-1}, v_{n-1})}`.
    pub fn resolve_aggregate_values<E>(
        &self,
        schema_marker: Option<&str>,
        entries: &[StructAggregateEntry],
        mut eval_expr: impl FnMut(&felix_syntax::Expr) -> Result<CanonicalTerm<GlobalId>, E>,
        map_err: impl Fn(String) -> E,
    ) -> Result<CanonicalTerm<GlobalId>, E> {
        let Some(marker) = schema_marker else {
            // Untagged `\structure{\f1=v1, ...}` when all entries are named; emit in
            // canonical ascending field-digest order matching Haskell `compileStructureAggregateValues`.
            let mut seen_keys = BTreeSet::new();
            let mut keyed_pairs: Vec<([u8; 32], CanonicalTerm<GlobalId>, CanonicalTerm<GlobalId>)> =
                Vec::with_capacity(entries.len());
            for entry in entries {
                match entry {
                    StructAggregateEntry::Named { symbol, value, .. } => {
                        let key = self.resolve_unique_field_key(&symbol.0).map_err(&map_err)?;
                        if !seen_keys.insert(key.clone()) {
                            return Err(map_err(format!(
                                "duplicate field `\\{}` in untagged aggregate",
                                symbol.0
                            )));
                        }
                        let res = self.visible_field_resources_by_key(&key).ok_or_else(|| {
                            map_err(format!(
                                "unknown field `\\{}` in untagged aggregate",
                                symbol.0
                            ))
                        })?;
                        keyed_pairs.push((
                            res.digest,
                            CanonicalTerm::Global(res.selector_id),
                            eval_expr(value)?,
                        ));
                    }
                    StructAggregateEntry::Positional(_) => {
                        return Err(map_err(
                            "positional aggregate entry requires an explicit or enclosing structure schema"
                                .to_string(),
                        ));
                    }
                }
            }
            keyed_pairs.sort_by_key(|(digest, _, _)| *digest);
            let pairs: Vec<(CanonicalTerm<GlobalId>, CanonicalTerm<GlobalId>)> = keyed_pairs
                .into_iter()
                .map(|(_, sel, val)| (sel, val))
                .collect();
            return Ok(record_aggregate(&pairs));
        };
        let schema = self
            .schemas
            .get(marker)
            .ok_or_else(|| map_err(format!("unknown structure schema `{marker}`")))?;
        let positional_order = if schema.positional_fields.is_empty() {
            &schema.fields
        } else {
            &schema.positional_fields
        };
        let mut slots: Vec<Option<CanonicalTerm<GlobalId>>> = vec![None; schema.fields.len()];
        let mut next_pos = 0usize;
        let mut saw_positional = false;
        let mut saw_named = false;
        for entry in entries {
            match entry {
                StructAggregateEntry::Positional(e) => {
                    if saw_named {
                        return Err(map_err(format!(
                            "structure aggregate for `{marker}` cannot mix positional and named fields"
                        )));
                    }
                    saw_positional = true;
                    if next_pos >= positional_order.len() {
                        return Err(map_err(format!(
                            "too many positional fields for structure `{marker}`"
                        )));
                    }
                    let fname = &positional_order[next_pos];
                    let idx = schema.field_index(fname).ok_or_else(|| {
                        map_err(format!(
                            "positional field `\\{fname}` missing from canonical layout of `{marker}`"
                        ))
                    })?;
                    if slots[idx].is_some() {
                        return Err(map_err(format!(
                            "duplicate field `\\{fname}` in aggregate for structure `{marker}`"
                        )));
                    }
                    slots[idx] = Some(eval_expr(e)?);
                    next_pos += 1;
                }
                StructAggregateEntry::Named { symbol, value, .. } => {
                    if saw_positional {
                        return Err(map_err(format!(
                            "structure aggregate for `{marker}` cannot mix positional and named fields"
                        )));
                    }
                    saw_named = true;
                    let idx = schema.field_index(&symbol.0).ok_or_else(|| {
                        map_err(format!(
                            "unknown field `\\{}` for structure `{marker}`",
                            symbol.0
                        ))
                    })?;
                    if slots[idx].is_some() {
                        return Err(map_err(format!(
                            "duplicate field `\\{}` in aggregate for structure `{marker}`",
                            symbol.0
                        )));
                    }
                    slots[idx] = Some(eval_expr(value)?);
                }
            }
        }
        let mut pairs = Vec::with_capacity(schema.fields.len());
        for (i, slot) in slots.into_iter().enumerate() {
            let val = slot.ok_or_else(|| {
                map_err(format!(
                    "missing field `\\{}` in aggregate for structure `{marker}`",
                    schema.fields[i]
                ))
            })?;
            let key = schema.field_key(&schema.fields[i]).ok_or_else(|| {
                map_err(format!(
                    "missing nominal owner for field `\\{}` in structure `{marker}`",
                    schema.fields[i]
                ))
            })?;
            let res = self.field_resources.get(&key).ok_or_else(|| {
                map_err(format!(
                    "missing field resources for `\\{}`",
                    schema.fields[i]
                ))
            })?;
            pairs.push((CanonicalTerm::Global(res.selector_id), val));
        }
        Ok(record_aggregate(&pairs))
    }

    /// Encode a reconstruction `\reconstruct[M]{base}{entries...}` as a functional record
    /// aggregate where unspecified fields default to `proj_i(base)`.
    ///
    /// Enforces that `base_schemas` establishes a checked structure interface in the
    /// active scope supplying every copied (non-overridden) field with matching
    /// nominal `FieldKey` identity (matching Haskell `checkedRecordBase`).
    #[allow(clippy::too_many_arguments)]
    pub fn resolve_reconstruction_values<E>(
        &self,
        schema_marker: &str,
        base_term: &CanonicalTerm<GlobalId>,
        base_schemas: &[String],
        entries: &[StructAggregateEntry],
        mut eval_expr: impl FnMut(&felix_syntax::Expr) -> Result<CanonicalTerm<GlobalId>, E>,
        map_err: impl Fn(String) -> E,
        map_soundness_err: impl Fn(String) -> E,
    ) -> Result<CanonicalTerm<GlobalId>, E> {
        let schema = self
            .schemas
            .get(schema_marker)
            .ok_or_else(|| map_err(format!("unknown structure schema `{schema_marker}`")))?;
        let mut replacements: Vec<Option<CanonicalTerm<GlobalId>>> =
            vec![None; schema.fields.len()];
        for entry in entries {
            match entry {
                StructAggregateEntry::Positional(_) => {
                    return Err(map_err(format!(
                        "structure reconstruction for `{schema_marker}` requires named field replacements"
                    )));
                }
                StructAggregateEntry::Named { symbol, value, .. } => {
                    let idx = schema.field_index(&symbol.0).ok_or_else(|| {
                        map_err(format!(
                            "unknown field `\\{}` in reconstruction for `{schema_marker}`",
                            symbol.0
                        ))
                    })?;
                    if replacements[idx].is_some() {
                        return Err(map_err(format!(
                            "duplicate field `\\{}` in reconstruction for `{schema_marker}`",
                            symbol.0
                        )));
                    }
                    replacements[idx] = Some(eval_expr(value)?);
                }
            }
        }

        let copied_fields: Vec<&str> = schema
            .fields
            .iter()
            .zip(replacements.iter())
            .filter_map(|(field_name, rep)| rep.is_none().then_some(field_name.as_str()))
            .collect();

        if base_schemas.is_empty() {
            return Err(map_soundness_err(format!(
                "structure reconstruction for `{schema_marker}` requires a base with active structure evidence"
            )));
        }

        // Each copied field must be provided with matching nominal `FieldKey` by an
        // established base interface; if no single interface supplies all copied fields,
        // report the missing fields of the closest interface (never an empty `[]`).
        let mut best_missing: Option<(&str, Vec<&str>)> = None;
        let mut satisfied = false;
        for src_schema in base_schemas {
            let missing: Vec<&str> = copied_fields
                .iter()
                .copied()
                .filter(|field_name| {
                    let target_key = self.field_key_in_schema(schema_marker, field_name);
                    let src_key = self.field_key_in_schema(src_schema, field_name);
                    target_key.is_none() || src_key != target_key
                })
                .collect();
            if missing.is_empty() {
                satisfied = true;
                break;
            }
            let replace_best = best_missing
                .as_ref()
                .is_none_or(|(_, prev)| missing.len() < prev.len());
            if replace_best {
                best_missing = Some((src_schema.as_str(), missing));
            }
        }
        if !satisfied {
            let detail = match best_missing {
                Some((src, missing)) => format!(
                    "base structure interface `{src}` (from [{}]) does not provide copied field(s) [{}] for `{schema_marker}`",
                    base_schemas.join(", "),
                    missing.join(", "),
                ),
                None => format!(
                    "base structure interface(s) [{}] do not provide copied fields for `{schema_marker}`",
                    base_schemas.join(", "),
                ),
            };
            return Err(map_soundness_err(detail));
        }

        let mut pairs = Vec::with_capacity(schema.fields.len());
        for (field_name, replacement) in schema.fields.iter().zip(replacements) {
            let key = schema.field_key(field_name).ok_or_else(|| {
                map_err(format!(
                    "missing nominal owner for field `\\{field_name}` in `{schema_marker}`"
                ))
            })?;
            let res = self
                .field_resources
                .get(&key)
                .ok_or_else(|| map_err(format!("missing field resources for `\\{field_name}`")))?;
            let val = match replacement {
                Some(v) => v,
                None => {
                    CanonicalTerm::app(CanonicalTerm::Global(res.projection_id), base_term.clone())
                }
            };
            pairs.push((CanonicalTerm::Global(res.selector_id), val));
        }
        Ok(record_aggregate(&pairs))
    }
}
