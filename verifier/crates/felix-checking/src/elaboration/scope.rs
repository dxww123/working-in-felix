//! Lexical binders, structure evidence and scoped guards.
use super::*;

/// Kind of structure evidence attached to a lexical binder position.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StructVarEvidence {
    /// Declared directly as a structure binder (`Let $G$ be a magma`).
    /// Blocks raw set operations, acts as an implicit receiver, and supplies
    /// a structure reconstruction interface.
    Designated,
    /// Established by an active in-scope structure proposition (`Suppose`,
    /// `Assume`, proved `Have`/`Subclaim`, or implication antecedent).
    /// Blocks raw set operations and supplies a reconstruction interface while in
    /// scope, but does not act as an implicit receiver.
    Asserted,
    /// Equality alias (`Let $N = R$`) whose RHS is a structure expression.
    /// Blocks raw set operations (`carrier_cast_bypass.tex`), but supplies neither
    /// an implicit receiver nor a reconstruction interface.
    Alias,
    /// Protect records inferred from an equation, an ordinary noun's
    /// definition or a later assertion. None gives a source type here.
    RecordOnly,
}

/// Lexical scope stack for elaboration (nearest binder at the back of `binders`).
#[derive(Clone, Debug)]
pub struct ElaborationScope {
    binders: Vec<(String, CoreType)>,
    /// Display-only declaration locations parallel to `binders`.
    binder_locations: Vec<Option<felix_syntax::Location>>,
    /// Active structure variable bindings `(binder_pos, struct_marker, evidence)`
    /// keyed by absolute position in `binders` (never by name), so inner binder shadowing
    /// can neither pop nor hijack an outer structure binder's annotation.
    struct_owners: Vec<(usize, String, StructVarEvidence)>,
    /// Position in `binders` of the implicit contextual receiver binder when elaborating
    /// a `Block::Abbreviation` body (matching Haskell `lexicalContextualBinder`).
    contextual_binder_pos: Option<usize>,
    /// Accumulated contextual field requirements (`field_sym -> field_owner`) recorded when
    /// an abbreviation body falls back to `contextual_binder_pos`.
    contextual_requirements: ContextualRequirements,
    /// Active local guard propositions `(binder_depth_when_pushed, guard_prop)` in scope
    /// for discharging formation contracts (e.g., `Block::RecursiveDefinition` calls).
    active_guards: Vec<(usize, CanonicalTerm<GlobalId>)>,
}

impl Default for ElaborationScope {
    fn default() -> Self {
        Self::new()
    }
}

impl ElaborationScope {
    pub fn new() -> Self {
        Self {
            binders: Vec::new(),
            binder_locations: Vec::new(),
            struct_owners: Vec::new(),
            contextual_binder_pos: None,
            contextual_requirements: ContextualRequirements::new(),
            active_guards: Vec::new(),
        }
    }

    /// Temporarily expose checked assumptions and their structure refinements.
    /// Preserve other effects such as contextual field requirements.
    pub(super) fn with_local_evidence<T>(
        &mut self,
        run: impl FnOnce(&mut Self) -> Result<T, ElaborationError>,
    ) -> Result<T, ElaborationError> {
        let guards = self.active_guards_len();
        let owners = self.struct_owners_len();
        let result = run(self);
        self.truncate_struct_owners(owners);
        self.truncate_guards(guards);
        result
    }

    pub fn push_guard(&mut self, guard: CanonicalTerm<GlobalId>) {
        if guard != CanonicalTerm::Truth {
            self.active_guards.push((self.binders.len(), guard));
        }
    }

    pub fn active_guards_len(&self) -> usize {
        self.active_guards.len()
    }

    pub fn truncate_guards(&mut self, len: usize) {
        self.active_guards.truncate(len);
    }

    pub fn current_guards_shifted(&self) -> Vec<CanonicalTerm<GlobalId>> {
        let cur_depth = self.binders.len();
        self.active_guards
            .iter()
            .filter_map(|(d, g)| {
                if *d <= cur_depth {
                    let shift = cur_depth - *d;
                    Some(if shift == 0 {
                        g.clone()
                    } else {
                        felix_core::shift_canonical(shift, 0, g)
                    })
                } else {
                    None
                }
            })
            .collect()
    }

    /// Push the implicit outermost contextual receiver binder for elaborating a
    /// `Block::Abbreviation` body.
    pub fn push_contextual_binder(&mut self) {
        let pos = self.binders.len();
        self.binders
            .push(("\0__ctx_struct".to_string(), CoreType::Set));
        self.binder_locations.push(None);
        self.contextual_binder_pos = Some(pos);
    }

    pub fn contextual_binder_idx(&self) -> Option<usize> {
        let pos = self.contextual_binder_pos?;
        self.binders.len().checked_sub(1 + pos)
    }

    pub fn take_contextual_requirements(&mut self) -> ContextualRequirements {
        std::mem::take(&mut self.contextual_requirements)
    }

    pub fn record_contextual_requirement(
        &mut self,
        symbol: String,
        key: FieldKey,
    ) -> Result<(), ElaborationError> {
        if let Some(existing) = self.contextual_requirements.get(&symbol) {
            if existing != &key {
                return Err(ElaborationError::StructureSoundness(format!(
                    "contextual abbreviation requires incompatible structure field `\\{symbol}` (`{}` vs `{}`)",
                    existing.origin_struct, key.origin_struct
                )));
            }
        } else {
            self.contextual_requirements.insert(symbol, key);
        }
        Ok(())
    }

    pub fn name_at_debruijn(&self, idx: usize) -> Option<&str> {
        let pos = self.binders.len().checked_sub(1 + idx)?;
        self.binders.get(pos).map(|(n, _)| n.as_str())
    }

    /// Hide the variable at de Bruijn index `idx` from lexical lookup while
    /// preserving binder positions of all other variables.
    pub fn mask_debruijn(&mut self, idx: usize) {
        if let Some(pos) = self.binders.len().checked_sub(1 + idx) {
            if let Some((name, _)) = self.binders.get_mut(pos) {
                *name = "\0__masked".to_string();
                self.struct_owners.retain(|(p, _, _)| *p != pos);
            }
            if let Some(slot) = self.binder_locations.get_mut(pos) {
                *slot = None;
            }
        }
    }

    /// Reject shadowing of any active user-named local binder in scope, matching Haskell
    /// `extendTypedElaborationContext` / `extendLexicalBinders` (`Elaboration.hs:1561-1586,
    /// 9502-9510`, `R15-G6-P1-1`). Empty and `\0`-prefixed synthetic names are anonymous.
    pub fn ensure_fresh_binder(&self, name: &str) -> Result<(), ElaborationError> {
        if !name.is_empty()
            && !name.starts_with('\0')
            && self.binders.iter().any(|(existing, _)| existing == name)
        {
            return Err(ElaborationError::DuplicateParameter(format!(
                "duplicate local binder `{name}`"
            )));
        }
        Ok(())
    }

    /// Like `ensure_fresh_binder`, recording both the duplicate and prior binder source
    /// locations on `env` when a conflict is detected.
    pub(crate) fn ensure_fresh_binder_located(
        &self,
        name: &str,
        new_loc: Option<&felix_syntax::Location>,
        env: ElaborationEnv<'_>,
    ) -> Result<(), ElaborationError> {
        if !name.is_empty() && !name.starts_with('\0') {
            if let Some((_, prior_loc)) = self
                .binders
                .iter()
                .zip(&self.binder_locations)
                .find(|((existing, _), _)| existing == name)
            {
                env.record_duplicate_binder_locations(new_loc, prior_loc.as_ref());
                return Err(ElaborationError::DuplicateParameter(format!(
                    "duplicate local binder `{name}`"
                )));
            }
        }
        Ok(())
    }

    pub fn try_push(&mut self, name: String, ty: CoreType) -> Result<(), ElaborationError> {
        self.ensure_fresh_binder(&name)?;
        self.push(name, ty);
        Ok(())
    }

    pub(crate) fn try_push_located(
        &mut self,
        name: String,
        ty: CoreType,
        loc: Option<&felix_syntax::Location>,
        env: ElaborationEnv<'_>,
    ) -> Result<(), ElaborationError> {
        self.ensure_fresh_binder_located(&name, loc, env)?;
        self.push_located(name, ty, loc.cloned());
        Ok(())
    }

    pub fn try_push_struct_alias(
        &mut self,
        name: String,
        struct_marker: String,
    ) -> Result<(), ElaborationError> {
        self.ensure_fresh_binder(&name)?;
        self.push_struct_alias(name, struct_marker);
        Ok(())
    }

    pub(crate) fn try_push_struct_alias_located(
        &mut self,
        name: String,
        struct_marker: String,
        loc: Option<&felix_syntax::Location>,
        env: ElaborationEnv<'_>,
    ) -> Result<(), ElaborationError> {
        self.ensure_fresh_binder_located(&name, loc, env)?;
        self.push_struct_alias_located(name, struct_marker, loc.cloned());
        Ok(())
    }

    pub fn try_push_with_struct_evidence(
        &mut self,
        name: String,
        ty: CoreType,
        entries: &[(String, StructVarEvidence)],
    ) -> Result<(), ElaborationError> {
        self.ensure_fresh_binder(&name)?;
        self.push_with_struct_evidence(name, ty, entries);
        Ok(())
    }

    pub(crate) fn try_push_with_struct_evidence_located(
        &mut self,
        name: String,
        ty: CoreType,
        entries: &[(String, StructVarEvidence)],
        loc: Option<&felix_syntax::Location>,
        env: ElaborationEnv<'_>,
    ) -> Result<(), ElaborationError> {
        self.ensure_fresh_binder_located(&name, loc, env)?;
        self.push_with_struct_evidence_located(name, ty, entries, loc.cloned());
        Ok(())
    }

    pub fn push(&mut self, name: String, ty: CoreType) {
        self.push_located(name, ty, None);
    }

    pub(crate) fn push_located(
        &mut self,
        name: String,
        ty: CoreType,
        loc: Option<felix_syntax::Location>,
    ) {
        self.binders.push((name, ty));
        self.binder_locations.push(loc);
    }

    pub fn push_struct(&mut self, name: String, struct_marker: String) {
        self.push_struct_located(name, struct_marker, None);
    }

    pub(crate) fn push_struct_located(
        &mut self,
        name: String,
        struct_marker: String,
        loc: Option<felix_syntax::Location>,
    ) {
        let pos = self.binders.len();
        self.binders.push((name, CoreType::Set));
        self.binder_locations.push(loc);
        self.struct_owners
            .push((pos, struct_marker, StructVarEvidence::Designated));
    }

    pub fn push_struct_alias(&mut self, name: String, struct_marker: String) {
        self.push_struct_alias_located(name, struct_marker, None);
    }

    pub(crate) fn push_struct_alias_located(
        &mut self,
        name: String,
        struct_marker: String,
        loc: Option<felix_syntax::Location>,
    ) {
        let pos = self.binders.len();
        self.binders.push((name, CoreType::Set));
        self.binder_locations.push(loc);
        self.struct_owners
            .push((pos, struct_marker, StructVarEvidence::Alias));
    }

    /// Return all `(struct_marker, evidence)` entries attached to the binder at
    /// de Bruijn index `idx`, preserving exact evidence strength (`Designated`,
    /// `Asserted`, `Alias`) without ever escalating.
    pub fn struct_evidence_entries_at_debruijn(
        &self,
        idx: usize,
    ) -> Vec<(String, StructVarEvidence)> {
        let Some(pos) = self.binders.len().checked_sub(1 + idx) else {
            return Vec::new();
        };
        self.struct_owners
            .iter()
            .filter(|(p, _, _)| *p == pos)
            .map(|(_, m, ev)| (m.clone(), *ev))
            .collect()
    }

    pub fn push_with_struct_evidence(
        &mut self,
        name: String,
        ty: CoreType,
        entries: &[(String, StructVarEvidence)],
    ) {
        self.push_with_struct_evidence_located(name, ty, entries, None);
    }

    pub(crate) fn push_with_struct_evidence_located(
        &mut self,
        name: String,
        ty: CoreType,
        entries: &[(String, StructVarEvidence)],
        loc: Option<felix_syntax::Location>,
    ) {
        let pos = self.binders.len();
        self.binders.push((name, ty));
        self.binder_locations.push(loc);
        for (m, ev) in entries {
            self.struct_owners.push((pos, m.clone(), *ev));
        }
    }

    pub fn pop(&mut self) {
        if self.binders.pop().is_some() {
            self.binder_locations.pop();
            let new_len = self.binders.len();
            self.struct_owners.retain(|(pos, _, _)| *pos < new_len);
            self.active_guards.retain(|(depth, _)| *depth <= new_len);
        }
    }

    /// Collect all distinct active designated structure receivers in scope satisfying `pred`.
    /// Matches Haskell `activeStructureReceiverCandidates` (keyed by binder position so
    /// inner variable shadowing never resolves to a shadowing plain-set variable, and checking
    /// `pred` before deduplicating `pos` so multi-schema binders are never masked by a non-matching entry).
    pub fn active_structure_receiver_candidates(
        &self,
        mut pred: impl FnMut(&str) -> bool,
    ) -> Vec<(usize, String, String)> {
        let mut seen_pos = std::collections::BTreeSet::new();
        let mut out = Vec::new();
        for &(pos, ref marker, evidence) in self.struct_owners.iter().rev() {
            if evidence != StructVarEvidence::Designated
                || marker.is_empty()
                || pos >= self.binders.len()
            {
                continue;
            }
            if !pred(marker.as_str()) {
                continue;
            }
            if !seen_pos.insert(pos) {
                continue;
            }
            let idx = self.binders.len() - 1 - pos;
            let var_name = self.binders[pos].0.clone();
            out.push((idx, var_name, marker.clone()));
        }
        out
    }

    /// Resolve the implicit structure receiver for a contextual abbreviation with
    /// required `(field_sym -> field_owner)` pairs.
    ///
    /// **Soundness invariant (`probe/contextual_hijack.tex`)**: ALWAYS checks
    /// `active_structure_receiver_candidates` BEFORE `contextual_binder_idx`,
    /// so an in-scope structure binder (like `$G$ is a magma such that ...`)
    /// is never bypassed in favor of an outer contextual receiver.
    pub fn resolve_contextual_receiver(
        &mut self,
        reg: &StructureRegistry,
        reqs: &ContextualRequirements,
        sym_desc: &str,
    ) -> Result<usize, ElaborationError> {
        let candidates = self.active_structure_receiver_candidates(|sm| {
            reqs.values()
                .all(|key| reg.schema_has_field_with_key(sm, key))
        });
        match candidates.as_slice() {
            [(idx, _, _)] => Ok(*idx),
            [_, _, ..] => {
                let names: Vec<&str> = candidates.iter().map(|(_, n, _)| n.as_str()).collect();
                Err(ElaborationError::StructureSoundness(format!(
                    "contextual abbreviation `{sym_desc}` is ambiguous between active receivers {}",
                    names.join(", ")
                )))
            }
            [] => {
                if let Some(ctx_idx) = self.contextual_binder_idx() {
                    for (sym, key) in reqs {
                        self.record_contextual_requirement(sym.clone(), key.clone())?;
                    }
                    Ok(ctx_idx)
                } else {
                    Err(ElaborationError::StructureSoundness(format!(
                        "contextual abbreviation `{sym_desc}` is not available without a matching active structure receiver"
                    )))
                }
            }
        }
    }

    pub fn struct_marker_of(&self, name: &str) -> Option<&str> {
        let (idx, _) = self.lookup_debruijn(name)?;
        let pos = self.binders.len().checked_sub(1 + idx)?;
        self.struct_owners
            .iter()
            .rev()
            .find(|(p, _, _)| *p == pos)
            .map(|(_, m, _)| m.as_str())
    }

    pub fn designated_struct_marker_of(&self, name: &str) -> Option<&str> {
        let (idx, _) = self.lookup_debruijn(name)?;
        let pos = self.binders.len().checked_sub(1 + idx)?;
        self.struct_owners
            .iter()
            .rev()
            .find(|(p, m, ev)| *p == pos && *ev == StructVarEvidence::Designated && !m.is_empty())
            .map(|(_, m, _)| m.as_str())
    }

    pub fn designated_struct_markers_of(&self, name: &str) -> Vec<&str> {
        let Some((idx, _)) = self.lookup_debruijn(name) else {
            return Vec::new();
        };
        let Some(pos) = self.binders.len().checked_sub(1 + idx) else {
            return Vec::new();
        };
        let mut out = Vec::new();
        for (p, m, ev) in self.struct_owners.iter().rev() {
            if *p == pos
                && *ev == StructVarEvidence::Designated
                && !m.is_empty()
                && !out.contains(&m.as_str())
            {
                out.push(m.as_str());
            }
        }
        out
    }

    /// Return all active structure schemas established for `name` (either `Designated`
    /// or `Asserted`, explicitly excluding plain equality `Alias` entries) suitable as
    /// structure reconstruction interfaces.
    pub fn reconstruction_struct_markers_of(&self, name: &str) -> Vec<String> {
        let Some((idx, _)) = self.lookup_debruijn(name) else {
            return Vec::new();
        };
        let Some(pos) = self.binders.len().checked_sub(1 + idx) else {
            return Vec::new();
        };
        let mut out = Vec::new();
        for (p, m, ev) in self.struct_owners.iter().rev() {
            if *p == pos
                && matches!(
                    ev,
                    StructVarEvidence::Designated | StructVarEvidence::Asserted
                )
                && !m.is_empty()
                && !out.contains(m)
            {
                out.push(m.clone());
            }
        }
        out
    }

    pub fn mark_var_as_struct(&mut self, name: String, struct_marker: String) {
        if let Some((idx, _)) = self.lookup_debruijn(&name) {
            if let Some(pos) = self.binders.len().checked_sub(1 + idx) {
                self.struct_owners
                    .push((pos, struct_marker, StructVarEvidence::Designated));
            }
        }
    }

    pub fn mark_pos_as_non_receiver_struct(&mut self, pos: usize, struct_marker: String) {
        if pos < self.binders.len() {
            self.struct_owners
                .push((pos, struct_marker, StructVarEvidence::Asserted));
        }
    }

    pub(super) fn mark_record_only(&mut self, idx: usize, marker: String) {
        if let Some(pos) = self.len().checked_sub(1 + idx) {
            self.struct_owners
                .push((pos, marker, StructVarEvidence::RecordOnly));
        }
    }

    pub(super) fn source_marker_of(&self, name: &str) -> Option<&str> {
        let (idx, _) = self.lookup_debruijn(name)?;
        let pos = self.len() - 1 - idx;
        self.struct_owners
            .iter()
            .rev()
            .find(|(p, _, kind)| *p == pos && *kind != StructVarEvidence::RecordOnly)
            .map(|(_, marker, _)| marker.as_str())
    }

    pub fn struct_owners_len(&self) -> usize {
        self.struct_owners.len()
    }

    pub fn truncate_struct_owners(&mut self, len: usize) {
        self.struct_owners.truncate(len);
    }

    pub(super) fn owners(&self) -> &[StructOwnerEntry] {
        &self.struct_owners
    }

    pub fn struct_owners_snapshot(&self) -> Vec<(usize, String, StructVarEvidence)> {
        self.struct_owners.clone()
    }

    pub fn apply_struct_owners(&mut self, owners: &[(usize, String, StructVarEvidence)]) {
        for (pos, marker, evidence) in owners {
            if *pos < self.binders.len() {
                self.struct_owners.push((*pos, marker.clone(), *evidence));
            }
        }
    }

    pub fn len(&self) -> usize {
        self.binders.len()
    }

    pub fn is_empty(&self) -> bool {
        self.binders.is_empty()
    }

    pub fn lookup_debruijn(&self, name: &str) -> Option<(usize, &CoreType)> {
        self.binders
            .iter()
            .rev()
            .enumerate()
            .find(|(_, (n, _))| n == name)
            .map(|(idx, (_, ty))| (idx, ty))
    }

    pub fn core_context(&self) -> CoreContext {
        let mut ctx = CoreContext::empty();
        for (_, ty) in &self.binders {
            ctx = ctx.push(ty.clone());
        }
        ctx
    }

    pub(super) fn type_at_debruijn(&self, index: usize) -> Option<&CoreType> {
        self.binders.iter().rev().nth(index).map(|(_, ty)| ty)
    }

    pub fn binder_types(&self) -> Vec<CoreType> {
        self.binders.iter().map(|(_, ty)| ty.clone()).collect()
    }
}
