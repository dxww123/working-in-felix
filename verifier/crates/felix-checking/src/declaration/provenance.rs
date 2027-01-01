//! Declaration identities and proof-local provenance. Formula-level indexes
//! remain conservative for anonymous imports and artifact validation.
use super::*;
use crate::authority::{AuthoritySafety, DirectAuthorization};
use felix_kernel::ImportIx;

#[cfg(test)]
mod tests;

type Fact = FrozenCheckedCore<GlobalId>;

/// Scoped to one driver's visible, version-checked module graph. Do not
/// persist these handles or resolve them against another graph.
#[derive(Debug, PartialEq, Eq)]
enum SlotOrigin {
    Declaration {
        owner: u32,
        marker: String,
    },
    /// Every explicit gap gets its own slot, even if its closed goal is
    /// identical to an imported declaration or another gap.
    Omitted(Box<Omission>),
    /// A core-constructed logical selection instance, never a source premise.
    LogicalSelection(CoreType),
    /// Solver admission has already recorded the certified dependencies
    /// (including the definitions behind any synthetic equality).
    AdmittedSolver,
}

#[derive(Debug, PartialEq, Eq)]
struct Omission {
    owner: u32,
    marker: String,
    location: felix_syntax::Location,
}

#[derive(Clone, Copy)]
pub(super) struct SelectedFact<'a> {
    pub(super) fact: &'a Fact,
    declaration: Option<(u32, &'a str)>,
}

/// A kernel import table plus sparse source identities. An import index
/// names a particular *proof*, even if another proves the same statement.
/// Failed alternatives always truncate both tables together.
#[derive(Default, Debug)]
pub(crate) struct ProofImports {
    facts: Vec<Fact>,
    origins: Vec<(ImportIx, SlotOrigin)>,
}

impl std::ops::Deref for ProofImports {
    type Target = [Fact];

    fn deref(&self) -> &Self::Target {
        &self.facts
    }
}

impl crate::obvious::AutoImports for ProofImports {
    fn anonymous_slot(&self, fact: &Fact) -> Option<ImportIx> {
        self.facts
            .iter()
            .enumerate()
            .find(|(i, f)| *f == fact && self.origin(ImportIx(*i)).is_none())
            .map(|(i, _)| ImportIx(i))
    }

    fn push_anonymous(&mut self, fact: Fact) {
        self.push(fact);
    }

    fn truncate(&mut self, len: usize) {
        self.truncate(len);
    }
}

impl ProofImports {
    pub(super) fn push(&mut self, fact: Fact) {
        self.facts.push(fact);
    }

    fn push_identified(&mut self, fact: &Fact, origin: SlotOrigin) -> ImportIx {
        let ix = ImportIx(self.len());
        self.facts.push(fact.clone());
        self.origins.push((ix, origin));
        ix
    }

    /// Construct the trusted formula locally. In particular a matching anonymous
    /// import or source axiom must never acquire this origin by interning.
    pub(super) fn selection(&mut self, ty: CoreType) -> crate::kernel_helpers::ProofImport<'_> {
        let origin = SlotOrigin::LogicalSelection(ty.clone());
        let ix = match self.origins.iter().find(|(_, o)| *o == origin) {
            Some((ix, _)) => *ix,
            None => {
                let witness = felix_core::logical_selection_witness(ty).eliminate_void();
                self.push_identified(&witness, origin)
            }
        };
        (ix, &self.facts[ix.0])
    }

    pub(super) fn push_omitted(
        &mut self,
        fact: &Fact,
        owner: u32,
        marker: &str,
        location: &felix_syntax::Location,
    ) -> ImportIx {
        self.push_identified(
            fact,
            SlotOrigin::Omitted(Box::new(Omission {
                owner,
                marker: marker.to_owned(),
                location: location.clone(),
            })),
        )
    }

    /// Consume the committed source events in occurrence order. Even a
    /// subproof unused by the final theorem still contains a direct escape.
    /// Speculative suffixes have already been removed by truncate().
    pub(super) fn into_omissions(
        self,
        owner: u32,
        marker: &str,
    ) -> Result<Vec<felix_syntax::Location>, CheckingError> {
        let mut locations = Vec::new();
        for (ix, origin) in self.origins {
            if let SlotOrigin::Omitted(event) = origin {
                if ix.0 >= self.facts.len() || event.owner != owner || event.marker != marker {
                    return Err(CheckingError::ProofStepMismatch(
                        "omission does not belong to this proof".into(),
                    ));
                }
                locations.push(event.location);
            }
        }
        Ok(locations)
    }

    pub(super) fn truncate(&mut self, len: usize) {
        self.facts.truncate(len);
        while self.origins.last().is_some_and(|(ix, _)| ix.0 >= len) {
            self.origins.pop();
        }
    }

    /// Solver admission allocates a new suffix and never interns its contents.
    /// Local search must receive the full table so it can check slot origins.
    pub(super) fn append_buffer(&mut self) -> &mut Vec<Fact> {
        &mut self.facts
    }

    fn origin(&self, ix: ImportIx) -> Option<&SlotOrigin> {
        let index = self.origins.binary_search_by_key(&ix, |(i, _)| *i).ok()?;
        Some(&self.origins[index].1)
    }

    /// Only the kernel-referenced solver slots were accounted for. Unused
    /// candidates stay anonymous, as does the new slot of a sealed lemma.
    pub(super) fn bind_solver_slots(&mut self, used: &[solver::UsedPremise<'_>]) {
        for dependency in used {
            if let Some(ix) = dependency.slot {
                debug_assert_eq!(self.get(ix.0), Some(&dependency.premise.fact));
                debug_assert!(self.origins.last().is_none_or(|(i, _)| *i < ix));
                self.origins.push((ix, SlotOrigin::AdmittedSolver));
            }
        }
    }

    pub(super) fn intern(&mut self, selected: SelectedFact<'_>) -> ImportIx {
        let Some((owner, marker)) = selected.declaration else {
            return self.intern_anonymous(selected.fact);
        };
        for (i, fact) in self.facts.iter().enumerate() {
            if fact != selected.fact {
                continue;
            }
            if matches!(self.origin(ImportIx(i)), Some(SlotOrigin::Declaration {
                owner: existing_owner, marker: existing_marker
            }) if *existing_owner == owner && existing_marker == marker)
            {
                return ImportIx(i);
            }
        }
        self.push_identified(
            selected.fact,
            SlotOrigin::Declaration {
                owner,
                marker: marker.to_owned(),
            },
        )
    }
}

pub(super) struct ReplayProvenance {
    safety: AuthoritySafety,
    requests: BTreeSet<PreparedRequestId>,
}

impl ModuleDriver {
    fn declaration(&self, name: &str, fact: &Fact) -> Option<(u32, &FactAuthority)> {
        let (owner, stored) = self.facts.get_with_owner(name)?;
        let (auth_owner, authority) = self.authorities.get_with_owner(name)?;
        (owner == auth_owner && authority.marker == name && stored == fact)
            .then_some((owner, authority))
    }

    pub(super) fn selected_fact<'a>(&self, name: &'a str, fact: &'a Fact) -> SelectedFact<'a> {
        let declaration = self.declaration(name, fact).map(|(owner, _)| (owner, name));
        SelectedFact { fact, declaration }
    }

    /// Register source declarations or aliases of generated facts. The latter
    /// may have only anonymous records. Propagate pending header
    /// recursion-precondition escape/ATP provenance for declaration-level facts,
    /// and upgrade `CheckedKernelConstruction` to `CheckedSourceProof` whenever
    /// ATP requests were required to establish the fact (e.g. `ReplacePred`
    /// functionality or header/body ATP side conditions).
    pub(super) fn publish_authority(&mut self, key: String, mut authority: FactAuthority) {
        if self.current_proof_requests.is_none() && self.current_module != BUILTIN_MODULE_ID {
            authority.safety = authority.safety.combine(self.pending_header_provenance.0);
            if let Some(fact) = self.facts.get(&key).cloned() {
                if !self.pending_header_provenance.1.is_empty() {
                    self.requests_by_fact
                        .entry(fact.clone())
                        .or_default()
                        .entry(self.current_module)
                        .or_default()
                        .extend(self.pending_header_provenance.1.iter().copied());
                }
                if matches!(
                    authority.authorization,
                    DirectAuthorization::CheckedKernelConstruction(_)
                        | DirectAuthorization::CheckedSourceProof { .. }
                ) {
                    self.apply_recorded_provenance_to_authority(&fact, &mut authority);
                }
            }
        }
        self.install_authority(key, authority);
    }

    /// Admission of a checked kernel construction uses its own input
    /// evidence and header, never the union for its output proposition.
    pub(super) fn publish_replayed_authority(
        &mut self,
        key: String,
        descriptor: KernelConstructionDescriptor,
        inherited: AuthoritySafety,
        provenance: ReplayProvenance,
    ) {
        let mut authority = FactAuthority::kernel(key.clone(), descriptor);
        authority.safety = inherited.combine(provenance.safety);
        if !provenance.requests.is_empty() {
            Self::merge_requests(
                &mut authority,
                &PreparedRequestSet::from(provenance.requests),
            );
        }
        self.install_authority(key, authority);
    }

    pub(super) fn install_authority(&mut self, key: String, authority: FactAuthority) {
        if !authority.safety.is_clean() {
            self.has_escape_authorities = true;
            if self.current_module != BUILTIN_MODULE_ID {
                if let Some(audit) = &mut self.current_proof_requests {
                    audit.escapes = audit.escapes.union(authority.safety.escapes());
                    if let Some(fact) = self.facts.get(&key).cloned() {
                        audit.published_facts.insert(fact);
                    }
                } else if let Some(fact) = self.facts.get(&key).cloned() {
                    self.record_fact_safety(&fact, authority.safety);
                }
            }
        }
        let is_escape = !authority.safety.is_clean();
        self.authorities.insert(key, authority);
        if is_escape || self.escape_authority_cache.borrow().is_some() {
            self.escape_authority_cache.borrow_mut().take();
        }
    }

    pub(super) fn record_replayed_fact_dependencies(
        &mut self,
        fact: &FrozenCheckedCore<GlobalId>,
        imports: &[FrozenCheckedCore<GlobalId>],
    ) -> ReplayProvenance {
        let mut safety = self.imports_safety(imports);
        let mut requests = std::collections::BTreeSet::new();
        for imported in imports {
            if let Some(by_owner) = self.requests_by_fact.get(imported) {
                for (owner, ids) in by_owner {
                    if self.is_module_visible(*owner) {
                        requests.extend(ids.iter().copied());
                    }
                }
            }
        }
        if self.current_module != BUILTIN_MODULE_ID {
            safety = safety.combine(self.pending_header_provenance.0);
            requests.extend(self.pending_header_provenance.1.iter().copied());
        }
        if let Some(audit) = &mut self.current_proof_requests {
            audit.requests.extend(requests.iter().copied());
            audit.escapes = audit.escapes.union(safety.escapes());
            audit.published_facts.insert(fact.clone());
            self.current_proof_safety = self.current_proof_safety.combine(safety);
        } else {
            self.record_fact_safety(fact, safety);
            if !requests.is_empty() {
                self.requests_by_fact
                    .entry(fact.clone())
                    .or_default()
                    .entry(self.current_module)
                    .or_default()
                    .extend(requests.iter().copied());
            }
        }
        ReplayProvenance { safety, requests }
    }

    /// A generated alias without its own proof identity inherits every local
    /// record for this formula. Never use this for a named proof audit.
    pub(super) fn apply_recorded_provenance_to_authority(
        &self,
        fact: &FrozenCheckedCore<GlobalId>,
        authority: &mut FactAuthority,
    ) {
        if self.current_module == BUILTIN_MODULE_ID {
            return;
        }
        if let Some(recorded_safety) = self
            .safety_by_fact
            .get(fact)
            .and_then(|owners| owners.get(&self.current_module))
        {
            authority.safety = authority.safety.combine(*recorded_safety);
        }
        if let Some(reqs) = self
            .requests_by_fact
            .get(fact)
            .and_then(|owners| owners.get(&self.current_module))
        {
            Self::merge_requests(authority, reqs);
        }
    }

    fn merge_requests(authority: &mut FactAuthority, reqs: &PreparedRequestSet) {
        if reqs.is_empty() {
            return;
        }
        match &mut authority.authorization {
            DirectAuthorization::CheckedKernelConstruction(_) => {
                authority.authorization = DirectAuthorization::CheckedSourceProof {
                    external_requests: reqs.0.clone(),
                };
            }
            DirectAuthorization::CheckedSourceProof { external_requests } => {
                let mut combined = reqs.clone();
                combined.merge(&PreparedRequestSet(external_requests.clone()));
                *external_requests = combined.0;
            }
            DirectAuthorization::SourceAxiomAuthorization
            | DirectAuthorization::OmittedAuthorization => {}
        }
    }

    /// Finalize all aliases published by this declaration (including generated
    /// realization laws). The content index also contains other declarations
    /// and must never be read back as the audit of this particular proof.
    pub(super) fn sync_published_authority_provenance(
        &mut self,
        key: &str,
        safety: AuthoritySafety,
        requests: &PreparedRequestSet,
    ) {
        if self.current_module == BUILTIN_MODULE_ID {
            return;
        }
        let Some((fact_owner, fact)) = self.facts.get_with_owner(key) else {
            return;
        };
        if fact_owner != self.current_module {
            return;
        }
        let fact = fact.clone();
        let Some((auth_owner, existing)) = self.authorities.get_with_owner(key) else {
            return;
        };
        if auth_owner != self.current_module {
            return;
        }
        let existing = existing.clone();
        let mut updated = existing.clone();
        updated.safety = updated.safety.combine(safety);
        Self::merge_requests(&mut updated, requests);
        if !updated.safety.is_clean() {
            self.has_escape_authorities = true;
            self.record_fact_safety(&fact, updated.safety);
        }
        let changed_request_storage = matches!(
            (&existing.authorization, &updated.authorization),
            (
                crate::authority::DirectAuthorization::CheckedSourceProof { external_requests: before },
                crate::authority::DirectAuthorization::CheckedSourceProof { external_requests: after },
            ) if !Arc::ptr_eq(before, after)
        );
        if updated != existing || changed_request_storage {
            self.authorities.insert(key.to_string(), updated);
            self.escape_authority_cache.borrow_mut().take();
        }
    }

    /// Only internally constructed names can use the NUL prefix. A stale
    /// alias or an incomplete pair must fall back to the anonymous index.
    fn alias_sources(&self, name: &str) -> Option<[(String, Fact); 2]> {
        let pair = name.strip_prefix("\0__transparent_alias_")?;
        let (first, second) = pair.split_once('_')?;
        let first = GlobalId(first.parse().ok()?);
        let second = GlobalId(second.parse().ok()?);
        if first == second {
            return None;
        }
        Some([
            self.visible_definition_fact(first)?.clone(),
            self.visible_definition_fact(second)?.clone(),
        ])
    }

    pub(super) fn note_premise_used(&mut self, name: &str, fact: &Fact) {
        if let Some(sources) = self.alias_sources(name) {
            for (definition, equation) in sources {
                self.note_import(&definition, &equation);
            }
        } else {
            self.note_import(name, fact);
        }
    }

    fn note_import(&mut self, name: &str, fact: &Fact) {
        if self.note_named_import(name, fact, None) {
            return;
        }
        // Unlabelled generated facts and unresolved aliases have no unique
        // proof identity. Keep the union over all visible equal statements.
        if let Some(alias) = self.facts.get(name).filter(|f| *f != fact).cloned() {
            self.note_imports_safety(std::slice::from_ref(&alias));
        }
        self.note_imports_safety(std::slice::from_ref(fact));
    }

    fn note_named_import(&mut self, name: &str, fact: &Fact, expected_owner: Option<u32>) -> bool {
        let Some((owner, authority)) = self.declaration(name, fact) else {
            return false;
        };
        if expected_owner.is_some_and(|expected| expected != owner) {
            return false;
        }
        let safety = authority.safety;
        let requests = match &authority.authorization {
            DirectAuthorization::CheckedSourceProof { external_requests }
                if !external_requests.is_empty() =>
            {
                // These are *pending diagnostic assumptions*. They cannot be
                // published. Preserve every outstanding visible request for
                // this proposition until the diagnostic run is discarded.
                let mut ids = PreparedRequestSet(external_requests.clone());
                if let Some(by_owner) = self.requests_by_fact.get(fact) {
                    for (source, pending) in by_owner {
                        if self.is_module_visible(*source) {
                            ids.merge(pending);
                        }
                    }
                }
                Some(ids)
            }
            // These legacy authorizations cannot carry header request IDs.
            DirectAuthorization::SourceAxiomAuthorization
            | DirectAuthorization::OmittedAuthorization => self
                .requests_by_fact
                .get(fact)
                .and_then(|m| m.get(&owner))
                .cloned(),
            _ => None,
        };
        if let Some(audit) = &mut self.current_proof_requests {
            self.current_proof_safety = self.current_proof_safety.combine(safety);
            audit.escapes = audit.escapes.union(safety.escapes());
            if let Some(ids) = requests {
                audit.requests.extend(ids.iter().copied());
            }
        } else {
            self.pending_header_provenance.0 = self.pending_header_provenance.0.combine(safety);
            if let Some(ids) = requests {
                self.pending_header_provenance.1.extend(ids.iter().copied());
            }
        }
        true
    }

    pub(super) fn note_safety(&mut self, safety: crate::authority::AuthoritySafety) {
        self.current_proof_safety = self.current_proof_safety.combine(safety);
        if let Some(audit) = &mut self.current_proof_requests {
            audit.escapes = audit.escapes.union(safety.escapes());
        }
    }

    pub(super) fn imports_safety(
        &self,
        imports: &[FrozenCheckedCore<GlobalId>],
    ) -> crate::authority::AuthoritySafety {
        let mut safety = crate::authority::AuthoritySafety::Clean;
        for fact in imports {
            if let Some(by_owner) = self.safety_by_fact.get(fact) {
                for (owner, inherited) in by_owner {
                    if self.is_module_visible(*owner) {
                        safety = safety.combine(*inherited);
                    }
                }
            }
        }
        if self.has_escape_authorities && !imports.is_empty() {
            let mut cache_ref = self.escape_authority_cache.borrow_mut();
            let escape_names = cache_ref.get_or_insert_with(|| {
                self.authorities
                    .iter()
                    .filter(|(_, auth)| !auth.safety.is_clean())
                    .map(|(name, _)| name.clone())
                    .collect()
            });
            for name in escape_names.iter() {
                if let Some(auth) = self.authorities.get(name) {
                    if !auth.safety.is_clean() {
                        if let Some(fact) = self.facts.get(name) {
                            if imports.iter().any(|imp| imp.term() == fact.term()) {
                                safety = safety.combine(auth.safety);
                            }
                        }
                    }
                }
            }
        }
        safety
    }

    pub(super) fn record_fact_safety(
        &mut self,
        fact: &FrozenCheckedCore<GlobalId>,
        safety: crate::authority::AuthoritySafety,
    ) {
        if !safety.is_clean() {
            self.safety_by_fact
                .entry(fact.clone())
                .or_default()
                .entry(self.current_module)
                .and_modify(|existing| *existing = existing.combine(safety))
                .or_insert(safety);
        }
    }

    pub(super) fn note_imports_safety(&mut self, imports: &[FrozenCheckedCore<GlobalId>]) {
        let requests_by_fact = &self.requests_by_fact;
        let visible_modules = self.visible_modules.as_deref();
        let requests = imports
            .iter()
            .filter_map(|fact| requests_by_fact.get(fact))
            .flatten()
            .filter(|(owner, _)| is_owner_visible(visible_modules, **owner))
            .flat_map(|(_, ids)| ids.iter().copied());
        let safety = self.imports_safety(imports);
        if let Some(audit) = &mut self.current_proof_requests {
            audit.requests.extend(requests);
            audit.escapes = audit.escapes.union(safety.escapes());
            self.current_proof_safety = self.current_proof_safety.combine(safety);
        } else {
            self.pending_header_provenance.0 = self.pending_header_provenance.0.combine(safety);
            self.pending_header_provenance.1.extend(requests);
            if !safety.is_clean() {
                self.has_escape_authorities = true;
            }
        }
    }

    /// Record escape and ATP provenance ONLY for the `imports` entries actually
    /// referenced by a kernel-replayed `derivation`, so speculative unused imports
    /// (e.g. unrelated `Composition` theorems in `Calc` or unused defining equations)
    /// cannot taint clean proofs with unrelated `Omitted`/`SourceAxiom`/`ATP` provenance.
    pub(super) fn note_used_imports_safety(
        &mut self,
        imports: &ProofImports,
        derivation: &felix_kernel::KernelDerivation<GlobalId>,
    ) {
        if imports.is_empty()
            || (!self.has_escape_authorities
                && self.safety_by_fact.is_empty()
                && self.requests_by_fact.is_empty()
                && !imports
                    .origins
                    .iter()
                    .any(|(_, o)| matches!(o, SlotOrigin::Omitted(_))))
        {
            return;
        }
        let (used_imps, _) = derivation.used_imports_and_external_hypotheses();
        if used_imps.is_empty() {
            return;
        }
        let mut anonymous = Vec::new();
        for index in used_imps {
            let Some(fact) = imports.get(index.0) else {
                continue;
            };
            match imports.origin(index) {
                Some(SlotOrigin::AdmittedSolver | SlotOrigin::LogicalSelection(_)) => continue,
                Some(SlotOrigin::Omitted(_)) => self.note_safety(AuthoritySafety::from_escapes(
                    crate::authority::EscapeKinds::OMITTED,
                )),
                Some(SlotOrigin::Declaration { owner, marker })
                    if self.note_named_import(marker, fact, Some(*owner)) =>
                {
                    continue
                }
                _ => anonymous.push(fact.clone()),
            }
        }
        if !anonymous.is_empty() {
            self.note_imports_safety(&anonymous);
        }
    }
}
