//! Claim proofs, provenance and final publication of pending claims.
use super::*;

impl ModuleDriver {
    pub(in crate::declaration) fn finish_claim_with_proof(
        &mut self,
        kind: ClaimKind,
        marker: String,
        goal: FrozenCheckedCore<GlobalId>,
        meta: ClaimEnvelopeMeta,
        proof: &Proof,
    ) -> Result<(), CheckingError> {
        let pre_realization_snapshot = self
            .pending_realization
            .as_mut()
            .and_then(|r| r.pre_realization_snapshot.take());
        let previous_audit = self
            .current_proof_requests
            .replace(SourceProofAudit::default());
        let emitted_start = self.emitted_requests.len();
        let recorded_start = self.recorded_obligations.len();
        let escapes_start = self.direct_escapes.len();
        let had_escape_authorities = self.has_escape_authorities;
        let result = self.finish_claim_with_proof_inner(kind, marker, goal, meta, proof);
        let audit = self
            .current_proof_requests
            .take()
            .expect("source proof audit is active");
        if result.is_ok() {
            let requests = PreparedRequestSet::from(audit.requests);
            let safety = crate::authority::AuthoritySafety::from_escapes(audit.escapes);
            for fact in &audit.published_facts {
                self.record_fact_safety(fact, safety);
                if !requests.is_empty() {
                    self.requests_by_fact
                        .entry(fact.clone())
                        .or_default()
                        .entry(self.current_module)
                        .or_default()
                        .merge(&requests);
                }
            }
            for alias_name in audit.aliases.keys() {
                self.sync_published_authority_provenance(alias_name, safety, &requests);
            }
        } else if let Some(snapshot) = pre_realization_snapshot {
            restore_driver_snapshot(self, snapshot);
            self.pending_recursion_preconditions.borrow_mut().clear();
            self.pending_relational_obligations.borrow_mut().clear();
            self.pending_header_provenance =
                (crate::authority::AuthoritySafety::Clean, BTreeSet::new());
        } else {
            self.emitted_requests.truncate(emitted_start);
            self.recorded_obligations.truncate(recorded_start);
            self.direct_escapes.truncate(escapes_start);
            self.direct_escape_owners.truncate(escapes_start);
            self.has_escape_authorities = had_escape_authorities;
            self.pending_header_provenance =
                (crate::authority::AuthoritySafety::Clean, BTreeSet::new());
            for (name, (fact, authority)) in audit.aliases {
                self.facts.remove_current(&name);
                self.authorities.remove_current(&name);
                self.escape_authority_cache.borrow_mut().take();
                if let Some(fact) = fact {
                    self.facts.insert(name.clone(), fact);
                }
                if let Some(authority) = authority {
                    self.publish_authority(name, authority);
                }
            }
        }
        self.current_proof_requests = previous_audit;
        result
    }

    pub(in crate::declaration) fn source_proof_request_ids(&self) -> Vec<PreparedRequestId> {
        self.current_proof_requests
            .as_ref()
            .map(|audit| audit.requests.iter().copied().collect())
            .unwrap_or_default()
    }

    pub(in crate::declaration) fn finish_claim_with_proof_inner(
        &mut self,
        kind: ClaimKind,
        marker: String,
        goal: FrozenCheckedCore<GlobalId>,
        meta: ClaimEnvelopeMeta,
        proof: &Proof,
    ) -> Result<(), CheckingError> {
        let realization = self.pending_realization.take();
        let (header_safety, header_requests) = std::mem::replace(
            &mut self.pending_header_provenance,
            (crate::authority::AuthoritySafety::Clean, BTreeSet::new()),
        );
        self.current_proof_safety = header_safety;
        if let Some(audit) = &mut self.current_proof_requests {
            audit.escapes = audit.escapes.union(header_safety.escapes());
            audit.requests.extend(header_requests);
        }
        let verify_res = self.verify_proof(&marker, &goal, &meta, proof);
        let proof_safety = self.current_proof_safety;
        self.current_proof_safety = crate::authority::AuthoritySafety::Clean;
        self.current_claim_leading_var = None;
        self.active_construction_eq = None;
        if let Some(ref real) = realization {
            self.remove_inline_abbreviation(real.head_id);
        }
        let omissions = verify_res?;
        let had_omitted = !omissions.is_empty();
        // Haskell `Instance.hs:112, 128, 169-170, 267` (`R12-G6-2`):
        // named `instance` and `construction` proofs may NEVER be omitted.
        if realization.is_some() && had_omitted {
            return Err(CheckingError::ProofStepMismatch(
                "a named instance or construction proof may not be omitted".into(),
            ));
        }
        if let Some(audit) = &mut self.current_proof_requests {
            audit.escapes = audit.escapes.union(proof_safety.escapes());
            if had_omitted {
                audit.escapes = audit.escapes.union(crate::authority::EscapeKinds::OMITTED);
            }
        }
        for location in omissions {
            self.push_direct_escape(crate::authority::EscapeKind::Omitted, location);
        }
        if had_omitted || !proof_safety.is_clean() {
            self.has_escape_authorities = true;
        }
        if let Some(real) = realization {
            // `finish_claim_with_proof` already rolls back to `pre_realization_snapshot` on `Err`,
            // eliminating a redundant 3rd deep driver clone (`R12-G7-6`).
            self.commit_verified_realization(real, &goal, had_omitted, proof_safety)?;
        } else if !marker.is_empty() {
            // Validate `ClaimKind::Classification` and `ClaimKind::Composition` shapes
            // BEFORE publishing to `self.facts` (`R13-G6-B35`, `R13-G6-B36`).
            if kind == ClaimKind::Classification {
                if let Err(err) = crate::notion::validate_classification_rule_with_header(
                    goal.term(),
                    Some((meta.vars.len(), meta.header_guard_count)),
                ) {
                    return Err(CheckingError::ProofStepMismatch(format!(
                        "classification `{marker}` does not have a supported notion conclusion shape: {err:?}"
                    )));
                }
            }
            if kind == ClaimKind::Composition {
                let Some(compiled) = compile_composition_law(goal.term()) else {
                    return Err(CheckingError::ProofStepMismatch(format!(
                        "composition `{marker}` must have shape `(R1(a, b) ∧ R2(b, c)) → R3(a, c)` with distinct uncaptured endpoints, non-equality input relators, and all parameters occurring in the inputs"
                    )));
                };
                for (owner, existing_marker) in &self.compositions {
                    if !self.is_module_visible(*owner) {
                        continue;
                    }
                    if let Some(existing_fact) = self.facts.get(&existing_marker.0) {
                        if let Some(existing_compiled) =
                            compile_composition_law(existing_fact.term())
                        {
                            if composition_laws_overlap(&existing_compiled, &compiled) {
                                return Err(CheckingError::ProofStepMismatch(format!(
                                    "composition `{marker}` overlaps existing composition law `{}`",
                                    existing_marker.0
                                )));
                            }
                        }
                    }
                }
            }
            // Resolve the only fallible publication step before updating inference indices.
            self.insert_fact_alias(marker.clone(), goal.clone())?;
            let (prem_globals, concl_globals) = split_premise_and_conclusion_globals(goal.term());
            self.current_module_lemmas.push((
                self.current_module,
                marker.clone(),
                prem_globals.clone(),
                concl_globals.clone(),
            ));
            // Haskell `Proof.hs:2776-2789`, `Declaration.hs:3058-3090` (`R13-G6-B33`,
            // `R13-G4-F4`): only explicit `classification` blocks register as notion rules;
            // ordinary `theorem`/`lemma` blocks are NEVER auto-promoted into `notions`,
            // `classifications`, `struct_parent_laws`, or `struct_construction_laws`.
            if kind == ClaimKind::Classification {
                self.notions
                    .classify_and_register(marker.clone(), goal.clone());
                self.push_classification(marker.clone(), prem_globals, concl_globals, goal.clone());
            }
            if kind == ClaimKind::Composition {
                self.compositions
                    .push((self.current_module, felix_syntax::Marker(marker.clone())));
            }
            let auth = if had_omitted {
                FactAuthority::omitted(marker.clone(), proof_safety)
            } else {
                FactAuthority::source_proof(
                    marker.clone(),
                    proof_safety,
                    self.source_proof_request_ids(),
                )
            };
            self.publish_authority(marker, auth);
        } else if had_omitted {
            let synth = self.allocate_anonymous_authority_key("unnamed_omitted");
            self.publish_authority(synth.clone(), FactAuthority::omitted(synth, proof_safety));
        }
        Ok(())
    }

    pub(in crate::declaration) fn flush_pending(
        &mut self,
        allow_prelude_foundation: bool,
    ) -> Result<(), CheckingError> {
        if let Some((kind, marker, goal, meta)) = self.pending_claim.take() {
            let prelude_descriptor = if allow_prelude_foundation
                && self.pending_realization.is_none()
                && self.pending_header_provenance.0.is_clean()
                && self.pending_header_provenance.1.is_empty()
            {
                if self.match_foundation_axiom(&goal).is_some() {
                    Some(KernelConstructionDescriptor::FoundationLeaf)
                } else if self.replay_prelude_set_lfp(&goal)?.is_some() {
                    Some(KernelConstructionDescriptor::GuardedFoundationRules)
                } else {
                    None
                }
            } else {
                None
            };
            if let Some(descriptor) = prelude_descriptor {
                self.pending_realization = None;
                self.current_claim_leading_var = None;
                self.active_construction_eq = None;
                self.pending_header_provenance =
                    (crate::authority::AuthoritySafety::Clean, BTreeSet::new());
                if !marker.is_empty() {
                    if kind == ClaimKind::Classification {
                        if let Err(err) = crate::notion::validate_classification_rule_with_header(
                            goal.term(),
                            Some((meta.vars.len(), meta.header_guard_count)),
                        ) {
                            return Err(CheckingError::ProofStepMismatch(format!(
                                "classification `{marker}` does not have a supported notion conclusion shape: {err:?}"
                            )));
                        }
                        self.notions
                            .classify_and_register(marker.clone(), goal.clone());
                    }
                    let (prem_globals, concl_globals) =
                        split_premise_and_conclusion_globals(goal.term());
                    self.insert_fact_alias(marker.clone(), goal)?;
                    self.current_module_lemmas.push((
                        self.current_module,
                        marker.clone(),
                        prem_globals,
                        concl_globals,
                    ));
                    self.install_authority(
                        marker.clone(),
                        FactAuthority::kernel(marker, descriptor),
                    );
                }
                return Ok(());
            }
            // Haskell `Instance.hs:199-201` (`R12-G6-4`): a `construction` (arity >= 1)
            // requires an explicit immediately following `\begin{proof}...\end{proof}` block.
            if self
                .pending_realization
                .as_ref()
                .is_some_and(|r| r.arity > 0)
            {
                let real = self.pending_realization.take();
                if let Some(Some(snap)) = real.and_then(|r| r.pre_realization_snapshot.map(Some)) {
                    *self = *snap;
                } else if self.discard_on_error {
                    self.module_failed = true;
                }
                return Err(CheckingError::ProofStepMismatch(
                    "a named construction requires an explicit proof block".into(),
                ));
            }
            // Matching Haskell `Proof.prepareProof`: a claim (or instance)
            // without an explicit `\begin{proof}...\end{proof}` block is discharged via
            // implicit proof (`PreparedImplicitObvious` / `Proof::QedEnd(..., Implicit)`).
            let implicit_proof = Proof::QedEnd(
                felix_syntax::ProofEnd::Ordinary(None),
                Justification::Implicit,
            );
            self.proof_trace.implicit_anchor = self.proof_trace.pending_location.take();
            let result = self.finish_claim_with_proof(kind, marker, goal, meta, &implicit_proof);
            self.proof_trace.implicit_anchor = None;
            return result;
        }
        Ok(())
    }
}
