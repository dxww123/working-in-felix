//! Order declaration blocks and dispatch to the responsible checker.

use super::*;

mod claims;
mod definitions;
mod derived_facts;
mod hosted;
mod realizations;
mod structures;

#[inline(never)]
pub(super) fn restore_driver_snapshot(dst: &mut ModuleDriver, src: Box<ModuleDriver>) {
    let failure = dst.proof_trace.failure.take();
    let elab_loc = dst.elab_error_location.borrow_mut().take();
    let prior_loc = dst.elab_prior_binder_location.borrow_mut().take();
    *dst = *src;
    dst.proof_trace.failure = failure;
    *dst.elab_error_location.borrow_mut() = elab_loc;
    *dst.elab_prior_binder_location.borrow_mut() = prior_loc;
}

impl ModuleDriver {
    /// Process a sequence of parsed blocks in source order.
    pub fn check_blocks(
        &mut self,
        blocks: &[Block],
        allow_prelude_foundation: bool,
    ) -> Result<(), CheckingError> {
        self.check_blocks_journaled(blocks, allow_prelude_foundation, None)
    }

    /// Resume only from a trusted projection installed by DeclarationJournal.
    /// Check syntax and notation for the entire input before selecting it.
    pub fn check_blocks_journaled(
        &mut self,
        blocks: &[Block],
        allow_prelude_foundation: bool,
        journal: Option<&mut DeclarationJournal>,
    ) -> Result<(), CheckingError> {
        self.proof_trace.start_module();
        *self.elab_error_location.borrow_mut() = None;
        *self.elab_prior_binder_location.borrow_mut() = None;
        let result = self.check_blocks_inner(blocks, allow_prelude_foundation, journal);
        if result.is_err() {
            let elab_loc = self.elab_error_location.borrow().clone();
            let prior_loc = self.elab_prior_binder_location.borrow().clone();
            self.proof_trace
                .capture_block(elab_loc.as_ref(), prior_loc.as_ref());
            if let Some(mut real) = self.pending_realization.take() {
                if let Some(snapshot) = real.pre_realization_snapshot.take() {
                    restore_driver_snapshot(self, snapshot);
                }
            }
            self.pending_claim = None;
            self.pending_realization = None;
            self.current_claim_leading_var = None;
            self.active_construction_eq = None;
            self.pending_recursion_preconditions.borrow_mut().clear();
            self.pending_relational_obligations.borrow_mut().clear();
            self.pending_header_provenance =
                (crate::authority::AuthoritySafety::Clean, BTreeSet::new());
            self.module_failed = true;
        }
        // No source-only binder metadata should be retained in a seed.
        self.proof_trace.clear_parameters();
        result
    }

    pub(super) fn check_blocks_inner(
        &mut self,
        blocks: &[Block],
        allow_prelude_foundation: bool,
        mut journal: Option<&mut DeclarationJournal>,
    ) -> Result<(), CheckingError> {
        if allow_prelude_foundation && !blocks.is_empty() && self.final_prelude.is_some() {
            return Err(CheckingError::FinalPrelude(
                FinalPreludeError::AlreadySealed,
            ));
        }
        self.origins
            .begin_write(self.current_module, self.visible_modules.as_deref())?;
        if allow_prelude_foundation {
            self.saw_prelude = true;
        } else {
            if self.saw_prelude && self.final_prelude.is_none() {
                self.seal_final_prelude()?;
            }
            self.ensure_builtin_structures()?;
        }
        let skip = journal.as_deref().map_or(0, DeclarationJournal::reused);
        for range in felix_syntax::declaration_ranges(blocks).skip(skip) {
            if let Some(log) = journal.as_deref_mut() {
                log.start();
            }
            for index in range {
                let block = &blocks[index];
                self.check_source_block(block, index, allow_prelude_foundation)?;
            }
            // The next declaration (including its label checks) must not run
            // until the preceding implicit proof has succeeded.
            self.flush_pending(allow_prelude_foundation)?;
            if let Some(log) = journal.as_deref_mut() {
                log.commit(self);
            }
        }
        if allow_prelude_foundation {
            // A fragment before the successor definition may be continued. A
            // downstream module always needs the strict seal at entry above.
            let before_suc = self.closure.lookup_name("suc").is_none();
            match self.try_seal_prelude() {
                Ok(_) => {}
                Err(CheckingError::FinalPrelude(FinalPreludeError::MissingSuccessorDefinition))
                    if before_suc => {}
                Err(e) => return Err(e),
            }
        }
        Ok(())
    }

    fn check_source_block(
        &mut self,
        block: &Block,
        index: usize,
        allow_prelude_foundation: bool,
    ) -> Result<(), CheckingError> {
        self.last_block_location = Some(block.location().clone());
        self.pending_recursion_preconditions.borrow_mut().clear();
        let marker = match block {
            Block::Axiom { marker, .. }
            | Block::Claim { marker, .. }
            | Block::Defn { marker, .. }
            | Block::Abbreviation { marker, .. }
            | Block::Signature { marker, .. }
            | Block::Struct { marker, .. }
            | Block::Construction { marker, .. }
            | Block::Instance { marker, .. }
            | Block::Inductive { marker, .. }
            | Block::Datatype { marker, .. }
            | Block::RecursiveDefinition { marker, .. } => Some(&marker.0),
            Block::Proof { .. } => None,
        };
        *self.elab_error_location.borrow_mut() = None;
        *self.elab_prior_binder_location.borrow_mut() = None;
        self.proof_trace
            .start_block(block.location(), marker.map(String::as_str));
        if let Some(marker) = marker.filter(|m| !m.is_empty()) {
            if marker.contains('\0') {
                return Err(CheckingError::Elaboration(
                    ElaborationError::UnsupportedSyntax(
                        "block label cannot contain reserved NUL byte".into(),
                    ),
                ));
            }
            if let Some((owner, _)) = self.facts.get_with_owner(marker) {
                return Err(CheckingError::ConflictingFactAlias {
                    marker: marker.clone(),
                    first_module: owner,
                    second_module: self.current_module,
                });
            }
        }
        // Haskell `FinalPrelude.hs:314-351` (`R15-G6-P2-8`): only non-Classification
        // claims, proof blocks, abbreviations, and definitions are allowed in `prelude.tex`.
        if allow_prelude_foundation {
            let allowed = match block {
                Block::Claim { kind, .. } => *kind != ClaimKind::Classification,
                Block::Proof { .. } | Block::Abbreviation { .. } | Block::Defn { .. } => true,
                Block::Axiom { .. }
                | Block::Signature { .. }
                | Block::Struct { .. }
                | Block::Construction { .. }
                | Block::Instance { .. }
                | Block::Inductive { .. }
                | Block::Datatype { .. }
                | Block::RecursiveDefinition { .. } => false,
            };
            if !allowed {
                return Err(CheckingError::Elaboration(
                    ElaborationError::UnsupportedSyntax(
                        "unsupported block kind inside prelude module".into(),
                    ),
                ));
            }
        }
        if let Some(label) = marker {
            crate::proof_archive::start_declaration(
                label,
                index,
                self.internal_solver_telemetry.calls,
            );
            self.pending_header_provenance =
                (crate::authority::AuthoritySafety::Clean, BTreeSet::new());
        }
        match block {
            Block::Claim {
                kind,
                marker,
                claim,
                ..
            } => {
                let gt = self.closure.global_typing();
                let env = self.elab_env();
                if *kind == ClaimKind::Composition {
                    validate_raw_composition_schema(&claim.assumptions, &claim.statement).map_err(
                        |msg| {
                            CheckingError::ProofStepMismatch(format!(
                                "composition `{}`: {msg}",
                                marker.0
                            ))
                        },
                    )?;
                }
                let (frozen, meta) = elaborate_claim_envelope_with_meta(
                    &self.closure,
                    &gt,
                    &[],
                    &claim.assumptions,
                    &claim.statement,
                    env,
                )
                .map_err(CheckingError::Elaboration)?;
                self.verify_pending_recursion_preconditions_closed()?;
                if *frozen.core_type() != CoreType::Prop {
                    return Err(CheckingError::NotProposition(frozen.core_type().clone()));
                }
                self.current_claim_leading_var = extract_leading_universal_var(&claim.statement);
                self.proof_trace
                    .remember_parameters(&marker.0, &meta.vars, &claim.statement);
                self.pending_claim = Some((*kind, marker.0.clone(), frozen, meta));
            }
            Block::Proof { proof, .. } => {
                let (kind, marker, goal, meta) = self
                    .pending_claim
                    .take()
                    .ok_or(CheckingError::UnexpectedProofBlock)?;
                self.finish_claim_with_proof(kind, marker, goal, meta, proof)?;
                self.verify_pending_recursion_preconditions_closed()?;
            }
            decl_block @ (Block::Construction { .. } | Block::Instance { .. }) => {
                // `check_construction_block` / `check_instance_block` manage their own
                // `pre_realization_snapshot`, avoiding a duplicate full-driver clone (`R12-G7-6`).
                self.check_single_declaration_block(decl_block)?;
                self.verify_pending_recursion_preconditions_closed()?;
                if self.pending_claim.is_none() {
                    self.pending_header_provenance =
                        (crate::authority::AuthoritySafety::Clean, BTreeSet::new());
                }
            }
            decl_block => {
                self.with_declaration_transaction(|this| {
                    this.check_single_declaration_block(decl_block)?;
                    this.verify_pending_recursion_preconditions_closed()
                })?;
                if self.pending_claim.is_none() {
                    self.pending_header_provenance =
                        (crate::authority::AuthoritySafety::Clean, BTreeSet::new());
                }
            }
        }
        if self.pending_claim.is_some() {
            self.proof_trace.pending_location = Some(block.location().clone());
        }
        Ok(())
    }

    /// Execute a single non-Claim, non-Proof declaration block (always invoked
    /// inside `with_declaration_transaction` so mid-block errors roll back cleanly).
    #[inline(never)]
    pub(super) fn check_single_declaration_block(
        &mut self,
        block: &Block,
    ) -> Result<(), CheckingError> {
        match block {
            Block::Claim { .. } | Block::Proof { .. } => {
                unreachable!("Claim and Proof blocks are dispatched before transactions")
            }
            Block::Axiom {
                location,
                marker,
                axiom,
                ..
            } => {
                let gt = self.closure.global_typing();
                let env = self.elab_env();
                let (frozen, meta) = elaborate_claim_envelope_with_meta(
                    &self.closure,
                    &gt,
                    &[],
                    &axiom.assumptions,
                    &axiom.statement,
                    env,
                )
                .map_err(CheckingError::Elaboration)?;
                self.verify_pending_recursion_preconditions_closed()?;
                if *frozen.core_type() != CoreType::Prop {
                    return Err(CheckingError::NotProposition(frozen.core_type().clone()));
                }
                self.push_direct_escape(
                    crate::authority::EscapeKind::SourceAxiom,
                    location.clone(),
                );
                self.has_escape_authorities = true;
                if !marker.0.is_empty() {
                    self.proof_trace
                        .remember_parameters(&marker.0, &meta.vars, &axiom.statement);
                    let (prem_globals, concl_globals) =
                        split_premise_and_conclusion_globals(frozen.term());
                    self.insert_fact_alias(marker.0.clone(), frozen)?;
                    self.current_module_lemmas.push((
                        self.current_module,
                        marker.0.clone(),
                        prem_globals,
                        concl_globals,
                    ));
                    self.publish_authority(
                        marker.0.clone(),
                        FactAuthority::source_axiom(marker.0.clone()),
                    );
                } else {
                    let synth = self.allocate_anonymous_authority_key("unnamed_axiom");
                    self.publish_authority(synth.clone(), FactAuthority::source_axiom(synth));
                }
            }
            Block::Defn { marker, defn, .. } => {
                self.register_defn(marker.0.as_str(), defn, false)?;
            }
            Block::Abbreviation { marker, defn, .. } => {
                self.register_defn(marker.0.as_str(), defn, true)?;
            }
            Block::Signature {
                marker, signature, ..
            } => {
                // Haskell `Binding.hs:1162-1165` (`R12-G6-5`): reject ANY non-empty header assumptions.
                if !signature.assumptions.is_empty() {
                    return Err(CheckingError::Elaboration(
                        ElaborationError::UnsupportedSyntax(
                            "guarded opaque signature declarations are not supported".into(),
                        ),
                    ));
                }
                match &signature.head {
                    felix_syntax::abstract_ast::SignatureHead::TypedConstant {
                        token,
                        core_type,
                        ..
                    } => {
                        let pat = felix_syntax::Pattern::from_holey(vec![Some(token.clone())]);
                        if crate::set_construction::fixed_semantic_mixfix_pattern(&pat).is_some() {
                            return Err(CheckingError::Elaboration(
                                ElaborationError::UnsupportedSyntax(format!(
                                    "cannot redefine fixed semantic vocabulary `{}`",
                                    token.to_display_text()
                                )),
                            ));
                        }
                        self.register_global(
                            token.to_display_text(),
                            core_type.to_core_type(),
                            None,
                        )?;
                    }
                    felix_syntax::abstract_ast::SignatureHead::Adj(v, adj) => {
                        if crate::set_construction::is_builtin_eq_adj_identity(&adj.item.identity) {
                            return Err(CheckingError::Elaboration(
                                ElaborationError::UnsupportedSyntax(
                                    "cannot redefine fixed semantic equality adjective".into(),
                                ),
                            ));
                        }
                        ensure_distinct_var_symbols_iter(
                            std::iter::once(v).chain(&adj.args),
                            self.elab_env(),
                        )
                        .map_err(CheckingError::Elaboration)?;
                        let mut ty = CoreType::Prop;
                        for _ in 0..=adj.args.len() {
                            ty = CoreType::arrow(CoreType::Set, ty);
                        }
                        self.register_global(adj_lookup_key(&adj.item.identity), ty, None)?;
                    }
                    felix_syntax::abstract_ast::SignatureHead::Symbolic(pat, np) => {
                        // Haskell `Binding.hs:234-238, 1206` (`R12-G6-3`, `R12-G6-5`).
                        if crate::set_construction::fixed_semantic_mixfix_pattern(
                            &pat.symbol.pattern,
                        )
                        .is_some()
                        {
                            return Err(CheckingError::Elaboration(
                                ElaborationError::UnsupportedSyntax(format!(
                                    "cannot redefine fixed semantic vocabulary `{}`",
                                    pat.symbol.marker.0
                                )),
                            ));
                        }
                        let is_plain_set_np =
                            crate::elaboration::is_builtin_set_noun(&np.noun.item)
                                && np.left_adjs.is_empty()
                                && np.right_adjs.is_empty()
                                && np.noun.args.is_empty()
                                && np.names.is_empty()
                                && matches!(np.bound, felix_syntax::Bound::Unbounded)
                                && np.such_that.is_none();
                        if !is_plain_set_np {
                            return Err(CheckingError::Elaboration(
                                ElaborationError::UnsupportedSyntax(
                                    "symbolic opaque signature must declare result type `a set`"
                                        .into(),
                                ),
                            ));
                        }
                        ensure_distinct_var_symbols_iter(&pat.vars, self.elab_env())
                            .map_err(CheckingError::Elaboration)?;
                        let mut ty = CoreType::Set;
                        for _ in &pat.vars {
                            ty = CoreType::arrow(CoreType::Set, ty);
                        }
                        let name = if pat.symbol.marker.0.is_empty() {
                            marker.0.clone()
                        } else {
                            pat.symbol.marker.0.clone()
                        };
                        let id = self.register_global(name.clone(), ty, None)?;
                        if is_apply_command_pattern(&pat.symbol.pattern) && name != "apply" {
                            self.bind_global_alias("apply", id)?;
                        }
                    }
                }
            }
            Block::Struct {
                marker,
                struct_decl,
                ..
            } => {
                self.check_struct_block(marker, struct_decl)?;
            }
            Block::Construction {
                location,
                marker,
                construction,
                ..
            } => {
                self.check_construction_block(location, marker, construction)?;
            }
            Block::Instance {
                location,
                marker,
                instance,
                ..
            } => {
                self.check_instance_block(location, marker, instance)?;
            }
            Block::Inductive {
                marker, inductive, ..
            } => {
                self.check_inductive_block(marker, inductive)?;
            }
            Block::Datatype {
                marker, datatype, ..
            } => {
                self.check_datatype_block(marker, datatype)?;
            }
            Block::RecursiveDefinition {
                marker, recursive, ..
            } => {
                self.check_recursive_definition_block(marker, recursive)?;
            }
        }
        self.verify_pending_recursion_preconditions_closed()?;
        Ok(())
    }
}
