//! Checked set-construction evidence, carrier rules and result classifications.
use super::*;

impl ModuleDriver {
    pub(in crate::declaration) fn derive_set_construction_or_def_eq(
        &mut self,
        gt_after: &felix_core::GlobalTyping<GlobalId>,
        raw_def_eq: &FrozenCheckedCore<GlobalId>,
        rel_funcs: &[FrozenCheckedCore<GlobalId>],
        arity: usize,
        body_ast: &felix_syntax::Expr,
        rhs_term: &CanonicalTerm<GlobalId>,
    ) -> Result<(FrozenCheckedCore<GlobalId>, KernelConstructionDescriptor), CheckingError> {
        let root = ProofContext::root(self.foundation.clone(), gt_after.clone());
        let def_import = (felix_kernel::ImportIx(0), raw_def_eq);
        if let Some(mem_proof) = crate::set_construction::prove_set_construction_membership(
            &root, def_import, arity, body_ast, rhs_term,
        )
        .map_err(|e| {
            CheckingError::KernelReplayFailed(format!(
                "set construction membership kernel proof failed: {e}"
            ))
        })? {
            let replayed = record_proofs::replay_checked_proof(
                &root,
                std::slice::from_ref(raw_def_eq),
                &mem_proof,
            )
            .map_err(CheckingError::KernelReplayFailed)?;
            self.record_replayed_fact_dependencies(&replayed, std::slice::from_ref(raw_def_eq));
            Ok((
                replayed,
                KernelConstructionDescriptor::CheckedSetConstructionExtensionality,
            ))
        } else if matches!(body_ast, felix_syntax::Expr::ReplacePred(..)) {
            if let Some(func_fact) = rel_funcs.first() {
                let mut imports = ProofImports::default();
                imports.push(raw_def_eq.clone());
                imports.push(func_fact.clone());
                let dependencies = imports.len();
                if let Some(mem_proof) =
                    crate::set_construction::prove_relational_replacement_membership(
                        &root,
                        (felix_kernel::ImportIx(0), raw_def_eq),
                        (felix_kernel::ImportIx(1), func_fact),
                        imports.selection(CoreType::Set),
                        arity,
                        rhs_term,
                    )
                    .map_err(|e| {
                        CheckingError::KernelReplayFailed(format!(
                            "relational replacement membership kernel proof failed: {e}"
                        ))
                    })?
                {
                    let replayed = record_proofs::replay_checked_proof(&root, &imports, &mem_proof)
                        .map_err(CheckingError::KernelReplayFailed)?;
                    // Selection is rebuilt from its type, independent of any
                    // equal source formula. Only the first two slots are inputs.
                    self.record_replayed_fact_dependencies(&replayed, &imports[..dependencies]);
                    return Ok((
                        replayed,
                        KernelConstructionDescriptor::CheckedSetConstructionExtensionality,
                    ));
                }
            }
            Ok((
                raw_def_eq.clone(),
                KernelConstructionDescriptor::CheckedDefinitionEquation,
            ))
        } else {
            Ok((
                raw_def_eq.clone(),
                KernelConstructionDescriptor::CheckedDefinitionEquation,
            ))
        }
    }

    /// When a set-comprehension definition has extensional shape
    /// `∀args, z. (z ∈ Op(args)) = ((z ∈ Carrier(args)) ∧ P(args, z))`,
    /// derive `∀args, z. z ∈ Op(args) → z ∈ Carrier(args)` inside `felix_kernel`,
    /// replay it, and register it in `self.notions` and `self.classifications`.
    pub(in crate::declaration) fn try_derive_sep_carrier_rule(
        &mut self,
        gt_after: &felix_core::GlobalTyping<GlobalId>,
        eq_frozen: &FrozenCheckedCore<GlobalId>,
        base_name: &str,
    ) -> Result<(), CheckingError> {
        let mut arity_plus_one = 0usize;
        let mut cur = eq_frozen.term();
        while let CanonicalTerm::Forall(CoreType::Set, body) = cur {
            arity_plus_one += 1;
            cur = body;
        }
        let CanonicalTerm::Eq(CoreType::Prop, lhs, rhs) = cur else {
            return Ok(());
        };
        let CanonicalTerm::And(rhs_left, _) = rhs.as_ref() else {
            return Ok(());
        };
        let is_mem_z = |t: &CanonicalTerm<GlobalId>| {
            matches!(
                t,
                CanonicalTerm::App(h, _)
                    if matches!(
                        h.as_ref(),
                        CanonicalTerm::App(intr, elem)
                            if **intr == CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member)
                                && **elem == CanonicalTerm::Bound(0)
                    )
            )
        };
        if !is_mem_z(lhs) || !is_mem_z(rhs_left) {
            return Ok(());
        }
        let root = ProofContext::root(self.foundation.clone(), gt_after.clone());
        let Ok(proof) =
            crate::kernel_helpers::introduce_set_foralls(&root, arity_plus_one, |ctx| {
                let vars = crate::kernel_helpers::variables(arity_plus_one);
                crate::kernel_helpers::assume(ctx, lhs, |c1| {
                    let eq_inst = crate::kernel_helpers::use_import(
                        c1,
                        (felix_kernel::ImportIx(0), eq_frozen),
                        &vars,
                    )?;
                    let h = crate::kernel_helpers::indexed_hyp(c1, 0)?;
                    let conj = crate::kernel_helpers::eq_mp(eq_inst, h)?;
                    felix_kernel::conjunction_left_proof(conj)
                        .map_err(|e| format!("sep carrier left: {e:?}"))
                })
            })
        else {
            return Ok(());
        };
        let replayed =
            record_proofs::replay_checked_proof(&root, std::slice::from_ref(eq_frozen), &proof)
                .map_err(CheckingError::KernelReplayFailed)?;
        self.record_replayed_fact_dependencies(&replayed, std::slice::from_ref(eq_frozen));
        let rule_name = format!("{base_name}__sep_carrier");
        let (pg, cg) = split_premise_and_conclusion_globals(replayed.term());
        // Haskell `Binding.hs:490-495, 557-660` (`R18-G6-P1-2`): set-comprehension
        // definitions register zero `Notion` views unless explicitly classified.
        self.push_classification(rule_name, pg, cg, replayed);
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    pub(in crate::declaration) fn verify_and_register_result_phrase(
        &mut self,
        gt_after: &felix_core::GlobalTyping<GlobalId>,
        res_name: &str,
        raw_def_eq: &FrozenCheckedCore<GlobalId>,
        parameters: &[String],
        assumptions: &[felix_syntax::Asm],
        head_term: felix_syntax::Term,
        body_term: felix_syntax::Term,
        np: &felix_syntax::NounPhrase,
    ) -> Result<(), CheckingError> {
        // Only an unbound, nameless noun phrase can describe the result.
        if np.such_that.is_some()
            || !np.names.is_empty()
            || !matches!(np.bound, felix_syntax::Bound::Unbounded)
        {
            return Err(CheckingError::Elaboration(
                ElaborationError::UnsupportedSyntax(format!(
                    "definition result phrase `{res_name}` has unsupported binder, bound, or `such that` shape"
                )),
            ));
        }
        // Elaborate both sides under the provider's own parameters, in
        // declaration order. The claim elaborator normally closes additional
        // free variables, but an annotation cannot add provider arguments.
        let result_of = |subject| {
            let statement = felix_syntax::Stmt::Noun {
                polarity: felix_syntax::Sign::Positive,
                args: vec![subject],
                noun: Box::new(np.clone()),
            };
            let (fact, meta) = elaborate_claim_envelope_with_meta(
                &self.closure,
                gt_after,
                parameters,
                assumptions,
                &statement,
                self.elab_env(),
            )
            .map_err(CheckingError::Elaboration)?;
            if parameters.is_empty() || meta.header_guard_count == 0 {
                return Err(CheckingError::ProofStepMismatch(format!(
                    "definition result phrase `{res_name}` requires a guarded provider header"
                )));
            }
            if meta.vars != parameters {
                return Err(CheckingError::ProofStepMismatch(format!(
                    "definition result phrase `{res_name}` introduces an unbound parameter"
                )));
            }
            // Reject the neutral “which is a set”, including abbreviations
            // that erase the condition. Stop at the end of the actual header:
            // the phrase itself may expand to a quantified implication.
            let mut conclusion = fact.term();
            for _ in 0..parameters.len() + meta.header_guard_count {
                match conclusion {
                    CanonicalTerm::Forall(_, next) | CanonicalTerm::Imp(_, next) => {
                        conclusion = next;
                    }
                    _ => {
                        return Err(CheckingError::ProofStepMismatch(format!(
                            "definition result phrase `{res_name}` lost its provider header"
                        )))
                    }
                }
            }
            if matches!(conclusion, CanonicalTerm::Truth) {
                return Err(CheckingError::Elaboration(
                    ElaborationError::UnsupportedSyntax(format!(
                        "definition result phrase `{res_name}` has no nontrivial condition"
                    )),
                ));
            }
            Ok(fact)
        };
        let body = result_of(body_term)?;
        let res_frozen = result_of(head_term)?;
        self.verify_pending_recursion_preconditions_closed()?;

        // A contextual abbreviation can expand to a whole condition, including
        // equality. Prove the condition on the definiens before publishing any
        // result rule. The defining equation is used only for transport.
        let root = ProofContext::root(self.foundation.clone(), gt_after.clone());
        let mut imports = ProofImports::default();
        let proof = self.prove_notion(
            &self.notions,
            &root,
            &body.embed_in_context(CoreContext::empty()),
            &mut imports,
        )
        .ok_or_else(|| {
            CheckingError::ProofStepMismatch(format!(
                "definition result phrase `{res_name}` could not be discharged by registered notion rules"
            ))
        })?;
        let body = replay::closed(&root, &imports, &proof, &body)?;
        let transported = transport_definition_result(&root, raw_def_eq, &body, &res_frozen)
            .map_err(CheckingError::KernelReplayFailed)?;
        replay::closed(
            &root,
            &[raw_def_eq.clone(), body],
            &transported,
            &res_frozen,
        )?;

        // Propagate only dependencies of the admitted body proof.
        let (used, _) = proof.derivation().used_imports_and_external_hypotheses();
        let mut dependencies = vec![raw_def_eq.clone()];
        for ix in used {
            let fact = imports.get(ix.0).ok_or_else(|| {
                CheckingError::KernelReplayFailed(
                    "definition result referenced an unknown notion import".into(),
                )
            })?;
            dependencies.push(fact.clone());
        }
        self.record_replayed_fact_dependencies(&res_frozen, &dependencies);
        // Haskell `Binding.hs:909` (`R14-G6-P2-8`): definition result phrases are NOT
        // user-citable via `{marker}_result` and never collide with a later `\label{...}`.
        // Prefix with `\0result:` (unparseable in LaTeX and rejected by `resolve_cited_struct_views`)
        // while keeping full `facts`/`authorities`/`classifications` cache-audit integrity.
        let base_internal = format!("\0result:{res_name}");
        let fact_name = if self.facts.contains_key(&base_internal) {
            format!("\0{}", self.allocate_anonymous_authority_key(res_name))
        } else {
            base_internal
        };
        let res_safety = self.imports_safety(std::slice::from_ref(&res_frozen));
        let res_reqs: Vec<crate::authority::PreparedRequestId> = self
            .requests_by_fact
            .get(&res_frozen)
            .and_then(|owners| owners.get(&self.current_module))
            .map(|set| set.iter().copied().collect())
            .unwrap_or_default();
        self.insert_fact_alias(fact_name.clone(), res_frozen.clone())?;
        let auth = if !res_reqs.is_empty() {
            FactAuthority::source_proof(fact_name.clone(), res_safety, res_reqs)
        } else {
            let mut a = FactAuthority::kernel(
                fact_name.clone(),
                KernelConstructionDescriptor::CheckedDerivedConstruction,
            );
            a.safety = res_safety;
            a
        };
        self.has_escape_authorities |= !auth.safety.is_clean();
        self.publish_authority(fact_name.clone(), auth);
        let (prem_g, concl_g) = split_premise_and_conclusion_globals(res_frozen.term());
        self.notions
            .classify_and_register(fact_name.clone(), res_frozen.clone());
        self.push_classification(fact_name, prem_g, concl_g, res_frozen);
        Ok(())
    }
}
