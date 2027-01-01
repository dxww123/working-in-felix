//! Structural induction over datatype constructors.

use super::*;

impl ModuleDriver {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_structural_induction_step(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        scope: &mut ElaborationScope,
        goal: &ScopedCheckedCore<GlobalId>,
        ind_var: &felix_syntax::VarSymbol,
        named_cases: &[felix_syntax::NamedCase],
        auto_imports: &mut ProofImports,
    ) -> Result<BuiltProof<GlobalId>, CheckingError> {
        let invalid =
            |msg: &str| CheckingError::ProofStepMismatch(format!("structural induction: {msg}"));
        let var_key = ind_var.name_key();
        let types = ctx.types().clone();
        let gt = self.closure.global_typing();

        // Helper: split `D(a_1, ..., a_k)` into `(carrier_id, [a_1, ..., a_k])` if `D` is a checked datatype.
        let match_datatype_carrier =
            |term: &CanonicalTerm<GlobalId>| -> Option<(GlobalId, Vec<CanonicalTerm<GlobalId>>)> {
                let mut cur = term;
                let mut rev_args = Vec::new();
                while let CanonicalTerm::App(f, a) = cur {
                    rev_args.push((**a).clone());
                    cur = f.as_ref();
                }
                if let CanonicalTerm::Global(gid) = cur {
                    if self.is_global_visible(*gid) {
                        if let Some(desc) = self.datatypes.get(gid) {
                            if rev_args.len() == desc.param_count {
                                rev_args.reverse();
                                return Some((*gid, rev_args));
                            }
                        }
                    }
                }
                None
            };

        // Helper: collect active `Bound(idx) ∈ D(args)` candidates iteratively with
        // DAG deduplication and module-visibility gating (`R13-G4-F7`, `R13-G4-F10`).
        let collect_datatype_memberships =
            |root: &CanonicalTerm<GlobalId>,
             ind_idx: usize,
             out: &mut Vec<DatatypeMembershipCandidate>| {
                let mut stack = vec![root];
                let mut seen = std::collections::HashSet::new();
                while let Some(term) = stack.pop() {
                    if !seen.insert(term as *const CanonicalTerm<GlobalId> as usize) {
                        continue;
                    }
                    if let CanonicalTerm::And(l, r) = term {
                        stack.push(r.as_ref());
                        stack.push(l.as_ref());
                        continue;
                    }
                    if let CanonicalTerm::App(mem_x, dom) = term {
                        if let CanonicalTerm::App(intr, x) = mem_x.as_ref() {
                            if matches!(
                                intr.as_ref(),
                                CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member)
                            ) && matches!(x.as_ref(), CanonicalTerm::Bound(i) if *i == ind_idx)
                            {
                                let mut cur = dom.as_ref();
                                let mut rev_args = Vec::new();
                                while let CanonicalTerm::App(f, a) = cur {
                                    rev_args.push((**a).clone());
                                    cur = f.as_ref();
                                }
                                if let CanonicalTerm::Global(gid) = cur {
                                    if self.is_global_visible(*gid) {
                                        if let Some(desc) = self.datatypes.get(gid) {
                                            if rev_args.len() == desc.param_count {
                                                rev_args.reverse();
                                                let cand = (*gid, rev_args, (**dom).clone());
                                                if !out.contains(&cand) {
                                                    out.push(cand);
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            };

        // Determine Mode A (bounded universal goal `∀x ∈ D(args). Body`) vs
        // Mode B (active variable `ind_var` with active membership `ind_var ∈ D(args)`).
        struct IndSelection {
            carrier_id: GlobalId,
            parameters: Vec<CanonicalTerm<GlobalId>>,
            carrier: CanonicalTerm<GlobalId>,
            predicate: CanonicalTerm<GlobalId>,
            selected_idx: Option<usize>,
            /// For Mode B: retained hypotheses of `case_ctx` (in order 0..m-1) together with their proofs in `ctx`.
            retained: Vec<(ScopedCheckedCore<GlobalId>, BuiltProof<GlobalId>)>,
            case_ctx: ProofContext<GlobalId>,
            case_scope: ElaborationScope,
            case_local_def_positions: Vec<usize>,
            case_expanded_abbr_positions: Vec<(usize, Vec<GlobalId>)>,
        }

        // Haskell `Proof.hs:4666-4708` (`R14-G6-P2-3`): check Mode A (bounded universal
        // goal `∀x ∈ D(args). Body`) FIRST and reject if `focus` conflicts with an active
        // variable; otherwise fall through to Mode B (active variable membership).
        let mode_a_match = open_scoped_forall(goal).and_then(|(ty, inner)| {
            if ty != CoreType::Set {
                return None;
            }
            let (guard, body) = open_scoped_implication(&inner)?;
            let carrier_shifted = match guard.term() {
                CanonicalTerm::App(mem_x, dom) => match mem_x.as_ref() {
                    CanonicalTerm::App(intr, x)
                        if matches!(
                            intr.as_ref(),
                            CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member)
                        ) && matches!(x.as_ref(), CanonicalTerm::Bound(0)) =>
                    {
                        dom.as_ref()
                    }
                    _ => return None,
                },
                _ => return None,
            };
            let (carrier_id, params_shifted) = match_datatype_carrier(carrier_shifted)?;
            Some((
                carrier_id,
                params_shifted,
                carrier_shifted.clone(),
                body.term().clone(),
            ))
        });

        let selection: IndSelection = if let Some((
            carrier_id,
            params_shifted,
            carrier_shifted,
            body_term,
        )) = mode_a_match
        {
            // Mode A: bounded universal goal `∀x : Set. (x ∈ D(args)) → body`.
            if scope.lookup_debruijn(&var_key).is_some() {
                return Err(invalid(
                    "the bounded variable conflicts with an active variable",
                ));
            }
            if term_mentions_free_index(&carrier_shifted, 0)
                || params_shifted
                    .iter()
                    .any(|p| term_mentions_free_index(p, 0))
            {
                return Err(invalid(
                    "the family parameters must be independent of the induction variable",
                ));
            }
            let empty_t = CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty);
            let carrier = felix_core::instantiate_canonical(&empty_t, &carrier_shifted);
            let parameters: Vec<CanonicalTerm<GlobalId>> = params_shifted
                .iter()
                .map(|p| felix_core::instantiate_canonical(&empty_t, p))
                .collect();
            let predicate = CanonicalTerm::lam(CoreType::Set, body_term);
            IndSelection {
                carrier_id,
                parameters,
                carrier,
                predicate,
                selected_idx: None,
                retained: Vec::new(),
                case_ctx: ctx.clone(),
                case_scope: scope.clone(),
                case_local_def_positions: self.local_def_hyp_positions.clone(),
                case_expanded_abbr_positions: self.expanded_abbr_hyp_positions.clone(),
            }
        } else if let Some((ind_idx, _)) = scope.lookup_debruijn(&var_key) {
            // Mode B: active variable in scope (`Proof.hs:4689-4708`, `R18-G6-P2-5`).
            // Restrict candidate discovery strictly to direct active local hypotheses
            // (never global `Notion` rules).
            let mut candidates = Vec::new();
            for h in ctx.hypotheses() {
                collect_datatype_memberships(h.term(), ind_idx, &mut candidates);
            }
            let (carrier_id, parameters, carrier) = match candidates.len() {
                0 => return Err(invalid("no active membership names a checked datatype")),
                1 => candidates.pop().unwrap(),
                _ => {
                    return Err(invalid(
                        "several datatypes apply; use a bounded universal goal naming the intended carrier",
                    ));
                }
            };
            if term_mentions_free_index(&carrier, ind_idx)
                || parameters
                    .iter()
                    .any(|p| term_mentions_free_index(p, ind_idx))
            {
                return Err(invalid(
                    "the family parameters must be independent of the induction variable",
                ));
            }
            let membership = CanonicalTerm::app(
                CanonicalTerm::app(
                    CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                    CanonicalTerm::Bound(ind_idx),
                ),
                carrier.clone(),
            );
            let old_total = ctx.hypotheses().len();
            let mut old_to_new_h_ix: Vec<Option<usize>> = vec![None; old_total];
            let mut retained = Vec::new();
            let mut retained_hyps = Vec::new();
            for (h_ix, h) in ctx.hypotheses().iter().enumerate() {
                if h.term() == &membership {
                    continue;
                }
                let residual = remove_membership_conjunct(h.term(), &membership);
                if term_mentions_free_index(&residual, ind_idx) {
                    return Err(invalid(
                        "another active assumption or local definition depends on the induction variable; put it in the quantified or implicational motive",
                    ));
                }
                let h_proof = hypothesis_proof(ctx, HypothesisIx(h_ix))
                    .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                let res_proof = if &residual == h.term() {
                    h_proof
                } else {
                    prove_removed_conjunct(ctx, h_proof, &membership)
                        .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?
                };
                let res_scoped = res_proof.statement().clone();
                let new_h_ix = retained_hyps.len();
                old_to_new_h_ix[h_ix] = Some(new_h_ix);
                retained_hyps.push(res_scoped.clone());
                retained.push((res_scoped, res_proof));
            }
            // Remap `local_def_hyp_positions` (bottom-offset `pos = total - 1 - h_ix`)
            // into `case_ctx` so dropped membership hypotheses never misalign local aliases
            // onto ordinary `Assume` equalities.
            let new_total = retained_hyps.len();
            let mut case_local_def_positions = Vec::new();
            for &old_pos in &self.local_def_hyp_positions {
                if old_pos < old_total {
                    let old_h_ix = old_total - 1 - old_pos;
                    if let Some(new_h_ix) = old_to_new_h_ix[old_h_ix] {
                        case_local_def_positions.push(new_total - 1 - new_h_ix);
                    }
                }
            }
            let mut case_expanded_abbr_positions = Vec::new();
            for (old_pos, abbrs) in &self.expanded_abbr_hyp_positions {
                if *old_pos < old_total {
                    let old_h_ix = old_total - 1 - *old_pos;
                    if let Some(new_h_ix) = old_to_new_h_ix[old_h_ix] {
                        case_expanded_abbr_positions
                            .push((new_total - 1 - new_h_ix, abbrs.clone()));
                    }
                }
            }
            let pred_body = abstract_debruijn_var(goal.term(), ind_idx);
            let predicate = CanonicalTerm::lam(CoreType::Set, pred_body);
            let case_ctx = ProofContext::scoped(
                self.foundation.clone(),
                gt.clone(),
                types.clone(),
                retained_hyps,
            );
            let mut case_scope = scope.clone();
            case_scope.mask_debruijn(ind_idx);
            IndSelection {
                carrier_id,
                parameters,
                carrier,
                predicate,
                selected_idx: Some(ind_idx),
                retained,
                case_ctx,
                case_scope,
                case_local_def_positions,
                case_expanded_abbr_positions,
            }
        } else {
            if let Some((CoreType::Set, inner)) = open_scoped_forall(goal) {
                if let Some((guard, _)) = open_scoped_implication(&inner) {
                    if let CanonicalTerm::App(mem_x, _) = guard.term() {
                        if let CanonicalTerm::App(intr, x) = mem_x.as_ref() {
                            if matches!(
                                intr.as_ref(),
                                CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member)
                            ) && matches!(x.as_ref(), CanonicalTerm::Bound(0))
                            {
                                return Err(invalid("the named carrier is not a checked datatype"));
                            }
                        }
                    }
                }
            }
            return Err(invalid(
                "expected a bounded universal goal or an active datatype membership",
            ));
        };

        let desc = self
            .datatypes
            .get(&selection.carrier_id)
            .cloned()
            .ok_or_else(|| invalid("the named carrier is not a checked datatype"))?;

        // Validate named cases: non-empty, valid keys, no duplicates, exact coverage.
        if named_cases.is_empty() {
            return Err(invalid("structural induction requires explicit cases"));
        }
        let mut parsed_cases: BTreeMap<String, &felix_syntax::NamedCase> = BTreeMap::new();
        for nc in named_cases {
            let key = datatype_case_key(&nc.name)
                .ok_or_else(|| invalid("invalid induction case name"))?;
            if parsed_cases.insert(key, nc).is_some() {
                return Err(invalid("duplicate induction case"));
            }
        }
        let expected_keys: Vec<String> = desc
            .clauses
            .iter()
            .map(|c| c.case_name.to_ascii_lowercase())
            .collect();
        let expected_set: std::collections::BTreeSet<&str> =
            expected_keys.iter().map(|s| s.as_str()).collect();
        let actual_set: std::collections::BTreeSet<&str> =
            parsed_cases.keys().map(|s| s.as_str()).collect();
        if expected_set != actual_set {
            return Err(invalid(&format!(
                "expected exactly these induction cases: {}",
                expected_keys.join(", ")
            )));
        }

        // Instantiate each clause's fixed domains with `selection.parameters` in `types`.
        let param_count = selection.parameters.len();
        let mut inst_clauses = Vec::with_capacity(desc.clauses.len());
        for cl in &desc.clauses {
            let mut inst_premises = Vec::with_capacity(cl.premises.len());
            for p in &cl.premises {
                match p {
                    DatatypePremise::Recursive => inst_premises.push(DatatypePremise::Recursive),
                    DatatypePremise::FixedDomain(dom_in_params) => {
                        let inst_dom =
                            instantiate_param_template(dom_in_params.term(), &selection.parameters);
                        let checked_dom =
                            felix_core::check_scoped_canonical_core(&gt, &types, &inst_dom)
                                .map_err(|e| {
                                    CheckingError::Elaboration(ElaborationError::CoreCheck(e))
                                })?;
                        inst_premises.push(DatatypePremise::FixedDomain(checked_dom));
                    }
                }
            }
            inst_clauses.push(DatatypeClause {
                case_name: cl.case_name.clone(),
                ctor_name: cl.ctor_name.clone(),
                constructor: cl.constructor,
                argument_slots: cl.argument_slots.clone(),
                premises: inst_premises,
            });
        }

        // Check every branch proof recursively and lift each branch proof into `ctx`.
        let mut branch_targets = Vec::with_capacity(inst_clauses.len());
        let mut branch_proofs_in_ctx = Vec::with_capacity(inst_clauses.len());
        let saved_local_defs = std::mem::replace(
            &mut self.local_def_hyp_positions,
            selection.case_local_def_positions,
        );
        let saved_expanded_abbrs = std::mem::replace(
            &mut self.expanded_abbr_hyp_positions,
            selection.case_expanded_abbr_positions,
        );
        let branches_res = (|| -> Result<(), CheckingError> {
            for (index, cl) in inst_clauses.iter().enumerate() {
                self.proof_trace.part(index + 1);
                let target_term = predicate_case_bounded_target(
                    types.len(),
                    &selection.predicate,
                    &selection.carrier,
                    cl,
                )
                .map_err(CheckingError::DatatypeInvalid)?;
                let target_scoped =
                    felix_core::check_scoped_canonical_core(&gt, &types, &target_term)
                        .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
                let key = cl.case_name.to_ascii_lowercase();
                let nc = parsed_cases[&key];
                self.proof_trace.located_part(index + 1, &nc.location);
                let mut case_scope = selection.case_scope.clone();
                let case_proof = self.check_proof_step(
                    marker,
                    &selection.case_ctx,
                    &mut case_scope,
                    &target_scoped,
                    &nc.proof,
                    auto_imports,
                )?;
                // Lift `case_proof` from `selection.case_ctx` into `ctx`.
                let proof_in_ctx = if selection.selected_idx.is_none() {
                    case_proof
                } else {
                    let mut wrapped = case_proof;
                    for (r_scoped, _) in &selection.retained {
                        wrapped = implication_introduction_proof(r_scoped.clone(), wrapped)
                            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                    }
                    for (_, r_proof) in selection.retained.iter().rev() {
                        wrapped = implication_elimination_proof(wrapped, r_proof.clone())
                            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                    }
                    wrapped
                };
                branch_targets.push(target_scoped);
                branch_proofs_in_ctx.push(proof_in_ctx);
            }
            Ok(())
        })();
        self.local_def_hyp_positions = saved_local_defs;
        self.expanded_abbr_hyp_positions = saved_expanded_abbrs;
        branches_res?;

        // Combine all verified branch proofs using the kernel-replayed `{D}_predicate_induct` theorem.
        let pred_induct_fact = self
            .facts
            .get(&desc.pred_induct_law_name)
            .cloned()
            .ok_or_else(|| invalid("the checked predicate-induction theorem is unavailable"))?;
        let pred_induct_ix =
            auto_imports.intern(self.selected_fact(&desc.pred_induct_law_name, &pred_induct_fact));

        let mut ctx_t = ctx.clone();
        for t in branch_targets.iter().rev() {
            ctx_t = ctx_t.extend_hypothesis(t.clone());
        }
        let mut clause_proofs = Vec::with_capacity(inst_clauses.len());
        for (i, cl) in inst_clauses.iter().enumerate() {
            let cp = prove_predicate_case_from_bounded(
                &ctx_t,
                &selection.predicate,
                &selection.carrier,
                cl,
                i,
            )
            .map_err(CheckingError::DatatypeInvalid)?;
            clause_proofs.push(cp);
        }
        let conj_proof = crate::kernel_helpers::build_left_conj(&ctx_t, clause_proofs)
            .map_err(CheckingError::DatatypeInvalid)?;

        let mut law = felix_kernel::imported_proof(&ctx_t, pred_induct_ix, &pred_induct_fact);
        for param_t in &selection.parameters {
            let p_scoped = ctx_t
                .scoped_term(param_t)
                .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
            law = forall_elimination_proof(law, p_scoped)
                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
        }
        let pred_scoped = ctx_t
            .scoped_term(&selection.predicate)
            .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
        law = forall_elimination_proof(law, pred_scoped)
            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;

        let pred_body_term = match &selection.predicate {
            CanonicalTerm::Lam(_, b) => (**b).clone(),
            _ => return Err(invalid("structural induction predicate is not a lambda")),
        };
        let universal_term = CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::imp(
                CanonicalTerm::app(
                    CanonicalTerm::app(
                        CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                        CanonicalTerm::Bound(0),
                    ),
                    felix_core::shift_canonical(1, 0, &selection.carrier),
                ),
                pred_body_term,
            ),
        );
        let expected_imp = ctx_t
            .scoped_term(&CanonicalTerm::imp(
                conj_proof.statement().term().clone(),
                universal_term,
            ))
            .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
        let applicable = conversion_proof(&ctx_t, law, expected_imp)
            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
        let universal_proof = implication_elimination_proof(applicable, conj_proof)
            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;

        let mut final_in_ctx_t = match selection.selected_idx {
            None => conversion_proof(&ctx_t, universal_proof, goal.clone())
                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?,
            Some(ind_idx) => {
                let arg = ctx_t
                    .scoped_term(&CanonicalTerm::Bound(ind_idx))
                    .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
                let inst_p = forall_elimination_proof(universal_proof, arg)
                    .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                let membership = CanonicalTerm::app(
                    CanonicalTerm::app(
                        CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                        CanonicalTerm::Bound(ind_idx),
                    ),
                    selection.carrier.clone(),
                );
                let mut mem_proof = None;
                let offset = branch_targets.len();
                for h_ix in 0..ctx.hypotheses().len() {
                    let hp = hypothesis_proof(&ctx_t, HypothesisIx(offset + h_ix))
                        .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                    if let Some(found) = find_conjunct_proof(hp, &membership) {
                        mem_proof = Some(found);
                        break;
                    }
                }
                let mem_proof = mem_proof.ok_or_else(|| {
                    invalid("active datatype membership hypothesis could not be extracted")
                })?;
                let applied = implication_elimination_proof(inst_p, mem_proof)
                    .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                conversion_proof(&ctx_t, applied, goal.clone())
                    .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?
            }
        };

        // Cut out all `branch_targets` hypotheses using the verified `branch_proofs_in_ctx`.
        for t in &branch_targets {
            final_in_ctx_t = implication_introduction_proof(t.clone(), final_in_ctx_t)
                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
        }
        for bp in branch_proofs_in_ctx.into_iter().rev() {
            final_in_ctx_t = implication_elimination_proof(final_in_ctx_t, bp)
                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
        }
        let _ = param_count;
        Ok(final_in_ctx_t)
    }
}
