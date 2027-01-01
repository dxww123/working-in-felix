//! Definition registration and abbreviation visibility.
use super::*;

#[derive(Clone, Copy)]
struct DefinitionName<'a> {
    marker: &'a str,
    is_abbreviation: bool,
}

impl ModuleDriver {
    pub(in crate::declaration) fn register_defn(
        &mut self,
        marker: &str,
        defn: &Defn,
        is_abbreviation: bool,
    ) -> Result<(), CheckingError> {
        self.pending_relational_obligations.borrow_mut().clear();
        self.pending_recursion_preconditions.borrow_mut().clear();
        let name = DefinitionName {
            marker,
            is_abbreviation,
        };
        match defn {
            Defn::Op { assumptions, .. }
            | Defn::Predicate { assumptions, .. }
            | Defn::Fun { assumptions, .. }
                if is_abbreviation && !assumptions.is_empty() =>
            {
                Err(CheckingError::Elaboration(
                    ElaborationError::UnsupportedSyntax(
                        "abbreviation declarations cannot carry header assumptions".into(),
                    ),
                ))
            }
            Defn::Op {
                assumptions,
                head,
                body,
                result_phrase,
            } => self.register_operator(name, assumptions, head, body, result_phrase.as_ref()),
            Defn::Predicate {
                assumptions,
                head,
                body,
            } => self.register_predicate(name, assumptions, head, body),
            Defn::TypedConstant {
                token,
                core_type,
                body,
                ..
            } => self.register_typed_constant(name, token, core_type, body),
            Defn::Fun {
                assumptions,
                head,
                symbolic_equiv,
                body,
                result_phrase,
            } => {
                if symbolic_equiv.is_some() {
                    return Err(CheckingError::Elaboration(
                        ElaborationError::UnsupportedSyntax(
                            "combined symbolic alias on function definition is not supported; define a separate symbolic alias instead".into(),
                        ),
                    ));
                }
                self.register_function(name, assumptions, head, body, result_phrase.as_ref())
            }
        }
    }

    fn register_operator(
        &mut self,
        name: DefinitionName<'_>,
        assumptions: &[felix_syntax::Asm],
        head: &felix_syntax::SymbolPattern,
        body: &felix_syntax::Expr,
        result_phrase: Option<&felix_syntax::NounPhrase>,
    ) -> Result<(), CheckingError> {
        let DefinitionName {
            marker,
            is_abbreviation,
        } = name;
        // Haskell `Binding.hs:234-238` (`R12-G6-3`).
        if crate::set_construction::fixed_semantic_mixfix_pattern(&head.symbol.pattern).is_some() {
            return Err(CheckingError::Elaboration(
                ElaborationError::UnsupportedSyntax(format!(
                    "cannot redefine fixed semantic vocabulary `{}`",
                    head.symbol.marker.0
                )),
            ));
        }
        let params: Vec<String> = head.vars.iter().map(|v| v.name_key()).collect();
        ensure_distinct_var_symbols_iter(&head.vars, self.elab_env())
            .map_err(CheckingError::Elaboration)?;
        let has_let_struct = assumptions
            .iter()
            .any(|a| matches!(a, felix_syntax::Asm::LetStruct(..)));
        let gt_before = self.closure.global_typing();
        let (rhs_term, rhs_ty, arity, contextual_reqs, header_guards, body_had_rec) = {
            let env = self.elab_env();
            let mut scope = ElaborationScope::new();
            let use_contextual_binder = is_abbreviation && !has_let_struct;
            if use_contextual_binder {
                scope.push_contextual_binder();
            }
            for v in &head.vars {
                scope.push_located(v.name_key(), CoreType::Set, Some(v.location().clone()));
            }
            if let Err(e) = validate_set_term_defn_headers(
                &self.closure,
                &gt_before,
                &mut scope,
                assumptions,
                env,
            ) {
                self.pending_relational_obligations.borrow_mut().clear();
                self.pending_recursion_preconditions.borrow_mut().clear();
                return Err(CheckingError::Elaboration(e));
            }
            let raw_header_guards = scope.current_guards_shifted();
            let rec_before_body = self.pending_recursion_preconditions.borrow().len();
            let body_env = ElaborationEnv {
                allow_outer_replace_pred: !is_abbreviation,
                ..env
            };
            let elab = elaborate_expr_checked_with_env(
                &self.closure,
                &gt_before,
                &mut scope,
                body,
                body_env,
            );
            let r = match elab {
                Ok(r) => r,
                Err(e) => {
                    self.pending_relational_obligations.borrow_mut().clear();
                    self.pending_recursion_preconditions.borrow_mut().clear();
                    return Err(CheckingError::Elaboration(e));
                }
            };
            let body_had_rec = self
                .pending_recursion_preconditions
                .borrow()
                .iter()
                .skip(rec_before_body)
                .any(|p| !p.is_formation_contract);
            if use_contextual_binder {
                let reqs = scope.take_contextual_requirements();
                if !reqs.is_empty() {
                    (
                        r.term().clone(),
                        r.core_type().clone(),
                        params.len() + 1,
                        Some(reqs),
                        raw_header_guards,
                        body_had_rec,
                    )
                } else {
                    let stripped =
                        unshift_unused_binder(r.term(), params.len()).ok_or_else(|| {
                            CheckingError::Elaboration(ElaborationError::StructureSoundness(
                                "contextual binder escaped without recorded field requirements"
                                    .into(),
                            ))
                        })?;
                    let mut unshifted_guards = Vec::with_capacity(raw_header_guards.len());
                    for g in &raw_header_guards {
                        let ug = unshift_unused_binder(g, params.len()).ok_or_else(|| {
                            CheckingError::Elaboration(ElaborationError::StructureSoundness(
                                "contextual binder escaped in definition header guard".into(),
                            ))
                        })?;
                        unshifted_guards.push(ug);
                    }
                    (
                        stripped,
                        r.core_type().clone(),
                        params.len(),
                        None,
                        unshifted_guards,
                        body_had_rec,
                    )
                }
            } else {
                (
                    r.term().clone(),
                    r.core_type().clone(),
                    params.len(),
                    None,
                    raw_header_guards,
                    body_had_rec,
                )
            }
        };
        self.verify_pending_recursion_preconditions_closed()?;
        let rel_funcs = self.discharge_pending_relational_obligations_closed(marker)?;
        let mut fn_ty = rhs_ty;
        let mut lam_body = rhs_term.clone();
        for _ in 0..arity {
            fn_ty = CoreType::arrow(CoreType::Set, fn_ty);
            lam_body = CanonicalTerm::lam(CoreType::Set, lam_body);
        }
        let def_frozen = check_canonical_core(&gt_before, &lam_body)
            .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
        let sym_name = head.symbol.marker.0.clone();
        let id = self.register_global(sym_name.clone(), fn_ty.clone(), Some(def_frozen))?;
        if body_had_rec && !header_guards.is_empty() {
            self.recursive_preconditions.insert(
                id,
                crate::elaboration::RecursivePrecondition {
                    arity,
                    requirements: header_guards,
                },
            );
        } else if !is_abbreviation {
            if let Some(contract) =
                self.build_hosted_formation_contract(arity, &header_guards, None, &[])?
            {
                self.formation_contracts.insert(id, contract);
            }
        }
        if is_apply_command_pattern(&head.symbol.pattern) && sym_name != "apply" {
            self.bind_global_alias("apply", id)?;
        }
        if let Some(reqs) = contextual_reqs {
            self.contextual_abbreviations.insert(id, reqs);
        }
        let struct_body_marker = self.compute_struct_body_marker(Some(body), &lam_body, &fn_ty);
        // Haskell `Binding.hs:1229-1238` (`R12-G6-6`, `R13-G4-F1`, `R13-G6-B32`):
        // abbreviations and definitions producing raw structure aggregates (including
        // empty `\structure{}`), reducts, reconstructions, beta-redexes, or aliases
        // of existing `struct_globals` always retain `struct_globals` opacity tracking.
        if let Some(sm) = struct_body_marker {
            self.struct_globals.insert(id, sm);
        }
        let gt_after = self.closure.global_typing();
        let raw_def_eq_term = CanonicalTerm::definition_equation_target(id, &fn_ty, &lam_body);
        let raw_def_eq = check_canonical_core(&gt_after, &raw_def_eq_term)
            .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
        self.attach_pending_header_provenance(&raw_def_eq);
        let (eq_frozen, descriptor) = self.derive_set_construction_or_def_eq(
            &gt_after,
            &raw_def_eq,
            &rel_funcs,
            arity,
            body,
            &rhs_term,
        )?;
        self.publish_operator_equation(name, id, &gt_after, Some(body), eq_frozen, descriptor)?;
        if let Some(np) = result_phrase {
            let head_expr = felix_syntax::Expr::Op(
                felix_syntax::Location::anonymous(0, 0),
                head.symbol.clone(),
                head.vars
                    .iter()
                    .cloned()
                    .map(felix_syntax::Expr::Var)
                    .collect(),
            );
            let res_name = if marker.is_empty() {
                self.anonymous_global_name("op_result", id)
            } else {
                format!("{marker}_result")
            };
            self.verify_and_register_result_phrase(
                &gt_after,
                &res_name,
                &raw_def_eq,
                &params,
                assumptions,
                felix_syntax::Term::Expr(head_expr),
                felix_syntax::Term::Expr(body.clone()),
                np,
            )?;
        }
        Ok(())
    }

    fn register_predicate(
        &mut self,
        name: DefinitionName<'_>,
        assumptions: &[felix_syntax::Asm],
        head: &DefnHead,
        body: &felix_syntax::Stmt,
    ) -> Result<(), CheckingError> {
        let DefinitionName {
            marker,
            is_abbreviation,
        } = name;
        let (param_vars, key): (Vec<&felix_syntax::VarSymbol>, String) = match head {
            DefnHead::Adj(v, adj) => {
                if crate::set_construction::is_builtin_eq_adj_identity(&adj.item.identity) {
                    return Err(CheckingError::Elaboration(
                        ElaborationError::UnsupportedSyntax(
                            "cannot redefine fixed semantic equality adjective".into(),
                        ),
                    ));
                }
                let mut ps = vec![v];
                ps.extend(adj.args.iter());
                (ps, adj_lookup_key(&adj.item.identity))
            }
            DefnHead::Verb(v, verb) => {
                if crate::set_construction::is_builtin_eq_verb(&verb.item) {
                    return Err(CheckingError::Elaboration(
                        ElaborationError::UnsupportedSyntax(
                            "cannot redefine fixed semantic equality verb".into(),
                        ),
                    ));
                }
                let mut ps = vec![v];
                ps.extend(verb.args.iter());
                (ps, verb_lookup_key(&verb.item.marker.0))
            }
            DefnHead::Noun(v, noun) => {
                if crate::elaboration::is_builtin_elem_noun(&noun.item) {
                    return Err(CheckingError::Elaboration(
                        ElaborationError::UnsupportedSyntax(
                            "cannot redefine fixed semantic element-of noun".into(),
                        ),
                    ));
                }
                let mut ps = vec![v];
                ps.extend(noun.args.iter());
                (ps, noun_lookup_key(&noun.item.marker.0))
            }
            DefnHead::Rel(l, rel, rel_params, r) => {
                if rel_params.is_empty()
                    && crate::set_construction::fixed_semantic_relation(rel).is_some()
                {
                    return Err(CheckingError::Elaboration(
                        ElaborationError::UnsupportedSyntax(format!(
                            "cannot redefine fixed semantic relation `{}`",
                            rel.token.to_display_text()
                        )),
                    ));
                }
                let mut ps: Vec<&felix_syntax::VarSymbol> = rel_params.iter().collect();
                ps.push(l);
                ps.push(r);
                (ps, rel.marker.0.clone())
            }
            DefnHead::SymbolicPredicate(_, m, vars) => (vars.iter().collect(), m.0.clone()),
        };
        let params: Vec<String> = param_vars.iter().map(|v| v.name_key()).collect();
        ensure_distinct_var_symbols_iter(param_vars.iter().copied(), self.elab_env())
            .map_err(CheckingError::Elaboration)?;
        // Collect positive conjunctive structure assertions (`$X$ is a <struct>`) from
        // `body` so sibling conjuncts enforce structure soundness (matching Haskell
        // `compileHostedPredicateStatement`, e.g. rejecting `$X$ is a magma and $X$ is inhabited`).
        let mut body_struct_vars: Vec<(String, String)> = Vec::new();
        collect_body_positive_struct_vars(body, &mut body_struct_vars);
        let mut header_struct_vars = Vec::new();
        for asm in assumptions {
            if let felix_syntax::Asm::LetStruct(vs, _) = asm {
                for v in vs {
                    let k = v.name_key();
                    if params.contains(&k) {
                        header_struct_vars.push(k);
                    }
                }
            }
        }
        let gt_before = self.closure.global_typing();
        let (rhs_term, arity, contextual_reqs, header_guards, body_had_rec) = {
            let env = self.elab_env();
            let mut scope = ElaborationScope::new();
            let use_contextual_binder = is_abbreviation;
            if use_contextual_binder {
                scope.push_contextual_binder();
            }
            for v in &param_vars {
                scope.push_located(v.name_key(), CoreType::Set, Some(v.location().clone()));
            }
            let rec_before_body = self.pending_recursion_preconditions.borrow().len();
            let elab = elaborate_predicate_defn_checked_with_env(
                &self.closure,
                &gt_before,
                &mut scope,
                assumptions,
                body,
                &body_struct_vars,
                env,
            );
            let (r, raw_header_guards) = match elab {
                Ok(r) => r,
                Err(e) => {
                    self.pending_relational_obligations.borrow_mut().clear();
                    self.pending_recursion_preconditions.borrow_mut().clear();
                    return Err(CheckingError::Elaboration(e));
                }
            };
            let body_had_rec = self
                .pending_recursion_preconditions
                .borrow()
                .iter()
                .skip(rec_before_body)
                .any(|p| !p.is_formation_contract);
            if use_contextual_binder {
                let reqs = scope.take_contextual_requirements();
                if !reqs.is_empty() {
                    (
                        r.term().clone(),
                        params.len() + 1,
                        Some(reqs),
                        raw_header_guards,
                        body_had_rec,
                    )
                } else {
                    let stripped =
                        unshift_unused_binder(r.term(), params.len()).ok_or_else(|| {
                            CheckingError::Elaboration(ElaborationError::StructureSoundness(
                                "contextual binder escaped without recorded field requirements"
                                    .into(),
                            ))
                        })?;
                    let mut unshifted_guards = Vec::with_capacity(raw_header_guards.len());
                    for g in &raw_header_guards {
                        let ug = unshift_unused_binder(g, params.len()).ok_or_else(|| {
                            CheckingError::Elaboration(ElaborationError::StructureSoundness(
                                "contextual binder escaped in predicate header guard".into(),
                            ))
                        })?;
                        unshifted_guards.push(ug);
                    }
                    (stripped, params.len(), None, unshifted_guards, body_had_rec)
                }
            } else {
                (
                    r.term().clone(),
                    params.len(),
                    None,
                    raw_header_guards,
                    body_had_rec,
                )
            }
        };
        let _ = self.discharge_pending_relational_obligations_closed(marker)?;
        let mut fn_ty = CoreType::Prop;
        let mut lam_body = rhs_term.clone();
        for _ in 0..arity {
            fn_ty = CoreType::arrow(CoreType::Set, fn_ty);
            lam_body = CanonicalTerm::lam(CoreType::Set, lam_body);
        }
        let def_frozen = check_canonical_core(&gt_before, &lam_body)
            .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
        let mut reg_key = key.clone();
        match head {
            DefnHead::Adj(v, _) => {
                // The subject's header selects the adjective reading. Structure
                // assertions in the body only supply evidence while elaborating it.
                if header_struct_vars.contains(&v.name_key()) {
                    self.struct_adjectives.insert(key.clone());
                    reg_key = format!("struct:{key}");
                }
            }
            DefnHead::Noun(v, _) => {
                let vk = v.name_key();
                if header_struct_vars.contains(&vk)
                    || body_struct_vars.iter().any(|(n, _)| n == &vk)
                    || stmt_treats_var_as_struct(
                        body,
                        &vk,
                        &self.closure,
                        &self.struct_adjectives,
                        &self.struct_nouns,
                    )
                {
                    self.struct_nouns.insert(key.clone());
                }
            }
            _ => {}
        }
        self.verify_pending_recursion_preconditions_closed()?;
        let id = self.register_global(reg_key, fn_ty.clone(), Some(def_frozen))?;
        if body_had_rec && !header_guards.is_empty() {
            self.recursive_preconditions.insert(
                id,
                crate::elaboration::RecursivePrecondition {
                    arity,
                    requirements: header_guards,
                },
            );
        } else if !is_abbreviation {
            let (noun_subject_db, noun_rel_gids) = if let DefnHead::Noun(ref subj_var, _) = head {
                if arity > 0 {
                    (
                        Some(arity - 1),
                        self.collect_header_relation_gids_for_subject(
                            assumptions,
                            &subj_var.name_key(),
                        ),
                    )
                } else {
                    (None, Vec::new())
                }
            } else {
                (None, Vec::new())
            };
            if let Some(contract) = self.build_hosted_formation_contract(
                arity,
                &header_guards,
                noun_subject_db,
                &noun_rel_gids,
            )? {
                self.formation_contracts.insert(id, contract);
            }
        }
        if let Some(reqs) = contextual_reqs {
            self.contextual_abbreviations.insert(id, reqs);
        }
        let gt_after = self.closure.global_typing();
        let eq_term = CanonicalTerm::definition_equation_target(id, &fn_ty, &lam_body);
        let eq_frozen = check_canonical_core(&gt_after, &eq_term)
            .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
        self.publish_plain_equation(name, id, &eq_frozen)?;
        self.register_predicate_views(name, id, arity, &gt_after, &eq_frozen, &rhs_term)
    }

    fn register_predicate_views(
        &mut self,
        name: DefinitionName<'_>,
        id: GlobalId,
        arity: usize,
        gt_after: &felix_core::GlobalTyping<GlobalId>,
        eq_frozen: &FrozenCheckedCore<GlobalId>,
        rhs_term: &CanonicalTerm<GlobalId>,
    ) -> Result<(), CheckingError> {
        let DefinitionName {
            marker,
            is_abbreviation,
        } = name;
        // Extract kernel-replayed predicate definition views (`P(args) -> C_i`)
        // Project every conjunct of a canonical predicate definition into `notions`
        // as a `RuleOrigin::Definition` forward view (`CheckedDefinitionProjection`,
        // matching Haskell `Notion/Registration.hs:110-113`), including whole-formula
        // conjuncts (`Forall`, `Eq`, `Member`, etc.) even when `concl_globals.is_empty()`
        // (`notion-whole-boundaries.tex`, `notion-whole-derived-universal.tex`).
        // Only conjuncts mentioning globals are added to ATP's `classifications` pool
        // so unrelated intrinsic-only views stay out of the premise pool.
        if !is_abbreviation {
            let mut conjuncts = Vec::new();
            let mut cur_path = Vec::new();
            flatten_conjunction_with_paths(rhs_term, &mut cur_path, &mut conjuncts);
            if !conjuncts.is_empty() {
                let base_name = if marker.is_empty() {
                    self.anonymous_global_name("def", id)
                } else {
                    marker.to_string()
                };
                let root = ProofContext::root(self.foundation.clone(), gt_after.clone());
                let def_import = (felix_kernel::ImportIx(0), eq_frozen);
                for (vi, (conj, path)) in conjuncts.into_iter().enumerate() {
                    let view_proof = crate::kernel_helpers::prove_predicate_conjunct_view(
                        &root, def_import, id, arity, &path,
                    )
                    .map_err(|e| {
                        CheckingError::KernelReplayFailed(format!(
                            "predicate view kernel proof failed for `{base_name}`: {e}"
                        ))
                    })?;
                    let view_frozen = record_proofs::replay_checked_proof(
                        &root,
                        std::slice::from_ref(eq_frozen),
                        &view_proof,
                    )
                    .map_err(CheckingError::KernelReplayFailed)?;
                    self.record_replayed_fact_dependencies(
                        &view_frozen,
                        std::slice::from_ref(eq_frozen),
                    );
                    let view_name = format!("{base_name}_view_{vi}");
                    self.notions
                        .classify_and_register_definition(view_name.clone(), view_frozen.clone());
                    let raw_concl_globals = conclusion_global_ids(conj);
                    if !raw_concl_globals.is_empty() {
                        let (prem_globals, concl_globals) =
                            split_premise_and_conclusion_globals(view_frozen.term());
                        if let Some(target_gid) = forward_view_target_global(conj) {
                            if target_gid != id {
                                self.pred_forward_views.entry(id).or_default().push((
                                    self.current_module,
                                    view_name.clone(),
                                    target_gid,
                                    view_frozen.clone(),
                                ));
                            }
                        }
                        self.push_classification(
                            view_name,
                            prem_globals,
                            concl_globals,
                            view_frozen,
                        );
                    }
                }
            }
        }
        // Register kernel-replayed `subseteq_elim` (`∀A, B, x. A ⊆ B → x ∈ A → x ∈ B`)
        // in `self.notions` when `subseteq` is defined so `A ⊆ B ∧ x ∈ A ⊢ x ∈ B` closes
        // purely in `felix_kernel`.
        if marker == "subseteq" && arity == 2 {
            let root = ProofContext::root(self.foundation.clone(), gt_after.clone());
            let def_import = (felix_kernel::ImportIx(0), eq_frozen);
            if let Ok(elim_p) = crate::kernel_helpers::introduce_set_foralls(&root, 3, |c| {
                let a = CanonicalTerm::Bound(2);
                let b = CanonicalTerm::Bound(1);
                let x = CanonicalTerm::Bound(0);
                let sub_ab = CanonicalTerm::app(
                    CanonicalTerm::app(CanonicalTerm::Global(id), a.clone()),
                    b.clone(),
                );
                let mem_xa = crate::kernel_helpers::member(x.clone(), a.clone());
                crate::kernel_helpers::assume(c, &sub_ab, |c1| {
                    crate::kernel_helpers::assume(c1, &mem_xa, |c2| {
                        let def_eq = crate::kernel_helpers::use_import(
                            c2,
                            def_import,
                            &[a.clone(), b.clone()],
                        )?;
                        let h_sub = crate::kernel_helpers::indexed_hyp(c2, 1)?;
                        let h_mem = crate::kernel_helpers::indexed_hyp(c2, 0)?;
                        let fa = crate::kernel_helpers::eq_mp(def_eq, h_sub)?;
                        let imp =
                            crate::kernel_helpers::specialize(c2, fa, std::slice::from_ref(&x))?;
                        crate::kernel_helpers::mp(imp, h_mem)
                    })
                })
            }) {
                let replayed = record_proofs::replay_checked_proof(
                    &root,
                    std::slice::from_ref(eq_frozen),
                    &elim_p,
                )
                .map_err(CheckingError::KernelReplayFailed)?;
                self.record_replayed_fact_dependencies(&replayed, std::slice::from_ref(eq_frozen));
                self.notions.register_subseteq_elim(id, replayed);
            }
        }
        Ok(())
    }

    fn register_typed_constant(
        &mut self,
        name: DefinitionName<'_>,
        token: &felix_syntax::Token,
        core_type: &felix_syntax::ConcreteType,
        body: &felix_syntax::TypedExpression,
    ) -> Result<(), CheckingError> {
        let tc_pat = felix_syntax::Pattern::from_holey(vec![Some(token.clone())]);
        if crate::set_construction::fixed_semantic_mixfix_pattern(&tc_pat).is_some() {
            return Err(CheckingError::Elaboration(
                ElaborationError::UnsupportedSyntax(format!(
                    "cannot redefine fixed semantic vocabulary `{}`",
                    token.to_display_text()
                )),
            ));
        }
        let mut scope = ElaborationScope::new();
        let gt_before = self.closure.global_typing();
        let rhs = {
            let env = self.elab_env();
            match body {
                felix_syntax::TypedExpression::Expr(e) => {
                    elaborate_expr_checked_with_env(&self.closure, &gt_before, &mut scope, e, env)
                }
                felix_syntax::TypedExpression::Formula(f) => elaborate_stmt_checked_with_env(
                    &self.closure,
                    &gt_before,
                    &mut scope,
                    &felix_syntax::Stmt::Formula((**f).clone()),
                    env,
                ),
            }
            .map_err(CheckingError::Elaboration)?
        };
        self.verify_pending_recursion_preconditions_closed()?;
        let _ = self.discharge_pending_relational_obligations_closed(name.marker)?;
        let def_frozen = rhs.close().ok_or(CheckingError::NotClosed)?;
        let ty = core_type.to_core_type();
        let id = self.register_global(
            token.to_display_text(),
            ty.clone(),
            Some(def_frozen.clone()),
        )?;
        let body_expr_ref = match body {
            felix_syntax::TypedExpression::Expr(expr_box) => Some(expr_box.as_ref()),
            _ => None,
        };
        if let Some(sm) = self.compute_struct_body_marker(body_expr_ref, def_frozen.term(), &ty) {
            self.struct_globals.insert(id, sm);
        }
        let gt_after = self.closure.global_typing();
        let eq_term = CanonicalTerm::definition_equation_target(id, &ty, def_frozen.term());
        let eq_frozen = check_canonical_core(&gt_after, &eq_term)
            .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
        self.publish_plain_equation(name, id, &eq_frozen)
    }

    fn register_function(
        &mut self,
        name: DefinitionName<'_>,
        assumptions: &[felix_syntax::Asm],
        head: &felix_syntax::Fun<felix_syntax::VarSymbol>,
        body: &felix_syntax::Term,
        result_phrase: Option<&felix_syntax::NounPhrase>,
    ) -> Result<(), CheckingError> {
        let DefinitionName {
            marker,
            is_abbreviation,
        } = name;
        let params: Vec<String> = head.args.iter().map(|v| v.name_key()).collect();
        ensure_distinct_var_symbols_iter(&head.args, self.elab_env())
            .map_err(CheckingError::Elaboration)?;
        let has_let_struct = assumptions
            .iter()
            .any(|a| matches!(a, felix_syntax::Asm::LetStruct(..)));
        let gt_before = self.closure.global_typing();
        let (rhs_term, rhs_ty, arity, contextual_reqs, body_expr_opt, header_guards, body_had_rec) = {
            let env = self.elab_env();
            let mut scope = ElaborationScope::new();
            let use_contextual_binder = is_abbreviation && !has_let_struct;
            if use_contextual_binder {
                scope.push_contextual_binder();
            }
            for v in &head.args {
                scope.push_located(v.name_key(), CoreType::Set, Some(v.location().clone()));
            }
            if let Err(e) = validate_set_term_defn_headers(
                &self.closure,
                &gt_before,
                &mut scope,
                assumptions,
                env,
            ) {
                self.pending_relational_obligations.borrow_mut().clear();
                self.pending_recursion_preconditions.borrow_mut().clear();
                return Err(CheckingError::Elaboration(e));
            }
            let raw_header_guards = scope.current_guards_shifted();
            let rec_before_body = self.pending_recursion_preconditions.borrow().len();
            let body_env = ElaborationEnv {
                allow_outer_replace_pred: !is_abbreviation,
                ..env
            };
            let (checked, expr_opt) = match body {
                felix_syntax::Term::Expr(e) => (
                    elaborate_expr_checked_with_env(
                        &self.closure,
                        &gt_before,
                        &mut scope,
                        e,
                        body_env,
                    )
                    .map_err(|err| {
                        self.pending_relational_obligations.borrow_mut().clear();
                        self.pending_recursion_preconditions.borrow_mut().clear();
                        CheckingError::Elaboration(err)
                    })?,
                    Some(e),
                ),
                other => (
                    elaborate_term_as_set_checked_with_env(
                        &self.closure,
                        &gt_before,
                        &mut scope,
                        other,
                        env,
                    )
                    .map_err(|err| {
                        self.pending_relational_obligations.borrow_mut().clear();
                        self.pending_recursion_preconditions.borrow_mut().clear();
                        CheckingError::Elaboration(err)
                    })?,
                    None,
                ),
            };
            let body_had_rec = self
                .pending_recursion_preconditions
                .borrow()
                .iter()
                .skip(rec_before_body)
                .any(|p| !p.is_formation_contract);
            if use_contextual_binder {
                let reqs = scope.take_contextual_requirements();
                if !reqs.is_empty() {
                    (
                        checked.term().clone(),
                        checked.core_type().clone(),
                        params.len() + 1,
                        Some(reqs),
                        expr_opt,
                        raw_header_guards,
                        body_had_rec,
                    )
                } else {
                    let stripped =
                        unshift_unused_binder(checked.term(), params.len()).ok_or_else(|| {
                            CheckingError::Elaboration(ElaborationError::StructureSoundness(
                                "contextual binder escaped without recorded field requirements"
                                    .into(),
                            ))
                        })?;
                    let mut unshifted_guards = Vec::with_capacity(raw_header_guards.len());
                    for g in &raw_header_guards {
                        let ug = unshift_unused_binder(g, params.len()).ok_or_else(|| {
                            CheckingError::Elaboration(ElaborationError::StructureSoundness(
                                "contextual binder escaped in function header guard".into(),
                            ))
                        })?;
                        unshifted_guards.push(ug);
                    }
                    (
                        stripped,
                        checked.core_type().clone(),
                        params.len(),
                        None,
                        expr_opt,
                        unshifted_guards,
                        body_had_rec,
                    )
                }
            } else {
                (
                    checked.term().clone(),
                    checked.core_type().clone(),
                    params.len(),
                    None,
                    expr_opt,
                    raw_header_guards,
                    body_had_rec,
                )
            }
        };
        self.verify_pending_recursion_preconditions_closed()?;
        let rel_funcs = self.discharge_pending_relational_obligations_closed(marker)?;
        let mut fn_ty = rhs_ty;
        let mut lam_body = rhs_term.clone();
        for _ in 0..arity {
            fn_ty = CoreType::arrow(CoreType::Set, fn_ty);
            lam_body = CanonicalTerm::lam(CoreType::Set, lam_body);
        }
        let def_frozen = check_canonical_core(&gt_before, &lam_body)
            .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
        let id = self.register_global(
            head.phrase.marker.0.clone(),
            fn_ty.clone(),
            Some(def_frozen),
        )?;
        if body_had_rec && !header_guards.is_empty() {
            self.recursive_preconditions.insert(
                id,
                crate::elaboration::RecursivePrecondition {
                    arity,
                    requirements: header_guards,
                },
            );
        } else if !is_abbreviation {
            if let Some(contract) =
                self.build_hosted_formation_contract(arity, &header_guards, None, &[])?
            {
                self.formation_contracts.insert(id, contract);
            }
        }
        if let Some(reqs) = contextual_reqs {
            self.contextual_abbreviations.insert(id, reqs);
        }
        let struct_body_marker = self.compute_struct_body_marker(body_expr_opt, &lam_body, &fn_ty);
        // Haskell `Binding.hs:1229-1238` (`R12-G6-6`, `R13-G4-F1`, `R13-G6-B32`):
        // abbreviations and definitions producing raw structure values retain
        // `struct_globals` opacity tracking.
        if let Some(sm) = struct_body_marker {
            self.struct_globals.insert(id, sm);
        }
        let gt_after = self.closure.global_typing();
        let raw_def_eq_term = CanonicalTerm::definition_equation_target(id, &fn_ty, &lam_body);
        let raw_def_eq = check_canonical_core(&gt_after, &raw_def_eq_term)
            .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
        self.attach_pending_header_provenance(&raw_def_eq);
        let (eq_frozen, descriptor) = if let Some(body_expr) = body_expr_opt {
            self.derive_set_construction_or_def_eq(
                &gt_after,
                &raw_def_eq,
                &rel_funcs,
                arity,
                body_expr,
                &rhs_term,
            )?
        } else {
            (
                raw_def_eq.clone(),
                KernelConstructionDescriptor::CheckedDefinitionEquation,
            )
        };
        self.publish_operator_equation(name, id, &gt_after, body_expr_opt, eq_frozen, descriptor)?;
        if let Some(np) = result_phrase {
            let head_fun = felix_syntax::Fun {
                location: head.location.clone(),
                phrase: head.phrase.clone(),
                args: head
                    .args
                    .iter()
                    .cloned()
                    .map(|v| felix_syntax::Term::Expr(felix_syntax::Expr::Var(v)))
                    .collect(),
            };
            let res_name = if marker.is_empty() {
                self.anonymous_global_name("fun_result", id)
            } else {
                format!("{marker}_result")
            };
            self.verify_and_register_result_phrase(
                &gt_after,
                &res_name,
                &raw_def_eq,
                &params,
                assumptions,
                felix_syntax::Term::Fun(head_fun),
                body.clone(),
                np,
            )?;
        }
        Ok(())
    }

    fn remember_equation(
        &mut self,
        name: DefinitionName<'_>,
        id: GlobalId,
        equation: &FrozenCheckedCore<GlobalId>,
    ) {
        let key = if name.marker.is_empty() {
            let prefix = if name.is_abbreviation { "abbr" } else { "def" };
            self.anonymous_global_name(prefix, id)
        } else {
            name.marker.to_string()
        };
        if name.is_abbreviation {
            self.abbreviation_facts.insert(id, (key, equation.clone()));
            self.maybe_register_inline_abbreviation(id, equation);
        } else {
            self.definition_facts.insert(id, (key, equation.clone()));
        }
    }

    fn publish_plain_equation(
        &mut self,
        name: DefinitionName<'_>,
        id: GlobalId,
        eq_frozen: &FrozenCheckedCore<GlobalId>,
    ) -> Result<(), CheckingError> {
        let DefinitionName {
            marker,
            is_abbreviation,
        } = name;
        self.attach_pending_header_provenance(eq_frozen);
        self.remember_equation(name, id, eq_frozen);
        if !is_abbreviation && !marker.is_empty() {
            self.insert_fact_alias(marker.to_string(), eq_frozen.clone())?;
            self.publish_authority(
                marker.to_string(),
                FactAuthority::kernel(
                    marker,
                    KernelConstructionDescriptor::CheckedDefinitionEquation,
                ),
            );
        }
        Ok(())
    }

    // Both symbolic and natural-language definitions can generate the same
    // replacement law. Assign the same provenance and alias policy to both.
    fn publish_operator_equation(
        &mut self,
        name: DefinitionName<'_>,
        id: GlobalId,
        gt_after: &felix_core::GlobalTyping<GlobalId>,
        body_expr_opt: Option<&felix_syntax::Expr>,
        eq_frozen: FrozenCheckedCore<GlobalId>,
        descriptor: KernelConstructionDescriptor,
    ) -> Result<(), CheckingError> {
        let DefinitionName {
            marker,
            is_abbreviation,
        } = name;
        self.attach_pending_header_provenance(&eq_frozen);
        let base_name = if marker.is_empty() {
            self.anonymous_global_name("def", id)
        } else {
            marker.to_string()
        };
        let is_rel_replace_ext = descriptor
            == KernelConstructionDescriptor::CheckedSetConstructionExtensionality
            && matches!(body_expr_opt, Some(felix_syntax::Expr::ReplacePred(..)));
        let ext_fact_key = if is_rel_replace_ext && (is_abbreviation || marker.is_empty()) {
            self.allocate_anonymous_authority_key(
                &self.anonymous_global_name("replace_pred_ext", id),
            )
        } else {
            base_name
        };
        if !is_abbreviation
            && descriptor == KernelConstructionDescriptor::CheckedSetConstructionExtensionality
        {
            self.try_derive_sep_carrier_rule(gt_after, &eq_frozen, &ext_fact_key)?;
            self.set_construction_ext_facts
                .insert(id, (ext_fact_key.clone(), eq_frozen.clone()));
        }
        self.remember_equation(name, id, &eq_frozen);
        if (!is_abbreviation && !marker.is_empty()) || is_rel_replace_ext {
            let auth_key = if !is_abbreviation && !marker.is_empty() {
                marker.to_string()
            } else {
                ext_fact_key
            };
            let mut authority = FactAuthority::kernel(auth_key.clone(), descriptor);
            authority.safety = self.imports_safety(std::slice::from_ref(&eq_frozen));
            self.insert_fact_alias(auth_key.clone(), eq_frozen)?;
            self.has_escape_authorities |= !authority.safety.is_clean();
            self.publish_authority(auth_key, authority);
        }
        Ok(())
    }

    /// Single-entry gate for inserting a checked `Block::Abbreviation` into
    /// `inline_abbreviations` (`R13-G4-F1`, `R13-G4-F5`, `R13-G4-F10`).
    fn maybe_register_inline_abbreviation(
        &mut self,
        id: GlobalId,
        eq_frozen: &FrozenCheckedCore<GlobalId>,
    ) {
        if !self.pending_header_provenance_is_clean()
            || self.recursive_preconditions.contains_key(&id)
            || self.formation_contracts.contains_key(&id)
            || self.definition_facts.contains_key(&id)
            || self.struct_construction_laws.get(&id).is_some()
            || self.requests_by_fact.contains_key(eq_frozen)
            || self.safety_by_fact.contains_key(eq_frozen)
        {
            return;
        }
        let Some(def) = self
            .closure
            .lookup_id(id)
            .and_then(|info| info.definition.clone())
        else {
            return;
        };
        // Mirror Haskell `Binding.hs:108, 1218-1263` (`R19-G6-P1-2`): any clean
        // `\begin{abbreviation}` (including non-FOF-safe higher-order bodies and
        // selector/record-aggregate expressions) expands inline during elaboration.
        self.insert_inline_abbreviation(id, def);
    }
}
