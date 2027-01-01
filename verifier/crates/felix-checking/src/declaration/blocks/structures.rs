//! Structure syntax, inheritance and registration of structure rules.
use super::*;

mod inheritance;

type ParentSchemaEntry = (
    GlobalId,
    String,
    FrozenCheckedCore<GlobalId>,
    Vec<CanonicalTerm<GlobalId>>,
    Option<String>,
);

impl ModuleDriver {
    #[inline(never)]
    pub(super) fn check_struct_block(
        &mut self,
        marker: &felix_syntax::Marker,
        struct_decl: &felix_syntax::abstract_ast::StructDecl,
    ) -> Result<(), CheckingError> {
        let (positional_fields, field_owners, parents) = self
            .structures
            .collect_struct_fields_and_parents(&marker.0, struct_decl)
            .map_err(|msg| CheckingError::Elaboration(ElaborationError::StructureSoundness(msg)))?;
        // Ensure every inherited and own field has kernel-verified nominal selector & projection resources,
        // then order canonical `fields` by ascending `FieldResources::digest` (matching Haskell
        // `Map.toAscList (resolvedSchemaFields descriptor)`) while preserving declaration/inheritance
        // order in `positional_fields` for positional aggregate entries.
        let mut field_pairs = Vec::with_capacity(positional_fields.len());
        for field_name in &positional_fields {
            let (owner_mod, origin_struct) = field_owners
                .get(field_name)
                .cloned()
                .unwrap_or_else(|| (self.current_module, marker.0.clone()));
            let key = FieldKey::new(owner_mod, origin_struct, field_name.clone());
            let res = self.ensure_field_resources(&key)?;
            field_pairs.push((field_name.clone(), res));
        }
        field_pairs.sort_by_key(|(_, res)| res.digest);
        let fields: Vec<String> = field_pairs.iter().map(|(f, _)| f.clone()).collect();
        let field_res_list: Vec<FieldResources> = field_pairs.into_iter().map(|(_, r)| r).collect();
        let all_sel_terms: Vec<CanonicalTerm<GlobalId>> = field_res_list
            .iter()
            .map(|r| CanonicalTerm::Global(r.selector_id))
            .collect();

        // Build the structure preamble scope incrementally WITHOUT `subject S` so
        // preamble assumptions cannot reference the unbound subject (`Structure/Schema.hs:606`,
        // `R13-G6-B29`), while still reserving `subject_name` against parameter collision.
        let mut pred_scope = ElaborationScope::new();
        let subject_name = struct_decl.subject.name_key();
        let mut seen_header_names: BTreeMap<String, &felix_syntax::Location> = BTreeMap::new();
        seen_header_names.insert(subject_name.clone(), struct_decl.subject.location());
        let mut param_count = 0usize;
        let mut header_reqs_with_depth: Vec<(usize, CanonicalTerm<GlobalId>)> = Vec::new();
        let env_header = self.elab_env();
        let gt_header = self.closure.global_typing();
        for asm in &struct_decl.assumptions {
            match asm {
                felix_syntax::Asm::LetStruct(vs, snp) => {
                    let mut new_vars = Vec::with_capacity(vs.len());
                    for v in vs {
                        let k = v.name_key();
                        if let Some(&prior_loc) = seen_header_names.get(&k) {
                            env_header.record_duplicate_binder_locations(
                                Some(v.location()),
                                Some(prior_loc),
                            );
                            return Err(CheckingError::Elaboration(
                                ElaborationError::DuplicateParameter(format!(
                                    "duplicate structure header parameter `{k}`"
                                )),
                            ));
                        }
                        seen_header_names.insert(k.clone(), v.location());
                        pred_scope.push_struct_located(
                            k,
                            snp.core.phrase.marker.0.clone(),
                            Some(v.location().clone()),
                        );
                        param_count += 1;
                        new_vars.push(v);
                    }
                    let depth_now = pred_scope.len();
                    for v in new_vars {
                        let st = felix_syntax::Stmt::Struct(
                            Box::new(felix_syntax::Term::Expr(felix_syntax::Expr::Var(v.clone()))),
                            snp.clone(),
                        );
                        let checked = elaborate_stmt_checked_with_env(
                            &self.closure,
                            &gt_header,
                            &mut pred_scope,
                            &st,
                            env_header,
                        )
                        .map_err(CheckingError::Elaboration)?;
                        pred_scope.push_guard(checked.term().clone());
                        header_reqs_with_depth.push((depth_now, checked.term().clone()));
                    }
                }
                felix_syntax::Asm::LetNoun(vs, np) => {
                    let mut new_vars = Vec::with_capacity(vs.len());
                    for v in vs {
                        let k = v.name_key();
                        if let Some(&prior_loc) = seen_header_names.get(&k) {
                            env_header.record_duplicate_binder_locations(
                                Some(v.location()),
                                Some(prior_loc),
                            );
                            return Err(CheckingError::Elaboration(
                                ElaborationError::DuplicateParameter(format!(
                                    "duplicate structure header parameter `{k}`"
                                )),
                            ));
                        }
                        seen_header_names.insert(k.clone(), v.location());
                        pred_scope.push_located(k, CoreType::Set, Some(v.location().clone()));
                        param_count += 1;
                        new_vars.push(v);
                    }
                    let depth_now = pred_scope.len();
                    for v in new_vars {
                        let st = felix_syntax::Stmt::Noun {
                            polarity: felix_syntax::Sign::Positive,
                            args: vec![felix_syntax::Term::Expr(felix_syntax::Expr::Var(
                                v.clone(),
                            ))],
                            noun: Box::new(np.clone()),
                        };
                        let checked = elaborate_stmt_checked_with_env(
                            &self.closure,
                            &gt_header,
                            &mut pred_scope,
                            &st,
                            env_header,
                        )
                        .map_err(CheckingError::Elaboration)?;
                        pred_scope.push_guard(checked.term().clone());
                        header_reqs_with_depth.push((depth_now, checked.term().clone()));
                    }
                }
                felix_syntax::Asm::LetIn(vs, dom_expr) => {
                    // Elaborate `dom_expr` BEFORE pushing `vs` so forward and
                    // self-referential bounds (`Let $R \in S$. Let $S$ be a set.`)
                    // are rejected cleanly.
                    let dom_checked = elaborate_expr_checked_with_env(
                        &self.closure,
                        &gt_header,
                        &mut pred_scope,
                        dom_expr,
                        env_header,
                    )
                    .map_err(CheckingError::Elaboration)?;
                    let dom_outer = dom_checked.term().clone();
                    let mut new_vars = Vec::with_capacity(vs.len());
                    for v in vs {
                        let k = v.name_key();
                        if let Some(&prior_loc) = seen_header_names.get(&k) {
                            env_header.record_duplicate_binder_locations(
                                Some(v.location()),
                                Some(prior_loc),
                            );
                            return Err(CheckingError::Elaboration(
                                ElaborationError::DuplicateParameter(format!(
                                    "duplicate structure header parameter `{k}`"
                                )),
                            ));
                        }
                        seen_header_names.insert(k.clone(), v.location());
                        pred_scope.push_located(k, CoreType::Set, Some(v.location().clone()));
                        param_count += 1;
                        new_vars.push(v);
                    }
                    let depth_now = pred_scope.len();
                    let dom_shifted = felix_core::shift_canonical(new_vars.len(), 0, &dom_outer);
                    if new_vars.is_empty() {
                        let mem = CanonicalTerm::app(
                            CanonicalTerm::app(
                                CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                                CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty),
                            ),
                            dom_outer.clone(),
                        );
                        crate::structure_soundness::check_canonical_structure_soundness(
                            &self.closure,
                            &pred_scope,
                            &mem,
                            env_header,
                        )
                        .map_err(CheckingError::Elaboration)?;
                    }
                    for (i, _) in new_vars.iter().enumerate() {
                        let idx = new_vars.len() - 1 - i;
                        let mem = CanonicalTerm::app(
                            CanonicalTerm::app(
                                CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                                CanonicalTerm::Bound(idx),
                            ),
                            dom_shifted.clone(),
                        );
                        crate::structure_soundness::check_canonical_structure_soundness(
                            &self.closure,
                            &pred_scope,
                            &mem,
                            env_header,
                        )
                        .map_err(CheckingError::Elaboration)?;
                        pred_scope.push_guard(mem.clone());
                        header_reqs_with_depth.push((depth_now, mem));
                    }
                }
                felix_syntax::Asm::LetRelation(vs, relation, rhs_expr) => {
                    let rhs_checked = elaborate_expr_checked_with_env(
                        &self.closure,
                        &gt_header,
                        &mut pred_scope,
                        rhs_expr,
                        env_header,
                    )
                    .map_err(CheckingError::Elaboration)?;
                    let rhs_outer = rhs_checked.term().clone();
                    let mut new_vars = Vec::with_capacity(vs.len());
                    for v in vs {
                        let k = v.name_key();
                        if let Some(&prior_loc) = seen_header_names.get(&k) {
                            env_header.record_duplicate_binder_locations(
                                Some(v.location()),
                                Some(prior_loc),
                            );
                            return Err(CheckingError::Elaboration(
                                ElaborationError::DuplicateParameter(format!(
                                    "duplicate structure header parameter `{k}`"
                                )),
                            ));
                        }
                        seen_header_names.insert(k.clone(), v.location());
                        pred_scope.push_located(k, CoreType::Set, Some(v.location().clone()));
                        param_count += 1;
                        new_vars.push(v);
                    }
                    let depth_now = pred_scope.len();
                    let rhs_shifted = felix_core::shift_canonical(new_vars.len(), 0, &rhs_outer);
                    for (i, _) in new_vars.iter().enumerate() {
                        let idx = new_vars.len() - 1 - i;
                        let guard = elaborate_bound_guard_checked_with_env(
                            &self.closure,
                            &gt_header,
                            &mut pred_scope,
                            felix_syntax::Sign::Positive,
                            relation,
                            CanonicalTerm::Bound(idx),
                            rhs_shifted.clone(),
                            env_header,
                        )
                        .map_err(CheckingError::Elaboration)?;
                        pred_scope.push_guard(guard.term().clone());
                        header_reqs_with_depth.push((depth_now, guard.term().clone()));
                    }
                }
                felix_syntax::Asm::LetEq(v, rhs_expr) => {
                    let rhs_checked = elaborate_expr_checked_with_env(
                        &self.closure,
                        &gt_header,
                        &mut pred_scope,
                        rhs_expr,
                        env_header,
                    )
                    .map_err(CheckingError::Elaboration)?;
                    let rhs_outer = rhs_checked.term().clone();
                    let k = v.name_key();
                    if let Some(&prior_loc) = seen_header_names.get(&k) {
                        env_header
                            .record_duplicate_binder_locations(Some(v.location()), Some(prior_loc));
                        return Err(CheckingError::Elaboration(
                            ElaborationError::DuplicateParameter(format!(
                                "duplicate structure header parameter `{k}`"
                            )),
                        ));
                    }
                    seen_header_names.insert(k.clone(), v.location());
                    pred_scope.push_located(k, CoreType::Set, Some(v.location().clone()));
                    param_count += 1;
                    let depth_now = pred_scope.len();
                    let eq = CanonicalTerm::eq_term(
                        CoreType::Set,
                        CanonicalTerm::Bound(0),
                        felix_core::shift_canonical(1, 0, &rhs_outer),
                    );
                    pred_scope.push_guard(eq.clone());
                    header_reqs_with_depth.push((depth_now, eq));
                }
                felix_syntax::Asm::LetThe(_, _) => {
                    return Err(CheckingError::Elaboration(
                        ElaborationError::UnsupportedSyntax(
                            "header assumption `Let ... be the ...` is not supported".into(),
                        ),
                    ));
                }
                felix_syntax::Asm::Suppose(st) => {
                    let depth_now = pred_scope.len();
                    let checked = elaborate_stmt_checked_with_env(
                        &self.closure,
                        &gt_header,
                        &mut pred_scope,
                        st,
                        env_header,
                    )
                    .map_err(CheckingError::Elaboration)?;
                    pred_scope.push_guard(checked.term().clone());
                    crate::elaboration::register_asserted_structs_from_guard(
                        &mut pred_scope,
                        Some(st),
                        checked.term(),
                        env_header,
                    )
                    .map_err(CheckingError::Elaboration)?;
                    header_reqs_with_depth.push((depth_now, checked.term().clone()));
                }
            }
        }

        // Haskell `Structure.hs:77-83` (`R13-G6-B28`): structure preamble parameters
        // must match the declared head parameter list in exact order.
        let head_params: Vec<String> = struct_decl.params.iter().map(|v| v.name_key()).collect();
        ensure_distinct_var_symbols_iter(&struct_decl.params, env_header)
            .map_err(CheckingError::Elaboration)?;
        let header_param_names: Vec<String> = (0..param_count)
            .map(|pos| {
                pred_scope
                    .name_at_debruijn(param_count - 1 - pos)
                    .unwrap_or_default()
                    .to_string()
            })
            .collect();
        for (hp, hp_var) in head_params.iter().zip(&struct_decl.params) {
            if hp == &subject_name {
                env_header.record_duplicate_binder_locations(
                    Some(hp_var.location()),
                    Some(struct_decl.subject.location()),
                );
                return Err(CheckingError::Elaboration(
                    ElaborationError::DuplicateParameter(format!(
                        "structure head parameter `{hp}` collides with subject `{subject_name}`"
                    )),
                ));
            }
            if !header_param_names.contains(hp) {
                return Err(CheckingError::Elaboration(
                    ElaborationError::UnboundVariable(hp.clone()),
                ));
            }
        }
        if head_params != header_param_names {
            return Err(CheckingError::Elaboration(
                ElaborationError::UnsupportedSyntax(format!(
                    "structure head parameters {head_params:?} must match preamble parameters {header_param_names:?} in exact order"
                )),
            ));
        }
        // Now lift `pred_scope` by placing `subject S` outermost (at de Bruijn index
        // `param_count`); parameter de Bruijn indices `0..param_count` remain unchanged
        // (`R13-G6-B29`).
        let final_depth = param_count + 1;
        let mut lifted_scope = ElaborationScope::new();
        lifted_scope.push_struct(subject_name.clone(), marker.0.clone());
        for (pos, name) in header_param_names.iter().enumerate() {
            let old_idx = param_count - 1 - pos;
            let ev = pred_scope.struct_evidence_entries_at_debruijn(old_idx);
            lifted_scope.push_with_struct_evidence(name.clone(), CoreType::Set, &ev);
        }
        let mut lifted_reqs = Vec::with_capacity(header_reqs_with_depth.len());
        for (depth_when_pushed, term) in header_reqs_with_depth {
            let shift = param_count - depth_when_pushed;
            let shifted = if shift == 0 {
                term
            } else {
                felix_core::shift_canonical(shift, 0, &term)
            };
            lifted_scope.push_guard(shifted.clone());
            lifted_reqs.push((final_depth, shifted));
        }
        pred_scope = lifted_scope;
        header_reqs_with_depth = lifted_reqs;

        // Haskell `Structure.hs:228-297` (`R14-G6-P2-9`): keep subject `S` unannotated
        // (no available fields) during parent elaboration, then expose inherited parent
        // fields, then expose each own field incrementally as its specification is checked.
        // Any mid-block failure is rolled back atomically by `with_declaration_transaction`.
        let mut prelim_fields: Vec<String> = Vec::new();
        let mut prelim_owners: std::collections::BTreeMap<String, (u32, String)> =
            std::collections::BTreeMap::new();
        self.structures.register_schema(StructureSchema {
            marker: marker.0.clone(),
            fields: Vec::new(),
            positional_fields: Vec::new(),
            field_owners: std::collections::BTreeMap::new(),
            parents: parents.clone(),
            param_count,
            pred_id: None,
            pred_def: None,
            requirements: Vec::new(),
            admissibility_count: 0,
            agg_exact: None,
            agg_projs: Vec::new(),
            reduct_projs: Vec::new(),
            ext_law_name: None,
        });

        let struct_body_res = (|| -> Result<(), CheckingError> {
            let mut admissibility_reqs: Vec<CanonicalTerm<GlobalId>> = Vec::new();
            let mut non_adm_reqs: Vec<CanonicalTerm<GlobalId>> = Vec::new();
            let push_unique = |vec: &mut Vec<CanonicalTerm<GlobalId>>,
                               t: CanonicalTerm<GlobalId>| {
                if t != CanonicalTerm::Truth && !vec.contains(&t) {
                    vec.push(t);
                }
            };

            // 0. Parameter header admissibility assumptions shifted to final `pred_scope` depth.
            let final_depth = pred_scope.len();
            for (depth_when_pushed, term) in header_reqs_with_depth {
                let shift = final_depth - depth_when_pushed;
                let shifted = if shift == 0 {
                    term
                } else {
                    felix_core::shift_canonical(shift, 0, &term)
                };
                push_unique(&mut admissibility_reqs, shifted);
            }

            // 1. Direct parent schemas: collect specialized parent arguments (with `S` having
            // zero available fields!) and flatten all inherited admissibility & non-admissibility
            // requirements into this schema (`Felix.Checking.Structure.Predicate`).
            let mut parent_entries: Vec<ParentSchemaEntry> = Vec::new();
            let subject_var = CanonicalTerm::Bound(param_count);
            for (parent_app, parent_label) in &struct_decl.parents {
                let parent_marker = &parent_app.phrase.marker.0;
                let Some(parent_schema) = self.structures.get(parent_marker).cloned() else {
                    return Err(CheckingError::UnknownReference(parent_marker.clone()));
                };
                let Some(parent_pred_id) = parent_schema.pred_id else {
                    return Err(CheckingError::RecordProof(format!(
                        "parent structure `{parent_marker}` has no predicate ID"
                    )));
                };
                let Some(parent_pred_def) = parent_schema.pred_def.clone() else {
                    return Err(CheckingError::RecordProof(format!(
                        "parent structure `{parent_marker}` has no defining equation"
                    )));
                };
                if parent_app.arguments.len() != parent_schema.param_count {
                    return Err(CheckingError::Elaboration(
                        ElaborationError::StructureSoundness(format!(
                            "parent structure `{parent_marker}` expects {} parameter(s), got {}",
                            parent_schema.param_count,
                            parent_app.arguments.len()
                        )),
                    ));
                }
                let gt_now = self.closure.global_typing();
                let mut p_args = Vec::with_capacity(parent_schema.param_count);
                for arg in &parent_app.arguments {
                    let mut tmp_scope = pred_scope.clone();
                    let a_checked = elaborate_term_as_set_checked_with_env(
                        &self.closure,
                        &gt_now,
                        &mut tmp_scope,
                        arg,
                        self.elab_env(),
                    )
                    .map_err(CheckingError::Elaboration)?;
                    p_args.push(a_checked.term().clone());
                }
                for (idx, req) in parent_schema.requirements.iter().enumerate() {
                    let spec_req = specialize_schema_term(req, &subject_var, &p_args);
                    crate::structure_soundness::check_canonical_structure_soundness(
                        &self.closure,
                        &pred_scope,
                        &spec_req,
                        self.elab_env(),
                    )
                    .map_err(CheckingError::Elaboration)?;
                    if idx < parent_schema.admissibility_count {
                        push_unique(&mut admissibility_reqs, spec_req);
                    } else {
                        push_unique(&mut non_adm_reqs, spec_req);
                    }
                }
                let mut parent_guard =
                    CanonicalTerm::app(CanonicalTerm::Global(parent_pred_id), subject_var.clone());
                for a in &p_args {
                    parent_guard = CanonicalTerm::app(parent_guard, a.clone());
                }
                pred_scope.push_guard(parent_guard);
                let opt_lbl = parent_label
                    .as_ref()
                    .filter(|l| !l.0.is_empty())
                    .map(|l| l.0.clone());
                parent_entries.push((
                    parent_pred_id,
                    parent_marker.clone(),
                    parent_pred_def,
                    p_args,
                    opt_lbl,
                ));
            }

            // Expose inherited parent fields before checking own field specifications.
            for fname in &positional_fields {
                if let Some(owner_pair) = field_owners.get(fname) {
                    if *owner_pair != (self.current_module, marker.0.clone()) {
                        prelim_fields.push(fname.clone());
                        prelim_owners.insert(fname.clone(), owner_pair.clone());
                    }
                }
            }
            self.structures.register_schema(StructureSchema {
                marker: marker.0.clone(),
                fields: prelim_fields.clone(),
                positional_fields: prelim_fields.clone(),
                field_owners: prelim_owners.clone(),
                parents: parents.clone(),
                param_count,
                pred_id: None,
                pred_def: None,
                requirements: Vec::new(),
                admissibility_count: 0,
                agg_exact: None,
                agg_projs: Vec::new(),
                reduct_projs: Vec::new(),
                ext_law_name: None,
            });

            // 2. Own field specifications (`FieldEnvelope.hs:68-69`, `Concrete.hs:275-292`,
            // `Structure.hs:257-297`, `R13-G6-B30`, `R14-G6-P2-9`): expose each own field
            // incrementally right before checking its own specification so forward references
            // to later own fields are rejected.
            let mut field_spec_terms: Vec<(String, Option<CanonicalTerm<GlobalId>>, String)> =
                Vec::new();
            for field in &struct_decl.fields {
                let fkey = field.symbol.0.clone();
                if let std::collections::btree_map::Entry::Vacant(e) = prelim_owners.entry(fkey) {
                    let owner_pair = field_owners
                        .get(e.key())
                        .cloned()
                        .unwrap_or_else(|| (self.current_module, marker.0.clone()));
                    prelim_fields.push(e.key().clone());
                    e.insert(owner_pair);
                    self.structures.register_schema(StructureSchema {
                        marker: marker.0.clone(),
                        fields: prelim_fields.clone(),
                        positional_fields: prelim_fields.clone(),
                        field_owners: prelim_owners.clone(),
                        parents: parents.clone(),
                        param_count,
                        pred_id: None,
                        pred_def: None,
                        requirements: Vec::new(),
                        admissibility_count: 0,
                        agg_exact: None,
                        agg_projs: Vec::new(),
                        reduct_projs: Vec::new(),
                        ext_law_name: None,
                    });
                }
                if let Some(owner_expr) = field.owner.as_ref() {
                    let matches_subject = matches!(
                        owner_expr,
                        felix_syntax::Expr::Var(vs) if vs.name_key() == subject_name
                    );
                    if !matches_subject {
                        return Err(CheckingError::Elaboration(
                            ElaborationError::UnsupportedSyntax(format!(
                                "structure field `{}` receiver must be the declared subject `{subject_name}`",
                                field.symbol.0
                            )),
                        ));
                    }
                } else if field.spec.is_some() {
                    return Err(CheckingError::Elaboration(
                        ElaborationError::UnsupportedSyntax(format!(
                            "specified structure field `{}` requires explicit receiver `[{subject_name}]`",
                            field.symbol.0
                        )),
                    ));
                }
                let elab_spec = match field.spec.as_ref() {
                    Some(spec_f) => {
                        let materialized = materialize_field_spec(field, spec_f);
                        Some(
                            elaborate_stmt_closing_free_vars_in_scope(
                                &self.closure,
                                &pred_scope,
                                &felix_syntax::Stmt::Formula(materialized),
                                self.elab_env(),
                            )
                            .map_err(CheckingError::Elaboration)?,
                        )
                    }
                    None => None,
                };
                if let Some(ref spec_t) = elab_spec {
                    pred_scope.push_guard(spec_t.clone());
                    push_unique(&mut non_adm_reqs, spec_t.clone());
                }
                if let Some(lbl) = &field.label {
                    if !lbl.0.is_empty() {
                        field_spec_terms.push((lbl.0.clone(), elab_spec, field.symbol.0.clone()));
                    }
                }
            }

            // All own and inherited fields are now in scope for structure axioms.
            self.structures.register_schema(StructureSchema {
                marker: marker.0.clone(),
                fields: fields.clone(),
                positional_fields: positional_fields.clone(),
                field_owners: field_owners.clone(),
                parents: parents.clone(),
                param_count,
                pred_id: None,
                pred_def: None,
                requirements: Vec::new(),
                admissibility_count: 0,
                agg_exact: None,
                agg_projs: Vec::new(),
                reduct_projs: Vec::new(),
                ext_law_name: None,
            });

            // 3. Own structure axioms
            let mut axiom_terms: Vec<(String, CanonicalTerm<GlobalId>)> = Vec::new();
            for (ax_marker, ax_stmt) in &struct_decl.axioms {
                let ax_t = elaborate_stmt_closing_free_vars_in_scope(
                    &self.closure,
                    &pred_scope,
                    ax_stmt,
                    self.elab_env(),
                )
                .map_err(CheckingError::Elaboration)?;
                pred_scope.push_guard(ax_t.clone());
                push_unique(&mut non_adm_reqs, ax_t.clone());
                if !ax_marker.0.is_empty() {
                    axiom_terms.push((ax_marker.0.clone(), ax_t));
                }
            }

            // Verify all recursion preconditions from header, parent args,
            // field specs, and structure axioms BEFORE publishing any globals.
            self.verify_pending_recursion_preconditions_closed()?;

            // Re-check all assembled user-visible requirements (header constraints,
            // specialized parent requirements, field specs, and structure axioms)
            // together in the completed `pred_scope` so later-tainted header guards
            // (e.g. `Let x ∈ A. Suppose A is a onesorted structure.`) and cross-guard
            // interactions can never slip into `pred_lam`.
            let all_user_reqs: Vec<CanonicalTerm<GlobalId>> = admissibility_reqs
                .iter()
                .chain(non_adm_reqs.iter())
                .cloned()
                .collect();
            if !all_user_reqs.is_empty() {
                let combined_reqs = CanonicalTerm::conjunction(all_user_reqs);
                crate::structure_soundness::check_canonical_structure_soundness(
                    &self.closure,
                    &pred_scope,
                    &combined_reqs,
                    self.elab_env(),
                )
                .map_err(CheckingError::Elaboration)?;
            }

            // Assemble canonical open structure predicate body:
            // `admissibility_reqs ∧ recordOpenShape(all_selectors, S) ∧ non_adm_reqs`
            let open_shape = record_open_shape(&all_sel_terms, subject_var.clone());
            let mut pred_components =
                Vec::with_capacity(admissibility_reqs.len() + 1 + non_adm_reqs.len());
            pred_components.extend(admissibility_reqs.iter().cloned());
            pred_components.push(open_shape.clone());
            pred_components.extend(non_adm_reqs.iter().cloned());
            let pred_body = CanonicalTerm::conjunction(pred_components);

            let mut pred_ty = CoreType::Prop;
            let mut pred_lam = pred_body;
            for _ in 0..=param_count {
                pred_ty = CoreType::arrow(CoreType::Set, pred_ty);
                pred_lam = CanonicalTerm::lam(CoreType::Set, pred_lam);
            }

            // Register structure predicate `M : Set -> ... -> Prop` transparently (`CheckedDefinitionEquation`).
            let gt_before = self.closure.global_typing();
            let pred_frozen = check_canonical_core(&gt_before, &pred_lam)
                .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
            let pred_id =
                self.register_global(marker.0.clone(), pred_ty.clone(), Some(pred_frozen))?;
            let gt_after = self.closure.global_typing();
            let pred_def = check_canonical_core(
                &gt_after,
                &CanonicalTerm::definition_equation_target(pred_id, &pred_ty, &pred_lam),
            )
            .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
            self.attach_pending_header_provenance(&pred_def);
            self.definition_facts
                .insert(pred_id, (marker.0.clone(), pred_def.clone()));
            self.insert_fact_alias(marker.0.clone(), pred_def.clone())?;
            self.publish_authority(
                marker.0.clone(),
                FactAuthority::kernel(
                    marker.0.clone(),
                    KernelConstructionDescriptor::CheckedDefinitionEquation,
                ),
            );

            // 4. Prove, replay in `felix-kernel`, and commit ALL extensional record schema laws:
            //    `{M}aggregateexact`, `{M}aggregateprojection_*`, `{M}reductmembership`,
            //    `{M}reductexact`, `{M}reductidentity`, `{M}reductprojection_*`,
            //    `{M}projectionextensionality`.
            let (agg_exact_f, agg_projs, reduct_projs, ext_name) =
                self.install_structure_record_laws(&marker.0, &fields, &field_owners, pred_id)?;

            let root = ProofContext::root(self.foundation.clone(), self.closure.global_typing());

            // 5. Kernel-replayed `{M}shape`: `∀S, p_1..p_k. M(S, p) → recordOpenShape(all_selectors, S)`
            let shape_p = prove_predicate_component(
                &root,
                param_count,
                pred_id,
                (felix_kernel::ImportIx(0), &pred_def),
                &open_shape,
            )
            .map_err(CheckingError::RecordProof)?;
            self.commit_replayed_kernel_fact(
                format!("{}shape", marker.0),
                std::slice::from_ref(&pred_def),
                &shape_p,
                KernelConstructionDescriptor::CheckedStructureLaw(7),
            )?;

            self.publish_inheritance_laws(
                marker,
                &root,
                param_count,
                pred_id,
                &pred_def,
                parent_entries,
            )?;

            // 6b. Kernel-replayed parameter admissibility laws: `∀S, p_1..p_k. M(S, p) → adm_i(p)`
            // (e.g. `left_module(M, R) → ring(R)`).
            for (a_idx, adm) in admissibility_reqs.iter().enumerate() {
                if let Ok(adm_p) = prove_predicate_component(
                    &root,
                    param_count,
                    pred_id,
                    (felix_kernel::ImportIx(0), &pred_def),
                    adm,
                ) {
                    let law_name = format!("{}admissibility_{a_idx}", marker.0);
                    let frozen = self.commit_replayed_kernel_fact(
                        law_name.clone(),
                        std::slice::from_ref(&pred_def),
                        &adm_p,
                        KernelConstructionDescriptor::CheckedStructureLaw(11),
                    )?;
                    let (pg, cg) = split_premise_and_conclusion_globals(frozen.term());
                    // Haskell `Structure/Generated.hs:192-207` (`R18-G6-P1-1`): parameter
                    // admissibility laws are NOT registered into `Notion` (only kept in
                    // `classifications` and `struct_admissibility_laws`).
                    self.push_classification(law_name.clone(), pg, cg, frozen.clone());
                    let (adm_head, _) = adm.application_spine();
                    if let CanonicalTerm::Global(p_gid) = adm_head {
                        if self.struct_ext_laws.contains_key(p_gid) {
                            self.struct_admissibility_laws
                                .entry(pred_id)
                                .or_default()
                                .push((self.current_module, law_name, *p_gid, frozen));
                        }
                    }
                }
            }

            // 7. Kernel-replayed field specification laws: `∀S, p_1..p_k. M(S, p) → spec(S, p)`
            for (lbl, opt_spec, field_sym) in field_spec_terms {
                let spec_p = match opt_spec {
                    Some(spec_t) => prove_predicate_component(
                        &root,
                        param_count,
                        pred_id,
                        (felix_kernel::ImportIx(0), &pred_def),
                        &spec_t,
                    )
                    .map_err(CheckingError::RecordProof)?,
                    None => {
                        // Pure field without explicit specification: derive `∀S, p. M(S, p) → proj(S) = proj(S)`
                        let field_id = field_res_list
                            .iter()
                            .find(|r| r.key.name == field_sym)
                            .map(|r| r.projection_id);
                        crate::kernel_helpers::introduce_set_foralls(
                            &root,
                            1 + param_count,
                            |ctx| {
                                let vars = crate::kernel_helpers::variables(1 + param_count);
                                let mut app = CanonicalTerm::Global(pred_id);
                                for v in vars {
                                    app = CanonicalTerm::app(app, v);
                                }
                                crate::kernel_helpers::assume(ctx, &app, |c1| {
                                    let t = match field_id {
                                        Some(fid) => CanonicalTerm::app(
                                            CanonicalTerm::Global(fid),
                                            CanonicalTerm::Bound(param_count),
                                        ),
                                        None => CanonicalTerm::Bound(param_count),
                                    };
                                    crate::kernel_helpers::reflexive(c1, &t)
                                })
                            },
                        )
                        .map_err(CheckingError::RecordProof)?
                    }
                };
                let frozen = self.commit_replayed_kernel_fact(
                    lbl.clone(),
                    std::slice::from_ref(&pred_def),
                    &spec_p,
                    KernelConstructionDescriptor::CheckedStructureLaw(3),
                )?;
                let (pg, cg) = split_premise_and_conclusion_globals(frozen.term());
                // Haskell `Structure/Generated.hs:192-207` (`R18-G6-P1-1`): field specifications
                // are NOT auto-registered into `Notion` (explicit `\begin{classification}` blocks
                // supply notion views when desired).
                self.push_classification(lbl.clone(), pg, cg, frozen.clone());
                if let Some(proj_id) = field_res_list
                    .iter()
                    .find(|r| r.key.name == field_sym)
                    .map(|r| r.projection_id)
                {
                    self.struct_field_spec_laws
                        .entry((pred_id, proj_id))
                        .or_default()
                        .push((self.current_module, lbl, frozen));
                }
            }

            // 8. Kernel-replayed structure axioms: `∀S, p_1..p_k. M(S, p) → ax(S, p)`
            let struct_field_gids: Vec<GlobalId> =
                field_res_list.iter().map(|r| r.projection_id).collect();
            for (ax_marker, ax_t) in axiom_terms {
                let ax_p = prove_predicate_component(
                    &root,
                    param_count,
                    pred_id,
                    (felix_kernel::ImportIx(0), &pred_def),
                    &ax_t,
                )
                .map_err(CheckingError::RecordProof)?;
                let frozen = self.commit_replayed_kernel_fact(
                    ax_marker.clone(),
                    std::slice::from_ref(&pred_def),
                    &ax_p,
                    KernelConstructionDescriptor::CheckedStructureLaw(2),
                )?;
                // If this axiom asserts an atomic property of a field projection or
                // subject-derived operator `P(op_gid(S, ...), ...)` (e.g.
                // `pseudogroup_model`: `topological_space(model[G])`,
                // `quasiorder_tran`: `transitive(≤[X])`,
                // `topological_ring_additive_group`: `topological_group(AdditiveTopologicalGroup(R))`),
                // or a 0-quantifier membership axiom `elem ∈ field_op(S)` (e.g.
                // `carrier[X] ∈ opens[X]`, `∅ ∈ opens[X]`), index it under `(pred_id, op_gid)`.
                let (ax_head, ax_args) = ax_t.application_spine();
                if matches!(ax_head, CanonicalTerm::Global(_)) {
                    for arg in ax_args {
                        let (ah, aargs) = arg.application_spine();
                        if let CanonicalTerm::Global(op_gid) = ah {
                            let mentions_subj = aargs.iter().any(|a| **a == subject_var);
                            if mentions_subj
                                && (struct_field_gids.contains(op_gid)
                                    || self.struct_globals.contains_key(op_gid)
                                    || self.definition_facts.contains_key(op_gid))
                            {
                                let cur_mod = self.current_module;
                                let entry = self
                                    .struct_field_spec_laws
                                    .entry((pred_id, *op_gid))
                                    .or_default();
                                if !entry
                                    .iter()
                                    .any(|(o, n, _)| *o == cur_mod && n == &ax_marker)
                                {
                                    entry.push((cur_mod, ax_marker.clone(), frozen.clone()));
                                }
                            }
                        }
                    }
                } else if *ax_head == CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member)
                    && ax_args.len() == 2
                {
                    let (rh, rargs) = ax_args[1].application_spine();
                    if let CanonicalTerm::Global(op_gid) = rh {
                        if rargs.iter().any(|a| **a == subject_var)
                            && struct_field_gids.contains(op_gid)
                        {
                            let cur_mod = self.current_module;
                            let entry = self
                                .struct_field_spec_laws
                                .entry((pred_id, *op_gid))
                                .or_default();
                            if !entry
                                .iter()
                                .any(|(o, n, _)| *o == cur_mod && n == &ax_marker)
                            {
                                entry.push((cur_mod, ax_marker.clone(), frozen.clone()));
                            }
                        }
                    }
                }
            }

            // Store completed schema in registry for downstream child structures,
            // aggregates, reducts, instances, and constructions.
            let admissibility_count = admissibility_reqs.len();
            let mut all_reqs = admissibility_reqs;
            all_reqs.extend(non_adm_reqs);
            self.structures.register_schema(StructureSchema {
                marker: marker.0.clone(),
                fields,
                positional_fields,
                field_owners,
                parents,
                param_count,
                pred_id: Some(pred_id),
                pred_def: Some(pred_def),
                requirements: all_reqs,
                admissibility_count,
                agg_exact: Some(agg_exact_f),
                agg_projs,
                reduct_projs,
                ext_law_name: Some(ext_name),
            });
            Ok(())
        })();
        struct_body_res
    }
}
