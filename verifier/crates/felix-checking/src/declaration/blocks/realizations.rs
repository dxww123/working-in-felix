//! Transactional construction and instance checking against the declared schema.
use super::*;

impl ModuleDriver {
    #[inline(never)]
    pub(super) fn check_construction_block(
        &mut self,
        location: &felix_syntax::Location,
        marker: &felix_syntax::Marker,
        construction: &felix_syntax::abstract_ast::ConstructionDecl,
    ) -> Result<(), CheckingError> {
        let pre_realization_snapshot = if self.discard_on_error {
            None
        } else {
            Some(self.clone_driver_boxed())
        };
        match self.check_construction_block_inner(location, marker, construction) {
            Ok(()) => {
                if let Some(pr) = self.pending_realization.as_mut() {
                    pr.pre_realization_snapshot = pre_realization_snapshot;
                }
                Ok(())
            }
            Err(err) => {
                if let Some(snap) = pre_realization_snapshot {
                    restore_driver_snapshot(self, snap);
                } else {
                    self.module_failed = true;
                }
                self.pending_relational_obligations.borrow_mut().clear();
                self.pending_recursion_preconditions.borrow_mut().clear();
                Err(err)
            }
        }
    }

    #[inline(never)]
    fn check_construction_block_inner(
        &mut self,
        location: &felix_syntax::Location,
        marker: &felix_syntax::Marker,
        construction: &felix_syntax::abstract_ast::ConstructionDecl,
    ) -> Result<(), CheckingError> {
        let struct_marker = construction.struct_app.phrase.marker.0.clone();
        // Haskell `Instance.hs:193-195, 553-564` (`R12-G6-4`):
        // constructions must declare >= 1 parameter and define an aggregate or reconstruction.
        if construction.head.vars.is_empty() {
            return Err(CheckingError::Elaboration(
                ElaborationError::UnsupportedSyntax(
                    "use an instance for a structure declaration without parameters".into(),
                ),
            ));
        }
        if crate::set_construction::fixed_semantic_mixfix_pattern(&construction.head.symbol.pattern)
            .is_some()
        {
            return Err(CheckingError::Elaboration(
                ElaborationError::UnsupportedSyntax(format!(
                    "cannot redefine fixed semantic vocabulary `{}`",
                    construction.head.symbol.marker.0
                )),
            ));
        }
        if !matches!(
            &construction.body,
            felix_syntax::Expr::StructAggregate(..) | felix_syntax::Expr::StructReconstruction(..)
        ) {
            return Err(CheckingError::Elaboration(
                ElaborationError::UnsupportedSyntax(
                    "construction body must be a structure aggregate or reconstruction".into(),
                ),
            ));
        }
        let head_params: Vec<String> = construction
            .head
            .vars
            .iter()
            .map(|v| v.name_key())
            .collect();
        ensure_distinct_var_symbols_iter(&construction.head.vars, self.elab_env())
            .map_err(CheckingError::Elaboration)?;
        let mut scope = ElaborationScope::new();
        for v in &construction.head.vars {
            scope.push_located(v.name_key(), CoreType::Set, Some(v.location().clone()));
        }
        let gt_before = self.closure.global_typing();
        let header_env = self.elab_env();
        validate_header_assumptions_with_mode(
            &self.closure,
            &gt_before,
            &mut scope,
            &construction.assumptions,
            HeaderAssumptionMode::Claim,
            header_env,
        )
        .map_err(CheckingError::Elaboration)?;
        // Haskell `Instance.hs:228-231` (`whenStrictTarget True`, `R13-G6-B26`):
        // construction body schema annotation & parameters must agree with target schema.
        let strict_body_app = match &construction.body {
            felix_syntax::Expr::StructAggregate(_, Some(app), _)
            | felix_syntax::Expr::StructReconstruction(_, app, _, _) => Some(app),
            _ => None,
        };
        if let Some(body_app) = strict_body_app {
            self.verify_strict_struct_app_match(
                &gt_before,
                &mut scope,
                &construction.struct_app,
                body_app,
            )?;
        }
        // Snapshot header guards & recursive call count for `recursive_preconditions` (`R12-G4-1`).
        let raw_header_guards = scope.current_guards_shifted();
        let rec_before_body = self.pending_recursion_preconditions.borrow().len();
        let mut env = self.elab_env();
        env.expected_struct_schema = Some(&struct_marker);
        let rhs = elaborate_expr_checked_with_env(
            &self.closure,
            &gt_before,
            &mut scope,
            &construction.body,
            env,
        )
        .map_err(CheckingError::Elaboration)?;
        let body_had_rec = self
            .pending_recursion_preconditions
            .borrow()
            .iter()
            .skip(rec_before_body)
            .any(|p| !p.is_formation_contract);
        self.verify_pending_recursion_preconditions_closed()?;
        let arity = construction.head.vars.len();
        let mut fn_ty = rhs.core_type().clone();
        let mut lam_body = rhs.term().clone();
        for _ in 0..arity {
            fn_ty = CoreType::arrow(CoreType::Set, fn_ty);
            lam_body = CanonicalTerm::lam(CoreType::Set, lam_body);
        }
        let def_frozen = check_canonical_core(&gt_before, &lam_body)
            .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
        let sym_name = construction.head.symbol.marker.0.clone();
        let id = self.register_global(sym_name, fn_ty.clone(), Some(def_frozen.clone()))?;
        if body_had_rec && !raw_header_guards.is_empty() {
            self.recursive_preconditions.insert(
                id,
                RecursivePrecondition {
                    arity,
                    requirements: raw_header_guards,
                },
            );
        }
        self.struct_globals.insert(id, struct_marker.clone());
        let gt_after = self.closure.global_typing();
        let eq_term = CanonicalTerm::definition_equation_target(id, &fn_ty, &lam_body);
        let eq_frozen = check_canonical_core(&gt_after, &eq_term)
            .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
        self.attach_pending_header_provenance(&eq_frozen);
        let eq_name = if marker.0.is_empty() {
            self.anonymous_global_name("construction", id)
        } else {
            format!("{}_def", marker.0)
        };
        self.active_construction_eq = Some((eq_name, eq_frozen.clone()));

        // Check if `rhs` is an exact aggregate for `struct_marker` (so `recordOpenShape`
        // will be discharged in the kernel from `{M}aggregateexact`) or a reduct.
        let schema_sels = self.structures.schema_selectors(&struct_marker);
        let was_aggregate = match (&schema_sels, recognize_record_aggregate(rhs.term())) {
            (Some(sels), Some(entries)) => {
                entries.len() == sels.len()
                    && entries
                        .iter()
                        .zip(sels.iter())
                        .all(|((s, _), exp)| s == exp)
            }
            _ => false,
        };
        let was_reduct_base = match &construction.body {
            felix_syntax::Expr::StructReduct(_, _, base_e) => {
                let mut tmp_sc = scope.clone();
                let mut red_env = self.elab_env();
                red_env.error_location = None;
                red_env.prior_binder_location = None;
                red_env.expected_struct_schema = Some(&struct_marker);
                elaborate_expr_checked_with_env(
                    &self.closure,
                    &gt_after,
                    &mut tmp_sc,
                    base_e,
                    red_env,
                )
                .ok()
                .map(|c| c.term().clone())
            }
            _ => None,
        };

        let head_expr = felix_syntax::Expr::Op(
            location.clone(),
            construction.head.symbol.clone(),
            construction
                .head
                .vars
                .iter()
                .cloned()
                .map(felix_syntax::Expr::Var)
                .collect(),
        );
        let public_stmt = felix_syntax::Stmt::Struct(
            Box::new(felix_syntax::Term::Expr(head_expr)),
            felix_syntax::StructNounPhrase {
                left_modifiers: Vec::new(),
                core: construction.struct_app.clone(),
                right_modifiers: Vec::new(),
                residual: None,
            },
        );
        let (public_frozen, public_meta) = elaborate_claim_envelope_with_meta(
            &self.closure,
            &gt_after,
            &[],
            &construction.assumptions,
            &public_stmt,
            self.elab_env(),
        )
        .map_err(CheckingError::Elaboration)?;
        // Haskell `Instance.hs:215-217` (`R13-G6-B27`): the symbolic head must list every
        // set parameter once, in exact header order; implicit parameters are not supported.
        if public_meta.vars != head_params {
            return Err(CheckingError::Elaboration(
                ElaborationError::UnsupportedSyntax(format!(
                    "the construction head parameters {head_params:?} must match header parameter order {:?}",
                    public_meta.vars
                )),
            ));
        }

        let body_goal_stmt = felix_syntax::Stmt::Struct(
            Box::new(felix_syntax::Term::Expr(construction.body.clone())),
            felix_syntax::StructNounPhrase {
                left_modifiers: Vec::new(),
                core: construction.struct_app.clone(),
                right_modifiers: Vec::new(),
                residual: None,
            },
        );
        let mut body_env = self.elab_env();
        body_env.expected_struct_schema = Some(&struct_marker);
        let (mut goal_frozen, goal_meta) = elaborate_claim_envelope_with_meta(
            &self.closure,
            &gt_after,
            &public_meta.vars,
            &construction.assumptions,
            &body_goal_stmt,
            body_env,
        )
        .map_err(CheckingError::Elaboration)?;
        self.verify_pending_recursion_preconditions_closed()?;
        self.attach_pending_header_provenance(&eq_frozen);
        if let Some(pred_info) = self.closure.lookup_name(&struct_marker) {
            let unfolded = self.unfold_realization_goal(
                goal_frozen.term(),
                pred_info.id,
                was_aggregate,
                schema_sels.as_deref(),
            );
            goal_frozen = check_canonical_core(&gt_after, &unfolded)
                .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
        }
        let agg_struct_marker = match &construction.body {
            felix_syntax::Expr::StructAggregate(_, Some(app), _) => {
                Some(app.phrase.marker.0.clone())
            }
            _ if was_aggregate => Some(struct_marker.clone()),
            _ => None,
        };
        // During source-proof elaboration, the new name expands transparently to its body
        // (matching Haskell `Felix.Checking.Instance`).
        self.insert_inline_abbreviation(id, def_frozen);
        let head_vars: Vec<String> = construction
            .head
            .vars
            .iter()
            .map(|v| v.name_key())
            .collect();
        self.pending_realization = Some(PendingRealization {
            marker: marker.0.clone(),
            head_id: id,
            arity,
            head_vars,
            public_vars: public_meta.vars.clone(),
            header_guard_count: public_meta.header_guard_count,
            struct_marker,
            agg_struct_marker,
            head_def: eq_frozen,
            body_term: rhs.term().clone(),
            public_goal: public_frozen,
            was_aggregate,
            was_reduct_base,
            pre_realization_snapshot: None,
        });
        self.pending_claim = Some((
            ClaimKind::Proposition,
            format!("{}_struct", marker.0),
            goal_frozen,
            goal_meta,
        ));
        Ok(())
    }

    #[inline(never)]
    pub(super) fn check_instance_block(
        &mut self,
        location: &felix_syntax::Location,
        marker: &felix_syntax::Marker,
        instance: &felix_syntax::abstract_ast::InstanceDecl,
    ) -> Result<(), CheckingError> {
        let pre_realization_snapshot = if self.discard_on_error {
            None
        } else {
            Some(self.clone_driver_boxed())
        };
        match self.check_instance_block_inner(location, marker, instance) {
            Ok(()) => {
                if let Some(pr) = self.pending_realization.as_mut() {
                    pr.pre_realization_snapshot = pre_realization_snapshot;
                }
                Ok(())
            }
            Err(err) => {
                if let Some(snap) = pre_realization_snapshot {
                    restore_driver_snapshot(self, snap);
                } else {
                    self.module_failed = true;
                }
                self.pending_relational_obligations.borrow_mut().clear();
                self.pending_recursion_preconditions.borrow_mut().clear();
                Err(err)
            }
        }
    }

    #[inline(never)]
    fn check_instance_block_inner(
        &mut self,
        location: &felix_syntax::Location,
        marker: &felix_syntax::Marker,
        instance: &felix_syntax::abstract_ast::InstanceDecl,
    ) -> Result<(), CheckingError> {
        let struct_marker = instance.struct_app.phrase.marker.0.clone();
        let inst_pat = felix_syntax::Pattern::from_holey(vec![Some(instance.token.clone())]);
        if crate::set_construction::fixed_semantic_mixfix_pattern(&inst_pat).is_some() {
            return Err(CheckingError::Elaboration(
                ElaborationError::UnsupportedSyntax(format!(
                    "cannot redefine fixed semantic vocabulary `{}`",
                    instance.token.to_display_text()
                )),
            ));
        }
        if !matches!(
            &instance.body,
            felix_syntax::Expr::StructAggregate(..) | felix_syntax::Expr::StructReconstruction(..)
        ) {
            return Err(CheckingError::Elaboration(
                ElaborationError::UnsupportedSyntax(
                    "instance body must be a structure aggregate or reconstruction".into(),
                ),
            ));
        }
        let mut env = self.elab_env();
        env.expected_struct_schema = Some(&struct_marker);
        let mut scope = ElaborationScope::new();
        let gt_before = self.closure.global_typing();
        // Haskell `Instance.hs:228-231, 274-276` (`whenStrictTarget False`, `R13-G6-B26`):
        // an instance reconstruction's schema annotation & parameters must match the target schema.
        if let felix_syntax::Expr::StructReconstruction(_, body_app, _, _) = &instance.body {
            self.verify_strict_struct_app_match(
                &gt_before,
                &mut scope,
                &instance.struct_app,
                body_app,
            )?;
        }
        let rhs = elaborate_expr_checked_with_env(
            &self.closure,
            &gt_before,
            &mut scope,
            &instance.body,
            env,
        )
        .map_err(CheckingError::Elaboration)?;
        self.verify_pending_recursion_preconditions_closed()?;
        let def_frozen = rhs.close().ok_or(CheckingError::NotClosed)?;
        let id = self.register_global(
            instance.token.to_display_text(),
            CoreType::Set,
            Some(def_frozen.clone()),
        )?;
        self.struct_globals.insert(id, struct_marker.clone());
        let gt_after = self.closure.global_typing();
        let eq_term =
            CanonicalTerm::definition_equation_target(id, &CoreType::Set, def_frozen.term());
        let eq_frozen = check_canonical_core(&gt_after, &eq_term)
            .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
        self.attach_pending_header_provenance(&eq_frozen);
        let eq_name = if marker.0.is_empty() {
            self.anonymous_global_name("instance", id)
        } else {
            format!("{}_def", marker.0)
        };
        self.active_construction_eq = Some((eq_name, eq_frozen.clone()));

        let schema_sels = self.structures.schema_selectors(&struct_marker);
        let was_aggregate = match (&schema_sels, recognize_record_aggregate(def_frozen.term())) {
            (Some(sels), Some(entries)) => {
                entries.len() == sels.len()
                    && entries
                        .iter()
                        .zip(sels.iter())
                        .all(|((s, _), exp)| s == exp)
            }
            _ => false,
        };
        let was_reduct_base = match &instance.body {
            felix_syntax::Expr::StructReduct(_, _, base_e) => {
                let mut tmp_sc = ElaborationScope::new();
                let mut red_env = self.elab_env();
                red_env.error_location = None;
                red_env.prior_binder_location = None;
                red_env.expected_struct_schema = Some(&struct_marker);
                elaborate_expr_checked_with_env(
                    &self.closure,
                    &gt_after,
                    &mut tmp_sc,
                    base_e,
                    red_env,
                )
                .ok()
                .map(|c| c.term().clone())
            }
            _ => None,
        };

        let head_expr = felix_syntax::Expr::TypedConstant(
            location.clone(),
            instance.token.clone(),
            felix_syntax::ConcreteType::Set,
        );
        let public_stmt = felix_syntax::Stmt::Struct(
            Box::new(felix_syntax::Term::Expr(head_expr)),
            felix_syntax::StructNounPhrase {
                left_modifiers: Vec::new(),
                core: instance.struct_app.clone(),
                right_modifiers: Vec::new(),
                residual: None,
            },
        );
        let public_frozen =
            elaborate_claim_envelope(&self.closure, &gt_after, &[], &public_stmt, self.elab_env())
                .map_err(CheckingError::Elaboration)?;

        let body_goal_stmt = felix_syntax::Stmt::Struct(
            Box::new(felix_syntax::Term::Expr(instance.body.clone())),
            felix_syntax::StructNounPhrase {
                left_modifiers: Vec::new(),
                core: instance.struct_app.clone(),
                right_modifiers: Vec::new(),
                residual: None,
            },
        );
        let mut body_env = self.elab_env();
        body_env.expected_struct_schema = Some(&struct_marker);
        let (mut goal_frozen, goal_meta) = elaborate_claim_envelope_with_meta(
            &self.closure,
            &gt_after,
            &[],
            &[],
            &body_goal_stmt,
            body_env,
        )
        .map_err(CheckingError::Elaboration)?;
        self.verify_pending_recursion_preconditions_closed()?;
        self.attach_pending_header_provenance(&eq_frozen);
        if let Some(pred_info) = self.closure.lookup_name(&struct_marker) {
            let unfolded = self.unfold_realization_goal(
                goal_frozen.term(),
                pred_info.id,
                was_aggregate,
                schema_sels.as_deref(),
            );
            goal_frozen = check_canonical_core(&gt_after, &unfolded)
                .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
        }
        let agg_struct_marker = match &instance.body {
            felix_syntax::Expr::StructAggregate(_, Some(app), _) => {
                Some(app.phrase.marker.0.clone())
            }
            _ if was_aggregate => Some(struct_marker.clone()),
            _ => None,
        };
        self.insert_inline_abbreviation(id, def_frozen.clone());
        self.pending_realization = Some(PendingRealization {
            marker: marker.0.clone(),
            head_id: id,
            arity: 0,
            head_vars: Vec::new(),
            public_vars: Vec::new(),
            header_guard_count: 0,
            struct_marker,
            agg_struct_marker,
            head_def: eq_frozen,
            body_term: def_frozen.term().clone(),
            public_goal: public_frozen,
            was_aggregate,
            was_reduct_base,
            pre_realization_snapshot: None,
        });
        self.pending_claim = Some((
            ClaimKind::Proposition,
            format!("{}_instance", marker.0),
            goal_frozen,
            goal_meta,
        ));
        Ok(())
    }

    /// Verify `body_app` agrees with `target_app` on schema marker and elaborated
    /// parameters (`Instance.hs:228-231, 274-276`, `R13-G6-B26`).
    fn verify_strict_struct_app_match(
        &self,
        gt: &felix_core::GlobalTyping<GlobalId>,
        scope: &mut ElaborationScope,
        target_app: &felix_syntax::abstract_ast::StructApplication<felix_syntax::Term>,
        body_app: &felix_syntax::abstract_ast::StructApplication<felix_syntax::Expr>,
    ) -> Result<(), CheckingError> {
        if body_app.phrase.marker != target_app.phrase.marker
            || body_app.arguments.len() != target_app.arguments.len()
        {
            return Err(CheckingError::Elaboration(
                ElaborationError::UnsupportedSyntax(format!(
                    "body structure annotation `{}` must match declared target schema `{}` and its parameters",
                    body_app.phrase.marker.0, target_app.phrase.marker.0
                )),
            ));
        }
        let plain_env = self.elab_env();
        let rec_len = self.pending_recursion_preconditions.borrow().len();
        let rel_len = self.pending_relational_obligations.borrow().len();
        let cmp_res = (|| -> Result<bool, CheckingError> {
            for (t_arg, b_arg) in target_app.arguments.iter().zip(body_app.arguments.iter()) {
                let tc = crate::elaboration::elaborate_term_as_set_checked_with_env(
                    &self.closure,
                    gt,
                    scope,
                    t_arg,
                    plain_env,
                )
                .map_err(CheckingError::Elaboration)?;
                let bc =
                    elaborate_expr_checked_with_env(&self.closure, gt, scope, b_arg, plain_env)
                        .map_err(CheckingError::Elaboration)?;
                if tc.term() != bc.term() {
                    return Ok(false);
                }
            }
            Ok(true)
        })();
        self.pending_recursion_preconditions
            .borrow_mut()
            .truncate(rec_len);
        self.pending_relational_obligations
            .borrow_mut()
            .truncate(rel_len);
        if !cmp_res? {
            return Err(CheckingError::Elaboration(
                ElaborationError::UnsupportedSyntax(format!(
                    "body structure annotation parameters for `{}` disagree with declared target schema parameters",
                    body_app.phrase.marker.0
                )),
            ));
        }
        Ok(())
    }
}
