//! Take witnesses and introduce fixed binders within a local proof scope.

use super::*;

impl ModuleDriver {
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_take_var_step(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        scope: &mut ElaborationScope,
        goal: &ScopedCheckedCore<GlobalId>,
        loc: &felix_syntax::Location,
        vars: &[felix_syntax::VarSymbol],
        bound: &felix_syntax::Bound,
        stmt: &felix_syntax::Stmt,
        just: &Justification,
        rest: &Proof,
        auto_imports: &mut ProofImports,
    ) -> Result<BuiltProof<GlobalId>, CheckingError> {
        let env = self.elab_env();
        let ex_stmt = felix_syntax::Stmt::SymbolicQuantified {
            location: loc.clone(),
            quantifier: felix_syntax::Quantifier::Existentially,
            vars: vars.to_vec(),
            bound: bound.clone(),
            such_that: None,
            body: Box::new(stmt.clone()),
        };
        let (ex_prop, ex_abbrs) = crate::elaboration::elaborate_stmt_checked_with_abbrs(
            &self.closure,
            ctx.global_typing(),
            scope,
            &ex_stmt,
            env,
        )
        .map_err(CheckingError::Elaboration)?;
        self.verify_pending_recursion_preconditions_in_ctx(ctx)?;
        let prev_step_abbrs = self.current_step_expanded_abbrs.replace(ex_abbrs.clone());
        let ex_proof_res = self.discharge_step(marker, ctx, &ex_prop, just, auto_imports);
        self.current_step_expanded_abbrs = prev_step_abbrs;
        let ex_proof = ex_proof_res?;
        let var_entries: Vec<(String, Option<&felix_syntax::Location>)> = vars
            .iter()
            .map(|v| (v.name_key(), Some(v.location())))
            .collect();
        self.check_take_existential(
            marker,
            ctx,
            scope,
            goal,
            &var_entries,
            ex_proof,
            &ex_abbrs,
            rest,
            auto_imports,
        )
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_take_typed_step(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        scope: &mut ElaborationScope,
        goal: &ScopedCheckedCore<GlobalId>,
        loc: &felix_syntax::Location,
        vars: &[felix_syntax::VarSymbol],
        concrete_ty: &felix_syntax::ConcreteType,
        stmt: &felix_syntax::Stmt,
        just: &Justification,
        rest: &Proof,
        auto_imports: &mut ProofImports,
    ) -> Result<BuiltProof<GlobalId>, CheckingError> {
        let env = self.elab_env();
        let (ex_prop, ex_abbrs) = match stmt {
            felix_syntax::Stmt::Formula(f) => {
                let ex_stmt = felix_syntax::Stmt::Formula(felix_syntax::Formula::TypedQuantified(
                    loc.clone(),
                    felix_syntax::Quantifier::Existentially,
                    vars.to_vec(),
                    concrete_ty.clone(),
                    Box::new(f.clone()),
                ));
                let pair = crate::elaboration::elaborate_stmt_checked_with_abbrs(
                    &self.closure,
                    ctx.global_typing(),
                    scope,
                    &ex_stmt,
                    env,
                )
                .map_err(CheckingError::Elaboration)?;
                self.verify_pending_recursion_preconditions_in_ctx(ctx)?;
                pair
            }
            other_stmt => {
                let binder_ty = concrete_ty.to_core_type();
                ensure_distinct_var_symbols_iter(vars, env).map_err(CheckingError::Elaboration)?;
                for v in vars {
                    scope
                        .ensure_fresh_binder_located(&v.name_key(), Some(v.location()), env)
                        .map_err(CheckingError::Elaboration)?;
                }
                let mut inner_ctx = ctx.clone();
                for v in vars {
                    inner_ctx = inner_ctx.extend_binder(binder_ty.clone());
                    scope.push_located(v.name_key(), binder_ty.clone(), Some(v.location().clone()));
                }
                let body_res = crate::elaboration::elaborate_stmt_checked_with_abbrs(
                    &self.closure,
                    inner_ctx.global_typing(),
                    scope,
                    other_stmt,
                    env,
                );
                for _ in vars {
                    scope.pop();
                }
                let (body_sc, body_abbrs) = body_res.map_err(CheckingError::Elaboration)?;
                self.verify_pending_recursion_preconditions_in_ctx(&inner_ctx)?;
                let mut ex_term = body_sc.term().clone();
                for _ in vars {
                    ex_term = CanonicalTerm::exists(binder_ty.clone(), ex_term);
                }
                let prop = ctx
                    .scoped_term(&ex_term)
                    .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
                (prop, body_abbrs)
            }
        };
        let prev_step_abbrs = self.current_step_expanded_abbrs.replace(ex_abbrs.clone());
        let ex_proof_res = self.discharge_step(marker, ctx, &ex_prop, just, auto_imports);
        self.current_step_expanded_abbrs = prev_step_abbrs;
        let ex_proof = ex_proof_res?;
        let var_entries: Vec<(String, Option<&felix_syntax::Location>)> = vars
            .iter()
            .map(|v| (v.name_key(), Some(v.location())))
            .collect();
        self.check_take_existential(
            marker,
            ctx,
            scope,
            goal,
            &var_entries,
            ex_proof,
            &ex_abbrs,
            rest,
            auto_imports,
        )
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_take_noun_step(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        scope: &mut ElaborationScope,
        goal: &ScopedCheckedCore<GlobalId>,
        loc: &felix_syntax::Location,
        np: &felix_syntax::NounPhrase,
        just: &Justification,
        rest: &Proof,
        auto_imports: &mut ProofImports,
    ) -> Result<BuiltProof<GlobalId>, CheckingError> {
        let env = self.elab_env();
        let ex_stmt = felix_syntax::Stmt::Exists(loc.clone(), Box::new(np.clone()));
        let (ex_prop, ex_abbrs) = crate::elaboration::elaborate_stmt_checked_with_abbrs(
            &self.closure,
            ctx.global_typing(),
            scope,
            &ex_stmt,
            env,
        )
        .map_err(CheckingError::Elaboration)?;
        self.verify_pending_recursion_preconditions_in_ctx(ctx)?;
        let prev_step_abbrs = self.current_step_expanded_abbrs.replace(ex_abbrs.clone());
        let ex_proof_res = self.discharge_step(marker, ctx, &ex_prop, just, auto_imports);
        self.current_step_expanded_abbrs = prev_step_abbrs;
        let ex_proof = ex_proof_res?;
        let var_entries: Vec<(String, Option<&felix_syntax::Location>)> = if np.names.is_empty() {
            vec![("_take".to_string(), None)]
        } else {
            np.names
                .iter()
                .map(|v| (v.name_key(), Some(v.location())))
                .collect()
        };
        self.check_take_existential(
            marker,
            ctx,
            scope,
            goal,
            &var_entries,
            ex_proof,
            &ex_abbrs,
            rest,
            auto_imports,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_take_existential(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        scope: &mut ElaborationScope,
        goal: &ScopedCheckedCore<GlobalId>,
        var_names: &[(String, Option<&felix_syntax::Location>)],
        ex_proof: BuiltProof<GlobalId>,
        ex_abbrs: &[GlobalId],
        rest: &Proof,
        auto_imports: &mut ProofImports,
    ) -> Result<BuiltProof<GlobalId>, CheckingError> {
        let Some(((first, first_loc), tail)) = var_names.split_first() else {
            let st = ex_proof.statement().clone();
            let ext = ctx.extend_hypothesis(st.clone());
            let saved_abbr_len = self.expanded_abbr_hyp_positions.len();
            if !ex_abbrs.is_empty() {
                self.expanded_abbr_hyp_positions
                    .push((ctx.hypotheses().len(), ex_abbrs.to_vec()));
            }
            let rp_res = (|| {
                let guard = self.enter_asserted_hypothesis_scope(scope, None, st.term())?;
                self.check_proof_step(marker, &ext, guard.scope, goal, rest, auto_imports)
            })();
            self.expanded_abbr_hyp_positions.truncate(saved_abbr_len);
            let rp = rp_res?;
            let imp = implication_introduction_proof(st, rp)
                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
            return implication_elimination_proof(imp, ex_proof)
                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")));
        };
        let Some((binder_ty, body)) = felix_core::open_scoped_exists(ex_proof.statement()) else {
            let st = ex_proof.statement().clone();
            let ext = ctx.extend_hypothesis(st.clone());
            let saved_abbr_len = self.expanded_abbr_hyp_positions.len();
            if !ex_abbrs.is_empty() {
                self.expanded_abbr_hyp_positions
                    .push((ctx.hypotheses().len(), ex_abbrs.to_vec()));
            }
            let rp_res = (|| {
                let guard = self.enter_asserted_hypothesis_scope(scope, None, st.term())?;
                self.check_proof_step(marker, &ext, guard.scope, goal, rest, auto_imports)
            })();
            self.expanded_abbr_hyp_positions.truncate(saved_abbr_len);
            let rp = rp_res?;
            let imp = implication_introduction_proof(st, rp)
                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
            return implication_elimination_proof(imp, ex_proof)
                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")));
        };
        let ctx_b = ctx.extend_binder(binder_ty.clone());
        let goal_w = felix_core::weaken_checked_scoped_core(binder_ty.clone(), goal);
        scope
            .try_push_located(first.clone(), binder_ty, *first_loc, self.elab_env())
            .map_err(CheckingError::Elaboration)?;
        let ctx_h = ctx_b.extend_hypothesis(body.clone());
        let saved_abbr_len = self.expanded_abbr_hyp_positions.len();
        if !ex_abbrs.is_empty() {
            self.expanded_abbr_hyp_positions
                .push((ctx_b.hypotheses().len(), ex_abbrs.to_vec()));
        }
        let inner_res = (|| -> Result<BuiltProof<GlobalId>, CheckingError> {
            if tail.is_empty() {
                if let Some((lhs, rhs)) = felix_core::split_scoped_conjunction(&body) {
                    let h1 = hypothesis_proof(&ctx_h, HypothesisIx(0))
                        .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                    let p_l = conjunction_left_proof(h1)
                        .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                    let ctx_l = ctx_h.extend_hypothesis(lhs.clone());
                    let h_body_in_l = hypothesis_proof(&ctx_l, HypothesisIx(1))
                        .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                    let p_r_in_l = conjunction_right_proof(h_body_in_l)
                        .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                    let ctx_lr = ctx_l.extend_hypothesis(rhs.clone());
                    if !ex_abbrs.is_empty() {
                        self.expanded_abbr_hyp_positions
                            .push((ctx_h.hypotheses().len(), ex_abbrs.to_vec()));
                        self.expanded_abbr_hyp_positions
                            .push((ctx_l.hypotheses().len(), ex_abbrs.to_vec()));
                    }
                    let rp = {
                        let guard =
                            self.enter_asserted_hypothesis_scope(scope, None, body.term())?;
                        guard.scope.push_guard(lhs.term().clone());
                        guard.scope.push_guard(rhs.term().clone());
                        self.check_proof_step(
                            marker,
                            &ctx_lr,
                            guard.scope,
                            &goal_w,
                            rest,
                            auto_imports,
                        )?
                    };
                    let imp_r = implication_introduction_proof(rhs, rp)
                        .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                    let step_r = implication_elimination_proof(imp_r, p_r_in_l)
                        .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                    let imp_l = implication_introduction_proof(lhs, step_r)
                        .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                    implication_elimination_proof(imp_l, p_l)
                        .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))
                } else {
                    let guard = self.enter_asserted_hypothesis_scope(scope, None, body.term())?;
                    self.check_proof_step(marker, &ctx_h, guard.scope, &goal_w, rest, auto_imports)
                }
            } else if felix_core::open_scoped_exists(&body).is_some() {
                let h_ex = hypothesis_proof(&ctx_h, HypothesisIx(0))
                    .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                let guard = self.enter_asserted_hypothesis_scope(scope, None, body.term())?;
                self.check_take_existential(
                    marker,
                    &ctx_h,
                    guard.scope,
                    &goal_w,
                    tail,
                    h_ex,
                    ex_abbrs,
                    rest,
                    auto_imports,
                )
            } else if let Some((guard, next_ex)) = felix_core::split_scoped_conjunction(&body) {
                let h1 = hypothesis_proof(&ctx_h, HypothesisIx(0))
                    .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                let h2 = hypothesis_proof(&ctx_h, HypothesisIx(0))
                    .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                let p_guard = conjunction_left_proof(h1)
                    .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                let p_next = conjunction_right_proof(h2)
                    .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                let ctx_g = ctx_h.extend_hypothesis(guard.clone());
                if !ex_abbrs.is_empty() {
                    self.expanded_abbr_hyp_positions
                        .push((ctx_h.hypotheses().len(), ex_abbrs.to_vec()));
                }
                // Re-derive `p_next` under `ctx_g` via `HypothesisIx(1)` (since `guard` is `0`, `body` is `1`)
                let h_body_in_g = hypothesis_proof(&ctx_g, HypothesisIx(1))
                    .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                let p_next_in_g = conjunction_right_proof(h_body_in_g)
                    .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                let _ = p_next;
                let _ = next_ex;
                let p = {
                    let sc_guard =
                        self.enter_asserted_hypothesis_scope(scope, None, guard.term())?;
                    self.check_take_existential(
                        marker,
                        &ctx_g,
                        sc_guard.scope,
                        &goal_w,
                        tail,
                        p_next_in_g,
                        ex_abbrs,
                        rest,
                        auto_imports,
                    )?
                };
                let imp_g = implication_introduction_proof(guard, p)
                    .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                implication_elimination_proof(imp_g, p_guard)
                    .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))
            } else {
                let guard = self.enter_asserted_hypothesis_scope(scope, None, body.term())?;
                self.check_proof_step(marker, &ctx_h, guard.scope, &goal_w, rest, auto_imports)
            }
        })();
        self.expanded_abbr_hyp_positions.truncate(saved_abbr_len);
        scope.pop();
        let inner_proof = inner_res?;
        let body_imp = implication_introduction_proof(body, inner_proof)
            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
        existential_elimination_proof(ctx, ex_proof, goal.clone(), body_imp)
            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_fix_binders(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        scope: &mut ElaborationScope,
        goal: &ScopedCheckedCore<GlobalId>,
        steps: &[FixStep<'_>],
        opt_st: Option<&felix_syntax::Stmt>,
        rest: &Proof,
        auto_imports: &mut ProofImports,
    ) -> Result<BuiltProof<GlobalId>, CheckingError> {
        if let Some((first_step, tail)) = steps.split_first() {
            let first = first_step.var.name_key();
            let (binder_ty, body_goal) = open_scoped_forall(goal).ok_or_else(|| {
                self.proof_trace.binders(scope);
                self.capture_failure(marker, ctx, goal, None);
                CheckingError::ProofStepMismatch("Fix requires a universal goal".into())
            })?;
            if let Some(expected_ty) = &first_step.expected_ty {
                if *expected_ty != binder_ty {
                    self.proof_trace.binders(scope);
                    self.capture_failure(marker, ctx, goal, None);
                    return Err(CheckingError::ProofStepMismatch(format!(
                        "Fix binder type `{expected_ty:?}` does not match goal binder `{binder_ty:?}`"
                    )));
                }
            }
            // Pre-elaborate any bound BEFORE pushing `first` into `scope` so self-referential
            // bounds (`Fix $x \in x$`), raw-structure domains, and outer-variable capture are
            // rejected identically to quantifier elaboration.
            let prepared_bound = if let Some(bound) = first_step.bound {
                let pb = crate::elaboration::prepare_outer_bound(
                    &self.closure,
                    scope,
                    std::slice::from_ref(&first),
                    bound,
                    None,
                    self.elab_env(),
                )
                .map_err(CheckingError::Elaboration)?;
                self.verify_pending_recursion_preconditions_in_ctx(ctx)?;
                pb
            } else {
                None
            };
            let extended = ctx.extend_binder(binder_ty.clone());
            scope
                .try_push_located(
                    first,
                    binder_ty.clone(),
                    Some(first_step.var.location()),
                    self.elab_env(),
                )
                .map_err(CheckingError::Elaboration)?;
            let inner = (|| -> Result<BuiltProof<GlobalId>, CheckingError> {
                if let Some(bound) = first_step.bound {
                    let Some((prem, concl)) = open_scoped_implication(&body_goal) else {
                        self.proof_trace.binders(scope);
                        self.capture_failure(marker, &extended, &body_goal, None);
                        return Err(CheckingError::ProofStepMismatch(
                            "bounded Fix requires a guarded universal goal".into(),
                        ));
                    };
                    if let Some(ref pb) = prepared_bound {
                        let expected_guard = crate::elaboration::apply_prepared_bound_checked(
                            &self.closure,
                            extended.global_typing(),
                            scope,
                            pb,
                            1,
                            CanonicalTerm::Bound(0),
                            self.elab_env(),
                        )
                        .map_err(CheckingError::Elaboration)?;
                        self.verify_pending_recursion_preconditions_in_ctx(&extended)?;
                        // Haskell `Proof.hs:5008, 5036-5046` (`R14-G6-P2-4`, `R17-G6-P3`): exact
                        // Core equality or content-addressed transparent alias equivalence.
                        let mut bound_alias_tr = None;
                        if prem != expected_guard {
                            bound_alias_tr = self.try_transport_hyp_via_transparent_aliases(
                                &extended,
                                &prem,
                                &expected_guard,
                                auto_imports,
                            )?;
                            if bound_alias_tr.is_none() {
                                self.proof_trace.binders(scope);
                                self.capture_failure(marker, &extended, &body_goal, None);
                                return Err(CheckingError::ProofStepMismatch(
                                    "Fix binder bound does not match goal guard".into(),
                                ));
                            }
                        }
                        let hyp_for_body = if bound_alias_tr.is_some() {
                            expected_guard.clone()
                        } else {
                            prem.clone()
                        };
                        let ext_hyp = extended.extend_hypothesis(hyp_for_body.clone());
                        let bp = {
                            let guard = self.enter_asserted_hypothesis_scope(
                                scope,
                                None,
                                hyp_for_body.term(),
                            )?;
                            self.check_fix_binders(
                                marker,
                                &ext_hyp,
                                guard.scope,
                                &concl,
                                tail,
                                opt_st,
                                rest,
                                auto_imports,
                            )?
                        };
                        if let Some(tr_pf) = bound_alias_tr {
                            let imp_exp = implication_introduction_proof(expected_guard, bp)
                                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                            let concl_from_prem =
                                implication_elimination_proof(imp_exp.weaken_hypotheses(1), tr_pf)
                                    .map_err(|e| {
                                        CheckingError::ProofStepMismatch(format!("{e:?}"))
                                    })?;
                            return implication_introduction_proof(prem, concl_from_prem)
                                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")));
                        }
                        return implication_introduction_proof(prem, bp)
                            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")));
                    } else if !matches!(bound, felix_syntax::Bound::Unbounded) {
                        return Err(CheckingError::ProofStepMismatch(
                            "bounded Fix failed to prepare bound guard".into(),
                        ));
                    }
                    let ext_hyp = extended.extend_hypothesis(prem.clone());
                    let bp = {
                        let guard =
                            self.enter_asserted_hypothesis_scope(scope, None, prem.term())?;
                        self.check_fix_binders(
                            marker,
                            &ext_hyp,
                            guard.scope,
                            &concl,
                            tail,
                            opt_st,
                            rest,
                            auto_imports,
                        )?
                    };
                    implication_introduction_proof(prem, bp)
                        .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))
                } else {
                    let prev_body_goal = if !self.claim_body_expanded_abbrs.is_empty()
                        && self.claim_body_goal_term.as_ref() == Some(goal.term())
                    {
                        self.claim_body_goal_term.replace(body_goal.term().clone())
                    } else {
                        None
                    };
                    let replaced = prev_body_goal.is_some();
                    let fix_res = self.check_fix_binders(
                        marker,
                        &extended,
                        scope,
                        &body_goal,
                        tail,
                        opt_st,
                        rest,
                        auto_imports,
                    );
                    if replaced {
                        self.claim_body_goal_term = prev_body_goal;
                    }
                    fix_res
                }
            })();
            scope.pop();
            let body_proof = inner?;
            forall_introduction_proof(ctx, binder_ty, body_proof)
                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))
        } else if let Some(st) = opt_st {
            let Some((prem, concl)) = open_scoped_implication(goal) else {
                self.proof_trace.binders(scope);
                self.capture_failure(marker, ctx, goal, None);
                return Err(CheckingError::ProofStepMismatch(
                    "Fix `such that` requires an implicational goal".into(),
                ));
            };
            let (expected_st, st_abbrs) = crate::elaboration::elaborate_stmt_checked_with_abbrs(
                &self.closure,
                ctx.global_typing(),
                scope,
                st,
                self.elab_env(),
            )
            .map_err(CheckingError::Elaboration)?;
            self.verify_pending_recursion_preconditions_in_ctx(ctx)?;
            // Haskell `Proof.hs:5008, 5036-5046` (`R14-G6-P2-4`, `R17-G6-P3`): exact Core
            // equality or content-addressed transparent alias equivalence.
            let st_alias_tr = if prem != expected_st {
                let tr = self.try_transport_hyp_via_transparent_aliases(
                    ctx,
                    &prem,
                    &expected_st,
                    auto_imports,
                )?;
                if tr.is_none() {
                    return Err(CheckingError::ProofStepMismatch(
                        "Fix `such that` condition does not match goal antecedent".into(),
                    ));
                }
                tr
            } else {
                None
            };
            let hyp_for_body = if st_alias_tr.is_some() {
                expected_st.clone()
            } else {
                prem.clone()
            };
            let ext_hyp = ctx.extend_hypothesis(hyp_for_body.clone());
            let saved_abbr_len = self.expanded_abbr_hyp_positions.len();
            if !st_abbrs.is_empty() {
                self.expanded_abbr_hyp_positions
                    .push((ctx.hypotheses().len(), st_abbrs.clone()));
            }
            let prev_body_goal = if st_abbrs.is_empty()
                && !self.claim_body_expanded_abbrs.is_empty()
                && self.claim_body_goal_term.as_ref() == Some(goal.term())
            {
                self.claim_body_goal_term.replace(concl.term().clone())
            } else {
                None
            };
            let replaced = prev_body_goal.is_some();
            let bp_res = (|| {
                let guard =
                    self.enter_asserted_hypothesis_scope(scope, Some(st), expected_st.term())?;
                if prem.term() != expected_st.term() {
                    let prem_guard =
                        self.enter_asserted_hypothesis_scope(guard.scope, None, prem.term())?;
                    self.check_proof_step(
                        marker,
                        &ext_hyp,
                        prem_guard.scope,
                        &concl,
                        rest,
                        auto_imports,
                    )
                } else {
                    self.check_proof_step(marker, &ext_hyp, guard.scope, &concl, rest, auto_imports)
                }
            })();
            if replaced {
                self.claim_body_goal_term = prev_body_goal;
            }
            self.expanded_abbr_hyp_positions.truncate(saved_abbr_len);
            let bp = bp_res?;
            if let Some(tr_pf) = st_alias_tr {
                let imp_exp = implication_introduction_proof(expected_st, bp)
                    .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                let concl_from_prem =
                    implication_elimination_proof(imp_exp.weaken_hypotheses(1), tr_pf)
                        .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                return implication_introduction_proof(prem, concl_from_prem)
                    .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")));
            }
            implication_introduction_proof(prem, bp)
                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))
        } else {
            self.check_proof_step(marker, ctx, scope, goal, rest, auto_imports)
        }
    }

    #[inline(never)]
    pub(super) fn try_transport_hyp_via_transparent_aliases(
        &self,
        ctx: &ProofContext<GlobalId>,
        from: &ScopedCheckedCore<GlobalId>,
        to: &ScopedCheckedCore<GlobalId>,
        auto_imports: &mut ProofImports,
    ) -> Result<Option<BuiltProof<GlobalId>>, CheckingError> {
        let ext = ctx.extend_hypothesis(from.clone());
        let h0 = hypothesis_proof(&ext, HypothesisIx(0))
            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
        self.try_transport_via_transparent_aliases(&ext, h0, to, &[], auto_imports)
    }
}
