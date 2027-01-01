//! Ordinal and set induction using checked hereditary facts.

use super::*;

impl ModuleDriver {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_ord_induction_step(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        scope: &mut ElaborationScope,
        goal: &ScopedCheckedCore<GlobalId>,
        rest: &Proof,
        auto_imports: &mut ProofImports,
    ) -> Result<BuiltProof<GlobalId>, CheckingError> {
        let boundary = self.induction_boundary;
        self.induction_boundary = InductionBoundary::Recursive;
        match boundary {
            InductionBoundary::Recursive => Err(CheckingError::ProofStepMismatch(
                "transfinite induction is only permitted at the start of a claim, subclaim, or suffices proof".into(),
            )),
            InductionBoundary::Initial(eligible_len) => {
                // Haskell `Proof.hs:4236-4299` (`prepareInitial`, `R14-G6-P2-1`):
                // inspect unary predicate guards `P(Bound(k))` for initial `Set` foci;
                // reject missing guard (`GoalMismatch`), missing heredity
                // (`HeredityUnavailable`), and multiple hereditary candidates (`FocusAmbiguous`).
                let cap = eligible_len.min(scope.len());
                let mut guard_cands: Vec<(usize, GlobalId)> = Vec::new();
                for hyp in ctx.hypotheses() {
                    if let CanonicalTerm::App(head, arg) = hyp.term() {
                        if let (CanonicalTerm::Global(pred_gid), CanonicalTerm::Bound(k)) =
                            (head.as_ref(), arg.as_ref())
                        {
                            let outer_pos = scope.len().saturating_sub(1 + *k);
                            if *k < scope.len()
                                && outer_pos < cap
                                && scope.binder_types()[outer_pos] == CoreType::Set
                            {
                                guard_cands.push((*k, *pred_gid));
                            }
                        }
                    }
                }
                if guard_cands.is_empty() {
                    return Err(CheckingError::ProofStepMismatch(
                        "transfinite induction requires a unary predicate guard on an initial variable".into(),
                    ));
                }
                let mut resolved: Vec<(usize, GlobalId, HeredityShape, FrozenCheckedCore<GlobalId>)> =
                    Vec::new();
                for (k, pred_gid) in guard_cands {
                    if let Some((shape, fact)) = self.find_hereditary_fact(pred_gid) {
                        resolved.push((k, pred_gid, shape, fact));
                    }
                }
                match resolved.len() {
                    0 => Err(CheckingError::ProofStepMismatch(
                        "transfinite induction heredity fact `∀α, β. P(α) → β ∈ α → P(β)` unavailable".into(),
                    )),
                    1 => {
                        let (k, pred_gid, shape, fact) = resolved.pop().unwrap();
                        self.check_set_induction_step_on_idx(
                            marker,
                            ctx,
                            scope,
                            goal,
                            k,
                            Some((pred_gid, shape, fact)),
                            rest,
                            auto_imports,
                        )
                    }
                    _ => {
                        let first_k = resolved[0].0;
                        if resolved.iter().all(|(k, _, _, _)| *k == first_k) {
                            let binder = scope
                                .name_at_debruijn(first_k)
                                .filter(|n| !n.is_empty() && !n.starts_with('\0'))
                                .unwrap_or("_")
                                .to_owned();
                            let mut guard_counts: Vec<(GlobalId, usize)> = Vec::new();
                            for &(_, pred_gid, _, _) in resolved.iter().rev() {
                                if let Some((_, count)) =
                                    guard_counts.iter_mut().find(|(g, _)| *g == pred_gid)
                                {
                                    *count += 1;
                                } else {
                                    guard_counts.push((pred_gid, 1));
                                }
                            }
                            let mut guards: Vec<HereditaryGuardCount> = Vec::new();
                            for (pred_gid, count) in guard_counts {
                                let name = format_predicate_name(&self.closure, pred_gid)
                                    .unwrap_or_else(|| "<predicate>".to_owned());
                                if let Some(existing) = guards.iter_mut().find(|g| g.name == name) {
                                    existing.count += count;
                                } else {
                                    guards.push(HereditaryGuardCount { name, count });
                                }
                            }
                            return Err(CheckingError::AmbiguousInduction {
                                kind: InductionKind::Transfinite,
                                reason: AmbiguousInductionReason::MultipleGuardsOnBinder {
                                    binder,
                                    guards,
                                },
                            });
                        }
                        let mut eligible = Vec::new();
                        for (k, _, _, _) in resolved.iter().rev() {
                            if let Some(name) = scope.name_at_debruijn(*k) {
                                if !name.is_empty()
                                    && !name.starts_with('\0')
                                    && !eligible.iter().any(|n| n == name)
                                {
                                    eligible.push(name.to_owned());
                                }
                            }
                        }
                        Err(CheckingError::AmbiguousInduction {
                            kind: InductionKind::Transfinite,
                            reason: AmbiguousInductionReason::MultipleBinders(eligible),
                        })
                    }
                }
            }
            InductionBoundary::SourceStatement => {
                // Haskell `Proof.hs:4301-4360` (`prepareLeading`, `R14-G6-P2-1`):
                // `goal` must be `∀α : Set. P(α) → Body(α)` with an exact hereditary fact.
                let Some((CoreType::Set, inner)) = open_scoped_forall(goal) else {
                    return Err(CheckingError::ProofStepMismatch(
                        "transfinite induction requires a guarded universal `Set` goal".into(),
                    ));
                };
                let Some((guard, body)) = open_scoped_implication(&inner) else {
                    return Err(CheckingError::ProofStepMismatch(
                        "transfinite induction requires a guarded universal `Set` goal".into(),
                    ));
                };
                let pred_gid = match guard.term() {
                    CanonicalTerm::App(head, arg) => match (head.as_ref(), arg.as_ref()) {
                        (CanonicalTerm::Global(pg), CanonicalTerm::Bound(0)) => *pg,
                        _ => {
                            return Err(CheckingError::ProofStepMismatch(
                                "transfinite induction guard must be a unary predicate `P(α)`".into(),
                            ));
                        }
                    },
                    _ => {
                        return Err(CheckingError::ProofStepMismatch(
                            "transfinite induction guard must be a unary predicate `P(α)`".into(),
                        ));
                    }
                };
                let Some((shape, fact)) = self.find_hereditary_fact(pred_gid) else {
                    return Err(CheckingError::ProofStepMismatch(
                        "transfinite induction heredity fact `∀α, β. P(α) → β ∈ α → P(β)` unavailable".into(),
                    ));
                };
                let var_name = self
                    .current_claim_leading_var
                    .clone()
                    .unwrap_or_else(|| "\0__ord".to_string());
                let ctx_alpha = ctx.extend_binder(CoreType::Set);
                let ctx_ord = ctx_alpha.extend_hypothesis(guard.clone());
                scope
                    .try_push(var_name, CoreType::Set)
                    .map_err(CheckingError::Elaboration)?;
                let body_res = {
                    let guard_scope =
                        self.enter_asserted_hypothesis_scope(scope, None, guard.term());
                    match guard_scope {
                        Ok(guard_scope) => self.check_set_induction_step_on_idx(
                            marker,
                            &ctx_ord,
                            guard_scope.scope,
                            &body,
                            0,
                            Some((pred_gid, shape, fact)),
                            rest,
                            auto_imports,
                        ),
                        Err(e) => Err(e),
                    }
                };
                scope.pop();
                let body_proof = body_res?;
                let imp_proof = implication_introduction_proof(guard, body_proof)
                    .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                forall_introduction_proof(ctx, CoreType::Set, imp_proof)
                    .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))
            }
        }
    }

    fn find_hereditary_fact(
        &self,
        pred_gid: GlobalId,
    ) -> Option<(HeredityShape, FrozenCheckedCore<GlobalId>)> {
        let mem = |a: CanonicalTerm<GlobalId>, b: CanonicalTerm<GlobalId>| {
            CanonicalTerm::app(
                CanonicalTerm::app(
                    CanonicalTerm::Intrinsic(felix_core::CoreIntrinsicTag::Member),
                    a,
                ),
                b,
            )
        };
        let p = |x: CanonicalTerm<GlobalId>| CanonicalTerm::app(CanonicalTerm::Global(pred_gid), x);
        // Haskell `Proof.hs:4402-4413` (`hereditaryPredicateTarget`, `R14-G6-P2-1`):
        // strictly `∀α:Set. ∀β:Set. P(α) → β ∈ α → P(β)` only.
        let s1 = CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::imp(
                    p(CanonicalTerm::Bound(1)),
                    CanonicalTerm::imp(
                        mem(CanonicalTerm::Bound(0), CanonicalTerm::Bound(1)),
                        p(CanonicalTerm::Bound(0)),
                    ),
                ),
            ),
        );
        for fact in self.facts.values() {
            if *fact.term() == s1 {
                return Some((HeredityShape::AlphaBetaGuardIn, fact.clone()));
            }
        }
        None
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_set_induction_step(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        scope: &mut ElaborationScope,
        goal: &ScopedCheckedCore<GlobalId>,
        opt_term: Option<&felix_syntax::Term>,
        rest: &Proof,
        auto_imports: &mut ProofImports,
    ) -> Result<BuiltProof<GlobalId>, CheckingError> {
        let eligible_len = match self.induction_boundary {
            InductionBoundary::Initial(n) => n.min(scope.len()),
            InductionBoundary::SourceStatement | InductionBoundary::Recursive => 0,
        };
        self.induction_boundary = InductionBoundary::Recursive;
        let Some(ind_var_idx) = (match opt_term {
            Some(felix_syntax::Term::Expr(felix_syntax::Expr::Var(vs))) => {
                let name = vs.name_key();
                if let Some((idx, ty)) = scope.lookup_debruijn(&name) {
                    let outer_pos = scope.len() - 1 - idx;
                    if *ty != CoreType::Set || outer_pos >= eligible_len {
                        return Err(CheckingError::ProofStepMismatch(format!(
                            "active binder `{name}` is not an eligible set-induction focus"
                        )));
                    }
                    Some(idx)
                } else if let Some((CoreType::Set, body)) = open_scoped_forall(goal) {
                    let ctx_x = ctx.extend_binder(CoreType::Set);
                    scope
                        .try_push_located(name, CoreType::Set, Some(vs.location()), self.elab_env())
                        .map_err(CheckingError::Elaboration)?;
                    let body_res = self.check_set_induction_step_on_idx(
                        marker,
                        &ctx_x,
                        scope,
                        &body,
                        0,
                        None,
                        rest,
                        auto_imports,
                    );
                    scope.pop();
                    let body_proof = body_res?;
                    return forall_introduction_proof(ctx, CoreType::Set, body_proof)
                        .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")));
                } else {
                    return Err(CheckingError::ProofStepMismatch(format!(
                        "set-induction variable `{name}` is not active or leading"
                    )));
                }
            }
            None => {
                let initial_set_foci: Vec<usize> = scope
                    .binder_types()
                    .iter()
                    .take(eligible_len)
                    .enumerate()
                    .filter_map(|(pos, ty)| {
                        if *ty == CoreType::Set {
                            Some(scope.len() - 1 - pos)
                        } else {
                            None
                        }
                    })
                    .collect();
                let leading_forall =
                    open_scoped_forall(goal).is_some_and(|(ty, _)| ty == CoreType::Set);
                let total_foci = initial_set_foci.len() + usize::from(leading_forall);
                if total_foci > 1 {
                    let mut eligible = Vec::new();
                    for &idx in &initial_set_foci {
                        if let Some(name) = scope.name_at_debruijn(idx) {
                            if !name.is_empty()
                                && !name.starts_with('\0')
                                && !eligible.iter().any(|n| n == name)
                            {
                                eligible.push(name.to_owned());
                            }
                        }
                    }
                    if leading_forall {
                        if let Some(name) = self.current_claim_leading_var.as_deref() {
                            if !name.is_empty()
                                && !name.starts_with('\0')
                                && !eligible.iter().any(|n| n == name)
                            {
                                eligible.push(name.to_owned());
                            }
                        }
                    }
                    return Err(CheckingError::AmbiguousInduction {
                        kind: InductionKind::Set,
                        reason: AmbiguousInductionReason::MultipleBinders(eligible),
                    });
                }
                if let Some(&idx) = initial_set_foci.first() {
                    Some(idx)
                } else if let Some((CoreType::Set, body)) = open_scoped_forall(goal) {
                    let name = self
                        .current_claim_leading_var
                        .clone()
                        .unwrap_or_else(|| "\0__ind".to_string());
                    let ctx_x = ctx.extend_binder(CoreType::Set);
                    scope
                        .try_push_located(name, CoreType::Set, None, self.elab_env())
                        .map_err(CheckingError::Elaboration)?;
                    let body_res = self.check_set_induction_step_on_idx(
                        marker,
                        &ctx_x,
                        scope,
                        &body,
                        0,
                        None,
                        rest,
                        auto_imports,
                    );
                    scope.pop();
                    let body_proof = body_res?;
                    return forall_introduction_proof(ctx, CoreType::Set, body_proof)
                        .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")));
                } else {
                    return Err(CheckingError::ProofStepMismatch(
                        "set induction has no eligible focus".into(),
                    ));
                }
            }
            Some(_) => {
                return Err(CheckingError::ProofStepMismatch(
                    "set induction focus must be a variable".into(),
                ));
            }
        }) else {
            return Err(CheckingError::ProofStepMismatch(
                "set induction has no eligible focus".into(),
            ));
        };
        self.check_set_induction_step_on_idx(
            marker,
            ctx,
            scope,
            goal,
            ind_var_idx,
            None,
            rest,
            auto_imports,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn check_set_induction_step_on_idx(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        scope: &mut ElaborationScope,
        goal: &ScopedCheckedCore<GlobalId>,
        ind_var_idx: usize,
        hereditary: Option<(GlobalId, HeredityShape, FrozenCheckedCore<GlobalId>)>,
        rest: &Proof,
        auto_imports: &mut ProofImports,
    ) -> Result<BuiltProof<GlobalId>, CheckingError> {
        // Enforce structure opacity via the single unified `StructureSoundness` verifier:
        // synthesizing `ih_x = ∀y. y ∈ x → P(y)` inspects `Bound(ind_var_idx)` as a
        // set-membership domain, so `Member(Empty, Bound(ind_var_idx))` MUST be sound
        // under `scope`, all active hypotheses in `ctx`, and all leading interleaved
        // `∀`/`→` guards in `goal` (catching aliases `x = G`, aggregates, transparent
        // wrappers, and double negations).
        let env_ind = self.elab_env();
        let mut tmp_scope = scope.clone();
        for hyp in ctx.hypotheses() {
            tmp_scope.push_guard(hyp.term().clone());
        }
        let probe_mem = |idx: usize| {
            CanonicalTerm::app(
                CanonicalTerm::app(
                    CanonicalTerm::Intrinsic(felix_core::CoreIntrinsicTag::Member),
                    CanonicalTerm::Intrinsic(felix_core::CoreIntrinsicTag::Empty),
                ),
                CanonicalTerm::Bound(idx),
            )
        };
        crate::structure_soundness::check_canonical_structure_soundness(
            &self.closure,
            &tmp_scope,
            &probe_mem(ind_var_idx),
            env_ind,
        )
        .map_err(CheckingError::Elaboration)?;
        // Check BOTH `¬goal → ∅ ∈ x` (catching `S(x) → Q`, `¬S(x) ∨ Q`, `¬(S(x) ∧ ¬Q)`,
        // `(S(x) → Q1) ∧ Q2`, `¬S(x)`, `∀y. S(x) → Q(y)`, `∃y. S(x) → Q(y)`, `S(x) ↔ Q`,
        // and transparent wrappers) AND `goal → ∅ ∈ x` (catching `S(x)`, `S(x) ∧ Q`,
        // `∃y. y = x ∧ S(y)`) so no classical connective or quantifier encoding of `goal`
        // can let `BySetInduction`/`ByOrdInduction` inspect a raw structure!
        let neg_goal_probe = CanonicalTerm::imp(
            CanonicalTerm::not(goal.term().clone()),
            probe_mem(ind_var_idx),
        );
        crate::structure_soundness::check_canonical_structure_soundness(
            &self.closure,
            &tmp_scope,
            &neg_goal_probe,
            env_ind,
        )
        .map_err(CheckingError::Elaboration)?;
        let pos_goal_probe = CanonicalTerm::imp(goal.term().clone(), probe_mem(ind_var_idx));
        crate::structure_soundness::check_canonical_structure_soundness(
            &self.closure,
            &tmp_scope,
            &pos_goal_probe,
            env_ind,
        )
        .map_err(CheckingError::Elaboration)?;
        // Collect hypotheses in `ctx` that mention the induction variable `Bound(ind_var_idx)`.
        let mut dep_hyps: Vec<(HypothesisIx, ScopedCheckedCore<GlobalId>)> = Vec::new();
        for (i, hyp) in ctx.hypotheses().iter().enumerate() {
            if term_mentions_bound(hyp.term(), ind_var_idx) {
                dep_hyps.push((HypothesisIx(i), hyp.clone()));
            }
        }

        // Build `P_body_in_ctx = h_0 -> ... -> h_{m-1} -> goal` in `ctx`.
        let mut p_body_in_ctx = goal.clone();
        for (_, hyp) in dep_hyps.iter().rev() {
            p_body_in_ctx =
                felix_core::imply_scoped_core(hyp, &p_body_in_ctx).ok_or_else(|| {
                    CheckingError::ProofStepMismatch("SetInduction non-Prop hyp".into())
                })?;
        }

        // Abstract `Bound(ind_var_idx)` as fresh `x = Bound(0)` in `ctx_x`.
        let p_body_x_raw = subst_bound_var(
            &felix_core::shift_canonical(1, 0, p_body_in_ctx.term()),
            ind_var_idx + 1,
            0,
        );
        let p_lam_raw = CanonicalTerm::lam(CoreType::Set, p_body_x_raw.clone());
        let p_lam_scoped = ctx
            .scoped_term(&p_lam_raw)
            .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;

        // Instantiate `FoundationAxiomTag::SetInduction` with `P_lam`:
        // `(∀x. (∀y. y ∈ x → P_lam(y)) → P_lam(x)) → ∀x. P_lam(x)`
        let set_ind_ax = felix_kernel::foundation_proof(ctx, FoundationAxiomTag::SetInduction);
        let set_ind_p = forall_elimination_proof(set_ind_ax, p_lam_scoped)
            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
        let (expected_step_prop, _) =
            open_scoped_implication(set_ind_p.statement()).ok_or_else(|| {
                CheckingError::ProofStepMismatch("SetInduction not implication".into())
            })?;

        // Build clean beta-reduced inductive hypothesis `ih_x = ∀y. y ∈ x → P_body(y)` in `ctx_x`.
        let ctx_x = ctx.extend_binder(CoreType::Set);
        let p_body_y_raw = subst_bound_var(&felix_core::shift_canonical(1, 0, &p_body_x_raw), 1, 0);
        let ih_x_raw = CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::imp(
                CanonicalTerm::app(
                    CanonicalTerm::app(
                        CanonicalTerm::Intrinsic(felix_core::CoreIntrinsicTag::Member),
                        CanonicalTerm::Bound(0),
                    ),
                    CanonicalTerm::Bound(1),
                ),
                p_body_y_raw,
            ),
        );
        let ih_x = ctx_x
            .scoped_term(&ih_x_raw)
            .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;

        let ctx_ih = ctx_x.extend_hypothesis(ih_x.clone());
        let mut cur_ctx = ctx_ih;
        let mut dep_hyps_x = Vec::with_capacity(dep_hyps.len());
        for (_, hyp) in &dep_hyps {
            let hx_raw = subst_bound_var(
                &felix_core::shift_canonical(1, 0, hyp.term()),
                ind_var_idx + 1,
                0,
            );
            let hx = ctx_x
                .scoped_term(&hx_raw)
                .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
            cur_ctx = cur_ctx.extend_hypothesis(hx.clone());
            dep_hyps_x.push(hx);
        }
        let goal_x_raw = subst_bound_var(
            &felix_core::shift_canonical(1, 0, goal.term()),
            ind_var_idx + 1,
            0,
        );
        let goal_x = ctx_x
            .scoped_term(&goal_x_raw)
            .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;

        // When transfinite induction has a hereditary unary predicate guard `P(x)`
        // (matching Haskell `prepareTransfiniteInduction`), prove the simplified IH
        // `∀y. y ∈ x → H_0(y) → ... [without P(y)] ... → goal(y)` directly in `felix_kernel`
        // using `ih_x`, `P(x)`, and the visible heredity theorem `∀α, β. P(α) → β ∈ α → P(β)`!
        let simplified_ih_proof: Option<(ScopedCheckedCore<GlobalId>, BuiltProof<GlobalId>)> =
            if let Some((pred_gid, hered_shape, hered_fact)) = hereditary {
                let guard_term_x =
                    CanonicalTerm::app(CanonicalTerm::Global(pred_gid), CanonicalTerm::Bound(0));
                if let Some(guard_pos) = dep_hyps_x.iter().position(|h| h.term() == &guard_term_x) {
                    let hered_ix = auto_imports.intern_anonymous(&hered_fact);
                    let ctx_y = cur_ctx.extend_binder(CoreType::Set);
                    let in_prop_y = ctx_y
                        .scoped_term(&CanonicalTerm::app(
                            CanonicalTerm::app(
                                CanonicalTerm::Intrinsic(felix_core::CoreIntrinsicTag::Member),
                                CanonicalTerm::Bound(0),
                            ),
                            CanonicalTerm::Bound(1),
                        ))
                        .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
                    let mut ctx_rem = ctx_y.extend_hypothesis(in_prop_y.clone());
                    let mut rem_hyps_y: Vec<(usize, ScopedCheckedCore<GlobalId>)> = Vec::new();
                    for (j, hx) in dep_hyps_x.iter().enumerate() {
                        if j == guard_pos {
                            continue;
                        }
                        let hy_raw =
                            subst_bound_var(&felix_core::shift_canonical(1, 0, hx.term()), 1, 0);
                        let hy = ctx_y.scoped_term(&hy_raw).map_err(|e| {
                            CheckingError::Elaboration(ElaborationError::CoreCheck(e))
                        })?;
                        ctx_rem = ctx_rem.extend_hypothesis(hy.clone());
                        rem_hyps_y.push((j, hy));
                    }
                    // `ProofContext::extend_hypothesis` prepends at index 0 (newest = 0).
                    let m = dep_hyps_x.len();
                    let rem_len = rem_hyps_y.len();
                    let added_on_cur = 1 + rem_len;
                    let in_ix = HypothesisIx(rem_len);
                    let px_ix = HypothesisIx(added_on_cur + (m - 1 - guard_pos));
                    let ih_ix = HypothesisIx(added_on_cur + m);
                    let x_term = ctx_rem
                        .scoped_term(&CanonicalTerm::Bound(1))
                        .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
                    let y_term = ctx_rem
                        .scoped_term(&CanonicalTerm::Bound(0))
                        .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
                    let pf_px = hypothesis_proof(&ctx_rem, px_ix)
                        .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                    let pf_in = hypothesis_proof(&ctx_rem, in_ix)
                        .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                    let pf_hered = felix_kernel::imported_proof(&ctx_rem, hered_ix, &hered_fact);
                    let pf_py = match hered_shape {
                        HeredityShape::AlphaBetaGuardIn => {
                            let p1 = forall_elimination_proof(pf_hered, x_term)
                                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                            let p2 = forall_elimination_proof(p1, y_term.clone())
                                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                            let p3 = implication_elimination_proof(p2, pf_px)
                                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                            implication_elimination_proof(p3, pf_in.clone())
                                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?
                        }
                    };
                    let pf_ih = hypothesis_proof(&ctx_rem, ih_ix)
                        .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                    let mut pf_body = forall_elimination_proof(pf_ih, y_term)
                        .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                    pf_body = implication_elimination_proof(pf_body, pf_in)
                        .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                    let mut rem_pos = 0usize;
                    for j in 0..m {
                        if j == guard_pos {
                            pf_body = implication_elimination_proof(pf_body, pf_py.clone())
                                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                        } else {
                            let r_ix = HypothesisIx(rem_len - 1 - rem_pos);
                            rem_pos += 1;
                            let hr = hypothesis_proof(&ctx_rem, r_ix)
                                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                            pf_body = implication_elimination_proof(pf_body, hr)
                                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                        }
                    }
                    for (_, hy) in rem_hyps_y.into_iter().rev() {
                        pf_body = implication_introduction_proof(hy, pf_body)
                            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                    }
                    pf_body = implication_introduction_proof(in_prop_y, pf_body)
                        .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                    let pf_simp = forall_introduction_proof(&cur_ctx, CoreType::Set, pf_body)
                        .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                    let simp_stmt = pf_simp.statement().clone();
                    Some((simp_stmt, pf_simp))
                } else {
                    None
                }
            } else {
                None
            };

        let ind_var_name = scope
            .name_at_debruijn(ind_var_idx)
            .unwrap_or("_ind")
            .to_string();
        scope.push(ind_var_name, CoreType::Set);
        let saved_ind_owners = scope.struct_owners_len();
        let saved_ind_guards = scope.active_guards_len();
        let ind_env = self.elab_env();
        // Record the synthesized inductive hypothesis `ih_x` (`∀y. y ∈ x → P_body(y)`) in
        // `scope.guards()` so any downstream `Assume magma(x)` / `Subclaim x = G` inside the
        // induction step triggers `check_retroactive_hypothesis_soundness` against `y ∈ x`!
        scope.push_guard(ih_x.term().clone());
        for hx in &dep_hyps_x {
            scope.push_guard(hx.term().clone());
            if let Err(err) = crate::elaboration::register_asserted_structs_from_guard(
                scope,
                None,
                hx.term(),
                ind_env,
            ) {
                scope.truncate_guards(saved_ind_guards);
                scope.truncate_struct_owners(saved_ind_owners);
                scope.pop();
                return Err(CheckingError::Elaboration(err));
            }
        }
        let mut step_inner = if let Some((simp_stmt, pf_simp)) = simplified_ih_proof {
            scope.push_guard(simp_stmt.term().clone());
            let child_ctx = cur_ctx.extend_hypothesis(simp_stmt.clone());
            let rest_res =
                self.check_proof_step(marker, &child_ctx, scope, &goal_x, rest, auto_imports);
            scope.truncate_guards(saved_ind_guards);
            scope.truncate_struct_owners(saved_ind_owners);
            scope.pop();
            let child_proof = rest_res?;
            let child_imp = implication_introduction_proof(simp_stmt, child_proof)
                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
            implication_elimination_proof(child_imp, pf_simp)
                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?
        } else {
            let rest_res =
                self.check_proof_step(marker, &cur_ctx, scope, &goal_x, rest, auto_imports);
            scope.truncate_guards(saved_ind_guards);
            scope.truncate_struct_owners(saved_ind_owners);
            scope.pop();
            rest_res?
        };
        for hx in dep_hyps_x.into_iter().rev() {
            step_inner = implication_introduction_proof(hx, step_inner)
                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
        }
        let step_imp = implication_introduction_proof(ih_x, step_inner)
            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
        let step_forall = forall_introduction_proof(ctx, CoreType::Set, step_imp)
            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
        let step_converted = conversion_proof(ctx, step_forall, expected_step_prop)
            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;

        let forall_p = implication_elimination_proof(set_ind_p, step_converted)
            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
        let a_term = ctx
            .scoped_term(&CanonicalTerm::Bound(ind_var_idx))
            .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
        let p_a = forall_elimination_proof(forall_p, a_term)
            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
        let mut result_proof = conversion_proof(ctx, p_a, p_body_in_ctx)
            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
        for (hyp_ix, _) in dep_hyps {
            let hp = hypothesis_proof(ctx, hyp_ix)
                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
            result_proof = implication_elimination_proof(result_proof, hp)
                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
        }
        Ok(result_proof)
    }
}

fn format_predicate_name(closure: &ObjectClosure, pred_gid: GlobalId) -> Option<String> {
    let obj = closure.lookup_id(pred_gid)?;
    if obj.name.is_empty() || obj.name.starts_with('\0') {
        return None;
    }
    let clean = obj
        .name
        .strip_prefix("adj:")
        .or_else(|| obj.name.strip_prefix("noun:"))
        .or_else(|| obj.name.strip_prefix("verb:"))
        .unwrap_or(&obj.name);
    if clean.is_empty() {
        return None;
    }
    Some(clean[..clean.floor_char_boundary(192)].to_owned())
}
