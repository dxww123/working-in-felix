//! Intermediate claims, contradiction, omission and case proofs.

use super::*;

impl ModuleDriver {
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_by_contradiction_step<'p>(
        &mut self,
        ctx: &ProofContext<GlobalId>,
        scope: &mut ElaborationScope,
        goal: &ScopedCheckedCore<GlobalId>,
        rest: &'p Proof,
        saved_contra: bool,
        saved_ind_boundary: InductionBoundary,
        saved_leading_var: Option<String>,
    ) -> Result<StepDispatch<'p>, CheckingError> {
        let neg_goal = felix_core::negate_scoped_core(goal)
            .ok_or_else(|| CheckingError::ProofStepMismatch("goal not Prop".into()))?;
        let extended = ctx.extend_hypothesis(neg_goal.clone());
        let saved_abbr_len = self.expanded_abbr_hyp_positions.len();
        let saved_local_defs = self.local_def_hyp_positions.len();
        let saved_owners = scope.struct_owners_len();
        let saved_guards = scope.active_guards_len();
        if let Err(err) = self.push_asserted_hypothesis_guard(scope, None, neg_goal.term()) {
            scope.truncate_guards(saved_guards);
            scope.truncate_struct_owners(saved_owners);
            return Err(err);
        }
        if !self.claim_body_expanded_abbrs.is_empty()
            && self.claim_body_goal_term.as_ref() == Some(goal.term())
        {
            self.expanded_abbr_hyp_positions.push((
                ctx.hypotheses().len(),
                self.claim_body_expanded_abbrs.clone(),
            ));
        }
        let falsum = falsum_scoped_core(ctx.types().clone());
        self.in_contradiction_scope = true;
        Ok(StepDispatch::Tail {
            next_ctx: extended,
            next_goal: falsum,
            next_proof: rest,
            frame: Box::new(ProofContFrame {
                parent_ctx: ctx.clone(),
                pop_scope_var: false,
                saved_guards,
                saved_owners,
                saved_local_defs,
                saved_abbr_hyps: saved_abbr_len,
                saved_contra,
                saved_ind_boundary,
                saved_leading_var,
                saved_body_abbrs: None,
                saved_body_goal: None,
                wrap: ProofContWrap::ByContradiction {
                    orig_goal: goal.clone(),
                    neg_goal,
                },
            }),
        })
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_have_step<'p>(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        scope: &mut ElaborationScope,
        goal: &ScopedCheckedCore<GlobalId>,
        stmt: &felix_syntax::Stmt,
        just: &Justification,
        rest: &'p Proof,
        auto_imports: &mut ProofImports,
        saved_contra: bool,
        saved_ind_boundary: InductionBoundary,
        saved_leading_var: Option<String>,
        previous: Option<&ProofContFrame>,
    ) -> Result<StepDispatch<'p>, CheckingError> {
        let env = self.elab_env();
        let (claim, claim_abbrs) = crate::elaboration::elaborate_stmt_checked_with_abbrs(
            &self.closure,
            ctx.global_typing(),
            scope,
            stmt,
            env,
        )
        .map_err(CheckingError::Elaboration)?;
        self.verify_pending_recursion_preconditions_in_ctx(ctx)?;
        let prev_step_abbrs = self
            .current_step_expanded_abbrs
            .replace(claim_abbrs.clone());
        let cited = std::cell::RefCell::new(BTreeSet::new());
        let claim_proof_res = if let Justification::Auto(Some(refs)) = just {
            let previous = previous.and_then(|frame| match &frame.wrap {
                ProofContWrap::HaveCut { claim, cited, .. } if !cited.is_empty() => {
                    Some(super::super::atp::PreviousAuto {
                        ctx: &frame.parent_ctx,
                        claim,
                        cited,
                    })
                }
                _ => None,
            });
            let adjacent = matches!(rest, Proof::Have(_, _, Justification::Auto(Some(_)), _));
            self.discharge_scoped_auto_opts(
                marker,
                ctx,
                &claim,
                super::super::atp::AutoDischargeOptions {
                    refs: Some(refs),
                    origin: "AutoRefs",
                    previous,
                    cited: adjacent.then_some(&cited),
                    ..Default::default()
                },
                auto_imports,
            )
            .inspect_err(|_| self.capture_failure(marker, ctx, &claim, Some(refs)))
        } else {
            self.discharge_step(marker, ctx, &claim, just, auto_imports)
        };
        self.current_step_expanded_abbrs = prev_step_abbrs;
        let claim_proof = claim_proof_res?;
        if let felix_syntax::Stmt::SymbolicQuantified {
            quantifier: felix_syntax::Quantifier::Existentially,
            vars,
            ..
        } = stmt
        {
            let var_entries: Vec<(String, Option<&felix_syntax::Location>)> = vars
                .iter()
                .map(|v| (v.name_key(), Some(v.location())))
                .collect();
            return self
                .check_take_existential(
                    marker,
                    ctx,
                    scope,
                    goal,
                    &var_entries,
                    claim_proof,
                    &claim_abbrs,
                    rest,
                    auto_imports,
                )
                .map(StepDispatch::Done);
        }
        let hyp_pos = ctx.hypotheses().len();
        let extended = ctx.extend_hypothesis(claim.clone());
        let saved_abbr_hyps = self.expanded_abbr_hyp_positions.len();
        let saved_local_defs = self.local_def_hyp_positions.len();
        let saved_owners = scope.struct_owners_len();
        let saved_guards = scope.active_guards_len();
        if let Err(err) = self.push_asserted_hypothesis_guard(scope, Some(stmt), claim.term()) {
            scope.truncate_guards(saved_guards);
            scope.truncate_struct_owners(saved_owners);
            return Err(err);
        }
        if !claim_abbrs.is_empty() {
            self.expanded_abbr_hyp_positions
                .push((hyp_pos, claim_abbrs));
        }
        Ok(StepDispatch::Tail {
            next_ctx: extended,
            next_goal: goal.clone(),
            next_proof: rest,
            frame: Box::new(ProofContFrame {
                parent_ctx: ctx.clone(),
                pop_scope_var: false,
                saved_guards,
                saved_owners,
                saved_local_defs,
                saved_abbr_hyps,
                saved_contra,
                saved_ind_boundary,
                saved_leading_var,
                saved_body_abbrs: None,
                saved_body_goal: None,
                wrap: ProofContWrap::HaveCut {
                    claim,
                    claim_proof,
                    cited: cited.into_inner(),
                },
            }),
        })
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_subclaim_step<'p>(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        scope: &mut ElaborationScope,
        goal: &ScopedCheckedCore<GlobalId>,
        stmt: &felix_syntax::Stmt,
        subproof: &Proof,
        rest: &'p Proof,
        auto_imports: &mut ProofImports,
        saved_contra: bool,
        saved_ind_boundary: InductionBoundary,
        saved_leading_var: Option<String>,
    ) -> Result<StepDispatch<'p>, CheckingError> {
        let env = self.elab_env();
        let (claim, claim_abbrs) = crate::elaboration::elaborate_stmt_checked_with_abbrs(
            &self.closure,
            ctx.global_typing(),
            scope,
            stmt,
            env,
        )
        .map_err(CheckingError::Elaboration)?;
        self.verify_pending_recursion_preconditions_in_ctx(ctx)?;
        let prev_ind_boundary = self.induction_boundary;
        let prev_leading_var = self.current_claim_leading_var.clone();
        let prev_body_abbrs =
            std::mem::replace(&mut self.claim_body_expanded_abbrs, claim_abbrs.clone());
        let prev_body_goal = self.claim_body_goal_term.replace(claim.term().clone());
        let saved_sub_owners = scope.struct_owners_len();
        let saved_sub_guards = scope.active_guards_len();
        self.induction_boundary = InductionBoundary::SourceStatement;
        self.current_claim_leading_var = extract_leading_universal_var(stmt);
        let claim_proof_res =
            self.check_proof_step(marker, ctx, scope, &claim, subproof, auto_imports);
        scope.truncate_guards(saved_sub_guards);
        scope.truncate_struct_owners(saved_sub_owners);
        self.induction_boundary = prev_ind_boundary;
        self.current_claim_leading_var = prev_leading_var;
        self.claim_body_expanded_abbrs = prev_body_abbrs;
        self.claim_body_goal_term = prev_body_goal;
        let claim_proof = claim_proof_res?;
        let hyp_pos = ctx.hypotheses().len();
        let extended = ctx.extend_hypothesis(claim.clone());
        let saved_abbr_hyps = self.expanded_abbr_hyp_positions.len();
        let saved_local_defs = self.local_def_hyp_positions.len();
        let saved_owners = scope.struct_owners_len();
        let saved_guards = scope.active_guards_len();
        if let Err(err) = self.push_asserted_hypothesis_guard(scope, Some(stmt), claim.term()) {
            scope.truncate_guards(saved_guards);
            scope.truncate_struct_owners(saved_owners);
            return Err(err);
        }
        if !claim_abbrs.is_empty() {
            self.expanded_abbr_hyp_positions
                .push((hyp_pos, claim_abbrs));
        }
        Ok(StepDispatch::Tail {
            next_ctx: extended,
            next_goal: goal.clone(),
            next_proof: rest,
            frame: Box::new(ProofContFrame {
                parent_ctx: ctx.clone(),
                pop_scope_var: false,
                saved_guards,
                saved_owners,
                saved_local_defs,
                saved_abbr_hyps,
                saved_contra,
                saved_ind_boundary,
                saved_leading_var,
                saved_body_abbrs: None,
                saved_body_goal: None,
                wrap: ProofContWrap::HaveCut {
                    claim,
                    claim_proof,
                    cited: BTreeSet::new(),
                },
            }),
        })
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_suffices_step<'p>(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        scope: &mut ElaborationScope,
        goal: &ScopedCheckedCore<GlobalId>,
        stmt: &felix_syntax::Stmt,
        just: &Justification,
        rest: &'p Proof,
        auto_imports: &mut ProofImports,
        saved_contra: bool,
        saved_ind_boundary: InductionBoundary,
        saved_leading_var: Option<String>,
    ) -> Result<StepDispatch<'p>, CheckingError> {
        let env = self.elab_env();
        let (suff, suff_abbrs) = crate::elaboration::elaborate_stmt_checked_with_abbrs(
            &self.closure,
            ctx.global_typing(),
            scope,
            stmt,
            env,
        )
        .map_err(CheckingError::Elaboration)?;
        self.verify_pending_recursion_preconditions_in_ctx(ctx)?;
        let imp_goal = felix_core::imply_scoped_core(&suff, goal)
            .ok_or_else(|| CheckingError::ProofStepMismatch("Suffices non-Prop".into()))?;
        let mut combined_abbrs = suff_abbrs.clone();
        if self
            .claim_body_goal_term
            .as_ref()
            .is_some_and(|gt_t| gt_t == goal.term())
            && self.claim_body_expanded_abbrs != suff_abbrs
        {
            combined_abbrs.extend(self.claim_body_expanded_abbrs.iter().copied());
            combined_abbrs.sort();
            combined_abbrs.dedup();
        } else if self
            .claim_body_goal_term
            .as_ref()
            .is_some_and(|gt_t| gt_t == goal.term())
        {
            combined_abbrs.clear();
        }
        let prev_step_abbrs = self.current_step_expanded_abbrs.replace(combined_abbrs);
        let imp_proof_res = self.discharge_step(marker, ctx, &imp_goal, just, auto_imports);
        self.current_step_expanded_abbrs = prev_step_abbrs;
        let imp_proof = imp_proof_res?;
        let prev_body_abbrs = std::mem::replace(&mut self.claim_body_expanded_abbrs, suff_abbrs);
        let prev_body_goal = self.claim_body_goal_term.replace(suff.term().clone());
        let saved_guards = scope.active_guards_len();
        let saved_owners = scope.struct_owners_len();
        let saved_local_defs = self.local_def_hyp_positions.len();
        let saved_abbr_hyps = self.expanded_abbr_hyp_positions.len();
        self.induction_boundary = InductionBoundary::SourceStatement;
        self.current_claim_leading_var = extract_leading_universal_var(stmt);
        Ok(StepDispatch::Tail {
            next_ctx: ctx.clone(),
            next_goal: suff,
            next_proof: rest,
            frame: Box::new(ProofContFrame {
                parent_ctx: ctx.clone(),
                pop_scope_var: false,
                saved_guards,
                saved_owners,
                saved_local_defs,
                saved_abbr_hyps,
                saved_contra,
                saved_ind_boundary,
                saved_leading_var,
                saved_body_abbrs: Some(prev_body_abbrs),
                saved_body_goal: Some(prev_body_goal),
                wrap: ProofContWrap::SufficesElim { imp_proof },
            }),
        })
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_since_step<'p>(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        scope: &mut ElaborationScope,
        goal: &ScopedCheckedCore<GlobalId>,
        s1: &felix_syntax::Stmt,
        j1: &Justification,
        loc2: &felix_syntax::Location,
        s2: &felix_syntax::Stmt,
        j2: &Justification,
        rest: &'p Proof,
        auto_imports: &mut ProofImports,
        saved_contra: bool,
        saved_ind_boundary: InductionBoundary,
        saved_leading_var: Option<String>,
    ) -> Result<StepDispatch<'p>, CheckingError> {
        let (c1, c1_abbrs) = crate::elaboration::elaborate_stmt_checked_with_abbrs(
            &self.closure,
            ctx.global_typing(),
            scope,
            s1,
            self.elab_env(),
        )
        .map_err(CheckingError::Elaboration)?;
        self.verify_pending_recursion_preconditions_in_ctx(ctx)?;
        let prev_s1 = self.current_step_expanded_abbrs.replace(c1_abbrs.clone());
        let p1_res = self.discharge_step(marker, ctx, &c1, j1, auto_imports);
        self.current_step_expanded_abbrs = prev_s1;
        let p1 = p1_res?;
        self.proof_trace.since_conclusion(loc2);
        let hyp1_pos = ctx.hypotheses().len();
        let ctx1 = ctx.extend_hypothesis(c1.clone());
        let pushed_c1 = !c1_abbrs.is_empty();
        if pushed_c1 {
            self.expanded_abbr_hyp_positions.push((hyp1_pos, c1_abbrs));
        }
        let c2_res = (|| -> Result<_, CheckingError> {
            let guard = self.enter_asserted_hypothesis_scope(scope, Some(s1), c1.term())?;
            let (c2, c2_abbrs) = crate::elaboration::elaborate_stmt_checked_with_abbrs(
                &self.closure,
                ctx.global_typing(),
                guard.scope,
                s2,
                self.elab_env(),
            )
            .map_err(CheckingError::Elaboration)?;
            self.verify_pending_recursion_preconditions_in_ctx(&ctx1)?;
            let prev_s2 = self.current_step_expanded_abbrs.replace(c2_abbrs.clone());
            let p2_res = self.discharge_step(marker, &ctx1, &c2, j2, auto_imports);
            self.current_step_expanded_abbrs = prev_s2;
            Ok((c2, c2_abbrs, p2_res?))
        })();
        if pushed_c1 {
            self.expanded_abbr_hyp_positions.pop();
        }
        let (c2, c2_abbrs, p2) = c2_res?;
        let imp1 = implication_introduction_proof(c1, p2)
            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
        let p2_in_ctx = implication_elimination_proof(imp1, p1)
            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
        let hyp2_pos = ctx.hypotheses().len();
        let ctx2 = ctx.extend_hypothesis(c2.clone());
        let saved_abbr_hyps = self.expanded_abbr_hyp_positions.len();
        let saved_local_defs = self.local_def_hyp_positions.len();
        let saved_owners = scope.struct_owners_len();
        let saved_guards = scope.active_guards_len();
        if let Err(err) = self.push_asserted_hypothesis_guard(scope, Some(s2), c2.term()) {
            scope.truncate_guards(saved_guards);
            scope.truncate_struct_owners(saved_owners);
            return Err(err);
        }
        if !c2_abbrs.is_empty() {
            self.expanded_abbr_hyp_positions.push((hyp2_pos, c2_abbrs));
        }
        Ok(StepDispatch::Tail {
            next_ctx: ctx2,
            next_goal: goal.clone(),
            next_proof: rest,
            frame: Box::new(ProofContFrame {
                parent_ctx: ctx.clone(),
                pop_scope_var: false,
                saved_guards,
                saved_owners,
                saved_local_defs,
                saved_abbr_hyps,
                saved_contra,
                saved_ind_boundary,
                saved_leading_var,
                saved_body_abbrs: None,
                saved_body_goal: None,
                wrap: ProofContWrap::HaveCut {
                    claim: c2,
                    claim_proof: p2_in_ctx,
                    cited: BTreeSet::new(),
                },
            }),
        })
    }

    #[inline(never)]
    pub(super) fn check_contradiction_step(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        goal: &ScopedCheckedCore<GlobalId>,
        just: &Justification,
        auto_imports: &mut ProofImports,
    ) -> Result<BuiltProof<GlobalId>, CheckingError> {
        let falsum = falsum_scoped_core(ctx.types().clone());
        let fp = self.discharge_step(marker, ctx, &falsum, just, auto_imports)?;
        if goal == &falsum {
            Ok(fp)
        } else {
            falsum_elimination_proof(fp, goal.clone())
                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))
        }
    }

    #[inline(never)]
    pub(super) fn check_omitted_step(
        &self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        goal: &ScopedCheckedCore<GlobalId>,
        loc: &felix_syntax::Location,
        auto_imports: &mut ProofImports,
    ) -> Result<BuiltProof<GlobalId>, CheckingError> {
        let mut wrapped = goal.clone();
        for hyp in ctx.hypotheses() {
            wrapped = felix_core::imply_scoped_core(hyp, &wrapped)
                .ok_or_else(|| CheckingError::ProofStepMismatch("non-Prop hypothesis".into()))?;
        }
        let binder_count = ctx.types().len();
        let mut closed_scoped = wrapped;
        for _ in 0..binder_count {
            closed_scoped = felix_core::close_scoped_forall(&closed_scoped)
                .ok_or_else(|| CheckingError::ProofStepMismatch("failed closing forall".into()))?;
        }
        let closed_goal = closed_scoped.close().ok_or(CheckingError::NotClosed)?;
        let ix = auto_imports.push_omitted(&closed_goal, self.current_module, marker, loc);
        let mut proof = felix_kernel::imported_proof(ctx, ix, &closed_goal);
        for idx in (0..binder_count).rev() {
            let var = ctx
                .scoped_term(&CanonicalTerm::Bound(idx))
                .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
            proof = felix_kernel::forall_elimination_proof(proof, var)
                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
        }
        for hyp_idx in (0..ctx.hypotheses().len()).rev() {
            let hp = hypothesis_proof(ctx, HypothesisIx(hyp_idx))
                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
            proof = implication_elimination_proof(proof, hp)
                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
        }
        Ok(proof)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_by_case_step(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        scope: &mut ElaborationScope,
        goal: &ScopedCheckedCore<GlobalId>,
        cases: &[felix_syntax::Case],
        auto_imports: &mut ProofImports,
    ) -> Result<BuiltProof<GlobalId>, CheckingError> {
        if cases.is_empty() {
            return Err(CheckingError::ProofStepMismatch(
                "ByCase requires at least one case".into(),
            ));
        }
        let env = self.elab_env();
        let mut props = Vec::with_capacity(cases.len());
        let mut case_abbrs = Vec::with_capacity(cases.len());
        for c in cases {
            let (p, abbrs) = crate::elaboration::elaborate_stmt_checked_with_abbrs(
                &self.closure,
                ctx.global_typing(),
                scope,
                &c.case_of,
                env,
            )
            .map_err(CheckingError::Elaboration)?;
            props.push(p);
            case_abbrs.push(abbrs);
        }
        // Verify all recursion preconditions from ALL case headers in the outer `ctx`
        // BEFORE entering any case branch (blocks ex-falso cross-branch bypass, H1).
        self.verify_pending_recursion_preconditions_in_ctx(ctx)?;
        let mut disj = props.last().unwrap().clone();
        for p in props.iter().rev().skip(1) {
            disj = felix_core::disjoin_scoped_core(p, &disj)
                .ok_or_else(|| CheckingError::ProofStepMismatch("ByCase non-Prop case".into()))?;
        }
        let disj_proof = self.discharge_auxiliary(
            marker,
            ctx,
            &disj,
            auto_imports,
            crate::proof_archive::local::Kind::ByCase,
        )?;
        self.eliminate_case_disjunction(
            marker,
            ctx,
            scope,
            goal,
            disj_proof,
            &props,
            &case_abbrs,
            cases,
            auto_imports,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn eliminate_case_disjunction(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        scope: &mut ElaborationScope,
        goal: &ScopedCheckedCore<GlobalId>,
        disj_proof: BuiltProof<GlobalId>,
        props: &[ScopedCheckedCore<GlobalId>],
        case_abbrs: &[Vec<GlobalId>],
        cases: &[felix_syntax::Case],
        auto_imports: &mut ProofImports,
    ) -> Result<BuiltProof<GlobalId>, CheckingError> {
        if cases.len() == 1 {
            self.proof_trace.part(1);
            let p0 = props[0].clone();
            let ctx_c = ctx.extend_hypothesis(p0.clone());
            let saved_abbr_len = self.expanded_abbr_hyp_positions.len();
            if !case_abbrs[0].is_empty() {
                self.expanded_abbr_hyp_positions
                    .push((ctx.hypotheses().len(), case_abbrs[0].clone()));
            }
            let bp_res = (|| {
                let guard = self.enter_asserted_hypothesis_scope(
                    scope,
                    Some(&cases[0].case_of),
                    p0.term(),
                )?;
                self.check_proof_step(
                    marker,
                    &ctx_c,
                    guard.scope,
                    goal,
                    &cases[0].proof,
                    auto_imports,
                )
            })();
            self.expanded_abbr_hyp_positions.truncate(saved_abbr_len);
            let bp = bp_res?;
            let imp = implication_introduction_proof(p0, bp)
                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
            return implication_elimination_proof(imp, disj_proof)
                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")));
        }
        // Haskell `Proof.hs:4862-4925` (`R17-G6-P2-3`): check EVERY branch `i` strictly in
        // the outer `ctx` extended ONLY by `props[i]` (never leaking tail disjunctions
        // `C_2 ∨ ... ∨ C_n` into branches `2..n`), then fold `branch_imps` right-to-left.
        let mut branch_imps: Vec<BuiltProof<GlobalId>> = Vec::with_capacity(cases.len());
        for i in 0..cases.len() {
            self.proof_trace.part(i + 1);
            let p_i = props[i].clone();
            let ctx_i = ctx.extend_hypothesis(p_i.clone());
            let saved_abbr_len = self.expanded_abbr_hyp_positions.len();
            if !case_abbrs[i].is_empty() {
                self.expanded_abbr_hyp_positions
                    .push((ctx.hypotheses().len(), case_abbrs[i].clone()));
            }
            let bp_res = (|| {
                let guard = self.enter_asserted_hypothesis_scope(
                    scope,
                    Some(&cases[i].case_of),
                    p_i.term(),
                )?;
                self.check_proof_step(
                    marker,
                    &ctx_i,
                    guard.scope,
                    goal,
                    &cases[i].proof,
                    auto_imports,
                )
            })();
            self.expanded_abbr_hyp_positions.truncate(saved_abbr_len);
            let bp = bp_res?;
            let imp = implication_introduction_proof(p_i, bp)
                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
            branch_imps.push(imp);
        }
        // Build right-nested tail disjunctions `tail[i] = C_i ∨ (C_{i+1} ∨ ...)` and fold
        // `(C_i → G)` right-to-left into `(C_0 ∨ (C_1 ∨ ...)) → G`, then eliminate `disj_proof`.
        let n = props.len();
        let mut tail_disj = props[n - 1].clone();
        let mut combined_imp = branch_imps.pop().unwrap();
        for i in (0..n - 1).rev() {
            let left_imp = branch_imps.pop().unwrap();
            let next_disj = felix_core::disjoin_scoped_core(&props[i], &tail_disj)
                .ok_or_else(|| CheckingError::ProofStepMismatch("ByCase non-Prop case".into()))?;
            if i == 0 {
                return disjunction_elimination_proof(ctx, disj_proof, left_imp, combined_imp)
                    .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")));
            }
            let ctx_tail = ctx.extend_hypothesis(next_disj.clone());
            let h_tail = hypothesis_proof(&ctx_tail, HypothesisIx(0))
                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
            let body = disjunction_elimination_proof(
                &ctx_tail,
                h_tail,
                left_imp.weaken_hypotheses(1),
                combined_imp.weaken_hypotheses(1),
            )
            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
            combined_imp = implication_introduction_proof(next_disj.clone(), body)
                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
            tail_disj = next_disj;
        }
        unreachable!("cases.len() >= 2 handled by loop")
    }
}
