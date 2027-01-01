//! Proof scope, continuation stack and step dispatch.

use super::*;

mod aliases;
mod assumptions;
mod bindings;
mod calculation;
mod claims;
mod definitions;
mod induction;
mod justification;
mod structural_induction;

/// Bound live checker frames independently of the iterative kernel replay limit.
/// A frame may include a tactic, its elaboration and the proof continuation.
pub(super) const MAX_PROOF_DEPTH: usize = 16;

enum ProofContWrap {
    HaveCut {
        claim: ScopedCheckedCore<GlobalId>,
        claim_proof: BuiltProof<GlobalId>,
        cited: BTreeSet<String>,
    },
    SufficesElim {
        imp_proof: BuiltProof<GlobalId>,
    },
    DefineEqOnly {
        ty: CoreType,
        rhs: ScopedCheckedCore<GlobalId>,
        eq_hyp: ScopedCheckedCore<GlobalId>,
    },
    DefineSetCompMemOnly {
        ty: CoreType,
        rhs: ScopedCheckedCore<GlobalId>,
        mem_hyp: ScopedCheckedCore<GlobalId>,
        ax_proof_in_ctx: BuiltProof<GlobalId>,
    },
    DefineSetCompBoth {
        ty: CoreType,
        rhs: ScopedCheckedCore<GlobalId>,
        eq_hyp: ScopedCheckedCore<GlobalId>,
        mem_hyp: ScopedCheckedCore<GlobalId>,
        ax_proof_in_ctx: BuiltProof<GlobalId>,
    },
    ByContradiction {
        orig_goal: ScopedCheckedCore<GlobalId>,
        neg_goal: ScopedCheckedCore<GlobalId>,
    },
    AssumeImp {
        prem: ScopedCheckedCore<GlobalId>,
        assumed: ScopedCheckedCore<GlobalId>,
        alias_tr: Option<BuiltProof<GlobalId>>,
    },
    AssumeNeg {
        inner: ScopedCheckedCore<GlobalId>,
        assumed: ScopedCheckedCore<GlobalId>,
        alias_tr: Option<BuiltProof<GlobalId>>,
    },
}

struct ProofContFrame {
    parent_ctx: ProofContext<GlobalId>,
    pop_scope_var: bool,
    saved_guards: usize,
    saved_owners: usize,
    saved_local_defs: usize,
    saved_abbr_hyps: usize,
    saved_contra: bool,
    saved_ind_boundary: InductionBoundary,
    saved_leading_var: Option<String>,
    saved_body_abbrs: Option<Vec<GlobalId>>,
    saved_body_goal: Option<Option<CanonicalTerm<GlobalId>>>,
    wrap: ProofContWrap,
}

enum StepDispatch<'p> {
    Done(BuiltProof<GlobalId>),
    Tail {
        next_ctx: ProofContext<GlobalId>,
        next_goal: ScopedCheckedCore<GlobalId>,
        next_proof: &'p Proof,
        frame: Box<ProofContFrame>,
    },
}

impl ModuleDriver {
    pub(super) fn verify_proof(
        &mut self,
        marker: &str,
        goal: &FrozenCheckedCore<GlobalId>,
        meta: &ClaimEnvelopeMeta,
        proof: &Proof,
    ) -> Result<Vec<felix_syntax::Location>, CheckingError> {
        if let Proof::Omitted(location) = proof {
            return Ok(vec![location.clone()]);
        }
        let gt = self.closure.global_typing();
        let root_ctx = ProofContext::root(self.foundation.clone(), gt.clone());
        let mut scope = ElaborationScope::new();
        let goal_scoped = goal.embed_in_context(CoreContext::empty());
        let mut auto_imports = ProofImports::default();
        let prev_contra = self.in_contradiction_scope;
        let prev_ind_boundary = self.induction_boundary;
        let prev_local_defs = std::mem::take(&mut self.local_def_hyp_positions);
        let prev_header_let_eqs = std::mem::replace(
            &mut self.header_let_eq_positions,
            meta.header_let_eq_positions.clone(),
        );
        let prev_expanded_abbr_hyps = std::mem::replace(
            &mut self.expanded_abbr_hyp_positions,
            meta.expanded_abbr_guards.clone(),
        );
        let prev_body_abbrs = std::mem::replace(
            &mut self.claim_body_expanded_abbrs,
            meta.body_expanded_abbrs.clone(),
        );
        let mut peeled_goal = goal.term();
        for _ in 0..meta.vars.len() {
            if let CanonicalTerm::Forall(_, b) = peeled_goal {
                peeled_goal = b.as_ref();
            }
        }
        for _ in 0..meta.header_guard_count {
            if let CanonicalTerm::Imp(_, b) = peeled_goal {
                peeled_goal = b.as_ref();
            }
        }
        let prev_body_goal = self.claim_body_goal_term.replace(peeled_goal.clone());
        self.in_contradiction_scope = false;
        self.induction_boundary = InductionBoundary::Recursive;
        self.pending_relational_obligations.borrow_mut().clear();
        self.pending_recursion_preconditions.borrow_mut().clear();
        let built_res = self.enter_prenex_claim_vars(
            marker,
            &root_ctx,
            &mut scope,
            &goal_scoped,
            &meta.vars,
            &meta.var_locations,
            &meta.header_struct_owners,
            meta.header_guard_count,
            proof,
            &mut auto_imports,
        );
        self.in_contradiction_scope = prev_contra;
        self.induction_boundary = prev_ind_boundary;
        self.local_def_hyp_positions = prev_local_defs;
        self.header_let_eq_positions = prev_header_let_eqs;
        self.expanded_abbr_hyp_positions = prev_expanded_abbr_hyps;
        self.claim_body_expanded_abbrs = prev_body_abbrs;
        self.claim_body_goal_term = prev_body_goal;
        let built = built_res?;
        let _ = self.discharge_pending_relational_obligations_closed(marker)?;
        self.verify_pending_recursion_preconditions_closed()?;
        replay_closed_derivation(
            &self.foundation,
            &gt,
            &auto_imports,
            built.derivation(),
            goal,
        )
        .map_err(replay::replay_error)?;
        self.note_used_imports_safety(&auto_imports, built.derivation());
        auto_imports.into_omissions(self.current_module, marker)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn enter_prenex_claim_vars(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        scope: &mut ElaborationScope,
        goal: &ScopedCheckedCore<GlobalId>,
        vars: &[String],
        var_locations: &[Option<felix_syntax::Location>],
        struct_owners: &[(usize, String, StructVarEvidence)],
        header_guards_remaining: usize,
        proof: &Proof,
        auto_imports: &mut ProofImports,
    ) -> Result<BuiltProof<GlobalId>, CheckingError> {
        if let Some((first, tail)) = vars.split_first() {
            let (first_loc, tail_locs) = match var_locations.split_first() {
                Some((l, rest)) => (l.clone(), rest),
                None => (None, &[][..]),
            };
            let (binder_ty, body_goal) = open_scoped_forall(goal).ok_or_else(|| {
                CheckingError::ProofStepMismatch("claim variable requires universal goal".into())
            })?;
            let extended = ctx.extend_binder(binder_ty.clone());
            scope.push_located(first.clone(), binder_ty.clone(), first_loc);
            let inner = self.enter_prenex_claim_vars(
                marker,
                &extended,
                scope,
                &body_goal,
                tail,
                tail_locs,
                struct_owners,
                header_guards_remaining,
                proof,
                auto_imports,
            );
            scope.pop();
            let body_proof = inner?;
            return forall_introduction_proof(ctx, binder_ty, body_proof)
                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")));
        }
        let saved_owners = scope.struct_owners_len();
        scope.apply_struct_owners(struct_owners);
        let res = self.enter_prenex_header_guards(
            marker,
            ctx,
            scope,
            goal,
            header_guards_remaining,
            proof,
            auto_imports,
        );
        scope.truncate_struct_owners(saved_owners);
        res
    }
}

struct AssertedHypothesisScope<'a> {
    scope: &'a mut ElaborationScope,
    saved_guards: usize,
    saved_owners: usize,
}

impl Drop for AssertedHypothesisScope<'_> {
    fn drop(&mut self) {
        self.scope.truncate_guards(self.saved_guards);
        self.scope.truncate_struct_owners(self.saved_owners);
    }
}

impl ModuleDriver {
    #[inline(never)]
    fn push_asserted_hypothesis_guard(
        &self,
        scope: &mut ElaborationScope,
        stmt_opt: Option<&felix_syntax::Stmt>,
        hyp_term: &CanonicalTerm<GlobalId>,
    ) -> Result<(), CheckingError> {
        let saved_owners = scope.struct_owners_len();
        let saved_guards = scope.active_guards_len();
        scope.push_guard(hyp_term.clone());
        let env = self.elab_env();
        if let Err(err) =
            crate::elaboration::register_asserted_structs_from_guard(scope, stmt_opt, hyp_term, env)
        {
            scope.truncate_guards(saved_guards);
            scope.truncate_struct_owners(saved_owners);
            return Err(CheckingError::Elaboration(err));
        }
        Ok(())
    }

    #[inline(never)]
    fn enter_asserted_hypothesis_scope<'a>(
        &self,
        scope: &'a mut ElaborationScope,
        stmt_opt: Option<&felix_syntax::Stmt>,
        hyp_term: &CanonicalTerm<GlobalId>,
    ) -> Result<AssertedHypothesisScope<'a>, CheckingError> {
        let saved_owners = scope.struct_owners_len();
        let saved_guards = scope.active_guards_len();
        self.push_asserted_hypothesis_guard(scope, stmt_opt, hyp_term)?;
        Ok(AssertedHypothesisScope {
            scope,
            saved_guards,
            saved_owners,
        })
    }
}

impl ModuleDriver {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn enter_prenex_header_guards(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        scope: &mut ElaborationScope,
        goal: &ScopedCheckedCore<GlobalId>,
        guards_remaining: usize,
        proof: &Proof,
        auto_imports: &mut ProofImports,
    ) -> Result<BuiltProof<GlobalId>, CheckingError> {
        if guards_remaining > 0 {
            let (prem, concl) = open_scoped_implication(goal).ok_or_else(|| {
                CheckingError::ProofStepMismatch("claim header guard requires implication".into())
            })?;
            let extended = ctx.extend_hypothesis(prem.clone());
            let body = {
                let guard = self.enter_asserted_hypothesis_scope(scope, None, prem.term())?;
                self.enter_prenex_header_guards(
                    marker,
                    &extended,
                    guard.scope,
                    &concl,
                    guards_remaining - 1,
                    proof,
                    auto_imports,
                )?
            };
            return implication_introduction_proof(prem, body)
                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")));
        }
        self.induction_boundary = if scope.is_empty() {
            InductionBoundary::SourceStatement
        } else {
            InductionBoundary::Initial(scope.len())
        };
        self.check_proof_step(marker, ctx, scope, goal, proof, auto_imports)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_proof_step(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        scope: &mut ElaborationScope,
        goal: &ScopedCheckedCore<GlobalId>,
        proof: &Proof,
        auto_imports: &mut ProofImports,
    ) -> Result<BuiltProof<GlobalId>, CheckingError> {
        // All recursive entries (subclaims, cases, induction, etc.) cross this
        // boundary. Restore the budget even on an early error from the chain.
        if self.proof_depth >= MAX_PROOF_DEPTH {
            return Err(CheckingError::ProofDepthLimitExceeded {
                limit: MAX_PROOF_DEPTH,
            });
        }
        self.proof_depth += 1;
        self.proof_trace.push_frame();
        let result = self.check_proof_chain(marker, ctx, scope, goal, proof, auto_imports);
        if result.is_err() {
            self.capture_failure(marker, ctx, goal, None);
        }
        self.proof_trace.pop_frame();
        self.proof_depth -= 1;
        result
    }

    #[inline(never)]
    fn check_proof_chain(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        scope: &mut ElaborationScope,
        goal: &ScopedCheckedCore<GlobalId>,
        proof: &Proof,
        auto_imports: &mut ProofImports,
    ) -> Result<BuiltProof<GlobalId>, CheckingError> {
        // Explicit heap continuation trampoline (`R20-G3-P3-2`): flat sequential chains of
        // `Have`/`Since`/`Subclaim`/`Suffices`/`Define`/`DefineTyped`/`DefineFunction`/
        // `ByContradiction`/`Assume`(direct imp/neg) execute in O(1) native stack frames.
        let mut cur_ctx = ctx.clone();
        let mut cur_goal = goal.clone();
        let mut cur_proof = proof;
        let mut frames: Vec<ProofContFrame> = Vec::new();

        let leaf_res: Result<BuiltProof<GlobalId>, CheckingError> = loop {
            *self.elab_error_location.borrow_mut() = None;
            *self.elab_prior_binder_location.borrow_mut() = None;
            self.proof_trace.step(cur_proof, scope);
            let prev_contra = self.in_contradiction_scope;
            if !prev_contra
                && (*cur_goal.term() == CanonicalTerm::Falsum
                    || proof_chain_ends_in_contradiction(cur_proof))
            {
                self.in_contradiction_scope = true;
            }
            let saved_ind_boundary = self.induction_boundary;
            let saved_leading_var = self.current_claim_leading_var.clone();
            let is_ind_entry = matches!(
                cur_proof,
                Proof::BySetInduction(..) | Proof::ByOrdInduction(..)
            );
            if !is_ind_entry {
                self.induction_boundary = InductionBoundary::Recursive;
                self.current_claim_leading_var = None;
            }
            match self.check_proof_step_dispatch(
                marker,
                &cur_ctx,
                scope,
                &cur_goal,
                cur_proof,
                auto_imports,
                prev_contra,
                saved_ind_boundary,
                saved_leading_var.clone(),
                frames.last(),
            ) {
                Ok(StepDispatch::Done(built)) => {
                    self.induction_boundary = saved_ind_boundary;
                    self.current_claim_leading_var = saved_leading_var;
                    self.in_contradiction_scope = prev_contra;
                    break Ok(built);
                }
                Ok(StepDispatch::Tail {
                    next_ctx,
                    next_goal,
                    next_proof,
                    frame,
                }) => {
                    frames.push(*frame);
                    cur_ctx = next_ctx;
                    cur_goal = next_goal;
                    cur_proof = next_proof;
                }
                Err(err) => {
                    self.capture_failure(marker, &cur_ctx, &cur_goal, None);
                    self.induction_boundary = saved_ind_boundary;
                    self.current_claim_leading_var = saved_leading_var;
                    self.in_contradiction_scope = prev_contra;
                    break Err(err);
                }
            }
        };

        let unwind_state =
            |drv: &mut Self, scope: &mut ElaborationScope, frame: &ProofContFrame| {
                drv.local_def_hyp_positions.truncate(frame.saved_local_defs);
                drv.expanded_abbr_hyp_positions
                    .truncate(frame.saved_abbr_hyps);
                scope.truncate_guards(frame.saved_guards);
                scope.truncate_struct_owners(frame.saved_owners);
                if frame.pop_scope_var {
                    scope.pop();
                }
                drv.in_contradiction_scope = frame.saved_contra;
                drv.induction_boundary = frame.saved_ind_boundary;
                drv.current_claim_leading_var = frame.saved_leading_var.clone();
                if let Some(ref abbrs) = frame.saved_body_abbrs {
                    drv.claim_body_expanded_abbrs = abbrs.clone();
                }
                if let Some(ref body_goal) = frame.saved_body_goal {
                    drv.claim_body_goal_term = body_goal.clone();
                }
            };

        let mut built = match leaf_res {
            Ok(b) => b,
            Err(err) => {
                for frame in frames.iter().rev() {
                    unwind_state(self, scope, frame);
                }
                return Err(err);
            }
        };

        if let Err(err) =
            self.discharge_pending_relational_obligations_in_ctx(marker, &cur_ctx, auto_imports)
        {
            for frame in frames.iter().rev() {
                unwind_state(self, scope, frame);
            }
            return Err(err);
        }

        while let Some(frame) = frames.pop() {
            unwind_state(self, scope, &frame);
            let wrapped = match frame.wrap {
                ProofContWrap::HaveCut {
                    claim, claim_proof, ..
                } => implication_introduction_proof(claim, built)
                    .and_then(|imp| implication_elimination_proof(imp, claim_proof))
                    .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}"))),
                ProofContWrap::SufficesElim { imp_proof } => {
                    implication_elimination_proof(imp_proof, built)
                        .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))
                }
                ProofContWrap::ByContradiction {
                    orig_goal,
                    neg_goal,
                } => negation_introduction_proof(&frame.parent_ctx, neg_goal, built)
                    .and_then(|dn| {
                        double_negation_elimination_proof(&frame.parent_ctx, orig_goal, dn)
                    })
                    .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}"))),
                ProofContWrap::AssumeImp {
                    prem,
                    assumed,
                    alias_tr,
                } => (|| -> Result<BuiltProof<GlobalId>, CheckingError> {
                    if let Some(tr_pf) = alias_tr {
                        let imp_assumed = implication_introduction_proof(assumed, built)
                            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                        let concl_pf =
                            implication_elimination_proof(imp_assumed.weaken_hypotheses(1), tr_pf)
                                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                        implication_introduction_proof(prem, concl_pf)
                            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))
                    } else {
                        implication_introduction_proof(prem, built)
                            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))
                    }
                })(),
                ProofContWrap::AssumeNeg {
                    inner,
                    assumed,
                    alias_tr,
                } => (|| -> Result<BuiltProof<GlobalId>, CheckingError> {
                    if let Some(tr_pf) = alias_tr {
                        let imp_assumed = implication_introduction_proof(assumed, built)
                            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                        let bot_from_inner =
                            implication_elimination_proof(imp_assumed.weaken_hypotheses(1), tr_pf)
                                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                        negation_introduction_proof(&frame.parent_ctx, inner, bot_from_inner)
                            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))
                    } else {
                        negation_introduction_proof(&frame.parent_ctx, inner, built)
                            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))
                    }
                })(),
                ProofContWrap::DefineEqOnly { ty, rhs, eq_hyp } => (|| {
                    let imp_proof = implication_introduction_proof(eq_hyp, built)
                        .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                    let forall_proof = forall_introduction_proof(&frame.parent_ctx, ty, imp_proof)
                        .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                    let inst_proof = forall_elimination_proof(forall_proof, rhs.clone())
                        .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                    let refl_proof = equality_reflexivity_proof(rhs)
                        .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                    implication_elimination_proof(inst_proof, refl_proof)
                        .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))
                })(),
                ProofContWrap::DefineSetCompMemOnly {
                    ty,
                    rhs,
                    mem_hyp,
                    ax_proof_in_ctx,
                } => (|| {
                    let imp_mem = implication_introduction_proof(mem_hyp, built)
                        .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                    let forall_proof = forall_introduction_proof(&frame.parent_ctx, ty, imp_mem)
                        .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                    let inst_proof = forall_elimination_proof(forall_proof, rhs)
                        .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                    let (expected_prem, _) = open_scoped_implication(inst_proof.statement())
                        .ok_or_else(|| {
                            CheckingError::ProofStepMismatch(
                                "expected implication after DefineFunction forall_elim".into(),
                            )
                        })?;
                    let ax_proof_conv = if ax_proof_in_ctx.statement() == &expected_prem {
                        ax_proof_in_ctx
                    } else {
                        conversion_proof(&frame.parent_ctx, ax_proof_in_ctx, expected_prem)
                            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?
                    };
                    implication_elimination_proof(inst_proof, ax_proof_conv)
                        .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))
                })(),
                ProofContWrap::DefineSetCompBoth {
                    ty,
                    rhs,
                    eq_hyp,
                    mem_hyp,
                    ax_proof_in_ctx,
                } => (|| {
                    let imp_mem = implication_introduction_proof(mem_hyp, built)
                        .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                    let imp_eq = implication_introduction_proof(eq_hyp, imp_mem)
                        .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                    let forall_proof = forall_introduction_proof(&frame.parent_ctx, ty, imp_eq)
                        .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                    let inst_proof = forall_elimination_proof(forall_proof, rhs.clone())
                        .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                    let refl_proof = equality_reflexivity_proof(rhs)
                        .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                    let after_eq = implication_elimination_proof(inst_proof, refl_proof)
                        .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                    let (expected_prem, _) = open_scoped_implication(after_eq.statement())
                        .ok_or_else(|| {
                            CheckingError::ProofStepMismatch(
                                "expected implication after Define eq_elim".into(),
                            )
                        })?;
                    let ax_proof_conv = if ax_proof_in_ctx.statement() == &expected_prem {
                        ax_proof_in_ctx
                    } else {
                        conversion_proof(&frame.parent_ctx, ax_proof_in_ctx, expected_prem)
                            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?
                    };
                    implication_elimination_proof(after_eq, ax_proof_conv)
                        .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))
                })(),
            };
            let next_built = match wrapped {
                Ok(b) => b,
                Err(err) => {
                    for rem in frames.iter().rev() {
                        unwind_state(self, scope, rem);
                    }
                    return Err(err);
                }
            };
            if let Err(err) = self.discharge_pending_relational_obligations_in_ctx(
                marker,
                &frame.parent_ctx,
                auto_imports,
            ) {
                for rem in frames.iter().rev() {
                    unwind_state(self, scope, rem);
                }
                return Err(err);
            }
            built = next_built;
        }
        Ok(built)
    }

    #[allow(clippy::too_many_arguments)]
    fn check_proof_step_dispatch<'p>(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        scope: &mut ElaborationScope,
        goal: &ScopedCheckedCore<GlobalId>,
        proof: &'p Proof,
        auto_imports: &mut ProofImports,
        saved_contra: bool,
        saved_ind_boundary: InductionBoundary,
        saved_leading_var: Option<String>,
        previous: Option<&ProofContFrame>,
    ) -> Result<StepDispatch<'p>, CheckingError> {
        match proof {
            Proof::Fix(_, binders, opt_st, rest) => {
                let mut steps: Vec<FixStep<'_>> = Vec::new();
                for b in binders {
                    match b {
                        FixBinder::Symbolic(vs, bound) => {
                            let bound_opt = if matches!(bound, felix_syntax::Bound::Unbounded) {
                                None
                            } else {
                                Some(bound)
                            };
                            for v in vs {
                                steps.push(FixStep {
                                    var: v.clone(),
                                    bound: bound_opt,
                                    expected_ty: None,
                                });
                            }
                        }
                        FixBinder::Typed(vs, concrete_ty) => {
                            let core_ty = concrete_ty.to_core_type();
                            for v in vs {
                                steps.push(FixStep {
                                    var: v.clone(),
                                    bound: None,
                                    expected_ty: Some(core_ty.clone()),
                                });
                            }
                        }
                    }
                }
                self.check_fix_binders(
                    marker,
                    ctx,
                    scope,
                    goal,
                    &steps,
                    opt_st.as_ref(),
                    rest,
                    auto_imports,
                )
                .map(StepDispatch::Done)
            }
            Proof::Assume(_, stmt, rest) => self.check_assume_step(
                marker,
                ctx,
                scope,
                goal,
                stmt,
                rest,
                auto_imports,
                saved_contra,
                saved_ind_boundary,
                saved_leading_var,
            ),
            Proof::ByContradiction(_, rest) => self.check_by_contradiction_step(
                ctx,
                scope,
                goal,
                rest,
                saved_contra,
                saved_ind_boundary,
                saved_leading_var,
            ),
            Proof::Have(_, stmt, just, rest) => self.check_have_step(
                marker,
                ctx,
                scope,
                goal,
                stmt,
                just,
                rest,
                auto_imports,
                saved_contra,
                saved_ind_boundary,
                saved_leading_var,
                previous,
            ),
            Proof::Subclaim(_, stmt, subproof, rest) => self.check_subclaim_step(
                marker,
                ctx,
                scope,
                goal,
                stmt,
                subproof,
                rest,
                auto_imports,
                saved_contra,
                saved_ind_boundary,
                saved_leading_var,
            ),
            Proof::Suffices(_, stmt, just, rest) => self.check_suffices_step(
                marker,
                ctx,
                scope,
                goal,
                stmt,
                just,
                rest,
                auto_imports,
                saved_contra,
                saved_ind_boundary,
                saved_leading_var,
            ),
            Proof::Since(_, s1, j1, loc2, s2, j2, rest) => self.check_since_step(
                marker,
                ctx,
                scope,
                goal,
                s1,
                j1,
                loc2,
                s2,
                j2,
                rest,
                auto_imports,
                saved_contra,
                saved_ind_boundary,
                saved_leading_var,
            ),
            Proof::Contradiction(_, just) => self
                .check_contradiction_step(marker, ctx, goal, just, auto_imports)
                .map(StepDispatch::Done),
            Proof::QedEnd(felix_syntax::ProofEnd::Ordinary(_), just) => self
                .discharge_step(marker, ctx, goal, just, auto_imports)
                .map(StepDispatch::Done),
            Proof::QedEnd(felix_syntax::ProofEnd::Witness(_, witnesses), just) => self
                .discharge_explicit_witnesses(
                    marker,
                    ctx,
                    scope,
                    goal,
                    witnesses,
                    just,
                    auto_imports,
                )
                .map(StepDispatch::Done),
            Proof::Define(_, var, expr, rest) => self.check_define_expr_step(
                marker,
                ctx,
                scope,
                goal,
                var,
                expr,
                rest,
                auto_imports,
                saved_contra,
                saved_ind_boundary,
                saved_leading_var,
            ),
            Proof::DefineTyped(_, var, concrete_ty, typed_expr, rest) => self
                .check_define_typed_step(
                    marker,
                    ctx,
                    scope,
                    goal,
                    var,
                    concrete_ty,
                    typed_expr,
                    rest,
                    auto_imports,
                    saved_contra,
                    saved_ind_boundary,
                    saved_leading_var,
                ),
            Proof::ByCase(_, cases) => self
                .check_by_case_step(marker, ctx, scope, goal, cases, auto_imports)
                .map(StepDispatch::Done),
            Proof::Calc(_, opt_quant, calc, rest) => self
                .check_calc_step(
                    marker,
                    ctx,
                    scope,
                    goal,
                    opt_quant.as_ref(),
                    calc,
                    rest,
                    auto_imports,
                )
                .map(StepDispatch::Done),
            Proof::TakeVar(loc, vars, bound, stmt, just, rest) => self
                .check_take_var_step(
                    marker,
                    ctx,
                    scope,
                    goal,
                    loc,
                    vars,
                    bound,
                    stmt,
                    just,
                    rest,
                    auto_imports,
                )
                .map(StepDispatch::Done),
            Proof::TakeTyped(loc, vars, concrete_ty, stmt, just, rest) => self
                .check_take_typed_step(
                    marker,
                    ctx,
                    scope,
                    goal,
                    loc,
                    vars,
                    concrete_ty,
                    stmt,
                    just,
                    rest,
                    auto_imports,
                )
                .map(StepDispatch::Done),
            Proof::TakeNoun(loc, np, just, rest) => self
                .check_take_noun_step(marker, ctx, scope, goal, loc, np, just, rest, auto_imports)
                .map(StepDispatch::Done),
            Proof::BySetInduction(_, opt_term, rest) => self
                .check_set_induction_step(
                    marker,
                    ctx,
                    scope,
                    goal,
                    opt_term.as_ref(),
                    rest,
                    auto_imports,
                )
                .map(StepDispatch::Done),
            Proof::DefineFunction(_, f_var, arg_var, body_expr, arg_var2, dom_expr, rest) => self
                .check_define_function_step(
                    marker,
                    ctx,
                    scope,
                    goal,
                    f_var,
                    arg_var,
                    body_expr,
                    arg_var2,
                    dom_expr,
                    rest,
                    auto_imports,
                    saved_contra,
                    saved_ind_boundary,
                    saved_leading_var,
                ),
            Proof::DefineFunctionLocal(
                _,
                f_var,
                arg_var,
                dom_expr,
                target_var,
                rule_var,
                branches,
                rest,
            ) => self
                .check_define_function_local_step(
                    marker,
                    ctx,
                    scope,
                    goal,
                    f_var,
                    arg_var,
                    dom_expr,
                    target_var,
                    rule_var,
                    branches,
                    rest,
                    auto_imports,
                )
                .map(StepDispatch::Done),
            Proof::ByOrdInduction(_, rest) => self
                .check_ord_induction_step(marker, ctx, scope, goal, rest, auto_imports)
                .map(StepDispatch::Done),
            Proof::ByStructuralInduction(_, ind_var, named_cases) => self
                .check_structural_induction_step(
                    marker,
                    ctx,
                    scope,
                    goal,
                    ind_var,
                    named_cases,
                    auto_imports,
                )
                .map(StepDispatch::Done),
            Proof::Omitted(loc) => self
                .check_omitted_step(marker, ctx, goal, loc, auto_imports)
                .map(StepDispatch::Done),
        }
    }
}

pub(super) struct FixStep<'a> {
    var: felix_syntax::VarSymbol,
    bound: Option<&'a felix_syntax::Bound>,
    expected_ty: Option<CoreType>,
}
