//! Local definitions and their equality and membership hypotheses.

use super::*;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum DefineHypMode {
    Both,
    EqOnly,
    SetCompMemOnly,
}

impl ModuleDriver {
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_define_expr_step<'p>(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        scope: &mut ElaborationScope,
        goal: &ScopedCheckedCore<GlobalId>,
        var: &felix_syntax::VarSymbol,
        expr: &felix_syntax::Expr,
        rest: &'p Proof,
        auto_imports: &mut ProofImports,
        saved_contra: bool,
        saved_ind_boundary: InductionBoundary,
        saved_leading_var: Option<String>,
    ) -> Result<StepDispatch<'p>, CheckingError> {
        let env = self.elab_env();
        let rhs_struct = crate::elaboration::expr_struct_marker(expr, &self.closure, scope, env);
        let define_env = ElaborationEnv {
            allow_outer_replace_pred: true,
            ..env
        };
        let rhs = elaborate_expr_checked_with_env(
            &self.closure,
            ctx.global_typing(),
            scope,
            expr,
            define_env,
        )
        .map_err(CheckingError::Elaboration)?;
        let rhs_struct = rhs_struct.or_else(|| {
            crate::elaboration::asserted_struct_marker_for_core(
                &self.closure,
                scope,
                rhs.term(),
                env,
            )
        });
        self.verify_pending_recursion_preconditions_in_ctx(ctx)?;
        self.check_define_step_with_mode(
            marker,
            ctx,
            scope,
            goal,
            var.name_key(),
            Some(var.location()),
            rhs_struct,
            rhs,
            rest,
            auto_imports,
            DefineHypMode::Both,
            saved_contra,
            saved_ind_boundary,
            saved_leading_var,
        )
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_define_typed_step<'p>(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        scope: &mut ElaborationScope,
        goal: &ScopedCheckedCore<GlobalId>,
        var: &felix_syntax::VarSymbol,
        concrete_ty: &felix_syntax::ConcreteType,
        typed_expr: &felix_syntax::TypedExpression,
        rest: &'p Proof,
        auto_imports: &mut ProofImports,
        saved_contra: bool,
        saved_ind_boundary: InductionBoundary,
        saved_leading_var: Option<String>,
    ) -> Result<StepDispatch<'p>, CheckingError> {
        let env = self.elab_env();
        let rhs_struct = match typed_expr {
            felix_syntax::TypedExpression::Expr(e) => {
                crate::elaboration::expr_struct_marker(e, &self.closure, scope, env)
            }
            _ => None,
        };
        let rhs = match typed_expr {
            felix_syntax::TypedExpression::Expr(e) => {
                elaborate_expr_checked_with_env(&self.closure, ctx.global_typing(), scope, e, env)
            }
            felix_syntax::TypedExpression::Formula(f) => elaborate_stmt_checked_with_env(
                &self.closure,
                ctx.global_typing(),
                scope,
                &felix_syntax::Stmt::Formula((**f).clone()),
                env,
            ),
        }
        .map_err(CheckingError::Elaboration)?;
        let rhs_struct = rhs_struct.or_else(|| {
            (*rhs.core_type() == CoreType::Set)
                .then(|| {
                    crate::elaboration::asserted_struct_marker_for_core(
                        &self.closure,
                        scope,
                        rhs.term(),
                        env,
                    )
                })
                .flatten()
        });
        self.verify_pending_recursion_preconditions_in_ctx(ctx)?;
        let expected_ty = concrete_ty.to_core_type();
        if *rhs.core_type() != expected_ty {
            return Err(CheckingError::ProofStepMismatch(format!(
                "typed local definition `{}` has type {:?}, expected {:?}",
                var.name_key(),
                rhs.core_type(),
                expected_ty
            )));
        }
        // Haskell `Proof.hs:3995-4003` (`R17-G6-P2-7`): `DefineTyped` (`Let S : Set = ...`)
        // introduces ONLY `S = body` without emitting an extra `Sep`/`Repl` membership biconditional.
        self.check_define_step_with_mode(
            marker,
            ctx,
            scope,
            goal,
            var.name_key(),
            Some(var.location()),
            rhs_struct,
            rhs,
            rest,
            auto_imports,
            DefineHypMode::EqOnly,
            saved_contra,
            saved_ind_boundary,
            saved_leading_var,
        )
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_define_function_step<'p>(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        scope: &mut ElaborationScope,
        goal: &ScopedCheckedCore<GlobalId>,
        f_var: &felix_syntax::VarSymbol,
        arg_var: &felix_syntax::VarSymbol,
        body_expr: &felix_syntax::Expr,
        arg_var2: &felix_syntax::VarSymbol,
        dom_expr: &felix_syntax::Expr,
        rest: &'p Proof,
        auto_imports: &mut ProofImports,
        saved_contra: bool,
        saved_ind_boundary: InductionBoundary,
        saved_leading_var: Option<String>,
    ) -> Result<StepDispatch<'p>, CheckingError> {
        let env = self.elab_env();
        if arg_var.name_key() != arg_var2.name_key() {
            return Err(CheckingError::ProofStepMismatch(format!(
                "local function domain binder `{}` does not match parameter `{}`",
                arg_var2.name_key(),
                arg_var.name_key()
            )));
        }
        if f_var.name_key() == arg_var.name_key() {
            return Err(CheckingError::ProofStepMismatch(format!(
                "local function name `{}` cannot be the same as its parameter",
                f_var.name_key()
            )));
        }
        let dom = elaborate_expr_checked_with_env(
            &self.closure,
            ctx.global_typing(),
            scope,
            dom_expr,
            env,
        )
        .map_err(CheckingError::Elaboration)?;
        self.verify_pending_recursion_preconditions_in_ctx(ctx)?;
        let dom = crate::elaboration::membership_domain(scope, dom.term().clone(), self.elab_env())
            .map_err(CheckingError::Elaboration)?;
        let ctx_arg = ctx.extend_binder(CoreType::Set);
        scope
            .try_push_located(
                arg_var.name_key(),
                CoreType::Set,
                Some(arg_var.location()),
                self.elab_env(),
            )
            .map_err(CheckingError::Elaboration)?;
        let body_res = elaborate_expr_checked_with_env(
            &self.closure,
            ctx_arg.global_typing(),
            scope,
            body_expr,
            self.elab_env(),
        );
        scope.pop();
        let body = body_res.map_err(CheckingError::Elaboration)?;
        self.verify_pending_recursion_preconditions_in_ctx(&ctx_arg)?;
        let pair = CanonicalTerm::app(
            CanonicalTerm::app(
                CanonicalTerm::Intrinsic(CoreIntrinsicTag::OrderedPair),
                CanonicalTerm::Bound(0),
            ),
            body.term().clone(),
        );
        let repl = CanonicalTerm::app(
            CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::Repl), dom),
            CanonicalTerm::lam(CoreType::Set, pair),
        );
        crate::structure_soundness::check_canonical_structure_soundness(
            &self.closure,
            scope,
            &repl,
            self.elab_env(),
        )
        .map_err(CheckingError::Elaboration)?;
        let rhs = ctx
            .scoped_term(&repl)
            .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
        // Haskell `Proof.hs:4009-4067` (`R17-G6-P2-7`): `DefineFunction` (`Define f(x) = e(x) for x ∈ D.`)
        // introduces ONLY the replacement membership characteristic `∀z. z ∈ f ↔ ∃x ∈ D. z = (x, e(x))`
        // without leaking `f = Repl(...)` or registering `f` as a local definition alias.
        self.check_define_step_with_mode(
            marker,
            ctx,
            scope,
            goal,
            f_var.name_key(),
            Some(f_var.location()),
            None,
            rhs,
            rest,
            auto_imports,
            DefineHypMode::SetCompMemOnly,
            saved_contra,
            saved_ind_boundary,
            saved_leading_var,
        )
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_define_function_local_step(
        &mut self,
        _marker: &str,
        _ctx: &ProofContext<GlobalId>,
        _scope: &mut ElaborationScope,
        _goal: &ScopedCheckedCore<GlobalId>,
        _f_var: &felix_syntax::VarSymbol,
        _arg_var: &felix_syntax::VarSymbol,
        _dom_expr: &felix_syntax::Expr,
        _target_var: &felix_syntax::VarSymbol,
        _rule_var: &felix_syntax::VarSymbol,
        _branches: &[(felix_syntax::Expr, felix_syntax::Formula)],
        _rest: &Proof,
        _auto_imports: &mut ProofImports,
    ) -> Result<BuiltProof<GlobalId>, CheckingError> {
        // Haskell `Proof.hs:4009-4116` (`ProofUnsupportedStep`, `R14-G6-P1-6`):
        // piecewise local function definitions (`\begin{cases}`) are unsupported in proofs.
        Err(CheckingError::ProofStepMismatch(
            "piecewise local function definitions are unsupported".into(),
        ))
    }

    #[allow(clippy::too_many_arguments)]
    fn check_define_step_with_mode<'p>(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        scope: &mut ElaborationScope,
        goal: &ScopedCheckedCore<GlobalId>,
        var_name: String,
        var_loc: Option<&felix_syntax::Location>,
        struct_marker: Option<String>,
        rhs: ScopedCheckedCore<GlobalId>,
        rest: &'p Proof,
        auto_imports: &mut ProofImports,
        hyp_mode: DefineHypMode,
        saved_contra: bool,
        saved_ind_boundary: InductionBoundary,
        saved_leading_var: Option<String>,
    ) -> Result<StepDispatch<'p>, CheckingError> {
        let rel_func_proofs =
            self.discharge_pending_relational_obligations_in_ctx(marker, ctx, auto_imports)?;
        let ty = rhs.core_type().clone();
        let ctx_v = ctx.extend_binder(ty.clone());
        let goal_w = felix_core::weaken_checked_scoped_core(ty.clone(), goal);

        let var_term = ctx_v
            .scoped_term(&CanonicalTerm::Bound(0))
            .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
        let rhs_w = felix_core::weaken_checked_scoped_core(ty.clone(), &rhs);
        let eq_hyp = felix_core::equal_scoped_core(&var_term, &rhs_w).ok_or_else(|| {
            CheckingError::ProofStepMismatch("Define equality type mismatch".into())
        })?;
        let ctx_eq = ctx_v.extend_hypothesis(eq_hyp.clone());
        let eq_hyp_pos = ctx_eq.hypotheses().len() - 1;
        let saved_local_defs = self.local_def_hyp_positions.len();
        let saved_abbr_hyps = self.expanded_abbr_hyp_positions.len();
        let saved_owners = scope.struct_owners_len();
        let saved_guards = scope.active_guards_len();

        let rhs_is_raw_record = struct_marker.is_some()
            || crate::record_proofs::recognize_record_aggregate(rhs.term()).is_some_and(|es| {
                !es.is_empty()
                    && es.iter().all(|(sel, _)| {
                        self.structures
                            .field_resources
                            .values()
                            .any(|res| res.selector_id == *sel)
                    })
            })
            || crate::elaboration::recognize_canonical_record_reduct(rhs.term()).is_some_and(
                |(_, sels)| {
                    !sels.is_empty()
                        && sels.iter().all(|sel| {
                            self.structures
                                .field_resources
                                .values()
                                .any(|res| res.selector_id == *sel)
                        })
                },
            );
        if hyp_mode != DefineHypMode::EqOnly && ty == CoreType::Set && !rhs_is_raw_record {
            if let Some((mem_hyp, ax_proof_in_ctx)) = Self::build_set_comprehension_define_hyp(
                ctx,
                &ctx_v,
                &rhs,
                &rel_func_proofs,
                auto_imports,
            ) {
                if hyp_mode == DefineHypMode::SetCompMemOnly {
                    let ctx_mem = ctx_v.extend_hypothesis(mem_hyp.clone());
                    let mem_hyp_pos = ctx_mem.hypotheses().len() - 1;
                    scope
                        .try_push_located(var_name, ty.clone(), var_loc, self.elab_env())
                        .map_err(CheckingError::Elaboration)?;
                    scope.push_guard(mem_hyp.term().clone());
                    self.local_def_hyp_positions.push(mem_hyp_pos);
                    return Ok(StepDispatch::Tail {
                        next_ctx: ctx_mem,
                        next_goal: goal_w,
                        next_proof: rest,
                        frame: Box::new(ProofContFrame {
                            parent_ctx: ctx.clone(),
                            pop_scope_var: true,
                            saved_guards,
                            saved_owners,
                            saved_local_defs,
                            saved_abbr_hyps,
                            saved_contra,
                            saved_ind_boundary,
                            saved_leading_var,
                            saved_body_abbrs: None,
                            saved_body_goal: None,
                            wrap: ProofContWrap::DefineSetCompMemOnly {
                                ty,
                                rhs,
                                mem_hyp,
                                ax_proof_in_ctx,
                            },
                        }),
                    });
                }
                let ctx_both = ctx_eq.extend_hypothesis(mem_hyp.clone());
                let mem_hyp_pos = ctx_both.hypotheses().len() - 1;
                if let Some(sm) = struct_marker {
                    scope
                        .try_push_struct_alias_located(var_name, sm, var_loc, self.elab_env())
                        .map_err(CheckingError::Elaboration)?;
                } else {
                    scope
                        .try_push_located(var_name, ty.clone(), var_loc, self.elab_env())
                        .map_err(CheckingError::Elaboration)?;
                }
                scope.push_guard(eq_hyp.term().clone());
                scope.push_guard(mem_hyp.term().clone());
                self.local_def_hyp_positions.push(eq_hyp_pos);
                self.local_def_hyp_positions.push(mem_hyp_pos);
                return Ok(StepDispatch::Tail {
                    next_ctx: ctx_both,
                    next_goal: goal_w,
                    next_proof: rest,
                    frame: Box::new(ProofContFrame {
                        parent_ctx: ctx.clone(),
                        pop_scope_var: true,
                        saved_guards,
                        saved_owners,
                        saved_local_defs,
                        saved_abbr_hyps,
                        saved_contra,
                        saved_ind_boundary,
                        saved_leading_var,
                        saved_body_abbrs: None,
                        saved_body_goal: None,
                        wrap: ProofContWrap::DefineSetCompBoth {
                            ty,
                            rhs,
                            eq_hyp,
                            mem_hyp,
                            ax_proof_in_ctx,
                        },
                    }),
                });
            }
        }

        if let Some(sm) = struct_marker {
            scope
                .try_push_struct_alias_located(var_name, sm, var_loc, self.elab_env())
                .map_err(CheckingError::Elaboration)?;
        } else {
            scope
                .try_push_located(var_name, ty.clone(), var_loc, self.elab_env())
                .map_err(CheckingError::Elaboration)?;
        }
        scope.push_guard(eq_hyp.term().clone());
        self.local_def_hyp_positions.push(eq_hyp_pos);
        Ok(StepDispatch::Tail {
            next_ctx: ctx_eq,
            next_goal: goal_w,
            next_proof: rest,
            frame: Box::new(ProofContFrame {
                parent_ctx: ctx.clone(),
                pop_scope_var: true,
                saved_guards,
                saved_owners,
                saved_local_defs,
                saved_abbr_hyps,
                saved_contra,
                saved_ind_boundary,
                saved_leading_var,
                saved_body_abbrs: None,
                saved_body_goal: None,
                wrap: ProofContWrap::DefineEqOnly { ty, rhs, eq_hyp },
            }),
        })
    }

    fn build_set_comprehension_define_hyp(
        ctx: &ProofContext<GlobalId>,
        ctx_v: &ProofContext<GlobalId>,
        rhs: &ScopedCheckedCore<GlobalId>,
        rel_func_proofs: &[BuiltProof<GlobalId>],
        auto_imports: &mut ProofImports,
    ) -> Option<(ScopedCheckedCore<GlobalId>, BuiltProof<GlobalId>)> {
        // Relational replacement `Repl(Sep(D, λx. ∃y. R(x, y)), λx. Select(λy. R(x, y)))`:
        // derive the pure-FOF membership biconditional `∀w. (w ∈ v) = (∃x. x ∈ D ∧ R(x, w))`
        // directly inside `felix_kernel` from the discharged functionality proof.
        if let Some(func_pf) = rel_func_proofs.first() {
            if let Ok(Some(pf)) =
                crate::set_construction::prove_local_relational_replacement_membership(
                    ctx,
                    rhs.term(),
                    func_pf.clone(),
                    auto_imports.selection(CoreType::Set),
                )
            {
                if let CanonicalTerm::Forall(CoreType::Set, body) = pf.statement().term() {
                    if let CanonicalTerm::Eq(CoreType::Prop, _, rhs_fof) = body.as_ref() {
                        let lhs_v = CanonicalTerm::app(
                            CanonicalTerm::app(
                                CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                                CanonicalTerm::Bound(0),
                            ),
                            CanonicalTerm::Bound(1),
                        );
                        let rhs_under_vz = felix_core::shift_canonical(1, 1, rhs_fof);
                        let mem_term = CanonicalTerm::forall(
                            CoreType::Set,
                            CanonicalTerm::eq_term(CoreType::Prop, lhs_v, rhs_under_vz),
                        );
                        if let Ok(mem_hyp) = ctx_v.scoped_term(&mem_term) {
                            return Some((mem_hyp, pf));
                        }
                    }
                }
            }
        }
        // Multi-bound replacement comprehension or indexed family union:
        // `FamilyUnion(Repl(D_1, λx_1. ... Repl(D_k, λx_k. V)))` or `FamilyUnion(Repl(D, λx. V(x)))`.
        if let Some(Ok(pf)) =
            crate::set_construction::prove_local_nested_repl_mem_iff(ctx, rhs.term()).or_else(
                || crate::set_construction::prove_local_finite_set_mem_iff(ctx, rhs.term()),
            )
        {
            if let CanonicalTerm::Forall(CoreType::Set, body) = pf.statement().term() {
                if let CanonicalTerm::Eq(CoreType::Prop, _, rhs_fof) = body.as_ref() {
                    let lhs_v = CanonicalTerm::app(
                        CanonicalTerm::app(
                            CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                            CanonicalTerm::Bound(0),
                        ),
                        CanonicalTerm::Bound(1),
                    );
                    let rhs_under_vz = felix_core::shift_canonical(1, 1, rhs_fof);
                    let mem_term = CanonicalTerm::forall(
                        CoreType::Set,
                        CanonicalTerm::eq_term(CoreType::Prop, lhs_v, rhs_under_vz),
                    );
                    if let Ok(mem_hyp) = ctx_v.scoped_term(&mem_term) {
                        return Some((mem_hyp, pf));
                    }
                }
            }
        }
        let CanonicalTerm::App(head_and_dom, lam_term) = rhs.term() else {
            return None;
        };
        let CanonicalTerm::App(intr, dom_term) = head_and_dom.as_ref() else {
            return None;
        };
        let CanonicalTerm::Intrinsic(tag) = intr.as_ref() else {
            return None;
        };
        let CanonicalTerm::Lam(CoreType::Set, lam_body) = lam_term.as_ref() else {
            return None;
        };
        match tag {
            CoreIntrinsicTag::Sep => {
                let dom_scoped = ctx.scoped_term(dom_term).ok()?;
                let pred_scoped = ctx.scoped_term(lam_term).ok()?;
                let dom_under_vx = felix_core::shift_canonical(2, 0, dom_term);
                let pred_under_vx = felix_core::shift_canonical(1, 1, lam_body);
                let lhs = CanonicalTerm::app(
                    CanonicalTerm::app(
                        CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                        CanonicalTerm::Bound(0),
                    ),
                    CanonicalTerm::Bound(1),
                );
                let rhs_mem = CanonicalTerm::app(
                    CanonicalTerm::app(
                        CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                        CanonicalTerm::Bound(0),
                    ),
                    dom_under_vx,
                );
                let iff_body = CanonicalTerm::eq_term(
                    CoreType::Prop,
                    lhs,
                    CanonicalTerm::and(rhs_mem, pred_under_vx),
                );
                let mem_term = CanonicalTerm::forall(CoreType::Set, iff_body);
                let mem_hyp = ctx_v.scoped_term(&mem_term).ok()?;
                let p0 = felix_kernel::foundation_proof(
                    ctx,
                    FoundationAxiomTag::SeparationCharacteristic,
                );
                let p1 = forall_elimination_proof(p0, dom_scoped).ok()?;
                let p2 = forall_elimination_proof(p1, pred_scoped).ok()?;
                Some((mem_hyp, p2))
            }
            CoreIntrinsicTag::Repl => {
                let dom_scoped = ctx.scoped_term(dom_term).ok()?;
                let func_scoped = ctx.scoped_term(lam_term).ok()?;
                let dom_under_vie = felix_core::shift_canonical(3, 0, dom_term);
                let fn_under_vie = felix_core::shift_canonical(2, 1, lam_body);
                let lhs = CanonicalTerm::app(
                    CanonicalTerm::app(
                        CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                        CanonicalTerm::Bound(0),
                    ),
                    CanonicalTerm::Bound(1),
                );
                let elem_in_dom = CanonicalTerm::app(
                    CanonicalTerm::app(
                        CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                        CanonicalTerm::Bound(0),
                    ),
                    dom_under_vie,
                );
                let img_eq =
                    CanonicalTerm::eq_term(CoreType::Set, CanonicalTerm::Bound(1), fn_under_vie);
                let rhs_ex =
                    CanonicalTerm::exists(CoreType::Set, CanonicalTerm::and(elem_in_dom, img_eq));
                let mem_term = CanonicalTerm::forall(
                    CoreType::Set,
                    CanonicalTerm::eq_term(CoreType::Prop, lhs, rhs_ex),
                );
                let mem_hyp = ctx_v.scoped_term(&mem_term).ok()?;
                let p0 = felix_kernel::foundation_proof(
                    ctx,
                    FoundationAxiomTag::ReplacementCharacteristic,
                );
                let p1 = forall_elimination_proof(p0, dom_scoped).ok()?;
                let p2 = forall_elimination_proof(p1, func_scoped).ok()?;
                Some((mem_hyp, p2))
            }
            _ => None,
        }
    }
}

#[cfg(test)]
#[test]
fn local_set_characteristics_replay_without_anonymous_axioms() {
    use crate::kernel_helpers::{empty, repl, sep};
    let driver = ModuleDriver::new();
    let ctx = ProofContext::root(driver.foundation.clone(), driver.closure.global_typing());
    let ctx_v = ctx.extend_binder(CoreType::Set);
    for rhs in [
        sep(
            empty(),
            CanonicalTerm::lam(CoreType::Set, CanonicalTerm::Truth),
        ),
        repl(
            empty(),
            CanonicalTerm::lam(CoreType::Set, CanonicalTerm::Bound(0)),
        ),
    ] {
        let rhs = ctx.scoped_term(&rhs).unwrap();
        let mut imports = ProofImports::default();
        let (_, proof) =
            ModuleDriver::build_set_comprehension_define_hyp(&ctx, &ctx_v, &rhs, &[], &mut imports)
                .unwrap();
        assert!(imports.is_empty());
        crate::record_proofs::replay_checked_proof(&ctx, &[], &proof).unwrap();
    }
}
