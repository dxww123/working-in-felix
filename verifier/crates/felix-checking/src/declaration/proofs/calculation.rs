//! Compose equality and relation chains in ordinary and quantified calculations.

use super::*;

use crate::elaboration::{elaborate_calculation_link, elaborate_chain_operand};

#[cfg(test)]
mod tests;

struct ProvedRelation {
    lhs: CanonicalTerm<GlobalId>,
    relator: CanonicalTerm<GlobalId>,
    proof: BuiltProof<GlobalId>,
}

impl ProvedRelation {
    /// An abbreviation may ignore, reverse, or transform an endpoint. An
    /// equality in its *result* need not identify the written operands.
    fn is_equality(&self) -> bool {
        let CanonicalTerm::Lam(a, inner) = &self.relator else {
            return false;
        };
        let CanonicalTerm::Lam(b, body) = inner.as_ref() else {
            return false;
        };
        matches!(body.as_ref(), CanonicalTerm::Eq(ty, l, r)
            if a == ty && b == ty && **l == CanonicalTerm::Bound(1) && **r == CanonicalTerm::Bound(0))
    }

    fn transport(
        self,
        ctx: &ProofContext<GlobalId>,
        next: Self,
        rhs: &CanonicalTerm<GlobalId>,
    ) -> Result<Self, CheckingError> {
        if self.is_equality() && next.is_equality() {
            return Ok(Self {
                lhs: self.lhs,
                relator: self.relator,
                proof: ModuleDriver::compose_equality_pair(ctx, self.proof, next.proof)?,
            });
        }
        // Leibniz substitution in a single known predicate, without proof
        // search. No displayed link becomes an assumption in the source scope.
        let mut rec = felix_solver::ProofReconstructor::new(ctx, &[], 0, 32);
        let err = |e| CheckingError::ProofStepMismatch(format!("equality transport: {e:?}"));
        let lift = |t| felix_core::shift_canonical(1, 0, t);
        let variable = CanonicalTerm::Bound(0);
        let (relator, relation, equality, left, right) = if self.is_equality() {
            (
                next.relator,
                next.proof,
                rec.prove_symm(self.proof).map_err(err)?,
                variable,
                lift(rhs),
            )
        } else {
            (
                self.relator,
                self.proof,
                next.proof,
                lift(&self.lhs),
                variable,
            )
        };
        let invalid =
            || CheckingError::ProofStepMismatch("expected binary calculation relation".into());
        let predicate = apply_binary_relator(&lift(&relator), &left, &right).ok_or_else(invalid)?;
        let conclusion = apply_binary_relator(&relator, &self.lhs, rhs).ok_or_else(invalid)?;
        let proof = rec
            .prove_subst_eq_in(ctx, relation, equality, &predicate, &conclusion)
            .map_err(err)?;
        Ok(Self {
            lhs: self.lhs,
            relator,
            proof,
        })
    }
}

impl ModuleDriver {
    pub(in crate::declaration) fn compose_equality_pair(
        ctx: &ProofContext<GlobalId>,
        p_ab: BuiltProof<GlobalId>,
        p_bc: BuiltProof<GlobalId>,
    ) -> Result<BuiltProof<GlobalId>, CheckingError> {
        let (ty, a, _) = felix_core::split_scoped_equality(p_ab.statement())
            .ok_or_else(|| CheckingError::ProofStepMismatch("expected equality lhs".into()))?;
        let (_, _, c) = felix_core::split_scoped_equality(p_bc.statement())
            .ok_or_else(|| CheckingError::ProofStepMismatch("expected equality rhs".into()))?;
        let pred_term = CanonicalTerm::lam(
            ty.clone(),
            CanonicalTerm::eq_term(
                ty,
                felix_core::shift_canonical(1, 0, a.term()),
                CanonicalTerm::Bound(0),
            ),
        );
        let pred_scoped = ctx
            .scoped_term(&pred_term)
            .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
        let refl_pred = equality_reflexivity_proof(pred_scoped)
            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
        let cong = equality_congruence_application_proof(refl_pred, p_bc)
            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
        let a_eq_c = felix_core::equal_scoped_core(&a, &c)
            .ok_or_else(|| CheckingError::ProofStepMismatch("equality target mismatch".into()))?;
        let target_eq = felix_core::equal_scoped_core(p_ab.statement(), &a_eq_c)
            .ok_or_else(|| CheckingError::ProofStepMismatch("conversion eq mismatch".into()))?;
        let conv = conversion_proof(ctx, cong, target_eq)
            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
        equality_modus_ponens_proof(conv, p_ab)
            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))
    }

    /// The prefix, if present, is already open. Every edge and every
    /// composition premise sees exactly this context, never a preceding edge.
    fn prove_calc_body(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        scope: &mut ElaborationScope,
        calc: &felix_syntax::Calc,
        auto_imports: &mut ProofImports,
    ) -> Result<Option<BuiltProof<GlobalId>>, CheckingError> {
        self.proof_trace.binders(scope);
        let gt = ctx.global_typing();
        match calc {
            felix_syntax::Calc::Biconditionals(first, links) => {
                if links.is_empty() {
                    return Ok(None);
                }
                let mut previous = elaborate_stmt_checked_with_env(
                    &self.closure,
                    gt,
                    scope,
                    &felix_syntax::Stmt::Formula(first.clone()),
                    self.elab_env(),
                )
                .map_err(CheckingError::Elaboration)?;
                self.verify_pending_recursion_preconditions_in_ctx(ctx)?;
                let mut accumulated = None;
                for (edge, (formula, just)) in links.iter().enumerate() {
                    self.proof_trace.calc_iff(edge, formula);
                    let next = elaborate_stmt_checked_with_env(
                        &self.closure,
                        gt,
                        scope,
                        &felix_syntax::Stmt::Formula(formula.clone()),
                        self.elab_env(),
                    )
                    .map_err(CheckingError::Elaboration)?;
                    self.verify_pending_recursion_preconditions_in_ctx(ctx)?;
                    let target =
                        felix_core::equal_scoped_core(&previous, &next).ok_or_else(|| {
                            CheckingError::ProofStepMismatch("Calc biconditional non-Prop".into())
                        })?;
                    let step = self.discharge_step(marker, ctx, &target, just, auto_imports)?;
                    accumulated = Some(match accumulated {
                        None => step,
                        Some(proof) => Self::compose_equality_pair(ctx, proof, step)?,
                    });
                    previous = next;
                }
                Ok(accumulated)
            }
            felix_syntax::Calc::RelationCalculation(first, links) => {
                if links.is_empty() {
                    return Ok(None);
                }
                self.proof_trace.calc_edge(0, links);
                let mut left =
                    elaborate_chain_operand(&self.closure, scope, first, self.elab_env())
                        .map_err(CheckingError::Elaboration)?;
                let mut accumulated: Option<ProvedRelation> = None;
                for (edge, link) in links.iter().enumerate() {
                    self.proof_trace.calc_edge(edge, links);
                    let right =
                        elaborate_chain_operand(&self.closure, scope, &link.rhs, self.elab_env())
                            .map_err(CheckingError::Elaboration)?;
                    let resolved = elaborate_calculation_link(
                        &self.closure,
                        gt,
                        scope,
                        &left,
                        &right,
                        link,
                        self.elab_env(),
                    )
                    .map_err(CheckingError::Elaboration)?;
                    self.verify_pending_recursion_preconditions_in_ctx(ctx)?;
                    let proof = self.discharge_step(
                        marker,
                        ctx,
                        &resolved.proposition,
                        &link.justification,
                        auto_imports,
                    )?;
                    let step = ProvedRelation {
                        lhs: resolved.left,
                        relator: resolved.relator,
                        proof,
                    };
                    accumulated = Some(match accumulated {
                        None => step,
                        Some(prev) if prev.is_equality() || step.is_equality() => {
                            let result = prev.transport(ctx, step, &resolved.right)?;
                            self.bump_step_count("kernel:CalcEq");
                            result
                        }
                        Some(prev) => {
                            self.compose_by_law(ctx, prev, step, &resolved.right, auto_imports)?
                        }
                    });
                    left = right;
                }
                Ok(accumulated.map(|chain| chain.proof))
            }
        }
    }

    fn compose_by_law(
        &mut self,
        ctx: &ProofContext<GlobalId>,
        prev: ProvedRelation,
        step: ProvedRelation,
        rhs: &CanonicalTerm<GlobalId>,
        auto_imports: &mut ProofImports,
    ) -> Result<ProvedRelation, CheckingError> {
        let mut matches = self
            .visible_compositions()
            .into_iter()
            .filter_map(|marker| {
                let fact = self.facts.get(&marker.0)?;
                let law = compile_composition_law(fact.term())?;
                let (subst, result) = instantiate_composition_law_relators(
                    &law,
                    &prev.relator,
                    &step.relator,
                    &prev.lhs,
                    &step.lhs,
                    rhs,
                )?;
                Some((marker.0.clone(), fact.clone(), subst, result))
            });
        let (law_marker, law_fact, subst, relator) = matches.next().ok_or_else(|| {
            CheckingError::ProofStepMismatch(
                "no composition theorem is registered for calculation links".into(),
            )
        })?;
        if matches.next().is_some() {
            return Err(CheckingError::ProofStepMismatch(
                "ambiguous composition theorems match calculation links".into(),
            ));
        }
        let snap = self.snapshot_speculative_proof_state(auto_imports.len());
        let result = (|| {
            let ix = auto_imports.intern(self.selected_fact(&law_marker, &law_fact));
            let mut pf = felix_kernel::imported_proof(ctx, ix, &law_fact);
            for arg in subst {
                let arg_sc = ctx
                    .scoped_term(&arg)
                    .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
                pf = forall_elimination_proof(pf, arg_sc).map_err(|e| {
                    CheckingError::ProofStepMismatch(format!(
                        "composition law instantiation failed: {e:?}"
                    ))
                })?;
            }
            let mut guard_scs = Vec::new();
            let mut cur_stmt = pf.statement().clone();
            while let Some((prem_sc, rest_sc)) = open_scoped_implication(&cur_stmt) {
                guard_scs.push(prem_sc);
                cur_stmt = rest_sc;
            }
            if guard_scs.is_empty() {
                return Err(CheckingError::ProofStepMismatch(
                    "composition law missing link conjunction premise".into(),
                ));
            }
            let _links_prem = guard_scs.pop();
            for g_sc in guard_scs {
                let g_pf = self
                    .prove_notion(&self.notions, ctx, &g_sc, auto_imports)
                    .ok_or_else(|| {
                        CheckingError::ProofStepMismatch(
                            "composition theorem side condition could not be discharged by notion"
                                .into(),
                        )
                    })?;
                pf = implication_elimination_proof(pf, g_pf).map_err(|e| {
                    CheckingError::ProofStepMismatch(format!(
                        "composition side condition elimination failed: {e:?}"
                    ))
                })?;
            }
            let conj_pf = felix_kernel::conjunction_introduction_proof(prev.proof, step.proof)
                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
            pf = implication_elimination_proof(pf, conj_pf).map_err(|e| {
                CheckingError::ProofStepMismatch(format!(
                    "composition link conjunction elimination failed: {e:?}"
                ))
            })?;
            Ok(ProvedRelation {
                lhs: prev.lhs,
                relator,
                proof: pf,
            })
        })();
        if result.is_err() {
            self.restore_speculative_proof_state(auto_imports, snap);
        }
        result
    }

    /// Prove a quantified `align*` calculation matching Haskell `Proof.prepareCalculation`
    /// (`Proof.hs:5056-5115`): bind all `vars` universally prenex around a single
    /// conjunctive guard implication `(bound_guards ∧ such_that) → calc_conclusion`
    /// (omitting the implication when the guard is `Truth`).
    #[allow(clippy::too_many_arguments)]
    fn prove_quantified_calc_telescope(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        scope: &mut ElaborationScope,
        vars: &[felix_syntax::VarSymbol],
        total_vars: usize,
        outer_bound: Option<&crate::elaboration::PreparedOuterBound>,
        such_that: Option<&felix_syntax::Stmt>,
        calc: &felix_syntax::Calc,
        auto_imports: &mut ProofImports,
    ) -> Result<Option<BuiltProof<GlobalId>>, CheckingError> {
        if let Some((first, rest)) = vars.split_first() {
            let vname = first.name_key();
            let ctx_v = ctx.extend_binder(CoreType::Set);
            scope
                .try_push_located(
                    vname,
                    CoreType::Set,
                    Some(first.location()),
                    self.elab_env(),
                )
                .map_err(CheckingError::Elaboration)?;
            let inner_res = self.prove_quantified_calc_telescope(
                marker,
                &ctx_v,
                scope,
                rest,
                total_vars,
                outer_bound,
                such_that,
                calc,
                auto_imports,
            );
            scope.pop();
            let Some(inner_p) = inner_res? else {
                return Ok(None);
            };
            let fa_p = forall_introduction_proof(ctx, CoreType::Set, inner_p)
                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
            return Ok(Some(fa_p));
        }

        let mut guard_parts = Vec::new();
        if let Some(prepared_bound) = outer_bound {
            for i in 0..total_vars {
                let subj = CanonicalTerm::Bound(total_vars - 1 - i);
                let g = crate::elaboration::apply_prepared_bound_checked(
                    &self.closure,
                    ctx.global_typing(),
                    scope,
                    prepared_bound,
                    total_vars,
                    subj,
                    self.elab_env(),
                )
                .map_err(CheckingError::Elaboration)?;
                self.verify_pending_recursion_preconditions_in_ctx(ctx)?;
                guard_parts.push(g.term().clone());
            }
        }
        if let Some(st) = such_that {
            // Only the checked bounds are in scope while forming the condition.
            // The body below still receives one implication with the full guard.
            let guard;
            let condition_scope: &mut ElaborationScope = if guard_parts.is_empty() {
                scope
            } else {
                let bounds = CanonicalTerm::conjunction(guard_parts.clone());
                guard = self.enter_asserted_hypothesis_scope(scope, None, &bounds)?;
                guard.scope
            };
            let s = elaborate_stmt_checked_with_env(
                &self.closure,
                ctx.global_typing(),
                condition_scope,
                st,
                self.elab_env(),
            )
            .map_err(CheckingError::Elaboration)?;
            guard_parts.push(s.term().clone());
        }
        self.verify_pending_recursion_preconditions_in_ctx(ctx)?;
        let guard_term = CanonicalTerm::conjunction(guard_parts);
        if guard_term != CanonicalTerm::Truth {
            let guard_scoped = ctx
                .scoped_term(&guard_term)
                .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
            let ctx_guarded = ctx.extend_hypothesis(guard_scoped.clone());
            let Some(body_p) = ({
                let guard =
                    self.enter_asserted_hypothesis_scope(scope, such_that, guard_scoped.term())?;
                self.prove_calc_body(marker, &ctx_guarded, guard.scope, calc, auto_imports)?
            }) else {
                return Ok(None);
            };
            let imp_p = implication_introduction_proof(guard_scoped, body_p)
                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
            Ok(Some(imp_p))
        } else {
            self.prove_calc_body(marker, ctx, scope, calc, auto_imports)
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_calc_step(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        scope: &mut ElaborationScope,
        goal: &ScopedCheckedCore<GlobalId>,
        opt_quant: Option<&felix_syntax::CalcQuantifier>,
        calc: &felix_syntax::Calc,
        rest: &Proof,
        auto_imports: &mut ProofImports,
    ) -> Result<BuiltProof<GlobalId>, CheckingError> {
        let proof = if let Some(quant) = opt_quant {
            let var_names: Vec<String> = quant.vars.iter().map(|v| v.name_key()).collect();
            let outer_bound = crate::elaboration::prepare_outer_bound(
                &self.closure,
                scope,
                &var_names,
                &quant.bound,
                None,
                self.elab_env(),
            )
            .map_err(CheckingError::Elaboration)?;
            self.verify_pending_recursion_preconditions_in_ctx(ctx)?;
            self.prove_quantified_calc_telescope(
                marker,
                ctx,
                scope,
                &quant.vars,
                quant.vars.len(),
                outer_bound.as_ref(),
                quant.such_that.as_deref(),
                calc,
                auto_imports,
            )?
        } else {
            self.prove_calc_body(marker, ctx, scope, calc, auto_imports)?
        };
        let Some(proof) = proof else {
            return self.check_proof_step(marker, ctx, scope, goal, rest, auto_imports);
        };
        let statement = proof.statement().clone();
        let extended = ctx.extend_hypothesis(statement.clone());
        let continuation = {
            let guard = self.enter_asserted_hypothesis_scope(scope, None, statement.term())?;
            self.check_proof_step(marker, &extended, guard.scope, goal, rest, auto_imports)?
        };
        let imp = implication_introduction_proof(statement, continuation)
            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
        implication_elimination_proof(imp, proof)
            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))
    }
}
