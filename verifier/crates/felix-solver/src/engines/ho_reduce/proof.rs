use super::*;

// ---------------------------------------------------------------------------
// ND proof wrapper stack for unwinding back to `(problem.ctx, problem.goal)`
// ---------------------------------------------------------------------------

pub(super) enum HoWrapper<G> {
    ForallIntro {
        outer_ctx: ProofContext<G>,
        ty: CoreType,
    },
    ImpIntro {
        premise: ScopedCheckedCore<G>,
    },
    NotIntro {
        outer_ctx: ProofContext<G>,
        premise: ScopedCheckedCore<G>,
    },
    ExistsElim {
        outer_ctx: ProofContext<G>,
        hyp_ix: usize,
        body: ScopedCheckedCore<G>,
        goal_before: ScopedCheckedCore<G>,
    },
    ExistsElimPremise {
        outer_ctx: ProofContext<G>,
        prem_ix: usize,
        body: ScopedCheckedCore<G>,
        goal_before: ScopedCheckedCore<G>,
    },
    AndUnpack {
        outer_ctx: ProofContext<G>,
        hyp_ix: usize,
        left: ScopedCheckedCore<G>,
        right: ScopedCheckedCore<G>,
        is_classical: bool,
    },
    ConvertGoal {
        outer_ctx: ProofContext<G>,
        target_goal: ScopedCheckedCore<G>,
    },
    RewriteGoal {
        outer_ctx: ProofContext<G>,
        orig_goal: CanonicalTerm<G>,
        eq_symm_pf: BuiltProof<G>,
        pred_body: CanonicalTerm<G>,
    },
    CutLemma {
        stmt: ScopedCheckedCore<G>,
        pf: BuiltProof<G>,
    },
}

pub(super) fn unwind_wrappers<G: Clone + Ord>(
    cur_pf: BuiltProof<G>,
    wrappers: Vec<HoWrapper<G>>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<BuiltProof<G>, ReconstructError> {
    unwind_wrappers_guarded(cur_pf, wrappers, None, rec)
}

pub(super) fn unwind_wrappers_guarded<G: Clone + Ord>(
    mut cur_pf: BuiltProof<G>,
    wrappers: Vec<HoWrapper<G>>,
    pre_leaf_nodes: Option<usize>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<BuiltProof<G>, ReconstructError> {
    let preserve_verified =
        pre_leaf_nodes.is_some_and(|n| n <= 256) && wrappers.len() <= 16;
    for w in wrappers.into_iter().rev() {
        cur_pf = match w {
            HoWrapper::ForallIntro { outer_ctx, ty } => {
                rec.prove_forall_intro_in(&outer_ctx, ty, cur_pf)?
            }
            HoWrapper::ImpIntro { premise } => rec.prove_imp_intro(premise, cur_pf)?,
            HoWrapper::NotIntro { outer_ctx, premise } => {
                rec.prove_not_intro_in(&outer_ctx, premise, cur_pf)?
            }
            HoWrapper::ExistsElim {
                outer_ctx,
                hyp_ix,
                body,
                goal_before,
            } => {
                let ex_pf = rec.use_hypothesis_in(&outer_ctx, hyp_ix)?;
                let body_imp = rec.prove_imp_intro(body, cur_pf)?;
                rec.prove_exists_elim_in(&outer_ctx, ex_pf, goal_before, body_imp)?
            }
            HoWrapper::ExistsElimPremise {
                outer_ctx,
                prem_ix,
                body,
                goal_before,
            } => {
                let ex_pf = rec.use_premise_in(&outer_ctx, prem_ix)?;
                let body_imp = rec.prove_imp_intro(body, cur_pf)?;
                rec.prove_exists_elim_in(&outer_ctx, ex_pf, goal_before, body_imp)?
            }
            HoWrapper::AndUnpack {
                outer_ctx,
                hyp_ix,
                left,
                right,
                is_classical,
            } => {
                let and_pf = rec.use_hypothesis_in(&outer_ctx, hyp_ix)?;
                let (l_pf, r_pf) = if is_classical {
                    (
                        rec.prove_classical_and_left_in(
                            &outer_ctx,
                            left.clone(),
                            right.term(),
                            and_pf.clone(),
                        )?,
                        rec.prove_classical_and_right_in(
                            &outer_ctx,
                            left.term(),
                            right.clone(),
                            and_pf,
                        )?,
                    )
                } else {
                    (
                        rec.prove_and_left(and_pf.clone())?,
                        rec.prove_and_right(and_pf)?,
                    )
                };
                let imp_r = rec.prove_imp_intro(right, cur_pf)?;
                let imp_l = rec.prove_imp_intro(left, imp_r)?;
                let step1 = rec.prove_imp_elim(imp_l, l_pf)?;
                rec.prove_imp_elim(step1, r_pf)?
            }
            HoWrapper::ConvertGoal {
                outer_ctx,
                target_goal,
            } => rec.prove_convert_in(&outer_ctx, cur_pf, &target_goal)?,
            HoWrapper::RewriteGoal {
                outer_ctx,
                orig_goal,
                eq_symm_pf,
                pred_body,
            } => rec.prove_subst_eq_in(&outer_ctx, cur_pf, eq_symm_pf, &pred_body, &orig_goal)?,
            HoWrapper::CutLemma { stmt, pf } => {
                let imp = rec.prove_imp_intro(stmt, cur_pf)?;
                rec.prove_cut_lemma_elim(imp, pf, preserve_verified)?
            }
        };
    }
    Ok(cur_pf)
}

// ---------------------------------------------------------------------------
// Fact source abstraction (premise or local hypothesis in `work_ctx`)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(in crate::engines) enum FactRef {
    Premise(usize),
    /// Hypothesis indexed from the bottom of the hypothesis stack (`hyps.len() - 1 - ix`),
    /// invariant under pushing new `CutLemma` hypotheses onto `work_ctx`.
    HypFromBottom(usize),
}

pub(super) fn hyp_ref<G: Clone + Ord>(ctx: &ProofContext<G>, ix: usize) -> FactRef {
    FactRef::HypFromBottom(ctx.hypotheses().len() - 1 - ix)
}

pub(super) fn materialize_fact<G: Clone + Ord>(
    src: FactRef,
    ctx: &ProofContext<G>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<BuiltProof<G>, ReconstructError> {
    match src {
        FactRef::Premise(ix) => rec.use_premise_in(ctx, ix),
        FactRef::HypFromBottom(bottom_ix) => {
            let len = ctx.hypotheses().len();
            let ix = len
                .checked_sub(1 + bottom_ix)
                .ok_or(ReconstructError::CoreCheck)?;
            rec.use_hypothesis_in(ctx, ix)
        }
    }
}

/// Instantiate `axiom` with `args` under `env_d` outer `Forall(Set, ...)` binders,
/// β-normalize the resulting body via `conversion_proof`, and close the `env_d` binders.
pub(super) fn prove_ho_instance<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    axiom: &HoAxiom<G>,
    env_d: usize,
    args: &[CanonicalTerm<G>],
    rec: &mut ProofReconstructor<'_, G>,
    budget: &mut BudgetTracker,
) -> Result<BuiltProof<G>, ReconstructError> {
    if args.len() != axiom.prefix_types.len() {
        return Err(ReconstructError::CoreCheck);
    }
    let mut ctx_stack = Vec::with_capacity(env_d + 1);
    ctx_stack.push(ctx.clone());
    for _ in 0..env_d {
        let next = ctx_stack.last().unwrap().extend_binder(CoreType::Set);
        ctx_stack.push(next);
    }
    let inner_ctx = ctx_stack.last().unwrap();

    let mut pf = materialize_fact(axiom.source, inner_ctx, rec)?;
    for (arg, expected_ty) in args.iter().zip(axiom.prefix_types.iter()) {
        let arg_sc = inner_ctx
            .scoped_term(arg)
            .map_err(|_| ReconstructError::CoreCheck)?;
        if arg_sc.core_type() != expected_ty {
            return Err(ReconstructError::CoreCheck);
        }
        pf = rec.prove_forall_elim(pf, arg_sc)?;
    }

    // β-normalize the instantiated formula!
    let raw_stmt = pf.statement().term().clone();
    let norm_stmt = beta_norm(&raw_stmt, budget);
    if norm_stmt != raw_stmt {
        let norm_sc = inner_ctx
            .scoped_term(&norm_stmt)
            .map_err(|_| ReconstructError::CoreCheck)?;
        pf = rec.prove_convert_in(inner_ctx, pf, &norm_sc)?;
    }

    for outer_ctx in ctx_stack[..env_d].iter().rev() {
        pf = rec.prove_forall_intro_in(outer_ctx, CoreType::Set, pf)?;
    }
    Ok(pf)
}

/// Parameterized HO-Only Projection: instantiate ONLY the non-`Set` prefix slots of
/// `axiom` with terms from `slot_vals` (which may mention `0..env_d` outer `Set` binders),
/// while keeping BOTH the `env_d` outer `Set` binders AND every `Set` prefix slot universally
/// quantified (`∀z_1..z_{env_d}:Set. ∀x_1..x_r:Set. β(body)`). Produces a 100% FOF-clausifiable hyp!
pub(super) fn prove_ho_only_instance<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    axiom: &HoAxiom<G>,
    env_d: usize,
    slot_vals: &[Option<CanonicalTerm<G>>],
    rec: &mut ProofReconstructor<'_, G>,
    budget: &mut BudgetTracker,
) -> Result<BuiltProof<G>, ReconstructError> {
    if slot_vals.len() != axiom.prefix_types.len() {
        return Err(ReconstructError::CoreCheck);
    }
    let set_slots: Vec<usize> = axiom
        .prefix_types
        .iter()
        .enumerate()
        .filter_map(|(i, ty)| (*ty == CoreType::Set && slot_vals[i].is_none()).then_some(i))
        .collect();
    if set_slots.is_empty() {
        return Err(ReconstructError::CoreCheck);
    }
    let num_set = set_slots.len();
    let total_binders = env_d + num_set;
    let mut ctx_stack = Vec::with_capacity(total_binders + 1);
    ctx_stack.push(ctx.clone());
    for _ in 0..total_binders {
        let next = ctx_stack.last().unwrap().extend_binder(CoreType::Set);
        ctx_stack.push(next);
    }
    let inner_ctx = ctx_stack.last().unwrap();

    let mut pf = materialize_fact(axiom.source, inner_ctx, rec)?;
    let mut set_pos = 0usize;
    for (slot, expected_ty) in axiom.prefix_types.iter().enumerate() {
        let arg_term = if let Some(val) = &slot_vals[slot] {
            if num_set == 0 {
                val.clone()
            } else {
                felix_core::shift_canonical(num_set, 0, val)
            }
        } else if *expected_ty == CoreType::Set {
            let b = CanonicalTerm::Bound(num_set - 1 - set_pos);
            set_pos += 1;
            b
        } else {
            return Err(ReconstructError::CoreCheck);
        };
        let arg_sc = inner_ctx
            .scoped_term(&arg_term)
            .map_err(|_| ReconstructError::CoreCheck)?;
        if arg_sc.core_type() != expected_ty {
            return Err(ReconstructError::CoreCheck);
        }
        pf = rec.prove_forall_elim(pf, arg_sc)?;
    }

    let raw_stmt = pf.statement().term().clone();
    let Some(norm_stmt) = beta_norm_checked(&raw_stmt, budget) else {
        return Err(ReconstructError::CoreCheck);
    };
    if norm_stmt != raw_stmt {
        let norm_sc = inner_ctx
            .scoped_term(&norm_stmt)
            .map_err(|_| ReconstructError::CoreCheck)?;
        pf = rec.prove_convert_in(inner_ctx, pf, &norm_sc)?;
    }
    for outer_ctx in ctx_stack[..total_binders].iter().rev() {
        pf = rec.prove_forall_intro_in(outer_ctx, CoreType::Set, pf)?;
    }
    Ok(pf)
}

/// Partial high-arity HO instantiation: instantiate every bound slot in `slot_vals` (closed
/// terms living in `ctx`, `bound >= 4`) while keeping `1..=4` remaining unbound slots
/// universally quantified with their exact `CoreType` (`∀u₁:τ₁ … ∀u_r:τ_r. β(body)`).
/// Unlocks multi-round `HO-DER` elimination on high-arity theorems (`cdlem*`, `lcfr*`) whose
/// extra definitional HO variables only become eliminable after β-reducing the matched slots!
pub(super) fn prove_partial_ho_instance<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    axiom: &HoAxiom<G>,
    slot_vals: &[Option<CanonicalTerm<G>>],
    rec: &mut ProofReconstructor<'_, G>,
    budget: &mut BudgetTracker,
) -> Result<BuiltProof<G>, ReconstructError> {
    let k = axiom.prefix_types.len();
    if slot_vals.len() != k {
        return Err(ReconstructError::CoreCheck);
    }
    let unbound_slots: Vec<usize> = slot_vals
        .iter()
        .enumerate()
        .filter_map(|(i, o)| o.is_none().then_some(i))
        .collect();
    let r = unbound_slots.len();
    if !(1..=8).contains(&r) || k.saturating_sub(r) < 4 {
        return Err(ReconstructError::CoreCheck);
    }
    let mut ctx_stack = Vec::with_capacity(r + 1);
    ctx_stack.push(ctx.clone());
    for &u_slot in &unbound_slots {
        let next = ctx_stack
            .last()
            .unwrap()
            .extend_binder(axiom.prefix_types[u_slot].clone());
        ctx_stack.push(next);
    }
    let inner_ctx = ctx_stack.last().unwrap();

    let mut pf = materialize_fact(axiom.source, inner_ctx, rec)?;
    let mut u_pos = 0usize;
    for (slot, expected_ty) in axiom.prefix_types.iter().enumerate() {
        let arg_term = if let Some(val) = &slot_vals[slot] {
            felix_core::shift_canonical(r, 0, val)
        } else {
            let b = CanonicalTerm::Bound(r - 1 - u_pos);
            u_pos += 1;
            b
        };
        let arg_sc = inner_ctx
            .scoped_term(&arg_term)
            .map_err(|_| ReconstructError::CoreCheck)?;
        if arg_sc.core_type() != expected_ty {
            return Err(ReconstructError::CoreCheck);
        }
        pf = rec.prove_forall_elim(pf, arg_sc)?;
    }

    let raw_stmt = pf.statement().term().clone();
    let Some(norm_stmt) = beta_norm_checked(&raw_stmt, budget)
        .or_else(|| beta_norm_checked_wide(&raw_stmt, budget))
    else {
        return Err(ReconstructError::CoreCheck);
    };
    if norm_stmt != raw_stmt {
        let norm_sc = inner_ctx
            .scoped_term(&norm_stmt)
            .map_err(|_| ReconstructError::CoreCheck)?;
        pf = rec.prove_convert_in(inner_ctx, pf, &norm_sc)?;
    }
    for (outer_ctx, &u_slot) in ctx_stack[..r].iter().zip(unbound_slots.iter()).rev() {
        pf = rec.prove_forall_intro_in(outer_ctx, axiom.prefix_types[u_slot].clone(), pf)?;
    }
    Ok(pf)
}
