use super::*;

#[derive(Clone, Debug)]
pub(super) enum QuantStep<G> {
    Forall(CanonicalTerm<G>),
    Imp(usize),
    ImpAnd(usize, usize),
}

pub(super) enum StripWrapper<G> {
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
    AndUnpack {
        outer_ctx: ProofContext<G>,
        hyp_ix: usize,
        left: ScopedCheckedCore<G>,
        right: ScopedCheckedCore<G>,
        is_classical: bool,
    },
    HypUnfoldDef {
        outer_ctx: ProofContext<G>,
        hyp_ix: usize,
        def_source: ExtSource,
        def_flipped: bool,
        args: Vec<CanonicalTerm<G>>,
        guard_steps: Vec<QuantStep<G>>,
        unfolded_sc: ScopedCheckedCore<G>,
    },
    InstGuardForallHyp {
        outer_ctx: ProofContext<G>,
        hyp_ix: usize,
        steps: Vec<QuantStep<G>>,
        derived_sc: ScopedCheckedCore<G>,
    },
    GoalSubstEq {
        outer_ctx: ProofContext<G>,
        eq_hyp_ix: usize,
        flipped: bool,
        pred_body_with_b0: CanonicalTerm<G>,
        old_goal: ScopedCheckedCore<G>,
    },
    HypSubstEq {
        outer_ctx: ProofContext<G>,
        eq_hyp_ix: usize,
        flipped: bool,
        src_hyp_ix: usize,
        pred_body_with_b0: CanonicalTerm<G>,
        derived_sc: ScopedCheckedCore<G>,
    },
}

/// Iterative tree-size check bounded at `limit` steps (catches DAG expansion too).
fn term_within_tree_size<G>(root: &CanonicalTerm<G>, limit: usize) -> bool {
    let mut count = 0usize;
    let mut stack = vec![root];
    while let Some(node) = stack.pop() {
        count += 1;
        if count > limit {
            return false;
        }
        for child in crate::dag::children(node) {
            stack.push(child);
        }
    }
    true
}

/// Returns `true` iff `var_ix` (relative to `root`'s top level) occurs free in `root`.
fn contains_free_bound<G>(root: &CanonicalTerm<G>, var_ix: usize) -> bool {
    crate::dag::scoped_any(root, 0, |node, d| {
        matches!(node, CanonicalTerm::Bound(i) if var_ix.checked_add(d) == Some(*i))
    })
}

/// Replace every free occurrence of `Bound(var_ix)` in `root` with `repl` (capture-avoiding).
fn subst_free_bound<G: Clone>(
    root: &CanonicalTerm<G>,
    var_ix: usize,
    repl: &CanonicalTerm<G>,
) -> Option<CanonicalTerm<G>> {
    crate::dag::scoped_replace(root, 0, |node, d| {
        if let CanonicalTerm::Bound(i) = node {
            if var_ix.checked_add(d) == Some(*i) {
                return Ok(Some(felix_core::shift_canonical(d, 0, repl)));
            }
        }
        Ok(None)
    })
}

/// Abstract every free occurrence of `Bound(var_ix)` into `Bound(0)` under a new outer
/// binder, shifting all other free `Bound(k)` up by `+1`.
fn abstract_free_bound<G: Clone>(
    root: &CanonicalTerm<G>,
    var_ix: usize,
) -> Option<CanonicalTerm<G>> {
    crate::dag::scoped_replace(root, 0, |node, d| {
        if let CanonicalTerm::Bound(i) = node {
            if *i >= d {
                let free_idx = *i - d;
                if free_idx == var_ix {
                    return Ok(Some(CanonicalTerm::Bound(d)));
                }
                let shifted = i.checked_add(1).ok_or(())?;
                return Ok(Some(CanonicalTerm::Bound(shifted)));
            }
        }
        Ok(None)
    })
}

/// Extract a local variable-constructor equality `Bound(v) =_Set rhs` (or `rhs =_Set Bound(v)`)
/// eligible for elimination into goals/hypotheses (`rhs` is non-bare-variable, `Bound(v)`-free,
/// and compact). Returns `(var_ix, repl, flipped)`.
fn extract_local_var_eq<'a, G: Clone + Ord>(
    ctx: &ProofContext<G>,
    term: &'a CanonicalTerm<G>,
) -> Option<(usize, &'a CanonicalTerm<G>, bool)> {
    let CanonicalTerm::Eq(CoreType::Set, lhs, rhs) = term else {
        return None;
    };
    let check_pair = |var_ix: usize, repl: &'a CanonicalTerm<G>, flipped: bool| {
        if ctx.types().get(var_ix) != Some(&CoreType::Set) {
            return None;
        }
        if !matches!(
            repl,
            CanonicalTerm::Global(_)
                | CanonicalTerm::Intrinsic(_)
                | CanonicalTerm::OpaqueInteger(_)
                | CanonicalTerm::App(_, _)
        ) {
            return None;
        }
        if !term_within_tree_size(repl, 24) || contains_free_bound(repl, var_ix) {
            return None;
        }
        Some((var_ix, repl, flipped))
    };
    if let CanonicalTerm::Bound(v) = lhs.as_ref() {
        check_pair(*v, rhs.as_ref(), false)
    } else if let CanonicalTerm::Bound(v) = rhs.as_ref() {
        check_pair(*v, lhs.as_ref(), true)
    } else {
        None
    }
}

/// Extract a freshly introduced case-split variable equality `Bound(v) =_Set Bound(u)`
/// (`v != u`) for `GoalSubstEq`, preferring the side that occurs free in `goal`.
fn extract_case_split_bound_eq<'a, G: Clone + Ord>(
    ctx: &ProofContext<G>,
    term: &'a CanonicalTerm<G>,
    goal: &CanonicalTerm<G>,
) -> Option<(usize, &'a CanonicalTerm<G>, bool)> {
    let CanonicalTerm::Eq(CoreType::Set, lhs, rhs) = term else {
        return None;
    };
    let (CanonicalTerm::Bound(a), CanonicalTerm::Bound(b)) = (lhs.as_ref(), rhs.as_ref()) else {
        return None;
    };
    if a == b
        || ctx.types().get(*a) != Some(&CoreType::Set)
        || ctx.types().get(*b) != Some(&CoreType::Set)
    {
        return None;
    }
    if contains_free_bound(goal, *a) {
        Some((*a, rhs.as_ref(), false))
    } else if contains_free_bound(goal, *b) {
        Some((*b, lhs.as_ref(), true))
    } else {
        None
    }
}

pub(super) fn unwind_strip<G: Clone + Ord>(
    mut cur_pf: BuiltProof<G>,
    wrappers: Vec<StripWrapper<G>>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<BuiltProof<G>, ReconstructError> {
    for w in wrappers.into_iter().rev() {
        cur_pf = match w {
            StripWrapper::ForallIntro { outer_ctx, ty } => {
                rec.prove_forall_intro_in(&outer_ctx, ty, cur_pf)?
            }
            StripWrapper::ImpIntro { premise } => rec.prove_imp_intro(premise, cur_pf)?,
            StripWrapper::NotIntro { outer_ctx, premise } => {
                rec.prove_not_intro_in(&outer_ctx, premise, cur_pf)?
            }
            StripWrapper::ExistsElim {
                outer_ctx,
                hyp_ix,
                body,
                goal_before,
            } => {
                let ex_pf = rec.use_hypothesis_in(&outer_ctx, hyp_ix)?;
                let body_imp = rec.prove_imp_intro(body, cur_pf)?;
                rec.prove_exists_elim_in(&outer_ctx, ex_pf, goal_before, body_imp)?
            }
            StripWrapper::AndUnpack {
                outer_ctx,
                hyp_ix,
                left,
                right,
                is_classical,
            } => {
                let and_pf = rec.use_hypothesis_in(&outer_ctx, hyp_ix)?;
                let (l_pf, r_pf) = if is_classical {
                    let l = rec.prove_classical_and_left_in(
                        &outer_ctx,
                        left.clone(),
                        right.term(),
                        and_pf.clone(),
                    )?;
                    let r = rec.prove_classical_and_right_in(
                        &outer_ctx,
                        left.term(),
                        right.clone(),
                        and_pf,
                    )?;
                    (l, r)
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
            StripWrapper::HypUnfoldDef {
                outer_ctx,
                hyp_ix,
                def_source,
                def_flipped,
                args,
                guard_steps,
                unfolded_sc,
            } => {
                let mut eq_pf = match def_source {
                    ExtSource::Premise(ix) => rec.use_premise_in(&outer_ctx, ix)?,
                    ExtSource::Hyp(ix) => rec.use_hypothesis_in(&outer_ctx, ix)?,
                };
                for a in &args {
                    let a_sc = outer_ctx
                        .scoped_term(a)
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    eq_pf = rec.prove_forall_elim(eq_pf, a_sc)?;
                }
                for st in &guard_steps {
                    eq_pf = match st {
                        QuantStep::Imp(g_ix) => {
                            let g_pf = rec.use_hypothesis_in(&outer_ctx, *g_ix)?;
                            rec.prove_imp_elim(eq_pf, g_pf)?
                        }
                        QuantStep::ImpAnd(g1_ix, g2_ix) => {
                            let g1_pf = rec.use_hypothesis_in(&outer_ctx, *g1_ix)?;
                            let g2_pf = rec.use_hypothesis_in(&outer_ctx, *g2_ix)?;
                            let and_pf = rec.prove_and_intro(g1_pf, g2_pf)?;
                            rec.prove_imp_elim(eq_pf, and_pf)?
                        }
                        QuantStep::Forall(_) => return Err(ReconstructError::CoreCheck),
                    };
                }
                let fwd_eq = if def_flipped {
                    rec.prove_symm_in(&outer_ctx, eq_pf)?
                } else {
                    eq_pf
                };
                let h_pf = rec.use_hypothesis_in(&outer_ctx, hyp_ix)?;
                let unf_pf = rec.prove_eq_mp(fwd_eq, h_pf)?;
                let imp = rec.prove_imp_intro(unfolded_sc, cur_pf)?;
                rec.prove_imp_elim(imp, unf_pf)?
            }
            StripWrapper::InstGuardForallHyp {
                outer_ctx,
                hyp_ix,
                steps,
                derived_sc,
            } => {
                let mut pf = rec.use_hypothesis_in(&outer_ctx, hyp_ix)?;
                for st in steps {
                    pf = match st {
                        QuantStep::Forall(a) => {
                            let a_sc = outer_ctx
                                .scoped_term(&a)
                                .map_err(|_| ReconstructError::CoreCheck)?;
                            rec.prove_forall_elim(pf, a_sc)?
                        }
                        QuantStep::Imp(g_ix) => {
                            let g_pf = rec.use_hypothesis_in(&outer_ctx, g_ix)?;
                            rec.prove_imp_elim(pf, g_pf)?
                        }
                        QuantStep::ImpAnd(g1_ix, g2_ix) => {
                            let g1_pf = rec.use_hypothesis_in(&outer_ctx, g1_ix)?;
                            let g2_pf = rec.use_hypothesis_in(&outer_ctx, g2_ix)?;
                            let and_pf = rec.prove_and_intro(g1_pf, g2_pf)?;
                            rec.prove_imp_elim(pf, and_pf)?
                        }
                    };
                }
                let imp = rec.prove_imp_intro(derived_sc, cur_pf)?;
                rec.prove_imp_elim(imp, pf)?
            }
            StripWrapper::GoalSubstEq {
                outer_ctx,
                eq_hyp_ix,
                flipped,
                pred_body_with_b0,
                old_goal,
            } => {
                let eq_pf = rec.use_hypothesis_in(&outer_ctx, eq_hyp_ix)?;
                let repl_eq_v = if flipped {
                    eq_pf
                } else {
                    rec.prove_symm_in(&outer_ctx, eq_pf)?
                };
                rec.prove_subst_eq_in(
                    &outer_ctx,
                    cur_pf,
                    repl_eq_v,
                    &pred_body_with_b0,
                    old_goal.term(),
                )?
            }
            StripWrapper::HypSubstEq {
                outer_ctx,
                eq_hyp_ix,
                flipped,
                src_hyp_ix,
                pred_body_with_b0,
                derived_sc,
            } => {
                let eq_pf = rec.use_hypothesis_in(&outer_ctx, eq_hyp_ix)?;
                let v_eq_repl = if flipped {
                    rec.prove_symm_in(&outer_ctx, eq_pf)?
                } else {
                    eq_pf
                };
                let src_pf = rec.use_hypothesis_in(&outer_ctx, src_hyp_ix)?;
                let derived_pf = rec.prove_subst_eq_in(
                    &outer_ctx,
                    src_pf,
                    v_eq_repl,
                    &pred_body_with_b0,
                    derived_sc.term(),
                )?;
                let imp = rec.prove_imp_intro(derived_sc, cur_pf)?;
                rec.prove_imp_elim(imp, derived_pf)?
            }
        };
    }
    Ok(cur_pf)
}

fn goal_head_global<G>(term: &CanonicalTerm<G>) -> Option<&G> {
    let mut cur = term;
    for _ in 0..8 {
        match cur {
            CanonicalTerm::Forall(_, b)
            | CanonicalTerm::Imp(_, b)
            | CanonicalTerm::Not(b)
            | CanonicalTerm::Exists(_, b) => cur = b.as_ref(),
            _ => break,
        }
    }
    let (head, args) = cur.application_spine();
    match head {
        CanonicalTerm::Global(g) => Some(g),
        CanonicalTerm::Intrinsic(felix_core::CoreIntrinsicTag::Member) if args.len() == 2 => {
            match args[1].application_spine().0 {
                CanonicalTerm::Global(g) => Some(g),
                _ => match args[0].application_spine().0 {
                    CanonicalTerm::Global(g) => Some(g),
                    _ => None,
                },
            }
        }
        CanonicalTerm::Eq(_, l, r) => match l.application_spine().0 {
            CanonicalTerm::Global(g) => Some(g),
            _ => match r.application_spine().0 {
                CanonicalTerm::Global(g) => Some(g),
                _ => None,
            },
        },
        _ => None,
    }
}

fn term_contains_global<G: PartialEq>(root: &CanonicalTerm<G>, g: &G, limit: usize) -> bool {
    let mut visited = 0usize;
    let mut found = false;
    crate::dag::any([root], |t| {
        if matches!(t, CanonicalTerm::Global(x) if x == g) {
            found = true;
            return true;
        }
        visited += 1;
        visited >= limit
    });
    found
}

#[allow(clippy::too_many_arguments)]
pub(super) fn strip<'a, 'p, G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &ScopedCheckedCore<G>,
    root_problem: &'a SolverProblem<'p, G>,
    depth: usize,
    goal_unfolds: usize,
    max_goal_unfolds: usize,
    inherited_unpacked_ex: &BTreeSet<usize>,
    inherited_unfolded: &BTreeSet<usize>,
    budget: &mut BudgetTracker,
) -> (Branch<'a, 'p, G>, Vec<StripWrapper<G>>) {
    // 1. Peel outer invertible ND structure (`∀`, `→`, local `∃`).
    let mut work_ctx = ctx.clone();
    let mut work_goal = goal.clone();
    let mut wrappers: Vec<StripWrapper<G>> = Vec::new();
    // Pay for each new context before extending it. Once any premise
    // definitions are needed, a fresh view also pays for building its
    // ordered candidate table. No transfer of credit across subgoals.
    let mut credit = 0;
    let mut strip_d = 0usize;
    let mut unpack_d = 0usize;
    let mut and_unpacks = 0usize;
    // Hypotheses are only prepended. A completed conjunction stays
    // completed when binders are introduced or more facts are added.
    let mut completed = Vec::new();
    let mut hyp_unfolds = 0usize;
    let mut var_eq_substs = 0usize;
    let mut hyp_unfold_exhausted = false;
    let root_hyps = root_problem.ctx.hypotheses().len();
    let single_root_goal = !has_root_conjunction(root_problem.goal.term());
    let max_strip_d = if budget.is_tier2() && depth == 0 {
        30
    } else {
        MAX_STRIP_DEPTH
    };
    let max_unpack_d = if budget.is_tier2() && depth == 0 {
        24
    } else {
        16
    };
    let max_and_unpacks = if budget.is_tier2() && depth == 0 && single_root_goal && root_hyps < 64 {
        16
    } else {
        12
    };
    let max_ctx_hyps = root_hyps.saturating_add(48).clamp(122, 192);
    // Track bottom-indexed hypotheses (`hyps.len() - 1 - ix`) already unpacked by
    // `ExistsElim` or `HypUnfoldDef` so they are never unpacked repeatedly!
    let mut unpacked_ex_hyps: BTreeSet<usize> = inherited_unpacked_ex.clone();
    let mut unfolded_hyps: BTreeSet<usize> = inherited_unfolded.clone();
    // Bottom-indexed binder IDs substituted out of `work_goal`, and `(eq_bottom_ix, src_bottom_ix)`
    // pairs already applied to local hypotheses, preventing mutual-equality cycles.
    let mut subst_goal_binders: BTreeSet<usize> = BTreeSet::new();
    let mut subst_goal_eq_hyps: BTreeSet<usize> = BTreeSet::new();
    let mut subst_hyp_pairs: BTreeSet<(usize, usize)> = BTreeSet::new();

    loop {
        if strip_d >= max_strip_d
            || !budget.prepay(
                1usize.saturating_add(work_ctx.hypotheses().len()),
                &mut credit,
            )
        {
            break;
        }
        let gt = work_goal.term().clone();
        match &gt {
            CanonicalTerm::Forall(ty, body) => {
                let next_ctx = work_ctx.extend_binder(ty.clone());
                let Ok(next_goal) = next_ctx.scoped_term(body) else {
                    break;
                };
                wrappers.push(StripWrapper::ForallIntro {
                    outer_ctx: work_ctx,
                    ty: ty.clone(),
                });
                work_ctx = next_ctx;
                work_goal = next_goal;
                strip_d += 1;
                continue;
            }
            CanonicalTerm::Imp(a, b) => {
                let Ok(a_sc) = work_ctx.scoped_term(a) else {
                    break;
                };
                let next_ctx = work_ctx.extend_hypothesis(a_sc.clone());
                let Ok(next_goal) = next_ctx.scoped_term(b) else {
                    break;
                };
                wrappers.push(StripWrapper::ImpIntro { premise: a_sc });
                work_ctx = next_ctx;
                work_goal = next_goal;
                strip_d += 1;
                continue;
            }
            CanonicalTerm::Not(inner)
                if budget.is_tier2() && matches!(inner.as_ref(), CanonicalTerm::Exists(_, _)) =>
            {
                let Ok(inner_sc) = work_ctx.scoped_term(inner) else {
                    break;
                };
                let next_ctx = work_ctx.extend_hypothesis(inner_sc.clone());
                let Ok(next_goal) = next_ctx.scoped_term(&CanonicalTerm::Falsum) else {
                    break;
                };
                wrappers.push(StripWrapper::NotIntro {
                    outer_ctx: work_ctx,
                    premise: inner_sc,
                });
                work_ctx = next_ctx;
                work_goal = next_goal;
                strip_d += 1;
                continue;
            }
            _ => {}
        }

        if unpack_d >= max_unpack_d {
            break;
        }
        // Each previous step already produced a checked goal. A new
        // hypothesis changes neither global typing nor binder scope.
        // Validate a supplied goal on its first unchanged transition.
        let retain_goal = move |next: &ProofContext<G>, goal: &mut ScopedCheckedCore<G>| {
            if strip_d == 0 {
                let Ok(checked) = next.scoped_term(goal.term()) else {
                    return false;
                };
                *goal = checked;
            }
            true
        };
        let hyps_len = work_ctx.hypotheses().len();
        let ex_hyp = work_ctx
            .hypotheses()
            .iter()
            .enumerate()
            .find_map(|(ix, h)| {
                let bottom_ix = hyps_len - 1 - ix;
                if let CanonicalTerm::Exists(ty, body) = h.term() {
                    if unpacked_ex_hyps.contains(&bottom_ix) {
                        return None;
                    }
                    if crate::engines::patterns::already_opened(&work_ctx, body) {
                        return None;
                    }
                    Some((ix, bottom_ix, ty.clone(), body.as_ref().clone()))
                } else {
                    None
                }
            });
        if let Some((hyp_ix, bottom_ix, ty, body)) = ex_hyp {
            let ext_b = work_ctx.extend_binder(ty);
            let Ok(body_sc) = ext_b.scoped_term(&body) else {
                break;
            };
            let Ok(shifted_goal) =
                ext_b.scoped_term(&felix_core::shift_canonical(1, 0, work_goal.term()))
            else {
                break;
            };
            let ext_h = ext_b.extend_hypothesis(body_sc.clone());
            let goal_in_h = shifted_goal;
            wrappers.push(StripWrapper::ExistsElim {
                outer_ctx: work_ctx,
                hyp_ix,
                body: body_sc,
                goal_before: work_goal,
            });
            unpacked_ex_hyps.insert(bottom_ix);
            work_ctx = ext_h;
            work_goal = goal_in_h;
            hyp_unfold_exhausted = false;
            unpack_d += 1;
            strip_d += 1;
            continue;
        }

        // Unpack any local conjunction hypothesis `A ∧ B` or classical `((A → (B → ⊥)) → ⊥)`
        // whose conjuncts are not both already present. Prefer conjunctions mentioning
        // `work_goal`'s head global first so goal-concluding implications surface before
        // unrelated background conjunction chains. Reserve the final 2 `unpack_d` slots
        // when `hyp_unfolds == 0` so bulk `And` unpacking never starves `HypUnfoldDef`.
        let reserve_for_hyp_unfold =
            hyp_unfolds == 0 && !hyp_unfold_exhausted && unpack_d + 2 >= max_unpack_d;
        let and_hyp = if reserve_for_hyp_unfold {
            None
        } else {
            let goal_g = goal_head_global(work_goal.term());
            let mut first = None;
            let mut selected = None;
            for (ix, h) in work_ctx.hypotheses().iter().enumerate() {
                if and_unpacks >= max_and_unpacks && (ix > 0 || hyps_len >= max_ctx_hyps) {
                    break;
                }
                let bottom = hyps_len - 1 - ix;
                if completed.get(bottom) == Some(&true) {
                    continue;
                }
                let Some((classical, a, b)) = extract_conj(h.term()) else {
                    continue;
                };
                if completed.len() < hyps_len {
                    completed.resize(hyps_len, false);
                }
                if work_ctx.hypotheses().iter().any(|o| o.term() == a)
                    && work_ctx.hypotheses().iter().any(|o| o.term() == b)
                {
                    completed[bottom] = true;
                    continue;
                }
                if goal_g.is_none_or(|g| term_contains_global(h.term(), g, 256)) {
                    selected = Some((ix, classical, a, b));
                    break;
                }
                first.get_or_insert((ix, classical, a, b));
            }
            selected.or(first).map(|(ix, classical, a, b)| {
                completed[hyps_len - 1 - ix] = true;
                (ix, classical, a.clone(), b.clone())
            })
        };
        if let Some((hyp_ix, is_classical, a_t, b_t)) = and_hyp {
            let (Ok(a_sc), Ok(b_sc)) = (work_ctx.scoped_term(&a_t), work_ctx.scoped_term(&b_t))
            else {
                break;
            };
            // A followed by B gives local order B,A,outer. Both facts
            // share the current type scope, so copy the outer suffix once.
            let mut hyps = Vec::with_capacity(hyps_len + 2);
            hyps.push(b_sc.clone());
            hyps.push(a_sc.clone());
            hyps.extend_from_slice(work_ctx.hypotheses());
            let next_ctx = ProofContext::scoped(
                work_ctx.foundation().clone(),
                work_ctx.global_typing().clone(),
                work_ctx.types().clone(),
                hyps,
            );
            if !retain_goal(&next_ctx, &mut work_goal) {
                break;
            }
            wrappers.push(StripWrapper::AndUnpack {
                outer_ctx: work_ctx,
                hyp_ix,
                left: a_sc,
                right: b_sc,
                is_classical,
            });
            work_ctx = next_ctx;
            hyp_unfold_exhausted = false;
            and_unpacks += 1;
            unpack_d += 1;
            strip_d += 1;
            continue;
        }

        // Bounded definitional unfolding of local atomic hypotheses whose definition RHS
        // is destructible (`Or`, `And`, or `Exists` wrapping `Or`/`And`/`Exists`), e.g.
        // `in(x, fld(S))`, `in(x, unions(unions(...)))`, or `in(x, inter(A, B))`.
        let max_hyp_unfolds = if budget.is_tier2() { 4 } else { 2 };
        if hyp_unfolds < max_hyp_unfolds {
            if work_ctx
                .hypotheses()
                .iter()
                .any(|h| matches!(h.term(), CanonicalTerm::App(..)))
            {
                if !budget.prepay(root_problem.premises.len(), &mut credit) {
                    break;
                }
                let hlen = work_ctx.hypotheses().len();
                let defs = std::cell::OnceCell::new();
                let hyp_unf = work_ctx
                    .hypotheses()
                    .iter()
                    .enumerate()
                    .find_map(|(ix, h)| {
                        let bottom_ix = hlen - 1 - ix;
                        if !matches!(h.term(), CanonicalTerm::App(..))
                            || unfolded_hyps.contains(&bottom_ix)
                        {
                            return None;
                        }
                        let defs_ref =
                            defs.get_or_init(|| Definitions::new(&work_ctx, root_problem));
                        let m = if budget.is_tier2() {
                            defs_ref.best_with_guarded(&work_ctx, h.term(), false, true)
                        } else {
                            defs_ref.best(&work_ctx, h.term(), false, false)
                        }?;
                        let already = work_ctx
                            .hypotheses()
                            .iter()
                            .any(|o| o.term() == &m.unfolded);
                        if already {
                            return None;
                        }
                        Some((ix, bottom_ix, m))
                    });
                if let Some((hyp_ix, bottom_ix, m)) = hyp_unf {
                    let Ok(unfolded_sc) = work_ctx.scoped_term(&m.unfolded) else {
                        break;
                    };
                    let next_ctx = work_ctx.extend_hypothesis(unfolded_sc.clone());
                    if !retain_goal(&next_ctx, &mut work_goal) {
                        break;
                    }
                    wrappers.push(StripWrapper::HypUnfoldDef {
                        outer_ctx: work_ctx,
                        hyp_ix,
                        def_source: m.source,
                        def_flipped: m.flipped,
                        args: m.args,
                        guard_steps: m.guard_steps,
                        unfolded_sc,
                    });
                    unfolded_hyps.insert(bottom_ix);
                    work_ctx = next_ctx;
                    hyp_unfolds += 1;
                    unpack_d += 1;
                    strip_d += 1;
                    continue;
                }
            }
            hyp_unfold_exhausted = true;
            if reserve_for_hyp_unfold {
                continue;
            }
        }

        // Tier-2: Instantiate a guarded universal local hypothesis `∀x̄. G_1 → ... → G_k → Φ`
        // whenever all guards match existing local hypotheses:
        // - Always accept `∃w. Ψ` bodies (standard `ε-δ` / `ε-N` existential witness propagation).
        // - Inside decomposed subgoals (`depth > 0`), also accept compact atomic `Eq(Set)` / `App`
        //   bodies (e.g. universally quantified induction hypotheses after `backchain` / `And` split).
        if budget.is_tier2() && hyp_unfolds < max_hyp_unfolds {
            let allow_atomic = depth > 0;
            let goal_set_binders: Vec<usize> = if allow_atomic {
                let mut bs = BTreeSet::new();
                crate::dag::scoped(work_goal.term(), 0, |node, d| {
                    if let CanonicalTerm::Bound(idx) = node {
                        if let Some(bi) = idx.checked_sub(d) {
                            if work_ctx.types().get(bi) == Some(&CoreType::Set) {
                                bs.insert(bi);
                            }
                        }
                    }
                    Some(())
                });
                // Descending De Bruijn index = outermost ambient binder first!
                bs.into_iter().rev().take(6).collect()
            } else {
                Vec::new()
            };
            let inst_ex = work_ctx
                .hypotheses()
                .iter()
                .enumerate()
                .find_map(|(ix, h)| {
                    if !matches!(h.term(), CanonicalTerm::Forall(_, _)) {
                        return None;
                    }
                    let (steps, derived) = instantiate_guarded_quant_steps(
                        &work_ctx,
                        h.term(),
                        &goal_set_binders,
                        &|t| {
                            let ok_shape = matches!(t, CanonicalTerm::Exists(_, _))
                                || (allow_atomic
                                    && matches!(
                                        t,
                                        CanonicalTerm::Eq(CoreType::Set, _, _)
                                            | CanonicalTerm::App(_, _)
                                    )
                                    && term_within_tree_size(t, 48));
                            ok_shape && !work_ctx.hypotheses().iter().any(|o| o.term() == t)
                        },
                    )?;
                    Some((ix, steps, derived))
                });
            if let Some((hyp_ix, steps, derived)) = inst_ex {
                let Ok(derived_sc) = work_ctx.scoped_term(&derived) else {
                    break;
                };
                let next_ctx = work_ctx.extend_hypothesis(derived_sc.clone());
                if !retain_goal(&next_ctx, &mut work_goal) {
                    break;
                }
                wrappers.push(StripWrapper::InstGuardForallHyp {
                    outer_ctx: work_ctx,
                    hyp_ix,
                    steps,
                    derived_sc,
                });
                work_ctx = next_ctx;
                hyp_unfolds += 1;
                unpack_d += 1;
                strip_d += 1;
                continue;
            }
        }

        // Eliminate local variable-constructor equalities (`Bound(v) = ctor(...)`, e.g.
        // `Xl1 = cons(x, xs)` or `Xl1 = nil` after induction/constructor splitting) directly
        // into `work_goal` and other local hypotheses so KBO orientation `ctor(...) > v`
        // cannot block constructor rewrite rules in `superposition`.
        // Only eliminate equalities introduced AFTER `root_problem.ctx` so pre-existing
        // ambient `Let` abbreviations (e.g. `Let s = ...` in structured proof obligations)
        // are never destructively unfolded away from hypotheses that reference them.
        let root_binders = root_problem.ctx.types().len();
        if (budget.is_tier2() || depth > 0)
            && var_eq_substs < 6
            && work_ctx.hypotheses().len() > root_hyps
        {
            let hlen = work_ctx.hypotheses().len();
            let blen = work_ctx.types().len();
            let mut did_goal_subst = false;
            if term_within_tree_size(work_goal.term(), 200) {
                let mut goal_cand = None;
                for (eq_ix, h) in work_ctx.hypotheses().iter().enumerate() {
                    let eq_bottom = hlen - 1 - eq_ix;
                    if eq_bottom < root_hyps || subst_goal_eq_hyps.contains(&eq_bottom) {
                        continue;
                    }
                    if !budget.prepay(1, &mut credit) {
                        break;
                    }
                    let (var_ix, repl, flipped, is_case_bound_eq) =
                        if let Some((v, r, f)) = extract_local_var_eq(&work_ctx, h.term()) {
                            (v, r, f, false)
                        } else if depth > 0 {
                            let Some((v, r, f)) =
                                extract_case_split_bound_eq(&work_ctx, h.term(), work_goal.term())
                            else {
                                continue;
                            };
                            (v, r, f, true)
                        } else {
                            continue;
                        };
                    let Some(binder_id) = blen.checked_sub(1).and_then(|b| b.checked_sub(var_ix))
                    else {
                        continue;
                    };
                    if (!is_case_bound_eq && binder_id < root_binders)
                        || subst_goal_binders.contains(&binder_id)
                        || !contains_free_bound(work_goal.term(), var_ix)
                    {
                        continue;
                    }
                    let Some(new_goal) = subst_free_bound(work_goal.term(), var_ix, repl) else {
                        continue;
                    };
                    if &new_goal == work_goal.term() || !term_within_tree_size(&new_goal, 256) {
                        continue;
                    }
                    let Some(pred_body) = abstract_free_bound(work_goal.term(), var_ix) else {
                        continue;
                    };
                    let pred_term =
                        CanonicalTerm::Lam(CoreType::Set, Arc::new(pred_body.clone()));
                    if work_ctx.scoped_term(&pred_term).is_err() {
                        continue;
                    }
                    let Ok(new_goal_sc) = work_ctx.scoped_term(&new_goal) else {
                        continue;
                    };
                    goal_cand = Some((eq_ix, eq_bottom, flipped, binder_id, pred_body, new_goal_sc));
                    break;
                }
                if let Some((
                    eq_hyp_ix,
                    eq_bottom,
                    flipped,
                    binder_id,
                    pred_body_with_b0,
                    new_goal_sc,
                )) = goal_cand
                {
                    let old_goal = work_goal.clone();
                    wrappers.push(StripWrapper::GoalSubstEq {
                        outer_ctx: work_ctx.clone(),
                        eq_hyp_ix,
                        flipped,
                        pred_body_with_b0,
                        old_goal,
                    });
                    subst_goal_binders.insert(binder_id);
                    subst_goal_eq_hyps.insert(eq_bottom);
                    work_goal = new_goal_sc;
                    var_eq_substs += 1;
                    unpack_d += 1;
                    strip_d += 1;
                    did_goal_subst = true;
                }
            }
            if did_goal_subst {
                continue;
            }

            if hlen >= 2 && hlen <= 48 {
                let mut hyp_cand = None;
                'outer_hyp: for (eq_ix, eq_h) in work_ctx.hypotheses().iter().enumerate() {
                    let eq_bottom = hlen - 1 - eq_ix;
                    if eq_bottom < root_hyps {
                        continue;
                    }
                    let Some((var_ix, repl, flipped)) = extract_local_var_eq(&work_ctx, eq_h.term())
                    else {
                        continue;
                    };
                    let Some(binder_id) = blen.checked_sub(1).and_then(|b| b.checked_sub(var_ix))
                    else {
                        continue;
                    };
                    if binder_id < root_binders {
                        continue;
                    }
                    for (src_ix, src_h) in work_ctx.hypotheses().iter().enumerate() {
                        if !budget.prepay(1, &mut credit) {
                            break 'outer_hyp;
                        }
                        if src_ix == eq_ix {
                            continue;
                        }
                        let src_bottom = hlen - 1 - src_ix;
                        if subst_hyp_pairs.contains(&(eq_bottom, src_bottom)) {
                            continue;
                        }
                        if !term_within_tree_size(src_h.term(), 128)
                            || !contains_free_bound(src_h.term(), var_ix)
                        {
                            continue;
                        }
                        // Skip substituting into a reflexive `Bound(var_ix) = Bound(var_ix)` or
                        // another `Bound(var_ix) = repl` identity that would only produce `repl = repl`.
                        if let CanonicalTerm::Eq(CoreType::Set, l, r) = src_h.term() {
                            if l == r && matches!(l.as_ref(), CanonicalTerm::Bound(i) if *i == var_ix)
                            {
                                continue;
                            }
                        }
                        if let Some((other_v, other_r, _)) =
                            extract_local_var_eq(&work_ctx, src_h.term())
                        {
                            if other_v == var_ix && other_r == repl {
                                continue;
                            }
                        }
                        let Some(derived) = subst_free_bound(src_h.term(), var_ix, repl) else {
                            continue;
                        };
                        if &derived == src_h.term()
                            || !term_within_tree_size(&derived, 192)
                            || work_ctx.hypotheses().iter().any(|o| o.term() == &derived)
                        {
                            continue;
                        }
                        let Some(pred_body) = abstract_free_bound(src_h.term(), var_ix) else {
                            continue;
                        };
                        let pred_term =
                            CanonicalTerm::Lam(CoreType::Set, Arc::new(pred_body.clone()));
                        if work_ctx.scoped_term(&pred_term).is_err() {
                            continue;
                        }
                        let Ok(derived_sc) = work_ctx.scoped_term(&derived) else {
                            continue;
                        };
                        hyp_cand = Some((
                            eq_ix,
                            flipped,
                            src_ix,
                            eq_bottom,
                            src_bottom,
                            pred_body,
                            derived_sc,
                        ));
                        break 'outer_hyp;
                    }
                }
                if let Some((
                    eq_hyp_ix,
                    flipped,
                    src_hyp_ix,
                    eq_bottom,
                    src_bottom,
                    pred_body_with_b0,
                    derived_sc,
                )) = hyp_cand
                {
                    let next_ctx = work_ctx.extend_hypothesis(derived_sc.clone());
                    if !retain_goal(&next_ctx, &mut work_goal) {
                        break;
                    }
                    wrappers.push(StripWrapper::HypSubstEq {
                        outer_ctx: work_ctx,
                        eq_hyp_ix,
                        flipped,
                        src_hyp_ix,
                        pred_body_with_b0,
                        derived_sc,
                    });
                    subst_hyp_pairs.insert((eq_bottom, src_bottom));
                    work_ctx = next_ctx;
                    var_eq_substs += 1;
                    unpack_d += 1;
                    strip_d += 1;
                    continue;
                }
            }
        }
        break;
    }

    (
        Branch {
            root_problem,
            root_ctx_addr: std::ptr::from_ref(root_problem.ctx) as usize,
            depth,
            goal_unfolds,
            max_goal_unfolds,
            work_ctx,
            work_goal,
            unpacked_ex_hyps,
            unfolded_hyps,
            skip_direct: false,
            skip_front: false,
        },
        wrappers,
    )
}
