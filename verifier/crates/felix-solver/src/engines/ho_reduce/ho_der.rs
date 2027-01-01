use super::*;

// ---------------------------------------------------------------------------
// Higher-Order Equality Antecedent Elimination (HO-DER)
// ---------------------------------------------------------------------------
//
// Discharges higher-order definitional equality hypotheses of the form
//   ∀x_0..x_{m-1}. P_0 => ... => (∀v_0..v_{r-1}. x_slot @ v_{π(0)} ... @ v_{π(r-1)} = rhs) => C
// (when `x_slot` has non-`Set` type and does not occur free in `rhs`) by
// instantiating `x_slot := λy_0..y_{r-1}. rhs'`, proving the equality antecedent
// via `prove_refl` + β-conversion (`prove_convert_in`), detaching via `prove_imp_elim`,
// and β-normalizing the resulting lemma. Zero new kernel rules; 100% sound.

const MAX_OUTER_BINDERS: usize = 64;
const MAX_LEADING_IMPS: usize = 48;
const MAX_INNER_BINDERS: usize = 12;
const MAX_RHS_SIZE: usize = 4096;
const MAX_HO_DER_PER_ROUND: usize = 40;
const MAX_HO_DER_CHAIN: usize = 24;

struct HoDerSpec<'a, G> {
    outer_tys: Vec<CoreType>,
    imp_index: usize,
    inner_tys: Vec<CoreType>,
    slot: usize,
    flipped: bool,
    arg_to_v: Vec<usize>,
    v_to_pos: Vec<usize>,
    rhs: &'a CanonicalTerm<G>,
}

fn free_var_present<G>(term: &CanonicalTerm<G>, target_rel: usize) -> bool {
    crate::dag::scoped(term, 0, |node, loc| {
        if let CanonicalTerm::Bound(i) = node {
            if *i >= loc && *i - loc == target_rel {
                return None;
            }
        }
        Some(())
    })
    .is_none()
}

fn detect_ho_der<G: Clone + Ord>(formula: &CanonicalTerm<G>) -> Option<HoDerSpec<'_, G>> {
    let mut outer_tys = Vec::new();
    let mut cur = formula;
    while let CanonicalTerm::Forall(ty, body) = cur {
        if outer_tys.len() >= MAX_OUTER_BINDERS {
            return None;
        }
        outer_tys.push(ty.clone());
        cur = body.as_ref();
    }
    let m = outer_tys.len();
    if m == 0 || !outer_tys.iter().any(|t| *t != CoreType::Set) {
        return None;
    }

    for imp_index in 0..MAX_LEADING_IMPS {
        let CanonicalTerm::Imp(ant, rest) = cur else {
            break;
        };
        let mut inner_tys = Vec::new();
        let mut eq_cur = ant.as_ref();
        while let CanonicalTerm::Forall(ty, body) = eq_cur {
            if inner_tys.len() >= MAX_INNER_BINDERS {
                break;
            }
            inner_tys.push(ty.clone());
            eq_cur = body.as_ref();
        }
        let r = inner_tys.len();
        if let CanonicalTerm::Eq(eq_ty, l, r_side) = eq_cur {
            if r > 0 || *eq_ty != CoreType::Set {
                for (lhs, rhs, flipped) in [
                    (l.as_ref(), r_side.as_ref(), false),
                    (r_side.as_ref(), l.as_ref(), true),
                ] {
                    let (head, args) = lhs.application_spine();
                    let CanonicalTerm::Bound(f_idx) = head else {
                        continue;
                    };
                    if *f_idx < r || *f_idx - r >= m {
                        continue;
                    }
                    let slot = m - 1 - (*f_idx - r);
                    if outer_tys[slot] == CoreType::Set || args.len() > r {
                        continue;
                    }
                    let mut arg_to_v = Vec::with_capacity(args.len());
                    let mut v_to_pos = vec![usize::MAX; r];
                    let mut args_ok = true;
                    for (pos, a) in args.iter().enumerate() {
                        if let CanonicalTerm::Bound(bi) = a {
                            if *bi < r {
                                let v_slot = r - 1 - *bi;
                                if v_to_pos[v_slot] == usize::MAX {
                                    v_to_pos[v_slot] = pos;
                                    arg_to_v.push(v_slot);
                                    continue;
                                }
                            }
                        }
                        args_ok = false;
                        break;
                    }
                    if !args_ok {
                        continue;
                    }
                    let mut expected_ty = eq_ty.clone();
                    for &v_slot in arg_to_v.iter().rev() {
                        expected_ty = CoreType::Arrow(
                            Arc::new(inner_tys[v_slot].clone()),
                            Arc::new(expected_ty),
                        );
                    }
                    if outer_tys[slot] != expected_ty {
                        continue;
                    }
                    if term_size_bounded(rhs, MAX_RHS_SIZE + 1) > MAX_RHS_SIZE {
                        continue;
                    }
                    if free_var_present(rhs, *f_idx) {
                        continue;
                    }
                    // When some inner `Forall` binders are omitted from `lhs`'s spine, ensure none
                    // of those omitted binders appear free in `rhs` (so `λy_0..y_{p-1}. rhs'` is closed).
                    if arg_to_v.len() < r {
                        let rhs_uses_omitted = crate::dag::scoped(rhs, 0, |node, loc| {
                            if let CanonicalTerm::Bound(i) = node {
                                if *i >= loc {
                                    let rel = *i - loc;
                                    if rel < r && v_to_pos[r - 1 - rel] == usize::MAX {
                                        return None;
                                    }
                                }
                            }
                            Some(())
                        })
                        .is_none();
                        if rhs_uses_omitted {
                            continue;
                        }
                    }
                    return Some(HoDerSpec {
                        outer_tys,
                        imp_index,
                        inner_tys,
                        slot,
                        flipped,
                        arg_to_v,
                        v_to_pos,
                        rhs,
                    });
                }
            }
        }
        cur = rest.as_ref();
    }
    None
}

fn build_witness<G: Clone>(spec: &HoDerSpec<'_, G>, new_outer_idx: &[usize]) -> Option<CanonicalTerm<G>> {
    let m = spec.outer_tys.len();
    let rem_m = m - 1;
    let r = spec.inner_tys.len();
    let p = spec.arg_to_v.len();
    let remapped = crate::dag::scoped_replace(spec.rhs, 0, |node, loc| {
        let CanonicalTerm::Bound(i) = node else {
            return Ok(None);
        };
        let Some(rel) = i.checked_sub(loc) else {
            return Ok(None);
        };
        let target = if rel < r {
            let v_slot = r - 1 - rel;
            let pos = spec.v_to_pos[v_slot];
            if pos == usize::MAX {
                return Err(());
            }
            loc.checked_add(p - 1 - pos).ok_or(())?
        } else {
            let outer_rel = rel - r;
            if outer_rel < m {
                let j = m - 1 - outer_rel;
                if j == spec.slot {
                    return Err(());
                }
                loc.checked_add(p)
                    .and_then(|x| x.checked_add(new_outer_idx[j]))
                    .ok_or(())?
            } else {
                let amb = outer_rel - m;
                loc.checked_add(p)
                    .and_then(|x| x.checked_add(rem_m))
                    .and_then(|x| x.checked_add(amb))
                    .ok_or(())?
            }
        };
        Ok((target != *i).then_some(CanonicalTerm::Bound(target)))
    })?;
    let mut wit = remapped;
    for &v_slot in spec.arg_to_v.iter().rev() {
        wit = CanonicalTerm::Lam(spec.inner_tys[v_slot].clone(), Arc::new(wit));
    }
    Some(wit)
}

fn prove_ho_der<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    src: FactRef,
    spec: &HoDerSpec<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<BuiltProof<G>, ReconstructError> {
    let m = spec.outer_tys.len();
    let rem_m = m - 1;
    let mut outer_stack = Vec::with_capacity(rem_m + 1);
    outer_stack.push(ctx.clone());
    let mut kept_tys = Vec::with_capacity(rem_m);
    let mut new_outer_idx = vec![usize::MAX; m];
    let mut rank = 0usize;
    for (j, ty) in spec.outer_tys.iter().enumerate() {
        if j != spec.slot {
            new_outer_idx[j] = rem_m - 1 - rank;
            rank += 1;
            kept_tys.push(ty.clone());
            let next = outer_stack.last().unwrap().extend_binder(ty.clone());
            outer_stack.push(next);
        }
    }
    let inner_ctx = outer_stack.last().unwrap();
    let wit = build_witness(spec, &new_outer_idx).ok_or(ReconstructError::CoreCheck)?;
    let wit_sc = inner_ctx
        .scoped_term(&wit)
        .map_err(|_| ReconstructError::CoreCheck)?;
    if *wit_sc.core_type() != spec.outer_tys[spec.slot] {
        return Err(ReconstructError::CoreCheck);
    }

    let mut pf = materialize_fact(src, inner_ctx, rec)?;
    for j in 0..m {
        let arg_sc = if j == spec.slot {
            wit_sc.clone()
        } else {
            inner_ctx
                .scoped_term(&CanonicalTerm::Bound(new_outer_idx[j]))
                .map_err(|_| ReconstructError::CoreCheck)?
        };
        pf = rec.prove_forall_elim(pf, arg_sc)?;
    }
    let mut opened_imps: Vec<ScopedCheckedCore<G>> = Vec::with_capacity(spec.imp_index);
    let mut imp_ctx = inner_ctx.clone();
    if spec.imp_index > 0 {
        let inst_stmt = pf.statement().term().clone();
        let mut cur = &inst_stmt;
        for _ in 0..spec.imp_index {
            let CanonicalTerm::Imp(ant_t, rest) = cur else {
                return Err(ReconstructError::CoreCheck);
            };
            let ant_sc = imp_ctx
                .scoped_term(ant_t)
                .map_err(|_| ReconstructError::CoreCheck)?;
            imp_ctx = imp_ctx.extend_hypothesis(ant_sc.clone());
            opened_imps.push(ant_sc);
            cur = rest.as_ref();
        }
        // Weaken `pf` directly into `imp_ctx` (0 extra proof nodes) before discharging `opened_imps`.
        pf = pf.weaken_hypotheses(spec.imp_index);
        for step in 0..spec.imp_index {
            let h_ix = spec.imp_index - 1 - step;
            let h_pf = rec.use_hypothesis_in(&imp_ctx, h_ix)?;
            pf = rec.prove_imp_elim(pf, h_pf)?;
        }
    }

    let eq_ant_term = match pf.statement().term() {
        CanonicalTerm::Imp(ant, _) => ant.as_ref().clone(),
        _ => return Err(ReconstructError::CoreCheck),
    };
    let r = spec.inner_tys.len();
    let mut eq_stack = Vec::with_capacity(r + 1);
    eq_stack.push(imp_ctx.clone());
    let mut cur = &eq_ant_term;
    for expected_ty in &spec.inner_tys {
        let CanonicalTerm::Forall(ty, body) = cur else {
            return Err(ReconstructError::CoreCheck);
        };
        if ty != expected_ty {
            return Err(ReconstructError::CoreCheck);
        }
        let next = eq_stack.last().unwrap().extend_binder(ty.clone());
        eq_stack.push(next);
        cur = body.as_ref();
    }
    let CanonicalTerm::Eq(_, actual_l, actual_r) = cur else {
        return Err(ReconstructError::CoreCheck);
    };
    let eq_ctx = eq_stack.last().unwrap();
    let rhs_side = if spec.flipped { actual_l } else { actual_r };
    let rhs_sc = eq_ctx
        .scoped_term(rhs_side)
        .map_err(|_| ReconstructError::CoreCheck)?;
    let eq_sc = eq_ctx
        .scoped_term(cur)
        .map_err(|_| ReconstructError::CoreCheck)?;
    let mut ant_pf = rec.prove_refl(&rhs_sc)?;
    if ant_pf.statement().term() != eq_sc.term() {
        ant_pf = rec.prove_convert_in(eq_ctx, ant_pf, &eq_sc)?;
    }
    for (outer_c, ty) in eq_stack[..r].iter().zip(spec.inner_tys.iter()).rev() {
        ant_pf = rec.prove_forall_intro_in(outer_c, ty.clone(), ant_pf)?;
    }

    pf = rec.prove_imp_elim(pf, ant_pf)?;
    for ant_sc in opened_imps.into_iter().rev() {
        pf = rec.prove_imp_intro(ant_sc, pf)?;
    }

    let raw_stmt = pf.statement().term().clone();
    if let Some(norm_stmt) = beta_norm_checked(&raw_stmt, budget)
        .or_else(|| beta_norm_checked_wide(&raw_stmt, budget))
    {
        if norm_stmt != raw_stmt {
            if let Ok(norm_sc) = inner_ctx.scoped_term(&norm_stmt) {
                if let Ok(conv) = rec.prove_convert_in(inner_ctx, pf.clone(), &norm_sc) {
                    pf = conv;
                }
            }
        }
    }

    for (outer_c, ty) in outer_stack[..rem_m].iter().zip(kept_tys.iter()).rev() {
        pf = rec.prove_forall_intro_in(outer_c, ty.clone(), pf)?;
    }
    Ok(pf)
}

/// Run up to 8 chained `HO-DER` eliminations inline on a freshly built lemma `pf` in `ctx`,
/// discharging each intermediate lemma via standard `Cut` (`ImpIntro` + `ImpElim`) so `ctx`
/// stays clean and never waits for a subsequent reduction round.
pub(super) fn eliminate_inline<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    mut pf: BuiltProof<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<BuiltProof<G>, ReconstructError> {
    for _ in 0..8 {
        let cur_term = pf.statement().term().clone();
        let Some(spec) = detect_ho_der(&cur_term) else {
            break;
        };
        if !budget.consume_work(2) {
            break;
        }
        let stmt_sc = pf.statement().clone();
        let ext = ctx.extend_hypothesis(stmt_sc.clone());
        let h_src = hyp_ref(&ext, 0);
        let mut step_rec = rec.clone();
        let Ok(next_in_ext) = prove_ho_der(&ext, h_src, &spec, budget, &mut step_rec) else {
            if let Some(IncompleteReason::Rejected(why)) = step_rec.rejection() {
                return Err(ReconstructError::Rejected(why));
            }
            break;
        };
        let imp = step_rec.prove_imp_intro(stmt_sc, next_in_ext)?;
        pf = step_rec.prove_imp_elim(imp, pf)?;
        *rec = step_rec;
    }
    Ok(pf)
}

impl<G: Clone + Ord> Reduction<G> {
    /// Eliminate higher-order definitional equality antecedents on local hypotheses and
    /// SInE-connected premises, installing the simplified lemmas as `CutLemma` hypotheses.
    pub(super) fn eliminate_ho_eq_antecedents(
        &mut self,
        embedded_premises: &[CanonicalTerm<G>],
        is_connected: &impl Fn(FactRef) -> bool,
        budget: &mut BudgetTracker,
        reconstructor: &mut ProofReconstructor<'_, G>,
    ) -> bool {
        let mut sources: Vec<(FactRef, CanonicalTerm<G>)> = self
            .work_ctx
            .hypotheses()
            .iter()
            .enumerate()
            .map(|(i, h)| (hyp_ref(&self.work_ctx, i), h.term().clone()))
            .collect();
        for (p_ix, emb) in embedded_premises.iter().enumerate() {
            let src = FactRef::Premise(p_ix);
            if is_connected(src) {
                sources.push((src, emb.clone()));
            }
        }
        let mut credit = 0usize;
        let mut added = 0usize;
        for (src, formula) in sources {
            if added >= MAX_HO_DER_PER_ROUND {
                break;
            }
            if self.ho_der_done.contains(&src) {
                continue;
            }
            if !budget.prepay(1, &mut credit) {
                break;
            }
            let mut cur_src = src;
            let mut cur_formula = formula;
            let mut chain_len = 0usize;
            while chain_len < MAX_HO_DER_CHAIN && added < MAX_HO_DER_PER_ROUND {
                let Some(spec) = detect_ho_der(&cur_formula) else {
                    self.ho_der_done.insert(cur_src);
                    break;
                };
                if !budget.consume_work(2) {
                    break;
                }
                let mut trial_rec = reconstructor.clone();
                let Ok(pf) = prove_ho_der(&self.work_ctx, cur_src, &spec, budget, &mut trial_rec)
                else {
                    if trial_rec.rejection().is_some() {
                        return added > 0;
                    }
                    self.ho_der_done.insert(cur_src);
                    break;
                };
                self.ho_der_done.insert(cur_src);
                if chain_len > 0 {
                    // Mark intermediate synthesized `CutLemma`s superseded so `rules()` only
                    // indexes the maximally-eliminated lemma (plus the original source).
                    self.ho_der_superseded.insert(cur_src);
                }
                let stmt_t = pf.statement().term().clone();
                if self.known_hyps.contains(&stmt_t) {
                    break;
                }
                *reconstructor = trial_rec;
                let stmt = pf.statement().clone();
                self.work_ctx = self.work_ctx.extend_hypothesis(stmt.clone());
                self.wrappers.push(HoWrapper::CutLemma { stmt, pf });
                self.known_hyps.insert(stmt_t.clone());
                self.progress = true;
                added += 1;
                cur_src = hyp_ref(&self.work_ctx, 0);
                cur_formula = stmt_t;
                chain_len += 1;
            }
        }
        added > 0
    }
}

// ---------------------------------------------------------------------------
// Bounded First-Order Set Destructive Equality Resolution (Set-DER)
// ---------------------------------------------------------------------------
//
// Simultaneously eliminates `>= 2` leading definitional `Set` equality antecedents
// `x_slot = rhs` (or `rhs = x_slot`) from multi-binder (`>= 4` outer `Set` binders)
// Horn/implication axioms via topological witness resolution + ONE kernel proof pass
// (`ForallElim(wit)` + `ImpElim(prove_refl(wit))`), installing ONLY the final
// simplified lemma via `CutLemma` and shadowing the original bloated premise.

const MIN_SET_DER_BINDERS: usize = 4;
const MIN_SET_DER_ELIMS: usize = 2;
const MAX_SET_DER_RHS_T3: usize = 1_024;
const MAX_SET_DER_RHS_T2: usize = 256;
const MAX_SET_DER_SMALL_RHS: usize = 48;
const MAX_SET_DER_OCC: usize = 3;
const MAX_SET_DER_PER_ROUND: usize = 16;

#[inline]
const fn set_der_max_rhs(tier3: bool) -> usize {
    if tier3 {
        MAX_SET_DER_RHS_T3
    } else {
        MAX_SET_DER_RHS_T2
    }
}

#[inline]
const fn set_der_max_occ(rhs_size: usize, tier3: bool) -> usize {
    if rhs_size <= MAX_SET_DER_SMALL_RHS {
        usize::MAX
    } else if rhs_size <= MAX_SET_DER_RHS_T2 {
        MAX_SET_DER_OCC
    } else if rhs_size <= MAX_SET_DER_RHS_T3 {
        if tier3 {
            if rhs_size.saturating_mul(3) <= 2_560 {
                3
            } else {
                2
            }
        } else {
            // Single-use (`occ <= 1`) substitution strictly shrinks the formula
            // (eliminates `X = rhs` and replaces <= 1 leaf), so zero explosion is possible.
            1
        }
    } else {
        0
    }
}

struct SetDerPlan<G> {
    outer_tys: Vec<CoreType>,
    /// Resolved witnesses in the original `m`-binder de Bruijn space (`None` = kept binder).
    resolved: Vec<Option<CanonicalTerm<G>>>,
    /// Map from eliminated leading-`Imp` index -> eliminated outer binder slot.
    chosen_imps: BTreeMap<usize, usize>,
}

fn count_free_var_occ_bounded<G>(
    term: &CanonicalTerm<G>,
    target_rel: usize,
    limit: usize,
    step_budget: &mut usize,
) -> usize {
    let mut count = 0usize;
    let mut stack = vec![(term, 0usize)];
    while let Some((node, loc)) = stack.pop() {
        if *step_budget == 0 {
            return limit.saturating_add(1);
        }
        *step_budget -= 1;
        match node {
            CanonicalTerm::Bound(i) => {
                if let Some(rel) = i.checked_sub(loc) {
                    if rel == target_rel {
                        count += 1;
                        if count > limit {
                            return count;
                        }
                    }
                }
            }
            _ => {
                let next = loc + usize::from(crate::dag::binds(node));
                for child in crate::dag::children(node) {
                    stack.push((child, next));
                }
            }
        }
    }
    count
}

fn collect_free_outer_slots<G>(term: &CanonicalTerm<G>, m: usize) -> Vec<usize> {
    let mut slots = Vec::new();
    let _ = crate::dag::scoped(term, 0, |node, loc| {
        if let CanonicalTerm::Bound(i) = node {
            if let Some(rel) = i.checked_sub(loc) {
                if rel < m {
                    let slot = m - 1 - rel;
                    if !slots.contains(&slot) {
                        slots.push(slot);
                    }
                }
            }
        }
        Some(())
    });
    slots
}

/// Fast O(1) structural check for whether `formula` qualifies for `Set`-DER at the
/// given tier (`tier3 == false` allows `<= 256` or zero-growth single-use `occ <= 1`
/// up to `1024`; `tier3 == true` allows `<= 1024`).
pub(in crate::engines) fn has_set_der_candidate<G: Clone + Ord>(
    formula: &CanonicalTerm<G>,
    tier3: bool,
) -> bool {
    let max_rhs = set_der_max_rhs(tier3);
    let mut outer_tys = Vec::new();
    let mut cur = formula;
    while let CanonicalTerm::Forall(ty, body) = cur {
        if outer_tys.len() >= MAX_OUTER_BINDERS {
            return false;
        }
        outer_tys.push(ty);
        cur = body.as_ref();
    }
    let m = outer_tys.len();
    if m < MIN_SET_DER_BINDERS
        || outer_tys
            .iter()
            .filter(|ty| ***ty == CoreType::Set)
            .count()
            < MIN_SET_DER_BINDERS
    {
        return false;
    }
    let mut imps: Vec<&CanonicalTerm<G>> = Vec::new();
    for _ in 0..MAX_LEADING_IMPS {
        let CanonicalTerm::Imp(ant, rest) = cur else {
            break;
        };
        imps.push(ant.as_ref());
        cur = rest.as_ref();
    }
    let concl = cur;
    let mut found_slots = BTreeSet::new();
    for (imp_idx, ant) in imps.iter().enumerate() {
        if let CanonicalTerm::Eq(CoreType::Set, l, r) = ant {
            for (lhs, rhs) in [(l.as_ref(), r.as_ref()), (r.as_ref(), l.as_ref())] {
                if let CanonicalTerm::Bound(idx) = lhs {
                    if *idx < m {
                        let slot = m - 1 - *idx;
                        if *outer_tys[slot] == CoreType::Set && !found_slots.contains(&slot) {
                            let sz = term_size_bounded(rhs, MAX_SET_DER_RHS_T3 + 1);
                            let sz_ok = if sz <= max_rhs {
                                true
                            } else if !tier3 && sz <= MAX_SET_DER_RHS_T3 {
                                let occ_lim = set_der_max_occ(sz, false);
                                if occ_lim == 0 {
                                    false
                                } else {
                                    let mut step_budget = 2_048usize;
                                    let mut occ = count_free_var_occ_bounded(
                                        concl,
                                        *idx,
                                        occ_lim,
                                        &mut step_budget,
                                    );
                                    if occ <= occ_lim {
                                        for (j, other_imp) in imps.iter().enumerate() {
                                            if j == imp_idx {
                                                continue;
                                            }
                                            occ = occ.saturating_add(count_free_var_occ_bounded(
                                                other_imp,
                                                *idx,
                                                occ_lim - occ,
                                                &mut step_budget,
                                            ));
                                            if occ > occ_lim {
                                                break;
                                            }
                                        }
                                    }
                                    occ <= occ_lim
                                }
                            } else {
                                false
                            };
                            if sz_ok && !free_var_present(rhs, *idx) {
                                found_slots.insert(slot);
                                if found_slots.len() >= MIN_SET_DER_ELIMS {
                                    return true;
                                }
                                break;
                            }
                        }
                    }
                }
            }
        }
    }
    false
}

fn detect_set_der<G: Clone + Ord>(
    formula: &CanonicalTerm<G>,
    tier3: bool,
) -> Option<SetDerPlan<G>> {
    let mut outer_tys = Vec::new();
    let mut cur = formula;
    while let CanonicalTerm::Forall(ty, body) = cur {
        if outer_tys.len() >= MAX_OUTER_BINDERS {
            return None;
        }
        outer_tys.push(ty.clone());
        cur = body.as_ref();
    }
    let m = outer_tys.len();
    if m < MIN_SET_DER_BINDERS
        || outer_tys.iter().filter(|ty| **ty == CoreType::Set).count() < MIN_SET_DER_BINDERS
    {
        return None;
    }
    let mut imps: Vec<&CanonicalTerm<G>> = Vec::new();
    for _ in 0..MAX_LEADING_IMPS {
        let CanonicalTerm::Imp(ant, rest) = cur else {
            break;
        };
        imps.push(ant.as_ref());
        cur = rest.as_ref();
    }
    let concl = cur;
    if imps.len() < MIN_SET_DER_ELIMS {
        return None;
    }

    // Collect the smallest qualifying definitional `Set` equality per outer `Set` slot.
    let mut best_for_slot: BTreeMap<usize, (usize, usize, &CanonicalTerm<G>)> = BTreeMap::new();
    for (imp_idx, ant) in imps.iter().enumerate() {
        let CanonicalTerm::Eq(CoreType::Set, l, r) = ant else {
            continue;
        };
        for (lhs, rhs) in [(l.as_ref(), r.as_ref()), (r.as_ref(), l.as_ref())] {
            let CanonicalTerm::Bound(idx) = lhs else {
                continue;
            };
            if *idx >= m {
                continue;
            }
            let slot = m - 1 - *idx;
            if outer_tys[slot] != CoreType::Set {
                continue;
            }
            let sz = term_size_bounded(rhs, MAX_SET_DER_RHS_T3 + 1);
            if sz > MAX_SET_DER_RHS_T3 || free_var_present(rhs, *idx) {
                continue;
            }
            let replace = match best_for_slot.get(&slot) {
                None => true,
                Some(&(prev_sz, _, _)) => sz < prev_sz,
            };
            if replace {
                best_for_slot.insert(slot, (sz, imp_idx, rhs));
            }
            break;
        }
    }
    if best_for_slot.len() < MIN_SET_DER_ELIMS {
        return None;
    }

    // Filter out large RHS candidates that occur too frequently in the remaining formula,
    // recording each surviving candidate's bounded occurrence count so post-substitution
    // witness growth also respects `set_der_max_occ`.
    let mut cands: BTreeMap<usize, (usize, usize, usize, &CanonicalTerm<G>)> = BTreeMap::new();
    for (slot, (sz, imp_idx, rhs)) in best_for_slot {
        let max_occ = set_der_max_occ(sz, tier3);
        if max_occ == 0 {
            continue;
        }
        let target_rel = m - 1 - slot;
        let check_cap = max_occ.min(MAX_SET_DER_OCC);
        let mut step_budget = 4_096usize;
        let mut occ = count_free_var_occ_bounded(concl, target_rel, check_cap, &mut step_budget);
        if occ <= check_cap {
            for (j, other_imp) in imps.iter().enumerate() {
                if j == imp_idx {
                    continue;
                }
                occ = occ.saturating_add(count_free_var_occ_bounded(
                    other_imp,
                    target_rel,
                    check_cap - occ,
                    &mut step_budget,
                ));
                if occ > check_cap {
                    break;
                }
            }
        }
        if occ <= max_occ {
            cands.insert(slot, (sz, occ, imp_idx, rhs));
        }
    }
    if cands.len() < MIN_SET_DER_ELIMS {
        return None;
    }

    // Topological witness resolution: eliminate dependency-free candidates first, breaking any
    // mutual cycle or over-budget expansion cleanly by keeping that binder un-eliminated.
    let mut deps: BTreeMap<usize, Vec<usize>> = cands
        .iter()
        .map(|(&slot, &(_, _, _, rhs))| (slot, collect_free_outer_slots(rhs, m)))
        .collect();
    let mut resolved: Vec<Option<CanonicalTerm<G>>> = vec![None; m];
    let mut chosen_imps: BTreeMap<usize, usize> = BTreeMap::new();
    while !cands.is_empty() {
        let ready = cands
            .keys()
            .copied()
            .find(|slot| {
                deps[slot]
                    .iter()
                    .all(|d| *d == *slot || !cands.contains_key(d))
            });
        let Some(slot) = ready else {
            // Break a mutual cycle by keeping the candidate with the largest RHS as a binder.
            let drop_slot = cands
                .iter()
                .max_by_key(|&(&s, &(sz, _, _, _))| (sz, s))
                .map(|(&s, _)| s)?;
            cands.remove(&drop_slot);
            deps.remove(&drop_slot);
            continue;
        };
        let (_, occ, imp_idx, rhs) = cands.remove(&slot)?;
        deps.remove(&slot);
        let subst_rhs = crate::dag::scoped_replace(rhs, 0, |node, loc| {
            let CanonicalTerm::Bound(i) = node else {
                return Ok(None);
            };
            let Some(rel) = i.checked_sub(loc) else {
                return Ok(None);
            };
            if rel < m {
                let j = m - 1 - rel;
                if let Some(ref w) = resolved[j] {
                    return Ok(Some(felix_core::shift_canonical(loc, 0, w)));
                }
            }
            Ok(None)
        })?;
        let subst_sz = term_size_bounded(&subst_rhs, MAX_SET_DER_RHS_T3 + 1);
        let subst_ok = subst_sz <= MAX_SET_DER_RHS_T2
            || (subst_sz <= MAX_SET_DER_RHS_T3 && occ <= 1)
            || (tier3
                && subst_sz <= MAX_SET_DER_RHS_T3
                && (occ <= 2 || (occ <= 3 && subst_sz.saturating_mul(occ) <= 2_560)));
        if subst_ok {
            resolved[slot] = Some(subst_rhs);
            chosen_imps.insert(imp_idx, slot);
        }
    }
    if chosen_imps.len() < MIN_SET_DER_ELIMS {
        return None;
    }
    Some(SetDerPlan {
        outer_tys,
        resolved,
        chosen_imps,
    })
}

fn prove_set_der<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    src: FactRef,
    plan: &SetDerPlan<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<BuiltProof<G>, ReconstructError> {
    let m = plan.outer_tys.len();
    let rem_m = m.saturating_sub(plan.chosen_imps.len());
    let mut outer_stack = Vec::with_capacity(rem_m + 1);
    outer_stack.push(ctx.clone());
    let mut kept_tys = Vec::with_capacity(rem_m);
    let mut new_outer_idx = vec![usize::MAX; m];
    let mut rank = 0usize;
    for (j, ty) in plan.outer_tys.iter().enumerate() {
        if plan.resolved[j].is_none() {
            new_outer_idx[j] = rem_m - 1 - rank;
            rank += 1;
            kept_tys.push(ty.clone());
            let next = outer_stack.last().unwrap().extend_binder(ty.clone());
            outer_stack.push(next);
        }
    }
    let inner_ctx = outer_stack.last().unwrap();

    // Remap every resolved witness from original `m`-binder space into `inner_ctx` (`rem_m` binders).
    let mut wit_sc: Vec<Option<ScopedCheckedCore<G>>> = vec![None; m];
    for j in 0..m {
        if let Some(ref w) = plan.resolved[j] {
            let remapped = crate::dag::scoped_replace(w, 0, |node, loc| {
                let CanonicalTerm::Bound(i) = node else {
                    return Ok(None);
                };
                let Some(rel) = i.checked_sub(loc) else {
                    return Ok(None);
                };
                let target = if rel < m {
                    let s = m - 1 - rel;
                    let idx = new_outer_idx[s];
                    if idx == usize::MAX {
                        return Err(());
                    }
                    loc.checked_add(idx).ok_or(())?
                } else {
                    let amb = rel - m;
                    loc.checked_add(rem_m)
                        .and_then(|x| x.checked_add(amb))
                        .ok_or(())?
                };
                Ok((target != *i).then_some(CanonicalTerm::Bound(target)))
            })
            .ok_or(ReconstructError::CoreCheck)?;
            let sc = inner_ctx
                .scoped_term(&remapped)
                .map_err(|_| ReconstructError::CoreCheck)?;
            if *sc.core_type() != CoreType::Set {
                return Err(ReconstructError::CoreCheck);
            }
            wit_sc[j] = Some(sc);
        }
    }

    let mut pf = materialize_fact(src, inner_ctx, rec)?;
    for j in 0..m {
        let arg_sc = if let Some(ref sc) = wit_sc[j] {
            sc.clone()
        } else {
            inner_ctx
                .scoped_term(&CanonicalTerm::Bound(new_outer_idx[j]))
                .map_err(|_| ReconstructError::CoreCheck)?
        };
        pf = rec.prove_forall_elim(pf, arg_sc)?;
    }

    let last_elim_imp = *plan
        .chosen_imps
        .keys()
        .next_back()
        .ok_or(ReconstructError::CoreCheck)?;
    let mut kept_imps: Vec<ScopedCheckedCore<G>> = Vec::new();
    let mut imp_ctx = inner_ctx.clone();
    {
        let inst_stmt = pf.statement().term().clone();
        let mut cur = &inst_stmt;
        for step in 0..=last_elim_imp {
            let CanonicalTerm::Imp(ant_t, rest) = cur else {
                return Err(ReconstructError::CoreCheck);
            };
            if !plan.chosen_imps.contains_key(&step) {
                let ant_sc = imp_ctx
                    .scoped_term(ant_t)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                imp_ctx = imp_ctx.extend_hypothesis(ant_sc.clone());
                kept_imps.push(ant_sc);
            }
            cur = rest.as_ref();
        }
    }
    let n_kept = kept_imps.len();
    if n_kept > 0 {
        pf = pf.weaken_hypotheses(n_kept);
    }
    let mut kept_pos = 0usize;
    for step in 0..=last_elim_imp {
        if plan.chosen_imps.contains_key(&step) {
            let (eq_ant, r_side) = match pf.statement().term() {
                CanonicalTerm::Imp(ant, _) => match ant.as_ref() {
                    CanonicalTerm::Eq(CoreType::Set, l, r) => (ant.as_ref().clone(), if l == r {
                        r.as_ref().clone()
                    } else {
                        return Err(ReconstructError::CoreCheck);
                    }),
                    _ => return Err(ReconstructError::CoreCheck),
                },
                _ => return Err(ReconstructError::CoreCheck),
            };
            let r_sc = imp_ctx
                .scoped_term(&r_side)
                .map_err(|_| ReconstructError::CoreCheck)?;
            let mut refl_pf = rec.prove_refl(&r_sc)?;
            if refl_pf.statement().term() != &eq_ant {
                let eq_sc = imp_ctx
                    .scoped_term(&eq_ant)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                refl_pf = rec.prove_convert_in(&imp_ctx, refl_pf, &eq_sc)?;
            }
            pf = rec.prove_imp_elim(pf, refl_pf)?;
        } else {
            let h_ix = n_kept - 1 - kept_pos;
            let h_pf = rec.use_hypothesis_in(&imp_ctx, h_ix)?;
            pf = rec.prove_imp_elim(pf, h_pf)?;
            kept_pos += 1;
        }
    }
    for ant_sc in kept_imps.into_iter().rev() {
        pf = rec.prove_imp_intro(ant_sc, pf)?;
    }

    let raw_stmt = pf.statement().term().clone();
    if has_beta_redex(&raw_stmt) {
        if let Some(norm_stmt) = beta_norm_checked(&raw_stmt, budget)
            .or_else(|| beta_norm_checked_wide(&raw_stmt, budget))
        {
            if norm_stmt != raw_stmt {
                if let Ok(norm_sc) = inner_ctx.scoped_term(&norm_stmt) {
                    if let Ok(conv) = rec.prove_convert_in(inner_ctx, pf.clone(), &norm_sc) {
                        pf = conv;
                    }
                }
            }
        }
    }

    for (outer_c, ty) in outer_stack[..rem_m].iter().zip(kept_tys.iter()).rev() {
        pf = rec.prove_forall_intro_in(outer_c, ty.clone(), pf)?;
    }
    Ok(pf)
}

impl<G: Clone + Ord> Reduction<G> {
    /// Simultaneously eliminate `>= 2` leading `Set` definitional equality antecedents
    /// from multi-binder (`>= 4` outer `Set` binders) hypotheses and SInE-connected premises,
    /// installing the single simplified lemma via `CutLemma` and shadowing simplified premises.
    pub(super) fn eliminate_set_der(
        &mut self,
        embedded_premises: &[CanonicalTerm<G>],
        shadowed_premises: &mut BTreeSet<usize>,
        is_connected: &impl Fn(FactRef) -> bool,
        budget: &mut BudgetTracker,
        reconstructor: &mut ProofReconstructor<'_, G>,
    ) -> bool {
        let mut sources: Vec<(FactRef, CanonicalTerm<G>)> = self
            .work_ctx
            .hypotheses()
            .iter()
            .enumerate()
            .map(|(i, h)| (hyp_ref(&self.work_ctx, i), h.term().clone()))
            .collect();
        for (p_ix, emb) in embedded_premises.iter().enumerate() {
            let src = FactRef::Premise(p_ix);
            if !shadowed_premises.contains(&p_ix) && is_connected(src) {
                sources.push((src, emb.clone()));
            }
        }
        let mut credit = 0usize;
        let mut added = 0usize;
        for (src, formula) in sources {
            if added >= MAX_SET_DER_PER_ROUND || reconstructor.rejection().is_some() {
                break;
            }
            if self.set_der_done.contains(&src) {
                continue;
            }
            if !budget.prepay(1, &mut credit) {
                break;
            }
            if !has_set_der_candidate(&formula, budget.is_tier3()) {
                self.set_der_done.insert(src);
                continue;
            }
            let Some(plan) = detect_set_der(&formula, budget.is_tier3()) else {
                self.set_der_done.insert(src);
                continue;
            };
            if !budget.consume_work(2 + plan.chosen_imps.len()) {
                break;
            }
            let orig_sz = term_size_bounded(&formula, 4_096);
            let max_new_sz = orig_sz.saturating_mul(4).saturating_add(256);
            let mut trial_rec = reconstructor.clone();
            let Ok(pf) = prove_set_der(&self.work_ctx, src, &plan, budget, &mut trial_rec) else {
                if trial_rec.rejection().is_some() {
                    return added > 0;
                }
                self.set_der_done.insert(src);
                continue;
            };
            self.set_der_done.insert(src);
            if term_size_bounded(pf.statement().term(), max_new_sz.saturating_add(1)) > max_new_sz {
                continue;
            }
            if let FactRef::Premise(p_ix) = src {
                shadowed_premises.insert(p_ix);
                self.shadowed_premises.insert(p_ix);
            }
            let stmt_t = pf.statement().term().clone();
            if self.known_hyps.contains(&stmt_t) {
                continue;
            }
            *reconstructor = trial_rec;
            let stmt = pf.statement().clone();
            self.work_ctx = self.work_ctx.extend_hypothesis(stmt.clone());
            self.wrappers.push(HoWrapper::CutLemma { stmt, pf });
            self.known_hyps.insert(stmt_t);
            self.set_der_done.insert(hyp_ref(&self.work_ctx, 0));
            self.progress = true;
            added += 1;
        }
        added > 0
    }
}

/// Apply `Set`-DER once at a root context (e.g. before `goal_split` splits a multi-conjunct
/// goal) so all conjunct leaves share the simplified lemma and omit bloated premises.
///
/// Returns `(extended_ctx, cut_lemmas, kept_premise_indices)` when at least one premise
/// was simplified; leaves `rec` untouched on no-op or failure.
pub(in crate::engines) fn apply_root_set_der<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    premises: &[crate::SolverPremise<'_, G>],
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<(
    ProofContext<G>,
    Vec<(ScopedCheckedCore<G>, BuiltProof<G>)>,
    Vec<usize>,
)> {
    let mut work_ctx = ctx.clone();
    let mut cuts: Vec<(ScopedCheckedCore<G>, BuiltProof<G>)> = Vec::new();
    let mut shadowed = BTreeSet::new();
    let mut known: BTreeSet<CanonicalTerm<G>> =
        ctx.hypotheses().iter().map(|h| h.term().clone()).collect();
    let mut credit = 0usize;
    for (p_ix, prem) in premises.iter().enumerate() {
        if cuts.len() >= 8 || rec.rejection().is_some() {
            break;
        }
        if !budget.prepay(1, &mut credit) {
            break;
        }
        let formula = prem.fact.term();
        if !has_set_der_candidate(formula, budget.is_tier3()) {
            continue;
        }
        let Some(plan) = detect_set_der(formula, budget.is_tier3()) else {
            continue;
        };
        if !budget.consume_work(2 + plan.chosen_imps.len()) {
            break;
        }
        let orig_sz = term_size_bounded(formula, 4_096);
        let max_new_sz = orig_sz.saturating_mul(2).saturating_add(64);
        let mut trial_rec = rec.clone();
        let Ok(pf) = prove_set_der(
            &work_ctx,
            FactRef::Premise(p_ix),
            &plan,
            budget,
            &mut trial_rec,
        ) else {
            if trial_rec.rejection().is_some() {
                return None;
            }
            continue;
        };
        if term_size_bounded(pf.statement().term(), max_new_sz.saturating_add(1)) > max_new_sz {
            continue;
        }
        shadowed.insert(p_ix);
        let stmt_t = pf.statement().term().clone();
        if known.insert(stmt_t) {
            *rec = trial_rec;
            let stmt = pf.statement().clone();
            work_ctx = work_ctx.extend_hypothesis(stmt.clone());
            cuts.push((stmt, pf));
        }
    }
    if shadowed.is_empty() {
        return None;
    }
    let kept: Vec<usize> = (0..premises.len())
        .filter(|ix| !shadowed.contains(ix))
        .collect();
    Some((work_ctx, cuts, kept))
}
