//! Canonical unfolding under the current hypothesis and definition scope.
use super::cooperative::try_prove_by_local_cc;
use super::evidence::{split_hyp_leaves_shallow, try_direct_hit};
use super::relevance::{primary_observation_head, RelevanceKeys};
use super::rules::{push_split_source, try_backward_chain};
use super::*;

/// Fast 1-step goal-relevant hypothesis unfold + zero-split local CC:
/// unfolds up to 8 highest-overlap positive `Membership`/`Predicate` hypotheses and immediately
/// checks `try_direct_hit` + `try_prove_by_local_cc` (closing e.g. `f ∈ funs(U, B) ⊢ dom(f) ⊆ M`
/// and `a ∈ dom(f)` in `component_within_package` without unfolding `subseteq`/`funs`/`dom`!).
pub(super) fn try_relevant_hyp_unfold_cc(
    st: &mut DriverState<'_>,
    ctx: &ProofContext<GlobalId>,
    goal: &ScopedCheckedCore<GlobalId>,
    require_canon: bool,
) -> Result<Option<BuiltProof<GlobalId>>, ObviousError> {
    if st.refutation_work == 0 || ctx.hypotheses().is_empty() {
        return Ok(None);
    }
    let keys = RelevanceKeys::from_term(goal.term());
    if keys.is_empty() {
        return Ok(None);
    }
    let mut ranked: Vec<(usize, usize)> = Vec::new();
    for h_ix in 0..ctx.hypotheses().len() {
        let ht = ctx.hypotheses()[h_ix].term();
        let sc = keys.score(ht);
        if sc > 0 {
            ranked.push((sc, h_ix));
        }
    }
    if ranked.is_empty() {
        return Ok(None);
    }
    ranked.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
    // Fair per-head round-robin so duplicate `_ ∈ ℂ` hypotheses cannot starve `D ⊆ ℂ`!
    let mut head_counts: HashMap<Option<GlobalId>, usize> = HashMap::new();
    let mut rr: Vec<(usize, usize, usize)> = Vec::with_capacity(ranked.len());
    for (sc, h_ix) in ranked {
        let hk = primary_observation_head(ctx.hypotheses()[h_ix].term());
        let entry = head_counts.entry(hk).or_insert(0);
        let occ = *entry;
        *entry += 1;
        rr.push((occ, sc, h_ix));
    }
    rr.sort_by(|a, b| {
        a.0.cmp(&b.0)
            .then_with(|| b.1.cmp(&a.1))
            .then_with(|| a.2.cmp(&b.2))
    });
    let existing: HashSet<&CanonicalTerm<GlobalId>> =
        ctx.hypotheses().iter().map(|h| h.term()).collect();
    let saved = st.auto_len();
    let mut unfolded_batch: Vec<(ScopedCheckedCore<GlobalId>, BuiltProof<GlobalId>)> = Vec::new();
    let mut batch_seen: HashSet<CanonicalTerm<GlobalId>> = HashSet::new();
    for (_, _, h_ix) in rr.into_iter().take(24) {
        if unfolded_batch.len() >= 16 {
            break;
        }
        let Ok(hp) = hypothesis_proof(ctx, HypothesisIx(h_ix)) else {
            continue;
        };
        let mut leaves = Vec::new();
        push_split_source(&mut leaves, hp, false, 16);
        for (lp, _) in leaves {
            if unfolded_batch.len() >= 16 {
                break;
            }
            let lt = lp.statement().term();
            if keys.score(lt) == 0 {
                continue;
            }
            for obs in observe_proposition_roots(lt) {
                if !matches!(
                    obs,
                    RootObservation::Membership { negated: false, .. }
                        | RootObservation::Predicate { negated: false, .. }
                ) {
                    continue;
                }
                let mut w = st.focused_work;
                let specs_res = st.specialize_for_observation(ctx, &obs, &mut w);
                st.commit_focused(w);
                let specs = specs_res?;
                for (kind, eq_pf) in specs {
                    let Some(prop_eq) = lift_observation_prop_eq(ctx, &obs, kind, eq_pf) else {
                        continue;
                    };
                    if let Some(unf_pf) = transport_prop_proof(
                        ctx,
                        prop_eq,
                        lp.clone(),
                        false,
                        &mut st.pool,
                        &mut st.stats.conversion_work_consumed,
                    )? {
                        let ut = unf_pf.statement().term();
                        if !existing.contains(ut) && batch_seen.insert(ut.clone()) {
                            let u_sc = unf_pf.statement().clone();
                            unfolded_batch.push((u_sc, unf_pf));
                        }
                    }
                }
            }
        }
    }
    if unfolded_batch.is_empty() {
        st.truncate_auto(saved);
        return Ok(None);
    }
    unfolded_batch.reverse();
    // Prevent dead-beta-redex canonical laundering (`R13-G6-B38`, `R14-G3-F2`) whenever the
    // request itself requires canonical definition evidence (`st.requirement == MustUseCanonicalDefinition`),
    // even inside recursive frames whose local `require_canon == false`. When
    // `st.requirement == AnyObviousProof`, skip redundant subset shrinking so we do not discard
    // valid proofs or repeat refutation searches unnecessarily.
    let must_shrink =
        require_canon || st.requirement == ProofRequirement::MustUseCanonicalDefinition;
    let mut subset = unfolded_batch;
    while !subset.is_empty() {
        let mut ext_ctx = ctx.clone();
        for (u_sc, _) in &subset {
            ext_ctx = ext_ctx.extend_hypothesis(u_sc.clone());
        }
        let attempt_saved = st.auto_len();
        let hit = if let Some(p) = try_direct_hit(st, &ext_ctx, goal, false)? {
            Some(p)
        } else if let Some(p) = try_prove_by_local_cc(st, &ext_ctx, goal, false)? {
            Some(p)
        } else {
            // Try a single zero-refutation depth-1 backward-chaining step over the newly unfolded
            // relevant hypotheses (e.g. `suc(j) ⊆ naturals` -> `∀y. y ∈ suc(j) → y ∈ naturals`
            // closing `t ∈ naturals` before unfolding `naturals` or unrelated `ring(R)`!).
            let saved_bf = st.best_failure.clone();
            let bc = st.with_budget_slice(
                BudgetSlice {
                    premise_queries: Some(0),
                    ..Default::default()
                },
                |st| try_backward_chain(st, &ext_ctx, goal, 1, 0, false),
            );
            match bc? {
                Some(p) => Some(p),
                None => {
                    st.best_failure = saved_bf;
                    None
                }
            }
        };
        let Some(mut res_pf) = hit else {
            st.truncate_auto(saved);
            return Ok(None);
        };
        if must_shrink {
            let batch_len = subset.len();
            let (_, used_hyps) = res_pf.derivation().used_imports_and_external_hypotheses();
            let used_flags: Vec<bool> = (0..batch_len)
                .map(|idx| used_hyps.contains(&HypothesisIx(batch_len - 1 - idx)))
                .collect();
            let any_used = used_flags.iter().any(|&u| u);
            if !any_used {
                if require_canon {
                    st.saw_non_canonical_proof = true;
                }
                st.truncate_auto(saved);
                return Ok(None);
            }
            let has_unused = used_flags.iter().any(|&u| !u);
            if has_unused {
                st.truncate_auto(attempt_saved);
                subset = subset
                    .into_iter()
                    .zip(used_flags)
                    .filter_map(|(item, keep)| keep.then_some(item))
                    .collect();
                continue;
            }
            let canon_ok = !require_canon
                || st.proof_satisfies_requirement(&ext_ctx, &res_pf, true)
                || subset
                    .iter()
                    .any(|(_, u_pf)| st.proof_satisfies_requirement(ctx, u_pf, true));
            if !canon_ok {
                st.saw_non_canonical_proof = true;
                st.truncate_auto(saved);
                return Ok(None);
            }
        }
        for (idx, (u_sc, u_pf)) in subset.into_iter().enumerate().rev() {
            let imp = implication_introduction_proof(u_sc, res_pf)
                .map_err(|_| ObviousError::IntegrityFailure)?;
            let u_pf_w = if idx == 0 {
                u_pf
            } else {
                u_pf.weaken_hypotheses(idx)
            };
            res_pf = implication_elimination_proof(imp, u_pf_w)
                .map_err(|_| ObviousError::IntegrityFailure)?;
        }
        return Ok(Some(res_pf));
    }
    st.truncate_auto(saved);
    Ok(None)
}

/// Unfold one of `goal`'s 5 `RootObservation` slots via `DefinitionCatalogue` and recursively
/// prove the unfolded goal (`Predicate`, `Membership`, `EqualityLeft`, `EqualityRight`,
/// `PredicateArgument`)!
pub(super) fn try_focused_unfold_goal(
    st: &mut DriverState<'_>,
    ctx: &ProofContext<GlobalId>,
    goal: &ScopedCheckedCore<GlobalId>,
    depth: usize,
    rec_depth: usize,
    allow_refutation: bool,
) -> Result<Option<BuiltProof<GlobalId>>, ObviousError> {
    let bdepth = ctx.types().len();
    let obs_list = observe_proposition_roots(goal.term());
    if obs_list.is_empty() {
        // Unfold closed (non-witness-dependent) defined subterms inside an existential goal
        // body `∃v:τ. B(v)` — e.g. `selector_present` `∃v. (sel, v) ∈ abbr(a, p)` inside
        // `exact struct` statements (`tower_history_system_is_system`!) — reconstructed purely
        // via `∃E + eq_mp + ∃I`.
        if let Some((w_ty, body_sc)) = open_scoped_exists(goal) {
            let inner_obs = observe_proposition_roots(body_sc.term());
            if inner_obs.is_empty() {
                return Ok(None);
            }
            st.unfolded_goals.push((bdepth, goal.term().clone()));
            let ex_res = (|| -> Result<Option<BuiltProof<GlobalId>>, ObviousError> {
                let ext = ctx.extend_binder(w_ty.clone());
                let goal_w = felix_core::weaken_checked_scoped_core(w_ty.clone(), goal);
                let Some((_, body_w)) = open_scoped_exists(&goal_w) else {
                    return Ok(None);
                };
                for obs in &inner_obs {
                    let (negated, closed_target) = match obs {
                        RootObservation::Membership {
                            negated, set_term, ..
                        } => (*negated, set_term),
                        RootObservation::Predicate {
                            negated,
                            defined_term,
                            ..
                        }
                        | RootObservation::PredicateArgument {
                            negated,
                            defined_term,
                            ..
                        } => (*negated, defined_term),
                        _ => continue,
                    };
                    if crate::obvious::template::unshift_if_closed_under(1, closed_target).is_none()
                    {
                        continue;
                    }
                    let saved = st.auto_len();
                    let mut w = st.focused_work;
                    let specs_res = st.specialize_for_observation(&ext, obs, &mut w);
                    st.commit_focused(w);
                    let specs = specs_res?;
                    for (kind, eq_pf) in specs {
                        if matches!(obs, RootObservation::Membership { .. })
                            && kind == crate::obvious::DefinitionViewKind::Membership
                        {
                            continue;
                        }
                        let Some(prop_eq) = lift_observation_prop_eq(&ext, obs, kind, eq_pf) else {
                            continue;
                        };
                        let Some((_, _, rhs_sc)) = split_scoped_equality(prop_eq.statement())
                        else {
                            continue;
                        };
                        let new_body_sc = if negated {
                            let Some(nb) = felix_core::negate_scoped_core(&rhs_sc) else {
                                continue;
                            };
                            nb
                        } else {
                            rhs_sc
                        };
                        if new_body_sc == body_sc {
                            continue;
                        }
                        let Ok(sub_goal) = ctx.scoped_term(&CanonicalTerm::exists(
                            w_ty.clone(),
                            new_body_sc.term().clone(),
                        )) else {
                            continue;
                        };
                        if sub_goal == *goal {
                            continue;
                        }
                        if let Some(sub_pf) = prove_focused(
                            st,
                            ctx,
                            &sub_goal,
                            depth - 1,
                            rec_depth + 1,
                            allow_refutation,
                            false,
                        )? {
                            let ext_h = ext.extend_hypothesis(new_body_sc.clone());
                            if let (Ok(h0), Some(sym_eq), Ok(w_var)) = (
                                hypothesis_proof(&ext_h, HypothesisIx(0)),
                                st.try_eq_sym(&ext, prop_eq)?,
                                ext_h.scoped_term(&CanonicalTerm::Bound(0)),
                            ) {
                                let sym_w = sym_eq.weaken_hypotheses(1);
                                if let Some(orig_body_pf) = transport_prop_proof(
                                    &ext_h,
                                    sym_w,
                                    h0,
                                    negated,
                                    &mut st.pool,
                                    &mut st.stats.conversion_work_consumed,
                                )? {
                                    if let Ok(ex_pf) = existential_introduction_proof(
                                        &ext_h,
                                        w_var,
                                        body_w.clone(),
                                        orig_body_pf,
                                    ) {
                                        if let Ok(imp_pf) =
                                            implication_introduction_proof(new_body_sc, ex_pf)
                                        {
                                            if let Ok(elim) = existential_elimination_proof(
                                                ctx,
                                                sub_pf,
                                                goal.clone(),
                                                imp_pf,
                                            ) {
                                                return Ok(Some(elim));
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    st.truncate_auto(saved);
                }
                Ok(None)
            })();
            st.unfolded_goals.pop();
            return ex_res;
        }
        return Ok(None);
    }
    st.unfolded_goals.push((bdepth, goal.term().clone()));
    let body_res = (|| -> Result<Option<BuiltProof<GlobalId>>, ObviousError> {
        let mut found = None;
        // Fast symmetric dual-endpoint unfold for `f(a1..ak) = f(b1..bk)` (e.g.
        // `supportPointwiseBinary(I,b1,f1,g1) = supportPointwiseBinary(I,b2,f2,g2)`):
        // unfold BOTH sides in a single depth step BEFORE recursively unfolding the inner LHS head!
        if st.endpoint_apps_rem >= 2 && obs_list.len() >= 2 {
            if let (
                RootObservation::EqualityLeft {
                    negated: false,
                    op_ty: ref l_ty,
                    subject: ref l_subj,
                    ..
                },
                RootObservation::EqualityRight {
                    negated: false,
                    subject: ref r_subj,
                    ..
                },
            ) = (&obs_list[0], &obs_list[1])
            {
                if l_subj == r_subj {
                    let saved_both = st.auto_len();
                    let mut w = st.focused_work;
                    let l_specs_res = st.specialize_for_observation(ctx, &obs_list[0], &mut w);
                    st.commit_focused(w);
                    let l_specs = l_specs_res?;
                    let r_specs = if l_specs.is_empty() {
                        Vec::new()
                    } else {
                        let mut w2 = st.focused_work;
                        let r_res = st.specialize_for_observation(ctx, &obs_list[1], &mut w2);
                        st.commit_focused(w2);
                        r_res?
                    };
                    if let (Some((_, eq_l)), Some((_, eq_r))) =
                        (l_specs.into_iter().next(), r_specs.into_iter().next())
                    {
                        if let (Some((_, _, lrhs)), Some((_, _, rrhs))) = (
                            split_scoped_equality(eq_l.statement()),
                            split_scoped_equality(eq_r.statement()),
                        ) {
                            if let Ok(both_goal) = ctx.scoped_term(&CanonicalTerm::eq_term(
                                l_ty.clone(),
                                lrhs.term().clone(),
                                rrhs.term().clone(),
                            )) {
                                if both_goal != *goal {
                                    st.endpoint_apps_rem -= 2;
                                    if let Some(mid_pf) = prove_focused(
                                        st,
                                        ctx,
                                        &both_goal,
                                        depth - 1,
                                        rec_depth + 1,
                                        allow_refutation,
                                        false,
                                    )? {
                                        if let (Some(sym_r), Some(step1)) = (
                                            st.try_eq_sym(ctx, eq_r)?,
                                            st.try_eq_trans(ctx, eq_l, mid_pf)?,
                                        ) {
                                            if let Some(full_pf) =
                                                st.try_eq_trans(ctx, step1, sym_r)?
                                            {
                                                return Ok(Some(full_pf));
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    st.truncate_auto(saved_both);
                }
            }
        }
        'outer: for obs in &obs_list {
            let saved = st.auto_len();
            let mut w = st.focused_work;
            let specs_res = st.specialize_for_observation(ctx, obs, &mut w);
            st.commit_focused(w);
            let specs = specs_res?;
            for (kind, eq_pf) in specs {
                match obs {
                    RootObservation::Predicate { negated, .. }
                    | RootObservation::Membership { negated, .. }
                    | RootObservation::PredicateArgument { negated, .. } => {
                        let Some(prop_eq) = lift_observation_prop_eq(ctx, obs, kind, eq_pf) else {
                            continue;
                        };
                        let Some((_, _, rhs_sc)) = split_scoped_equality(prop_eq.statement())
                        else {
                            continue;
                        };
                        let sub_goal = if *negated {
                            let Some(ng) = felix_core::negate_scoped_core(&rhs_sc) else {
                                continue;
                            };
                            ng
                        } else {
                            rhs_sc
                        };
                        if sub_goal == *goal {
                            continue;
                        }
                        if let Some(sub_pf) = prove_focused(
                            st,
                            ctx,
                            &sub_goal,
                            depth - 1,
                            rec_depth + 1,
                            allow_refutation,
                            false,
                        )? {
                            if let Some(sym_eq) = st.try_eq_sym(ctx, prop_eq)? {
                                if let Some(lifted) = transport_prop_proof(
                                    ctx,
                                    sym_eq,
                                    sub_pf,
                                    *negated,
                                    &mut st.pool,
                                    &mut st.stats.conversion_work_consumed,
                                )? {
                                    found = Some(lifted);
                                    break 'outer;
                                }
                            }
                        }
                    }
                    RootObservation::EqualityLeft {
                        negated: false,
                        op_ty,
                        other_side,
                        ..
                    } => {
                        if st.endpoint_apps_rem == 0 {
                            continue;
                        }
                        let Some((_, _, rhs_sc)) = split_scoped_equality(eq_pf.statement()) else {
                            continue;
                        };
                        let Ok(sub_goal) = ctx.scoped_term(&CanonicalTerm::eq_term(
                            op_ty.clone(),
                            rhs_sc.term().clone(),
                            other_side.clone(),
                        )) else {
                            continue;
                        };
                        if sub_goal == *goal {
                            continue;
                        }
                        st.endpoint_apps_rem -= 1;
                        if let Some(sub_pf) = prove_focused(
                            st,
                            ctx,
                            &sub_goal,
                            depth - 1,
                            rec_depth + 1,
                            allow_refutation,
                            false,
                        )? {
                            if let Some(combined) = st.try_eq_trans(ctx, eq_pf, sub_pf)? {
                                found = Some(combined);
                                break 'outer;
                            }
                        }
                    }
                    RootObservation::EqualityRight {
                        negated: false,
                        op_ty,
                        other_side,
                        ..
                    } => {
                        if st.endpoint_apps_rem == 0 {
                            continue;
                        }
                        let Some((_, _, rhs_sc)) = split_scoped_equality(eq_pf.statement()) else {
                            continue;
                        };
                        let Ok(sub_goal) = ctx.scoped_term(&CanonicalTerm::eq_term(
                            op_ty.clone(),
                            other_side.clone(),
                            rhs_sc.term().clone(),
                        )) else {
                            continue;
                        };
                        if sub_goal == *goal {
                            continue;
                        }
                        st.endpoint_apps_rem -= 1;
                        if let Some(sub_pf) = prove_focused(
                            st,
                            ctx,
                            &sub_goal,
                            depth - 1,
                            rec_depth + 1,
                            allow_refutation,
                            false,
                        )? {
                            if let Some(sym) = st.try_eq_sym(ctx, eq_pf)? {
                                if let Some(combined) = st.try_eq_trans(ctx, sub_pf, sym)? {
                                    found = Some(combined);
                                    break 'outer;
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            st.truncate_auto(saved);
        }
        Ok(found)
    })();
    st.unfolded_goals.pop();
    body_res
}

/// Unfold an active hypothesis `H` whose canonical definiens contains a quantifier (`∀`/`∃`),
/// conjunction (`∧`), disjunction (`∨`), or membership (`∈`) and wasn't already added to `ctx`!
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum HypUnfoldMode {
    LocalOnly,
    RelevantOnly,
    All,
}

#[allow(clippy::too_many_arguments)]
pub(super) fn try_focused_unfold_hypothesis(
    st: &mut DriverState<'_>,
    ctx: &ProofContext<GlobalId>,
    goal: &ScopedCheckedCore<GlobalId>,
    depth: usize,
    rec_depth: usize,
    allow_refutation: bool,
    require_canon: bool,
    mode: HypUnfoldMode,
) -> Result<(Option<BuiltProof<GlobalId>>, bool), ObviousError> {
    if depth <= 1 || st.hyp_unfolds_rem == 0 {
        return Ok((None, false));
    }
    let local_only = mode == HypUnfoldMode::LocalOnly;
    let relevant_only = mode == HypUnfoldMode::RelevantOnly;
    let existing: HashSet<&CanonicalTerm<GlobalId>> =
        ctx.hypotheses().iter().map(|h| h.term()).collect();
    // Fair per-head round-robin ordered by goal relevance: the single highest-relevance hypothesis
    // of EVERY distinct predicate/membership head (`occ = 0`) comes before any 2nd duplicate copy,
    // so 15 copies of `_ ∈ ℝ` / `surrealLt` never starve `metric_space(RealMetric)` or
    // `B ⊆ carrier[G]` past the per-scope batch cap (`32`).
    let mut direct_keys = RelevanceKeys::from_term(goal.term());
    if direct_keys.is_empty() {
        for (_, fact) in st.cited_imports {
            direct_keys.extend_from_term(fact.term());
        }
    }
    let mut keys = direct_keys.clone();
    keys.close_under_exact_equalities(ctx, goal.term());
    if relevant_only && keys.is_empty() && matches!(goal.term(), CanonicalTerm::Falsum) {
        let has_exists = ctx.hypotheses().iter().any(|h| {
            split_hyp_leaves_shallow(h.term(), 16)
                .into_iter()
                .any(|leaf| matches!(leaf, CanonicalTerm::Exists(_, _)))
        });
        if has_exists {
            return Ok((None, !ctx.hypotheses().is_empty()));
        }
    }
    let mut skipped_irrelevant = false;
    let mut hyp_order: Vec<(usize, usize, usize)> = if !local_only && ctx.hypotheses().len() > 1 {
        let mut scored: Vec<(usize, usize)> = (0..ctx.hypotheses().len())
            .map(|h_ix| {
                let ht = ctx.hypotheses()[h_ix].term();
                (
                    direct_keys.score(ht).saturating_mul(8) + keys.score(ht),
                    h_ix,
                )
            })
            .collect();
        if relevant_only && !keys.is_empty() {
            let before = scored.len();
            scored.retain(|(sc, _)| *sc > 0);
            skipped_irrelevant = scored.len() < before;
        }
        scored.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
        let mut head_counts: HashMap<Option<GlobalId>, usize> = HashMap::new();
        let mut rr: Vec<(usize, usize, usize)> = Vec::with_capacity(scored.len());
        for (sc, h_ix) in scored {
            let hk = primary_observation_head(ctx.hypotheses()[h_ix].term());
            let entry = head_counts.entry(hk).or_insert(0);
            let occ = *entry;
            *entry += 1;
            rr.push((occ, sc, h_ix));
        }
        rr.sort_by(|a, b| {
            a.0.cmp(&b.0)
                .then_with(|| b.1.cmp(&a.1))
                .then_with(|| a.2.cmp(&b.2))
        });
        rr
    } else if relevant_only && !keys.is_empty() && ctx.hypotheses().len() == 1 {
        let sc = keys.score(ctx.hypotheses()[0].term());
        if sc == 0 {
            skipped_irrelevant = true;
            Vec::new()
        } else {
            vec![(0, sc, 0)]
        }
    } else {
        (0..ctx.hypotheses().len())
            .map(|h_ix| (0, 0, h_ix))
            .collect()
    };
    let mut unfolded_batch: Vec<(ScopedCheckedCore<GlobalId>, BuiltProof<GlobalId>)> = Vec::new();
    let mut batch_seen: HashSet<CanonicalTerm<GlobalId>> = HashSet::new();
    let saved = st.auto_len();
    // Haskell `FocusedCitedDefinitions` (`Driver.hs:6187`): unfold 0-ary positive `Predicate` /
    // `Membership` facts from explicit `st.cited_imports` first (e.g. `linearly_ordered_set(P)`).
    if !local_only {
        for (imp_ix, fact) in st.cited_imports {
            if unfolded_batch.len() >= 32 {
                break;
            }
            if matches!(
                fact.term(),
                CanonicalTerm::Forall(_, _) | CanonicalTerm::Eq(_, _, _)
            ) {
                continue;
            }
            let ip = imported_proof(ctx, *imp_ix, fact);
            let mut leaves = Vec::new();
            push_split_source(&mut leaves, ip, false, 16);
            for (lp, _) in leaves {
                if unfolded_batch.len() >= 32 {
                    break;
                }
                for obs in observe_proposition_roots(lp.statement().term()) {
                    if !matches!(
                        obs,
                        RootObservation::Predicate { .. } | RootObservation::Membership { .. }
                    ) {
                        continue;
                    }
                    let mut w = st.focused_work;
                    let specs_res = st.specialize_for_observation(ctx, &obs, &mut w);
                    st.commit_focused(w);
                    let specs = specs_res?;
                    let negated = matches!(lp.statement().term(), CanonicalTerm::Not(_));
                    for (kind, eq_pf) in specs {
                        let Some(prop_eq) = lift_observation_prop_eq(ctx, &obs, kind, eq_pf) else {
                            continue;
                        };
                        if let Some(unf_pf) = transport_prop_proof(
                            ctx,
                            prop_eq,
                            lp.clone(),
                            negated,
                            &mut st.pool,
                            &mut st.stats.conversion_work_consumed,
                        )? {
                            let ut = unf_pf.statement().term();
                            if !existing.contains(ut) && batch_seen.insert(ut.clone()) {
                                let u_sc = unf_pf.statement().clone();
                                unfolded_batch.push((u_sc, unf_pf));
                            }
                        }
                    }
                }
            }
        }
    }
    let mut pool_exhausted: Option<ObviousError> = None;
    'collect_hyps: for (_, _, h_ix) in hyp_order.drain(..) {
        if unfolded_batch.len() >= 32 {
            break;
        }
        let Ok(hp) = hypothesis_proof(ctx, HypothesisIx(h_ix)) else {
            continue;
        };
        let mut leaves = Vec::new();
        push_split_source(&mut leaves, hp, false, 64);
        for (lp, _) in leaves {
            if unfolded_batch.len() >= 32 {
                break 'collect_hyps;
            }
            for obs in observe_proposition_roots(lp.statement().term()) {
                if !matches!(
                    obs,
                    RootObservation::Predicate { .. } | RootObservation::Membership { .. }
                ) {
                    continue;
                }
                let mut w = st.focused_work;
                let specs_res = if local_only {
                    st.defs.specialize_local_for_observation(
                        ctx,
                        &obs,
                        &mut st.pool,
                        &mut st.stats.conversion_work_consumed,
                        &mut w,
                    )
                } else {
                    st.specialize_for_observation(ctx, &obs, &mut w)
                };
                st.stats.focused_work_consumed += st.focused_work - w;
                st.focused_work = w;
                let specs = match specs_res {
                    Ok(s) => s,
                    Err(e @ ObviousError::ResourceExhausted(ObviousLimit::ConversionPoolLimit))
                        if !unfolded_batch.is_empty() =>
                    {
                        // Do not discard already-unfolded higher-relevance hypotheses (e.g.
                        // `B ⊆ carrier[G]`) when a lower-ranked structure predicate exhausts a
                        // speculative premise conversion slice; re-return `e` below if they fail!
                        pool_exhausted = Some(e);
                        break 'collect_hyps;
                    }
                    Err(e) => return Err(e),
                };
                let negated = matches!(lp.statement().term(), CanonicalTerm::Not(_));
                for (kind, eq_pf) in specs {
                    let Some(prop_eq) = lift_observation_prop_eq(ctx, &obs, kind, eq_pf) else {
                        continue;
                    };
                    let unf_opt = match transport_prop_proof(
                        ctx,
                        prop_eq,
                        lp.clone(),
                        negated,
                        &mut st.pool,
                        &mut st.stats.conversion_work_consumed,
                    ) {
                        Ok(u) => u,
                        Err(
                            e @ ObviousError::ResourceExhausted(ObviousLimit::ConversionPoolLimit),
                        ) if !unfolded_batch.is_empty() => {
                            pool_exhausted = Some(e);
                            break 'collect_hyps;
                        }
                        Err(e) => return Err(e),
                    };
                    if let Some(unf_pf) = unf_opt {
                        let ut = unf_pf.statement().term();
                        if !existing.contains(ut) && batch_seen.insert(ut.clone()) {
                            let u_sc = unf_pf.statement().clone();
                            unfolded_batch.push((u_sc, unf_pf));
                        }
                    }
                }
            }
        }
    }
    if unfolded_batch.is_empty() {
        st.truncate_auto(saved);
        return Ok((None, skipped_irrelevant));
    }
    // Reverse before prepending via `extend_hypothesis` so the newest local hypotheses stay
    // at `HypothesisIx(0)` (matching the reverse elimination loop below with zero permutation blowup!).
    unfolded_batch.reverse();
    // Prevent dead-beta-redex canonical laundering (`R13-G6-B38`, `R14-G3-F2`) whenever the
    // request requires canonical definition evidence (`st.requirement == MustUseCanonicalDefinition`),
    // even inside nested frames whose local `require_canon == false`. Under `AnyObviousProof`,
    // accept the kernel-checked `res_pf` in one pass without discarding valid proofs or
    // repeating refutation searches (preserving ground terms contributed to `Catalogue`).
    let must_shrink =
        require_canon || st.requirement == ProofRequirement::MustUseCanonicalDefinition;
    let mut subset = unfolded_batch;
    while !subset.is_empty() {
        let mut ext_ctx = ctx.clone();
        for (u_sc, _) in &subset {
            ext_ctx = ext_ctx.extend_hypothesis(u_sc.clone());
        }
        let attempt_saved = st.auto_len();
        st.hyp_unfolds_rem -= 1;
        let body_res = prove_focused(
            st,
            &ext_ctx,
            goal,
            depth - 1,
            rec_depth + 1,
            allow_refutation,
            false,
        );
        st.hyp_unfolds_rem += 1;
        let flag_out = if relevant_only {
            skipped_irrelevant
        } else {
            true
        };
        let Some(mut res_pf) = body_res? else {
            st.truncate_auto(saved);
            if let Some(err) = pool_exhausted {
                return Err(err);
            }
            return Ok((None, flag_out));
        };
        if must_shrink {
            let batch_len = subset.len();
            let (_, used_hyps) = res_pf.derivation().used_imports_and_external_hypotheses();
            let used_flags: Vec<bool> = (0..batch_len)
                .map(|idx| used_hyps.contains(&HypothesisIx(batch_len - 1 - idx)))
                .collect();
            let any_used = used_flags.iter().any(|&u| u);
            if !any_used {
                if require_canon {
                    st.saw_non_canonical_proof = true;
                }
                st.truncate_auto(saved);
                return Ok((None, flag_out));
            }
            let has_unused = used_flags.iter().any(|&u| !u);
            if has_unused {
                st.truncate_auto(attempt_saved);
                subset = subset
                    .into_iter()
                    .zip(used_flags)
                    .filter_map(|(item, keep)| keep.then_some(item))
                    .collect();
                continue;
            }
            let canon_ok = !require_canon
                || st.proof_satisfies_requirement(&ext_ctx, &res_pf, true)
                || subset
                    .iter()
                    .any(|(_, u_pf)| st.proof_satisfies_requirement(ctx, u_pf, true));
            if !canon_ok {
                st.saw_non_canonical_proof = true;
                st.truncate_auto(saved);
                return Ok((None, flag_out));
            }
        }
        for (idx, (u_sc, u_pf)) in subset.into_iter().enumerate().rev() {
            let imp = implication_introduction_proof(u_sc, res_pf)
                .map_err(|_| ObviousError::IntegrityFailure)?;
            let u_pf_w = if idx == 0 {
                u_pf
            } else {
                u_pf.weaken_hypotheses(idx)
            };
            res_pf = implication_elimination_proof(imp, u_pf_w)
                .map_err(|_| ObviousError::IntegrityFailure)?;
        }
        return Ok((Some(res_pf), flag_out));
    }
    st.truncate_auto(saved);
    Ok((
        None,
        if relevant_only {
            skipped_irrelevant
        } else {
            true
        },
    ))
}
