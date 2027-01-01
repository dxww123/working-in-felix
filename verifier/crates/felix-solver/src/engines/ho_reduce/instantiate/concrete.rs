use super::*;
impl<G: Clone + Ord> Matches<G> {
    /// Complete partially bound triggers before trying the type-directed fallback.
    /// Also records up to 2 high-arity (`k >= 5`, `bound >= 4`, `1 <= missing <= 4`) ground
    /// partial assignments in `partial_ho_out` so `instantiate` can emit partially-instantiated
    /// lemmas for downstream `HO-DER` elimination.
    pub(super) fn concrete(
        self,
        ax: &HoAxiom<G>,
        cands: &Candidates<G>,
        ho_only_covered: bool,
        has_grounded_proj: bool,
        already_tried: Option<&BTreeSet<Instance<G>>>,
        partial_ho_out: &mut Vec<Vec<Option<CanonicalTerm<G>>>>,
        exact_count_out: &mut usize,
        budget: &mut BudgetTracker,
    ) -> Vec<Instance<G>> {
        let Self {
            ordered: sorted_matches,
            local: local_raw_matches,
            goal: goal_raw_matches,
            relevant_premise: _,
            complete_ground: has_complete_ground,
            connected: ax_connected,
            trigger_head_present,
        } = self;
        let mut concrete_insts: Vec<(usize, Vec<CanonicalTerm<G>>)> = Vec::new();
        // Cross-round `already_tried` skipping applies to `2..=4`-slot symmetric congruence
        // axioms (`ax.symm_cong_pair`, e.g. `cong_sum`, `cong_SUM_IMAGE_1`) up to a bounded
        // cumulative cap, so Round-2+ compound terms aren't crowded out of pairwise joins while
        // general multi-slot axioms (`eps_ax`, `replSep1`, Metamath/Mizar schemas) never flood
        // `work_ctx` with lower-ranked Round-2+ instances!
        let max_cum_tried = if budget.is_tier2() { 36 } else { 18 };
        let use_already_tried = ax.symm_cong_pair.is_some()
            && !ax.triggers.is_empty()
            && !ho_only_covered
            && already_tried.map_or(true, |t| t.len() < max_cum_tried);
        let mut seen_norm_insts: BTreeSet<(usize, Vec<CanonicalTerm<G>>)> = if use_already_tried {
            already_tried.cloned().unwrap_or_default()
        } else {
            BTreeSet::new()
        };
        let max_concrete = if ho_only_covered {
            4
        } else {
            MAX_HO_INSTANCES_PER_AXIOM
        };
        // Stage 0: Emit exact complete single-trigger matches FIRST so partial joins /
        // K-combinator fills never evict direct concrete matches from `max_concrete`!
        let mut partial_singles: Vec<(usize, Vec<Option<CanonicalTerm<G>>>)> = Vec::new();
        for (env_d, opt_args) in &sorted_matches {
            if concrete_insts.len() >= max_concrete {
                break;
            }
            if ho_only_covered && *env_d > 0 {
                continue;
            }
            if *env_d > 0
                && has_complete_ground
                && !local_raw_matches.contains(&(*env_d, opt_args.clone()))
            {
                continue;
            }
            if opt_args.iter().all(Option::is_some) {
                let args: Vec<CanonicalTerm<G>> =
                    opt_args.iter().cloned().map(Option::unwrap).collect();
                let norm_args: Vec<CanonicalTerm<G>> =
                    args.iter().map(|t| beta_norm(t, budget)).collect();
                if seen_norm_insts.insert((*env_d, norm_args)) {
                    concrete_insts.push((*env_d, args));
                }
            } else if *env_d <= 3 && !ho_only_covered {
                partial_singles.push((*env_d, opt_args.clone()));
            }
        }
        // Stage 1-3: Combine complementary partial matches (ground `env_d == 0` first, then
        // parameterized `env_d in 1..=3` for nested congruences inside λ/∀ binders!).
        join_matches_with_goal(
            ax,
            cands,
            &sorted_matches,
            Some(&goal_raw_matches),
            max_concrete,
            &mut concrete_insts,
            &mut seen_norm_insts,
            Some(partial_ho_out),
            Some(exact_count_out),
            budget,
        );
        // Stage 4: Fill single partials (ground first, then parameterized `env_d in 1..=3`) missing 1 slot.
        // Cap speculative single-partial fills so noisy 1/2-slot axioms never starve exact matches,
        // and skip Stage 4 on symmetric congruences (`cong_*`) once real trigger joins already exist
        // (avoids polluting `cong_sum` with reflexive `(f, f)` or unapplied partial apps).
        let stage4_cap = max_concrete.min(6);
        let run_stage4 = !has_grounded_proj
            && !(ax.symm_cong_pair.is_some()
                && (!concrete_insts.is_empty()
                    || already_tried.is_some_and(|t| !t.is_empty())));
        for (env_d, opt_args) in partial_singles {
            if !run_stage4 || concrete_insts.len() >= stage4_cap {
                break;
            }
            if env_d > 0 && has_complete_ground {
                continue;
            }
            let missing: Vec<usize> = opt_args
                .iter()
                .enumerate()
                .filter_map(|(i, o)| o.is_none().then_some(i))
                .collect();
            if missing.len() == 1 {
                let m_slot = missing[0];
                let fill_cands = candidates_for_type(&ax.prefix_types[m_slot], cands, 8);
                for c in fill_cands {
                    let fill_val = if env_d == 0 {
                        c
                    } else {
                        felix_core::shift_canonical(env_d, 0, &c)
                    };
                    let filled: Vec<CanonicalTerm<G>> = opt_args
                        .iter()
                        .enumerate()
                        .map(|(i, o)| {
                            if i == m_slot {
                                fill_val.clone()
                            } else {
                                o.clone().unwrap()
                            }
                        })
                        .collect();
                    let norm_args: Vec<CanonicalTerm<G>> =
                        filled.iter().map(|t| beta_norm(t, budget)).collect();
                    if seen_norm_insts.insert((env_d, norm_args)) {
                        concrete_insts.push((env_d, filled));
                    }
                    if concrete_insts.len() >= stage4_cap {
                        break;
                    }
                }
            }
        }
        if !ho_only_covered && ax_connected && trigger_head_present {
            if ax.triggers.is_empty()
                && ax.prefix_types.len() == 1
                && ax.prefix_types[0] == cands.set_to_prop_ty
            {
                // Triggerless 1-ary `Set -> Prop` schemas (structural induction, comprehension,
                // pure-flex hypotheses like `∀X2:($i>$o). ...`) must NEVER be starved of
                // `type_directed` candidates (`goal_pred_lams`, `exhaustion_lams`, or newly
                // synthesized Round-2 witnesses `λx. x = e0`) even if >= 12 Stage-0 flex-head
                // matches or Round-1 self-matches occurred! Cap Stage-0 matches at 4, then
                // append up to `td_cap` deduplicated `type_directed` candidates (`8` in Tier 1,
                // `12` in Tier 2) and let `instantiate.rs` enforce `MAX_HO_INSTANCES_PER_AXIOM`
                // strictly over genuinely NEW installs.
                if concrete_insts.len() > 4 {
                    concrete_insts.truncate(4);
                    seen_norm_insts = if use_already_tried {
                        already_tried.cloned().unwrap_or_default()
                    } else {
                        BTreeSet::new()
                    };
                    for (env_d, args) in &concrete_insts {
                        let norm_args: Vec<CanonicalTerm<G>> =
                            args.iter().map(|t| beta_norm(t, budget)).collect();
                        seen_norm_insts.insert((*env_d, norm_args));
                    }
                }
                let td_cap = if budget.is_tier2() {
                    max_concrete.min(12)
                } else {
                    max_concrete.min(8)
                };
                for (env_d, args) in type_directed(ax, cands).into_iter().take(td_cap) {
                    let norm_args: Vec<CanonicalTerm<G>> =
                        args.iter().map(|t| beta_norm(t, budget)).collect();
                    if seen_norm_insts.insert((env_d, norm_args)) {
                        concrete_insts.push((env_d, args));
                    }
                }
            } else if concrete_insts.is_empty() && ax.prefix_types.len() <= 3 {
                let cap = max_concrete.min(8);
                for (env_d, args) in type_directed(ax, cands).into_iter().take(cap) {
                    let norm_args: Vec<CanonicalTerm<G>> =
                        args.iter().map(|t| beta_norm(t, budget)).collect();
                    if seen_norm_insts.insert((env_d, norm_args)) {
                        concrete_insts.push((env_d, args));
                    }
                }
            }
        }
        concrete_insts
    }
}
/// Retrieve candidates of type `ty`, supplemented with K-combinator constant-lambda lifts
/// (`λx_1:Set ... λx_d:Set. t`) from lower-arity `sub_ty` buckets when `ty = Set^d -> sub_ty`
/// (`1 <= d <= 4`), unlocking Metamath/HOL constant class instantiations (`ustbasel`, `drngcatALTV`,
/// `vtoclgaf`) without polluting `by_ty`.
fn candidates_for_type<G: Clone + Ord>(
    ty: &CoreType,
    cands: &Candidates<G>,
    limit: usize,
) -> Vec<CanonicalTerm<G>> {
    let mut out: Vec<CanonicalTerm<G>> = Vec::with_capacity(limit);
    if let Some(direct) = cands.by_ty.get(ty) {
        for c in direct.iter().take(limit) {
            if !out.contains(c) {
                out.push(c.clone());
            }
        }
    }
    if out.len() >= limit {
        return out;
    }
    // Peel `1..=4` leading `CoreType::Set` arrows and K-lift compact terms from `by_ty[sub_ty]`.
    let mut sub_ty = ty;
    for drop in 1..=4usize {
        let CoreType::Arrow(dom, cod) = sub_ty else {
            break;
        };
        if **dom != CoreType::Set {
            break;
        }
        sub_ty = cod.as_ref();
        let Some(sub_cands) = cands.by_ty.get(sub_ty) else {
            continue;
        };
        // Prioritize `Global` constants (like `ccdr`, `ccrg`, `ccusgr`) before ambient `Bound`
        // variables and compact compound terms when K-lifting into constant lambdas.
        for tier in 0..3u8 {
            for t in sub_cands {
                if out.len() >= limit {
                    return out;
                }
                let matches_tier = match tier {
                    0 => matches!(t, CanonicalTerm::Global(_)),
                    1 => matches!(t, CanonicalTerm::Bound(_)),
                    _ => {
                        !matches!(t, CanonicalTerm::Global(_) | CanonicalTerm::Bound(_))
                            && term_size_bounded(t, 24) <= 24
                    }
                };
                if !matches_tier {
                    continue;
                }
                let mut lifted = felix_core::shift_canonical(drop, 0, t);
                for _ in 0..drop {
                    lifted = CanonicalTerm::Lam(CoreType::Set, Arc::new(lifted));
                }
                if !out.contains(&lifted) {
                    out.push(lifted);
                }
            }
        }
    }
    out
}

/// Combine grounded partial trigger/spine matches via exact pairwise 2-way merging followed
/// by bounded multi-way BFS extension (`missing >= 2` -> `0` or `1`, filled via `candidates_for_type`).
/// Pre-normalizes every partial once so comparisons are O(1) equality checks with bounded budget.
#[cfg(test)]
pub(in super::super) fn join_matches<G: Clone + Ord>(
    ax: &HoAxiom<G>,
    cands: &Candidates<G>,
    sorted_matches: &[Assignment<G>],
    max_concrete: usize,
    concrete_insts: &mut Vec<Instance<G>>,
    seen_norm_insts: &mut BTreeSet<Instance<G>>,
    budget: &mut BudgetTracker,
) {
    join_matches_with_goal(
        ax,
        cands,
        sorted_matches,
        None,
        max_concrete,
        concrete_insts,
        seen_norm_insts,
        None,
        None,
        budget,
    );
}

#[allow(clippy::too_many_arguments)]
fn join_matches_with_goal<G: Clone + Ord>(
    ax: &HoAxiom<G>,
    cands: &Candidates<G>,
    sorted_matches: &[Assignment<G>],
    goal_matches: Option<&BTreeSet<Assignment<G>>>,
    max_concrete: usize,
    concrete_insts: &mut Vec<Instance<G>>,
    seen_norm_insts: &mut BTreeSet<Instance<G>>,
    mut partial_ho_out: Option<&mut Vec<Vec<Option<CanonicalTerm<G>>>>>,
    mut exact_count_out: Option<&mut usize>,
    budget: &mut BudgetTracker,
) {
    if (ax.triggers.len() + ax.spine_formulas.len()) < 2 || concrete_insts.len() >= max_concrete {
        return;
    }
    // For equality goals on two graphs the useful lambdas may be large.
    // Try complementary grounded matches in stable trigger order before
    // rebalancing by mask or moving to a deeper binder environment.
    if budget.profile == crate::engines::SearchProfile::Ground {
        let partials: Vec<_> = sorted_matches
            .iter()
            .filter(|(d, a)| {
                *d == 0 && a.iter().any(Option::is_some) && a.iter().any(Option::is_none)
            })
            .take(16)
            .map(|(_, a)| (true, false, a.clone()))
            .collect();
        if partials.len() > 1 {
            join_at_depth(
                ax,
                cands,
                0,
                &partials,
                max_concrete,
                concrete_insts,
                seen_norm_insts,
                partial_ho_out.as_deref_mut(),
                exact_count_out.as_deref_mut(),
                budget,
            );
        }
        return;
    }
    // Run the multi-way join first on ground (`env_d == 0`) partials, and then on up to 4
    // parameterized binder depths (`env_d in 1..=4`, merging ground partials shifted by `+env_d`
    // alongside depth-`env_d` partials so nested congruences / Mizar `replSep` under λ/∀ join cleanly!).
    let max_env_d = if budget.is_tier2() { 4 } else { 3 };
    let mut depths: Vec<usize> = vec![0];
    for (d, a) in sorted_matches {
        if *d >= 1
            && *d <= max_env_d
            && a.iter().any(Option::is_none)
            && a.iter().any(Option::is_some)
            && !depths.contains(d)
        {
            depths.push(*d);
            if depths.len() >= max_env_d + 1 {
                break;
            }
        }
    }

    for target_d in depths {
        if concrete_insts.len() >= max_concrete || budget.remaining_work() == 0 {
            break;
        }
        // Group partials by bound-slot mask and interleave across masks by rank (goal hits first,
        // then compact terms) so multi-trigger axioms like `cong_*` (`CL0` vs `CR0`) pair fairly
        // in goal-anchored Chebyshev shells instead of one mask starving all others!
        let k = ax.prefix_types.len();
        let mut by_mask: BTreeMap<u64, Vec<(bool, usize, bool, Vec<Option<CanonicalTerm<G>>>)>> =
            BTreeMap::new();
        let max_partials: usize = if k >= 6 && target_d == 0 {
            if budget.is_tier2() { 160 } else { 64 }
        } else if budget.is_tier2() {
            64
        } else {
            24
        };
        let mut ground_added = 0usize;
        for pair @ (d, a) in sorted_matches {
            if budget.remaining_work() == 0 {
                break;
            }
            if !(a.iter().any(Option::is_none) && a.iter().any(Option::is_some)) {
                continue;
            }
            let is_native = *d == target_d;
            if !is_native {
                if target_d > 0 && *d == 0 && ground_added < 10 {
                    ground_added += 1;
                } else {
                    continue;
                }
            }
            let is_goal = goal_matches.is_some_and(|gm| gm.contains(pair));
            let mut mask = 0u64;
            for (s, o) in a.iter().enumerate() {
                if o.is_some() && s < 64 {
                    mask |= 1u64 << s;
                }
            }
            let bucket = by_mask.entry(mask).or_default();
            if bucket.len() >= max_partials {
                continue;
            }
            let norm: Vec<Option<CanonicalTerm<G>>> = a
                .iter()
                .map(|o| {
                    o.as_ref().map(|t| {
                        let shifted = if is_native {
                            t.clone()
                        } else {
                            felix_core::shift_canonical(target_d, 0, t)
                        };
                        beta_norm(&shifted, budget)
                    })
                })
                .collect();
            if let Some(existing) = bucket.iter_mut().find(|(_, _, _, p)| *p == norm) {
                existing.0 |= is_goal;
                existing.2 |= is_native;
            } else {
                let sz: usize = norm
                    .iter()
                    .flatten()
                    .map(|t| term_size_bounded(t, 64))
                    .sum();
                bucket.push((is_goal, sz, is_native, norm));
            }
        }
        let n_masks = by_mask.len().max(1);
        let per_mask = (max_partials / n_masks).max(6);
        let mut mask_vecs: Vec<Vec<(bool, bool, Vec<Option<CanonicalTerm<G>>>)>> =
            Vec::with_capacity(n_masks);
        for (_, mut bucket) in by_mask {
            bucket.sort_by_key(|(is_g, sz, _, _)| (!*is_g, *sz));
            mask_vecs.push(
                bucket
                    .into_iter()
                    .take(per_mask)
                    .map(|(is_g, _, nat, p)| (nat, is_g, p))
                    .collect(),
            );
        }
        let mut partials: Vec<(bool, bool, Vec<Option<CanonicalTerm<G>>>)> =
            Vec::with_capacity(max_partials);
        let max_rank = mask_vecs.iter().map(Vec::len).max().unwrap_or(0);
        'interleave_concrete: for rank in 0..max_rank {
            for mv in &mask_vecs {
                if partials.len() >= max_partials {
                    break 'interleave_concrete;
                }
                if let Some(entry) = mv.get(rank) {
                    partials.push(entry.clone());
                }
            }
        }
        if partials.len() < 2 {
            continue;
        }
        join_at_depth(
            ax,
            cands,
            target_d,
            &partials,
            max_concrete,
            concrete_insts,
            seen_norm_insts,
            if target_d == 0 {
                partial_ho_out.as_deref_mut()
            } else {
                None
            },
            exact_count_out.as_deref_mut(),
            budget,
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn join_at_depth<G: Clone + Ord>(
    ax: &HoAxiom<G>,
    cands: &Candidates<G>,
    target_d: usize,
    partials: &[(bool, bool, Vec<Option<CanonicalTerm<G>>>)],
    max_concrete: usize,
    concrete_insts: &mut Vec<Instance<G>>,
    seen_norm_insts: &mut BTreeSet<Instance<G>>,
    mut partial_ho_out: Option<&mut Vec<Vec<Option<CanonicalTerm<G>>>>>,
    mut exact_count_out: Option<&mut usize>,
    budget: &mut BudgetTracker,
) {
    let k = ax.prefix_types.len();
    let try_merge = |base: &[Option<CanonicalTerm<G>>],
                     ext: &[Option<CanonicalTerm<G>>]|
     -> Option<(Vec<Option<CanonicalTerm<G>>>, usize)> {
        let mut merged = Vec::with_capacity(k);
        let mut fills_new = false;
        let mut base_only = false;
        let mut missing = 0usize;
        for s in 0..k {
            match (&base[s], &ext[s]) {
                (Some(v1), Some(v2)) => {
                    if v1 != v2 {
                        return None;
                    }
                    merged.push(Some(v1.clone()));
                }
                (Some(v1), None) => {
                    base_only = true;
                    merged.push(Some(v1.clone()));
                }
                (None, Some(v2)) => {
                    fills_new = true;
                    merged.push(Some(v2.clone()));
                }
                (None, None) => {
                    missing += 1;
                    merged.push(None);
                }
            }
        }
        (fills_new && base_only).then_some((merged, missing))
    };

    let max_frontier: usize = if target_d == 0 { 48 } else { 24 };
    let max_join_rounds: usize = if target_d == 0 {
        if k >= 10 { 8 } else { 4 }
    } else {
        3
    };
    let mut seen_states: BTreeSet<(bool, Vec<Option<CanonicalTerm<G>>>)> = BTreeSet::new();
    let mut frontier: Vec<(bool, Vec<Option<CanonicalTerm<G>>>)> = Vec::new();
    let mut missing_one: Vec<Vec<Option<CanonicalTerm<G>>>> = Vec::new();

    // Stage 1: Exact all-pairs 2-way merge in goal-anchored Chebyshev-shell order:
    // - On 2-slot symmetric equality congruences (`ax.is_symm_cong`, e.g. `cong_*`),
    //   1) prioritize `(goal_Lam, Lam)` pairs in Pass 0 so bare constants (`vf, vg`) never
    //      starve lambda congruence rewrites (`λx. minus(f x, g x)` vs `λx. plus(f x, -g x)`),
    //   2) deduplicate `(G, F)` against `(F, G)` and skip trivial `(F, F)` refls!
    // - Pass 1 pairs involving at least one `work_goal` partial (`is_g_i || is_g_s`).
    // - Pass 2 fills remaining slots with non-goal pairs. Non-diagonal pairs precede `(x, x)`.
    let any_goal = partials.iter().any(|(_, g, _)| *g);
    let is_lam_partial = |p: &[Option<CanonicalTerm<G>>]| {
        p.iter()
            .flatten()
            .any(|t| matches!(t, CanonicalTerm::Lam(_, _)))
    };
    let mut diag_deferred: Vec<Vec<CanonicalTerm<G>>> = Vec::new();
    // Pass modes: 0 = (is_symm_cong && goal_anchored && both Lam), 1 = goal_anchored, 2 = non-goal.
    // For mode 0 on `is_symm_cong`, rank `(goal_Lam, other_Lam)` pairs by how many globals/ambient
    // binders of the goal lambda are preserved by the candidate lambda (`missing_syms` ascending),
    // since pointwise equal functions `∀x. F x = G x` share their free parameters!
    #[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
    enum FreeSym<G> {
        Global(G),
        Ambient(usize),
    }
    let collect_free_syms = |t: &CanonicalTerm<G>| -> BTreeSet<FreeSym<G>> {
        let mut s = BTreeSet::new();
        crate::dag::scoped(t, 0, |n, loc| {
            match n {
                CanonicalTerm::Global(g) => {
                    s.insert(FreeSym::Global(g.clone()));
                }
                CanonicalTerm::Bound(i) if *i >= loc => {
                    s.insert(FreeSym::Ambient(*i - loc));
                }
                _ => {}
            }
            Some(())
        });
        s
    };
    if ax.symm_cong_pair == Some((0, 1)) && k == 2 && any_goal {
        let mut lam_pairs: Vec<(usize, usize, Vec<CanonicalTerm<G>>)> = Vec::new();
        let mut sym_cache: Vec<Option<BTreeSet<FreeSym<G>>>> = vec![None; partials.len()];
        for (idx, (_, _, p)) in partials.iter().enumerate() {
            if is_lam_partial(p) {
                if let Some(t) = p.iter().flatten().next() {
                    sym_cache[idx] = Some(collect_free_syms(t));
                }
            }
        }
        for shell in 1..partials.len() {
            let (nat_s, goal_s, ref part_s) = partials[shell];
            if sym_cache[shell].is_none() {
                continue;
            }
            for i in 0..shell {
                let (nat_i, goal_i, ref part_i) = partials[i];
                if !(goal_i || goal_s) || sym_cache[i].is_none() {
                    continue;
                }
                if target_d > 0 && !(nat_i || nat_s) {
                    continue;
                }
                let Some((merged, 0)) = try_merge(part_i, part_s) else {
                    continue;
                };
                let args: Vec<CanonicalTerm<G>> =
                    merged.into_iter().map(Option::unwrap).collect();
                if args.len() != 2 || args[0] == args[1] {
                    continue;
                }
                let swapped = vec![args[1].clone(), args[0].clone()];
                if seen_norm_insts.contains(&(target_d, args.clone()))
                    || seen_norm_insts.contains(&(target_d, swapped))
                {
                    continue;
                }
                let (sa, sb) = (
                    sym_cache[i].as_ref().unwrap(),
                    sym_cache[shell].as_ref().unwrap(),
                );
                let sym_diff = sa.symmetric_difference(sb).count();
                let sz = term_size_bounded(&args[0], 64) + term_size_bounded(&args[1], 64);
                lam_pairs.push((sym_diff, sz, args));
            }
        }
        lam_pairs.sort_by_key(|(diff, sz, _)| (*diff, *sz));
        for (_, _, args) in lam_pairs {
            if concrete_insts.len() >= max_concrete {
                return;
            }
            let swapped = vec![args[1].clone(), args[0].clone()];
            if seen_norm_insts.contains(&(target_d, swapped)) {
                continue;
            }
            if seen_norm_insts.insert((target_d, args.clone())) {
                concrete_insts.push((target_d, args));
            }
        }
    }
    let mut join_credit = 0usize;
    let pass_modes: &[u8] = if any_goal { &[1, 2] } else { &[2] };
    for &mode in pass_modes {
        for shell in 1..partials.len() {
            let (nat_s, goal_s, ref part_s) = partials[shell];
            for i in 0..shell {
                if concrete_insts.len() >= max_concrete || !budget.prepay(1, &mut join_credit) {
                    return;
                }
                let (nat_i, goal_i, ref part_i) = partials[i];
                let is_goal_pair = goal_i || goal_s;
                let matches_mode = match mode {
                    1 => is_goal_pair,
                    _ => !is_goal_pair,
                };
                if !matches_mode {
                    continue;
                }
                let has_native = target_d == 0 || nat_i || nat_s;
                let Some((merged, missing)) = try_merge(part_i, part_s) else {
                    continue;
                };
                if missing == 0 {
                    if !has_native {
                        continue;
                    }
                    let args: Vec<CanonicalTerm<G>> =
                        merged.into_iter().map(Option::unwrap).collect();
                    let is_symm_refl = ax
                        .symm_cong_pair
                        .is_some_and(|(sp, sq)| args[sp] == args[sq]);
                    let is_diag = is_symm_refl || (args.len() == 2 && args[0] == args[1]);
                    if is_diag {
                        if ax.symm_cong_pair.is_none() && diag_deferred.len() < max_concrete {
                            diag_deferred.push(args);
                        }
                    } else {
                        if let Some((sp, sq)) = ax.symm_cong_pair {
                            let mut swapped = args.clone();
                            swapped.swap(sp, sq);
                            if seen_norm_insts.contains(&(target_d, swapped)) {
                                continue;
                            }
                        }
                        if seen_norm_insts.insert((target_d, args.clone())) {
                            concrete_insts.push((target_d, args));
                        }
                    }
                } else if seen_states.insert((has_native, merged.clone())) {
                    if missing == 1 && has_native && missing_one.len() < max_frontier {
                        missing_one.push(merged.clone());
                    }
                    if frontier.len() < max_frontier {
                        frontier.push((has_native, merged));
                    }
                }
            }
        }
    }
    for args in diag_deferred {
        if concrete_insts.len() >= max_concrete {
            return;
        }
        if seen_norm_insts.insert((target_d, args.clone())) {
            concrete_insts.push((target_d, args));
        }
    }

    // Stage 1.5: Greedy fixpoint constraint-propagation join for high-arity HO schemas (`k >= 5`,
    // e.g. 7-to-20-slot Metamath deduction theorems whose antecedents each bind 1-3 slots).
    // A greedy fixpoint can join more partials than a four-round BFS
    // without expanding the search frontier.
    if k >= 5 && concrete_insts.len() < max_concrete && partials.len() >= 2 {
        let mut seed_order: Vec<(bool, usize, usize)> = partials
            .iter()
            .enumerate()
            .map(|(idx, (_, is_g, p))| (*is_g, p.iter().filter(|o| o.is_some()).count(), idx))
            .collect();
        seed_order.sort_by_key(|&(is_g, cnt, idx)| (!is_g, std::cmp::Reverse(cnt), idx));
        let mut greedy_credit = 0usize;
        'seed_loop: for (_, _, seed_idx) in seed_order.into_iter().take(8) {
            if concrete_insts.len() >= max_concrete || budget.remaining_work() == 0 {
                break;
            }
            let (mut has_native, _, ref seed_p) = partials[seed_idx];
            if target_d == 0 {
                has_native = true;
            }
            let mut state = seed_p.clone();
            let mut missing = state.iter().filter(|o| o.is_none()).count();
            for _ in 0..k {
                if missing == 0 {
                    break;
                }
                let mut best_conn: Option<(usize, usize)> = None;
                let mut best_disj: Option<(usize, usize)> = None;
                for (ext_idx, (_, _, ext)) in partials.iter().enumerate() {
                    if !budget.prepay(k, &mut greedy_credit) {
                        break 'seed_loop;
                    }
                    let mut shared = 0usize;
                    let mut fills = 0usize;
                    let mut conflict = false;
                    for s in 0..k {
                        match (&state[s], &ext[s]) {
                            (Some(v1), Some(v2)) => {
                                if v1 != v2 {
                                    conflict = true;
                                    break;
                                }
                                shared += 1;
                            }
                            (None, Some(_)) => fills += 1,
                            _ => {}
                        }
                    }
                    if conflict || fills == 0 {
                        continue;
                    }
                    if shared > 0 {
                        if best_conn.is_none_or(|b| fills > b.0) {
                            best_conn = Some((fills, ext_idx));
                        }
                    } else if best_disj.is_none_or(|b| fills > b.0) {
                        best_disj = Some((fills, ext_idx));
                    }
                }
                let Some((fills, best_idx)) = best_conn.or(best_disj) else {
                    break;
                };
                let (ext_nat, _, ref ext) = partials[best_idx];
                has_native |= ext_nat;
                for s in 0..k {
                    if state[s].is_none() {
                        if let Some(v) = &ext[s] {
                            state[s] = Some(v.clone());
                        }
                    }
                }
                missing = missing.saturating_sub(fills);
            }
            if missing == 0 && has_native {
                let args: Vec<CanonicalTerm<G>> = state.into_iter().map(Option::unwrap).collect();
                if seen_norm_insts.insert((target_d, args.clone())) {
                    concrete_insts.push((target_d, args));
                }
            } else if missing == 1 && has_native && missing_one.len() < max_frontier {
                if seen_states.insert((true, state.clone())) {
                    missing_one.push(state.clone());
                }
                if target_d == 0 && k.saturating_sub(missing) >= 4 {
                    if let Some(out) = partial_ho_out.as_deref_mut() {
                        if out.len() < 3 && !out.contains(&state) {
                            out.push(state);
                        }
                    }
                }
            } else if target_d == 0
                && has_native
                && (2..=8).contains(&missing)
                && k.saturating_sub(missing) >= 4
            {
                if let Some(out) = partial_ho_out.as_deref_mut() {
                    if out.len() < 3 && !out.contains(&state) {
                        out.push(state);
                    }
                }
            }
        }
        if let Some(out) = partial_ho_out.as_deref_mut() {
            out.sort_by_key(|st| st.iter().filter(|o| o.is_none()).count());
        }
    }

    let has_high_arity_partial = k >= 8
        && partial_ho_out
            .as_deref()
            .is_some_and(|out| !out.is_empty());

    // Stage 2: Bounded multi-way BFS extension for 3..k-slot axioms (including `missing == 1`).
    // Skip expensive BFS on high-arity (`k >= 10`) schemas once greedy fixpoint already produced
    // an exact match or a near-complete partial HO state for downstream `HO-DER`!
    let skip_stage2 = k >= 10 && (!concrete_insts.is_empty() || has_high_arity_partial);
    for _ in 0..if skip_stage2 { 0 } else { max_join_rounds } {
        if frontier.is_empty() || concrete_insts.len() >= max_concrete || budget.remaining_work() == 0 {
            break;
        }
        let mut next_frontier: Vec<(bool, Vec<Option<CanonicalTerm<G>>>)> = Vec::new();
        for (state_native, state) in frontier {
            for (ext_native, _, ext) in partials {
                if concrete_insts.len() >= max_concrete || !budget.prepay(1, &mut join_credit) {
                    return;
                }
                let has_native = target_d == 0 || state_native || *ext_native;
                let Some((merged, missing)) = try_merge(&state, ext) else {
                    continue;
                };
                if missing == 0 {
                    if !has_native {
                        continue;
                    }
                    let args: Vec<CanonicalTerm<G>> =
                        merged.into_iter().map(Option::unwrap).collect();
                    if let Some((sp, sq)) = ax.symm_cong_pair {
                        if args[sp] == args[sq] {
                            continue;
                        }
                        let mut swapped = args.clone();
                        swapped.swap(sp, sq);
                        if seen_norm_insts.contains(&(target_d, swapped)) {
                            continue;
                        }
                    }
                    if seen_norm_insts.insert((target_d, args.clone())) {
                        concrete_insts.push((target_d, args));
                    }
                } else if seen_states.insert((has_native, merged.clone())) {
                    if missing == 1 && has_native && missing_one.len() < max_frontier {
                        missing_one.push(merged.clone());
                    }
                    if next_frontier.len() < max_frontier {
                        next_frontier.push((has_native, merged));
                    }
                }
            }
        }
        frontier = next_frontier;
    }

    if let Some(ec) = exact_count_out.as_deref_mut() {
        *ec = (*ec).max(concrete_insts.len());
    }

    // Stage 3: Fill `missing == 1` merged states with `candidates_for_type` (including K-lifts).
    // On high-arity schemas (`k >= 8`) that already have `partial_ho_out` candidates for `HO-DER`,
    // cap speculative `Stage 3` K-lift fills to 2 so giant β-normalizations cannot starve `HO-DER`!
    let stage3_cap = if has_high_arity_partial {
        concrete_insts.len().saturating_add(2).min(max_concrete)
    } else {
        max_concrete
    };
    for merged in missing_one {
        if concrete_insts.len() >= stage3_cap {
            break;
        }
        let Some(m_slot) = merged.iter().position(Option::is_none) else {
            continue;
        };
        let fill_cands = candidates_for_type(&ax.prefix_types[m_slot], cands, 6);
        for c in fill_cands {
            let fill_val = if target_d == 0 {
                c
            } else {
                felix_core::shift_canonical(target_d, 0, &c)
            };
            let filled: Vec<CanonicalTerm<G>> = merged
                .iter()
                .enumerate()
                .map(|(s, o)| {
                    if s == m_slot {
                        fill_val.clone()
                    } else {
                        o.clone().unwrap()
                    }
                })
                .collect();
            let norm_args: Vec<CanonicalTerm<G>> =
                filled.iter().map(|t| beta_norm(t, budget)).collect();
            if let Some((sp, sq)) = ax.symm_cong_pair {
                if norm_args[sp] == norm_args[sq] {
                    continue;
                }
                let mut swapped = norm_args.clone();
                swapped.swap(sp, sq);
                if seen_norm_insts.contains(&(target_d, swapped)) {
                    continue;
                }
            }
            if seen_norm_insts.insert((target_d, norm_args)) {
                concrete_insts.push((target_d, filled));
                if concrete_insts.len() >= stage3_cap {
                    break;
                }
            }
        }
    }
}
fn type_directed<G: Clone + Ord>(ax: &HoAxiom<G>, cands: &Candidates<G>) -> Vec<Instance<G>> {
    // Type-directed fallback (prioritizing goal-abstracted predicates for 1-ary
    // induction axioms `∀P:($i>$o)`, while keeping real terms like `W`, `K @ W`, `P`
    // first for 2-ary axioms like Knaster–Tarski monotonicity `∀X Y:($i>$o)`!).
    let prioritize_goal_lams = ax.prefix_types.len() == 1;
    let mut combos: Vec<Vec<CanonicalTerm<G>>> = vec![Vec::new()];
    for ty in &ax.prefix_types {
        let mut ordered_cands: Vec<CanonicalTerm<G>> = Vec::new();
        if prioritize_goal_lams {
            #[cfg(feature = "guidance")]
            if let Some(advised) = cands.advised_preds.get(ty) {
                for lam in advised.iter().take(3) {
                    if !ordered_cands.contains(lam) {
                        ordered_cands.push(lam.clone());
                    }
                }
            }
        } else {
            // For multi-ary schemas (`combo_cap = 16`), keep up to 2 concrete
            // `Global`/`Bound` candidates ahead of advised predicates so noisy
            // guidance can never starve `(real_X, real_Y)` combinations.
            #[cfg(feature = "guidance")]
            if let Some(advised) = cands.advised_preds.get(ty) {
                if let Some(ty_cands) = cands.by_ty.get(ty) {
                    for c in ty_cands
                        .iter()
                        .filter(|c| matches!(c, CanonicalTerm::Global(_) | CanonicalTerm::Bound(_)))
                        .take(2)
                    {
                        if !ordered_cands.contains(c) {
                            ordered_cands.push(c.clone());
                        }
                    }
                }
                for lam in advised.iter().take(2) {
                    if !ordered_cands.contains(lam) {
                        ordered_cands.push(lam.clone());
                    }
                }
            }
        }
        if prioritize_goal_lams && *ty == cands.set_to_prop_ty {
            // Concrete-first predicate ordering: place named concrete predicates
            // (`Global`/`Bound`) FIRST so synthetic `goal_pred_lams` never evict real
            // predicates, while leaving guaranteed slots for generalized induction,
            // ground-premise guarded induction, exhaustion, and negated concrete predicates!
            let concrete_cap = if cands.gen_ind_lams.is_empty() { 4 } else { 3 };
            if let Some(cands) = cands.by_ty.get(ty) {
                for c in cands
                    .iter()
                    .filter(|c| matches!(c, CanonicalTerm::Global(_) | CanonicalTerm::Bound(_)))
                    .take(concrete_cap)
                {
                    if !ordered_cands.contains(c) {
                        ordered_cands.push(c.clone());
                    }
                }
            }
            for lam in cands.gen_ind_lams.iter().take(2) {
                if !ordered_cands.contains(lam) {
                    ordered_cands.push(lam.clone());
                }
            }
            for lam in cands.goal_pred_lams.iter().take(3) {
                if !ordered_cands.contains(lam) {
                    ordered_cands.push(lam.clone());
                }
            }
            for lam in cands.ground_guarded_pred_lams.iter().take(2) {
                if !ordered_cands.contains(lam) {
                    ordered_cands.push(lam.clone());
                }
            }
            for lam in cands.exhaustion_lams.iter().take(2) {
                if !ordered_cands.contains(lam) {
                    ordered_cands.push(lam.clone());
                }
            }
            // Guarantee negated concrete predicates `λx. ¬(P @ x)` (dual/contrapositive
            // induction, e.g. `RTC_ALT_RIGHT_DEF`) stay inside `limit = 12` ahead of the
            // speculative tail of `goal_pred_lams`.
            for lam in cands.neg_pred_lams.iter().take(2) {
                if !ordered_cands.contains(lam) {
                    ordered_cands.push(lam.clone());
                }
            }
            for lam in cands.goal_pred_lams.iter().skip(3).take(4) {
                if !ordered_cands.contains(lam) {
                    ordered_cands.push(lam.clone());
                }
            }
        } else if prioritize_goal_lams && *ty == cands.set_set_prop_ty {
            // Reserve up to 3 concrete binary relations (`Global`/`Bound`) first, followed by
            // guaranteed slots for synthesized 2-ary goal/guarded induction predicates so large
            // libraries (`>= 8` binary relations) never starve Pillar 24E past `limit = 8`!
            if let Some(cands) = cands.by_ty.get(ty) {
                for c in cands
                    .iter()
                    .filter(|c| matches!(c, CanonicalTerm::Global(_) | CanonicalTerm::Bound(_)))
                    .take(3)
                {
                    if !ordered_cands.contains(c) {
                        ordered_cands.push(c.clone());
                    }
                }
            }
            for lam in cands.goal_rel_lams.iter().take(4) {
                if !ordered_cands.contains(lam) {
                    ordered_cands.push(lam.clone());
                }
            }
        }
        if let Some(cands) = cands.by_ty.get(ty) {
            for c in cands {
                if !ordered_cands.contains(c) {
                    ordered_cands.push(c.clone());
                }
            }
        }
        if ordered_cands.is_empty() {
            combos.clear();
            break;
        }
        let is_unary_set_pred = prioritize_goal_lams && *ty == cands.set_to_prop_ty;
        let limit = if is_unary_set_pred {
            12
        } else if *ty == CoreType::Set {
            3
        } else {
            8
        };
        let combo_cap = if is_unary_set_pred { 12 } else { 16 };
        let mut next = Vec::new();
        for prefix in &combos {
            for c in ordered_cands.iter().take(limit) {
                let mut v = prefix.clone();
                v.push(c.clone());
                next.push(v);
                if next.len() >= combo_cap {
                    break;
                }
            }
            if next.len() >= combo_cap {
                break;
            }
        }
        combos = next;
    }
    combos.into_iter().map(|args| (0, args)).collect()
}
