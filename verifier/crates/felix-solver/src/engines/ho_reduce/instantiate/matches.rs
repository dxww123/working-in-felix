use super::*;

/// Infer non-trivial injective alignments `map: [0..peeled) -> [0..inner_s)` (excluding the
/// already-tried outermost/innermost shifts) by propagating rigid binder correspondences and
/// Miller flex-spine argument masks between `pat` and `f_body` (`0 < peeled < inner_s <= 12`).
fn infer_inner_set_alignments<G: Clone + Eq>(
    pat: &CanonicalTerm<G>,
    f_body: &CanonicalTerm<G>,
    k: usize,
    peeled: usize,
    inner_s: usize,
    visit: &mut impl FnMut(usize) -> Option<()>,
) -> Option<Vec<CanonicalTerm<G>>> {
    if peeled == 0 || peeled >= inner_s || inner_s > 12 || peeled > 8 {
        return Some(Vec::new());
    }
    let collect_for = |p_root: &CanonicalTerm<G>,
                       t_root: &CanonicalTerm<G>,
                       visit: &mut dyn FnMut(usize) -> Option<()>|
     -> Option<Option<(Vec<u16>, Vec<bool>)>> {
        let all_mask: u16 = (1u16 << inner_s) - 1;
        let mut allowed = vec![all_mask; peeled];
        let mut used = vec![false; peeled];
        let mut stack = vec![(p_root, t_root, 0usize)];
        let mut steps = 0usize;
        while let Some((p, t, loc)) = stack.pop() {
            steps += 1;
            if steps > 256 {
                break;
            }
            visit(1)?;
            // Check Miller flex-headed pattern `F @ b_0 ... @ b_{r-1}` (or bare `F`).
            let (p_head, p_args) = p.application_spine();
            if let CanonicalTerm::Bound(fi) = p_head {
                if *fi >= loc + inner_s && *fi - (loc + inner_s) < k {
                    let mut flex_mask = 0u16;
                    let mut local_mask = 0u16;
                    let mut all_distinct_inner = true;
                    for a in &p_args {
                        if let CanonicalTerm::Bound(bi) = a {
                            if *bi < loc && *bi < 16 {
                                let lbit = 1u16 << *bi;
                                if local_mask & lbit == 0 {
                                    local_mask |= lbit;
                                    continue;
                                }
                            } else if *bi >= loc && *bi - loc < inner_s {
                                let bit = 1u16 << (*bi - loc);
                                if flex_mask & bit == 0 {
                                    flex_mask |= bit;
                                    continue;
                                }
                            }
                        }
                        all_distinct_inner = false;
                        break;
                    }
                    if all_distinct_inner {
                        let mut sub_nodes = 0usize;
                        let mut exhausted = false;
                        crate::dag::scoped(t, 0, |tn, ld| {
                            sub_nodes += 1;
                            if sub_nodes > 96 {
                                return None;
                            }
                            if visit(1).is_none() {
                                exhausted = true;
                                return None;
                            }
                            if let CanonicalTerm::Bound(ti) = tn {
                                if let Some(rel) = ti.checked_sub(loc + ld) {
                                    if rel < peeled {
                                        used[rel] = true;
                                        allowed[rel] &= flex_mask;
                                    }
                                }
                            }
                            Some(())
                        });
                        if exhausted {
                            return None;
                        }
                        continue;
                    }
                }
            }
            match (p, t) {
                (CanonicalTerm::Bound(pi), CanonicalTerm::Bound(ti)) => {
                    if let (Some(pr), Some(tr)) = (pi.checked_sub(loc), ti.checked_sub(loc)) {
                        if pr < inner_s && tr < peeled {
                            used[tr] = true;
                            allowed[tr] &= 1u16 << pr;
                        }
                    }
                }
                (CanonicalTerm::App(pf, pa), CanonicalTerm::App(tf, ta)) => {
                    stack.push((pa, ta, loc));
                    stack.push((pf, tf, loc));
                }
                (CanonicalTerm::Eq(t1, pl, pr), CanonicalTerm::Eq(t2, tl, tr)) if t1 == t2 => {
                    stack.push((pr, tr, loc));
                    stack.push((pl, tl, loc));
                }
                (CanonicalTerm::And(pa, pb), CanonicalTerm::And(ta, tb))
                | (CanonicalTerm::Or(pa, pb), CanonicalTerm::Or(ta, tb))
                | (CanonicalTerm::Imp(pa, pb), CanonicalTerm::Imp(ta, tb)) => {
                    stack.push((pb, tb, loc));
                    stack.push((pa, ta, loc));
                }
                (CanonicalTerm::Not(pa), CanonicalTerm::Not(ta)) => {
                    stack.push((pa, ta, loc));
                }
                (CanonicalTerm::Forall(t1, pb), CanonicalTerm::Forall(t2, tb))
                | (CanonicalTerm::Exists(t1, pb), CanonicalTerm::Exists(t2, tb))
                | (CanonicalTerm::Lam(t1, pb), CanonicalTerm::Lam(t2, tb))
                    if t1 == t2 =>
                {
                    stack.push((pb, tb, loc + 1));
                }
                _ => {}
            }
        }
        if (0..peeled).any(|u| used[u] && allowed[u] == 0)
            || !used.iter().any(|&u| u)
        {
            return Some(None);
        }
        // Only emit extra alignments when constraint propagation narrowed at least one
        // target binder strictly below `all_mask` (avoiding unconstrained combinatorial churn).
        if !(0..peeled).any(|u| used[u] && allowed[u] != all_mask) {
            return Some(None);
        }
        Some(Some((allowed, used)))
    };

    let mut maps: Vec<Vec<usize>> = Vec::new();
    let solve_from = |allowed: &[u16], used: &[bool], out_maps: &mut Vec<Vec<usize>>| {
        let mut order: Vec<usize> = (0..peeled).collect();
        order.sort_by_key(|&u| (!used[u], allowed[u].count_ones(), u));
        let mut cur = vec![usize::MAX; peeled];
        fn bt(
            pos: usize,
            order: &[usize],
            allowed: &[u16],
            inner_s: usize,
            used_mask: u16,
            cur: &mut [usize],
            out: &mut Vec<Vec<usize>>,
        ) {
            if out.len() >= 4 {
                return;
            }
            if pos == order.len() {
                let is_inner = cur.iter().enumerate().all(|(u, &m)| m == u);
                let shift = inner_s - cur.len();
                let is_outer = cur.iter().enumerate().all(|(u, &m)| m == u + shift);
                if !is_inner && !is_outer && !out.iter().any(|prev| prev.as_slice() == cur) {
                    out.push(cur.to_vec());
                }
                return;
            }
            let u = order[pos];
            let avail = allowed[u] & !used_mask;
            if avail == 0 {
                return;
            }
            // Prefer identity slot `u` first when allowed, then ascending `0..inner_s`.
            if avail & (1u16 << u) != 0 {
                cur[u] = u;
                bt(pos + 1, order, allowed, inner_s, used_mask | (1u16 << u), cur, out);
            }
            for dst in 0..inner_s {
                if dst != u && avail & (1u16 << dst) != 0 {
                    cur[u] = dst;
                    bt(pos + 1, order, allowed, inner_s, used_mask | (1u16 << dst), cur, out);
                    if out.len() >= 4 {
                        return;
                    }
                }
            }
            cur[u] = usize::MAX;
        }
        bt(0, &order, allowed, inner_s, 0, &mut cur, out_maps);
    };

    if let Some((allowed, used)) = collect_for(pat, f_body, visit)? {
        solve_from(&allowed, &used, &mut maps);
    }
    if maps.is_empty() {
        if let (CanonicalTerm::Eq(ty, pl, pr), CanonicalTerm::Eq(_, _, _)) = (pat, f_body) {
            let swapped = CanonicalTerm::Eq(ty.clone(), pr.clone(), pl.clone());
            if let Some((allowed, used)) = collect_for(&swapped, f_body, visit)? {
                solve_from(&allowed, &used, &mut maps);
            }
        }
    }

    let mut out = Vec::with_capacity(maps.len());
    for map in maps {
        let mut exhausted = false;
        let remapped = crate::dag::scoped_replace(f_body, 0, |node, loc| {
            if visit(1).is_none() {
                exhausted = true;
                return Err(());
            }
            let CanonicalTerm::Bound(j) = node else {
                return Ok(None);
            };
            let Some(rel) = j.checked_sub(loc) else {
                return Ok(None);
            };
            let target_idx = if rel < peeled {
                loc.checked_add(map[rel]).ok_or(())?
            } else {
                loc.checked_add(rel - peeled)
                    .and_then(|x| x.checked_add(inner_s))
                    .ok_or(())?
            };
            Ok((target_idx != *j).then_some(CanonicalTerm::Bound(target_idx)))
        });
        if exhausted {
            return None;
        }
        if let Some(t) = remapped {
            out.push(t);
        }
    }
    Some(out)
}

pub(super) fn goal_globals<G: Clone + Ord>(goal: &CanonicalTerm<G>) -> BTreeSet<G> {
    let mut globals = BTreeSet::new();
    crate::dag::any([goal], |t| {
        if let CanonicalTerm::Global(g) = t {
            globals.insert(g.clone());
        }
        false
    });
    globals
}

pub(super) fn goal_ambient_bounds<G>(goal: &CanonicalTerm<G>) -> BTreeSet<usize> {
    let mut bounds = BTreeSet::new();
    crate::dag::scoped(goal, 0, |t, d| {
        if let CanonicalTerm::Bound(i) = t {
            if let Some(amb) = i.checked_sub(d) {
                bounds.insert(amb);
            }
        }
        Some(())
    });
    bounds
}

/// Expand `goal_ambient_bounds(goal)` by up to 2 forward hops across local defining
/// equalities `Eq(Set, Bound(b), rhs)` / `Eq(Set, lhs, Bound(b))` in `ctx.hypotheses()`
/// (skipping high-degree ambient hub variables appearing in `>= 8` hypotheses and capped at
/// 64 bounds), so matches touching goal-connected local definitions rank ahead of unrelated
/// matches that only share generic globals or ambient manifold parameters.
pub(in super::super) fn goal_connected_bounds<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &CanonicalTerm<G>,
) -> BTreeSet<usize> {
    const MAX_BOUNDS: usize = 64;
    const HUB_HYP_THRESHOLD: usize = 8;
    let mut bounds = goal_ambient_bounds(goal);
    if bounds.is_empty() || bounds.len() >= MAX_BOUNDS || ctx.hypotheses().is_empty() {
        return bounds;
    }
    let collect_amb = |term: &CanonicalTerm<G>, out: &mut Vec<usize>| {
        crate::dag::scoped(term, 0, |t, d| {
            if let CanonicalTerm::Bound(i) = t {
                if let Some(amb) = i.checked_sub(d) {
                    if !out.contains(&amb) {
                        out.push(amb);
                    }
                }
            }
            Some(())
        });
    };
    let mut hyp_freq: std::collections::BTreeMap<usize, usize> = std::collections::BTreeMap::new();
    for h in ctx.hypotheses() {
        let mut amb = Vec::new();
        collect_amb(h.term(), &mut amb);
        for b in amb {
            *hyp_freq.entry(b).or_insert(0) += 1;
        }
    }
    let is_hub = |b: usize| hyp_freq.get(&b).copied().unwrap_or(0) >= HUB_HYP_THRESHOLD;
    for _hop in 0..2 {
        let mut next = Vec::new();
        for h in ctx.hypotheses() {
            let CanonicalTerm::Eq(CoreType::Set, l, r) = h.term() else {
                continue;
            };
            for (lhs, rhs) in [(l.as_ref(), r.as_ref()), (r.as_ref(), l.as_ref())] {
                if let CanonicalTerm::Bound(b) = lhs {
                    if bounds.contains(b) {
                        let mut rhs_amb = Vec::new();
                        collect_amb(rhs, &mut rhs_amb);
                        for a in rhs_amb {
                            if !is_hub(a) && !next.contains(&a) {
                                next.push(a);
                            }
                        }
                    }
                }
            }
        }
        let before = bounds.len();
        for b in next {
            if bounds.len() >= MAX_BOUNDS {
                break;
            }
            bounds.insert(b);
        }
        if bounds.len() == before || bounds.len() >= MAX_BOUNDS {
            break;
        }
    }
    bounds
}
impl<G: Clone + Ord> Reduction<G> {
    #[allow(clippy::too_many_arguments)]
    pub(in super::super) fn trigger_matches(
        &self,
        ax: &HoAxiom<G>,
        round: &Round<G>,
        cands: &Candidates<G>,
        goal_globals: &BTreeSet<G>,
        goal_bounds: &BTreeSet<usize>,
        index: Option<&occurrences::Index<'_, G, usize>>,
        budget: &mut BudgetTracker,
    ) -> Option<Matches<G>> {
        let is_t2 = budget.is_tier2();
        let prefer_ground = budget.profile == crate::engines::SearchProfile::Ground;
        let mut credit = 0;
        let mut visit = |n| budget.prepay(n, &mut credit).then_some(());
        let touches_goal_bounds = |d: usize, args: &[Option<CanonicalTerm<G>>]| {
            !goal_bounds.is_empty()
                && args.iter().flatten().any(|arg| {
                    let mut hit = false;
                    crate::dag::scoped(arg, 0, |t, loc| {
                        if let CanonicalTerm::Bound(i) = t {
                            if let Some(amb) = i.checked_sub(loc).and_then(|x| x.checked_sub(d)) {
                                if goal_bounds.contains(&amb) {
                                    hit = true;
                                    return None;
                                }
                            }
                        }
                        Some(())
                    });
                    hit
                })
        };
        let touches_goal = |d: usize, args: &[Option<CanonicalTerm<G>>]| {
            args.iter().flatten().any(|arg| {
                let mut hit = false;
                crate::dag::scoped(arg, 0, |t, loc| {
                    match t {
                        CanonicalTerm::Global(g) if goal_globals.contains(g) => {
                            hit = true;
                            return None;
                        }
                        CanonicalTerm::Bound(i) => {
                            if let Some(amb) = i.checked_sub(loc).and_then(|x| x.checked_sub(d)) {
                                if goal_bounds.contains(&amb) {
                                    hit = true;
                                    return None;
                                }
                            }
                        }
                        _ => {}
                    }
                    Some(())
                });
                hit
            })
        };
        let mut raw_matches: BTreeSet<(usize, Vec<Option<CanonicalTerm<G>>>)> = BTreeSet::new();
        let mut local_raw_matches: BTreeSet<(usize, Vec<Option<CanonicalTerm<G>>>)> =
            BTreeSet::new();
        let mut goal_raw_matches: BTreeSet<(usize, Vec<Option<CanonicalTerm<G>>>)> =
            BTreeSet::new();
        let mut relevant_prem_matches: BTreeSet<(usize, Vec<Option<CanonicalTerm<G>>>)> =
            BTreeSet::new();

        // Identify defining premises whose `EqDef` head appears in `work_goal` or local
        // hypotheses so trailing non-local `env_d > 0`
        // projections prioritize relevant defining premises over unrelated multi-lambda axioms.
        let mut relevant_def_prems: BTreeSet<usize> = BTreeSet::new();
        for def in &round.defs {
            if let FactRef::Premise(p_ix) = def.source {
                if contains_term(self.work_goal.term(), &def.head, 0)
                    || self
                        .work_ctx
                        .hypotheses()
                        .iter()
                        .any(|h| contains_term(h.term(), &def.head, 0))
                {
                    relevant_def_prems.insert(p_ix);
                }
            }
        }

        for trig in &ax.triggers {
            for hit in index?.hits(trig, ax.prefix_types.len(), 0) {
                if hit.source == 0 {
                    match_trigger(
                        hit.term,
                        ax,
                        trig,
                        hit.depth,
                        &mut goal_raw_matches,
                        &mut visit,
                    )?;
                } else if hit.source < cands.local_formula_count {
                    match_trigger(
                        hit.term,
                        ax,
                        trig,
                        hit.depth,
                        &mut local_raw_matches,
                        &mut visit,
                    )?;
                } else {
                    let prem_pos = hit.source - cands.local_formula_count;
                    let is_rel_def = cands
                        .sorted_prem_ixs
                        .get(prem_pos)
                        .is_some_and(|&(_, p_ix)| relevant_def_prems.contains(&p_ix));
                    if is_rel_def {
                        let mut tmp = BTreeSet::new();
                        match_trigger(hit.term, ax, trig, hit.depth, &mut tmp, &mut visit)?;
                        for m in tmp {
                            relevant_prem_matches.insert(m.clone());
                            raw_matches.insert(m);
                        }
                    } else {
                        match_trigger(
                            hit.term,
                            ax,
                            trig,
                            hit.depth,
                            &mut raw_matches,
                            &mut visit,
                        )?;
                    }
                }
            }
        }
        for m in &goal_raw_matches {
            local_raw_matches.insert(m.clone());
        }
        // Match implication-spine antecedents and conclusions (including `Forall(Set)`-stripped
        // rigid-headed atomic patterns via `match_metered_with_inner_sets` for Miller constant-λ
        // lifting, unifying both ground and `Forall(Set)`-quantified targets, plus Eq symmetry!).
        // When `ax.triggers` is empty, scan all `scan_formulas`; otherwise scan only local
        // formulas (work_goal + local hypotheses, capped at 24) so cost stays O(1).
        // Keep the ground retry focused on explicit triggers. Matching the
        // whole implication spine here can crowd out complementary pairs.
        if !prefer_ground && !ax.spine_formulas.is_empty() {
            let k = ax.prefix_types.len();
            let local_cap = if k >= 12 {
                96
            } else if k >= 6 {
                48
            } else {
                24
            };
            let triggers_cover_all = if ax.triggers.is_empty() {
                false
            } else {
                visit(ax.triggers.len())?;
                let mut covered = vec![false; k];
                for trig in &ax.triggers {
                    let mut used = vec![false; k];
                    if triggers::collect_prefix_slots(trig, k, 0, &mut used) {
                        for (c, u) in covered.iter_mut().zip(used) {
                            *c |= u;
                        }
                    }
                }
                covered.into_iter().all(|c| c)
            };
            let scan_limit = if ax.triggers.is_empty() {
                cands.scan_formulas.len()
            } else if !triggers_cover_all {
                cands.scan_formulas.len().min(128)
            } else {
                cands.local_formula_count.min(local_cap)
            };
            let ctx_closed = self.work_ctx.types().is_empty();
            let fast_compatible = |pat: &CanonicalTerm<G>, tgt: &CanonicalTerm<G>| -> bool {
                use CanonicalTerm::*;
                match (pat, tgt) {
                    (App(_, _), App(_, _)) => {
                        let ph = pat.application_spine().0;
                        let th = tgt.application_spine().0;
                        match ph {
                            Global(_) | Intrinsic(_) => ph == th,
                            _ => true,
                        }
                    }
                    (Eq(t1, _, _), Eq(t2, _, _)) => t1 == t2,
                    (Imp(_, _), Imp(_, _))
                    | (And(_, _), And(_, _))
                    | (Or(_, _), Or(_, _))
                    | (Not(_), Not(_))
                    | (Forall(_, _), Forall(_, _))
                    | (Exists(_, _), Exists(_, _)) => true,
                    (Lam(_, _), _) => true,
                    _ => false,
                }
            };
            for &(inner_s, ref pat) in &ax.spine_formulas {
                // Flex-rigid diagonal matching for `F @ Y @ Y` spine patterns (both `inner_s == 0`
                // and `inner_s >= 1`, e.g., Metamath `asb5_thm` in `_2sb5.p`): scan atomic `Prop`
                // subformulas of local formulas up to depth 3 under `Forall`/`Exists` `Set` binders.
                if let Some((f_slot, y_slot)) =
                    triggers::detect_diagonal_flex_rigid(pat, &ax.prefix_types, inner_s)
                {
                    for f in cands.scan_formulas.iter().take(cands.local_formula_count.min(24)) {
                        let mut sub_stack = vec![(f, 0usize)];
                        let mut seen_sub = std::collections::HashSet::new();
                        while let Some((node, env_d)) = sub_stack.pop() {
                            if !seen_sub.insert((std::ptr::from_ref(node), env_d)) {
                                continue;
                            }
                            visit(1)?;
                            match node {
                                CanonicalTerm::And(a, b)
                                | CanonicalTerm::Or(a, b)
                                | CanonicalTerm::Imp(a, b)
                                | CanonicalTerm::Eq(CoreType::Prop, a, b) => {
                                    sub_stack.push((b, env_d));
                                    sub_stack.push((a, env_d));
                                }
                                CanonicalTerm::Not(a) => sub_stack.push((a, env_d)),
                                CanonicalTerm::Forall(CoreType::Set, b)
                                | CanonicalTerm::Exists(CoreType::Set, b)
                                    if env_d < 3 =>
                                {
                                    sub_stack.push((b, env_d + 1));
                                }
                                CanonicalTerm::App(_, _)
                                | CanonicalTerm::Eq(CoreType::Set, _, _) => {
                                    triggers::match_diagonal_flex_rigid(
                                        &self.work_ctx,
                                        node,
                                        k,
                                        f_slot,
                                        y_slot,
                                        env_d,
                                        &mut local_raw_matches,
                                        &mut visit,
                                    )?;
                                }
                                _ => {}
                            }
                        }
                    }
                    // Diagonal pattern has flex head `F @ Y @ Y` -> skip ordinary spine scan to
                    // avoid spurious wildcard matches.
                    continue;
                }
                for (fi, f) in cands.scan_formulas.iter().take(scan_limit).enumerate() {
                    visit(1)?;
                    // Peel up to `inner_s` leading `Forall(Set, ...)` binders from `f` so both
                    // universally quantified and stripped ground hypotheses match cleanly!
                    let mut peeled = 0usize;
                    let mut f_body = f;
                    while peeled < inner_s {
                        if let CanonicalTerm::Forall(CoreType::Set, b) = f_body {
                            peeled += 1;
                            f_body = b.as_ref();
                        } else {
                            break;
                        }
                    }
                    if fast_compatible(pat, f_body) {
                        visit(k)?;
                        let need_shift = inner_s - peeled;
                        if peeled == 0 && inner_s > 0 {
                            let k_ext = k + inner_s;
                            let mut ext_bindings = vec![None; k_ext];
                            let mut open_matched = triggers::match_metered_with_inner_sets(
                                pat,
                                f_body,
                                k_ext,
                                0,
                                0,
                                0,
                                &mut ext_bindings,
                                &mut visit,
                            )?;
                            if !open_matched {
                                if let (
                                    CanonicalTerm::Eq(ty, pl, pr),
                                    CanonicalTerm::Eq(_, _, _),
                                ) = (pat, f_body)
                                {
                                    let swapped_pat =
                                        CanonicalTerm::Eq(ty.clone(), pr.clone(), pl.clone());
                                    ext_bindings.fill(None);
                                    open_matched = triggers::match_metered_with_inner_sets(
                                        &swapped_pat,
                                        f_body,
                                        k_ext,
                                        0,
                                        0,
                                        0,
                                        &mut ext_bindings,
                                        &mut visit,
                                    )?;
                                }
                            }
                            if open_matched && ext_bindings[..k].iter().any(Option::is_some) {
                                let prefix_only = ext_bindings[..k].to_vec();
                                if fi < cands.local_formula_count {
                                    local_raw_matches.insert((0, prefix_only));
                                } else {
                                    raw_matches.insert((0, prefix_only));
                                }
                            }
                        }
                        let target_outer: std::borrow::Cow<'_, CanonicalTerm<G>> =
                            if need_shift == 0
                                || (peeled == 0 && (ctx_closed || fi >= cands.local_formula_count))
                            {
                                std::borrow::Cow::Borrowed(f_body)
                            } else {
                                visit(term_size_bounded(f_body, 128))?;
                                std::borrow::Cow::Owned(felix_core::shift_canonical(
                                    need_shift, 0, f_body,
                                ))
                            };
                        // When `0 < peeled < inner_s`, also try innermost-aligned shifting AND
                        // constraint-guided rigid/flex variable alignments (e.g. Metamath 2-binder
                        // hypotheses matching 4/5/6-binder theorem antecedents where `Bound(1)` maps
                        // to a middle binder like `Bound(3)` rather than `Bound(1)` or `Bound(5)`!).
                        let target_inner_opt = if peeled > 0 && need_shift > 0 {
                            visit(term_size_bounded(f_body, 128))?;
                            Some(felix_core::shift_canonical(need_shift, peeled, f_body))
                        } else {
                            None
                        };
                        let extra_aligned = if peeled > 0 && need_shift > 0 && inner_s <= 12 {
                            infer_inner_set_alignments(
                                pat, f_body, k, peeled, inner_s, &mut visit,
                            )?
                        } else {
                            Vec::new()
                        };
                        // When a local formula (`work_goal` or stripped local hypothesis, `peeled == 0`)
                        // mentions rigid ambient `CoreType::Set` binders of `work_ctx` (peeled earlier
                        // from `∀x₁…x_p : $i.`), abstract those `p` ambient `Set` binders into virtual
                        // inner `Forall(Set)` slots so Miller `L_λ` binds HO variables uniformly with
                        // unstripped quantified hypotheses (`H0..H9`) instead of capturing ambient vars!
                        let mut ambient_abs_targets: Vec<CanonicalTerm<G>> = Vec::new();
                        if peeled == 0
                            && inner_s > 0
                            && inner_s <= 12
                            && fi < cands.local_formula_count
                            && !ctx_closed
                        {
                            let mut amb_sets: Vec<usize> = Vec::new();
                            let ctx_types = self.work_ctx.types();
                            let mut exhausted = false;
                            crate::dag::scoped(f_body, 0, |node, loc| {
                                if visit(1).is_none() {
                                    exhausted = true;
                                    return None;
                                }
                                if let CanonicalTerm::Bound(bi) = node {
                                    if let Some(amb) = bi.checked_sub(loc) {
                                        if ctx_types.get(amb) == Some(&CoreType::Set)
                                            && !amb_sets.contains(&amb)
                                        {
                                            amb_sets.push(amb);
                                        }
                                    }
                                }
                                Some(())
                            });
                            if exhausted {
                                return None;
                            }
                            amb_sets.sort_unstable();
                            let p = amb_sets.len();
                            if p > 0 && p <= inner_s && p <= 6 {
                                let mut abs_exhausted = false;
                                if let Some(f_abs) =
                                    crate::dag::scoped_replace(f_body, 0, |node, loc| {
                                        if visit(1).is_none() {
                                            abs_exhausted = true;
                                            return Err(());
                                        }
                                        let CanonicalTerm::Bound(bi) = node else {
                                            return Ok(None);
                                        };
                                        let Some(amb) = bi.checked_sub(loc) else {
                                            return Ok(None);
                                        };
                                        let new_idx = if let Some(pos) =
                                            amb_sets.iter().position(|&a| a == amb)
                                        {
                                            loc.checked_add(pos).ok_or(())?
                                        } else {
                                            loc.checked_add(p)
                                                .and_then(|x| x.checked_add(amb))
                                                .ok_or(())?
                                        };
                                        Ok((new_idx != *bi).then_some(CanonicalTerm::Bound(new_idx)))
                                    })
                                {
                                    let shift_p = inner_s - p;
                                    if shift_p == 0 {
                                        ambient_abs_targets.push(f_abs);
                                    } else {
                                        visit(term_size_bounded(&f_abs, 128))?;
                                        ambient_abs_targets.push(felix_core::shift_canonical(
                                            shift_p, p, &f_abs,
                                        ));
                                        ambient_abs_targets.push(felix_core::shift_canonical(
                                            shift_p, 0, &f_abs,
                                        ));
                                        let extra_abs = infer_inner_set_alignments(
                                            pat, &f_abs, k, p, inner_s, &mut visit,
                                        )?;
                                        ambient_abs_targets.extend(extra_abs);
                                    }
                                } else if abs_exhausted {
                                    return None;
                                }
                            }
                        }
                        for target_ref in std::iter::once(target_outer.as_ref())
                            .chain(target_inner_opt.as_ref())
                            .chain(extra_aligned.iter())
                            .chain(ambient_abs_targets.iter())
                        {
                            let mut bindings = vec![None; k];
                            let mut matched = triggers::match_metered_with_inner_sets(
                                pat,
                                target_ref,
                                k,
                                0,
                                0,
                                inner_s,
                                &mut bindings,
                                &mut visit,
                            )?;
                            if !matched {
                                if let (
                                    CanonicalTerm::Eq(ty, pl, pr),
                                    CanonicalTerm::Eq(_, _, _),
                                ) = (pat, target_ref)
                                {
                                    let swapped_pat =
                                        CanonicalTerm::Eq(ty.clone(), pr.clone(), pl.clone());
                                    bindings.fill(None);
                                    matched = triggers::match_metered_with_inner_sets(
                                        &swapped_pat,
                                        target_ref,
                                        k,
                                        0,
                                        0,
                                        inner_s,
                                        &mut bindings,
                                        &mut visit,
                                    )?;
                                }
                            }
                            if matched && bindings.iter().any(Option::is_some) {
                                if fi == 0 {
                                    goal_raw_matches.insert((0, bindings.clone()));
                                    local_raw_matches.insert((0, bindings));
                                } else if fi < cands.local_formula_count {
                                    local_raw_matches.insert((0, bindings));
                                } else {
                                    raw_matches.insert((0, bindings));
                                }
                            }
                        }
                    }
                    // Also peel `extra_env_d ∈ 1..=4` further leading `Forall(Set)` binders off
                    // `f_body` (trying both original binder order `[extra, inner_s]` and swapped
                    // `[inner_s, extra] -> [extra, inner_s]` for Metamath `! [Xq, Xp, Xa, Xb]`),
                    // yielding parameterized `env_d > 0` matches wrapped in `∀...` by `prove_ho_instance`!
                    if peeled == inner_s && matches!(f_body, CanonicalTerm::Forall(CoreType::Set, _))
                    {
                        let mut inner_f = f_body;
                        for extra_env_d in 1..=4usize {
                            let CanonicalTerm::Forall(CoreType::Set, nb) = inner_f else {
                                break;
                            };
                            inner_f = nb.as_ref();
                            if !fast_compatible(pat, inner_f) {
                                continue;
                            }
                            visit(k)?;
                            let total_peeled = inner_s + extra_env_d;
                            let swapped_opt = if inner_s > 0 {
                                visit(term_size_bounded(inner_f, 128))?;
                                crate::dag::scoped_replace(inner_f, 0, |node, loc| {
                                    if let CanonicalTerm::Bound(idx) = node {
                                        if let Some(rel) = idx.checked_sub(loc) {
                                            if rel < extra_env_d {
                                                return Ok(Some(CanonicalTerm::Bound(
                                                    loc + inner_s + rel,
                                                )));
                                            } else if rel < total_peeled {
                                                return Ok(Some(CanonicalTerm::Bound(
                                                    loc + (rel - extra_env_d),
                                                )));
                                            }
                                        }
                                    }
                                    Ok(None)
                                })
                            } else {
                                None
                            };
                            for cand_body in std::iter::once(inner_f).chain(swapped_opt.as_ref()) {
                                let mut env_bindings = vec![None; k];
                                let mut env_matched = triggers::match_metered_with_inner_sets(
                                    pat,
                                    cand_body,
                                    k,
                                    extra_env_d,
                                    0,
                                    inner_s,
                                    &mut env_bindings,
                                    &mut visit,
                                )?;
                                if !env_matched {
                                    if let (
                                        CanonicalTerm::Eq(ty, pl, pr),
                                        CanonicalTerm::Eq(_, _, _),
                                    ) = (pat, cand_body)
                                    {
                                        let swapped =
                                            CanonicalTerm::Eq(ty.clone(), pr.clone(), pl.clone());
                                        env_bindings.fill(None);
                                        env_matched = triggers::match_metered_with_inner_sets(
                                            &swapped,
                                            cand_body,
                                            k,
                                            extra_env_d,
                                            0,
                                            inner_s,
                                            &mut env_bindings,
                                            &mut visit,
                                        )?;
                                    }
                                }
                                if env_matched && env_bindings.iter().any(Option::is_some) {
                                    let mut used_env = vec![false; extra_env_d];
                                    for b in env_bindings.iter().flatten() {
                                        collect_used_env_vars(b, extra_env_d, 0, &mut used_env);
                                    }
                                    let mut remap = vec![None; extra_env_d];
                                    let mut new_d = 0usize;
                                    for (slot, &u) in used_env.iter().enumerate() {
                                        if u {
                                            remap[slot] = Some(new_d);
                                            new_d += 1;
                                        }
                                    }
                                    let mut compacted = Vec::with_capacity(k);
                                    let mut compact_ok = true;
                                    for b in env_bindings {
                                        match b {
                                            Some(t) => {
                                                if let Some(ct) = triggers::compact_env_vars(
                                                    &t,
                                                    extra_env_d,
                                                    new_d,
                                                    0,
                                                    &remap,
                                                ) {
                                                    compacted.push(Some(ct));
                                                } else {
                                                    compact_ok = false;
                                                    break;
                                                }
                                            }
                                            None => compacted.push(None),
                                        }
                                    }
                                    if compact_ok {
                                        if fi == 0 {
                                            goal_raw_matches.insert((new_d, compacted.clone()));
                                            local_raw_matches.insert((new_d, compacted));
                                        } else if fi < cands.local_formula_count {
                                            local_raw_matches.insert((new_d, compacted));
                                        } else {
                                            raw_matches.insert((new_d, compacted));
                                        }
                                    }
                                }
                            }
                        }
                    }
                    // When `inner_s > 0`, also try treating ALL `1..=4` leading `Forall(Set)`
                    // binders of `f` as ambient `env_d` parameters (`peeled = 0`, constant-λ
                    // lifting `pat`'s `inner_s` dummy binders via `shift_canonical(inner_s, 0, ...)`).
                    // Essential for Metamath hypotheses like `∀Xa, Xb. Xc_x @ Xa @ Xb = f (XR @ Xa @ Xb)`
                    // matched against `∀Xq, Xp. Xc_x @ Xq @ Xp = f XR` where `Xa, Xb` parameterize `XR`!
                    if inner_s > 0 && matches!(f, CanonicalTerm::Forall(CoreType::Set, _)) {
                        let mut env_body = f;
                        for extra_env_d in 1..=4usize {
                            let CanonicalTerm::Forall(CoreType::Set, nb) = env_body else {
                                break;
                            };
                            env_body = nb.as_ref();
                            if !fast_compatible(pat, env_body) {
                                continue;
                            }
                            visit(k + term_size_bounded(env_body, 128))?;
                            let shifted = felix_core::shift_canonical(inner_s, 0, env_body);
                            let mut env_bindings = vec![None; k];
                            let mut env_matched = triggers::match_metered_with_inner_sets(
                                pat,
                                &shifted,
                                k,
                                extra_env_d,
                                0,
                                inner_s,
                                &mut env_bindings,
                                &mut visit,
                            )?;
                            if !env_matched {
                                if let (
                                    CanonicalTerm::Eq(ty, pl, pr),
                                    CanonicalTerm::Eq(_, _, _),
                                ) = (pat, &shifted)
                                {
                                    let swapped =
                                        CanonicalTerm::Eq(ty.clone(), pr.clone(), pl.clone());
                                    env_bindings.fill(None);
                                    env_matched = triggers::match_metered_with_inner_sets(
                                        &swapped,
                                        &shifted,
                                        k,
                                        extra_env_d,
                                        0,
                                        inner_s,
                                        &mut env_bindings,
                                        &mut visit,
                                    )?;
                                }
                            }
                            if env_matched && env_bindings.iter().any(Option::is_some) {
                                let mut used_env = vec![false; extra_env_d];
                                for b in env_bindings.iter().flatten() {
                                    collect_used_env_vars(b, extra_env_d, 0, &mut used_env);
                                }
                                let mut remap = vec![None; extra_env_d];
                                let mut new_d = 0usize;
                                for (slot, &u) in used_env.iter().enumerate() {
                                    if u {
                                        remap[slot] = Some(new_d);
                                        new_d += 1;
                                    }
                                }
                                let mut compacted = Vec::with_capacity(k);
                                let mut compact_ok = true;
                                for b in env_bindings {
                                    match b {
                                        Some(t) => {
                                            if let Some(ct) = triggers::compact_env_vars(
                                                &t,
                                                extra_env_d,
                                                new_d,
                                                0,
                                                &remap,
                                            ) {
                                                compacted.push(Some(ct));
                                            } else {
                                                compact_ok = false;
                                                break;
                                            }
                                        }
                                        None => compacted.push(None),
                                    }
                                }
                                if compact_ok {
                                    if fi == 0 {
                                        goal_raw_matches.insert((new_d, compacted.clone()));
                                        local_raw_matches.insert((new_d, compacted));
                                    } else if fi < cands.local_formula_count {
                                        local_raw_matches.insert((new_d, compacted));
                                    } else {
                                        raw_matches.insert((new_d, compacted));
                                    }
                                }
                            }
                        }
                    }
                }
            }
            // Goal-only conclusion match for multi-slot schemas ending in `Xch <=> Xth`
            // (distinct `Prop`-typed prefix slots, e.g. Metamath `avtoclbg_thm` in `eqsbc3.p`):
            // bind `(Xch, Xth)` strictly against `self.work_goal` without matching arbitrary hyps.
            if let CanonicalTerm::Eq(CoreType::Prop, gl, gr) = self.work_goal.term() {
                let ax_term = match ax.source {
                    FactRef::Premise(ix) => round.embedded_premises.get(ix),
                    FactRef::HypFromBottom(bix) => {
                        let len = self.work_ctx.hypotheses().len();
                        (bix < len).then(|| self.work_ctx.hypotheses()[len - 1 - bix].term())
                    }
                };
                if let Some(mut cur) = ax_term {
                    let mut peeled_k = 0usize;
                    while peeled_k < k {
                        if let CanonicalTerm::Forall(_, b) = cur {
                            cur = b.as_ref();
                            peeled_k += 1;
                        } else {
                            break;
                        }
                    }
                    if peeled_k == k {
                        let mut inner_d = 0usize;
                        for _ in 0..12 {
                            match cur {
                                CanonicalTerm::Imp(_, b) => cur = b.as_ref(),
                                CanonicalTerm::Forall(CoreType::Set, b) => {
                                    inner_d += 1;
                                    cur = b.as_ref();
                                }
                                _ => break,
                            }
                        }
                        if let CanonicalTerm::Eq(CoreType::Prop, cl, cr) = cur {
                            if let (CanonicalTerm::Bound(li), CanonicalTerm::Bound(ri)) =
                                (cl.as_ref(), cr.as_ref())
                            {
                                if *li >= inner_d
                                    && *ri >= inner_d
                                    && *li - inner_d < k
                                    && *ri - inner_d < k
                                    && li != ri
                                {
                                    let sl = k - 1 - (*li - inner_d);
                                    let sr = k - 1 - (*ri - inner_d);
                                    if ax.prefix_types[sl] == CoreType::Prop
                                        && ax.prefix_types[sr] == CoreType::Prop
                                    {
                                        let mut b1 = vec![None; k];
                                        b1[sl] = Some(gl.as_ref().clone());
                                        b1[sr] = Some(gr.as_ref().clone());
                                        local_raw_matches.insert((0, b1));
                                        let mut b2 = vec![None; k];
                                        b2[sl] = Some(gr.as_ref().clone());
                                        b2[sr] = Some(gl.as_ref().clone());
                                        local_raw_matches.insert((0, b2));
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        for m in &local_raw_matches {
            raw_matches.insert(m.clone());
        }

        // Prefer complete ground matches touching the goal over partial matches.
        let mut sorted_matches: Vec<(usize, Vec<Option<CanonicalTerm<G>>>)> =
            raw_matches.into_iter().collect();
        // BTreeSet already provides the final tie breaker. Cache each
        // priority once instead of walking bindings on every comparison.
        sorted_matches.sort_by_cached_key(|pair @ (d, args)| {
            let arg_size: usize = if prefer_ground {
                0
            } else {
                args.iter().flatten().map(|t| term_size_bounded(t, 64)).sum()
            };
            (
                args.iter().filter(|x| x.is_none()).count(),
                *d > 0,
                !goal_raw_matches.contains(pair),
                !touches_goal_bounds(*d, args),
                !touches_goal(*d, args),
                arg_size,
                *d,
            )
        });

        let has_complete_ground = sorted_matches
            .iter()
            .any(|(d, a)| *d == 0 && a.iter().all(Option::is_some));

        // In Tier-2, if `ax` has explicit `Global`/`Intrinsic`-headed triggers
        // (e.g. `flx_sep`, `flx_repl`), check whether at least one trigger head occurs in
        // ANY other formula (goal, hyps, or connected premises). Blindly instantiating a
        // dead axiom like unused `flx_sep` with Cantor diagonals only injects dozens of
        // irrelevant Skolem clauses!
        let trigger_head_present = if !is_t2 || ax.triggers.is_empty() {
            true
        } else {
            let heads: Vec<&CanonicalTerm<G>> = ax
                .triggers
                .iter()
                .map(|tr| tr.application_spine().0)
                .collect();
            if !heads
                .iter()
                .all(|h| matches!(h, CanonicalTerm::Global(_) | CanonicalTerm::Intrinsic(_)))
            {
                true
            } else {
                heads.iter().any(|h| {
                    contains_term(self.work_goal.term(), h, 0)
                        || self
                            .work_ctx
                            .hypotheses()
                            .iter()
                            .enumerate()
                            .any(|(i, hyp)| {
                                hyp_ref(&self.work_ctx, i) != ax.source
                                    && contains_term(hyp.term(), h, 0)
                            })
                        || cands.sorted_prem_ixs.iter().any(|&(_, ix)| {
                            FactRef::Premise(ix) != ax.source
                                && contains_term(&round.embedded_premises[ix], h, 0)
                        })
                })
            }
        };
        for pair @ (d, args) in &sorted_matches {
            if *d > 0
                && !local_raw_matches.contains(pair)
                && !goal_raw_matches.contains(pair)
                && touches_goal_bounds(*d, args)
            {
                relevant_prem_matches.insert(pair.clone());
            }
        }
        Some(Matches {
            ordered: sorted_matches,
            local: local_raw_matches,
            goal: goal_raw_matches,
            relevant_premise: relevant_prem_matches,
            connected: round.is_connected(ax.source),
            trigger_head_present,
            complete_ground: has_complete_ground,
        })
    }
}
