//! Selected-import template matching, local-definition proof materialization, and local existential witnesses.

use super::*;

mod regroup;

pub(super) enum SelectedStep<'a> {
    Instantiate,
    Apply {
        prem: &'a CanonicalTerm<GlobalId>,
        depth: usize,
    },
    ProjectLeft,
    ProjectRight,
    IffFwd {
        lhs: &'a CanonicalTerm<GlobalId>,
        depth: usize,
    },
    IffBwd {
        rhs: &'a CanonicalTerm<GlobalId>,
        depth: usize,
    },
}

pub(super) fn collect_selected_conjuncts<'a>(
    hyp_idx: usize,
    term: &'a CanonicalTerm<GlobalId>,
    path: &mut Vec<bool>,
    out: &mut Vec<(usize, Vec<bool>, &'a CanonicalTerm<GlobalId>)>,
) {
    // Iterative + DAG-deduped conjunct collector (`R13-G4-F7`).
    enum Frame<'a> {
        Visit(&'a CanonicalTerm<GlobalId>),
        PushDir(bool, &'a CanonicalTerm<GlobalId>),
        PopDir,
    }
    let mut seen: std::collections::HashSet<usize> = std::collections::HashSet::new();
    let mut stack = vec![Frame::Visit(term)];
    while let Some(frame) = stack.pop() {
        match frame {
            Frame::PopDir => {
                path.pop();
            }
            Frame::PushDir(dir, node) => {
                path.push(dir);
                stack.push(Frame::PopDir);
                stack.push(Frame::Visit(node));
            }
            Frame::Visit(cur) => {
                if out.len() >= 16_384
                    || !seen.insert(cur as *const CanonicalTerm<GlobalId> as usize)
                {
                    continue;
                }
                out.push((hyp_idx, path.clone(), cur));
                if let CanonicalTerm::And(l, r) = cur {
                    stack.push(Frame::PushDir(true, r.as_ref()));
                    stack.push(Frame::PushDir(false, l.as_ref()));
                }
            }
        }
    }
}

pub(super) fn selected_try_unshift(
    term: &CanonicalTerm<GlobalId>,
    shift: usize,
    cutoff: usize,
) -> Option<CanonicalTerm<GlobalId>> {
    crate::elaboration::unshift_canonical_dag(term, shift, cutoff, None)
}

pub(super) fn match_selected_template(
    template: &CanonicalTerm<GlobalId>,
    depth: usize,
    inner_depth: usize,
    target: &CanonicalTerm<GlobalId>,
    subst: &mut [Option<CanonicalTerm<GlobalId>>],
    local_set_eqs: &[LocalSetEq<'_>],
    alias_depth: usize,
) -> bool {
    let mut node_budget = 8192usize;
    let mut alias_budget = 64usize;
    match_selected_template_budgeted(
        template,
        depth,
        inner_depth,
        target,
        subst,
        local_set_eqs,
        alias_depth,
        0,
        &mut node_budget,
        &mut alias_budget,
    )
}

const MAX_TEMPLATE_MATCH_DEPTH: usize = 256;

#[allow(clippy::too_many_arguments)]
pub(super) fn match_selected_template_budgeted(
    template: &CanonicalTerm<GlobalId>,
    depth: usize,
    inner_depth: usize,
    target: &CanonicalTerm<GlobalId>,
    subst: &mut [Option<CanonicalTerm<GlobalId>>],
    local_set_eqs: &[LocalSetEq<'_>],
    alias_depth: usize,
    rec_depth: usize,
    node_budget: &mut usize,
    alias_budget: &mut usize,
) -> bool {
    use CanonicalTerm::*;
    if *node_budget == 0 || rec_depth >= MAX_TEMPLATE_MATCH_DEPTH {
        return false;
    }
    *node_budget -= 1;
    let direct = match (template, target) {
        (Bound(idx), _) => {
            if *idx < inner_depth {
                *target == Bound(*idx)
            } else {
                let outer = *idx - inner_depth;
                if outer >= depth {
                    let expected = Bound(*idx - depth);
                    if *target == expected {
                        true
                    } else if alias_depth > 0 && *alias_budget > 0 {
                        if let (Some(eu), Some(tu)) = (
                            selected_try_unshift(&expected, inner_depth, 0),
                            selected_try_unshift(target, inner_depth, 0),
                        ) {
                            *alias_budget -= 1;
                            let mut b = 8usize;
                            terms_equal_mod_local_eqs(&eu, &tu, local_set_eqs, 1, &mut b)
                        } else {
                            false
                        }
                    } else {
                        false
                    }
                } else {
                    let slot = depth - 1 - outer;
                    if let Some(unshifted) = selected_try_unshift(target, inner_depth, 0) {
                        match &subst[slot] {
                            Some(prev) => {
                                if *prev == unshifted {
                                    true
                                } else if alias_depth > 0 && *alias_budget > 0 {
                                    *alias_budget -= 1;
                                    let mut b = 8usize;
                                    terms_equal_mod_local_eqs(
                                        prev,
                                        &unshifted,
                                        local_set_eqs,
                                        1,
                                        &mut b,
                                    )
                                } else {
                                    false
                                }
                            }
                            None => {
                                subst[slot] = Some(unshifted);
                                true
                            }
                        }
                    } else {
                        false
                    }
                }
            }
        }
        (Global(a), Global(b)) => a == b,
        (Intrinsic(a), Intrinsic(b)) => a == b,
        (LogicalSelect(a), LogicalSelect(b)) => a == b,
        (OpaqueInteger(a), OpaqueInteger(b)) => a == b,
        (Falsum, Falsum) | (Truth, Truth) => true,
        (Not(a), Not(b)) => match_selected_template_budgeted(
            a,
            depth,
            inner_depth,
            b,
            subst,
            local_set_eqs,
            alias_depth,
            rec_depth + 1,
            node_budget,
            alias_budget,
        ),
        (And(a1, a2), And(b1, b2))
        | (Or(a1, a2), Or(b1, b2))
        | (Imp(a1, a2), Imp(b1, b2))
        | (App(a1, a2), App(b1, b2)) => {
            match_selected_template_budgeted(
                a1,
                depth,
                inner_depth,
                b1,
                subst,
                local_set_eqs,
                alias_depth,
                rec_depth + 1,
                node_budget,
                alias_budget,
            ) && match_selected_template_budgeted(
                a2,
                depth,
                inner_depth,
                b2,
                subst,
                local_set_eqs,
                alias_depth,
                rec_depth + 1,
                node_budget,
                alias_budget,
            )
        }
        (Eq(ty1, a1, a2), Eq(ty2, b1, b2)) => {
            if ty1 != ty2 {
                false
            } else {
                let saved = subst.to_vec();
                if match_selected_template_budgeted(
                    a1,
                    depth,
                    inner_depth,
                    b1,
                    subst,
                    local_set_eqs,
                    alias_depth,
                    rec_depth + 1,
                    node_budget,
                    alias_budget,
                ) && match_selected_template_budgeted(
                    a2,
                    depth,
                    inner_depth,
                    b2,
                    subst,
                    local_set_eqs,
                    alias_depth,
                    rec_depth + 1,
                    node_budget,
                    alias_budget,
                ) {
                    true
                } else if *ty1 == CoreType::Set && *alias_budget > 0 {
                    *alias_budget -= 1;
                    subst.clone_from_slice(&saved);
                    match_selected_template_budgeted(
                        a1,
                        depth,
                        inner_depth,
                        b2,
                        subst,
                        local_set_eqs,
                        alias_depth,
                        rec_depth + 1,
                        node_budget,
                        alias_budget,
                    ) && match_selected_template_budgeted(
                        a2,
                        depth,
                        inner_depth,
                        b1,
                        subst,
                        local_set_eqs,
                        alias_depth,
                        rec_depth + 1,
                        node_budget,
                        alias_budget,
                    )
                } else {
                    subst.clone_from_slice(&saved);
                    false
                }
            }
        }
        (Lam(ty1, b1), Lam(ty2, b2))
        | (Forall(ty1, b1), Forall(ty2, b2))
        | (Exists(ty1, b1), Exists(ty2, b2)) => {
            ty1 == ty2
                && match_selected_template_budgeted(
                    b1,
                    depth,
                    inner_depth + 1,
                    b2,
                    subst,
                    local_set_eqs,
                    alias_depth,
                    rec_depth + 1,
                    node_budget,
                    alias_budget,
                )
        }
        _ => false,
    };
    if direct {
        return true;
    }
    // Alias-aware expansion ONLY when `target` is a local variable (`Bound(_)`) with a
    // local `Let` alias `target = expanded` in `local_set_eqs` (avoids exponential scans
    // on compound terms while unifying `c16` against `g99(X7, g48(X4, X7))`, etc.).
    if alias_depth > 0
        && *alias_budget > 0
        && *node_budget > 0
        && matches!(target, Bound(_))
        && matches!(
            template,
            App(_, _) | Global(_) | Intrinsic(_) | OpaqueInteger(_)
        )
    {
        if let Some(tu) = selected_try_unshift(target, inner_depth, 0) {
            for (l, r, _, _) in local_set_eqs {
                if *alias_budget == 0 || *node_budget == 0 {
                    break;
                }
                let next_opt = if **l == tu && **r != tu {
                    Some(*r)
                } else if **r == tu && **l != tu {
                    Some(*l)
                } else {
                    None
                };
                if let Some(next_u) = next_opt {
                    *alias_budget -= 1;
                    let next_shifted = felix_core::shift_canonical(inner_depth, 0, next_u);
                    let saved = subst.to_vec();
                    if match_selected_template_budgeted(
                        template,
                        depth,
                        inner_depth,
                        &next_shifted,
                        subst,
                        local_set_eqs,
                        alias_depth - 1,
                        rec_depth + 1,
                        node_budget,
                        alias_budget,
                    ) {
                        return true;
                    }
                    subst.clone_from_slice(&saved);
                }
            }
        }
    }
    false
}

pub(super) fn subst_selected_template(
    template: &CanonicalTerm<GlobalId>,
    depth: usize,
    init_inner_depth: usize,
    subst: &[Option<CanonicalTerm<GlobalId>>],
) -> Option<CanonicalTerm<GlobalId>> {
    // Iterative, DAG-memoized substitution (`R13-G4-F7`, `R13-G7-P2-17`).
    use std::sync::Arc;
    use CanonicalTerm::*;
    enum Work<'a> {
        Visit(&'a CanonicalTerm<GlobalId>, usize),
        BuildNot(usize, usize),
        BuildApp(usize, usize),
        BuildAnd(usize, usize),
        BuildOr(usize, usize),
        BuildImp(usize, usize),
        BuildEq(usize, usize, CoreType),
        BuildLam(usize, usize, CoreType),
        BuildForall(usize, usize, CoreType),
        BuildExists(usize, usize, CoreType),
    }
    let mut memo: std::collections::HashMap<(usize, usize), Arc<CanonicalTerm<GlobalId>>> =
        std::collections::HashMap::new();
    let mut shift_cache: std::collections::HashMap<(usize, usize), Arc<CanonicalTerm<GlobalId>>> =
        std::collections::HashMap::new();
    let mut stack = vec![Work::Visit(template, init_inner_depth)];
    let mut out: Vec<Arc<CanonicalTerm<GlobalId>>> = Vec::new();
    while let Some(item) = stack.pop() {
        match item {
            Work::Visit(cur, inner_depth) => {
                let ptr = cur as *const CanonicalTerm<GlobalId> as usize;
                if let Some(cached) = memo.get(&(ptr, inner_depth)) {
                    out.push(Arc::clone(cached));
                    continue;
                }
                match cur {
                    Bound(idx) => {
                        let res = if *idx < inner_depth {
                            Arc::new(Bound(*idx))
                        } else {
                            let outer = *idx - inner_depth;
                            if outer >= depth {
                                Arc::new(Bound(*idx - depth))
                            } else {
                                let slot = depth - 1 - outer;
                                if let Some(cached_val) = shift_cache.get(&(slot, inner_depth)) {
                                    Arc::clone(cached_val)
                                } else {
                                    let val = subst.get(slot)?.as_ref()?;
                                    let shifted = if inner_depth == 0 {
                                        Arc::new(val.clone())
                                    } else {
                                        Arc::new(felix_core::shift_canonical(inner_depth, 0, val))
                                    };
                                    shift_cache.insert((slot, inner_depth), Arc::clone(&shifted));
                                    shifted
                                }
                            }
                        };
                        memo.insert((ptr, inner_depth), Arc::clone(&res));
                        out.push(res);
                    }
                    Global(_) | Intrinsic(_) | LogicalSelect(_) | OpaqueInteger(_) | Falsum
                    | Truth => {
                        let res = Arc::new(cur.clone());
                        memo.insert((ptr, inner_depth), Arc::clone(&res));
                        out.push(res);
                    }
                    Not(p) => {
                        stack.push(Work::BuildNot(ptr, inner_depth));
                        stack.push(Work::Visit(p, inner_depth));
                    }
                    And(l, r) => {
                        stack.push(Work::BuildAnd(ptr, inner_depth));
                        stack.push(Work::Visit(r, inner_depth));
                        stack.push(Work::Visit(l, inner_depth));
                    }
                    Or(l, r) => {
                        stack.push(Work::BuildOr(ptr, inner_depth));
                        stack.push(Work::Visit(r, inner_depth));
                        stack.push(Work::Visit(l, inner_depth));
                    }
                    Imp(l, r) => {
                        stack.push(Work::BuildImp(ptr, inner_depth));
                        stack.push(Work::Visit(r, inner_depth));
                        stack.push(Work::Visit(l, inner_depth));
                    }
                    Eq(ty, l, r) => {
                        stack.push(Work::BuildEq(ptr, inner_depth, ty.clone()));
                        stack.push(Work::Visit(r, inner_depth));
                        stack.push(Work::Visit(l, inner_depth));
                    }
                    App(f, a) => {
                        stack.push(Work::BuildApp(ptr, inner_depth));
                        stack.push(Work::Visit(a, inner_depth));
                        stack.push(Work::Visit(f, inner_depth));
                    }
                    Lam(ty, b) => {
                        let next = inner_depth.checked_add(1)?;
                        stack.push(Work::BuildLam(ptr, inner_depth, ty.clone()));
                        stack.push(Work::Visit(b, next));
                    }
                    Forall(ty, b) => {
                        let next = inner_depth.checked_add(1)?;
                        stack.push(Work::BuildForall(ptr, inner_depth, ty.clone()));
                        stack.push(Work::Visit(b, next));
                    }
                    Exists(ty, b) => {
                        let next = inner_depth.checked_add(1)?;
                        stack.push(Work::BuildExists(ptr, inner_depth, ty.clone()));
                        stack.push(Work::Visit(b, next));
                    }
                }
            }
            Work::BuildNot(ptr, d) => {
                let p = out.pop()?;
                let res = Arc::new(Not(p));
                memo.insert((ptr, d), Arc::clone(&res));
                out.push(res);
            }
            Work::BuildApp(ptr, d) => {
                let a = out.pop()?;
                let f = out.pop()?;
                let res = Arc::new(App(f, a));
                memo.insert((ptr, d), Arc::clone(&res));
                out.push(res);
            }
            Work::BuildAnd(ptr, d) => {
                let r = out.pop()?;
                let l = out.pop()?;
                let res = Arc::new(And(l, r));
                memo.insert((ptr, d), Arc::clone(&res));
                out.push(res);
            }
            Work::BuildOr(ptr, d) => {
                let r = out.pop()?;
                let l = out.pop()?;
                let res = Arc::new(Or(l, r));
                memo.insert((ptr, d), Arc::clone(&res));
                out.push(res);
            }
            Work::BuildImp(ptr, d) => {
                let r = out.pop()?;
                let l = out.pop()?;
                let res = Arc::new(Imp(l, r));
                memo.insert((ptr, d), Arc::clone(&res));
                out.push(res);
            }
            Work::BuildEq(ptr, d, ty) => {
                let r = out.pop()?;
                let l = out.pop()?;
                let res = Arc::new(Eq(ty, l, r));
                memo.insert((ptr, d), Arc::clone(&res));
                out.push(res);
            }
            Work::BuildLam(ptr, d, ty) => {
                let b = out.pop()?;
                let res = Arc::new(Lam(ty, b));
                memo.insert((ptr, d), Arc::clone(&res));
                out.push(res);
            }
            Work::BuildForall(ptr, d, ty) => {
                let b = out.pop()?;
                let res = Arc::new(Forall(ty, b));
                memo.insert((ptr, d), Arc::clone(&res));
                out.push(res);
            }
            Work::BuildExists(ptr, d, ty) => {
                let b = out.pop()?;
                let res = Arc::new(Exists(ty, b));
                memo.insert((ptr, d), Arc::clone(&res));
                out.push(res);
            }
        }
    }
    let root = out.pop()?;
    drop(memo);
    Some(Arc::try_unwrap(root).unwrap_or_else(|a| (*a).clone()))
}

pub(super) fn collect_template_conjuncts<'a>(
    term: &'a CanonicalTerm<GlobalId>,
    out: &mut Vec<&'a CanonicalTerm<GlobalId>>,
) {
    let mut stack = vec![term];
    let mut seen: std::collections::HashSet<usize> = std::collections::HashSet::new();
    while let Some(cur) = stack.pop() {
        if !seen.insert(cur as *const CanonicalTerm<GlobalId> as usize) {
            continue;
        }
        if let CanonicalTerm::And(l, r) = cur {
            stack.push(r.as_ref());
            stack.push(l.as_ref());
        } else {
            out.push(cur);
        }
    }
}

pub(super) fn resolve_selected_slots(
    steps: &[SelectedStep<'_>],
    subst: &mut [Option<CanonicalTerm<GlobalId>>],
    local_conjuncts: &[(usize, Vec<bool>, &CanonicalTerm<GlobalId>)],
    local_set_eqs: &[LocalSetEq<'_>],
) -> bool {
    resolve_slots(steps, subst, local_conjuncts, local_set_eqs, false)
}

/// Preserve the arguments fixed by matching the conclusion. A failed
/// proof must leave no speculative imports or inferred slots for the retry.
fn apply_resolved_slots(
    steps: &[SelectedStep<'_>],
    initial: &[Option<CanonicalTerm<GlobalId>>],
    local_conjuncts: &[(usize, Vec<bool>, &CanonicalTerm<GlobalId>)],
    local_set_eqs: &[LocalSetEq<'_>],
    auto_imports: &mut ProofImports,
    mut apply: impl FnMut(
        &[Option<CanonicalTerm<GlobalId>>],
        &mut ProofImports,
    ) -> Option<BuiltProof<GlobalId>>,
) -> Option<BuiltProof<GlobalId>> {
    let saved_len = auto_imports.len();
    for prefer_unique in [false, true] {
        if prefer_unique && (local_set_eqs.is_empty() || initial.iter().all(Option::is_some)) {
            break;
        }
        let mut slots = initial.to_vec();
        if resolve_slots(
            steps,
            &mut slots,
            local_conjuncts,
            local_set_eqs,
            prefer_unique,
        ) {
            if let Some(proof) = apply(&slots, auto_imports) {
                return Some(proof);
            }
            auto_imports.truncate(saved_len);
        }
    }
    None
}

fn resolve_slots(
    steps: &[SelectedStep<'_>],
    subst: &mut [Option<CanonicalTerm<GlobalId>>],
    local_conjuncts: &[(usize, Vec<bool>, &CanonicalTerm<GlobalId>)],
    local_set_eqs: &[LocalSetEq<'_>],
    prefer_unique: bool,
) -> bool {
    let (alias_depth, alias_work) = if prefer_unique { (5, 64) } else { (2, 24) };
    let mut prem_atoms: Vec<(&CanonicalTerm<GlobalId>, usize)> = Vec::new();
    for step in steps {
        match step {
            SelectedStep::Apply { prem, depth }
            | SelectedStep::IffFwd { lhs: prem, depth }
            | SelectedStep::IffBwd { rhs: prem, depth } => {
                let mut leaves = Vec::new();
                collect_template_conjuncts(prem, &mut leaves);
                for leaf in leaves {
                    prem_atoms.push((leaf, *depth));
                }
            }
            _ => {}
        }
    }
    let max_rounds = subst.len() + 4;
    for _ in 0..max_rounds {
        if subst.iter().all(Option::is_some) {
            return true;
        }
        let mut progress = false;
        // Pass 1: resolve equality-definition premises `X_s = rhs` (or `rhs = X_s`) where `rhs`
        // is already completely instantiated. Prefer an existing local variable equal to `rhs`
        // (even through a short chain of local equalities). A directly equated compound
        // term can also be the domain used by the remaining local premises.
        for &(prem, depth) in &prem_atoms {
            let CanonicalTerm::Eq(CoreType::Set, l, r) = prem else {
                continue;
            };
            let candidate = match (l.as_ref(), r.as_ref()) {
                (CanonicalTerm::Bound(idx), rhs) if *idx < depth => {
                    let s = depth - 1 - *idx;
                    if subst[s].is_none() {
                        Some((s, rhs))
                    } else {
                        None
                    }
                }
                (lhs, CanonicalTerm::Bound(idx)) if *idx < depth => {
                    let s = depth - 1 - *idx;
                    if subst[s].is_none() {
                        Some((s, lhs))
                    } else {
                        None
                    }
                }
                _ => None,
            };
            if let Some((slot, rhs_tmpl)) = candidate {
                if let Some(rhs_ground) = subst_selected_template(rhs_tmpl, depth, 0, subst) {
                    let chosen = local_set_eqs
                        .iter()
                        .find_map(|(el, er, _, _)| {
                            if **er == rhs_ground && matches!(el, CanonicalTerm::Bound(_)) {
                                Some((*el).clone())
                            } else if **el == rhs_ground && matches!(er, CanonicalTerm::Bound(_)) {
                                Some((*er).clone())
                            } else {
                                None
                            }
                        })
                        .or_else(|| {
                            local_set_eqs.iter().find_map(|(el, er, _, _)| {
                                if matches!(el, CanonicalTerm::Bound(_)) {
                                    let mut b = alias_work;
                                    if terms_equal_mod_local_eqs(
                                        er,
                                        &rhs_ground,
                                        local_set_eqs,
                                        alias_depth,
                                        &mut b,
                                    ) {
                                        return Some((*el).clone());
                                    }
                                }
                                if matches!(er, CanonicalTerm::Bound(_)) {
                                    let mut b = alias_work;
                                    if terms_equal_mod_local_eqs(
                                        el,
                                        &rhs_ground,
                                        local_set_eqs,
                                        alias_depth,
                                        &mut b,
                                    ) {
                                        return Some((*er).clone());
                                    }
                                }
                                None
                            })
                        })
                        .or_else(|| {
                            local_set_eqs.iter().find_map(|(left, right, _, _)| {
                                if **left == rhs_ground && *left != *right {
                                    Some((*right).clone())
                                } else if **right == rhs_ground && *left != *right {
                                    Some((*left).clone())
                                } else {
                                    None
                                }
                            })
                        })
                        .unwrap_or(rhs_ground);
                    subst[slot] = Some(chosen);
                    progress = true;
                }
            }
        }
        if progress {
            continue;
        }
        // Pass 2: resolve remaining unbound slots by matching premise templates against
        // local hypothesis conjuncts. A type guard may match many local
        // variables. On retry, compare ambiguous matches with the more
        // specific premises visible through local equality expansion.
        let mut best_match: Option<(usize, Vec<Option<CanonicalTerm<GlobalId>>>)> = None;
        'alias_tier: for tier_alias in [0usize, alias_depth] {
            if tier_alias > 0 && local_set_eqs.is_empty() {
                break;
            }
            for &(prem, depth) in &prem_atoms {
                if subst[..depth].iter().all(Option::is_some) {
                    continue;
                }
                let mut match_count = 0usize;
                let mut first_filled: Option<Vec<Option<CanonicalTerm<GlobalId>>>> = None;
                let filled_before = subst.iter().filter(|x| x.is_some()).count();
                for (_, _, hterm) in local_conjuncts {
                    if !same_prop_head(prem, hterm) {
                        continue;
                    }
                    let mut trial = subst.to_vec();
                    if match_selected_template(
                        prem,
                        depth,
                        0,
                        hterm,
                        &mut trial,
                        local_set_eqs,
                        tier_alias,
                    ) {
                        let filled_after = trial.iter().filter(|x| x.is_some()).count();
                        if filled_after > filled_before {
                            match_count += 1;
                            if first_filled.is_none() {
                                first_filled = Some(trial);
                            }
                            if match_count > 4 {
                                break;
                            }
                        }
                    }
                }
                if match_count > 0 {
                    if let Some(filled) = first_filled {
                        let is_better = match &best_match {
                            None => true,
                            Some((best_cnt, _)) => match_count < *best_cnt,
                        };
                        if is_better {
                            best_match = Some((match_count, filled));
                            if match_count == 1 {
                                break 'alias_tier;
                            }
                        }
                    }
                }
            }
            if best_match.is_some() && !prefer_unique {
                break;
            }
        }
        if let Some((_, filled)) = best_match {
            subst.clone_from_slice(&filled);
            progress = true;
        }
        if !progress {
            break;
        }
    }
    subst.iter().all(Option::is_some)
}

pub(super) fn project_local_conjunct(
    ctx: &ProofContext<GlobalId>,
    hyp_idx: usize,
    path: &[bool],
) -> Option<BuiltProof<GlobalId>> {
    let mut p = hypothesis_proof(ctx, HypothesisIx(hyp_idx)).ok()?;
    for &right in path {
        p = if right {
            conjunction_right_proof(p).ok()?
        } else {
            conjunction_left_proof(p).ok()?
        };
    }
    Some(p)
}

/// Flatten all conjuncts of a `BuiltProof` into a map `term -> proof` inside the same `ctx`.
pub(super) fn flatten_proof_conjuncts(
    pf: BuiltProof<GlobalId>,
    out: &mut BTreeMap<CanonicalTerm<GlobalId>, BuiltProof<GlobalId>>,
) {
    let key = pf.statement().term().clone();
    if matches!(key, CanonicalTerm::And(_, _)) {
        if let Ok(lp) = conjunction_left_proof(pf.clone()) {
            flatten_proof_conjuncts(lp, out);
        }
        if let Ok(rp) = conjunction_right_proof(pf.clone()) {
            flatten_proof_conjuncts(rp, out);
        }
    }
    out.entry(key).or_insert(pf);
}

/// Prove a quantified / implicational premise `∀x_1..x_k. A_1 → ... → Body` by opening
/// its binders & antecedents in `felix_kernel`, specializing matching local `Forall`/`Imp`
/// hypotheses onto the opened variables & antecedents, and proving `Body`!
pub(super) fn prove_opened_quant_imp_premise(
    ctx: &ProofContext<GlobalId>,
    prem: &ScopedCheckedCore<GlobalId>,
    notions: &NotionRegistry,
    auto_imports: &mut ProofImports,
    depth: usize,
) -> Option<BuiltProof<GlobalId>> {
    enum OpenStep {
        Forall(CoreType),
        Imp(ScopedCheckedCore<GlobalId>),
    }
    let mut open_steps: Vec<OpenStep> = Vec::new();
    let mut ctx_stack: Vec<ProofContext<GlobalId>> = vec![ctx.clone()];
    let mut cur_ctx = ctx.clone();
    let mut cur_goal = prem.clone();
    let mut opened_foralls = 0usize;
    loop {
        if open_steps.len() >= 12 {
            break;
        }
        if let Some((CoreType::Set, body)) = open_scoped_forall(&cur_goal) {
            cur_ctx = cur_ctx.extend_binder(CoreType::Set);
            ctx_stack.push(cur_ctx.clone());
            open_steps.push(OpenStep::Forall(CoreType::Set));
            opened_foralls += 1;
            cur_goal = body;
        } else if let Some((ant, concl)) = open_scoped_implication(&cur_goal) {
            cur_ctx = cur_ctx.extend_hypothesis(ant.clone());
            ctx_stack.push(cur_ctx.clone());
            open_steps.push(OpenStep::Imp(ant));
            cur_goal = concl;
        } else {
            break;
        }
    }
    if open_steps.is_empty() {
        return None;
    }

    // Collect local conjuncts in `cur_ctx` (including newly assumed antecedents!).
    let mut open_conjuncts: Vec<(usize, Vec<bool>, &CanonicalTerm<GlobalId>)> = Vec::new();
    for (hi, h) in cur_ctx.hypotheses().iter().enumerate() {
        let mut path = Vec::new();
        collect_selected_conjuncts(hi, h.term(), &mut path, &mut open_conjuncts);
    }
    let open_set_eqs = extract_local_set_eqs(&open_conjuncts);

    // Specialize any ambient `Forall`/`Imp` local conjunct onto the opened binders
    // (`Bound(opened_foralls - 1), ..., Bound(0)`) and opened antecedents!
    let mut derived: BTreeMap<CanonicalTerm<GlobalId>, BuiltProof<GlobalId>> = BTreeMap::new();
    for &(hi, ref path, ht) in &open_conjuncts {
        if !matches!(
            ht,
            CanonicalTerm::Forall(CoreType::Set, _) | CanonicalTerm::Imp(_, _)
        ) {
            continue;
        }
        let Some(mut p) = project_local_conjunct(&cur_ctx, hi, path) else {
            continue;
        };
        let mut var_cursor = 0usize;
        let mut ok = true;
        let mut steps_taken = 0usize;
        while steps_taken < 12 {
            let cur_term = p.statement().term().clone();
            match &cur_term {
                CanonicalTerm::Forall(CoreType::Set, _) if var_cursor < opened_foralls => {
                    let b_idx = opened_foralls - 1 - var_cursor;
                    var_cursor += 1;
                    let Ok(b_sc) = cur_ctx.scoped_term(&CanonicalTerm::Bound(b_idx)) else {
                        ok = false;
                        break;
                    };
                    match forall_elimination_proof(p.clone(), b_sc) {
                        Ok(next_p) => {
                            p = next_p;
                            steps_taken += 1;
                        }
                        Err(_) => {
                            ok = false;
                            break;
                        }
                    }
                }
                CanonicalTerm::Imp(ant, _) => {
                    let Ok(ant_sc) = cur_ctx.scoped_term(ant) else {
                        ok = false;
                        break;
                    };
                    let ant_pf = open_conjuncts
                        .iter()
                        .find_map(|(ahi, apath, aht)| {
                            if **aht == **ant {
                                project_local_conjunct(&cur_ctx, *ahi, apath)
                            } else {
                                None
                            }
                        })
                        .or_else(|| {
                            prove_prop_by_local_eqs(
                                &cur_ctx,
                                &ant_sc,
                                &open_conjuncts,
                                &open_set_eqs,
                            )
                        });
                    if let Some(apf) = ant_pf {
                        match implication_elimination_proof(p.clone(), apf) {
                            Ok(next_p) => {
                                p = next_p;
                                steps_taken += 1;
                            }
                            Err(_) => {
                                ok = false;
                                break;
                            }
                        }
                    } else {
                        break;
                    }
                }
                _ => break,
            }
        }
        if ok && steps_taken > 0 {
            flatten_proof_conjuncts(p, &mut derived);
        }
    }

    // If `derived` produced new `Set` equalities (e.g. `A(q) = dom(q)` from `∀q ∈ Q. A(q) = dom(q)`),
    // temporarily extend `cur_ctx` with them so `rewrite_proof_to_target` and `prove_prop_by_local_eqs`
    // can rewrite inside `derived` proofs (e.g. `∃m. ∀t ∈ A(q). ...` -> `∃m. ∀t ∈ dom(q). ...`).
    let mut derived_eq_pfs: Vec<BuiltProof<GlobalId>> = Vec::new();
    for (dt, dpf) in &derived {
        if matches!(dt, CanonicalTerm::Eq(CoreType::Set, l, r) if l != r)
            && !open_conjuncts.iter().any(|(_, _, ht)| **ht == *dt)
        {
            derived_eq_pfs.push(dpf.clone());
            if derived_eq_pfs.len() >= 8 {
                break;
            }
        }
    }
    let work_ctx = if derived_eq_pfs.is_empty() {
        cur_ctx.clone()
    } else {
        let mut c = cur_ctx.clone();
        for eq_pf in &derived_eq_pfs {
            c = c.extend_hypothesis(eq_pf.statement().clone());
        }
        c
    };
    let work_goal = if derived_eq_pfs.is_empty() {
        cur_goal.clone()
    } else {
        work_ctx.scoped_term(cur_goal.term()).ok()?
    };
    let mut work_conjuncts: Vec<(usize, Vec<bool>, &CanonicalTerm<GlobalId>)> = Vec::new();
    for (hi, h) in work_ctx.hypotheses().iter().enumerate() {
        let mut path = Vec::new();
        collect_selected_conjuncts(hi, h.term(), &mut path, &mut work_conjuncts);
    }
    let work_set_eqs = extract_local_set_eqs(&work_conjuncts);
    let work_derived: BTreeMap<CanonicalTerm<GlobalId>, BuiltProof<GlobalId>> =
        if derived_eq_pfs.is_empty() {
            derived
        } else {
            let n = derived_eq_pfs.len();
            derived
                .into_iter()
                .map(|(k, p)| (k, p.weaken_hypotheses(n)))
                .collect()
        };

    // Prove `cur_goal` (splitting conjunctions if needed) using `derived`, `open_conjuncts`,
    // `prove_prop_by_local_eqs`, or recursive `prove_selected_premise`.
    #[allow(clippy::too_many_arguments)]
    fn prove_opened_body(
        ctx: &ProofContext<GlobalId>,
        target: &ScopedCheckedCore<GlobalId>,
        derived: &BTreeMap<CanonicalTerm<GlobalId>, BuiltProof<GlobalId>>,
        open_conjuncts: &[(usize, Vec<bool>, &CanonicalTerm<GlobalId>)],
        open_set_eqs: &[LocalSetEq<'_>],
        notions: &NotionRegistry,
        auto_imports: &mut ProofImports,
        depth: usize,
    ) -> Option<BuiltProof<GlobalId>> {
        if let Some(dp) = derived.get(target.term()) {
            return Some(dp.clone());
        }
        for dp in derived.values() {
            if let Some(rp) = rewrite_proof_to_target(ctx, dp.clone(), target.term(), open_set_eqs)
            {
                return Some(rp);
            }
        }
        if matches!(target.term(), CanonicalTerm::Exists(CoreType::Set, _)) {
            let mut ext_ctx = ctx.clone();
            let mut ext_pfs: Vec<BuiltProof<GlobalId>> = Vec::new();
            for (dt, dpf) in derived {
                if !open_conjuncts.iter().any(|(_, _, ht)| **ht == *dt) {
                    ext_ctx = ext_ctx.extend_hypothesis(dpf.statement().clone());
                    ext_pfs.push(dpf.clone());
                }
            }
            if let Ok(ext_target) = ext_ctx.scoped_term(target.term()) {
                let saved = auto_imports.len();
                if let Some(ex_pf) =
                    try_prove_local_exists(&ext_ctx, &ext_target, notions, auto_imports)
                {
                    let mut unwound = Some(ex_pf);
                    for (i, dpf) in ext_pfs.iter().enumerate().rev() {
                        let Some(cur_pf) = unwound.take() else {
                            break;
                        };
                        let Ok(imp_p) =
                            implication_introduction_proof(dpf.statement().clone(), cur_pf)
                        else {
                            break;
                        };
                        let Ok(elim_p) =
                            implication_elimination_proof(imp_p, dpf.clone().weaken_hypotheses(i))
                        else {
                            break;
                        };
                        unwound = Some(elim_p);
                    }
                    if let Some(final_pf) = unwound {
                        return Some(final_pf);
                    }
                }
                auto_imports.truncate(saved);
            }
        }
        if let Some((l, r)) = felix_core::split_scoped_conjunction(target) {
            let saved = auto_imports.len();
            if let Some(pl) = prove_opened_body(
                ctx,
                &l,
                derived,
                open_conjuncts,
                open_set_eqs,
                notions,
                auto_imports,
                depth + 1,
            ) {
                if let Some(pr) = prove_opened_body(
                    ctx,
                    &r,
                    derived,
                    open_conjuncts,
                    open_set_eqs,
                    notions,
                    auto_imports,
                    depth + 1,
                ) {
                    if let Ok(comb) = felix_kernel::conjunction_introduction_proof(pl, pr) {
                        return Some(comb);
                    }
                }
            }
            auto_imports.truncate(saved);
        }
        prove_selected_premise(
            ctx,
            target,
            open_conjuncts,
            open_set_eqs,
            notions,
            auto_imports,
            depth + 1,
        )
    }

    let mut body_pf = prove_opened_body(
        &work_ctx,
        &work_goal,
        &work_derived,
        &work_conjuncts,
        &work_set_eqs,
        notions,
        auto_imports,
        depth + 1,
    )?;
    for (i, eq_pf) in derived_eq_pfs.iter().enumerate().rev() {
        let imp_p = implication_introduction_proof(eq_pf.statement().clone(), body_pf).ok()?;
        body_pf = implication_elimination_proof(imp_p, eq_pf.clone().weaken_hypotheses(i)).ok()?;
    }

    // Wrap back in reverse order.
    for (idx, step) in open_steps.into_iter().enumerate().rev() {
        let prev_ctx = &ctx_stack[idx];
        body_pf = match step {
            OpenStep::Forall(ty) => forall_introduction_proof(prev_ctx, ty, body_pf).ok()?,
            OpenStep::Imp(ant) => implication_introduction_proof(ant, body_pf).ok()?,
        };
    }
    Some(body_pf)
}

pub(super) fn prove_selected_premise(
    ctx: &ProofContext<GlobalId>,
    prem: &ScopedCheckedCore<GlobalId>,
    local_conjuncts: &[(usize, Vec<bool>, &CanonicalTerm<GlobalId>)],
    local_set_eqs: &[LocalSetEq<'_>],
    notions: &NotionRegistry,
    auto_imports: &mut ProofImports,
    depth: usize,
) -> Option<BuiltProof<GlobalId>> {
    if depth > 6 {
        return None;
    }
    // 1. Exact local hypothesis or conjunction projection.
    for (hi, path, ht) in local_conjuncts {
        if **ht == *prem.term() {
            if let Some(p) = project_local_conjunct(ctx, *hi, path) {
                return Some(p);
            }
        }
    }
    // 2. Truth or reflexivity or symmetry of a local equality.
    match prem.term() {
        CanonicalTerm::Truth => {
            return felix_kernel::truth_introduction_proof(ctx).ok();
        }
        CanonicalTerm::Eq(_, l, r) if l == r => {
            if let Ok(p) = crate::kernel_helpers::reflexive(ctx, l) {
                return Some(p);
            }
        }
        CanonicalTerm::Eq(ty, l, r) => {
            for (hi, path, ht) in local_conjuncts {
                if let CanonicalTerm::Eq(hty, hl, hr) = ht {
                    if hty == ty && hl == r && hr == l {
                        if let Some(hp) = project_local_conjunct(ctx, *hi, path) {
                            if let Ok(sp) = crate::kernel_helpers::eq_sym(ctx, hp) {
                                return Some(sp);
                            }
                        }
                    }
                }
            }
        }
        _ => {}
    }
    // 3. Conjunction splitting.
    if let Some((l, r)) = felix_core::split_scoped_conjunction(prem) {
        let saved = auto_imports.len();
        if let Some(pl) = prove_selected_premise(
            ctx,
            &l,
            local_conjuncts,
            local_set_eqs,
            notions,
            auto_imports,
            depth + 1,
        ) {
            if let Some(pr) = prove_selected_premise(
                ctx,
                &r,
                local_conjuncts,
                local_set_eqs,
                notions,
                auto_imports,
                depth + 1,
            ) {
                if let Ok(comb) = felix_kernel::conjunction_introduction_proof(pl, pr) {
                    return Some(comb);
                }
            }
        }
        auto_imports.truncate(saved);
    }
    // 3b. Local equality rewriting (`c8 = g8(c2)`, `c9 = g66(c8, c8)`, etc.).
    if let Some(p) = prove_prop_by_local_eqs(ctx, prem, local_conjuncts, local_set_eqs) {
        return Some(p);
    }
    // 3c. Quantifier / implication opening with inner conjunction splitting/combining.
    if depth <= 1
        && matches!(
            prem.term(),
            CanonicalTerm::Forall(CoreType::Set, _) | CanonicalTerm::Imp(_, _)
        )
    {
        if let Some(p) = prove_opened_quant_imp_premise(ctx, prem, notions, auto_imports, depth) {
            return Some(p);
        }
    }
    // 4. Bounded kernel-replayed Notion proof ONLY on atomic predicates (`Global` / `Member`).
    if matches!(
        prem.term().application_spine().0,
        CanonicalTerm::Global(_) | CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member)
    ) {
        if let Some(p) =
            prove_by_notion_auto_import(ctx.global_typing(), notions, ctx, auto_imports, prem, 3)
        {
            return Some(p);
        }
    }
    None
}

pub(super) struct LocalDefExpansion<'a> {
    pub(super) source: SelectedFact<'a>,
    pub(super) args: Vec<CanonicalTerm<GlobalId>>,
    pub(super) post_proj_path: Vec<bool>,
}

pub(super) fn local_eqs_mention_head(
    head: &CanonicalTerm<GlobalId>,
    local_set_eqs: &[LocalSetEq<'_>],
) -> bool {
    local_set_eqs
        .iter()
        .any(|(l, r, _, _)| l.application_spine().0 == head || r.application_spine().0 == head)
}

pub(super) fn term_head_compatible(
    tmpl: &CanonicalTerm<GlobalId>,
    target: &CanonicalTerm<GlobalId>,
    local_set_eqs: &[LocalSetEq<'_>],
) -> bool {
    use CanonicalTerm::*;
    if matches!(tmpl, Bound(_)) || matches!(target, Bound(_)) {
        return true;
    }
    let direct = match (tmpl, target) {
        (Global(a), Global(b)) => a == b,
        (Intrinsic(a), Intrinsic(b)) => a == b,
        (OpaqueInteger(a), OpaqueInteger(b)) => a == b,
        (LogicalSelect(a), LogicalSelect(b)) => a == b,
        (App(_, _), App(_, _)) => {
            let (th, ta) = tmpl.application_spine();
            let (gh, ga) = target.application_spine();
            if matches!(th, Bound(_)) {
                return true;
            }
            if th != gh || ta.len() != ga.len() {
                false
            } else {
                ta.first()
                    .zip(ga.first())
                    .is_none_or(|(a, b)| term_head_compatible(a, b, local_set_eqs))
            }
        }
        _ => false,
    };
    if direct || local_set_eqs.is_empty() {
        return direct;
    }
    let th = tmpl.application_spine().0;
    let gh = target.application_spine().0;
    local_eqs_mention_head(th, local_set_eqs) || local_eqs_mention_head(gh, local_set_eqs)
}

pub(super) fn clause_head_compatible(
    clause: &CanonicalTerm<GlobalId>,
    goal: &CanonicalTerm<GlobalId>,
    local_set_eqs: &[LocalSetEq<'_>],
) -> bool {
    if !same_prop_head(clause, goal) {
        return false;
    }
    if let (CanonicalTerm::Eq(CoreType::Set, cl, cr), CanonicalTerm::Eq(CoreType::Set, gl, gr)) =
        (clause, goal)
    {
        return (term_head_compatible(cl, gl, local_set_eqs)
            && term_head_compatible(cr, gr, local_set_eqs))
            || (term_head_compatible(cl, gr, local_set_eqs)
                && term_head_compatible(cr, gl, local_set_eqs));
    }
    true
}

pub(super) fn def_rhs_has_compatible_clause(
    node: &CanonicalTerm<GlobalId>,
    goal: &CanonicalTerm<GlobalId>,
    local_set_eqs: &[LocalSetEq<'_>],
) -> bool {
    if clause_head_compatible(node, goal, local_set_eqs) {
        return true;
    }
    match node {
        CanonicalTerm::Forall(CoreType::Set, b) | CanonicalTerm::Imp(_, b) => {
            def_rhs_has_compatible_clause(b, goal, local_set_eqs)
        }
        CanonicalTerm::And(l, r) => {
            def_rhs_has_compatible_clause(l, goal, local_set_eqs)
                || def_rhs_has_compatible_clause(r, goal, local_set_eqs)
        }
        _ => false,
    }
}

pub(super) fn rhs_has_compatible_nested_def(
    node: &CanonicalTerm<GlobalId>,
    goal: &CanonicalTerm<GlobalId>,
    definition_facts: &BTreeMap<GlobalId, (String, FrozenCheckedCore<GlobalId>)>,
    active: &std::collections::BTreeSet<GlobalId>,
    local_set_eqs: &[LocalSetEq<'_>],
    remaining_hops: usize,
) -> bool {
    if remaining_hops == 0 {
        return false;
    }
    let mut active_mut = active.clone();
    let mut memo: std::collections::HashMap<(GlobalId, usize), bool> =
        std::collections::HashMap::new();
    let mut work: usize = 4_096;
    rhs_has_compatible_nested_def_memo(
        node,
        goal,
        definition_facts,
        &mut active_mut,
        local_set_eqs,
        remaining_hops,
        &mut memo,
        &mut work,
    )
}

#[allow(clippy::too_many_arguments)]
fn rhs_has_compatible_nested_def_memo(
    node: &CanonicalTerm<GlobalId>,
    goal: &CanonicalTerm<GlobalId>,
    definition_facts: &BTreeMap<GlobalId, (String, FrozenCheckedCore<GlobalId>)>,
    active: &mut std::collections::BTreeSet<GlobalId>,
    local_set_eqs: &[LocalSetEq<'_>],
    remaining_hops: usize,
    memo: &mut std::collections::HashMap<(GlobalId, usize), bool>,
    work: &mut usize,
) -> bool {
    if remaining_hops == 0 || *work == 0 {
        return false;
    }
    *work -= 1;
    match node {
        CanonicalTerm::And(l, r) => {
            rhs_has_compatible_nested_def_memo(
                l,
                goal,
                definition_facts,
                active,
                local_set_eqs,
                remaining_hops,
                memo,
                work,
            ) || rhs_has_compatible_nested_def_memo(
                r,
                goal,
                definition_facts,
                active,
                local_set_eqs,
                remaining_hops,
                memo,
                work,
            )
        }
        other => {
            let (head, args) = other.application_spine();
            if let CanonicalTerm::Global(gid) = head {
                if let Some(&cached) = memo.get(&(*gid, remaining_hops)) {
                    return cached;
                }
                if !active.contains(gid) {
                    if let Some((_, def_fact)) = definition_facts.get(gid) {
                        if let Some(sub_rhs) =
                            extract_pointwise_prop_def(def_fact, *gid, args.len())
                        {
                            if def_rhs_has_compatible_clause(sub_rhs, goal, local_set_eqs) {
                                memo.insert((*gid, remaining_hops), true);
                                return true;
                            }
                            if remaining_hops > 1 {
                                active.insert(*gid);
                                let hit = rhs_has_compatible_nested_def_memo(
                                    sub_rhs,
                                    goal,
                                    definition_facts,
                                    active,
                                    local_set_eqs,
                                    remaining_hops - 1,
                                    memo,
                                    work,
                                );
                                active.remove(gid);
                                if *work > 0 || hit {
                                    memo.insert((*gid, remaining_hops), hit);
                                }
                                return hit;
                            }
                        }
                    }
                    memo.insert((*gid, remaining_hops), false);
                }
            }
            false
        }
    }
}

pub(super) fn extract_pointwise_prop_def(
    def_fact: &FrozenCheckedCore<GlobalId>,
    expected_gid: GlobalId,
    expected_arity: usize,
) -> Option<&CanonicalTerm<GlobalId>> {
    let mut cur = def_fact.term();
    let mut arity = 0usize;
    while let CanonicalTerm::Forall(CoreType::Set, body) = cur {
        arity += 1;
        cur = body;
    }
    if arity != expected_arity {
        return None;
    }
    let CanonicalTerm::Eq(CoreType::Prop, lhs, rhs) = cur else {
        return None;
    };
    let (lhs_head, lhs_args) = lhs.application_spine();
    if *lhs_head != CanonicalTerm::Global(expected_gid) || lhs_args.len() != arity {
        return None;
    }
    for (i, a) in lhs_args.iter().enumerate() {
        if **a != CanonicalTerm::Bound(arity - 1 - i) {
            return None;
        }
    }
    Some(rhs.as_ref())
}

pub(super) fn subst_closed_args(
    term: &CanonicalTerm<GlobalId>,
    arity: usize,
    inner_depth: usize,
    args: &[CanonicalTerm<GlobalId>],
) -> CanonicalTerm<GlobalId> {
    use CanonicalTerm::*;
    match term {
        Bound(idx) => {
            if *idx < inner_depth {
                Bound(*idx)
            } else {
                let outer = *idx - inner_depth;
                if outer < arity {
                    let slot = arity - 1 - outer;
                    felix_core::shift_canonical(inner_depth, 0, &args[slot])
                } else {
                    Bound(*idx)
                }
            }
        }
        Global(_) | Intrinsic(_) | LogicalSelect(_) | OpaqueInteger(_) | Falsum | Truth => {
            term.clone()
        }
        Not(p) => CanonicalTerm::not(subst_closed_args(p, arity, inner_depth, args)),
        And(l, r) => CanonicalTerm::and(
            subst_closed_args(l, arity, inner_depth, args),
            subst_closed_args(r, arity, inner_depth, args),
        ),
        Or(l, r) => CanonicalTerm::or(
            subst_closed_args(l, arity, inner_depth, args),
            subst_closed_args(r, arity, inner_depth, args),
        ),
        Imp(l, r) => CanonicalTerm::imp(
            subst_closed_args(l, arity, inner_depth, args),
            subst_closed_args(r, arity, inner_depth, args),
        ),
        Eq(ty, l, r) => CanonicalTerm::eq_term(
            ty.clone(),
            subst_closed_args(l, arity, inner_depth, args),
            subst_closed_args(r, arity, inner_depth, args),
        ),
        App(f, a) => CanonicalTerm::app(
            subst_closed_args(f, arity, inner_depth, args),
            subst_closed_args(a, arity, inner_depth, args),
        ),
        Lam(ty, b) => CanonicalTerm::lam(
            ty.clone(),
            subst_closed_args(b, arity, inner_depth + 1, args),
        ),
        Forall(ty, b) => CanonicalTerm::forall(
            ty.clone(),
            subst_closed_args(b, arity, inner_depth + 1, args),
        ),
        Exists(ty, b) => CanonicalTerm::exists(
            ty.clone(),
            subst_closed_args(b, arity, inner_depth + 1, args),
        ),
    }
}

pub(super) fn collect_conjunct_paths<'a>(
    term: &'a CanonicalTerm<GlobalId>,
    path: &mut Vec<bool>,
    out: &mut Vec<(Vec<bool>, &'a CanonicalTerm<GlobalId>)>,
) {
    if let CanonicalTerm::And(l, r) = term {
        path.push(false);
        collect_conjunct_paths(l, path, out);
        path.pop();
        path.push(true);
        collect_conjunct_paths(r, path, out);
        path.pop();
    } else {
        out.push((path.clone(), term));
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn materialize_local_def_proof(
    ctx: &ProofContext<GlobalId>,
    hyp_idx: usize,
    hyp_path: &[bool],
    chain: &[LocalDefExpansion<'_>],
    steps: &[SelectedStep<'_>],
    subst: &[Option<CanonicalTerm<GlobalId>>],
    goal: &ScopedCheckedCore<GlobalId>,
    local_conjuncts: &[(usize, Vec<bool>, &CanonicalTerm<GlobalId>)],
    local_set_eqs: &[LocalSetEq<'_>],
    notions: &NotionRegistry,
    auto_imports: &mut ProofImports,
) -> Option<BuiltProof<GlobalId>> {
    let saved_len = auto_imports.len();
    let mut base_pf = project_local_conjunct(ctx, hyp_idx, hyp_path)?;
    for exp in chain {
        let ix = auto_imports.intern(exp.source);
        let mut eq_pf = felix_kernel::imported_proof(ctx, ix, exp.source.fact);
        for arg in &exp.args {
            let Ok(arg_sc) = ctx.scoped_term(arg) else {
                auto_imports.truncate(saved_len);
                return None;
            };
            let Ok(next_eq) = forall_elimination_proof(eq_pf, arg_sc) else {
                auto_imports.truncate(saved_len);
                return None;
            };
            eq_pf = next_eq;
        }
        let Ok(expanded_pf) = felix_kernel::equality_modus_ponens_proof(eq_pf, base_pf) else {
            auto_imports.truncate(saved_len);
            return None;
        };
        base_pf = expanded_pf;
        for &is_right in &exp.post_proj_path {
            let next_pf = if is_right {
                conjunction_right_proof(base_pf)
            } else {
                conjunction_left_proof(base_pf)
            };
            match next_pf {
                Ok(p) => base_pf = p,
                Err(_) => {
                    auto_imports.truncate(saved_len);
                    return None;
                }
            }
        }
    }
    let Some(proof) = materialize_proof_steps_raw(
        ctx,
        base_pf,
        saved_len,
        steps,
        subst,
        local_conjuncts,
        local_set_eqs,
        notions,
        auto_imports,
    ) else {
        auto_imports.truncate(saved_len);
        return None;
    };
    if proof.statement().term() == goal.term() {
        return Some(proof);
    }
    if let Some(rw) = rewrite_proof_to_target(ctx, proof, goal.term(), local_set_eqs) {
        return Some(rw);
    }
    auto_imports.truncate(saved_len);
    None
}

#[allow(clippy::too_many_arguments)]
pub(super) fn visit_local_def_rule<'a>(
    ctx: &ProofContext<GlobalId>,
    goal: &ScopedCheckedCore<GlobalId>,
    hyp_idx: usize,
    hyp_path: &[bool],
    chain: &[LocalDefExpansion<'_>],
    node: &'a CanonicalTerm<GlobalId>,
    depth: usize,
    steps: &mut Vec<SelectedStep<'a>>,
    local_conjuncts: &[(usize, Vec<bool>, &CanonicalTerm<GlobalId>)],
    local_set_eqs: &[LocalSetEq<'_>],
    notions: &NotionRegistry,
    auto_imports: &mut ProofImports,
    work: &mut usize,
) -> Option<BuiltProof<GlobalId>> {
    if *work == 0 {
        return None;
    }
    *work -= 1;

    if same_prop_head(node, goal.term()) {
        let mut subst = vec![None; depth];
        if match_selected_template(node, depth, 0, goal.term(), &mut subst, local_set_eqs, 2)
            && resolve_selected_slots(steps, &mut subst, local_conjuncts, local_set_eqs)
        {
            if let Some(p) = materialize_local_def_proof(
                ctx,
                hyp_idx,
                hyp_path,
                chain,
                steps,
                &subst,
                goal,
                local_conjuncts,
                local_set_eqs,
                notions,
                auto_imports,
            ) {
                return Some(p);
            }
        }
        if let (CanonicalTerm::Eq(CoreType::Set, _, _), CanonicalTerm::Eq(CoreType::Set, gl, gr)) =
            (node, goal.term())
        {
            let flipped_term =
                CanonicalTerm::eq_term(CoreType::Set, (**gr).clone(), (**gl).clone());
            let mut sym_subst = vec![None; depth];
            if match_selected_template(
                node,
                depth,
                0,
                &flipped_term,
                &mut sym_subst,
                local_set_eqs,
                2,
            ) && resolve_selected_slots(steps, &mut sym_subst, local_conjuncts, local_set_eqs)
            {
                if let Ok(flipped_goal) = ctx.scoped_term(&flipped_term) {
                    let saved_len = auto_imports.len();
                    if let Some(p) = materialize_local_def_proof(
                        ctx,
                        hyp_idx,
                        hyp_path,
                        chain,
                        steps,
                        &sym_subst,
                        &flipped_goal,
                        local_conjuncts,
                        local_set_eqs,
                        notions,
                        auto_imports,
                    ) {
                        if let Ok(sym_p) = crate::kernel_helpers::eq_sym(ctx, p) {
                            return Some(sym_p);
                        }
                    }
                    auto_imports.truncate(saved_len);
                }
            }
        }
    }

    match node {
        CanonicalTerm::Forall(CoreType::Set, body) => {
            steps.push(SelectedStep::Instantiate);
            let res = visit_local_def_rule(
                ctx,
                goal,
                hyp_idx,
                hyp_path,
                chain,
                body,
                depth + 1,
                steps,
                local_conjuncts,
                local_set_eqs,
                notions,
                auto_imports,
                work,
            );
            steps.pop();
            res
        }
        CanonicalTerm::Imp(prem, body) => {
            steps.push(SelectedStep::Apply { prem, depth });
            let res = visit_local_def_rule(
                ctx,
                goal,
                hyp_idx,
                hyp_path,
                chain,
                body,
                depth,
                steps,
                local_conjuncts,
                local_set_eqs,
                notions,
                auto_imports,
                work,
            );
            steps.pop();
            res
        }
        CanonicalTerm::And(l, r) => {
            steps.push(SelectedStep::ProjectLeft);
            if let Some(p) = visit_local_def_rule(
                ctx,
                goal,
                hyp_idx,
                hyp_path,
                chain,
                l,
                depth,
                steps,
                local_conjuncts,
                local_set_eqs,
                notions,
                auto_imports,
                work,
            ) {
                steps.pop();
                return Some(p);
            }
            steps.pop();
            steps.push(SelectedStep::ProjectRight);
            let res = visit_local_def_rule(
                ctx,
                goal,
                hyp_idx,
                hyp_path,
                chain,
                r,
                depth,
                steps,
                local_conjuncts,
                local_set_eqs,
                notions,
                auto_imports,
                work,
            );
            steps.pop();
            res
        }
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn materialize_selected_proof_raw(
    ctx: &ProofContext<GlobalId>,
    fact: SelectedFact<'_>,
    steps: &[SelectedStep<'_>],
    subst: &[Option<CanonicalTerm<GlobalId>>],
    local_conjuncts: &[(usize, Vec<bool>, &CanonicalTerm<GlobalId>)],
    local_set_eqs: &[LocalSetEq<'_>],
    notions: &NotionRegistry,
    auto_imports: &mut ProofImports,
) -> Option<BuiltProof<GlobalId>> {
    let saved_len = auto_imports.len();
    let ix = auto_imports.intern(fact);
    let proof = felix_kernel::imported_proof(ctx, ix, fact.fact);
    materialize_proof_steps_raw(
        ctx,
        proof,
        saved_len,
        steps,
        subst,
        local_conjuncts,
        local_set_eqs,
        notions,
        auto_imports,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn materialize_proof_steps_raw(
    ctx: &ProofContext<GlobalId>,
    mut proof: BuiltProof<GlobalId>,
    saved_len: usize,
    steps: &[SelectedStep<'_>],
    subst: &[Option<CanonicalTerm<GlobalId>>],
    local_conjuncts: &[(usize, Vec<bool>, &CanonicalTerm<GlobalId>)],
    local_set_eqs: &[LocalSetEq<'_>],
    notions: &NotionRegistry,
    auto_imports: &mut ProofImports,
) -> Option<BuiltProof<GlobalId>> {
    let mut inst_cursor = 0usize;
    for step in steps {
        match step {
            SelectedStep::Instantiate => {
                let Some(arg_term) = subst.get(inst_cursor).and_then(|o| o.as_ref()) else {
                    auto_imports.truncate(saved_len);
                    return None;
                };
                inst_cursor += 1;
                let Ok(arg_scoped) = ctx.scoped_term(arg_term) else {
                    auto_imports.truncate(saved_len);
                    return None;
                };
                match forall_elimination_proof(proof, arg_scoped) {
                    Ok(p) => proof = p,
                    Err(_) => {
                        auto_imports.truncate(saved_len);
                        return None;
                    }
                }
            }
            SelectedStep::Apply { .. } => {
                let Some((prem, _)) = open_scoped_implication(proof.statement()) else {
                    auto_imports.truncate(saved_len);
                    return None;
                };
                let Some(prem_pf) = prove_selected_premise(
                    ctx,
                    &prem,
                    local_conjuncts,
                    local_set_eqs,
                    notions,
                    auto_imports,
                    0,
                )
                .or_else(|| {
                    // A local domain may abbreviate an application that itself
                    // contains local names. Keep the same per-pair work cap.
                    rewrite_local_hypothesis(ctx, &prem, local_conjuncts, local_set_eqs, 5)
                }) else {
                    auto_imports.truncate(saved_len);
                    return None;
                };
                match implication_elimination_proof(proof, prem_pf) {
                    Ok(p) => proof = p,
                    Err(_) => {
                        auto_imports.truncate(saved_len);
                        return None;
                    }
                }
            }
            SelectedStep::ProjectLeft => match conjunction_left_proof(proof) {
                Ok(p) => proof = p,
                Err(_) => {
                    auto_imports.truncate(saved_len);
                    return None;
                }
            },
            SelectedStep::ProjectRight => match conjunction_right_proof(proof) {
                Ok(p) => proof = p,
                Err(_) => {
                    auto_imports.truncate(saved_len);
                    return None;
                }
            },
            SelectedStep::IffFwd { .. } => {
                let lhs_t = match proof.statement().term() {
                    CanonicalTerm::Eq(CoreType::Prop, lhs_t, _) => (**lhs_t).clone(),
                    _ => {
                        auto_imports.truncate(saved_len);
                        return None;
                    }
                };
                let Ok(lhs_sc) = ctx.scoped_term(&lhs_t) else {
                    auto_imports.truncate(saved_len);
                    return None;
                };
                let Some(lhs_pf) = prove_selected_premise(
                    ctx,
                    &lhs_sc,
                    local_conjuncts,
                    local_set_eqs,
                    notions,
                    auto_imports,
                    0,
                ) else {
                    auto_imports.truncate(saved_len);
                    return None;
                };
                match felix_kernel::equality_modus_ponens_proof(proof, lhs_pf) {
                    Ok(p) => proof = p,
                    Err(_) => {
                        auto_imports.truncate(saved_len);
                        return None;
                    }
                }
            }
            SelectedStep::IffBwd { .. } => {
                let rhs_t = match proof.statement().term() {
                    CanonicalTerm::Eq(CoreType::Prop, _, rhs_t) => (**rhs_t).clone(),
                    _ => {
                        auto_imports.truncate(saved_len);
                        return None;
                    }
                };
                let Ok(rhs_sc) = ctx.scoped_term(&rhs_t) else {
                    auto_imports.truncate(saved_len);
                    return None;
                };
                let Some(rhs_pf) = prove_selected_premise(
                    ctx,
                    &rhs_sc,
                    local_conjuncts,
                    local_set_eqs,
                    notions,
                    auto_imports,
                    0,
                ) else {
                    auto_imports.truncate(saved_len);
                    return None;
                };
                let Ok(sym_eq) = crate::kernel_helpers::eq_sym(ctx, proof) else {
                    auto_imports.truncate(saved_len);
                    return None;
                };
                match felix_kernel::equality_modus_ponens_proof(sym_eq, rhs_pf) {
                    Ok(p) => proof = p,
                    Err(_) => {
                        auto_imports.truncate(saved_len);
                        return None;
                    }
                }
            }
        }
    }
    Some(proof)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn materialize_selected_proof(
    ctx: &ProofContext<GlobalId>,
    fact: SelectedFact<'_>,
    steps: &[SelectedStep<'_>],
    subst: &[Option<CanonicalTerm<GlobalId>>],
    goal: &ScopedCheckedCore<GlobalId>,
    local_conjuncts: &[(usize, Vec<bool>, &CanonicalTerm<GlobalId>)],
    local_set_eqs: &[LocalSetEq<'_>],
    notions: &NotionRegistry,
    auto_imports: &mut ProofImports,
) -> Option<BuiltProof<GlobalId>> {
    let saved_len = auto_imports.len();
    let proof = materialize_selected_proof_raw(
        ctx,
        fact,
        steps,
        subst,
        local_conjuncts,
        local_set_eqs,
        notions,
        auto_imports,
    )?;
    if proof.statement().term() == goal.term() {
        return Some(proof);
    }
    if let Some(rw) = rewrite_proof_to_target(ctx, proof, goal.term(), local_set_eqs) {
        return Some(rw);
    }
    auto_imports.truncate(saved_len);
    None
}

/// Lift an existential conclusion `A ∧ ∃x:Set. B(x)` (or `∃x:Set. B(x)`) into a reordered
/// existential goal `∃x:Set. G(x)` purely inside `felix_kernel`.
#[allow(clippy::too_many_arguments)]
pub(super) fn try_match_and_lift_exists_conclusion<'a>(
    ctx: &ProofContext<GlobalId>,
    goal: &ScopedCheckedCore<GlobalId>,
    g_body: &CanonicalTerm<GlobalId>,
    fact: SelectedFact<'_>,
    extra_conj_tmpl: Option<&'a CanonicalTerm<GlobalId>>,
    ex_body_tmpl: &'a CanonicalTerm<GlobalId>,
    depth: usize,
    steps: &[SelectedStep<'a>],
    local_conjuncts: &[(usize, Vec<bool>, &CanonicalTerm<GlobalId>)],
    local_set_eqs: &[LocalSetEq<'_>],
    notions: &NotionRegistry,
    auto_imports: &mut ProofImports,
) -> Option<BuiltProof<GlobalId>> {
    let mut goal_leaves = Vec::new();
    collect_template_conjuncts(g_body, &mut goal_leaves);
    let mut src_templates: Vec<CanonicalTerm<GlobalId>> = Vec::new();
    if let Some(a_t) = extra_conj_tmpl {
        let mut a_leaves = Vec::new();
        collect_template_conjuncts(a_t, &mut a_leaves);
        for al in a_leaves {
            src_templates.push(felix_core::shift_canonical(1, 0, al));
        }
    }
    let mut b_leaves = Vec::new();
    collect_template_conjuncts(ex_body_tmpl, &mut b_leaves);
    for bl in b_leaves {
        src_templates.push(bl.clone());
    }
    // Match each `goal_leaf` against a `src_template` at `inner_depth = 1`.
    let mut subst = vec![None; depth];
    for gl in &goal_leaves {
        let mut matched = false;
        for st in &src_templates {
            let saved = subst.clone();
            if match_selected_template(st, depth, 1, gl, &mut subst, local_set_eqs, 2) {
                matched = true;
                break;
            }
            subst = saved;
        }
        if !matched {
            return None;
        }
    }
    let saved_len = auto_imports.len();
    let raw_pf = apply_resolved_slots(
        steps,
        &subst,
        local_conjuncts,
        local_set_eqs,
        auto_imports,
        |slots, imports| {
            materialize_selected_proof_raw(
                ctx,
                fact,
                steps,
                slots,
                local_conjuncts,
                local_set_eqs,
                notions,
                imports,
            )
        },
    )?;
    let (extra_pf_opt, ex_pf) = if extra_conj_tmpl.is_some() {
        let Ok(lp) = conjunction_left_proof(raw_pf.clone()) else {
            auto_imports.truncate(saved_len);
            return None;
        };
        let Ok(rp) = conjunction_right_proof(raw_pf) else {
            auto_imports.truncate(saved_len);
            return None;
        };
        (Some(lp), rp)
    } else {
        (None, raw_pf)
    };
    fn assemble_conj_from_avail(
        ctx: &ProofContext<GlobalId>,
        target: &CanonicalTerm<GlobalId>,
        avail: &BTreeMap<CanonicalTerm<GlobalId>, BuiltProof<GlobalId>>,
        wb_set_eqs: &[LocalSetEq<'_>],
    ) -> Option<BuiltProof<GlobalId>> {
        if let Some(p) = avail.get(target) {
            return Some(p.clone());
        }
        if let CanonicalTerm::And(l, r) = target {
            let pl = assemble_conj_from_avail(ctx, l, avail, wb_set_eqs)?;
            let pr = assemble_conj_from_avail(ctx, r, avail, wb_set_eqs)?;
            return felix_kernel::conjunction_introduction_proof(pl, pr).ok();
        }
        for p in avail.values() {
            if let Some(rw) = rewrite_proof_to_target(ctx, p.clone(), target, wb_set_eqs) {
                return Some(rw);
            }
        }
        None
    }

    let has_extra = extra_pf_opt.is_some();
    let (work_ctx, work_ex_pf) = if let Some(ref ep) = extra_pf_opt {
        (
            ctx.extend_hypothesis(ep.statement().clone()),
            ex_pf.weaken_hypotheses(1),
        )
    } else {
        (ctx.clone(), ex_pf)
    };
    let shifted_goal = felix_core::shift_canonical(1, 0, goal.term());
    let lifted_res =
        crate::kernel_helpers::exists_e(&work_ctx, work_ex_pf, goal.term(), |ctx_wb| {
            let mut avail: BTreeMap<CanonicalTerm<GlobalId>, BuiltProof<GlobalId>> =
                BTreeMap::new();
            if let Ok(h_bw) = hypothesis_proof(ctx_wb, HypothesisIx(0)) {
                flatten_proof_conjuncts(h_bw, &mut avail);
            }
            if has_extra {
                if let Ok(h_ex) = hypothesis_proof(ctx_wb, HypothesisIx(1)) {
                    flatten_proof_conjuncts(h_ex, &mut avail);
                }
            }
            let mut wb_conjuncts: Vec<(usize, Vec<bool>, &CanonicalTerm<GlobalId>)> = Vec::new();
            for (hi, h) in ctx_wb.hypotheses().iter().enumerate() {
                let mut path = Vec::new();
                collect_selected_conjuncts(hi, h.term(), &mut path, &mut wb_conjuncts);
            }
            let wb_set_eqs = extract_local_set_eqs(&wb_conjuncts);
            let g_body_pf = assemble_conj_from_avail(ctx_wb, g_body, &avail, &wb_set_eqs)
                .ok_or_else(|| "cannot assemble lifted exists body".to_string())?;
            crate::kernel_helpers::exists_i(
                ctx_wb,
                &shifted_goal,
                &CanonicalTerm::Bound(0),
                g_body_pf,
            )
        });
    let Ok(mut res) = lifted_res else {
        auto_imports.truncate(saved_len);
        return None;
    };
    if let Some(ep) = extra_pf_opt {
        let Ok(imp_p) = implication_introduction_proof(ep.statement().clone(), res) else {
            auto_imports.truncate(saved_len);
            return None;
        };
        let Ok(final_p) = implication_elimination_proof(imp_p, ep) else {
            auto_imports.truncate(saved_len);
            return None;
        };
        res = final_p;
    }
    if res.statement().term() == goal.term() {
        Some(res)
    } else {
        auto_imports.truncate(saved_len);
        None
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn visit_selected_rule<'a>(
    ctx: &ProofContext<GlobalId>,
    goal: &ScopedCheckedCore<GlobalId>,
    fact: SelectedFact<'_>,
    node: &'a CanonicalTerm<GlobalId>,
    depth: usize,
    allow_iff: bool,
    steps: &mut Vec<SelectedStep<'a>>,
    local_conjuncts: &[(usize, Vec<bool>, &CanonicalTerm<GlobalId>)],
    local_set_eqs: &[LocalSetEq<'_>],
    notions: &NotionRegistry,
    auto_imports: &mut ProofImports,
    work: &mut usize,
) -> Option<BuiltProof<GlobalId>> {
    if *work == 0 {
        return None;
    }
    *work -= 1;

    // Try matching `node` directly against `goal.term()`.
    if same_prop_head(node, goal.term()) {
        let mut attempt = |target: &ScopedCheckedCore<GlobalId>, regrouped: bool| {
            let mut subst = vec![None; depth];
            if !match_selected_template(node, depth, 0, target.term(), &mut subst, local_set_eqs, 2)
            {
                return None;
            }
            apply_resolved_slots(
                steps,
                &subst,
                local_conjuncts,
                local_set_eqs,
                auto_imports,
                |slots, imports| {
                    let proof = materialize_selected_proof(
                        ctx,
                        fact,
                        steps,
                        slots,
                        target,
                        local_conjuncts,
                        local_set_eqs,
                        notions,
                        imports,
                    )?;
                    if regrouped {
                        regroup::prove(ctx, proof, goal.term())
                    } else {
                        Some(proof)
                    }
                },
            )
        };
        if let Some(p) = attempt(goal, false) {
            return Some(p);
        }
        // An item in a list can itself be a conjunction. Match the same
        // witnesses in the grouping of the citation, then prove the original
        // goal inside the attempt so a failed transport rolls back imports.
        if let Some(aligned) = regroup::aligned_goal(ctx, goal.term(), node) {
            if let Some(p) = attempt(&aligned, true) {
                return Some(p);
            }
        }
    }

    // Handle existential lifting `A ∧ ∃x. B(x) ⊢ ∃x. rearranged(A, B(x))` or `∃x. B(x) ⊢ ∃x. B'(x)`.
    if let CanonicalTerm::Exists(CoreType::Set, g_body) = goal.term() {
        match node {
            CanonicalTerm::And(a, ex) => {
                if let CanonicalTerm::Exists(CoreType::Set, b) = ex.as_ref() {
                    if let Some(p) = try_match_and_lift_exists_conclusion(
                        ctx,
                        goal,
                        g_body,
                        fact,
                        Some(a),
                        b,
                        depth,
                        steps,
                        local_conjuncts,
                        local_set_eqs,
                        notions,
                        auto_imports,
                    ) {
                        return Some(p);
                    }
                }
            }
            CanonicalTerm::Exists(CoreType::Set, b) => {
                if let Some(p) = try_match_and_lift_exists_conclusion(
                    ctx,
                    goal,
                    g_body,
                    fact,
                    None,
                    b,
                    depth,
                    steps,
                    local_conjuncts,
                    local_set_eqs,
                    notions,
                    auto_imports,
                ) {
                    return Some(p);
                }
            }
            _ => {}
        }
    }

    match node {
        CanonicalTerm::Forall(_, body) => {
            steps.push(SelectedStep::Instantiate);
            let res = visit_selected_rule(
                ctx,
                goal,
                fact,
                body,
                depth + 1,
                allow_iff,
                steps,
                local_conjuncts,
                local_set_eqs,
                notions,
                auto_imports,
                work,
            );
            steps.pop();
            res
        }
        CanonicalTerm::Imp(prem, body) => {
            steps.push(SelectedStep::Apply { prem, depth });
            let res = visit_selected_rule(
                ctx,
                goal,
                fact,
                body,
                depth,
                allow_iff,
                steps,
                local_conjuncts,
                local_set_eqs,
                notions,
                auto_imports,
                work,
            );
            steps.pop();
            res
        }
        CanonicalTerm::And(l, r) => {
            steps.push(SelectedStep::ProjectLeft);
            if let Some(p) = visit_selected_rule(
                ctx,
                goal,
                fact,
                l,
                depth,
                allow_iff,
                steps,
                local_conjuncts,
                local_set_eqs,
                notions,
                auto_imports,
                work,
            ) {
                steps.pop();
                return Some(p);
            }
            steps.pop();
            steps.push(SelectedStep::ProjectRight);
            let res = visit_selected_rule(
                ctx,
                goal,
                fact,
                r,
                depth,
                allow_iff,
                steps,
                local_conjuncts,
                local_set_eqs,
                notions,
                auto_imports,
                work,
            );
            steps.pop();
            res
        }
        CanonicalTerm::Eq(CoreType::Prop, l, r) if allow_iff => {
            steps.push(SelectedStep::IffBwd { rhs: r, depth });
            if let Some(p) = visit_selected_rule(
                ctx,
                goal,
                fact,
                l,
                depth,
                allow_iff,
                steps,
                local_conjuncts,
                local_set_eqs,
                notions,
                auto_imports,
                work,
            ) {
                steps.pop();
                return Some(p);
            }
            steps.pop();
            steps.push(SelectedStep::IffFwd { lhs: l, depth });
            let res = visit_selected_rule(
                ctx,
                goal,
                fact,
                r,
                depth,
                allow_iff,
                steps,
                local_conjuncts,
                local_set_eqs,
                notions,
                auto_imports,
                work,
            );
            steps.pop();
            res
        }
        _ => None,
    }
}

/// Package an existential goal `∃X_0..X_{k-1}. body` (including interleaved `∃X_0. (A ∧ ∃X_1. B)`)
/// whose witnesses and conjuncts are already present in `ctx.hypotheses()` (modulo local
/// equalities / `Forall`-`Imp` opening / `Notion`), purely inside `felix_kernel`!
pub(super) fn try_prove_local_exists(
    ctx: &ProofContext<GlobalId>,
    goal: &ScopedCheckedCore<GlobalId>,
    notions: &NotionRegistry,
    auto_imports: &mut ProofImports,
) -> Option<BuiltProof<GlobalId>> {
    fn collect_exists_leaves<'a>(
        term: &'a CanonicalTerm<GlobalId>,
        depth: usize,
        num_slots: &mut usize,
        out: &mut Vec<(&'a CanonicalTerm<GlobalId>, usize)>,
    ) {
        match term {
            CanonicalTerm::Exists(CoreType::Set, body) => {
                *num_slots = (*num_slots).max(depth + 1);
                collect_exists_leaves(body, depth + 1, num_slots, out);
            }
            CanonicalTerm::And(l, r) => {
                collect_exists_leaves(l, depth, num_slots, out);
                collect_exists_leaves(r, depth, num_slots, out);
            }
            other => {
                out.push((other, depth));
            }
        }
    }
    let mut num_slots = 0usize;
    let mut leaves = Vec::new();
    collect_exists_leaves(goal.term(), 0, &mut num_slots, &mut leaves);
    if num_slots == 0 || num_slots > 8 {
        return None;
    }
    let mut local_conjuncts: Vec<(usize, Vec<bool>, &CanonicalTerm<GlobalId>)> = Vec::new();
    for (hi, h) in ctx.hypotheses().iter().enumerate() {
        let mut path = Vec::new();
        collect_selected_conjuncts(hi, h.term(), &mut path, &mut local_conjuncts);
    }
    let local_set_eqs = extract_local_set_eqs(&local_conjuncts);
    let steps: Vec<SelectedStep<'_>> = leaves
        .iter()
        .map(|&(prem, depth)| SelectedStep::Apply { prem, depth })
        .collect();
    let mut subst = vec![None; num_slots];
    if !resolve_selected_slots(&steps, &mut subst, &local_conjuncts, &local_set_eqs) {
        return None;
    }
    let witnesses: Vec<CanonicalTerm<GlobalId>> = subst.into_iter().collect::<Option<Vec<_>>>()?;

    #[allow(clippy::too_many_arguments)]
    fn build_exists_proof(
        ctx: &ProofContext<GlobalId>,
        term: &CanonicalTerm<GlobalId>,
        depth: usize,
        witnesses: &[CanonicalTerm<GlobalId>],
        local_conjuncts: &[(usize, Vec<bool>, &CanonicalTerm<GlobalId>)],
        local_set_eqs: &[LocalSetEq<'_>],
        notions: &NotionRegistry,
        auto_imports: &mut ProofImports,
    ) -> Option<BuiltProof<GlobalId>> {
        match term {
            CanonicalTerm::Exists(CoreType::Set, body) => {
                let w = witnesses.get(depth)?;
                let body_inst = felix_core::instantiate_canonical(w, body);
                let body_pf = build_exists_proof(
                    ctx,
                    &body_inst,
                    depth + 1,
                    witnesses,
                    local_conjuncts,
                    local_set_eqs,
                    notions,
                    auto_imports,
                )?;
                crate::kernel_helpers::exists_i(ctx, term, w, body_pf).ok()
            }
            CanonicalTerm::And(l, r) => {
                let pl = build_exists_proof(
                    ctx,
                    l,
                    depth,
                    witnesses,
                    local_conjuncts,
                    local_set_eqs,
                    notions,
                    auto_imports,
                )?;
                let pr = build_exists_proof(
                    ctx,
                    r,
                    depth,
                    witnesses,
                    local_conjuncts,
                    local_set_eqs,
                    notions,
                    auto_imports,
                )?;
                felix_kernel::conjunction_introduction_proof(pl, pr).ok()
            }
            leaf => {
                let leaf_sc = ctx.scoped_term(leaf).ok()?;
                prove_selected_premise(
                    ctx,
                    &leaf_sc,
                    local_conjuncts,
                    local_set_eqs,
                    notions,
                    auto_imports,
                    0,
                )
            }
        }
    }

    let saved_len = auto_imports.len();
    let res = build_exists_proof(
        ctx,
        goal.term(),
        0,
        &witnesses,
        &local_conjuncts,
        &local_set_eqs,
        notions,
        auto_imports,
    );
    if res.is_none() {
        auto_imports.truncate(saved_len);
    }
    res
}
