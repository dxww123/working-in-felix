use super::*;

// ---------------------------------------------------------------------------
// Phase 4: Higher-order universal trigger matching & instantiation
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub(super) struct HoAxiom<G> {
    pub(super) source: FactRef,
    /// Prefix of outer `Forall` binder types up to and including the last non-`Set` binder.
    pub(super) prefix_types: Vec<CoreType>,
    /// Subterm triggers extracted from the body (living at depth `prefix_types.len()`).
    pub(super) triggers: Vec<CanonicalTerm<G>>,
    /// Antecedent and conclusion formulas along the outer `Imp` / `Forall(Set)` spine, paired
    /// with their number of peeled inner `Forall(Set)` binders (`0` = full formula; `1..=12` =
    /// stripped atomic body matched via `match_metered_with_inner_sets` for Miller constant-λ
    /// lifting like `XS @ Xs1` vs `ccdr`).
    pub(super) spine_formulas: Vec<(usize, CanonicalTerm<G>)>,
    /// `Some((p, q))` (`p < q < prefix_types.len()`) iff `ax` is a `2..=4`-slot symmetric
    /// congruence (`∀... F ... G ... => C[F] = C[G]` or `C[F] <=> C[G]`): allows deduplicating
    /// swapped `(p ↔ q)` tuples, skipping trivial reflexive `args[p] == args[q]` instances,
    /// cross-round `already_tried` skipping, and prioritizing `(goal_Lam, Lam)` pairs!
    pub(super) symm_cong_pair: Option<(usize, usize)>,
    /// `true` iff any outer `Imp` antecedent along the axiom's spine contains a `Forall`
    /// quantifier (e.g. `logical_graph_on_domain_type`: `(∀x. x ∈ A => F x ∈ B) => ...`),
    /// where grounding matched `Set` slots prevents Skolemized domain-guard blowup.
    pub(super) has_quantified_antecedent: bool,
}

/// Collect which prefix binder slots `0..k` appear free in `term` (at inner depth `inner_d`).
/// Returns `None` if `term` references any enclosing inner-bound variable (`d - inner_d <= i < d`),
/// while permitting variables bound locally inside `term` (`i < d - inner_d`).
pub(super) fn collect_prefix_slots<G>(
    term: &CanonicalTerm<G>,
    k: usize,
    inner_d: usize,
    used: &mut [bool],
) -> bool {
    crate::dag::scoped(term, inner_d, |node, d| {
        if let CanonicalTerm::Bound(index) = node {
            let local_d = d - inner_d;
            if *index < local_d {
                return Some(());
            }
            let rel = index.checked_sub(d)?;
            if rel < k {
                used[k - 1 - rel] = true;
            }
        }
        Some(())
    })
    .is_some()
}
/// Extract minimal maximal-spine compound application triggers covering at least one
/// non-`Set` prefix binder. Walks each curried `App` spine once from outermost to innermost
/// so partial curried prefixes (`f @ x` inside valid `f @ x @ y`) never flood matching with
/// incomplete 1-slot partials, while still falling back to the longest valid prefix when a
/// trailing argument references an inner binder (e.g. `t_a6 @ GV0 @ GV1 @ GV2` -> `t_a6 @ GV0 @ GV1`).
pub(super) fn extract_triggers<G: Clone + Ord>(
    term: &CanonicalTerm<G>,
    prefix_types: &[CoreType],
    inner_d: usize,
    out: &mut BTreeSet<CanonicalTerm<G>>,
) {
    let k = prefix_types.len();
    let is_rigid_head = |h: &CanonicalTerm<G>, d: usize| match h {
        CanonicalTerm::Global(_) | CanonicalTerm::Intrinsic(_) => true,
        CanonicalTerm::Bound(idx) => *idx >= d.saturating_add(k),
        _ => false,
    };
    let mut seen = std::collections::HashSet::new();
    let mut stack = vec![(term, inner_d)];
    while let Some((node, d)) = stack.pop() {
        if !seen.insert((std::ptr::from_ref(node), d)) {
            continue;
        }
        if let CanonicalTerm::App(_, _) = node {
            let (head, args) = node.application_spine();
            if is_rigid_head(head, d) && !args.is_empty() {
                // Find the longest valid curried prefix of this spine (usually `node` itself;
                // peels trailing args only when they reference an inner bound variable).
                let mut cur_prefix = node;
                let mut cur_argc = args.len();
                while cur_argc > 0 {
                    let mut used = vec![false; k];
                    if collect_prefix_slots(cur_prefix, k, d, &mut used) {
                        let covers_ho = used
                            .iter()
                            .enumerate()
                            .any(|(slot, &u)| u && prefix_types[slot] != CoreType::Set);
                        if covers_ho {
                            if let Some(unshifted) = unshift_canonical(cur_prefix, d, 0) {
                                let mut arg_covers_same = false;
                                for a in &args[..cur_argc] {
                                    // Only suppress in favor of an argument that itself has a
                                    // rigid head (otherwise flex-headed `op @ (F @ q)` would lose
                                    // its only extractable trigger).
                                    if !matches!(a, CanonicalTerm::App(_, _))
                                        || !is_rigid_head(a.application_spine().0, d)
                                    {
                                        continue;
                                    }
                                    let mut sub_used = vec![false; k];
                                    if collect_prefix_slots(a, k, d, &mut sub_used)
                                        && sub_used == used
                                    {
                                        arg_covers_same = true;
                                        break;
                                    }
                                }
                                if !arg_covers_same {
                                    out.insert(unshifted);
                                }
                            }
                        }
                        break;
                    }
                    let CanonicalTerm::App(f, _) = cur_prefix else {
                        break;
                    };
                    cur_prefix = f.as_ref();
                    cur_argc -= 1;
                }
                // Descend ONLY into the spine's arguments (never intermediate curried prefixes).
                for a in args {
                    stack.push((a, d));
                }
                continue;
            }
        } else if let CanonicalTerm::Eq(CoreType::Set, l, r) = node {
            // Also extract paired `Eq(Set, lhs, rhs)` triggers for congruence axioms like
            // `(∀x∈S. F x = G x) => H @ S @ F = H @ S @ G`.
            if matches!(l.as_ref(), CanonicalTerm::App(_, _))
                && matches!(r.as_ref(), CanonicalTerm::App(_, _))
            {
                let mut used = vec![false; k];
                if collect_prefix_slots(node, k, d, &mut used) {
                    let covers_ho = used
                        .iter()
                        .enumerate()
                        .any(|(slot, &u)| u && prefix_types[slot] != CoreType::Set);
                    if covers_ho {
                        if let Some(unshifted) = unshift_canonical(node, d, 0) {
                            out.insert(unshifted);
                        }
                    }
                }
            }
        }
        let next_d = d + usize::from(crate::dag::binds(node));
        for child in crate::dag::children(node) {
            stack.push((child, next_d));
        }
    }
}
pub(super) fn try_extract_ho_axiom<G: Clone + Ord>(
    source: FactRef,
    formula: &CanonicalTerm<G>,
) -> Option<HoAxiom<G>> {
    let mut all_types = Vec::new();
    let mut cur = formula;
    while let CanonicalTerm::Forall(ty, body) = cur {
        all_types.push(ty.clone());
        cur = body.as_ref();
    }
    let last_ho = all_types.iter().rposition(|ty| *ty != CoreType::Set)?;
    let k = last_ho + 1;
    let prefix_types = all_types[..k].to_vec();

    // Peel back to the body right after the `k` prefix binders.
    let mut body_after_k = formula;
    for _ in 0..k {
        if let CanonicalTerm::Forall(_, b) = body_after_k {
            body_after_k = b.as_ref();
        }
    }
    let mut trig_set = BTreeSet::new();
    extract_triggers(body_after_k, &prefix_types, 0, &mut trig_set);

    // Collect implication-spine antecedents and conclusion (up to 12 formulas), including both
    // the full formula (`inner_s = 0`) and `Forall(Set)`-stripped rigid-headed atomic formulas
    // (`1 <= inner_s <= 4`) so multi-antecedent HO schemas (`drngcatALTV`, `vtoclgaf`, `aisust_thm`)
    // match via Miller pattern matching without ever admitting vacuous flex-headed `P @ x` matches.
    let is_flex_or_prefix = |term: &CanonicalTerm<G>, inner_s: usize| -> bool {
        let head = term.application_spine().0;
        matches!(head, CanonicalTerm::Bound(i) if *i >= inner_s && *i - inner_s < k)
    };
    let uses_any_prefix = |term: &CanonicalTerm<G>, inner_s: usize| -> bool {
        let mut found = false;
        crate::dag::scoped(term, inner_s, |node, d| {
            if let CanonicalTerm::Bound(i) = node {
                if *i >= d && *i - d < k {
                    found = true;
                    return None;
                }
            }
            Some(())
        });
        found
    };
    let is_vacuous_miller_spine = |mut t: &CanonicalTerm<G>| -> bool {
        let mut d0 = 0usize;
        while let CanonicalTerm::Forall(_, b) | CanonicalTerm::Exists(_, b) = t {
            d0 += 1;
            t = b.as_ref();
        }
        while let CanonicalTerm::Not(inner) = t {
            t = inner.as_ref();
        }
        match t {
            CanonicalTerm::Bound(i) => *i >= d0 && *i - d0 < k,
            CanonicalTerm::App(_, _) => {
                let (head, args) = t.application_spine();
                matches!(head, CanonicalTerm::Bound(h) if *h >= d0 && *h - d0 < k)
                    && args
                        .iter()
                        .all(|a| matches!(a, CanonicalTerm::Bound(bi) if *bi < d0))
            }
            _ => false,
        }
    };
    let spine_cap: usize = if k >= 12 {
        96
    } else if k >= 6 {
        64
    } else {
        16
    };
    let mut spine_formulas: Vec<(usize, CanonicalTerm<G>)> = Vec::new();
    let mut push_spine_with_cap = |f: &CanonicalTerm<G>, inner_base: usize, cap: usize| {
        if spine_formulas.len() >= cap {
            return;
        }
        if inner_base == 0 && !is_vacuous_miller_spine(f) {
            let mut used = vec![false; k];
            if collect_prefix_slots(f, k, 0, &mut used) && used.iter().any(|&u| u) {
                spine_formulas.push((0, f.clone()));
            }
        }
        let mut inner_s = inner_base;
        let mut sub = f;
        while let CanonicalTerm::Forall(CoreType::Set, b) = sub {
            if inner_s >= 12 {
                break;
            }
            inner_s += 1;
            sub = b.as_ref();
        }
        if inner_s > 0 && spine_formulas.len() < cap && uses_any_prefix(sub, inner_s) {
            let is_rigid_app = |t: &CanonicalTerm<G>| -> bool {
                if let CanonicalTerm::App(_, _) = t {
                    let head = t.application_spine().0;
                    matches!(
                        head,
                        CanonicalTerm::Global(_) | CanonicalTerm::Intrinsic(_)
                    ) || matches!(head, CanonicalTerm::Bound(i) if *i >= inner_s + k)
                } else {
                    false
                }
            };
            let rigid_ok = match sub {
                CanonicalTerm::App(_, _) => {
                    is_rigid_app(sub)
                        || detect_diagonal_flex_rigid(sub, &prefix_types, inner_s).is_some()
                }
                CanonicalTerm::Eq(_, l, r) => {
                    !is_flex_or_prefix(l, inner_s) || !is_flex_or_prefix(r, inner_s)
                }
                CanonicalTerm::Imp(a, b) => {
                    is_rigid_app(a)
                        || is_rigid_app(b)
                        || matches!(b.as_ref(), CanonicalTerm::Eq(_, l, r) if !is_flex_or_prefix(l, inner_s) || !is_flex_or_prefix(r, inner_s))
                        || matches!(b.as_ref(), CanonicalTerm::And(l, r) if is_rigid_app(l) || is_rigid_app(r))
                }
                _ => false,
            };
            if rigid_ok {
                spine_formulas.push((inner_s, sub.clone()));
            }
        }
    };
    let ant_cap = spine_cap.saturating_sub(4);
    let mut push_conj_atoms = |root: &CanonicalTerm<G>, inner_base: usize| {
        push_spine_with_cap(root, inner_base, ant_cap);
        let mut stack = vec![(root, 0usize)];
        let mut steps = 0usize;
        while let Some((node, depth)) = stack.pop() {
            if depth >= 5 || steps >= 24 {
                continue;
            }
            if let Some((_, a, b)) = extract_conj(node) {
                for child in [a, b] {
                    steps += 1;
                    if extract_conj(child).is_some() && depth + 1 < 5 {
                        stack.push((child, depth + 1));
                    } else {
                        push_spine_with_cap(child, inner_base, ant_cap);
                    }
                }
            }
        }
    };
    let mut cur_s = body_after_k;
    let mut cur_set_depth = 0usize;
    let mut spine_ants: Vec<(usize, &CanonicalTerm<G>)> = Vec::new();
    loop {
        while let CanonicalTerm::Forall(CoreType::Set, b) = cur_s {
            if cur_set_depth >= 12 {
                break;
            }
            cur_set_depth += 1;
            cur_s = b.as_ref();
        }
        if let CanonicalTerm::Imp(ant, rest) = cur_s {
            spine_ants.push((cur_set_depth, ant.as_ref()));
            push_conj_atoms(ant, cur_set_depth);
            cur_s = rest.as_ref();
        } else {
            push_spine_with_cap(cur_s, cur_set_depth, spine_cap);
            if let CanonicalTerm::Eq(CoreType::Prop, lhs, rhs) = cur_s {
                push_spine_with_cap(lhs, cur_set_depth, spine_cap);
                push_spine_with_cap(rhs, cur_set_depth, spine_cap);
            }
            break;
        }
    }

    // Detect `2..=4`-slot symmetric congruence (`∀... F ... G ... => C[F] = C[G]` or `C[F] <=> C[G]`):
    // verifies both that `C[F]` and `C[G]` swap slots `p ↔ q` AND that the exact set of peeled
    // implication antecedents `spine_ants` (matching `cur_s` at depth `<= 12`) is invariant under
    // swapping `p ↔ q` (modulo `Eq` symmetry). Stack-safe, DAG-memoized, and size/step-bounded.
    let symm_cong_pair = if (2..=4).contains(&prefix_types.len()) {
        if let CanonicalTerm::Eq(CoreType::Set | CoreType::Prop, l, r) = cur_s {
            let k = prefix_types.len();
            let bounded_ok = term_size_bounded(l, 257) <= 256
                && term_size_bounded(r, 257) <= 256
                && spine_ants.len() <= 16
                && spine_ants
                    .iter()
                    .all(|&(_, ant)| term_size_bounded(ant, 257) <= 256);
            fn swap_pair<G: Clone>(
                t: &CanonicalTerm<G>,
                d: usize,
                bi_p: usize,
                bi_q: usize,
            ) -> CanonicalTerm<G> {
                crate::dag::scoped_replace(t, d, |node, loc| {
                    if let CanonicalTerm::Bound(i) = node {
                        if *i == loc + bi_p {
                            return Ok(Some(CanonicalTerm::Bound(loc + bi_q)));
                        }
                        if *i == loc + bi_q {
                            return Ok(Some(CanonicalTerm::Bound(loc + bi_p)));
                        }
                    }
                    Ok::<_, ()>(None)
                })
                .unwrap_or_else(|| t.clone())
            }
            fn eq_mod_symm<G: Eq>(
                a: &CanonicalTerm<G>,
                b: &CanonicalTerm<G>,
                depth: usize,
                steps: &mut usize,
            ) -> bool {
                if *steps >= 256 || depth >= 32 {
                    return false;
                }
                *steps += 1;
                if a == b {
                    return true;
                }
                use CanonicalTerm::*;
                match (a, b) {
                    (Eq(t1, l1, r1), Eq(t2, l2, r2)) => {
                        t1 == t2
                            && ((eq_mod_symm(l1, l2, depth + 1, steps)
                                && eq_mod_symm(r1, r2, depth + 1, steps))
                                || (eq_mod_symm(l1, r2, depth + 1, steps)
                                    && eq_mod_symm(r1, l2, depth + 1, steps)))
                    }
                    (Forall(t1, b1), Forall(t2, b2)) | (Exists(t1, b1), Exists(t2, b2)) => {
                        t1 == t2 && eq_mod_symm(b1, b2, depth + 1, steps)
                    }
                    (Imp(a1, b1), Imp(a2, b2))
                    | (And(a1, b1), And(a2, b2))
                    | (Or(a1, b1), Or(a2, b2)) => {
                        eq_mod_symm(a1, a2, depth + 1, steps)
                            && eq_mod_symm(b1, b2, depth + 1, steps)
                    }
                    (Not(a1), Not(a2)) => eq_mod_symm(a1, a2, depth + 1, steps),
                    _ => false,
                }
            }
            let mut found = None;
            if bounded_ok {
                'pairs: for p in 0..k {
                    if prefix_types[p] == CoreType::Set {
                        continue;
                    }
                    for q in (p + 1)..k {
                        if prefix_types[q] != prefix_types[p] {
                            continue;
                        }
                        let bi_p = k - 1 - p;
                        let bi_q = k - 1 - q;
                        let l_swapped = swap_pair(l, cur_set_depth, bi_p, bi_q);
                        if l_swapped != **r || l == r {
                            continue;
                        }
                        if spine_ants.iter().all(|&(ad, ant)| {
                            let sw = swap_pair(ant, ad, bi_p, bi_q);
                            spine_ants.iter().any(|&(bd, b)| {
                                if bd != ad {
                                    return false;
                                }
                                let mut steps = 0usize;
                                eq_mod_symm(&sw, b, 0, &mut steps)
                            })
                        }) {
                            found = Some((p, q));
                            break 'pairs;
                        }
                    }
                }
            }
            found
        } else {
            None
        }
    } else {
        None
    };

    let has_quantified_antecedent = spine_ants
        .iter()
        .any(|&(_, ant)| crate::dag::any([ant], |n| matches!(n, CanonicalTerm::Forall(..))));

    Some(HoAxiom {
        source,
        prefix_types,
        triggers: trig_set.into_iter().collect(),
        spine_formulas,
        symm_cong_pair,
        has_quantified_antecedent,
    })
}

/// Also emit a 1-binder partial `HoAxiom` when a multi-HO-binder universal begins with a
/// non-`Set` binder (e.g., `∀F:T. ∀x:$i. ∀g:($i>$i>$i). ...` in recursion/induction schemas),
/// allowing partial instantiation `F := c0` to match an inductive step premise directly!
pub(super) fn try_extract_partial_ho_axiom<G: Clone + Ord>(
    source: FactRef,
    formula: &CanonicalTerm<G>,
) -> Option<HoAxiom<G>> {
    let CanonicalTerm::Forall(first_ty, body) = formula else {
        return None;
    };
    if *first_ty == CoreType::Set {
        return None;
    }
    // Check there is at least one MORE non-`Set` binder later in the outer `Forall` prefix.
    let mut cur = body.as_ref();
    let mut has_later_ho = false;
    while let CanonicalTerm::Forall(ty, b) = cur {
        if *ty != CoreType::Set {
            has_later_ho = true;
            break;
        }
        cur = b.as_ref();
    }
    if !has_later_ho {
        return None;
    }
    Some(HoAxiom {
        source,
        prefix_types: vec![first_ty.clone()],
        triggers: Vec::new(),
        spine_formulas: Vec::new(),
        symm_cong_pair: None,
        has_quantified_antecedent: false,
    })
}

/// Reuse a matched pair only in the same binding scope. Pattern slots are
/// assigned monotonically, so a previously matched pair cannot be invalidated
/// by a later assignment. Publish bindings only after the entire match.
pub(super) fn match_ho_pattern<G: Clone + Eq>(
    pattern: &CanonicalTerm<G>,
    target: &CanonicalTerm<G>,
    k: usize,
    env_d: usize,
    pat_d: usize,
    bindings: &mut [Option<CanonicalTerm<G>>],
) -> bool {
    match_metered(
        pattern,
        target,
        k,
        env_d,
        pat_d,
        bindings,
        &mut |_| Some(()),
    )
    .unwrap_or(false)
}

pub(super) fn match_metered<G: Clone + Eq>(
    pattern: &CanonicalTerm<G>,
    target: &CanonicalTerm<G>,
    k: usize,
    env_d: usize,
    pat_d: usize,
    bindings: &mut [Option<CanonicalTerm<G>>],
    visit: &mut impl FnMut(usize) -> Option<()>,
) -> Option<bool> {
    match_metered_with_inner_sets(pattern, target, k, env_d, pat_d, 0, bindings, visit)
}

/// Scoped Miller pattern matcher allowing `inner_sets` already-opened `CoreType::Set` binders
/// on `pattern` (with `target` already shifted by `+inner_sets` so free variables `< inner_sets`
/// are absent in `target`, turning `F @ b_0 ... @ b_{n-1}` vs `t` into constant/projection λs).
/// Iteratively abstract occurrences of up to 2 compound/variable argument terms `args` (checked
/// in `order`, longest/compound first) inside `right` at outer inner-binder depth `d` into fresh
/// lambda binders `Bound(r - 1 - pos)` (`r = args.len()`), shifting remaining outer variables
/// `>= d` up by `+r` and failing (`Some(None)`) if any unabstracted inner bound var `< d` remains.
/// Returns `None` on budget exhaustion, `Some(None)` on abstraction failure, `Some(Some(body))` on success.
fn abstract_subterms<G: Clone + Eq>(
    right: &CanonicalTerm<G>,
    args: &[&CanonicalTerm<G>],
    order: &[usize],
    d: usize,
    visit: &mut impl FnMut(usize) -> Option<()>,
) -> Option<Option<CanonicalTerm<G>>> {
    use CanonicalTerm::*;
    let r = args.len();
    enum Task<'a, G> {
        Visit(&'a CanonicalTerm<G>, usize),
        BuildApp,
        BuildAnd,
        BuildOr,
        BuildImp,
        BuildEq(CoreType),
        BuildNot,
        BuildLam(CoreType),
        BuildForall(CoreType),
        BuildExists(CoreType),
    }
    let mut shifted_cache: Vec<Vec<CanonicalTerm<G>>> = Vec::new();
    let mut stack = vec![Task::Visit(right, 0)];
    let mut vals: Vec<CanonicalTerm<G>> = Vec::new();
    while let Some(task) = stack.pop() {
        visit(1)?;
        match task {
            Task::Visit(node, loc) => {
                if loc > 8 {
                    return Some(None);
                }
                while shifted_cache.len() <= loc {
                    let l = shifted_cache.len();
                    let row: Vec<CanonicalTerm<G>> = if l == 0 {
                        args.iter().map(|a| (*a).clone()).collect()
                    } else {
                        args.iter()
                            .map(|a| felix_core::shift_canonical(l, 0, a))
                            .collect()
                    };
                    shifted_cache.push(row);
                }
                let shifted_args = &shifted_cache[loc];
                let mut hit_pos = None;
                for &pos in order {
                    if *node == shifted_args[pos] {
                        hit_pos = Some(pos);
                        break;
                    }
                }
                if let Some(pos) = hit_pos {
                    let Some(idx) = loc.checked_add(r - 1 - pos) else {
                        return Some(None);
                    };
                    vals.push(Bound(idx));
                    continue;
                }
                match node {
                    Bound(j) => {
                        if *j < loc {
                            vals.push(Bound(*j));
                        } else {
                            let rel = *j - loc;
                            if rel < d {
                                return Some(None);
                            }
                            let Some(idx) = loc
                                .checked_add(r)
                                .and_then(|x| x.checked_add(rel - d))
                            else {
                                return Some(None);
                            };
                            vals.push(Bound(idx));
                        }
                    }
                    App(a, b) => {
                        stack.push(Task::BuildApp);
                        stack.push(Task::Visit(b, loc));
                        stack.push(Task::Visit(a, loc));
                    }
                    And(a, b) => {
                        stack.push(Task::BuildAnd);
                        stack.push(Task::Visit(b, loc));
                        stack.push(Task::Visit(a, loc));
                    }
                    Or(a, b) => {
                        stack.push(Task::BuildOr);
                        stack.push(Task::Visit(b, loc));
                        stack.push(Task::Visit(a, loc));
                    }
                    Imp(a, b) => {
                        stack.push(Task::BuildImp);
                        stack.push(Task::Visit(b, loc));
                        stack.push(Task::Visit(a, loc));
                    }
                    Eq(ty, a, b) => {
                        stack.push(Task::BuildEq(ty.clone()));
                        stack.push(Task::Visit(b, loc));
                        stack.push(Task::Visit(a, loc));
                    }
                    Not(a) => {
                        stack.push(Task::BuildNot);
                        stack.push(Task::Visit(a, loc));
                    }
                    Lam(ty, b) => {
                        stack.push(Task::BuildLam(ty.clone()));
                        stack.push(Task::Visit(b, loc + 1));
                    }
                    Forall(ty, b) => {
                        stack.push(Task::BuildForall(ty.clone()));
                        stack.push(Task::Visit(b, loc + 1));
                    }
                    Exists(ty, b) => {
                        stack.push(Task::BuildExists(ty.clone()));
                        stack.push(Task::Visit(b, loc + 1));
                    }
                    other => vals.push(other.clone()),
                }
            }
            Task::BuildApp => {
                let b = vals.pop()?;
                let a = vals.pop()?;
                vals.push(App(Arc::new(a), Arc::new(b)));
            }
            Task::BuildAnd => {
                let b = vals.pop()?;
                let a = vals.pop()?;
                vals.push(And(Arc::new(a), Arc::new(b)));
            }
            Task::BuildOr => {
                let b = vals.pop()?;
                let a = vals.pop()?;
                vals.push(Or(Arc::new(a), Arc::new(b)));
            }
            Task::BuildImp => {
                let b = vals.pop()?;
                let a = vals.pop()?;
                vals.push(Imp(Arc::new(a), Arc::new(b)));
            }
            Task::BuildEq(ty) => {
                let b = vals.pop()?;
                let a = vals.pop()?;
                vals.push(Eq(ty, Arc::new(a), Arc::new(b)));
            }
            Task::BuildNot => {
                let a = vals.pop()?;
                vals.push(Not(Arc::new(a)));
            }
            Task::BuildLam(ty) => {
                let b = vals.pop()?;
                vals.push(Lam(ty, Arc::new(b)));
            }
            Task::BuildForall(ty) => {
                let b = vals.pop()?;
                vals.push(Forall(ty, Arc::new(b)));
            }
            Task::BuildExists(ty) => {
                let b = vals.pop()?;
                vals.push(Exists(ty, Arc::new(b)));
            }
        }
    }
    Some(vals.pop())
}

#[allow(clippy::too_many_arguments)]
pub(super) fn match_metered_with_inner_sets<G: Clone + Eq>(
    pattern: &CanonicalTerm<G>,
    target: &CanonicalTerm<G>,
    k: usize,
    env_d: usize,
    pat_d: usize,
    inner_sets: usize,
    bindings: &mut [Option<CanonicalTerm<G>>],
    visit: &mut impl FnMut(usize) -> Option<()>,
) -> Option<bool> {
    use CanonicalTerm::*;
    visit(k)?;
    if k > bindings.len() {
        return Some(false);
    }
    let mut proposed = bindings.to_vec();
    let mut seen: std::collections::HashSet<(
        *const CanonicalTerm<G>,
        *const CanonicalTerm<G>,
        usize,
        usize,
    )> = std::collections::HashSet::new();
    static SET_TY: CoreType = CoreType::Set;
    let init_tys = std::rc::Rc::new(vec![&SET_TY; inner_sets]);
    let init_d = pat_d.checked_add(inner_sets)?;
    let mut next_env_id: usize = 0;
    let mut todo: Vec<(
        &CanonicalTerm<G>,
        &CanonicalTerm<G>,
        usize,
        usize,
        std::rc::Rc<Vec<&CoreType>>,
    )> = vec![(pattern, target, init_d, 0, init_tys)];
    while let Some((left, right, d, env_id, inner_tys)) = todo.pop() {
        if !seen.insert((
            std::ptr::from_ref(left),
            std::ptr::from_ref(right),
            d,
            env_id,
        )) {
            continue;
        }
        visit(1)?;
        // Miller L_λ pattern matching: `F @ b_0 ... @ b_{n-1}` (for prefix slot `F` and distinct
        // inner-bound variables `b_i < inner_tys.len()`) matches `right` iff every free inner var
        // `< d` of `right` lies in `{b_0..b_{n-1}}`, binding `F := λy_0..y_{n-1}. remapped(right)`.
        if d > 0 && inner_tys.len() == d && matches!(left, App(_, _)) {
            let (head, args) = left.application_spine();
            if let Bound(f) = head {
                if *f >= d && *f - d < k && !args.is_empty() && args.len() <= 8 {
                    let mut b_vars: Vec<usize> = Vec::with_capacity(args.len());
                    let mut distinct_inner = true;
                    for a in &args {
                        if let Bound(bi) = a {
                            if *bi < d && !b_vars.contains(bi) {
                                b_vars.push(*bi);
                                continue;
                            }
                        }
                        distinct_inner = false;
                        break;
                    }
                    if distinct_inner {
                        let slot = k - 1 - (*f - d);
                        let n = b_vars.len();
                        let mut exhausted = false;
                        let remapped = crate::dag::scoped_replace(right, 0, |node, loc| {
                            if visit(1).is_none() {
                                exhausted = true;
                                return Err(());
                            }
                            let Bound(j) = node else {
                                return Ok(None);
                            };
                            let Some(rel) = j.checked_sub(loc) else {
                                return Ok(None);
                            };
                            let target_idx = if rel < d {
                                let pos = b_vars.iter().position(|&b| b == rel).ok_or(())?;
                                loc.checked_add(n - 1 - pos).ok_or(())?
                            } else {
                                loc.checked_add(n)
                                    .and_then(|x| x.checked_add(rel - d))
                                    .ok_or(())?
                            };
                            Ok((target_idx != *j).then_some(Bound(target_idx)))
                        });
                        if exhausted {
                            return None;
                        }
                        let Some(remapped) = remapped else {
                            return Some(false);
                        };
                        // Wrap lambdas inside-out while η-reducing `λx. f @ x` (`x ∉ fv(f)`) so
                        // arbitrary `n`-argument Miller bindings stay consistent with bare-variable
                        // and η-pattern bindings (`H @ F @ (λx y. F @ x @ y)`).
                        let mut lam_val = remapped;
                        for &bi in b_vars.iter().rev() {
                            if let App(ref f_inner, ref a_inner) = lam_val {
                                if matches!(a_inner.as_ref(), Bound(0)) {
                                    if let Some(u) = unshift_canonical(f_inner, 1, 0) {
                                        lam_val = u;
                                        continue;
                                    }
                                }
                            }
                            lam_val = Lam(inner_tys[d - 1 - bi].clone(), Arc::new(lam_val));
                        }
                        match &proposed[slot] {
                            Some(previous) if *previous != lam_val => return Some(false),
                            None => proposed[slot] = Some(lam_val),
                            _ => {}
                        }
                        continue;
                    }
                    // Generalized Subterm-Abstraction Flex-Rigid Matching (beyond Miller `L_λ`):
                    // handles compound non-variable arguments like `g @ (SUC @ n)` or
                    // `f @ n @ (SUC @ n)` (`1 <= r <= 2`) by abstracting occurrences of `t_i`
                    // (compound/longest first) into `λx_1..x_r. ...`, allowing unused slots
                    // when all inner vars `< d` of `right` are covered!
                    if args.len() <= 2 && term_size_bounded(right, 64) <= 64 {
                        let args_distinct = args.len() == 1 || args[0] != args[1];
                        let args_valid = args_distinct
                            && args.iter().all(|a| {
                                if term_size_bounded(a, 16) > 16 {
                                    return false;
                                }
                                let mut has_inner = false;
                                let mut has_prefix = false;
                                crate::dag::scoped(a, 0, |n, ld| {
                                    if let Bound(j) = n {
                                        if let Some(rel) = j.checked_sub(ld) {
                                            if rel < d {
                                                has_inner = true;
                                            } else if rel < d + k {
                                                has_prefix = true;
                                                return None;
                                            }
                                        }
                                    }
                                    Some(())
                                });
                                has_inner && !has_prefix
                            });
                        if args_valid {
                            // Remap ambient `Bound` vars in `args` from pattern scope
                            // `[inner_0..d-1, prefix_0..k-1, ambient...]` into `right`'s scope
                            // `[inner_0..d-1, env_0..env_d-1, ambient...]` whenever `k != env_d`!
                            let remapped_owned: Vec<CanonicalTerm<G>> = if k == env_d {
                                Vec::new()
                            } else {
                                let mut out = Vec::with_capacity(args.len());
                                let mut ok = true;
                                for &a in &args {
                                    let Some(ra) = crate::dag::scoped_replace(a, 0, |n, ld| {
                                        if let Bound(j) = n {
                                            if let Some(rel) = j.checked_sub(ld) {
                                                if rel >= d + k {
                                                    let mapped = ld
                                                        .checked_add(d)
                                                        .and_then(|x| x.checked_add(env_d))
                                                        .and_then(|x| x.checked_add(rel - d - k))
                                                        .ok_or(())?;
                                                    return Ok(Some(Bound(mapped)));
                                                }
                                            }
                                        }
                                        Ok(None)
                                    }) else {
                                        ok = false;
                                        break;
                                    };
                                    out.push(ra);
                                }
                                if !ok {
                                    return Some(false);
                                }
                                out
                            };
                            let target_args: Vec<&CanonicalTerm<G>> = if k == env_d {
                                args.clone()
                            } else {
                                remapped_owned.iter().collect()
                            };
                            let mut order: Vec<usize> = (0..target_args.len()).collect();
                            order.sort_by_key(|&i| {
                                std::cmp::Reverse(term_size_bounded(target_args[i], 16))
                            });
                            let Some(abs_opt) =
                                abstract_subterms(right, &target_args, &order, d, visit)
                            else {
                                return None;
                            };
                            let Some(abs_body) = abs_opt else {
                                return Some(false);
                            };
                            let slot = k - 1 - (*f - d);
                            let mut lam_val = abs_body;
                            for a in args.iter().rev() {
                                let arg_ty = match a {
                                    Bound(bi) if *bi < d => inner_tys[d - 1 - *bi].clone(),
                                    _ => CoreType::Set,
                                };
                                if let App(ref f_inner, ref a_inner) = lam_val {
                                    if matches!(a_inner.as_ref(), Bound(0)) {
                                        if let Some(u) = unshift_canonical(f_inner, 1, 0) {
                                            lam_val = u;
                                            continue;
                                        }
                                    }
                                }
                                lam_val = Lam(arg_ty, Arc::new(lam_val));
                            }
                            match &proposed[slot] {
                                Some(previous) if *previous != lam_val => return Some(false),
                                None => proposed[slot] = Some(lam_val),
                                _ => {}
                            }
                            continue;
                        }
                    }
                }
            }
        }
        match (left, right) {
            (Bound(i), _) if *i >= d => {
                let rel = *i - d;
                if rel < k {
                    let slot = k - 1 - rel;
                    let Some(value) = unshift_canonical(right, d, 0) else {
                        return Some(false);
                    };
                    match &proposed[slot] {
                        Some(previous) if *previous != value => return Some(false),
                        None => proposed[slot] = Some(value),
                        _ => {}
                    }
                } else if !matches!(right,Bound(j) if j.checked_sub(d).and_then(|x|x.checked_sub(env_d))==Some(rel-k))
                {
                    return Some(false);
                }
            }
            (App(a, b), App(c, e))
            | (And(a, b), And(c, e))
            | (Or(a, b), Or(c, e))
            | (Imp(a, b), Imp(c, e)) => {
                todo.push((
                    b.as_ref(),
                    e.as_ref(),
                    d,
                    env_id,
                    std::rc::Rc::clone(&inner_tys),
                ));
                todo.push((a.as_ref(), c.as_ref(), d, env_id, inner_tys));
            }
            (Eq(ty, a, b), Eq(ty2, c, e)) if ty == ty2 => {
                todo.push((
                    b.as_ref(),
                    e.as_ref(),
                    d,
                    env_id,
                    std::rc::Rc::clone(&inner_tys),
                ));
                todo.push((a.as_ref(), c.as_ref(), d, env_id, inner_tys));
            }
            (Not(a), Not(b)) => todo.push((a, b, d, env_id, inner_tys)),
            (Lam(ta, a), Lam(tb, b))
            | (Exists(ta, a), Exists(tb, b))
            | (Forall(ta, a), Forall(tb, b))
                if ta == tb =>
            {
                let mut next_tys = (*inner_tys).clone();
                next_tys.push(ta);
                next_env_id = next_env_id.checked_add(1)?;
                todo.push((
                    a,
                    b,
                    d.checked_add(1)?,
                    next_env_id,
                    std::rc::Rc::new(next_tys),
                ));
            }
            // η-expanded pattern `λx. F @ x` matching a non-`Lam` target `right` directly as `F := right`.
            (Lam(_, body), _) if !matches!(right, Lam(_, _)) => {
                if let App(f_term, arg) = body.as_ref() {
                    if let (Bound(fi), Bound(0)) = (f_term.as_ref(), arg.as_ref()) {
                        let d1 = d.checked_add(1)?;
                        if *fi >= d1 && *fi - d1 < k {
                            let slot = k - 1 - (*fi - d1);
                            let Some(value) = unshift_canonical(right, d, 0) else {
                                return Some(false);
                            };
                            match &proposed[slot] {
                                Some(previous) if *previous != value => return Some(false),
                                None => proposed[slot] = Some(value),
                                _ => {}
                            }
                            continue;
                        }
                    }
                }
                return Some(false);
            }
            _ if left != right => return Some(false),
            _ => {}
        }
    }
    bindings.clone_from_slice(&proposed);
    Some(true)
}

pub(super) fn collect_used_env_vars<G>(
    term: &CanonicalTerm<G>,
    env_d: usize,
    inner_d: usize,
    used: &mut [bool],
) {
    crate::dag::scoped(term, inner_d, |t, d| {
        if let CanonicalTerm::Bound(i) = t {
            if *i >= d && *i - d < env_d {
                used[env_d - 1 - (*i - d)] = true;
            }
        }
        Some(())
    });
}

/// Remove unused surrounding set binders. Inner and ambient binders are
/// distinct from the remapped slots; never capture an omitted variable.
pub(super) fn compact_env_vars<G: Clone>(
    term: &CanonicalTerm<G>,
    env_d: usize,
    new_d: usize,
    inner_d: usize,
    remap: &[Option<usize>],
) -> Option<CanonicalTerm<G>> {
    crate::dag::scoped_replace(term, inner_d, |t, d| {
        let CanonicalTerm::Bound(i) = t else {
            return Ok(None);
        };
        let Some(rel) = i.checked_sub(d) else {
            return Ok(None);
        };
        let target = if rel < env_d {
            let slot = remap.get(env_d - 1 - rel).copied().flatten().ok_or(())?;
            new_d
                .checked_sub(slot)
                .and_then(|n| n.checked_sub(1))
                .ok_or(())?
        } else {
            (rel - env_d).checked_add(new_d).ok_or(())?
        };
        let index = d.checked_add(target).ok_or(())?;
        Ok((index != *i).then_some(CanonicalTerm::Bound(index)))
    })
}
/// Check an indexed occurrence with the full scoped matcher, then
/// compact the surviving outer Set variables in the resulting bindings.
pub(super) fn match_trigger<G: Clone + Ord>(
    term: &CanonicalTerm<G>,
    axiom: &HoAxiom<G>,
    trigger: &CanonicalTerm<G>,
    env_d: usize,
    out: &mut BTreeSet<(usize, Vec<Option<CanonicalTerm<G>>>)>,
    visit: &mut impl FnMut(usize) -> Option<()>,
) -> Option<()> {
    let k = axiom.prefix_types.len();
    visit(k)?;
    let mut bindings = vec![None; k];
    if match_metered(trigger, term, k, env_d, 0, &mut bindings, visit)? {
        // Compact `env_d` down to only those outer `Set` binders actually referenced in `bindings`.
        let mut used_env = vec![false; env_d];
        for b in bindings.iter().flatten() {
            collect_used_env_vars(b, env_d, 0, &mut used_env);
        }
        let mut remap = vec![None; env_d];
        let mut new_d = 0usize;
        for (slot, &u) in used_env.iter().enumerate() {
            if u {
                remap[slot] = Some(new_d);
                new_d += 1;
            }
        }
        let mut compacted = Vec::with_capacity(k);
        let mut ok = true;
        for b in bindings {
            match b {
                Some(t) => {
                    if let Some(ct) = compact_env_vars(&t, env_d, new_d, 0, &remap) {
                        compacted.push(Some(ct));
                    } else {
                        ok = false;
                        break;
                    }
                }
                None => compacted.push(None),
            }
        }
        if ok {
            out.insert((new_d, compacted));
        }
    }
    Some(())
}

/// Detect diagonal flex-rigid binary predicate patterns `F @ Y @ Y` where `F` is a
/// `Set -> Set -> Prop` prefix slot and `Y` is either:
/// - a distinct `Set` prefix slot (`inner_s == 0` -> returns `Some((f_slot, Some(y_slot)))`), OR
/// - an inner `Set` binder `< inner_s` (`inner_s >= 1`, e.g. Metamath `asb5_thm`:
///   `∀Xph:($i>$i>$o). ∀Xy1:$i. Xph @ Xy1 @ Xy1 <=> ...` -> returns `Some((f_slot, None))`).
pub(super) fn detect_diagonal_flex_rigid<G>(
    pat: &CanonicalTerm<G>,
    prefix_types: &[CoreType],
    inner_s: usize,
) -> Option<(usize, Option<usize>)> {
    let k = prefix_types.len();
    let (head, args) = pat.application_spine();
    if args.len() != 2 {
        return None;
    }
    let CanonicalTerm::Bound(fi) = head else {
        return None;
    };
    if *fi < inner_s || *fi - inner_s >= k {
        return None;
    }
    let f_slot = k - 1 - (*fi - inner_s);
    let (CanonicalTerm::Bound(a0), CanonicalTerm::Bound(a1)) = (args[0], args[1]) else {
        return None;
    };
    if a0 != a1 {
        return None;
    }
    let set_set_prop = CoreType::Arrow(
        Arc::new(CoreType::Set),
        Arc::new(CoreType::Arrow(
            Arc::new(CoreType::Set),
            Arc::new(CoreType::Prop),
        )),
    );
    if prefix_types[f_slot] != set_set_prop {
        return None;
    }
    if *a0 < inner_s {
        Some((f_slot, None))
    } else if *a0 - inner_s < k {
        let y_slot = k - 1 - (*a0 - inner_s);
        (y_slot != f_slot && prefix_types[y_slot] == CoreType::Set)
            .then_some((f_slot, Some(y_slot)))
    } else {
        None
    }
}

/// Synthesize Huet diagonal flex-rigid bindings for `F @ Y @ Y =? target` (where `target`
/// lives under `env_d` outer `Set` binders): for every atomic `Set` subterm `c` occurring
/// at least twice in `target`, abstract the first two occurrences of `c` into `λu:Set. λv:Set.`
/// (producing `F := λu v. target[c#1 := u, c#2 := v]`, and `Y := c` when `y_slot` is `Some`),
/// then compact unused `env_d` binders just like `match_trigger`.
#[allow(clippy::too_many_arguments)]
pub(super) fn match_diagonal_flex_rigid<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    target: &CanonicalTerm<G>,
    k: usize,
    f_slot: usize,
    y_slot: Option<usize>,
    env_d: usize,
    out: &mut BTreeSet<(usize, Vec<Option<CanonicalTerm<G>>>)>,
    visit: &mut impl FnMut(usize) -> Option<()>,
) -> Option<()> {
    use CanonicalTerm as T;
    if env_d > 3 || term_size_bounded(target, 64) > 64 {
        return Some(());
    }
    // Count atomic `Set` terms occurring at binder depth 0 inside `target`.
    let mut counts: BTreeMap<T<G>, usize> = BTreeMap::new();
    let mut stack = vec![(target, 0usize)];
    let mut budget_ok = true;
    while let Some((node, d)) = stack.pop() {
        if visit(1).is_none() {
            budget_ok = false;
            break;
        }
        if d == 0
            && matches!(node, T::Bound(_) | T::Global(_) | T::Intrinsic(_))
        {
            let is_set = match node {
                T::Bound(i) => {
                    if *i < env_d {
                        true
                    } else {
                        ctx.types().get(*i - env_d) == Some(&CoreType::Set)
                    }
                }
                T::Global(g) => ctx.global_typing().lookup(g) == Some(CoreType::Set),
                T::Intrinsic(CoreIntrinsicTag::Empty) => true,
                _ => false,
            };
            if is_set {
                *counts.entry(node.clone()).or_insert(0) += 1;
            }
            continue;
        }
        if crate::dag::binds(node) {
            continue;
        }
        for ch in crate::dag::children(node).rev() {
            stack.push((ch, d));
        }
    }
    if !budget_ok {
        return None;
    }

    // Metered, bounded left-to-right replacement of the first two occurrences of `needle` at
    // depth 0 by `Bound(1)` and `Bound(0)` while shifting all other free vars by `+2`.
    // Safe against deep nesting because `term_size_bounded(target, 64) <= 64` and every step
    // debits `visit(1)?` (explicit post-order frame stack -> zero stack recursion).
    fn replace_two_occs<G: Clone + Eq>(
        root: &T<G>,
        needle: &T<G>,
        visit: &mut impl FnMut(usize) -> Option<()>,
    ) -> Option<(T<G>, usize)> {
        enum Op<'a, G> {
            Visit(&'a T<G>, usize),
            BuildApp,
            BuildNot,
            BuildAnd,
            BuildOr,
            BuildImp,
            BuildEq(CoreType),
            BuildLam(CoreType),
            BuildForall(CoreType),
            BuildExists(CoreType),
        }
        let mut ops = vec![Op::Visit(root, 0)];
        let mut vals: Vec<T<G>> = Vec::new();
        let mut seen_count = 0usize;
        while let Some(op) = ops.pop() {
            match op {
                Op::Visit(node, d) => {
                    visit(1)?;
                    if d == 0 && node == needle {
                        let idx = seen_count;
                        seen_count += 1;
                        if idx == 0 {
                            vals.push(T::Bound(1));
                            continue;
                        } else if idx == 1 {
                            vals.push(T::Bound(0));
                            continue;
                        }
                    }
                    match node {
                        T::Bound(i) => {
                            vals.push(if *i >= d { T::Bound(*i + 2) } else { T::Bound(*i) });
                        }
                        T::Global(_)
                        | T::Intrinsic(_)
                        | T::LogicalSelect(_)
                        | T::OpaqueInteger(_)
                        | T::Truth
                        | T::Falsum => vals.push(node.clone()),
                        T::App(a, b) => {
                            ops.push(Op::BuildApp);
                            ops.push(Op::Visit(b, d));
                            ops.push(Op::Visit(a, d));
                        }
                        T::Not(a) => {
                            ops.push(Op::BuildNot);
                            ops.push(Op::Visit(a, d));
                        }
                        T::And(a, b) => {
                            ops.push(Op::BuildAnd);
                            ops.push(Op::Visit(b, d));
                            ops.push(Op::Visit(a, d));
                        }
                        T::Or(a, b) => {
                            ops.push(Op::BuildOr);
                            ops.push(Op::Visit(b, d));
                            ops.push(Op::Visit(a, d));
                        }
                        T::Imp(a, b) => {
                            ops.push(Op::BuildImp);
                            ops.push(Op::Visit(b, d));
                            ops.push(Op::Visit(a, d));
                        }
                        T::Eq(ty, a, b) => {
                            ops.push(Op::BuildEq(ty.clone()));
                            ops.push(Op::Visit(b, d));
                            ops.push(Op::Visit(a, d));
                        }
                        T::Lam(ty, b) => {
                            ops.push(Op::BuildLam(ty.clone()));
                            ops.push(Op::Visit(b, d + 1));
                        }
                        T::Forall(ty, b) => {
                            ops.push(Op::BuildForall(ty.clone()));
                            ops.push(Op::Visit(b, d + 1));
                        }
                        T::Exists(ty, b) => {
                            ops.push(Op::BuildExists(ty.clone()));
                            ops.push(Op::Visit(b, d + 1));
                        }
                    }
                }
                Op::BuildApp => {
                    let b = vals.pop()?;
                    let a = vals.pop()?;
                    vals.push(T::App(Arc::new(a), Arc::new(b)));
                }
                Op::BuildNot => {
                    let a = vals.pop()?;
                    vals.push(T::Not(Arc::new(a)));
                }
                Op::BuildAnd => {
                    let b = vals.pop()?;
                    let a = vals.pop()?;
                    vals.push(T::And(Arc::new(a), Arc::new(b)));
                }
                Op::BuildOr => {
                    let b = vals.pop()?;
                    let a = vals.pop()?;
                    vals.push(T::Or(Arc::new(a), Arc::new(b)));
                }
                Op::BuildImp => {
                    let b = vals.pop()?;
                    let a = vals.pop()?;
                    vals.push(T::Imp(Arc::new(a), Arc::new(b)));
                }
                Op::BuildEq(ty) => {
                    let b = vals.pop()?;
                    let a = vals.pop()?;
                    vals.push(T::Eq(ty, Arc::new(a), Arc::new(b)));
                }
                Op::BuildLam(ty) => {
                    let b = vals.pop()?;
                    vals.push(T::Lam(ty, Arc::new(b)));
                }
                Op::BuildForall(ty) => {
                    let b = vals.pop()?;
                    vals.push(T::Forall(ty, Arc::new(b)));
                }
                Op::BuildExists(ty) => {
                    let b = vals.pop()?;
                    vals.push(T::Exists(ty, Arc::new(b)));
                }
            }
        }
        Some((vals.pop()?, seen_count))
    }

    let mut emitted = 0usize;
    for (c, cnt) in counts {
        if cnt < 2 || emitted >= 4 {
            continue;
        }
        visit(k.max(2))?;
        let (body, occ_idx) = replace_two_occs(target, &c, visit)?;
        if occ_idx < 2 {
            continue;
        }
        let lam = T::Lam(
            CoreType::Set,
            Arc::new(T::Lam(CoreType::Set, Arc::new(body))),
        );
        let mut bindings = vec![None; k];
        bindings[f_slot] = Some(lam);
        if let Some(ys) = y_slot {
            bindings[ys] = Some(c);
        }

        // Compact `env_d` down to only those outer `Set` binders actually referenced in `bindings`.
        let mut used_env = vec![false; env_d];
        for b in bindings.iter().flatten() {
            collect_used_env_vars(b, env_d, 0, &mut used_env);
        }
        let mut remap = vec![None; env_d];
        let mut new_d = 0usize;
        for (slot, &u) in used_env.iter().enumerate() {
            if u {
                remap[slot] = Some(new_d);
                new_d += 1;
            }
        }
        let mut compacted = Vec::with_capacity(k);
        let mut ok = true;
        for b in bindings {
            match b {
                Some(t) => {
                    if let Some(ct) = compact_env_vars(&t, env_d, new_d, 0, &remap) {
                        compacted.push(Some(ct));
                    } else {
                        ok = false;
                        break;
                    }
                }
                None => compacted.push(None),
            }
        }
        if ok {
            out.insert((new_d, compacted));
            emitted += 1;
        }
    }
    Some(())
}
