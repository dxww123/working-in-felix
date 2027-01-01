//! Direct proof evidence and dependency checks for definition-sensitive goals.
use super::*;

/// Genuine kernel unfold-refold along a root observation of `goal` (or a top-level `And` conjunct),
/// mirroring Haskell `Driver.hs:5726-5735` for `Foo(x) ⊢ Foo(x) by definition` while still
/// rejecting `∅ = ∅`, unrelated `Let z = ∅`, opaque signatures, and unused defined hypotheses.
pub(super) fn try_attach_root_definition_evidence(
    st: &mut DriverState<'_>,
    ctx: &ProofContext<GlobalId>,
    goal: &ScopedCheckedCore<GlobalId>,
    base_proof: &BuiltProof<GlobalId>,
) -> Result<Option<BuiltProof<GlobalId>>, ObviousError> {
    // Iterative DFS through BOTH left and right branches of top-level `And` conjunction trees.
    enum Step {
        Inspect(ScopedCheckedCore<GlobalId>, BuiltProof<GlobalId>),
        PushWrap(bool, BuiltProof<GlobalId>),
        PopWrap,
    }
    let mut stack = vec![Step::Inspect(goal.clone(), base_proof.clone())];
    let mut wrappers: Vec<(bool, BuiltProof<GlobalId>)> = Vec::new();
    let mut seen: HashSet<usize> = HashSet::new();
    while let Some(step) = stack.pop() {
        match step {
            Step::PushWrap(is_left, sibling) => wrappers.push((is_left, sibling)),
            Step::PopWrap => {
                let _ = wrappers.pop();
            }
            Step::Inspect(cur_g, cur_p) => {
                st.charge_focused()?;
                let ptr = cur_g.term() as *const CanonicalTerm<GlobalId> as usize;
                // Deduplicate shared `Arc` subtrees (`And(g, g)`) when the exact `Arc` pointer
                // or inner `And` child pointer was already inspected with no canonical view
                // (`R14-G3-F6`). Note `ScopedCheckedCore::term()` holds `CanonicalTerm` by value,
                // so for `And(l, r)` we also key on child `Arc::as_ptr` below!
                let _ = ptr;
                let obs_list = observe_proposition_roots(cur_g.term());
                for obs in &obs_list {
                    let saved = st.auto_len();
                    let mut w = st.focused_work;
                    let specs_res = st.specialize_for_observation(ctx, obs, &mut w);
                    st.commit_focused(w);
                    let specs = specs_res?;
                    for (kind, eq_pf) in specs {
                        let rebuilt = match obs {
                            RootObservation::Predicate { negated, .. }
                            | RootObservation::Membership { negated, .. }
                            | RootObservation::PredicateArgument { negated, .. } => {
                                if let Some(prop_eq) =
                                    lift_observation_prop_eq(ctx, obs, kind, eq_pf)
                                {
                                    if let Some(sym_eq) = st.try_eq_sym(ctx, prop_eq.clone())? {
                                        if let Some(unfolded) = transport_prop_proof(
                                            ctx,
                                            prop_eq,
                                            cur_p.clone(),
                                            *negated,
                                            &mut st.pool,
                                            &mut st.stats.conversion_work_consumed,
                                        )? {
                                            transport_prop_proof(
                                                ctx,
                                                sym_eq,
                                                unfolded,
                                                *negated,
                                                &mut st.pool,
                                                &mut st.stats.conversion_work_consumed,
                                            )?
                                        } else {
                                            None
                                        }
                                    } else {
                                        None
                                    }
                                } else {
                                    None
                                }
                            }
                            RootObservation::EqualityLeft { negated: false, .. } => {
                                if let Some(sym) = st.try_eq_sym(ctx, eq_pf.clone())? {
                                    if let Some(mid) = st.try_eq_trans(ctx, sym, cur_p.clone())? {
                                        st.try_eq_trans(ctx, eq_pf, mid)?
                                    } else {
                                        None
                                    }
                                } else {
                                    None
                                }
                            }
                            RootObservation::EqualityRight { negated: false, .. } => {
                                if let Some(mid) =
                                    st.try_eq_trans(ctx, cur_p.clone(), eq_pf.clone())?
                                {
                                    if let Some(sym) = st.try_eq_sym(ctx, eq_pf)? {
                                        st.try_eq_trans(ctx, mid, sym)?
                                    } else {
                                        None
                                    }
                                } else {
                                    None
                                }
                            }
                            _ => None,
                        };
                        if let Some(mut witness) = rebuilt {
                            if witness.statement() == &cur_g {
                                for (is_left, sibling) in wrappers.iter().rev() {
                                    witness = if *is_left {
                                        conjunction_introduction_proof(witness, sibling.clone())
                                            .ok()
                                            .ok_or(ObviousError::IntegrityFailure)?
                                    } else {
                                        conjunction_introduction_proof(sibling.clone(), witness)
                                            .ok()
                                            .ok_or(ObviousError::IntegrityFailure)?
                                    };
                                }
                                return Ok(Some(witness));
                            }
                        }
                    }
                    st.truncate_auto(saved);
                }
                if let Some((gl, gr)) = split_scoped_conjunction(&cur_g) {
                    if let CanonicalTerm::And(ref la, ref ra) = cur_g.term() {
                        let lp = std::sync::Arc::as_ptr(la) as usize;
                        let rp = std::sync::Arc::as_ptr(ra) as usize;
                        let visit_l = seen.insert(lp);
                        let visit_r = seen.insert(rp);
                        if visit_l || visit_r {
                            if let (Ok(pl), Ok(pr)) = (
                                conjunction_left_proof(cur_p.clone()),
                                conjunction_right_proof(cur_p),
                            ) {
                                // LIFO: inspect left branch first, then right branch if left has no canonical view.
                                if visit_r {
                                    stack.push(Step::PopWrap);
                                    stack.push(Step::Inspect(gr, pr.clone()));
                                    stack.push(Step::PushWrap(false, pl.clone()));
                                }
                                if visit_l {
                                    stack.push(Step::PopWrap);
                                    stack.push(Step::Inspect(gl, pl));
                                    stack.push(Step::PushWrap(true, pr));
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    Ok(None)
}

/// O(1)/O(|hyps|) direct hit: `⊤`, `t = t`, exact or shallow-conjunct match in hypotheses or
/// cited imports, `⊥` explosion, or beta-eta conversion hit.
pub(super) fn try_direct_hit(
    st: &mut DriverState<'_>,
    ctx: &ProofContext<GlobalId>,
    goal: &ScopedCheckedCore<GlobalId>,
    require_canon: bool,
) -> Result<Option<BuiltProof<GlobalId>>, ObviousError> {
    st.charge_focused()?;
    if !require_canon {
        if *goal.term() == CanonicalTerm::Truth {
            if let Ok(p) = truth_introduction_proof(ctx) {
                return Ok(Some(p));
            }
        }
        if let Some((_, lhs, rhs)) = split_scoped_equality(goal) {
            if lhs == rhs {
                if let Ok(p) = equality_reflexivity_proof(lhs.clone()) {
                    return Ok(Some(p));
                }
            }
            if let Ok(refl) = equality_reflexivity_proof(lhs) {
                if let Some(conv) = try_convert_proof(
                    ctx,
                    &mut st.pool,
                    &mut st.stats.conversion_work_consumed,
                    refl,
                    goal,
                )? {
                    return Ok(Some(conv));
                }
            }
        }
    }
    // Check hypotheses & iterative conjunction projections.
    for h_ix in 0..ctx.hypotheses().len() {
        let Ok(hp) = hypothesis_proof(ctx, HypothesisIx(h_ix)) else {
            continue;
        };
        if let Some(found) = find_conjunct_iter(hp.clone(), goal.term()) {
            if st.proof_satisfies_requirement(ctx, &found, require_canon) {
                return Ok(Some(found));
            }
            st.saw_non_canonical_proof = true;
        }
        if !require_canon && *hp.statement().term() == CanonicalTerm::Falsum {
            if let Ok(p) = falsum_elimination_proof(hp, goal.clone()) {
                return Ok(Some(p));
            }
        }
    }
    // Check cited imports directly (and shallow conjunct projections).
    for (imp_ix, fact) in st.cited_imports {
        let ip = imported_proof(ctx, *imp_ix, fact);
        if let Some(found) = find_conjunct_iter(ip, goal.term()) {
            if st.proof_satisfies_requirement(ctx, &found, require_canon) {
                return Ok(Some(found));
            }
            st.saw_non_canonical_proof = true;
        }
    }
    // Check lambda beta-eta conversion only when lambdas exist.
    let goal_lam = crate::notion::contains_lambda(goal.term());
    for h_ix in 0..ctx.hypotheses().len() {
        let h_term = ctx.hypotheses()[h_ix].term();
        if !goal_lam && !crate::notion::contains_lambda(h_term) {
            continue;
        }
        if let Ok(hp) = hypothesis_proof(ctx, HypothesisIx(h_ix)) {
            if let Some(conv) = try_convert_proof(
                ctx,
                &mut st.pool,
                &mut st.stats.conversion_work_consumed,
                hp,
                goal,
            )? {
                if st.proof_satisfies_requirement(ctx, &conv, require_canon) {
                    return Ok(Some(conv));
                }
                st.saw_non_canonical_proof = true;
            }
        }
    }
    for (imp_ix, fact) in st.cited_imports {
        if !goal_lam && !crate::notion::contains_lambda(fact.term()) {
            continue;
        }
        let ip = imported_proof(ctx, *imp_ix, fact);
        if let Some(conv) = try_convert_proof(
            ctx,
            &mut st.pool,
            &mut st.stats.conversion_work_consumed,
            ip,
            goal,
        )? {
            if st.proof_satisfies_requirement(ctx, &conv, require_canon) {
                return Ok(Some(conv));
            }
            st.saw_non_canonical_proof = true;
        }
    }
    Ok(None)
}

pub(super) fn find_conjunct_iter(
    root: BuiltProof<GlobalId>,
    target: &CanonicalTerm<GlobalId>,
) -> Option<BuiltProof<GlobalId>> {
    if root.statement().term() == target {
        return Some(root);
    }
    if !matches!(root.statement().term(), CanonicalTerm::And(_, _)) {
        return None;
    }
    // Pin the root statement for the duration of the walk so every child `Arc::as_ptr`
    // remains alive and unique (no stack-address aliasing or heap ABA).
    let _root_pin = root.statement().clone();
    let mut stack: Vec<(BuiltProof<GlobalId>, Option<usize>)> = vec![(root, None)];
    let mut seen: Option<HashSet<usize>> = None;
    let mut steps = 0usize;
    while let Some((cur, arc_ptr)) = stack.pop() {
        if steps >= 512 {
            break;
        }
        steps += 1;
        if let Some(ptr) = arc_ptr {
            if steps > 16 && !seen.get_or_insert_with(HashSet::new).insert(ptr) {
                continue;
            }
        }
        if cur.statement().term() == target {
            return Some(cur);
        }
        if let CanonicalTerm::And(la, ra) = cur.statement().term() {
            let lp = std::sync::Arc::as_ptr(la) as usize;
            let rp = std::sync::Arc::as_ptr(ra) as usize;
            if let Ok(r) = conjunction_right_proof(cur.clone()) {
                stack.push((r, Some(rp)));
            }
            if let Ok(l) = conjunction_left_proof(cur) {
                stack.push((l, Some(lp)));
            }
        }
    }
    None
}

pub(super) fn term_contains_subterm(
    root: &CanonicalTerm<GlobalId>,
    needle: &CanonicalTerm<GlobalId>,
) -> bool {
    let mut stack = vec![(root, 0usize)];
    let mut seen: Option<HashSet<(usize, usize)>> = None;
    let mut steps = 0usize;
    while let Some((cur, depth)) = stack.pop() {
        steps += 1;
        if steps > 32
            && !seen
                .get_or_insert_with(HashSet::new)
                .insert((cur as *const CanonicalTerm<GlobalId> as usize, depth))
        {
            continue;
        }
        if depth == 0 && cur == needle {
            return true;
        }
        match cur {
            CanonicalTerm::Not(p) => stack.push((p.as_ref(), depth)),
            CanonicalTerm::App(l, r)
            | CanonicalTerm::And(l, r)
            | CanonicalTerm::Or(l, r)
            | CanonicalTerm::Imp(l, r)
            | CanonicalTerm::Eq(_, l, r) => {
                stack.push((r.as_ref(), depth));
                stack.push((l.as_ref(), depth));
            }
            CanonicalTerm::Lam(_, b)
            | CanonicalTerm::Forall(_, b)
            | CanonicalTerm::Exists(_, b) => {
                stack.push((b.as_ref(), depth + 1));
            }
            _ => {}
        }
    }
    false
}

pub(super) fn proof_reuses_eq_leaf_terms(
    ctx: &ProofContext<GlobalId>,
    cited_imports: &[(ImportIx, FrozenCheckedCore<GlobalId>)],
    lhs: &CanonicalTerm<GlobalId>,
    rhs: &CanonicalTerm<GlobalId>,
    sub_pf: &BuiltProof<GlobalId>,
) -> bool {
    if lhs == rhs {
        return false;
    }
    let has_eq = |t: &CanonicalTerm<GlobalId>| -> bool {
        split_hyp_leaves_shallow(t, 32).into_iter().any(|leaf| {
            matches!(
                leaf,
                CanonicalTerm::Eq(_, a, b)
                    if (a.as_ref() == lhs && b.as_ref() == rhs)
                        || (a.as_ref() == rhs && b.as_ref() == lhs)
            )
        })
    };
    let (used_imps, used_hyps) = sub_pf.derivation().used_imports_and_external_hypotheses();
    let hyps = ctx.hypotheses();
    for h_ix in used_hyps {
        if let Some(h) = hyps.get(h_ix.0) {
            if has_eq(h.term()) {
                return true;
            }
        }
    }
    for i_ix in used_imps {
        if let Some((_, fact)) = cited_imports.iter().find(|(ix, _)| *ix == i_ix) {
            if has_eq(fact.term()) {
                return true;
            }
        }
    }
    false
}

pub(super) fn proof_reuses_eq_leaf(
    ctx: &ProofContext<GlobalId>,
    cited_imports: &[(ImportIx, FrozenCheckedCore<GlobalId>)],
    eq_pf: &BuiltProof<GlobalId>,
    sub_pf: &BuiltProof<GlobalId>,
) -> bool {
    let CanonicalTerm::Eq(_, l, r) = eq_pf.statement().term() else {
        return false;
    };
    proof_reuses_eq_leaf_terms(ctx, cited_imports, l.as_ref(), r.as_ref(), sub_pf)
}

pub(super) fn proof_uses_non_canon_goal_leaf(
    st: &DriverState<'_>,
    ctx: &ProofContext<GlobalId>,
    sub_pf: &BuiltProof<GlobalId>,
    goal_term: &CanonicalTerm<GlobalId>,
) -> bool {
    let (_, used_hyps) = sub_pf.derivation().used_imports_and_external_hypotheses();
    let hyps = ctx.hypotheses();
    for h_ix in used_hyps {
        let Some(h) = hyps.get(h_ix.0) else {
            continue;
        };
        if let Ok(hp) = hypothesis_proof(ctx, h_ix) {
            if st.proof_satisfies_requirement(ctx, &hp, true) {
                continue;
            }
        }
        if split_hyp_leaves_shallow(h.term(), 32)
            .into_iter()
            .any(|leaf| leaf == goal_term)
        {
            return true;
        }
    }
    false
}

pub(super) fn term_has_ground_eq_for(
    root: &CanonicalTerm<GlobalId>,
    arg: &CanonicalTerm<GlobalId>,
) -> bool {
    split_hyp_leaves_shallow(root, 64).into_iter().any(|leaf| {
        matches!(
            leaf,
            CanonicalTerm::Eq(_, l, r) if (l.as_ref() == arg) != (r.as_ref() == arg)
        )
    })
}

pub(super) fn has_local_ground_eq_for(
    ctx: &ProofContext<GlobalId>,
    arg: &CanonicalTerm<GlobalId>,
) -> bool {
    ctx.hypotheses()
        .iter()
        .any(|h| term_has_ground_eq_for(h.term(), arg))
}

/// Iterative zero-recursion direct hit allowing top-level `And` splitting (capped at 16 leaves),
/// used by `try_backward_chain` Pass 1 so conjunctive premises (`P ∧ Q`) whose leaves are already
/// hypotheses hit immediately without speculative recursion.
pub(super) fn try_direct_hit_conj(
    st: &mut DriverState<'_>,
    ctx: &ProofContext<GlobalId>,
    target: &ScopedCheckedCore<GlobalId>,
) -> Result<Option<BuiltProof<GlobalId>>, ObviousError> {
    if let Some(p) = try_direct_hit(st, ctx, target, false)? {
        return Ok(Some(p));
    }
    if !matches!(target.term(), CanonicalTerm::And(_, _)) {
        return Ok(None);
    }
    enum Work {
        Prove(ScopedCheckedCore<GlobalId>),
        Join,
    }
    let mut stack = vec![Work::Prove(target.clone())];
    let mut proofs: Vec<BuiltProof<GlobalId>> = Vec::new();
    let mut leaves = 0usize;
    while let Some(item) = stack.pop() {
        match item {
            Work::Prove(cur) => {
                if let Some(p) = try_direct_hit(st, ctx, &cur, false)? {
                    proofs.push(p);
                } else if let Some((l, r)) = split_scoped_conjunction(&cur) {
                    leaves += 1;
                    if leaves > 16 {
                        return Ok(None);
                    }
                    stack.push(Work::Join);
                    stack.push(Work::Prove(r));
                    stack.push(Work::Prove(l));
                } else {
                    return Ok(None);
                }
            }
            Work::Join => {
                let Some(pr) = proofs.pop() else {
                    return Ok(None);
                };
                let Some(pl) = proofs.pop() else {
                    return Ok(None);
                };
                let Ok(j) = conjunction_introduction_proof(pl, pr) else {
                    return Ok(None);
                };
                proofs.push(j);
            }
        }
    }
    Ok(proofs.pop())
}

/// Zero-recursion 1-step conjunctive hypothesis unfold hit (`ring(R) ⊢ ring_add_associative(R)`).
/// Avoids opening inner `∀`/`→` or unfolding `funs` when `goal` is already an exact conjunct of
/// a one-step unfolded positive `Predicate` hypothesis.
pub(super) fn try_direct_hit_unfolded_hyp(
    st: &mut DriverState<'_>,
    ctx: &ProofContext<GlobalId>,
    goal: &ScopedCheckedCore<GlobalId>,
    require_canon: bool,
) -> Result<Option<BuiltProof<GlobalId>>, ObviousError> {
    let mut checked = 0usize;
    for h_ix in 0..ctx.hypotheses().len() {
        if checked >= 8 {
            break;
        }
        let h_term = ctx.hypotheses()[h_ix].term();
        let CanonicalTerm::App(_, _) = h_term else {
            continue;
        };
        let head = h_term.application_spine().0;
        let is_candidate = match head {
            CanonicalTerm::Global(g) => st.defs.has_global(*g),
            CanonicalTerm::Bound(_) => !st.defs.local_views.is_empty(),
            _ => false,
        };
        if !is_candidate {
            continue;
        }
        let Ok(hp) = hypothesis_proof(ctx, HypothesisIx(h_ix)) else {
            continue;
        };
        for obs in observe_proposition_roots(h_term) {
            if !matches!(obs, RootObservation::Predicate { negated: false, .. }) {
                continue;
            }
            checked += 1;
            let saved = st.auto_len();
            let mut w = st.focused_work;
            let specs_res = st.specialize_for_observation(ctx, &obs, &mut w);
            st.commit_focused(w);
            let specs = specs_res?;
            for (kind, eq_pf) in specs {
                if let Some(prop_eq) = lift_observation_prop_eq(ctx, &obs, kind, eq_pf) {
                    if let Some(unf_pf) = transport_prop_proof(
                        ctx,
                        prop_eq,
                        hp.clone(),
                        false,
                        &mut st.pool,
                        &mut st.stats.conversion_work_consumed,
                    )? {
                        if let Some(found) = find_conjunct_iter(unf_pf, goal.term()) {
                            if st.proof_satisfies_requirement(ctx, &found, require_canon) {
                                return Ok(Some(found));
                            }
                            st.saw_non_canonical_proof = true;
                        }
                    }
                }
            }
            st.truncate_auto(saved);
            if checked >= 8 {
                break;
            }
        }
    }
    // Also inspect 0-ary positive `Predicate` facts from explicit `st.cited_imports`
    // (Haskell `FocusedCitedDefinitions`, `Driver.hs:6187`, e.g. `linearly_ordered_set(P) ⊢ orderedset(P)`).
    for (imp_ix, fact) in st.cited_imports {
        if checked >= 12 {
            break;
        }
        let f_term = fact.term();
        let CanonicalTerm::App(_, _) = f_term else {
            continue;
        };
        let CanonicalTerm::Global(g) = f_term.application_spine().0 else {
            continue;
        };
        if !st.defs.has_global(*g) {
            continue;
        }
        let ip = imported_proof(ctx, *imp_ix, fact);
        for obs in observe_proposition_roots(f_term) {
            if !matches!(obs, RootObservation::Predicate { negated: false, .. }) {
                continue;
            }
            checked += 1;
            let saved = st.auto_len();
            let mut w = st.focused_work;
            let specs_res = st.specialize_for_observation(ctx, &obs, &mut w);
            st.commit_focused(w);
            let specs = specs_res?;
            for (kind, eq_pf) in specs {
                if let Some(prop_eq) = lift_observation_prop_eq(ctx, &obs, kind, eq_pf) {
                    if let Some(unf_pf) = transport_prop_proof(
                        ctx,
                        prop_eq,
                        ip.clone(),
                        false,
                        &mut st.pool,
                        &mut st.stats.conversion_work_consumed,
                    )? {
                        if let Some(found) = find_conjunct_iter(unf_pf, goal.term()) {
                            if st.proof_satisfies_requirement(ctx, &found, require_canon) {
                                return Ok(Some(found));
                            }
                            st.saw_non_canonical_proof = true;
                        }
                    }
                }
            }
            st.truncate_auto(saved);
            if checked >= 12 {
                break;
            }
        }
    }
    Ok(None)
}

pub(super) fn split_hyp_leaves_shallow(
    root: &CanonicalTerm<GlobalId>,
    cap: usize,
) -> Vec<&CanonicalTerm<GlobalId>> {
    let mut out = Vec::new();
    let mut stack = vec![root];
    let mut seen: HashSet<usize> = HashSet::new();
    while let Some(cur) = stack.pop() {
        if out.len() >= cap {
            break;
        }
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
    out
}
