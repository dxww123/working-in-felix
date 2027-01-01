//! Witness selection and opening of supplied existential hypotheses.
use super::evidence::{split_hyp_leaves_shallow, try_direct_hit_conj};
use super::relevance::mentions_bound_lt;
use super::*;

/// `ExistingWitnesses(4, 32)` + `WitnessEqualities` hint extraction for `∃x:τ. B(x)`:
/// 1. First extract equality-witness hints `x = t` / `t = x` from `B(x)` (including inside
///    `∧`, `∨`, and `→` bodies! Fixes `obvious-existing-witnesses.tex` with 0/32/128 noise!).
/// 2. Then gather typed ground terms of type `w_ty` from hypotheses, goal, and ambient binders
///    (including higher-order `Set → Set` witnesses!).
/// 3. Deduplicate and try at most `min(witness_prefix_cap, witness_attempts_rem)` witnesses!
#[allow(clippy::too_many_arguments)]
pub(super) fn try_existential_intro(
    st: &mut DriverState<'_>,
    ctx: &ProofContext<GlobalId>,
    ex_goal: &ScopedCheckedCore<GlobalId>,
    w_ty: &CoreType,
    body_sc: &ScopedCheckedCore<GlobalId>,
    depth: usize,
    rec_depth: usize,
    allow_refutation: bool,
    require_canon: bool,
    hinted_only: bool,
    already_tried: &mut Vec<CanonicalTerm<GlobalId>>,
) -> Result<Option<BuiltProof<GlobalId>>, ObviousError> {
    let mut candidates: Vec<CanonicalTerm<GlobalId>> = Vec::new();
    let mut seen: HashSet<CanonicalTerm<GlobalId>> = HashSet::new();

    // 1. Equality hints `Bound(0) = t` or `t = Bound(0)` inside `body_sc` (`WitnessEqualities`).
    extract_witness_equality_hints(body_sc.term(), &mut candidates, &mut seen);

    let fact_terms: Vec<&CanonicalTerm<GlobalId>> = ctx
        .hypotheses()
        .iter()
        .map(|h| h.term())
        .chain(st.cited_imports.iter().map(|(_, f)| f.term()))
        .collect();
    let mut matched_cands: Vec<(CanonicalTerm<GlobalId>, usize, usize)> = Vec::new(); // (term, hits, first_order)
    let mut order_seq = 0usize;

    // 2a. Unpeeled whole-body match (1 slot `[w_ty]`): immediately extracts `U' := U` for arbitrary-
    //     arity `It suffices to show that ∃V', R', φ', ...` steps (9+ nested existentials in
    //     `finite_dimensional_smooth_regular_level` & `finite_dimensional_cont_diff_regular_level`!).
    let single_slot_ty = std::slice::from_ref(w_ty);
    for ft in &fact_terms {
        let mut sub = vec![None; 1];
        let mut w = st.focused_work;
        let ok_res = match_template_exactly(
            body_sc.term(),
            ft,
            single_slot_ty,
            &mut sub,
            &mut w,
            ObviousLimit::FocusedWorkLimit,
        );
        st.commit_focused(w);
        let ok = ok_res?;
        if ok {
            if let Some(cand) = sub.into_iter().next().flatten() {
                if let Some(entry) = matched_cands.iter_mut().find(|(t, _, _)| *t == cand) {
                    entry.1 += 16;
                } else {
                    matched_cands.push((cand, 16, order_seq));
                    order_seq += 1;
                }
            }
        }
    }

    // 2. Pattern-matched hints from `body_sc` leaves (including peeling nested `∃x1..xk. body`
    //    so `∃x', y'. w = (x', y')` immediately extracts `x' := x` from hyp `w = (x, y)`!)
    //    matched against active local hypotheses AND explicitly cited imports!
    let mut slot_tys = vec![w_ty.clone()];
    let mut inner_body = body_sc.term();
    while let CanonicalTerm::Exists(nt, nb) = inner_body {
        if slot_tys.len() >= 4 {
            break;
        }
        slot_tys.push(nt.clone());
        inner_body = nb.as_ref();
    }
    let mut body_leaves = Vec::new();
    collect_positive_leaves(inner_body, &mut body_leaves, 16);
    // Prioritize equality leaves (`d = mul[M](a, c)`) ahead of generic membership guards
    // (`c ∈ carrier[M]`) AND rank candidates matched by multiple leaves first (so e.g.
    // `mul[M](x, y)` beats unrelated carrier elements `a, b, d, x` under `witness_prefix_cap = 4`!).
    body_leaves.sort_by_key(|leaf| match leaf {
        CanonicalTerm::Eq(_, _, _) => 0u8,
        _ if crate::notion::formula_index::member_parts(leaf).is_some() => 2u8,
        _ => 1u8,
    });
    for (li, leaf) in body_leaves.iter().enumerate() {
        let mut leaf_seen: HashSet<CanonicalTerm<GlobalId>> = HashSet::new();
        for ft in &fact_terms {
            for hleaf in split_hyp_leaves_shallow(ft, 32) {
                let mut sub = vec![None; slot_tys.len()];
                let mut w = st.focused_work;
                let ok_res = match_template_exactly(
                    leaf,
                    hleaf,
                    &slot_tys,
                    &mut sub,
                    &mut w,
                    ObviousLimit::FocusedWorkLimit,
                );
                st.commit_focused(w);
                let ok = ok_res?;
                if ok {
                    if let Some(cand) = sub.into_iter().next().flatten() {
                        if leaf_seen.insert(cand.clone()) {
                            let weight = if matches!(leaf, CanonicalTerm::Eq(_, _, _)) {
                                4usize
                            } else if li == 0 {
                                2usize
                            } else {
                                1usize
                            };
                            if let Some(entry) =
                                matched_cands.iter_mut().find(|(t, _, _)| *t == cand)
                            {
                                entry.1 += weight;
                            } else {
                                matched_cands.push((cand, weight, order_seq));
                                order_seq += 1;
                            }
                        }
                    }
                }
            }
        }
    }
    // 2b. Also extract witness hints from the conclusion templates of quantified cited imports
    //     (e.g. `subgroup_cover_family_contains_carrier: ... → carrier[G] ∈ subgroupCoverFamily(A, G)`
    //     matching `∃x. x ∈ subgroupCoverFamily(A, G)` yields `carrier[G]`, AND
    //     `function_apply_elim: ... → (x, f(x)) ∈ f` matching `(x, Bound(0)) ∈ e` yields `e(x)`!).
    if slot_tys.len() == 1 {
        for (_, fact) in st.cited_imports {
            if !matches!(fact.term(), CanonicalTerm::Forall(_, _)) {
                continue;
            }
            for rule in compile_projected_rules(fact.term(), 8) {
                for leaf in &body_leaves {
                    let mut rsub = vec![None; rule.binder_types.len()];
                    let mut witness_tpl: Option<&CanonicalTerm<GlobalId>> = None;
                    let mut pairs: Vec<(&CanonicalTerm<GlobalId>, &CanonicalTerm<GlobalId>)> =
                        vec![(&rule.result_template, leaf)];
                    let mut ok = true;
                    let mut steps = 0usize;
                    while let Some((rp, lp)) = pairs.pop() {
                        steps += 1;
                        if steps > 24 {
                            ok = false;
                            break;
                        }
                        if *lp == CanonicalTerm::Bound(0) {
                            if witness_tpl.is_none() {
                                witness_tpl = Some(rp);
                            }
                            continue;
                        }
                        if let Some(ul) = crate::obvious::template::unshift_if_closed_under(1, lp) {
                            let mut w = st.focused_work;
                            let m_res = match_template_exactly(
                                rp,
                                &ul,
                                &rule.binder_types,
                                &mut rsub,
                                &mut w,
                                ObviousLimit::FocusedWorkLimit,
                            );
                            st.commit_focused(w);
                            let m = m_res?;
                            if !m {
                                ok = false;
                                break;
                            }
                            continue;
                        }
                        if matches!(rp, CanonicalTerm::App(_, _))
                            && matches!(lp, CanonicalTerm::App(_, _))
                        {
                            let (rh, rargs) = rp.application_spine();
                            let (lh, largs) = lp.application_spine();
                            if rh == lh
                                && rargs.len() == largs.len()
                                && matches!(
                                    lh,
                                    CanonicalTerm::Global(_) | CanonicalTerm::Intrinsic(_)
                                )
                            {
                                for (ra, la) in rargs.into_iter().zip(largs.into_iter()).rev() {
                                    pairs.push((ra, la));
                                }
                                continue;
                            }
                        }
                        ok = false;
                        break;
                    }
                    if ok {
                        if let Some(wtpl) = witness_tpl {
                            if rsub.iter().all(Option::is_some) {
                                let full: Vec<CanonicalTerm<GlobalId>> =
                                    rsub.into_iter().map(Option::unwrap).collect();
                                let cand = instantiate_slots(wtpl, &full);
                                if let Some(entry) =
                                    matched_cands.iter_mut().find(|(t, _, _)| *t == cand)
                                {
                                    entry.1 += 2;
                                } else {
                                    matched_cands.push((cand, 2, order_seq));
                                    order_seq += 1;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    matched_cands.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.2.cmp(&b.2)));
    for (cand, _, _) in matched_cands {
        if seen.insert(cand.clone()) {
            candidates.push(cand);
        }
    }

    if !hinted_only {
        // 3. Ambient binders & ground subterms matching `w_ty` (including `Set → Set` functions!).
        for b in 0..ctx.types().len() {
            if ctx.types().get(b) == Some(w_ty) {
                let t = CanonicalTerm::Bound(b);
                if seen.insert(t.clone()) {
                    candidates.push(t);
                }
            }
        }
        if *w_ty == CoreType::Set {
            let mut gterms = Vec::new();
            let mut gseen = HashSet::new();
            for ft in &fact_terms {
                crate::notion::formula_index::collect_ground_subterms(
                    ft,
                    &mut gterms,
                    &mut gseen,
                    64,
                );
            }
            crate::notion::formula_index::collect_ground_subterms(
                ex_goal.term(),
                &mut gterms,
                &mut gseen,
                64,
            );
            for gt in gterms {
                if seen.insert(gt.clone()) {
                    candidates.push(gt);
                }
            }
        }
    }

    // Respect per-obligation prefix cap (`4`) and request-wide attempt cap (`32`)!
    // Pass 1 (direct-first): within the allowed prefix window, check zero-recursion
    // `try_direct_hit_conj` on every candidate FIRST so a bogus candidate #0 can never exhaust
    // focused work before candidate #1 (`a ∈ n ∧ x(i) = E(a)` in `determinant_row_form_unique`!).
    let mut prefix_cands: Vec<(
        CanonicalTerm<GlobalId>,
        ScopedCheckedCore<GlobalId>,
        ScopedCheckedCore<GlobalId>,
    )> = Vec::new();
    let max_new = st
        .witness_prefix_cap
        .saturating_sub(already_tried.len())
        .min(st.witness_attempts_rem);
    for cand in candidates {
        if prefix_cands.len() >= max_new {
            break;
        }
        if already_tried.contains(&cand) {
            continue;
        }
        let Ok(w_sc) = ctx.scoped_term(&cand) else {
            continue;
        };
        if w_sc.core_type() != w_ty {
            continue;
        }
        let inst_term = instantiate_canonical(&cand, body_sc.term());
        let Ok(inst_sc) = ctx.scoped_term(&inst_term) else {
            continue;
        };
        prefix_cands.push((cand, w_sc, inst_sc));
    }
    for (cand, w_sc, inst_sc) in &prefix_cands {
        let saved = st.auto_len();
        if let Some(body_pf) = try_direct_hit_conj(st, ctx, inst_sc)? {
            if let Ok(ex_pf) =
                existential_introduction_proof(ctx, w_sc.clone(), body_sc.clone(), body_pf)
            {
                if st.proof_satisfies_requirement(ctx, &ex_pf, require_canon) {
                    already_tried.push(cand.clone());
                    st.witness_attempts_rem = st.witness_attempts_rem.saturating_sub(1);
                    st.stats.witness_attempts += 1;
                    return Ok(Some(ex_pf));
                }
                st.saw_non_canonical_proof = true;
            }
        }
        st.truncate_auto(saved);
    }
    // Pass 2: Full recursive attempt on each prefix candidate.
    for (cand, w_sc, inst_sc) in prefix_cands {
        if already_tried.len() >= st.witness_prefix_cap || st.witness_attempts_rem == 0 {
            break;
        }
        already_tried.push(cand);
        st.witness_attempts_rem -= 1;
        st.stats.witness_attempts += 1;
        let saved = st.auto_len();
        if let Some(body_pf) = prove_focused(
            st,
            ctx,
            &inst_sc,
            depth - 1,
            rec_depth + 1,
            allow_refutation,
            require_canon,
        )? {
            if let Ok(ex_pf) = existential_introduction_proof(ctx, w_sc, body_sc.clone(), body_pf) {
                return Ok(Some(ex_pf));
            }
        }
        st.truncate_auto(saved);
    }
    Ok(None)
}

fn extract_witness_equality_hints(
    body: &CanonicalTerm<GlobalId>,
    out: &mut Vec<CanonicalTerm<GlobalId>>,
    seen: &mut HashSet<CanonicalTerm<GlobalId>>,
) {
    let mut stack = vec![(body, 0usize)];
    let mut visited: HashSet<(usize, usize)> = HashSet::new();
    while let Some((cur, d)) = stack.pop() {
        if out.len() >= 16 {
            break;
        }
        if !visited.insert((cur as *const CanonicalTerm<GlobalId> as usize, d)) {
            continue;
        }
        match cur {
            CanonicalTerm::Eq(_, l, r) => {
                // Direct & structural equality witness hints: handles both `x = t` / `t = x` AND
                // compound pair/constructor matches like `(a, c) = (x, y)` or
                // `((a, b), (b, a)) = (p, (snd(p), fst(p)))`! (Hints only — kernel checks exact proof!)
                let mut eq_pairs = vec![(l.as_ref(), r.as_ref())];
                let mut eq_steps = 0usize;
                while let Some((el, er)) = eq_pairs.pop() {
                    eq_steps += 1;
                    if eq_steps > 32 || out.len() >= 16 {
                        break;
                    }
                    if *el == CanonicalTerm::Bound(d) {
                        if let Some(u) =
                            crate::obvious::template::unshift_if_closed_under(d + 1, er)
                        {
                            if seen.insert(u.clone()) {
                                out.push(u);
                            }
                        }
                    } else if *er == CanonicalTerm::Bound(d) {
                        if let Some(u) =
                            crate::obvious::template::unshift_if_closed_under(d + 1, el)
                        {
                            if seen.insert(u.clone()) {
                                out.push(u);
                            }
                        }
                    } else if matches!(el, CanonicalTerm::App(_, _))
                        && matches!(er, CanonicalTerm::App(_, _))
                    {
                        // Decompose compound `App` equality spines ONLY when both sides share an
                        // injective set constructor (`OrderedPair` / `PairSet`) OR share the exact
                        // same rigid head & arity with ZERO mismatched ground (witness-free)
                        // argument positions: handles multi-witness constructors like
                        // `groupCommutator(G, x, y) = groupCommutator(G, Bound(1), Bound(0))` while
                        // rejecting `apply(x, i) = apply(E, Bound(0))` where `x != E`!
                        let (lh, largs) = el.application_spine();
                        let (rh, rargs) = er.application_spine();
                        if lh == rh && largs.len() == rargs.len() {
                            let is_inj_ctor = matches!(
                                lh,
                                CanonicalTerm::Intrinsic(
                                    CoreIntrinsicTag::OrderedPair | CoreIntrinsicTag::PairSet
                                )
                            );
                            let ground_mismatch = !is_inj_ctor
                                && largs.iter().zip(rargs.iter()).any(|(la, ra)| {
                                    la != ra
                                        && !mentions_bound_lt(la, d + 1)
                                        && !mentions_bound_lt(ra, d + 1)
                                });
                            if is_inj_ctor
                                || (matches!(
                                    lh,
                                    CanonicalTerm::Global(_) | CanonicalTerm::Intrinsic(_)
                                ) && !ground_mismatch)
                            {
                                for (la, ra) in largs.into_iter().zip(rargs.into_iter()).rev() {
                                    eq_pairs.push((la, ra));
                                }
                            }
                        }
                    }
                }
            }
            CanonicalTerm::And(l, r) | CanonicalTerm::Or(l, r) => {
                stack.push((r.as_ref(), d));
                stack.push((l.as_ref(), d));
            }
            CanonicalTerm::Imp(l, r) => {
                // `x = a → ...` or `cond → x = a` both yield equality witness hints!
                stack.push((r.as_ref(), d));
                stack.push((l.as_ref(), d));
            }
            CanonicalTerm::Exists(_, inner) => {
                stack.push((inner.as_ref(), d + 1));
            }
            _ => {}
        }
    }
}

fn collect_positive_leaves<'a>(
    root: &'a CanonicalTerm<GlobalId>,
    out: &mut Vec<&'a CanonicalTerm<GlobalId>>,
    cap: usize,
) {
    let mut stack = vec![root];
    let mut seen: HashSet<usize> = HashSet::new();
    while let Some(cur) = stack.pop() {
        if out.len() >= cap {
            break;
        }
        if !seen.insert(cur as *const CanonicalTerm<GlobalId> as usize) {
            continue;
        }
        match cur {
            CanonicalTerm::And(l, r) | CanonicalTerm::Or(l, r) => {
                stack.push(r.as_ref());
                stack.push(l.as_ref());
            }
            CanonicalTerm::Imp(_, r) => stack.push(r.as_ref()),
            CanonicalTerm::Exists(_, _) => {}
            other => out.push(other),
        }
    }
}

/// `SuppliedExistentials(2)`: open an active existential hypothesis `∃x:τ. P(x)` (including inside
/// top-level conjunction hypotheses!) with nominal birth-origin deduplication.
#[allow(clippy::too_many_arguments)]
pub(super) fn try_open_supplied_existential(
    st: &mut DriverState<'_>,
    ctx: &ProofContext<GlobalId>,
    goal: &ScopedCheckedCore<GlobalId>,
    depth: usize,
    rec_depth: usize,
    allow_refutation: bool,
    require_canon: bool,
) -> Result<Option<BuiltProof<GlobalId>>, ObviousError> {
    try_open_supplied_existential_min_score(
        st,
        ctx,
        goal,
        depth,
        rec_depth,
        allow_refutation,
        require_canon,
        0,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn try_open_supplied_existential_min_score(
    st: &mut DriverState<'_>,
    ctx: &ProofContext<GlobalId>,
    goal: &ScopedCheckedCore<GlobalId>,
    depth: usize,
    rec_depth: usize,
    allow_refutation: bool,
    require_canon: bool,
    min_score: usize,
) -> Result<Option<BuiltProof<GlobalId>>, ObviousError> {
    let bdepth = ctx.types().len();
    // Collect existential proofs from local hypotheses AND cited imports (and their conjuncts),
    // checking nominal dedup.
    let mut ex_pfs: Vec<BuiltProof<GlobalId>> = Vec::new();
    let mut roots: Vec<BuiltProof<GlobalId>> =
        Vec::with_capacity(ctx.hypotheses().len() + st.cited_imports.len());
    for h_ix in 0..ctx.hypotheses().len() {
        if let Ok(hp) = hypothesis_proof(ctx, HypothesisIx(h_ix)) {
            roots.push(hp);
        }
    }
    for (imp_ix, fact) in st.cited_imports {
        roots.push(imported_proof(ctx, *imp_ix, fact));
    }
    for root_pf in roots {
        let mut stack = vec![root_pf];
        let mut steps = 0usize;
        while let Some(cur) = stack.pop() {
            if steps >= 64 {
                break;
            }
            steps += 1;
            match cur.statement().term() {
                CanonicalTerm::Exists(_, _) => ex_pfs.push(cur),
                CanonicalTerm::And(_, _) => {
                    if let Ok(r) = conjunction_right_proof(cur.clone()) {
                        stack.push(r);
                    }
                    if let Ok(l) = conjunction_left_proof(cur) {
                        stack.push(l);
                    }
                }
                _ => {}
            }
        }
    }
    if ex_pfs.len() > 1 || (min_score > 0 && !ex_pfs.is_empty()) {
        // Rank existential hypotheses by relevance to `goal` (and, when `goal == Falsum`, to the
        // newest negated assumption `ctx.hypotheses()[0]` plus cited imports' premise patterns!)
        // modulo active ground `Set` equalities:
        // - `∃x. x ∈ A` + `carrier[I] = A` scores +1000 against `∃x. x ∈ carrier[I]` (beating
        //   structure field existentials `∃c. (0, c) ∈ I` in `directed_quasiorder_is_directed`!).
        // - `∃x. x ∈ G` + `G = ∅` + cited `emptyset: ∀x. x ∈ ∅ ↔ ⊥` scores +200 against `⊥`
        //   (beating `finite(G): ∃n ∈ ω. ...` in `filter_inhabited_finite_intersection_in` and
        //   `finite_greatest_element`!).
        let mut eq_pairs: Vec<(&CanonicalTerm<GlobalId>, &CanonicalTerm<GlobalId>)> = Vec::new();
        for h in ctx.hypotheses() {
            for hl in split_hyp_leaves_shallow(h.term(), 16) {
                if let CanonicalTerm::Eq(CoreType::Set, l, r) = hl {
                    eq_pairs.push((l.as_ref(), r.as_ref()));
                }
            }
        }
        let terms_eq_mod_ground =
            |a: &CanonicalTerm<GlobalId>, b: &CanonicalTerm<GlobalId>| -> bool {
                if a == b {
                    return true;
                }
                if eq_pairs.is_empty() {
                    return false;
                }
                let mut visited: HashSet<&CanonicalTerm<GlobalId>> = HashSet::new();
                let mut q = vec![a];
                visited.insert(a);
                let mut hops = 0usize;
                while let Some(cur) = q.pop() {
                    if hops >= 32 {
                        break;
                    }
                    hops += 1;
                    for &(l, r) in &eq_pairs {
                        let next = if cur == l {
                            Some(r)
                        } else if cur == r {
                            Some(l)
                        } else {
                            None
                        };
                        if let Some(n) = next {
                            if n == b {
                                return true;
                            }
                            if visited.insert(n) {
                                q.push(n);
                            }
                        }
                    }
                }
                false
            };
        let body_matches_mod_eq = |p: &CanonicalTerm<GlobalId>,
                                   g: &CanonicalTerm<GlobalId>|
         -> bool {
            let mut stk = vec![(p, g, 1usize)];
            let mut steps = 0usize;
            while let Some((x, y, d)) = stk.pop() {
                steps += 1;
                if steps > 64 {
                    return false;
                }
                if x == y {
                    continue;
                }
                if let (Some(ux), Some(uy)) = (
                    crate::obvious::template::unshift_if_closed_under(d, x),
                    crate::obvious::template::unshift_if_closed_under(d, y),
                ) {
                    if terms_eq_mod_ground(&ux, &uy) {
                        continue;
                    }
                    return false;
                }
                match (x, y) {
                    (CanonicalTerm::App(xf, xa), CanonicalTerm::App(yf, ya))
                    | (CanonicalTerm::And(xf, xa), CanonicalTerm::And(yf, ya))
                    | (CanonicalTerm::Or(xf, xa), CanonicalTerm::Or(yf, ya))
                    | (CanonicalTerm::Imp(xf, xa), CanonicalTerm::Imp(yf, ya)) => {
                        stk.push((xa.as_ref(), ya.as_ref(), d));
                        stk.push((xf.as_ref(), yf.as_ref(), d));
                    }
                    (CanonicalTerm::Eq(xt, xl, xr), CanonicalTerm::Eq(yt, yl, yr)) if xt == yt => {
                        stk.push((xr.as_ref(), yr.as_ref(), d));
                        stk.push((xl.as_ref(), yl.as_ref(), d));
                    }
                    (CanonicalTerm::Not(xp), CanonicalTerm::Not(yp)) => {
                        stk.push((xp.as_ref(), yp.as_ref(), d));
                    }
                    (CanonicalTerm::Forall(xt, xb), CanonicalTerm::Forall(yt, yb))
                    | (CanonicalTerm::Exists(xt, xb), CanonicalTerm::Exists(yt, yb))
                    | (CanonicalTerm::Lam(xt, xb), CanonicalTerm::Lam(yt, yb))
                        if xt == yt =>
                    {
                        stk.push((xb.as_ref(), yb.as_ref(), d + 1));
                    }
                    _ => return false,
                }
            }
            true
        };

        // For `goal == Falsum`, collect membership sets & heads from cited imports' rules
        // (e.g. `emptyset: ∀x. x ∈ ∅ ↔ ⊥` contributes target set `∅`!) and newest hypothesis (`G = ∅`).
        let mut goal_terms: HashSet<CanonicalTerm<GlobalId>> = HashSet::new();
        let mut g_vec = Vec::new();
        let mut cited_mem_sets: Vec<CanonicalTerm<GlobalId>> = Vec::new();
        let mut cited_heads: HashSet<crate::obvious::match_term::RigidHead> = HashSet::new();
        if *goal.term() == CanonicalTerm::Falsum {
            if let Some(newest) = ctx.hypotheses().first() {
                crate::notion::formula_index::collect_ground_subterms(
                    newest.term(),
                    &mut g_vec,
                    &mut goal_terms,
                    32,
                );
            }
            for (_, fact) in st.cited_imports {
                for rule in compile_projected_rules(fact.term(), 8) {
                    for pl in &rule.premise_leaves {
                        if let Some(h) = pl.head {
                            cited_heads.insert(h);
                        }
                        if let Some((_, set_t)) =
                            crate::notion::formula_index::member_parts(&pl.formula)
                        {
                            if let Some(u) = crate::obvious::template::unshift_if_closed_under(
                                rule.binder_types.len(),
                                set_t,
                            ) {
                                cited_mem_sets.push(u.clone());
                                if goal_terms.insert(u.clone()) {
                                    g_vec.push(u);
                                }
                            }
                        }
                    }
                }
            }
        } else {
            crate::notion::formula_index::collect_ground_subterms(
                goal.term(),
                &mut g_vec,
                &mut goal_terms,
                48,
            );
        }
        let goal_ex_body = if let CanonicalTerm::Exists(_, gb) = goal.term() {
            let mut st_g = vec![(gb.as_ref(), 1usize)];
            let mut lim = 0usize;
            while let Some((cur, d)) = st_g.pop() {
                if lim >= 32 {
                    break;
                }
                lim += 1;
                if let Some(u) = crate::obvious::template::unshift_if_closed_under(d, cur) {
                    if goal_terms.insert(u.clone()) {
                        g_vec.push(u);
                    }
                }
                match cur {
                    CanonicalTerm::App(f, a)
                    | CanonicalTerm::And(f, a)
                    | CanonicalTerm::Or(f, a)
                    | CanonicalTerm::Imp(f, a)
                    | CanonicalTerm::Eq(_, f, a) => {
                        st_g.push((a.as_ref(), d));
                        st_g.push((f.as_ref(), d));
                    }
                    CanonicalTerm::Not(p) => st_g.push((p.as_ref(), d)),
                    CanonicalTerm::Lam(_, b)
                    | CanonicalTerm::Forall(_, b)
                    | CanonicalTerm::Exists(_, b) => st_g.push((b.as_ref(), d + 1)),
                    _ => {}
                }
            }
            Some(gb.as_ref())
        } else {
            None
        };
        let goal_ex_head =
            goal_ex_body.and_then(|gb| crate::obvious::match_term::rigid_head_of(gb, 1));
        for _ in 0..2 {
            let mut added = Vec::new();
            for &(l, r) in &eq_pairs {
                if goal_terms.contains(l) && !goal_terms.contains(r) {
                    added.push(r.clone());
                } else if goal_terms.contains(r) && !goal_terms.contains(l) {
                    added.push(l.clone());
                }
            }
            if added.is_empty() {
                break;
            }
            for t in added {
                if goal_terms.len() >= 96 {
                    break;
                }
                goal_terms.insert(t);
            }
        }
        let newest_is_ex = *goal.term() == CanonicalTerm::Falsum
            && ctx
                .hypotheses()
                .first()
                .is_some_and(|h| matches!(h.term(), CanonicalTerm::Exists(_, _)));
        let score_ex = |pf: &BuiltProof<GlobalId>| -> usize {
            let CanonicalTerm::Exists(_, body) = pf.statement().term() else {
                return 0;
            };
            let mut score = 0usize;
            if newest_is_ex
                && ctx
                    .hypotheses()
                    .first()
                    .is_some_and(|h| h.term() == pf.statement().term())
            {
                // Literally the just-assumed `∃x. ...` from `¬(∃x. ...)` (`filter.tex:354`!).
                score += 500;
            }
            if let Some(gb) = goal_ex_body {
                if body_matches_mod_eq(body.as_ref(), gb) {
                    score += 1000;
                }
                if let Some(gh) = goal_ex_head {
                    if crate::obvious::match_term::rigid_head_of(body.as_ref(), 1) == Some(gh) {
                        score += 12;
                    }
                }
            }
            // Direct membership `∃x. x ∈ S` (bare `Bound(0)` witness, NOT structure tag `(k, v) ∈ I`)
            // matching a cited import's membership set (`∅` in `emptyset`) modulo `G = ∅`!
            if let Some((el_t, set_t)) = crate::notion::formula_index::member_parts(body.as_ref()) {
                if *el_t == CanonicalTerm::Bound(0) {
                    score += 10;
                    if let Some(u_set) = crate::obvious::template::unshift_if_closed_under(1, set_t)
                    {
                        if cited_mem_sets
                            .iter()
                            .any(|cs| terms_eq_mod_ground(&u_set, cs))
                        {
                            score += 200;
                        }
                        if goal_terms.contains(&u_set) {
                            score += 24;
                        }
                    }
                }
            }
            if let Some(bh) = crate::obvious::match_term::rigid_head_of(body.as_ref(), 1) {
                if cited_heads.contains(&bh) {
                    score += 16;
                }
            }
            if !matches!(body.as_ref(), CanonicalTerm::Exists(_, _)) {
                score += 4;
            }
            if !matches!(body.as_ref(), CanonicalTerm::And(_, _)) {
                score += 4;
            }
            let mut seen_hits: HashSet<CanonicalTerm<GlobalId>> = HashSet::new();
            let mut stk = vec![(body.as_ref(), 1usize)];
            let mut lim = 0usize;
            while let Some((cur, d)) = stk.pop() {
                if lim >= 48 || seen_hits.len() >= 4 {
                    break;
                }
                lim += 1;
                if let Some(u) = crate::obvious::template::unshift_if_closed_under(d, cur) {
                    if goal_terms.contains(&u) && seen_hits.insert(u) {
                        score += 4;
                    }
                    continue;
                }
                match cur {
                    CanonicalTerm::App(f, a)
                    | CanonicalTerm::And(f, a)
                    | CanonicalTerm::Or(f, a)
                    | CanonicalTerm::Imp(f, a)
                    | CanonicalTerm::Eq(_, f, a) => {
                        stk.push((a.as_ref(), d));
                        stk.push((f.as_ref(), d));
                    }
                    CanonicalTerm::Not(p) => stk.push((p.as_ref(), d)),
                    CanonicalTerm::Lam(_, b)
                    | CanonicalTerm::Forall(_, b)
                    | CanonicalTerm::Exists(_, b) => stk.push((b.as_ref(), d + 1)),
                    _ => {}
                }
            }
            score
        };
        let mut ranked: Vec<(usize, usize, BuiltProof<GlobalId>)> = ex_pfs
            .into_iter()
            .enumerate()
            .map(|(idx, pf)| (score_ex(&pf), idx, pf))
            .collect();
        ranked.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
        ex_pfs = ranked
            .into_iter()
            .filter(|(s, _, _)| *s >= min_score)
            .map(|(_, _, pf)| pf)
            .collect();
    }
    for ex_pf in ex_pfs {
        if st.existential_openings_rem == 0 {
            break;
        }
        if st.existential_already_opened(bdepth, ex_pf.statement().term())? {
            continue;
        }
        let Some((w_ty, body_sc)) = open_scoped_exists(ex_pf.statement()) else {
            continue;
        };
        st.existential_openings_rem -= 1;
        st.stats.existential_openings += 1;
        st.opened_existentials
            .push((bdepth, ex_pf.statement().term().clone()));

        let ctx_b = ctx.extend_binder(w_ty.clone());
        let ctx_bh = ctx_b.extend_hypothesis(body_sc.clone());
        let goal_w = felix_core::weaken_checked_scoped_core(w_ty.clone(), goal);
        let saved = st.auto_len();
        // Keep `depth` intact because `SuppliedExistentials(2)` and `MAX_FOCUSED_DEPTH` strictly bound openings.
        let body_res = prove_focused(
            st,
            &ctx_bh,
            &goal_w,
            depth,
            rec_depth + 1,
            allow_refutation,
            require_canon,
        );
        st.opened_existentials.pop();
        if let Some(inner_pf) = body_res? {
            let dead_canon_elim = st.requirement == ProofRequirement::MustUseCanonicalDefinition
                && !inner_pf
                    .derivation()
                    .used_imports_and_external_hypotheses()
                    .1
                    .contains(&HypothesisIx(0));
            if !dead_canon_elim {
                if let Ok(imp_pf) = implication_introduction_proof(body_sc, inner_pf) {
                    if let Ok(elim) =
                        existential_elimination_proof(ctx, ex_pf, goal.clone(), imp_pf)
                    {
                        return Ok(Some(elim));
                    }
                }
            }
        }
        st.truncate_auto(saved);
    }
    Ok(None)
}
