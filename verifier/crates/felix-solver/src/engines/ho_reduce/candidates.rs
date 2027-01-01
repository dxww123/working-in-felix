use super::*;

/// Collect closed ground `Set` terms (constants, ambient `Set` bounds, small apps)
/// for goal-driven predicate abstraction and targeted instantiation of `∀x:Set` formulas
/// mentioning an unfoldable higher-order definition head.
pub(super) fn collect_small_set_terms<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    term: &CanonicalTerm<G>,
    depth: usize,
    out: &mut BTreeSet<CanonicalTerm<G>>,
) {
    crate::dag::scoped(term, depth, |t, d| {
        if out.len() >= 16 {
            return None;
        }
        if term_size_bounded(t, 12) <= 12 {
            if let Some(unshifted) = unshift_canonical(t, d, 0) {
                if ctx
                    .scoped_term(&unshifted)
                    .is_ok_and(|sc| *sc.core_type() == CoreType::Set)
                {
                    out.insert(unshifted);
                }
            }
        }
        Some(())
    });
}

/// Abstract occurrences of ground `Set` terms in `goal` into `λx:Set. goal[t := x]`
/// (plus generalized 1-ary `λx:Set. ∀y:Set. goal[b1 := x, b0 := y]` when >=2 ambient `Set`
/// binders exist!) for second-order induction / comprehension axioms (`∀P:($i > $o). ...`).
pub(super) fn collect_goal_pred_abstractions<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &CanonicalTerm<G>,
    out: &mut Vec<CanonicalTerm<G>>,
) {
    let mut set_terms = BTreeSet::new();
    collect_small_set_terms(ctx, goal, 0, &mut set_terms);
    // Vampire-style compound subterm generalization FIRST: abstract any compact compound `Set`
    // subterm (`App`, `size <= 12`) occurring `>= 2` times in `goal` (e.g. `mul(X1, X2)` in
    // `add(mul(X1, X2), O) = mul(X1, X2)` -> `λn. add(n, O) = n`!) so clean generalized
    // induction lemmas always precede ungeneralized atomic abstractions within `take(3)`!
    // Uses a bounded tree walk (no pointer-identity dedup) so `Arc`-shared subterms are counted
    // identically to structurally equal unshared copies.
    if term_size_bounded(goal, 128) <= 128 {
        let mut compound_added = 0usize;
        for t in &set_terms {
            if compound_added >= 4 || out.len() >= 6 {
                break;
            }
            if !matches!(t, CanonicalTerm::App(_, _)) {
                continue;
            }
            let mut count = 0usize;
            let mut visits = 0usize;
            let mut stack: Vec<(&CanonicalTerm<G>, usize)> = vec![(goal, 0)];
            while let Some((node, d)) = stack.pop() {
                visits += 1;
                if visits > 256 {
                    break;
                }
                if let Some(unsh) = unshift_canonical(node, d, 0) {
                    if &unsh == t {
                        count += 1;
                        if count >= 2 {
                            break;
                        }
                        continue;
                    }
                }
                match node {
                    CanonicalTerm::App(a, b)
                    | CanonicalTerm::And(a, b)
                    | CanonicalTerm::Or(a, b)
                    | CanonicalTerm::Imp(a, b)
                    | CanonicalTerm::Eq(_, a, b) => {
                        stack.push((b, d));
                        stack.push((a, d));
                    }
                    CanonicalTerm::Not(a) => stack.push((a, d)),
                    CanonicalTerm::Lam(_, a)
                    | CanonicalTerm::Forall(_, a)
                    | CanonicalTerm::Exists(_, a) => stack.push((a, d + 1)),
                    _ => {}
                }
            }
            if count >= 2 {
                if let Some(pred_body) = build_leibniz_pred(goal, t) {
                    let lam = CanonicalTerm::Lam(CoreType::Set, Arc::new(pred_body));
                    if ctx.scoped_term(&lam).is_ok() && !out.contains(&lam) {
                        out.push(lam);
                        compound_added += 1;
                    }
                }
            }
        }
    }
    let atomic_sets: Vec<CanonicalTerm<G>> = set_terms
        .iter()
        .filter(|t| {
            matches!(
                t,
                CanonicalTerm::Bound(_) | CanonicalTerm::Global(_) | CanonicalTerm::Intrinsic(_)
            )
        })
        .cloned()
        .collect();
    for t in &atomic_sets {
        if let Some(pred_body) = build_leibniz_pred(goal, t) {
            let lam = CanonicalTerm::Lam(CoreType::Set, Arc::new(pred_body));
            if ctx.scoped_term(&lam).is_ok() && !out.contains(&lam) {
                out.push(lam);
                if out.len() >= 8 {
                    break;
                }
            }
        }
    }
    // Generalized induction predicates (`NUM815^5`, `NUM832^5`, `SUB_RIGHT_EQ`):
    // order ambient `Set` binders OUTERMOST-FIRST (descending De Bruijn index, so `m` in `∀m n p.`
    // comes before `p`!), and synthesize 2-binder `λx. ∀y. (g(y) =>)? goal` AND 3-binder
    // `λx. ∀y. ∀z. (g(y) =>)? (g(z) =>)? goal` generalized predicates.
    let mut bound_sets: Vec<usize> = atomic_sets
        .iter()
        .filter_map(|t| match t {
            CanonicalTerm::Bound(i) => Some(*i),
            _ => None,
        })
        .collect();
    bound_sets.sort_unstable_by(|a, b| b.cmp(a));
    bound_sets.truncate(3);
    for i in 0..bound_sets.len() {
        for j in 0..bound_sets.len() {
            if i == j || out.len() >= 10 {
                continue;
            }
            let ba = CanonicalTerm::Bound(bound_sets[i]);
            let bb = CanonicalTerm::Bound(bound_sets[j]);
            if let Some(p1) = build_leibniz_pred(goal, &ba) {
                let bb_s1 = felix_core::shift_canonical(1, 0, &bb);
                if let Some(p2) = build_leibniz_pred(&p1, &bb_s1) {
                    let gen_lam = CanonicalTerm::Lam(
                        CoreType::Set,
                        Arc::new(CanonicalTerm::Forall(CoreType::Set, Arc::new(p2))),
                    );
                    if ctx.scoped_term(&gen_lam).is_ok() && !out.contains(&gen_lam) {
                        out.push(gen_lam);
                    }
                }
            }
        }
    }
    // Guarded `Set`-induction predicates: when an ambient `Set` binder `b` appears in both
    // `goal` and 1–2 compact local hypotheses `H` (e.g. `0 < n`, `g_s1(l)`), synthesize
    // `λx:Set. (H => goal)[b := x]` and `λx:Set. ((H1 & H2) => goal)[b := x]`, plus guarded
    // generalized `λx:Set. ∀y:Set. (H => goal)[b_a := x, b_b := y]`!
    if term_size_bounded(goal, 64) <= 64 {
        for &bi in bound_sets.iter().take(2) {
            if out.len() >= 14 {
                break;
            }
            let b = CanonicalTerm::Bound(bi);
            let matching_hyps: Vec<&CanonicalTerm<G>> = ctx
                .hypotheses()
                .iter()
                .rev()
                .map(|h| h.term())
                .filter(|ht| {
                    *ht != goal && term_size_bounded(ht, 48) <= 48 && contains_term(ht, &b, 0)
                })
                .take(2)
                .collect();
            for &ht in matching_hyps.iter().take(2) {
                if out.len() >= 14 {
                    break;
                }
                let imp = CanonicalTerm::Imp(Arc::new(ht.clone()), Arc::new(goal.clone()));
                if let Some(body) = build_leibniz_pred(&imp, &b) {
                    let lam = CanonicalTerm::Lam(CoreType::Set, Arc::new(body));
                    if ctx.scoped_term(&lam).is_ok() && !out.contains(&lam) {
                        out.push(lam);
                    }
                }
            }
            if matching_hyps.len() >= 2 && out.len() < 14 {
                let conj = CanonicalTerm::And(
                    Arc::new(matching_hyps[0].clone()),
                    Arc::new(matching_hyps[1].clone()),
                );
                let imp = CanonicalTerm::Imp(Arc::new(conj), Arc::new(goal.clone()));
                if let Some(body) = build_leibniz_pred(&imp, &b) {
                    let lam = CanonicalTerm::Lam(CoreType::Set, Arc::new(body));
                    if ctx.scoped_term(&lam).is_ok() && !out.contains(&lam) {
                        out.push(lam);
                    }
                }
            }
        }
        // Guarded generalized 1-quantifier induction over `(b_a, b_b)`.
        // Filter oldest/original stripped hypotheses FIRST before `.take(6)` so newer
        // closed `CutLemma`s never shadow the stripped goal guards!
        if bound_sets.len() >= 2 && out.len() < 14 {
            let ba = CanonicalTerm::Bound(bound_sets[0]);
            let bb = CanonicalTerm::Bound(bound_sets[1]);
            for ht in ctx
                .hypotheses()
                .iter()
                .rev()
                .map(|h| h.term())
                .filter(|ht| {
                    *ht != goal
                        && term_size_bounded(ht, 48) <= 48
                        && (contains_term(ht, &ba, 0) || contains_term(ht, &bb, 0))
                })
                .take(6)
            {
                if out.len() >= 14 {
                    break;
                }
                let imp = CanonicalTerm::Imp(Arc::new(ht.clone()), Arc::new(goal.clone()));
                for (first, second) in [(&ba, &bb), (&bb, &ba)] {
                    if out.len() >= 14 {
                        break;
                    }
                    if let Some(p1) = build_leibniz_pred(&imp, first) {
                        let s1 = felix_core::shift_canonical(1, 0, second);
                        if let Some(p2) = build_leibniz_pred(&p1, &s1) {
                            let gen_lam = CanonicalTerm::Lam(
                                CoreType::Set,
                                Arc::new(CanonicalTerm::Forall(CoreType::Set, Arc::new(p2))),
                            );
                            if ctx.scoped_term(&gen_lam).is_ok() && !out.contains(&gen_lam) {
                                out.push(gen_lam);
                            }
                        }
                    }
                }
            }
        }
    }
}

/// Bounded directed FO equational rewrite preview for structural induction synthesis:
/// when a 1-ary structural induction axiom is present, rewrites `goal` using non-recursive
/// directed FO equalities (`∀x̄. (guards =>)? lhs = rhs` with `head(lhs)` absent from `rhs`
/// or `size(rhs) < size(lhs)`) and collects generalized induction predicate abstractions from
/// each simplified goal state (e.g. `iter(X2, addn(X1), O) = muln(X1, X2)` ->
/// `add(muln(X1, X2), O) = muln(X1, X2)` -> `λn. add(n, O) = n`).
/// Purely heuristic candidate generation; every chosen predicate replays 100% through
/// `felix-kernel` when instantiating the induction axiom (0-TCB).
pub(super) fn collect_rewritten_goal_induction_preds<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &CanonicalTerm<G>,
    embedded_premises: &[CanonicalTerm<G>],
    sorted_prem_ixs: &[(u8, usize)],
    out: &mut Vec<CanonicalTerm<G>>,
    budget: &mut BudgetTracker,
) {
    if term_size_bounded(goal, 64) > 64 {
        return;
    }
    struct FoEqRule<G> {
        m: usize,
        lhs: CanonicalTerm<G>,
        rhs: CanonicalTerm<G>,
    }
    fn term_has_global<G: PartialEq>(term: &CanonicalTerm<G>, g: &G) -> bool {
        crate::dag::any([term], |n| matches!(n, CanonicalTerm::Global(x) if x == g))
    }
    fn match_fo_pat<G: Clone + PartialEq>(
        pat: &CanonicalTerm<G>,
        tgt: &CanonicalTerm<G>,
        m: usize,
        bindings: &mut [Option<CanonicalTerm<G>>],
    ) -> bool {
        match pat {
            CanonicalTerm::Bound(i) if *i < m => {
                let slot = m - 1 - *i;
                match &bindings[slot] {
                    Some(prev) => prev == tgt,
                    None => {
                        bindings[slot] = Some(tgt.clone());
                        true
                    }
                }
            }
            CanonicalTerm::Bound(i) => {
                // Ambient binder under `m` prefix `Forall`s corresponds to outer `Bound(*i - m)`.
                matches!(tgt, CanonicalTerm::Bound(j) if *j == *i - m)
            }
            CanonicalTerm::App(pf, pa) => {
                if let CanonicalTerm::App(tf, ta) = tgt {
                    match_fo_pat(pf, tf, m, bindings) && match_fo_pat(pa, ta, m, bindings)
                } else {
                    false
                }
            }
            CanonicalTerm::Global(_)
            | CanonicalTerm::Intrinsic(_)
            | CanonicalTerm::Truth
            | CanonicalTerm::Falsum => pat == tgt,
            _ => false,
        }
    }
    fn instantiate_fo_rhs<G: Clone>(
        rhs: &CanonicalTerm<G>,
        m: usize,
        bindings: &[Option<CanonicalTerm<G>>],
    ) -> Option<CanonicalTerm<G>> {
        crate::dag::scoped_replace(rhs, 0, |node, d| {
            if let CanonicalTerm::Bound(i) = node {
                if let Some(rel) = i.checked_sub(d) {
                    if rel < m {
                        let slot = m - 1 - rel;
                        let val = bindings[slot].as_ref().ok_or(())?;
                        return Ok(Some(if d > 0 {
                            felix_core::shift_canonical(d, 0, val)
                        } else {
                            val.clone()
                        }));
                    } else {
                        // Drop the `m` eliminated prefix `Forall`s from ambient binders.
                        return Ok(Some(CanonicalTerm::Bound(*i - m)));
                    }
                }
            }
            Ok(None)
        })
    }
    fn rewrite_once<G: Clone + Ord>(
        ctx: &ProofContext<G>,
        term: &CanonicalTerm<G>,
        rules: &[FoEqRule<G>],
    ) -> Option<CanonicalTerm<G>> {
        // Top-down single rewrite step at depth 0 (outside quantifiers/lambdas).
        for rule in rules {
            let mut bindings = vec![None; rule.m];
            if match_fo_pat(&rule.lhs, term, rule.m, &mut bindings)
                && bindings.iter().all(Option::is_some)
            {
                if let Some(next) = instantiate_fo_rhs(&rule.rhs, rule.m, &bindings) {
                    if &next != term
                        && term_size_bounded(&next, 64) <= 64
                        && ctx.scoped_term(&next).is_ok()
                    {
                        return Some(next);
                    }
                }
            }
        }
        match term {
            CanonicalTerm::Eq(ty, l, r) => {
                if let Some(nl) = rewrite_once(ctx, l, rules) {
                    return Some(CanonicalTerm::Eq(ty.clone(), Arc::new(nl), r.clone()));
                }
                if let Some(nr) = rewrite_once(ctx, r, rules) {
                    return Some(CanonicalTerm::Eq(ty.clone(), l.clone(), Arc::new(nr)));
                }
                None
            }
            CanonicalTerm::App(f, a) => {
                if let Some(nf) = rewrite_once(ctx, f, rules) {
                    return Some(CanonicalTerm::App(Arc::new(nf), a.clone()));
                }
                if let Some(na) = rewrite_once(ctx, a, rules) {
                    return Some(CanonicalTerm::App(f.clone(), Arc::new(na)));
                }
                None
            }
            CanonicalTerm::Not(a) => {
                rewrite_once(ctx, a, rules).map(|na| CanonicalTerm::Not(Arc::new(na)))
            }
            CanonicalTerm::And(a, b) => {
                if let Some(na) = rewrite_once(ctx, a, rules) {
                    return Some(CanonicalTerm::And(Arc::new(na), b.clone()));
                }
                rewrite_once(ctx, b, rules)
                    .map(|nb| CanonicalTerm::And(a.clone(), Arc::new(nb)))
            }
            CanonicalTerm::Or(a, b) => {
                if let Some(na) = rewrite_once(ctx, a, rules) {
                    return Some(CanonicalTerm::Or(Arc::new(na), b.clone()));
                }
                rewrite_once(ctx, b, rules)
                    .map(|nb| CanonicalTerm::Or(a.clone(), Arc::new(nb)))
            }
            CanonicalTerm::Imp(a, b) => {
                if let Some(na) = rewrite_once(ctx, a, rules) {
                    return Some(CanonicalTerm::Imp(Arc::new(na), b.clone()));
                }
                rewrite_once(ctx, b, rules)
                    .map(|nb| CanonicalTerm::Imp(a.clone(), Arc::new(nb)))
            }
            _ => None,
        }
    }

    let mut rules: Vec<FoEqRule<G>> = Vec::new();
    let mut credit = 0usize;
    let formula_iter = ctx
        .hypotheses()
        .iter()
        .map(|h| h.term())
        .chain(
            sorted_prem_ixs
                .iter()
                .take(64)
                .map(|&(_, ix)| &embedded_premises[ix]),
        );
    for formula in formula_iter {
        if rules.len() >= 32 || !budget.prepay(1, &mut credit) {
            break;
        }
        let mut m = 0usize;
        let mut cur = formula;
        let mut steps = 0usize;
        while steps < 10 {
            steps += 1;
            match cur {
                CanonicalTerm::Forall(CoreType::Set, b) if m < 4 => {
                    m += 1;
                    cur = b.as_ref();
                }
                CanonicalTerm::Imp(ant, b)
                    if matches!(
                        ant.as_ref(),
                        CanonicalTerm::App(h, arg)
                            if matches!(h.application_spine().0, CanonicalTerm::Global(_))
                                && matches!(arg.as_ref(), CanonicalTerm::Bound(bi) if *bi < m)
                    ) =>
                {
                    cur = b.as_ref();
                }
                _ => break,
            }
        }
        if m == 0 {
            continue;
        }
        let CanonicalTerm::Eq(CoreType::Set, l, r) = cur else {
            continue;
        };
        if !matches!(l.as_ref(), CanonicalTerm::App(_, _)) {
            continue;
        }
        let CanonicalTerm::Global(lh) = l.application_spine().0 else {
            continue;
        };
        let lsz = term_size_bounded(l, 25);
        let rsz = term_size_bounded(r, 25);
        if lsz > 24 || rsz > 24 {
            continue;
        }
        // Require every variable in `r` to be bound by `l`, and ensure strict size drop or
        // non-recursive unfolding (`lh` absent from `r` with bounded growth) so rewriting terminates.
        let mut l_used = vec![false; m];
        let mut r_used = vec![false; m];
        if !triggers::collect_prefix_slots(l, m, 0, &mut l_used)
            || !triggers::collect_prefix_slots(r, m, 0, &mut r_used)
        {
            continue;
        }
        if !l_used.iter().all(|&u| u) || r_used.iter().zip(l_used.iter()).any(|(&ru, &lu)| ru && !lu) {
            continue;
        }
        if rsz < lsz || (!term_has_global(r, lh) && rsz <= lsz + 2) {
            rules.push(FoEqRule {
                m,
                lhs: l.as_ref().clone(),
                rhs: r.as_ref().clone(),
            });
        }
    }
    if rules.is_empty() {
        return;
    }

    let mut cur = goal.clone();
    let mut visited: BTreeSet<CanonicalTerm<G>> = BTreeSet::new();
    visited.insert(cur.clone());
    let mut states: Vec<CanonicalTerm<G>> = Vec::new();
    for _ in 0..8 {
        if !budget.prepay(rules.len().max(2), &mut credit) {
            break;
        }
        let Some(next) = rewrite_once(ctx, &cur, &rules) else {
            break;
        };
        if !visited.insert(next.clone()) {
            break;
        }
        if !matches!(&next, CanonicalTerm::Eq(_, l, r) if l == r) {
            states.push(next.clone());
        }
        cur = next;
    }
    // Extract up to 2 induction predicate abstractions from the most-simplified states first,
    // inserting them at the FRONT (indices 0..2) so `type_directed`'s `take(3)` always tries
    // simplified/generalized induction lemmas (e.g. `λn. add(n, O) = n`) while preserving
    // original goal abstractions within `take(3)` and Tier-1's `td_cap`.
    let mut extra: Vec<CanonicalTerm<G>> = Vec::new();
    for st in states.iter().rev().take(4) {
        let mut st_lams: Vec<CanonicalTerm<G>> = Vec::new();
        collect_goal_pred_abstractions(ctx, st, &mut st_lams);
        for lam in st_lams {
            if !out.contains(&lam) && !extra.contains(&lam) {
                extra.push(lam);
                if extra.len() >= 2 {
                    break;
                }
            }
        }
        if extra.len() >= 2 {
            break;
        }
    }
    if !extra.is_empty() {
        let prev = std::mem::take(out);
        out.extend(extra);
        for lam in prev {
            if !out.contains(&lam) {
                out.push(lam);
            }
        }
    }
}

/// Detect 1-ary structural induction axioms (`∀P:($i>$o). base & step ... => ∀n:$i. (g(n) =>) P @ n`)
/// and synthesize their canonical constructor-exhaustion (`CASES` / nchotomy) predicate
/// `λx:$i. (x = c_base) ∨ (∃y_1..y_r:$i. (guards(ȳ) ∧) x = ctor(ȳ))`.
/// Purely syntactic (zero hardcoded symbol names) and 100% 0-TCB: instantiating the induction
/// axiom with this predicate proves `∀n. n = 0 ∨ ∃k. n = SUC(k)` (or list/option/tree cases)
/// directly from the problem's own induction axiom!
pub(super) fn collect_induction_exhaustion_preds<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    ho_axioms: &[HoAxiom<G>],
    embedded_premises: &[CanonicalTerm<G>],
    out: &mut Vec<CanonicalTerm<G>>,
) {
    let set_to_prop = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let mut added = 0usize;
    for ax in ho_axioms {
        if added >= 3 {
            break;
        }
        if ax.prefix_types.len() != 1 || ax.prefix_types[0] != set_to_prop {
            continue;
        }
        let formula = match ax.source {
            FactRef::Premise(ix) => embedded_premises.get(ix),
            FactRef::HypFromBottom(bix) => {
                let len = ctx.hypotheses().len();
                (bix < len).then(|| ctx.hypotheses()[len - 1 - bix].term())
            }
        };
        let Some(CanonicalTerm::Forall(_, body)) = formula else {
            continue;
        };
        // Peel curried `Imp(prem, rest)` branches to collect induction hypotheses + conclusion.
        let mut branch_roots: Vec<&CanonicalTerm<G>> = Vec::new();
        let mut cur = body.as_ref();
        while let CanonicalTerm::Imp(ant, rest) = cur {
            if branch_roots.len() >= 4 {
                break;
            }
            branch_roots.push(ant.as_ref());
            cur = rest.as_ref();
        }
        if branch_roots.is_empty() {
            continue;
        }
        // Verify conclusion has shape `∀n:$i. (g(n) =>) P @ n` (where `P = Bound(1)`, `n = Bound(0)`).
        let concl_ok = match cur {
            CanonicalTerm::Forall(CoreType::Set, cb) => {
                let mut inner = cb.as_ref();
                if let CanonicalTerm::Imp(_, rest) = inner {
                    inner = rest.as_ref();
                }
                matches!(
                    inner,
                    CanonicalTerm::App(f, a)
                        if matches!(f.as_ref(), CanonicalTerm::Bound(1))
                            && matches!(a.as_ref(), CanonicalTerm::Bound(0))
                )
            }
            _ => false,
        };
        if !concl_ok {
            continue;
        }
        // Flatten top-level conjunctions in `branch_roots` into individual constructor branches.
        let mut branches: Vec<&CanonicalTerm<G>> = Vec::new();
        let mut bstack: Vec<(&CanonicalTerm<G>, usize)> =
            branch_roots.into_iter().rev().map(|b| (b, 0)).collect();
        while let Some((node, d)) = bstack.pop() {
            if d < 3 {
                if let Some((_, a, b)) = extract_conj(node) {
                    bstack.push((b, d + 1));
                    bstack.push((a, d + 1));
                    continue;
                }
            }
            branches.push(node);
        }
        if branches.len() < 2 || branches.len() > 4 {
            continue;
        }
        // Parse each branch into a disjunct under `λx:$i.` (`x = Bound(0)` at branch top):
        // - Base branch: `P @ c_0` (no `P` inside `c_0`) -> `Bound(0) = c_0_in_ctx`
        // - Step branch: `∀y_1..y_r:$i` interleaved with `g(y)` and `P @ y` concluding `P @ ctor(ȳ)`
        //   -> `∃y_1..y_r:$i. (guards(ȳ) ∧) (Bound(r) = ctor(ȳ))`
        let mut disjuncts: Vec<CanonicalTerm<G>> = Vec::new();
        let mut has_base = false;
        let mut has_step = false;
        let mut all_valid = true;
        for br in branches {
            let mut r = 0usize;
            let mut guards: Vec<(usize, &CanonicalTerm<G>)> = Vec::new();
            let mut bcur = br;
            let mut steps = 0usize;
            while steps < 10 {
                steps += 1;
                match bcur {
                    CanonicalTerm::Forall(CoreType::Set, next) if r < 3 => {
                        r += 1;
                        bcur = next.as_ref();
                    }
                    CanonicalTerm::Imp(ant, next) => {
                        // Record non-`P` guard conjuncts (flattening uncurried `(g(y) & P(y))`
                        // antecedents while skipping induction hypotheses mentioning `P = Bound(r)`).
                        let mut gstack = vec![(ant.as_ref(), 0usize)];
                        while let Some((gnode, gd)) = gstack.pop() {
                            if gd < 2 {
                                if let Some((_, ga, gb)) = extract_conj(gnode) {
                                    gstack.push((gb, gd + 1));
                                    gstack.push((ga, gd + 1));
                                    continue;
                                }
                            }
                            if term_size_bounded(gnode, 24) <= 24 && !has_free_bound(gnode, r) {
                                guards.push((r, gnode));
                            }
                        }
                        bcur = next.as_ref();
                    }
                    _ => break,
                }
            }
            // Expect terminal `P @ ctor_term` where `P = Bound(r)` and `ctor_term` does not mention `P`.
            let CanonicalTerm::App(pf_head, ctor_term) = bcur else {
                all_valid = false;
                break;
            };
            if !matches!(pf_head.as_ref(), CanonicalTerm::Bound(pi) if *pi == r)
                || term_size_bounded(ctor_term, 32) > 32
                || has_free_bound(ctor_term, r)
            {
                all_valid = false;
                break;
            }
            // Remap `ctor_term` (living at `[y_r-1..y_0, P, ambient...]`) to live at
            // `[y_r-1..y_0, x, ambient...]` — notice `P` is at index `r` and `x` is ALSO at
            // index `r` (identical de Bruijn layout since `ctor_term` does not mention `P`!!)!
            let mut eq_body = CanonicalTerm::Eq(
                CoreType::Set,
                Arc::new(CanonicalTerm::Bound(r)),
                ctor_term.clone(),
            );
            // Attach guards (shifted from their binder depth `g_d` up to `r`) as conjuncts.
            for &(g_d, g_term) in guards.iter().rev() {
                let g_at_r = if g_d == r {
                    g_term.clone()
                } else {
                    felix_core::shift_canonical(r - g_d, 0, g_term)
                };
                eq_body = CanonicalTerm::And(Arc::new(g_at_r), Arc::new(eq_body));
            }
            for _ in 0..r {
                eq_body = CanonicalTerm::Exists(CoreType::Set, Arc::new(eq_body));
            }
            if r == 0 {
                has_base = true;
            } else {
                has_step = true;
            }
            disjuncts.push(eq_body);
        }
        if !all_valid || !has_base || !has_step || disjuncts.len() < 2 {
            continue;
        }
        let mut iter = disjuncts.into_iter().rev();
        let mut disj = iter.next().unwrap();
        for d in iter {
            disj = CanonicalTerm::Or(Arc::new(d), Arc::new(disj));
        }
        let cases_lam = CanonicalTerm::Lam(CoreType::Set, Arc::new(disj));
        if ctx.scoped_term(&cases_lam).is_ok() && !out.contains(&cases_lam) {
            out.push(cases_lam);
            added += 1;
        }
    }
}

/// Synthesize guarded 1-ary `Set -> Prop` induction predicates `λx:Set. (G => goal)[c := x]`
/// from compact quantifier-free SInE-connected premises `G` sharing an atomic `Set` constant
/// `c` with `goal` (e.g. Isabelle Sledgehammer theorems where assumptions `conj_0: finite A` or
/// `conj_0: ¬(m < n)` are emitted as ground premises rather than `Imp` hypotheses!).
pub(super) fn collect_ground_premise_guarded_preds<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &CanonicalTerm<G>,
    embedded_premises: &[CanonicalTerm<G>],
    sorted_prem_ixs: &[(u8, usize)],
    out: &mut Vec<CanonicalTerm<G>>,
    budget: &mut BudgetTracker,
) {
    if out.len() >= 14 || term_size_bounded(goal, 64) > 64 {
        return;
    }
    let mut set_terms = BTreeSet::new();
    collect_small_set_terms(ctx, goal, 0, &mut set_terms);
    let global_sets: Vec<CanonicalTerm<G>> = set_terms
        .into_iter()
        .filter(|t| matches!(t, CanonicalTerm::Global(_)))
        .take(3)
        .collect();
    if global_sets.is_empty() {
        return;
    }
    let mut credit = 0usize;
    let mut guards: Vec<&CanonicalTerm<G>> = Vec::new();
    let mut rel_guards: Vec<&CanonicalTerm<G>> = Vec::new();
    let mut unary_sort_guards: Vec<(&CanonicalTerm<G>, &CanonicalTerm<G>)> = Vec::new();
    let is_qf_formula = |p: &CanonicalTerm<G>| -> bool {
        !crate::dag::any([p], |n| {
            matches!(
                n,
                CanonicalTerm::Forall(..) | CanonicalTerm::Exists(..) | CanonicalTerm::Lam(..)
            )
        })
    };
    for &(_, ix) in sorted_prem_ixs.iter().take(64) {
        if !budget.prepay(1, &mut credit) {
            break;
        }
        let p = &embedded_premises[ix];
        if p == goal || term_size_bounded(p, 48) > 48 || !is_qf_formula(p) {
            continue;
        }
        // Record compact unary sort guards `g_s @ c` (e.g. `g_s0 @ v_A__`) separately so
        // universally generalized induction predicates `λx. ∀y. g_s(y) => G(y, x) => goal(y)`
        // preserve monomorphic sort guards on `y` without starving multi-constant relation
        // premises (`A <= B`) in `rel_guards`!
        let mut is_unary_goal_guard = false;
        if let CanonicalTerm::App(gh, ga) = p {
            if matches!(gh.as_ref(), CanonicalTerm::Global(_))
                && matches!(ga.as_ref(), CanonicalTerm::Global(_))
                && global_sets.contains(ga.as_ref())
            {
                is_unary_goal_guard = true;
                if unary_sort_guards.len() < 6 {
                    unary_sort_guards.push((gh.as_ref(), ga.as_ref()));
                }
            }
        }
        if global_sets.iter().any(|c| contains_term(p, c, 0)) {
            if !is_unary_goal_guard && rel_guards.len() < 6 {
                rel_guards.push(p);
            }
            if guards.len() < 6 {
                guards.push(p);
            }
        }
    }
    if guards.is_empty() && rel_guards.is_empty() {
        return;
    }
    // 1. Ground-premise universally generalized induction predicates (e.g. Isabelle
    //    `Finite_Set.rev_finite_subset`: `conj_1: A <= B`, `guard: g_s0(A)`, `goal: finite A`
    //    -> `λx. ∀y. g_s0(y) => ((y <= x) => finite y)`): whenever a ground guard `G` ties a
    //    goal constant `c_gen` to another ground `Set` constant `c_ind` absent from `goal`!
    for &g in &rel_guards {
        if out.len() >= 4 {
            break;
        }
        let mut g_sets = BTreeSet::new();
        collect_small_set_terms(ctx, g, 0, &mut g_sets);
        let g_globals: Vec<CanonicalTerm<G>> = g_sets
            .into_iter()
            .filter(|t| matches!(t, CanonicalTerm::Global(_)))
            .collect();
        if g_globals.len() < 2 {
            continue;
        }
        for c_gen in &global_sets {
            if !g_globals.contains(c_gen) {
                continue;
            }
            for c_ind in &g_globals {
                if out.len() >= 4 || c_ind == c_gen || global_sets.contains(c_ind) {
                    continue;
                }
                let base_imp = CanonicalTerm::Imp(Arc::new(g.clone()), Arc::new(goal.clone()));
                // Attach any matching unary sort guard `g_s @ c_gen` if distinct from `g`.
                let sort_guard = unary_sort_guards
                    .iter()
                    .find(|&&(gh, ga)| {
                        ga == c_gen
                            && !matches!(g, CanonicalTerm::App(h, a) if h.as_ref() == gh && a.as_ref() == ga)
                    })
                    .map(|&(gh, ga)| {
                        CanonicalTerm::App(Arc::new(gh.clone()), Arc::new(ga.clone()))
                    });
                let wrapped = if let Some(sg) = sort_guard {
                    CanonicalTerm::Imp(Arc::new(sg), Arc::new(base_imp.clone()))
                } else {
                    base_imp.clone()
                };
                for body_src in [&wrapped, &base_imp] {
                    if out.len() >= 4 {
                        break;
                    }
                    if let Some(p1) = build_leibniz_pred(body_src, c_ind) {
                        let c_gen_s1 = felix_core::shift_canonical(1, 0, c_gen);
                        if let Some(p2) = build_leibniz_pred(&p1, &c_gen_s1) {
                            let lam = CanonicalTerm::Lam(
                                CoreType::Set,
                                Arc::new(CanonicalTerm::Forall(CoreType::Set, Arc::new(p2))),
                            );
                            if ctx.scoped_term(&lam).is_ok() && !out.contains(&lam) {
                                out.push(lam);
                            }
                        }
                    }
                }
            }
        }
    }
    // 2. Direct single-constant guarded induction predicates `λx. (G => goal)[c := x]`.
    for c in &global_sets {
        for &g in rel_guards.iter().chain(guards.iter()) {
            if out.len() >= 14 {
                return;
            }
            if !contains_term(g, c, 0) {
                continue;
            }
            let imp = CanonicalTerm::Imp(Arc::new(g.clone()), Arc::new(goal.clone()));
            if let Some(body) = build_leibniz_pred(&imp, c) {
                let lam = CanonicalTerm::Lam(CoreType::Set, Arc::new(body));
                if ctx.scoped_term(&lam).is_ok() && !out.contains(&lam) {
                    out.push(lam);
                }
            }
        }
    }
}

/// Synthesize multi-binder universally generalized induction predicates
/// (`λx:Set. ∀y:Set. (g(y) =>)? goal` and `λx:Set. ∀y:Set. ∀z:Set. (g(y) =>)? (g(z) =>)? goal`)
/// ordered outermost-binder-first (so `m` in `∀m n p.` is inducted before `n` and `p`, e.g.
/// HOL4 `SUB_RIGHT_EQ`!). Called ONLY when an induction schema is present so non-inductive
/// problems incur zero slot displacement.
pub(super) fn collect_generalized_induction_preds<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &CanonicalTerm<G>,
    out: &mut Vec<CanonicalTerm<G>>,
) {
    if term_size_bounded(goal, 128) > 128 {
        return;
    }
    let mut set_terms = BTreeSet::new();
    collect_small_set_terms(ctx, goal, 0, &mut set_terms);
    let mut bound_sets: Vec<usize> = set_terms
        .into_iter()
        .filter_map(|t| match t {
            CanonicalTerm::Bound(i) => Some(i),
            _ => None,
        })
        .collect();
    if bound_sets.len() < 2 {
        return;
    }
    // Descending De Bruijn index = outermost `∀` binder first!
    bound_sets.sort_unstable_by(|a, b| b.cmp(a));
    bound_sets.truncate(3);

    // Collect compact unary sort guard `g(Bound(b))` for each ambient binder if present in hyps.
    let find_binder_guard = |bi: usize| -> Option<CanonicalTerm<G>> {
        ctx.hypotheses()
            .iter()
            .rev()
            .find_map(|h| match h.term() {
                CanonicalTerm::App(gh, ga)
                    if matches!(gh.as_ref(), CanonicalTerm::Global(_))
                        && matches!(ga.as_ref(), CanonicalTerm::Bound(k) if *k == bi) =>
                {
                    Some(h.term().clone())
                }
                _ => None,
            })
    };

    // 1. 3-binder full universal generalization (`λx. ∀y. ∀z. (g(y) =>)? (g(z) =>)? goal`)
    //    for ternary arithmetic/list goals like `∀m n p. (m - n = p) <=> ...`!
    if bound_sets.len() == 3 {
        for &(i, j, k) in &[(0usize, 1usize, 2usize), (1, 0, 2), (2, 0, 1)] {
            if out.len() >= 4 {
                break;
            }
            let b_ind = CanonicalTerm::Bound(bound_sets[i]);
            let b_y = CanonicalTerm::Bound(bound_sets[j]);
            let b_z = CanonicalTerm::Bound(bound_sets[k]);
            let mut body = goal.clone();
            if let Some(gz) = find_binder_guard(bound_sets[k]) {
                body = CanonicalTerm::Imp(Arc::new(gz), Arc::new(body));
            }
            if let Some(gy) = find_binder_guard(bound_sets[j]) {
                body = CanonicalTerm::Imp(Arc::new(gy), Arc::new(body));
            }
            if let Some(p1) = build_leibniz_pred(&body, &b_ind) {
                let by_s1 = felix_core::shift_canonical(1, 0, &b_y);
                if let Some(p2) = build_leibniz_pred(&p1, &by_s1) {
                    let bz_s2 = felix_core::shift_canonical(2, 0, &b_z);
                    if let Some(p3) = build_leibniz_pred(&p2, &bz_s2) {
                        let lam = CanonicalTerm::Lam(
                            CoreType::Set,
                            Arc::new(CanonicalTerm::Forall(
                                CoreType::Set,
                                Arc::new(CanonicalTerm::Forall(CoreType::Set, Arc::new(p3))),
                            )),
                        );
                        if ctx.scoped_term(&lam).is_ok() && !out.contains(&lam) {
                            out.push(lam);
                        }
                    }
                }
            }
        }
    }

    // 2. 2-binder universal generalization (`λx. ∀y. (g(y) =>)? goal`) outermost-first.
    for i in 0..bound_sets.len() {
        for j in 0..bound_sets.len() {
            if i == j || out.len() >= 6 {
                continue;
            }
            let b_ind = CanonicalTerm::Bound(bound_sets[i]);
            let b_y = CanonicalTerm::Bound(bound_sets[j]);
            let mut body = goal.clone();
            if let Some(gy) = find_binder_guard(bound_sets[j]) {
                body = CanonicalTerm::Imp(Arc::new(gy), Arc::new(body));
            }
            if let Some(p1) = build_leibniz_pred(&body, &b_ind) {
                let by_s1 = felix_core::shift_canonical(1, 0, &b_y);
                if let Some(p2) = build_leibniz_pred(&p1, &by_s1) {
                    let lam = CanonicalTerm::Lam(
                        CoreType::Set,
                        Arc::new(CanonicalTerm::Forall(CoreType::Set, Arc::new(p2))),
                    );
                    if ctx.scoped_term(&lam).is_ok() && !out.contains(&lam) {
                        out.push(lam);
                    }
                }
            }
        }
    }
}

/// Abstract pairs of atomic `Set` terms `(t1, t2)` in `goal` into 2-ary relation predicates
/// `λx:Set. λy:Set. goal[t1 := x, t2 := y]` (`MSC021^5`, `SYO275^5`), plus guarded 2-ary
/// induction predicates `λx:Set. λy:Set. (H => goal)[t1 := x, t2 := y]` from compact local
/// hypotheses and quantifier-free SInE-connected premises `H` mentioning both `t1` and `t2`
/// (e.g. Isabelle `Nat.diff_induct` with `conj_0: ¬(m < n)`).
pub(super) fn collect_goal_rel_abstractions_with_guards<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &CanonicalTerm<G>,
    embedded_premises: &[CanonicalTerm<G>],
    sorted_prem_ixs: &[(u8, usize)],
    out: &mut Vec<CanonicalTerm<G>>,
    budget: &mut BudgetTracker,
) {
    let mut set_terms = BTreeSet::new();
    collect_small_set_terms(ctx, goal, 0, &mut set_terms);
    let atomic_sets: Vec<CanonicalTerm<G>> = set_terms
        .into_iter()
        .filter(|t| {
            matches!(
                t,
                CanonicalTerm::Bound(_) | CanonicalTerm::Global(_) | CanonicalTerm::Intrinsic(_)
            )
        })
        .take(4)
        .collect();
    // Collect compact quantifier-free guard facts (local hypotheses first, then SInE-sorted
    // ground premises) that share at least 2 goal `Set` atoms, for guarded 2-ary induction!
    let mut guards: Vec<&CanonicalTerm<G>> = Vec::new();
    if atomic_sets.len() >= 2 && term_size_bounded(goal, 64) <= 64 {
        let mut credit = 0usize;
        let is_qf_guard = |t: &CanonicalTerm<G>| -> bool {
            t != goal
                && term_size_bounded(t, 48) <= 48
                && !crate::dag::any([t], |n| {
                    matches!(
                        n,
                        CanonicalTerm::Forall(..)
                            | CanonicalTerm::Exists(..)
                            | CanonicalTerm::Lam(..)
                    )
                })
        };
        for h in ctx.hypotheses().iter().rev().take(16) {
            if guards.len() >= 3 || !budget.prepay(1, &mut credit) {
                break;
            }
            let ht = h.term();
            if is_qf_guard(ht)
                && atomic_sets
                    .iter()
                    .filter(|a| contains_term(ht, a, 0))
                    .count()
                    >= 2
            {
                guards.push(ht);
            }
        }
        for &(_, ix) in sorted_prem_ixs.iter().take(64) {
            if guards.len() >= 4 || !budget.prepay(1, &mut credit) {
                break;
            }
            let pt = &embedded_premises[ix];
            if is_qf_guard(pt)
                && atomic_sets
                    .iter()
                    .filter(|a| contains_term(pt, a, 0))
                    .count()
                    >= 2
            {
                guards.push(pt);
            }
        }
    }
    // Emit guarded 2-ary induction predicates FIRST (up to 4) when a ground guard ties two
    // goal atoms together, followed by unguarded 2-ary goal abstractions (up to 4 more).
    for &g in &guards {
        for i in 0..atomic_sets.len() {
            for j in 0..atomic_sets.len() {
                if i == j || out.len() >= 4 {
                    continue;
                }
                if !contains_term(g, &atomic_sets[i], 0) || !contains_term(g, &atomic_sets[j], 0) {
                    continue;
                }
                let imp = CanonicalTerm::Imp(Arc::new(g.clone()), Arc::new(goal.clone()));
                if let Some(p1) = build_leibniz_pred(&imp, &atomic_sets[i]) {
                    let t2_s1 = felix_core::shift_canonical(1, 0, &atomic_sets[j]);
                    if let Some(p2) = build_leibniz_pred(&p1, &t2_s1) {
                        let rel = CanonicalTerm::Lam(
                            CoreType::Set,
                            Arc::new(CanonicalTerm::Lam(CoreType::Set, Arc::new(p2))),
                        );
                        if ctx.scoped_term(&rel).is_ok() && !out.contains(&rel) {
                            out.push(rel);
                        }
                    }
                }
            }
        }
    }
    let unguarded_cap = out.len() + 4;
    for i in 0..atomic_sets.len() {
        for j in 0..atomic_sets.len() {
            if i == j || out.len() >= unguarded_cap {
                continue;
            }
            if let Some(p1) = build_leibniz_pred(goal, &atomic_sets[i]) {
                let t2_s1 = felix_core::shift_canonical(1, 0, &atomic_sets[j]);
                if let Some(p2) = build_leibniz_pred(&p1, &t2_s1) {
                    let rel = CanonicalTerm::Lam(
                        CoreType::Set,
                        Arc::new(CanonicalTerm::Lam(CoreType::Set, Arc::new(p2))),
                    );
                    if ctx.scoped_term(&rel).is_ok() && !out.contains(&rel) {
                        out.push(rel);
                    }
                }
            }
        }
    }
}

/// Generalize predicate synthesis beyond `CoreType::Set`:
/// 1. For any needed unary predicate type `T -> Prop` (`T != Set`, e.g., `((($i>$o)>$o)>$o)`
///    in Church/set-theoretic Peano induction like `SEV291^5`), abstract `goal` over ambient
///    binders / constants of type `T`, plus synthesize positive diagonals `λx:T. R @ x @ x`
///    and existential projections `λx:T. ∃y:T. R @ x @ y` from binary relations `R : T -> T -> Prop`.
/// 2. For any needed `T -> Prop` (including `Set -> Prop`), abstract compact local hypotheses
///    `∀x:T. body(x)` into `λx:T. body(x)` and guarded goals `H => goal` sharing an ambient
///    binder `b : T` into `λx:T. H[b := x] => goal[b := x]` (unlocks `vtoclgaf` & guarded induction!).
pub(super) fn collect_higher_and_hyp_pred_abstractions<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &CanonicalTerm<G>,
    needed_ho_tys: &BTreeSet<CoreType>,
    by_ty: &mut TyCandMap<G>,
) {
    for pred_ty in needed_ho_tys {
        let CoreType::Arrow(dom, cod) = pred_ty else {
            continue;
        };
        if **cod != CoreType::Prop {
            continue;
        }
        let dom_ty = dom.as_ref();
        let mut extra: Vec<CanonicalTerm<G>> = Vec::new();

        // 1. Non-`Set` goal predicate abstraction + binary relation diagonal/existential lifts.
        if *dom_ty != CoreType::Set {
            let mut dom_atoms: Vec<CanonicalTerm<G>> = Vec::new();
            for (idx, ty) in crate::engines::patterns::outer_bindings(ctx.types()) {
                if ty == dom_ty {
                    let b = CanonicalTerm::Bound(idx);
                    if contains_term(goal, &b, 0) && !dom_atoms.contains(&b) {
                        dom_atoms.push(b);
                        if dom_atoms.len() >= 4 {
                            break;
                        }
                    }
                }
            }
            if let Some(cands) = by_ty.get(dom_ty) {
                for c in cands {
                    if dom_atoms.len() >= 4 {
                        break;
                    }
                    if matches!(c, CanonicalTerm::Global(_))
                        && contains_term(goal, c, 0)
                        && !dom_atoms.contains(c)
                    {
                        dom_atoms.push(c.clone());
                    }
                }
            }
            for t in &dom_atoms {
                if let Some(pred_body) = build_leibniz_pred(goal, t) {
                    let lam = CanonicalTerm::Lam(dom_ty.clone(), Arc::new(pred_body));
                    if ctx.scoped_term(&lam).is_ok() && !extra.contains(&lam) {
                        extra.push(lam);
                    }
                }
            }
            let rel_ty = CoreType::Arrow(Arc::new(dom_ty.clone()), Arc::new(pred_ty.clone()));
            if let Some(rels) = by_ty.get(&rel_ty) {
                for r in rels.iter().take(3) {
                    let r_s1 = felix_core::shift_canonical(1, 0, r);
                    let diag = CanonicalTerm::Lam(
                        dom_ty.clone(),
                        Arc::new(CanonicalTerm::App(
                            Arc::new(CanonicalTerm::App(
                                Arc::new(r_s1),
                                Arc::new(CanonicalTerm::Bound(0)),
                            )),
                            Arc::new(CanonicalTerm::Bound(0)),
                        )),
                    );
                    if ctx.scoped_term(&diag).is_ok() && !extra.contains(&diag) {
                        extra.push(diag);
                    }
                    let r_s2 = felix_core::shift_canonical(2, 0, r);
                    let ex_proj = CanonicalTerm::Lam(
                        dom_ty.clone(),
                        Arc::new(CanonicalTerm::Exists(
                            dom_ty.clone(),
                            Arc::new(CanonicalTerm::App(
                                Arc::new(CanonicalTerm::App(
                                    Arc::new(r_s2),
                                    Arc::new(CanonicalTerm::Bound(1)),
                                )),
                                Arc::new(CanonicalTerm::Bound(0)),
                            )),
                        )),
                    );
                    if ctx.scoped_term(&ex_proj).is_ok() && !extra.contains(&ex_proj) {
                        extra.push(ex_proj);
                    }
                }
            }
        }

        // 2. Local universally quantified hypothesis bodies `∀x:T. body(x)` -> `λx:T. body(x)`.
        let mut hyp_lams = 0usize;
        for h in ctx.hypotheses() {
            if hyp_lams >= 4 {
                break;
            }
            if let CanonicalTerm::Forall(ty, body) = h.term() {
                if ty == dom_ty && term_size_bounded(body, 64) <= 64 {
                    let lam = CanonicalTerm::Lam(dom_ty.clone(), body.clone());
                    if ctx.scoped_term(&lam).is_ok() && !extra.contains(&lam) {
                        extra.push(lam);
                        hyp_lams += 1;
                    }
                }
            }
        }

        // 3. Guarded goal abstractions `λx:T. H[b := x] => goal[b := x]` for ambient `b : T`.
        if term_size_bounded(goal, 48) <= 48 {
            let mut guarded_lams = 0usize;
            for (idx, ty) in crate::engines::patterns::outer_bindings(ctx.types()) {
                if guarded_lams >= 4 {
                    break;
                }
                if ty != dom_ty {
                    continue;
                }
                let b = CanonicalTerm::Bound(idx);
                if !contains_term(goal, &b, 0) {
                    continue;
                }
                for h in ctx.hypotheses() {
                    if guarded_lams >= 4 {
                        break;
                    }
                    if term_size_bounded(h.term(), 48) <= 48 && contains_term(h.term(), &b, 0) {
                        let imp = CanonicalTerm::Imp(
                            Arc::new(h.term().clone()),
                            Arc::new(goal.clone()),
                        );
                        if let Some(pred_body) = build_leibniz_pred(&imp, &b) {
                            let lam = CanonicalTerm::Lam(dom_ty.clone(), Arc::new(pred_body));
                            if ctx.scoped_term(&lam).is_ok() && !extra.contains(&lam) {
                                extra.push(lam);
                                guarded_lams += 1;
                            }
                        }
                    }
                }
            }
        }

        for lam in extra {
            push_ty_cand(by_ty, pred_ty.clone(), lam, 32);
        }
    }
}

pub(super) fn push_ty_cand<G: Clone + Eq>(
    by_ty: &mut TyCandMap<G>,
    ty: CoreType,
    term: CanonicalTerm<G>,
    cap: usize,
) {
    let vec = by_ty.entry(ty).or_default();
    if vec.len() < cap && !vec.contains(&term) {
        vec.push(term);
    }
}

/// Fast read-only `CoreType` inference for well-typed terms in `ctx` (walks only the left
/// application spine and returns `Prop` in O(1) for logical connectives, avoiding thousands
/// of full `ctx.scoped_term` kernel type-checks during HO candidate discovery!).
pub(super) fn infer_core_type_fast<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    mut term: &CanonicalTerm<G>,
) -> Option<CoreType> {
    // Only the function side and lambda body can affect the result.
    // Descend the spine explicitly. Ambient types stay in the context.
    let mut extra_binders: Vec<&CoreType> = Vec::new();
    let mut pending = Vec::new();
    loop {
        match term {
            CanonicalTerm::App(f, _) => {
                pending.push(None);
                term = f;
            }
            CanonicalTerm::Lam(dom, body) => {
                pending.push(Some(dom));
                extra_binders.push(dom);
                term = body;
            }
            _ => break,
        }
    }
    let mut ty = match term {
        CanonicalTerm::Bound(i) => {
            if *i < extra_binders.len() {
                Some((*extra_binders[extra_binders.len() - 1 - *i]).clone())
            } else {
                ctx.types().get(*i - extra_binders.len()).cloned()
            }
        }
        CanonicalTerm::Global(g) => ctx.global_typing().lookup(g),
        CanonicalTerm::OpaqueInteger(_) => Some(CoreType::Set),
        CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty) => Some(CoreType::Set),
        CanonicalTerm::Intrinsic(_) | CanonicalTerm::LogicalSelect(_) => {
            if extra_binders.is_empty() {
                ctx.scoped_term(term).ok().map(|sc| sc.core_type().clone())
            } else {
                None
            }
        }
        CanonicalTerm::Falsum
        | CanonicalTerm::Truth
        | CanonicalTerm::Not(_)
        | CanonicalTerm::And(_, _)
        | CanonicalTerm::Or(_, _)
        | CanonicalTerm::Imp(_, _)
        | CanonicalTerm::Eq(_, _, _)
        | CanonicalTerm::Forall(_, _)
        | CanonicalTerm::Exists(_, _) => Some(CoreType::Prop),
        CanonicalTerm::App(..) | CanonicalTerm::Lam(..) => unreachable!("spine already peeled"),
    }?;
    for step in pending.into_iter().rev() {
        ty = match step {
            Some(dom) => CoreType::arrow(dom.clone(), ty),
            None => {
                let CoreType::Arrow(_, ret) = &ty else {
                    return None;
                };
                (**ret).clone()
            }
        };
    }
    Some(ty)
}

/// Collect closed terms of every occurring `CoreType` inside `term` (living in `ctx`)
/// in priority order for type-directed HO instantiation, witness synthesis, and partial fills.
pub(super) fn collect_typed_terms<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    term: &CanonicalTerm<G>,
    depth: usize,
    by_ty: &mut TyCandMap<G>,
    budget: &mut BudgetTracker,
    credit: &mut usize,
) -> Result<(), IncompleteReason> {
    crate::dag::scoped(term, depth, |term, depth| {
        budget.prepay(1, credit).then_some(())?;

        let cand_opt: Option<std::borrow::Cow<'_, CanonicalTerm<G>>> = if depth == 0 {
            if term_size_bounded(term, 97) <= 96 {
                Some(std::borrow::Cow::Borrowed(term))
            } else {
                None
            }
        } else if term_size_bounded(term, 97) <= 96 {
            unshift_canonical(term, depth, 0).map(std::borrow::Cow::Owned)
        } else {
            None
        };

        if let Some(cand) = cand_opt {
            if let Some(ty) = infer_core_type_fast(ctx, cand.as_ref()) {
                let bucket_full = by_ty.get(&ty).is_some_and(|v| v.len() >= 32);
                if !bucket_full {
                    let include = match &ty {
                        CoreType::Set => true,
                        CoreType::Prop => {
                            term_size_bounded(cand.as_ref(), 49) <= 48
                                && !matches!(
                                    cand.as_ref(),
                                    CanonicalTerm::Forall(_, _)
                                        | CanonicalTerm::Exists(_, _)
                                        | CanonicalTerm::And(_, _)
                                        | CanonicalTerm::Or(_, _)
                                )
                        }
                        CoreType::Arrow(_, _) => true,
                    };
                    if include {
                        push_ty_cand(by_ty, ty, cand.into_owned(), 32);
                    }
                }
            }
        }

        Some(())
    })
    .ok_or(IncompleteReason::BudgetExhausted)
}
