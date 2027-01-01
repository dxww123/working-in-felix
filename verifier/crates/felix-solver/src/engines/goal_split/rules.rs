use super::*;

#[derive(Clone, Debug)]
pub(super) enum GoalRuleKind<G> {
    UnguardedIff,
    GuardedIff {
        num_guards: usize,
    },
    GuardedHorn {
        num_guards: usize,
    },
    /// Tier-2 Comprehension-backed Structural Induction:
    /// `comp_source : ∀x̄. A ↔ (B_0 ∧ B_1)` where `B_j` matches `goal`, paired with
    /// an induction Horn rule `ind_source : ∀ȳ. G_1 → ... → G_k → A` (with a `Forall`
    /// inductive step and a fact-matched guard).
    ComprehensionInduction {
        take_right: bool,
        is_classical: bool,
        ind_source: ExtSource,
        ind_args: Vec<CanonicalTerm<G>>,
        num_guards: usize,
    },
}

#[derive(Clone, Debug)]
pub(super) struct PredDefMatch<G> {
    pub(super) source: ExtSource,
    pub(super) flipped: bool,
    pub(super) specificity: usize,
    pub(super) args: Vec<CanonicalTerm<G>>,
    pub(super) kind: GoalRuleKind<G>,
    pub(super) is_dead_end: bool,
}

/// Extract the first non-variable compound argument's spine head from a matched pattern
/// (e.g. `surj` in `in(X0, surj(X1, X2))` or `funcs` in `in(X0, funcs(X2, X1))`) so guarded
/// backchaining verifies non-self-recursion on the defining constructor rather than generic `in`.
fn pattern_secondary_head<G>(pat: &CanonicalTerm<G>, m: usize) -> Option<&CanonicalTerm<G>> {
    let (_, args) = pat.application_spine();
    for a in args {
        let (h, _) = a.application_spine();
        match h {
            CanonicalTerm::Bound(i) if *i < m => continue,
            CanonicalTerm::Global(_) | CanonicalTerm::Intrinsic(_) => return Some(h),
            _ => continue,
        }
    }
    None
}

fn fact_matches_guard<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    problem: &SolverProblem<'_, G>,
    guard_pat: &CanonicalTerm<G>,
    m: usize,
    bindings: &[Option<CanonicalTerm<G>>],
) -> Option<Vec<Option<CanonicalTerm<G>>>> {
    let try_fact = |fact: &CanonicalTerm<G>| -> Option<Vec<Option<CanonicalTerm<G>>>> {
        let mut trial = bindings.to_vec();
        if match_pred_def_pattern(guard_pat, fact, m, &mut trial) {
            Some(trial)
        } else {
            None
        }
    };
    for h in ctx.hypotheses() {
        if let Some(res) = try_fact(h.term()) {
            return Some(res);
        }
    }
    for p in problem.premises {
        let pt = p.fact.term();
        if !matches!(pt, CanonicalTerm::App(_, _) | CanonicalTerm::Global(_)) {
            continue;
        }
        if let Some(res) = try_fact(pt) {
            return Some(res);
        }
    }
    None
}

fn find_induction_horn_for_atom<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    problem: &SolverProblem<'_, G>,
    target: &CanonicalTerm<G>,
) -> Option<(ExtSource, Vec<CanonicalTerm<G>>, usize)> {
    let try_formula = |source: ExtSource,
                       formula: &CanonicalTerm<G>|
     -> Option<(ExtSource, Vec<CanonicalTerm<G>>, usize)> {
        let mut binder_types = Vec::new();
        let mut cur = formula;
        while let CanonicalTerm::Forall(ty, b) = cur {
            binder_types.push(ty.clone());
            cur = b.as_ref();
        }
        let m = binder_types.len();
        if m == 0 || m > 4 {
            return None;
        }
        let mut guards_raw: Vec<&CanonicalTerm<G>> = Vec::new();
        let mut body = cur;
        while let CanonicalTerm::Imp(h, rest) = body {
            if guards_raw.len() >= 4 {
                return None;
            }
            guards_raw.push(h.as_ref());
            body = rest.as_ref();
        }
        let k = guards_raw.len();
        if k < 2 || !matches!(body, CanonicalTerm::App(_, _)) {
            return None;
        }
        // Require a universally quantified inductive-step guard.
        if !guards_raw
            .iter()
            .any(|g| matches!(g, CanonicalTerm::Forall(_, _)))
        {
            return None;
        }
        let mut bindings = vec![None; m];
        if !match_pred_def_pattern(body, target, m, &mut bindings) {
            return None;
        }
        if bindings.iter().any(Option::is_none) {
            return None;
        }
        // Require at least one atomic guard directly satisfied by an existing hyp or premise.
        let has_fact_guard = guards_raw.iter().any(|g| {
            matches!(g, CanonicalTerm::App(_, _) | CanonicalTerm::Global(_))
                && fact_matches_guard(ctx, problem, g, m, &bindings).is_some()
        });
        if !has_fact_guard {
            return None;
        }
        let args: Vec<CanonicalTerm<G>> = bindings.into_iter().map(Option::unwrap).collect();
        for (a, ty) in args.iter().zip(binder_types.iter()) {
            if ctx
                .scoped_term(a)
                .ok()
                .is_none_or(|sc| sc.core_type() != ty)
            {
                return None;
            }
        }
        Some((source, args, k))
    };

    for (ix, h) in ctx.hypotheses().iter().enumerate() {
        if let Some(res) = try_formula(ExtSource::Hyp(ix), h.term()) {
            return Some(res);
        }
    }
    for (ix, p) in problem.premises.iter().enumerate() {
        let embedded = p.fact.term();
        if let Some(res) = try_formula(ExtSource::Premise(ix), embedded) {
            return Some(res);
        }
    }
    None
}

fn try_match_pred_def<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    source: ExtSource,
    formula: &CanonicalTerm<G>,
    goal: &CanonicalTerm<G>,
    problem: &SolverProblem<'_, G>,
    tier2: bool,
) -> Option<PredDefMatch<G>> {
    // Unfold atomic predicate application goals (`App(...)`) or nullary propositional
    // definitions (`Global(_) <=> Φ`, e.g., `LCL550/552/559+1`).
    if !matches!(goal, CanonicalTerm::App(_, _) | CanonicalTerm::Global(_)) {
        return None;
    }
    let mut binder_types = Vec::new();
    let mut cur = formula;
    while let CanonicalTerm::Forall(ty, b) = cur {
        binder_types.push(ty.clone());
        cur = b.as_ref();
    }
    let m = binder_types.len();

    let check_bound_types =
        |bindings: Vec<Option<CanonicalTerm<G>>>| -> Option<Vec<CanonicalTerm<G>>> {
            if bindings.iter().any(Option::is_none) {
                return None;
            }
            let args: Vec<CanonicalTerm<G>> = bindings.into_iter().map(Option::unwrap).collect();
            for (a, ty) in args.iter().zip(binder_types.iter()) {
                if ctx
                    .scoped_term(a)
                    .ok()
                    .is_none_or(|sc| sc.core_type() != ty)
                {
                    return None;
                }
            }
            Some(args)
        };

    let match_and_check_types = |lhs_pat: &CanonicalTerm<G>| -> Option<Vec<CanonicalTerm<G>>> {
        let mut bindings = vec![None; m];
        if !match_pred_def_pattern(lhs_pat, goal, m, &mut bindings) {
            return None;
        }
        check_bound_types(bindings)
    };

    // Case 1: Existing unguarded biconditional `∀x̄. (L =_Prop R)`.
    if let CanonicalTerm::Eq(CoreType::Prop, l, r) = cur {
        for (lhs_pat, rhs, flipped) in [
            (l.as_ref(), r.as_ref(), false),
            (r.as_ref(), l.as_ref(), true),
        ] {
            let lhs_ok = match lhs_pat {
                CanonicalTerm::App(_, _) => true,
                CanonicalTerm::Global(_) => m == 0 && lhs_pat == goal,
                _ => false,
            };
            if !lhs_ok || !is_invertible_rhs(rhs, tier2) {
                continue;
            }
            let Some(args) = match_and_check_types(lhs_pat) else {
                continue;
            };
            let specificity = pattern_nonvar_size(lhs_pat, m);
            let (head, _) = lhs_pat.application_spine();
            if specificity <= 1 && contains_head_sym(rhs, head, 0) {
                continue;
            }
            let is_dead_end = extract_conj(rhs).is_some() && {
                let mut inst = formula.clone();
                let mut ok = true;
                for a in &args {
                    if let CanonicalTerm::Forall(_, b) = &inst {
                        inst = felix_core::instantiate_canonical(a, b);
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    match &inst {
                        CanonicalTerm::Eq(CoreType::Prop, ul, ur) => {
                            let unf = if flipped { ul.as_ref() } else { ur.as_ref() };
                            unfold::unfold_introduces_dead_end_global(ctx, problem, source, unf)
                        }
                        _ => false,
                    }
                } else {
                    false
                }
            };
            return Some(PredDefMatch {
                source,
                flipped,
                specificity,
                args,
                kind: GoalRuleKind::UnguardedIff,
                is_dead_end,
            });
        }
        // Tier-2 Comprehension-backed Structural Induction:
        // If `∀x̄. A ↔ (B_0 ∧ B_1)` has a compound conjunct `B_j` matching `goal` (all vars bound),
        // and the instantiated comprehension atom `A[args]` matches a structural induction Horn
        // axiom `∀ȳ. G_1 → ... → G_k → A`, chain directly into `G_1 ∧ ... ∧ G_k` without looping!
        if tier2 && m > 0 {
            for (atom_pat, conj_side, flipped) in [
                (l.as_ref(), r.as_ref(), false),
                (r.as_ref(), l.as_ref(), true),
            ] {
                if !matches!(atom_pat, CanonicalTerm::App(_, _)) {
                    continue;
                }
                let Some((is_classical, b0, b1)) = extract_conj(conj_side) else {
                    continue;
                };
                for (cand, take_right) in [(b0, false), (b1, true)] {
                    if !matches!(cand, CanonicalTerm::App(_, _)) {
                        continue;
                    }
                    let specificity = pattern_nonvar_size(cand, m);
                    if specificity < 2 {
                        continue;
                    }
                    let Some(args) = match_and_check_types(cand) else {
                        continue;
                    };
                    // Instantiate `formula` to get `A[args]` in `ctx` space.
                    let mut inst = formula.clone();
                    let mut inst_ok = true;
                    for a in &args {
                        if let CanonicalTerm::Forall(_, b) = &inst {
                            inst = felix_core::instantiate_canonical(a, b);
                        } else {
                            inst_ok = false;
                            break;
                        }
                    }
                    if !inst_ok {
                        continue;
                    }
                    let target_atom = match &inst {
                        CanonicalTerm::Eq(CoreType::Prop, ul, ur) => {
                            if flipped {
                                ur.as_ref()
                            } else {
                                ul.as_ref()
                            }
                        }
                        _ => continue,
                    };
                    if let Some((ind_source, ind_args, num_guards)) =
                        find_induction_horn_for_atom(ctx, problem, target_atom)
                    {
                        return Some(PredDefMatch {
                            source,
                            flipped,
                            specificity,
                            args,
                            kind: GoalRuleKind::ComprehensionInduction {
                                take_right,
                                is_classical,
                                ind_source,
                                ind_args,
                                num_guards,
                            },
                            is_dead_end: false,
                        });
                    }
                }
            }
        }
        return None;
    }

    // Case 2 (Tier-2 only): Guarded biconditional `∀x̄. H_1 => ... => H_k => (L =_Prop R)`
    // or Guarded Horn intro `∀x̄. H_1 => ... => H_k => head` (`specificity >= 2`, non-recursive).
    if !tier2 {
        return None;
    }
    let mut guards_raw: Vec<&CanonicalTerm<G>> = Vec::new();
    let mut body = cur;
    while let CanonicalTerm::Imp(h, rest) = body {
        if guards_raw.len() >= 4 {
            return None;
        }
        guards_raw.push(h.as_ref());
        body = rest.as_ref();
    }
    let k = guards_raw.len();
    if k == 0 {
        return None;
    }
    if k <= 3 {
        if let CanonicalTerm::Eq(CoreType::Prop, l, r) = body {
            for (lhs_pat, rhs, flipped) in [
                (l.as_ref(), r.as_ref(), false),
                (r.as_ref(), l.as_ref(), true),
            ] {
                if !matches!(lhs_pat, CanonicalTerm::App(_, _)) {
                    continue;
                }
                let specificity = pattern_nonvar_size(lhs_pat, m);
                if specificity < 2 {
                    continue;
                }
                let Some(sub_head) = pattern_secondary_head(lhs_pat, m) else {
                    continue;
                };
                if contains_head_sym(rhs, sub_head, 0)
                    || guards_raw.iter().any(|g| contains_head_sym(g, sub_head, 0))
                {
                    continue;
                }
                let Some(args) = match_and_check_types(lhs_pat) else {
                    continue;
                };
                return Some(PredDefMatch {
                    source,
                    flipped,
                    specificity,
                    args,
                    kind: GoalRuleKind::GuardedIff { num_guards: k },
                    is_dead_end: false,
                });
            }
            return None;
        }
    }
    if matches!(body, CanonicalTerm::App(_, _)) {
        let specificity = pattern_nonvar_size(body, m);
        if specificity >= 2 {
            if let Some(sub_head) = pattern_secondary_head(body, m) {
                if !guards_raw.iter().any(|g| contains_head_sym(g, sub_head, 0)) {
                    let mut bindings = vec![None; m];
                    if match_pred_def_pattern(body, goal, m, &mut bindings) {
                        let missing = bindings.iter().filter(|b| b.is_none()).count();
                        let mut matched_guard_fact = false;
                        if missing > 0 && missing <= 2 {
                            for _ in 0..2 {
                                let before_missing =
                                    bindings.iter().filter(|b| b.is_none()).count();
                                if before_missing == 0 {
                                    break;
                                }
                                for g in &guards_raw {
                                    if matches!(
                                        g,
                                        CanonicalTerm::App(_, _) | CanonicalTerm::Global(_)
                                    ) {
                                        if let Some(next_b) =
                                            fact_matches_guard(ctx, problem, g, m, &bindings)
                                        {
                                            let after_missing =
                                                next_b.iter().filter(|b| b.is_none()).count();
                                            if after_missing < before_missing {
                                                bindings = next_b;
                                                matched_guard_fact = true;
                                                break;
                                            }
                                        }
                                    }
                                }
                                if bindings.iter().filter(|b| b.is_none()).count() == before_missing
                                {
                                    break;
                                }
                            }
                        }
                        if (guards_raw.iter().any(|g| is_invertible_rhs(g, true))
                            || matched_guard_fact)
                            && bindings.iter().all(Option::is_some)
                        {
                            if let Some(args) = check_bound_types(bindings) {
                                return Some(PredDefMatch {
                                    source,
                                    flipped: false,
                                    specificity,
                                    args,
                                    kind: GoalRuleKind::GuardedHorn { num_guards: k },
                                    is_dead_end: false,
                                });
                            }
                        }
                    }
                }
            }
        }
    }
    None
}

pub(super) fn find_best_goal_pred_def<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &CanonicalTerm<G>,
    problem: &SolverProblem<'_, G>,
    tier2: bool,
) -> Option<PredDefMatch<G>> {
    let rank = |m: &PredDefMatch<G>| {
        (
            !m.is_dead_end,
            m.specificity,
            matches!(m.kind, GoalRuleKind::UnguardedIff),
            matches!(m.kind, GoalRuleKind::GuardedIff { .. }),
            matches!(m.kind, GoalRuleKind::GuardedHorn { .. }),
        )
    };
    let mut best: Option<PredDefMatch<G>> = None;
    for (ix, h) in ctx.hypotheses().iter().enumerate() {
        if let Some(m) = try_match_pred_def(ctx, ExtSource::Hyp(ix), h.term(), goal, problem, tier2)
        {
            if best.as_ref().is_none_or(|b| rank(&m) > rank(b)) {
                best = Some(m);
            }
        }
    }
    for (ix, p) in problem.premises.iter().enumerate() {
        let embedded = p.fact.term();
        if let Some(m) =
            try_match_pred_def(ctx, ExtSource::Premise(ix), embedded, goal, problem, tier2)
        {
            if best.as_ref().is_none_or(|b| rank(&m) > rank(b)) {
                best = Some(m);
            }
        }
    }
    best
}
