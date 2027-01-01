use super::*;

/// Recursively instantiate alternating `∀x:ty. ...` and `G → ...` (including binary
/// conjunctive guards `(G_1 ∧ G_2) → ...`) prefixes of `formula` (living in `ctx`) using
/// existing local hypotheses in `ctx` until `accept(cur)` succeeds. When `goal_set_binders`
/// is non-empty, up to 1 unguarded `Set` binder in a 2-binder prefix may also be filled from
/// those goal binders (e.g. `∀x, l. list(l) => occ(x, ...)` induction hypotheses).
pub(super) fn instantiate_guarded_quant_steps<G, F>(
    ctx: &ProofContext<G>,
    formula: &CanonicalTerm<G>,
    goal_set_binders: &[usize],
    accept: &F,
) -> Option<(Vec<QuantStep<G>>, CanonicalTerm<G>)>
where
    G: Clone + Ord,
    F: Fn(&CanonicalTerm<G>) -> bool,
{
    fn dfs<G, F>(
        ctx: &ProofContext<G>,
        cur: &CanonicalTerm<G>,
        goal_set_binders: &[usize],
        steps: &mut Vec<QuantStep<G>>,
        used_hyps: &mut Vec<usize>,
        depth: usize,
        budget: &mut usize,
        accept: &F,
    ) -> Option<CanonicalTerm<G>>
    where
        G: Clone + Ord,
        F: Fn(&CanonicalTerm<G>) -> bool,
    {
        if *budget == 0 || depth > 6 {
            return None;
        }
        *budget -= 1;
        if !steps.is_empty() && accept(cur) {
            return Some(cur.clone());
        }
        match cur {
            CanonicalTerm::Imp(guard, rest) => {
                // Prefer unused local hypotheses first so `∀x. P(x) → ∀y. P(y) → ...` picks distinct terms.
                for prefer_unused in [true, false] {
                    for (h_ix, h) in ctx.hypotheses().iter().enumerate() {
                        if used_hyps.contains(&h_ix) == prefer_unused {
                            continue;
                        }
                        if h.term() == guard.as_ref() {
                            steps.push(QuantStep::Imp(h_ix));
                            used_hyps.push(h_ix);
                            if let Some(res) = dfs(
                                ctx,
                                rest,
                                goal_set_binders,
                                steps,
                                used_hyps,
                                depth + 1,
                                budget,
                                accept,
                            ) {
                                return Some(res);
                            }
                            used_hyps.pop();
                            steps.pop();
                        }
                    }
                }
                // Binary conjunctive guard `(g1 ∧ g2) → rest`: match both conjuncts against hyps.
                if let CanonicalTerm::And(g1, g2) = guard.as_ref() {
                    if let (Some(h1), Some(h2)) = (
                        ctx.hypotheses().iter().position(|h| h.term() == g1.as_ref()),
                        ctx.hypotheses().iter().position(|h| h.term() == g2.as_ref()),
                    ) {
                        steps.push(QuantStep::ImpAnd(h1, h2));
                        if let Some(res) = dfs(
                            ctx,
                            rest,
                            goal_set_binders,
                            steps,
                            used_hyps,
                            depth + 1,
                            budget,
                            accept,
                        ) {
                            return Some(res);
                        }
                        steps.pop();
                    }
                }
                None
            }
            CanonicalTerm::Forall(_, _) => {
                // Peel 1..=2 consecutive `Forall` binders whose immediate guard binds them
                // (or leaves at most 1 `Set` binder fillable from `goal_set_binders`).
                let mut binder_types: Vec<CoreType> = Vec::new();
                let mut inner = cur;
                while let CanonicalTerm::Forall(ty, b) = inner {
                    if binder_types.len() >= 2 {
                        break;
                    }
                    binder_types.push(ty.clone());
                    inner = b.as_ref();
                }
                let m = binder_types.len();
                let CanonicalTerm::Imp(first_guard, _) = inner else {
                    return None;
                };
                // Collect pattern atoms from `first_guard` (either atomic or binary `And(g1, g2)`).
                let guard_atoms: Vec<&CanonicalTerm<G>> = match first_guard.as_ref() {
                    CanonicalTerm::And(a, b) => vec![a.as_ref(), b.as_ref()],
                    other => vec![other],
                };
                let try_args = |args: Vec<CanonicalTerm<G>>,
                                steps: &mut Vec<QuantStep<G>>,
                                used_hyps: &mut Vec<usize>,
                                budget: &mut usize|
                 -> Option<CanonicalTerm<G>> {
                    let types_ok = args.iter().zip(binder_types.iter()).all(|(a, ty)| {
                        ctx.scoped_term(a)
                            .ok()
                            .is_some_and(|sc| sc.core_type() == ty)
                    });
                    if !types_ok {
                        return None;
                    }
                    let mut inst = cur.clone();
                    for a in &args {
                        if let CanonicalTerm::Forall(_, b) = &inst {
                            inst = felix_core::instantiate_canonical(a, b);
                        } else {
                            return None;
                        }
                    }
                    let saved_len = steps.len();
                    for a in args {
                        steps.push(QuantStep::Forall(a));
                    }
                    let res = dfs(
                        ctx,
                        &inst,
                        goal_set_binders,
                        steps,
                        used_hyps,
                        depth + 1,
                        budget,
                        accept,
                    );
                    if res.is_none() {
                        steps.truncate(saved_len);
                    }
                    res
                };

                for prefer_unused in [true, false] {
                    for (h_ix, h) in ctx.hypotheses().iter().enumerate() {
                        if *budget == 0 {
                            return None;
                        }
                        if used_hyps.contains(&h_ix) == prefer_unused {
                            continue;
                        }
                        let mut bindings = vec![None; m];
                        if !match_pred_def_pattern(guard_atoms[0], h.term(), m, &mut bindings) {
                            continue;
                        }
                        // If `first_guard` is `And(g1, g2)`, refine/verify against a hyp matching `g2`.
                        let mut candidate_bindings: Vec<Vec<Option<CanonicalTerm<G>>>> = Vec::new();
                        if guard_atoms.len() == 2 {
                            for h2 in ctx.hypotheses() {
                                let mut b2 = bindings.clone();
                                if match_pred_def_pattern(guard_atoms[1], h2.term(), m, &mut b2) {
                                    candidate_bindings.push(b2);
                                    if candidate_bindings.len() >= 4 {
                                        break;
                                    }
                                }
                            }
                        } else {
                            candidate_bindings.push(bindings);
                        }
                        for b in candidate_bindings {
                            let missing: Vec<usize> = b
                                .iter()
                                .enumerate()
                                .filter_map(|(i, o)| o.is_none().then_some(i))
                                .collect();
                            if missing.is_empty() {
                                let args: Vec<CanonicalTerm<G>> =
                                    b.into_iter().map(Option::unwrap).collect();
                                if let Some(res) = try_args(args, steps, used_hyps, budget) {
                                    return Some(res);
                                }
                            } else if missing.len() == 1
                                && !goal_set_binders.is_empty()
                                && binder_types[missing[0]] == CoreType::Set
                            {
                                let miss_i = missing[0];
                                for &gbi in goal_set_binders {
                                    if *budget == 0 {
                                        return None;
                                    }
                                    let mut filled = b.clone();
                                    filled[miss_i] = Some(CanonicalTerm::Bound(gbi));
                                    let args: Vec<CanonicalTerm<G>> =
                                        filled.into_iter().map(Option::unwrap).collect();
                                    if let Some(res) = try_args(args, steps, used_hyps, budget) {
                                        return Some(res);
                                    }
                                }
                            }
                        }
                    }
                }
                None
            }
            _ => None,
        }
    }

    let mut steps = Vec::new();
    let mut used = Vec::new();
    let mut budget = 48usize;
    let res = dfs(
        ctx,
        formula,
        goal_set_binders,
        &mut steps,
        &mut used,
        0,
        &mut budget,
        accept,
    )?;
    Some((steps, res))
}

pub(super) struct QuantDisjMatch<G> {
    pub(super) p_ix: usize,
    pub(super) def_match: HypDefMatch<G>,
    pub(super) take_right: bool,
    pub(super) is_classical: bool,
    pub(super) steps: Vec<QuantStep<G>>,
    pub(super) kind: DisjKind,
    pub(super) left: CanonicalTerm<G>,
    pub(super) right: CanonicalTerm<G>,
}

fn is_useful_ground_disj<G: Clone + Ord>(ctx: &ProofContext<G>, term: &CanonicalTerm<G>) -> bool {
    if extract_disj_hyp(term).is_none() {
        return false;
    }
    let mut disjs = Vec::new();
    let mut todo = vec![term];
    while let Some(node) = todo.pop() {
        if let CanonicalTerm::Or(a, b) = node {
            // Each pending subtree adds at least one occurrence.
            if disjs.len() + todo.len() + 2 > 4 {
                return false;
            }
            todo.push(b);
            todo.push(a);
        } else {
            disjs.push(node);
        }
    }
    if disjs.len() < 2 || disjs.len() > 4 {
        return false;
    }
    // Reject tautological reflexive equalities (`X = X | ...`) or already-known disjuncts!
    for d in &disjs {
        if let CanonicalTerm::Eq(_, l, r) = d {
            if l == r {
                return false;
            }
        }
        if ctx.hypotheses().iter().any(|h| h.term() == *d) {
            return false;
        }
    }
    true
}

/// Tier-2: detect a ground atomic premise `P(ā)` whose non-recursive conjunctive definition
/// yields a universally quantified guarded disjunction `∀x̄. G_1 → ... → (D_1 ∨ D_2)` whose
/// guards are all satisfied by existing local hypotheses (e.g. chain totality).
pub(super) fn find_relevant_quantified_disj<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    problem: &SolverProblem<'_, G>,
) -> Option<QuantDisjMatch<G>> {
    if ctx.hypotheses().is_empty() || problem.premises.len() > 32 {
        return None;
    }
    let defs = std::cell::OnceCell::new();
    for (p_ix, p) in problem.premises.iter().enumerate() {
        if !matches!(p.fact.term(), CanonicalTerm::App(_, _)) || gs_term_size(p.fact.term()) > 48 {
            continue;
        }
        let embedded = p.fact.term();
        let Some(m) = defs
            .get_or_init(|| Definitions::new(ctx, problem))
            .best(ctx, embedded, false, true)
        else {
            continue;
        };
        let unfolded_copy = m.unfolded.clone();
        let Some((is_classical, c0, c1)) = extract_conj(&unfolded_copy) else {
            continue;
        };
        for (conj, take_right) in [(c0, false), (c1, true)] {
            if !matches!(conj, CanonicalTerm::Forall(_, _)) {
                continue;
            }
            if let Some((steps, disj_term)) =
                instantiate_guarded_quant_steps(ctx, conj, &[], &|t| is_useful_ground_disj(ctx, t))
            {
                if let Some((kind, left, right)) = extract_disj_hyp(&disj_term) {
                    return Some(QuantDisjMatch {
                        p_ix,
                        def_match: m,
                        take_right,
                        is_classical,
                        steps,
                        kind,
                        left,
                        right,
                    });
                }
            }
        }
    }
    None
}

pub(super) struct UnfoldableDisjPremise<G> {
    pub(super) p_ix: usize,
    pub(super) def_match: HypDefMatch<G>,
    pub(super) kind: DisjKind,
    pub(super) left: CanonicalTerm<G>,
    pub(super) right: CanonicalTerm<G>,
}

/// Detect a compact ground atomic premise `P(c, ...)` sharing a non-head argument global with
/// `goal_term` that definitionally unfolds via a biconditional (`in(x, union(A, B)) <=> ...`)
/// directly into an immediate disjunction (`Or`, `ImpFalsum`, or `NotImp`).
pub(super) fn find_relevant_unfoldable_disj_premise<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal_term: &CanonicalTerm<G>,
    problem: &SolverProblem<'_, G>,
) -> Option<UnfoldableDisjPremise<G>> {
    if problem.premises.len() > 32 || !ctx.hypotheses().is_empty() {
        return None;
    }
    // Collect non-predicate-head globals appearing inside `goal_term` arguments.
    let mut goal_arg_globals: BTreeSet<G> = BTreeSet::new();
    let (_, g_args) = goal_term.application_spine();
    for a in g_args {
        collect_gs_globals(a, &mut goal_arg_globals);
    }
    if goal_arg_globals.is_empty() {
        return None;
    }
    let defs = std::cell::OnceCell::new();
    for (p_ix, p) in problem.premises.iter().enumerate() {
        if !matches!(p.fact.term(), CanonicalTerm::App(_, _)) || gs_term_size(p.fact.term()) > 32 {
            continue;
        }
        let embedded = p.fact.term();
        let (_, p_args) = embedded.application_spine();
        let mut p_arg_globals = BTreeSet::new();
        for a in p_args {
            collect_gs_globals(a, &mut p_arg_globals);
        }
        if !p_arg_globals.iter().any(|g| goal_arg_globals.contains(g)) {
            continue;
        }
        let Some(m) = defs
            .get_or_init(|| Definitions::new(ctx, problem))
            .best(ctx, embedded, true, false)
        else {
            continue;
        };
        let Some((kind, a, b)) = extract_disj_hyp(&m.unfolded) else {
            continue;
        };
        if ctx
            .hypotheses()
            .iter()
            .any(|o| *o.term() == a || *o.term() == b)
        {
            continue;
        }
        return Some(UnfoldableDisjPremise {
            p_ix,
            def_match: m,
            kind,
            left: a,
            right: b,
        });
    }
    None
}

pub(super) fn gs_term_size_bounded<G>(term: &CanonicalTerm<G>, cap: usize) -> usize {
    let mut stack = vec![term];
    let mut sz = 0usize;
    while let Some(t) = stack.pop() {
        sz += 1;
        if sz > cap {
            return sz;
        }
        match t {
            CanonicalTerm::App(a, b)
            | CanonicalTerm::And(a, b)
            | CanonicalTerm::Or(a, b)
            | CanonicalTerm::Imp(a, b)
            | CanonicalTerm::Eq(_, a, b) => {
                stack.push(a);
                stack.push(b);
            }
            CanonicalTerm::Not(a)
            | CanonicalTerm::Lam(_, a)
            | CanonicalTerm::Forall(_, a)
            | CanonicalTerm::Exists(_, a) => stack.push(a),
            _ => {}
        }
    }
    sz
}

pub(super) fn gs_term_size<G>(term: &CanonicalTerm<G>) -> usize {
    gs_term_size_bounded(term, 128)
}

fn collect_gs_globals<G: Clone + Ord>(term: &CanonicalTerm<G>, out: &mut BTreeSet<G>) {
    crate::dag::any([term], |term| {
        if let CanonicalTerm::Global(g) = term {
            out.insert(g.clone());
        }
        false
    });
}

// These two uses ask only about membership. Repeated occurrences of
// exactly the same conjunct/disjunct cannot change either predicate.
fn leaves<G>(root: &CanonicalTerm<G>, and: bool) -> Vec<&CanonicalTerm<G>> {
    let mut stack = vec![root];
    let mut seen = std::collections::HashSet::new();
    let mut result = Vec::new();
    while let Some(node) = stack.pop() {
        if !seen.insert(std::ptr::from_ref(node)) {
            continue;
        }
        match (node, and) {
            (CanonicalTerm::And(a, b), true) | (CanonicalTerm::Or(a, b), false) => {
                stack.push(b);
                stack.push(a);
            }
            _ => result.push(node),
        }
    }
    result
}

pub(super) fn find_relevant_or_premise<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal_term: &CanonicalTerm<G>,
    problem: &SolverProblem<'_, G>,
    _tier2: bool,
) -> Option<(usize, DisjKind, CanonicalTerm<G>, CanonicalTerm<G>)> {
    if problem.premises.len() > 32 {
        return None;
    }
    if !problem.premises.iter().any(|p| {
        matches!(p.fact.term(), CanonicalTerm::Or(_, _)) && gs_term_size(p.fact.term()) <= 96
    }) {
        return None;
    }
    let mut target_globals: BTreeSet<G> = BTreeSet::new();
    collect_gs_globals(goal_term, &mut target_globals);
    for h in ctx.hypotheses() {
        collect_gs_globals(h.term(), &mut target_globals);
    }
    // All imported facts are closed. The top-level conjuncts of a closed
    // conjunction remain closed under any extension of the local context.
    let known_facts: BTreeSet<_> = ctx
        .hypotheses()
        .iter()
        .map(|h| h.term())
        .chain(
            problem
                .premises
                .iter()
                .flat_map(|p| leaves(p.fact.term(), true)),
        )
        .collect();
    for (p_ix, p) in problem.premises.iter().enumerate() {
        if !matches!(p.fact.term(), CanonicalTerm::Or(_, _)) || gs_term_size(p.fact.term()) > 96 {
            continue;
        }
        let embedded = p.fact.term();
        let Some((kind, a, b)) = extract_disj_hyp(embedded) else {
            continue;
        };
        let has_either = leaves(embedded, false).into_iter().any(|d| {
            leaves(d, true)
                .into_iter()
                .all(|term| known_facts.contains(term))
        });
        if has_either {
            continue;
        }
        let mut p_globals = BTreeSet::new();
        collect_gs_globals(embedded, &mut p_globals);
        if p_globals.iter().any(|g| target_globals.contains(g)) {
            return Some((p_ix, kind, a, b));
        }
    }
    None
}

pub(super) struct CtorExhaustionMatch<G> {
    pub(super) source: ExtSource,
    pub(super) arg: CanonicalTerm<G>,
    pub(super) guard_hyp_ix: Option<usize>,
    pub(super) is_recursive: bool,
    pub(super) had_prior_split: bool,
    pub(super) kind: DisjKind,
    pub(super) left: CanonicalTerm<G>,
    pub(super) right: CanonicalTerm<G>,
}

fn has_bound_index<G>(term: &CanonicalTerm<G>, target: usize) -> bool {
    crate::dag::scoped(term, 0, |node, d| {
        if let CanonicalTerm::Bound(i) = node {
            if *i == target + d {
                return None;
            }
        }
        Some(())
    })
    .is_none()
}

/// Match a constructor-case disjunct living directly under `∀x:$i.` (`x = Bound(0)`):
/// either `x = c_0` (nullary constructor `Global`) or
/// `∃y_1..y_r:$i. (guards(ȳ) ∧)? (x = ctor(ȳ))` (`1 <= r <= 3`, `x = Bound(r)`).
fn parse_ctor_disjunct<G: Clone>(mut term: &CanonicalTerm<G>) -> Option<(G, Vec<&CanonicalTerm<G>>)> {
    let mut r = 0usize;
    while let CanonicalTerm::Exists(CoreType::Set, body) = term {
        if r >= 3 {
            return None;
        }
        r += 1;
        term = body.as_ref();
    }
    // Extract the equality `Bound(r) = ctor(...)` and any inner guard conjuncts.
    let mut cstack = vec![term];
    let mut eq_pair: Option<(&CanonicalTerm<G>, &CanonicalTerm<G>)> = None;
    let mut inner_guards: Vec<&CanonicalTerm<G>> = Vec::new();
    let mut visited = 0usize;
    while let Some(node) = cstack.pop() {
        visited += 1;
        if visited > 16 {
            return None;
        }
        if let Some((_, a, b)) = extract_conj(node) {
            cstack.push(b);
            cstack.push(a);
            continue;
        }
        if let CanonicalTerm::Eq(CoreType::Set, l, rhs) = node {
            let ctor_side = if matches!(l.as_ref(), CanonicalTerm::Bound(i) if *i == r) {
                Some(rhs.as_ref())
            } else if matches!(rhs.as_ref(), CanonicalTerm::Bound(i) if *i == r) {
                Some(l.as_ref())
            } else {
                None
            };
            if let Some(cs) = ctor_side {
                if eq_pair.is_some() {
                    return None;
                }
                eq_pair = Some((node, cs));
                continue;
            }
        }
        inner_guards.push(node);
    }
    let (_, ctor_term) = eq_pair?;
    if has_bound_index(ctor_term, r) {
        return None;
    }
    let (head, args) = ctor_term.application_spine();
    let CanonicalTerm::Global(ctor_g) = head else {
        return None;
    };
    if args.len() != r {
        return None;
    }
    let mut seen_arg = [false; 3];
    for a in args {
        let CanonicalTerm::Bound(idx) = a else {
            return None;
        };
        if *idx >= r || seen_arg[*idx] {
            return None;
        }
        seen_arg[*idx] = true;
    }
    Some((ctor_g.clone(), inner_guards))
}

/// Parse a closed premise `∀x:$i. (G(x) =>)? (D_1 ∨ ... ∨ D_k)` (`2 <= k <= 4`) where every
/// disjunct equates `x` to a distinct datatype constructor (`Z0 | ∃c. Zpos(c) | ∃c. Zneg(c)`,
/// `0 | ∃k. S(k)`, `Nil | ∃h t. Cons(h, t)`, etc.). Also reports whether the datatype is
/// recursive (any constructor argument carries the same sort guard as `x`, or unguarded `∃`).
fn parse_ctor_exhaustion_premise<G: Clone + Ord>(
    term: &CanonicalTerm<G>,
) -> Option<(Option<&CanonicalTerm<G>>, &CanonicalTerm<G>, BTreeSet<G>, bool)> {
    let CanonicalTerm::Forall(CoreType::Set, body) = term else {
        return None;
    };
    if gs_term_size_bounded(term, 192) > 192 {
        return None;
    }
    let (guard_opt, disj) = match body.as_ref() {
        CanonicalTerm::Imp(g, rest) if extract_disj_hyp(rest).is_some() => {
            (Some(g.as_ref()), rest.as_ref())
        }
        b if extract_disj_hyp(b).is_some() => (None, b),
        _ => return None,
    };
    let outer_guard_head = guard_opt.and_then(|g| match g.application_spine().0 {
        CanonicalTerm::Global(gh) => Some(gh.clone()),
        _ => None,
    });
    let mut disjs = Vec::new();
    let mut todo = vec![disj];
    while let Some(node) = todo.pop() {
        if let CanonicalTerm::Or(a, b) = node {
            if disjs.len() + todo.len() + 2 > 4 {
                return None;
            }
            todo.push(b);
            todo.push(a);
        } else {
            disjs.push(node);
        }
    }
    if !(2..=4).contains(&disjs.len()) {
        return None;
    }
    let mut ctors = BTreeSet::new();
    let mut is_recursive = false;
    for d in &disjs {
        let (c, inner_guards) = parse_ctor_disjunct(d)?;
        if !ctors.insert(c) {
            return None;
        }
        if matches!(d, CanonicalTerm::Exists(_, _)) {
            if let Some(ref og) = outer_guard_head {
                if inner_guards.iter().any(|ig| {
                    matches!(ig.application_spine().0, CanonicalTerm::Global(ih) if ih == og)
                }) {
                    is_recursive = true;
                }
            } else {
                is_recursive = true;
            }
        }
    }
    Some((guard_opt, disj, ctors, is_recursive))
}

/// Scan premises and local hypotheses (including bundled top-level conjunctions) for
/// constructor-pattern defining equations/rules `f(..., ctor(...), ...) = ...` and collect,
/// for every `(function_head, arg_pos)`, the set of constructor globals matched there.
fn collect_ctor_pattern_fn_positions<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    premises: &[crate::SolverPremise<'_, G>],
    all_ctors: &BTreeSet<G>,
) -> std::collections::BTreeMap<(G, usize), BTreeSet<G>> {
    let mut map: std::collections::BTreeMap<(G, usize), BTreeSet<G>> =
        std::collections::BTreeMap::new();
    let mut record_app = |t: &CanonicalTerm<G>| {
        if !matches!(t, CanonicalTerm::App(_, _)) {
            return;
        }
        let (head, args) = t.application_spine();
        let CanonicalTerm::Global(fg) = head else {
            return;
        };
        if all_ctors.contains(fg) {
            return;
        }
        for (pos, a) in args.iter().enumerate() {
            if let CanonicalTerm::Global(cg) = a.application_spine().0 {
                if all_ctors.contains(cg) {
                    map.entry((fg.clone(), pos)).or_default().insert(cg.clone());
                }
            }
        }
    };
    let mut scan_formula = |root: &CanonicalTerm<G>| {
        let mut stack = vec![(root, 0usize)];
        let mut visited = 0usize;
        while let Some((mut cur, conj_d)) = stack.pop() {
            visited += 1;
            if visited > 24 {
                break;
            }
            let mut steps = 0usize;
            while steps < 12 {
                steps += 1;
                match cur {
                    CanonicalTerm::Forall(CoreType::Set, b) | CanonicalTerm::Imp(_, b) => {
                        cur = b.as_ref();
                    }
                    _ => break,
                }
            }
            if conj_d < 6 {
                if let Some((_, a, b)) = extract_conj(cur) {
                    stack.push((b, conj_d + 1));
                    stack.push((a, conj_d + 1));
                    continue;
                }
            }
            match cur {
                CanonicalTerm::Eq(CoreType::Set, l, r)
                | CanonicalTerm::Eq(CoreType::Prop, l, r) => {
                    record_app(l);
                    record_app(r);
                }
                CanonicalTerm::App(_, _) => record_app(cur),
                _ => {}
            }
        }
    };
    for p in premises {
        scan_formula(p.fact.term());
    }
    for h in ctx.hypotheses().iter().take(48) {
        scan_formula(h.term());
    }
    map
}

/// Tier-2 datatype constructor exhaustion case splitting: detect an unsplit ambient `Set`
/// variable `v` appearing as a pattern-matched argument of a function/predicate with `>= 2`
/// distinct constructor equations in `problem.premises`/`ctx.hypotheses()`, and return the
/// best guarded/unguarded constructor exhaustion fact (`∀x. (g(x) =>)? x = c_0 ∨ ∃y. x = c_1(y) ∨ ...`) for `v`.
pub(super) fn find_relevant_ctor_exhaustion<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &CanonicalTerm<G>,
    problem: &SolverProblem<'_, G>,
) -> Option<CtorExhaustionMatch<G>> {
    if problem.premises.len() > 128 || ctx.hypotheses().len() > 48 || ctx.types().is_empty() {
        return None;
    }
    let mut schemas: Vec<(
        ExtSource,
        Option<&CanonicalTerm<G>>,
        &CanonicalTerm<G>,
        BTreeSet<G>,
        bool,
    )> = Vec::new();
    let mut all_ctors: BTreeSet<G> = BTreeSet::new();
    for (p_ix, p) in problem.premises.iter().enumerate() {
        if let Some((g_opt, disj, ctors, is_rec)) = parse_ctor_exhaustion_premise(p.fact.term()) {
            all_ctors.extend(ctors.iter().cloned());
            schemas.push((ExtSource::Premise(p_ix), g_opt, disj, ctors, is_rec));
        }
    }
    for (h_ix, h) in ctx.hypotheses().iter().enumerate() {
        if let Some((g_opt, disj, ctors, is_rec)) = parse_ctor_exhaustion_premise(h.term()) {
            all_ctors.extend(ctors.iter().cloned());
            schemas.push((ExtSource::Hyp(h_ix), g_opt, disj, ctors, is_rec));
        }
    }
    if schemas.is_empty() {
        return None;
    }
    let fn_patterns = collect_ctor_pattern_fn_positions(ctx, problem.premises, &all_ctors);
    if fn_patterns.is_empty() {
        return None;
    }

    // Collect unsplit ambient `Set` binders (`Bound(bi)` not already equated to a constructor/term).
    let mut already_split: BTreeSet<usize> = BTreeSet::new();
    for h in ctx.hypotheses() {
        if let CanonicalTerm::Eq(CoreType::Set, l, r) = h.term() {
            if let (CanonicalTerm::Bound(bi), other) | (other, CanonicalTerm::Bound(bi)) =
                (l.as_ref(), r.as_ref())
            {
                if let CanonicalTerm::Global(cg) = other.application_spine().0 {
                    if all_ctors.contains(cg) {
                        already_split.insert(*bi);
                    }
                }
            }
        }
    }

    // Collect every `(bound_idx, fn_head, arg_pos, in_goal)` occurrence of ambient `Set` binders
    // inside `goal` and non-quantified local hypotheses.
    let mut var_apps: std::collections::BTreeMap<usize, Vec<(G, usize, bool)>> =
        std::collections::BTreeMap::new();
    let mut scan_term = |root: &CanonicalTerm<G>, in_goal: bool| {
        let mut nodes = 0usize;
        crate::dag::scoped(root, 0, |node, d| {
            nodes += 1;
            if nodes > 256 {
                return None;
            }
            if let CanonicalTerm::App(_, _) = node {
                let (head, args) = node.application_spine();
                if let CanonicalTerm::Global(fg) = head {
                    for (pos, a) in args.iter().enumerate() {
                        if let CanonicalTerm::Bound(idx) = a {
                            if let Some(bi) = idx.checked_sub(d) {
                                if !already_split.contains(&bi)
                                    && fn_patterns.contains_key(&(fg.clone(), pos))
                                {
                                    var_apps.entry(bi).or_default().push((
                                        fg.clone(),
                                        pos,
                                        in_goal,
                                    ));
                                }
                            }
                        }
                    }
                }
            }
            Some(())
        });
    };
    if gs_term_size(goal) <= 128 {
        scan_term(goal, true);
    }
    for h in ctx.hypotheses() {
        if !matches!(h.term(), CanonicalTerm::Forall(_, _) | CanonicalTerm::Exists(_, _))
            && gs_term_size(h.term()) <= 64
        {
            scan_term(h.term(), false);
        }
    }
    if var_apps.is_empty() {
        return None;
    }

    let mut best: Option<(
        (bool, bool, usize, std::cmp::Reverse<usize>, usize),
        CtorExhaustionMatch<G>,
    )> = None;
    for (bi, ty) in crate::engines::patterns::outer_bindings(ctx.types()) {
        if *ty != CoreType::Set || already_split.contains(&bi) {
            continue;
        }
        let Some(apps) = var_apps.get(&bi) else {
            continue;
        };
        let arg = CanonicalTerm::Bound(bi);
        for &(source, guard_opt, disj, ref ctors, is_recursive) in &schemas {
            let mut best_hits = 0usize;
            let mut hit_in_goal = false;
            for (fg, pos, in_goal) in apps {
                if let Some(pat_ctors) = fn_patterns.get(&(fg.clone(), *pos)) {
                    let overlap = ctors.iter().filter(|c| pat_ctors.contains(*c)).count();
                    if overlap > best_hits || (overlap == best_hits && *in_goal && !hit_in_goal) {
                        best_hits = overlap;
                        hit_in_goal = *in_goal;
                    }
                }
            }
            if best_hits < 2 {
                continue;
            }
            let guard_hyp_ix = if let Some(g_pat) = guard_opt {
                let expected_g = felix_core::instantiate_canonical(&arg, g_pat);
                let Some(h_ix) = ctx
                    .hypotheses()
                    .iter()
                    .position(|h| h.term() == &expected_g)
                else {
                    continue;
                };
                Some(h_ix)
            } else {
                None
            };
            let inst_disj = felix_core::instantiate_canonical(&arg, disj);
            if ctx.hypotheses().iter().any(|h| h.term() == &inst_disj)
                || !is_useful_ground_disj(ctx, &inst_disj)
            {
                continue;
            }
            let Some((kind, left, right)) = extract_disj_hyp(&inst_disj) else {
                continue;
            };
            let score = (
                !is_recursive,
                hit_in_goal,
                best_hits,
                std::cmp::Reverse(ctors.len()),
                bi,
            );
            if best.as_ref().is_none_or(|(bs, _)| score > *bs) {
                best = Some((
                    score,
                    CtorExhaustionMatch {
                        source,
                        arg: arg.clone(),
                        guard_hyp_ix,
                        is_recursive,
                        had_prior_split: !already_split.is_empty(),
                        kind,
                        left,
                        right,
                    },
                ));
            }
        }
    }
    best.map(|(_, m)| m)
}

pub(super) fn is_same_head_ho_prop_eq<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    l: &CanonicalTerm<G>,
    r: &CanonicalTerm<G>,
) -> bool {
    if l == r {
        return false;
    }
    let (hl, al) = l.application_spine();
    let (hr, ar) = r.application_spine();
    hl == hr
        && !al.is_empty()
        && al.len() == ar.len()
        && al.iter().zip(ar.iter()).any(|(x, y)| {
            x != y
                && ctx
                    .scoped_term(x)
                    .ok()
                    .is_some_and(|sc| *sc.core_type() != CoreType::Set)
        })
}

#[derive(Clone, Copy, Debug)]
pub(super) enum DisjKind {
    Or,
    ImpFalsum,
    NotImp,
}

pub(super) fn extract_disj_hyp<G: Clone>(
    term: &CanonicalTerm<G>,
) -> Option<(DisjKind, CanonicalTerm<G>, CanonicalTerm<G>)> {
    match term {
        CanonicalTerm::Or(a, b) => Some((DisjKind::Or, a.as_ref().clone(), b.as_ref().clone())),
        CanonicalTerm::Imp(ant, b)
            if !matches!(
                b.as_ref(),
                CanonicalTerm::Falsum | CanonicalTerm::Imp(_, _) | CanonicalTerm::Forall(_, _)
            ) =>
        {
            match ant.as_ref() {
                CanonicalTerm::Imp(a, fal)
                    if matches!(fal.as_ref(), CanonicalTerm::Falsum)
                        && !matches!(
                            a.as_ref(),
                            CanonicalTerm::Imp(_, _) | CanonicalTerm::Forall(_, _)
                        ) =>
                {
                    Some((DisjKind::ImpFalsum, a.as_ref().clone(), b.as_ref().clone()))
                }
                CanonicalTerm::Not(a)
                    if !matches!(
                        a.as_ref(),
                        CanonicalTerm::Imp(_, _) | CanonicalTerm::Forall(_, _)
                    ) =>
                {
                    Some((DisjKind::NotImp, a.as_ref().clone(), b.as_ref().clone()))
                }
                _ => None,
            }
        }
        _ => None,
    }
}
