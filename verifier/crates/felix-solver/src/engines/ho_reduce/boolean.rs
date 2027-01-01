use super::*;

/// Returns `true` iff `ctx` or any of the formulas contains a `Prop`-typed binder or a
/// `Prop`-domain function type (`Prop -> ...`), gating bounded `$o` subterm case splitting
/// so non-Boolean TH0 problems pay ZERO overhead!
/// Returns `(has_any_bool_ho, has_pure_bool_ho)`:
/// - `has_any_bool_ho`: any `Prop` binder or `Prop`-domain function (`ite : Prop -> Set -> Set -> Set`, `P : Prop -> Prop`, etc.)
/// - `has_pure_bool_ho`: true iff there is a `Prop` binder (`∀/∃/λ x:Prop`) OR a `Prop`-domain
///   function returning `Prop` (excludes `ite`-only `Prop -> Set -> ... -> Set` problems from
///   the aggressive `3_072` Phase 5 work ceiling!).
pub(super) fn has_bool_ho_domain<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &CanonicalTerm<G>,
    embedded_premises: &[CanonicalTerm<G>],
    prem_levels: &[u8],
) -> (bool, bool) {
    fn ty_has_prop_dom(ty: &CoreType) -> bool {
        let mut seen = std::collections::HashSet::new();
        let mut todo = vec![ty];
        while let Some(current) = todo.pop() {
            let CoreType::Arrow(dom, cod) = current else {
                continue;
            };
            if matches!(dom.as_ref(), CoreType::Prop) {
                return true;
            }
            if seen.insert(std::ptr::from_ref(current)) {
                todo.extend([cod.as_ref(), dom.as_ref()]);
            }
        }
        false
    }
    fn ty_is_ite_only(ty: &CoreType) -> bool {
        let mut cur = ty;
        let mut saw_prop_dom = false;
        while let CoreType::Arrow(dom, cod) = cur {
            if **dom == CoreType::Prop {
                saw_prop_dom = true;
            } else if **dom != CoreType::Set {
                return false;
            }
            cur = cod.as_ref();
        }
        saw_prop_dom && *cur == CoreType::Set
    }
    let mut has_any = false;
    let mut has_pure = false;
    for ty in ctx.types().iter() {
        if *ty == CoreType::Prop {
            return (true, true);
        }
        if ty_has_prop_dom(ty) {
            has_any = true;
            if !ty_is_ite_only(ty) {
                return (true, true);
            }
        }
    }
    // An `ite` axiom has shape `∀P:Prop. ∀x_1..x_k:Set. guard(P) => ite @ P @ x̄ = rhs`
    // where `ite` has `ty_is_ite_only`: it uses `∀P:Prop` solely to specify an `$o -> $i^k -> $i`
    // conditional, NOT to quantify over general boolean functions / pigeonhole domains!
    let is_ite_guard_axiom = |root: &CanonicalTerm<G>| -> bool {
        let CanonicalTerm::Forall(CoreType::Prop, b0) = root else {
            return false;
        };
        let mut cur = b0.as_ref();
        let mut n_set = 0usize;
        while let CanonicalTerm::Forall(CoreType::Set, next) = cur {
            n_set += 1;
            cur = next.as_ref();
        }
        let CanonicalTerm::Imp(guard, concl) = cur else {
            return false;
        };
        let p_b = CanonicalTerm::Bound(n_set);
        let guard_ok = guard.as_ref() == &p_b
            || matches!(guard.as_ref(), CanonicalTerm::Not(a) if a.as_ref() == &p_b)
            || matches!(guard.as_ref(), CanonicalTerm::Imp(a, bot) if a.as_ref() == &p_b && matches!(bot.as_ref(), CanonicalTerm::Falsum));
        if !guard_ok {
            return false;
        }
        let CanonicalTerm::Eq(CoreType::Set, l, r) = concl.as_ref() else {
            return false;
        };
        let side_is_ite = |side: &CanonicalTerm<G>| -> bool {
            let (h, args) = side.application_spine();
            matches!(h, CanonicalTerm::Global(g) if ctx.global_typing().lookup(g).is_some_and(|ty| ty_is_ite_only(&ty)))
                && args.first().is_some_and(|a| *a == &p_b)
        };
        side_is_ite(l) || side_is_ite(r)
    };
    // Check whether the `Prop` variable bound by `Forall`/`Exists`/`Lam(Prop, body)` actually
    // occurs in a non-connective Boolean-domain position (an `Eq(Prop, ...)` operand or an
    // application argument), distinguishing genuine TH0 Boolean cardinality / choice schemas
    // (`∀X Y Z:$o. X=Y | ...`, `∀P:$o. f @ P = ...`) from Metamath deduction-style guards
    // (`∀Xph:$o. (Xph => A) => (Xph => B)`).
    fn prop_binder_used_as_value<G>(body: &CanonicalTerm<G>) -> bool {
        let mut stack = vec![(body, 0usize, false)];
        let mut seen = std::collections::HashSet::new();
        while let Some((node, d, in_val_pos)) = stack.pop() {
            if !seen.insert((std::ptr::from_ref(node), d, in_val_pos)) {
                continue;
            }
            match node {
                CanonicalTerm::Bound(i) if *i == d && in_val_pos => return true,
                CanonicalTerm::Eq(_, l, r) => {
                    stack.push((l, d, true));
                    stack.push((r, d, true));
                }
                CanonicalTerm::App(f, a) => {
                    stack.push((f, d, in_val_pos));
                    stack.push((a, d, true));
                }
                CanonicalTerm::Imp(a, b)
                | CanonicalTerm::And(a, b)
                | CanonicalTerm::Or(a, b) => {
                    stack.push((a, d, in_val_pos));
                    stack.push((b, d, in_val_pos));
                }
                CanonicalTerm::Not(a) => stack.push((a, d, in_val_pos)),
                CanonicalTerm::Lam(_, b) => {
                    stack.push((b, d + 1, true));
                }
                CanonicalTerm::Forall(_, b) | CanonicalTerm::Exists(_, b) => {
                    stack.push((b, d + 1, in_val_pos));
                }
                _ => {}
            }
        }
        false
    }
    let check_term = |root: &CanonicalTerm<G>| -> (bool, bool) {
        if is_ite_guard_axiom(root) {
            return (true, false);
        }
        let mut any = false;
        let pure = crate::dag::any([root], |t| {
            let ty = match t {
                CanonicalTerm::Global(g) => ctx.global_typing().lookup(g),
                CanonicalTerm::Lam(ty, _) => {
                    if *ty == CoreType::Prop {
                        any = true;
                        return true;
                    }
                    Some(ty.clone())
                }
                CanonicalTerm::Forall(ty, body) | CanonicalTerm::Exists(ty, body) => {
                    if *ty == CoreType::Prop {
                        return prop_binder_used_as_value(body);
                    }
                    Some(ty.clone())
                }
                _ => None,
            };
            if let Some(ty) = ty {
                if ty_has_prop_dom(&ty) {
                    any = true;
                    return !ty_is_ite_only(&ty);
                }
            }
            false
        });
        (any || pure, pure)
    };
    let (a0, p0) = check_term(goal);
    has_any |= a0;
    has_pure |= p0;
    if has_pure {
        return (true, true);
    }
    for h in ctx.hypotheses() {
        let (a, p) = check_term(h.term());
        has_any |= a;
        has_pure |= p;
        if has_pure {
            return (true, true);
        }
    }
    for (ix, emb) in embedded_premises.iter().enumerate() {
        if prem_levels.get(ix).copied().unwrap_or(0) < 255 {
            let (a, p) = check_term(emb);
            has_any |= a;
            has_pure |= p;
            if has_pure {
                return (true, true);
            }
        }
    }
    (has_any, has_pure)
}

/// Collect atomic ground `Prop` terms suitable for bounded `$o` case splitting (`P = ⊤` / `P = ⊥`).
pub(super) fn find_bool_case_split_atom<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &CanonicalTerm<G>,
    known_hyps: &BTreeSet<CanonicalTerm<G>>,
) -> Option<CanonicalTerm<G>> {
    let already_split = |p: &CanonicalTerm<G>| -> bool {
        matches!(p, CanonicalTerm::Truth | CanonicalTerm::Falsum)
            || known_hyps.contains(&CanonicalTerm::Eq(
                CoreType::Prop,
                Arc::new(p.clone()),
                Arc::new(CanonicalTerm::Truth),
            ))
            || known_hyps.contains(&CanonicalTerm::Eq(
                CoreType::Prop,
                Arc::new(p.clone()),
                Arc::new(CanonicalTerm::Falsum),
            ))
    };

    // Priority 1: ambient `Bound(idx) : Prop` occurring in `goal` or hypotheses (e.g. from `∀x:$o`).
    for (idx, ty) in crate::engines::patterns::outer_bindings(ctx.types()) {
        if *ty == CoreType::Prop {
            let b = CanonicalTerm::Bound(idx);
            if !already_split(&b)
                && (contains_term(goal, &b, 0)
                    || ctx
                        .hypotheses()
                        .iter()
                        .any(|h| contains_term(h.term(), &b, 0)))
            {
                return Some(b);
            }
        }
    }

    // Both preferences consider only depth zero, in the original
    // right-before-left order. Every descendant of a binder is ineligible.
    let mut todo = vec![goal];
    todo.extend(ctx.hypotheses().iter().map(|h| h.term()));
    let mut seen = std::collections::HashSet::new();
    let mut candidates = Vec::new();
    while let Some(cur) = todo.pop() {
        if !seen.insert(std::ptr::from_ref(cur)) || crate::dag::binds(cur) {
            continue;
        }
        candidates.push(cur);
        todo.extend(crate::dag::children(cur));
    }

    // Priority 1.5: FOOL `ite` / `Prop`-domain function condition argument `cond` directly
    // applied inside `goal` or local hypotheses (e.g. `ite @ (cond) @ t @ e`, including `Eq`!).
    {
        let mut best_cond: Option<(usize, CanonicalTerm<G>)> = None;

        for &cur in &candidates {
            if let CanonicalTerm::App(f, arg) = cur {
                if let Some(CoreType::Arrow(ref dom, _)) = infer_core_type_fast(ctx, f) {
                    if **dom == CoreType::Prop {
                        let sz = term_size_bounded(arg, 32);
                        if sz <= 32
                            && !already_split(arg)
                            && best_cond.as_ref().is_none_or(|(bs, _)| sz < *bs)
                        {
                            best_cond = Some((sz, arg.as_ref().clone()));
                        }
                    }
                }
            }
        }
        if let Some((_, cond)) = best_cond {
            return Some(cond);
        }
    }

    // Priority 2: smallest atomic `Prop` subterm (`Global` or `App`) appearing inside `goal`
    // or local hypotheses (preferring innermost applications like `f @ ⊤`, `f @ ⊥`!).
    let mut best: Option<(usize, CanonicalTerm<G>)> = None;
    let mut consider = |t: &CanonicalTerm<G>| {
        if !matches!(t, CanonicalTerm::Global(_) | CanonicalTerm::App(_, _)) {
            return;
        }
        let sz = term_size_bounded(t, 16);
        if sz > 16 || already_split(t) {
            return;
        }
        if infer_core_type_fast(ctx, t) == Some(CoreType::Prop)
            && best.as_ref().is_none_or(|(bs, _)| sz < *bs)
        {
            best = Some((sz, t.clone()));
        }
    };

    for cur in candidates {
        consider(cur);
    }
    best.map(|(_, t)| t)
}
