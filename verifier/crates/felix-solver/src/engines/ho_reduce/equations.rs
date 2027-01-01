use super::*;

/// Equation-guided Tier-1 HO witness synthesis from `ex_body` (where `Bound(0)` is the
/// existential variable `W : T_1 -> ... -> T_k -> R`).
/// Extracts `λx_1..x_k. rhs[p_i := x_i]` from equations `W @ p_1 ... @ p_k = rhs` (or flipped)
/// inside `ex_body`, solving composition/swap/combinator witness goals.
pub(super) fn synthesize_eq_guided_witnesses<G: Clone + Ord>(
    work_ctx: &ProofContext<G>,
    ex_ty: &CoreType,
    ex_body: &CanonicalTerm<G>,
    out: &mut Vec<CanonicalTerm<G>>,
    budget: &mut BudgetTracker,
) {
    let mut dom_tys: Vec<CoreType> = Vec::new();
    let mut cur_ty = ex_ty;
    while let CoreType::Arrow(dom, cod) = cur_ty {
        dom_tys.push(dom.as_ref().clone());
        cur_ty = cod.as_ref();
        if dom_tys.len() >= 3 {
            break;
        }
    }
    let k = dom_tys.len();
    if k == 0 {
        return;
    }

    // Helper: remap inner bound variables `inner_d` -> `k` lambda binders, rejecting `W` (`Bound(inner_d)`).
    fn abstract_rhs<G: Clone>(
        term: &CanonicalTerm<G>,
        inner_d: usize,
        k: usize,
        inner_to_lam: &[Option<CanonicalTerm<G>>],
    ) -> Option<CanonicalTerm<G>> {
        crate::dag::scoped_replace(term, 0, |t, depth| {
            let CanonicalTerm::Bound(i) = t else {
                return Ok(None);
            };
            let Some(rel) = i.checked_sub(depth) else {
                return Ok(None);
            };
            if rel < inner_d {
                let expr = inner_to_lam.get(rel).and_then(Option::as_ref).ok_or(())?;
                return Ok(Some(felix_core::shift_canonical(depth, 0, expr)));
            }
            // The existential may not depend on its own witness.
            let ambient = rel.checked_sub(inner_d + 1).ok_or(())?;
            let index = depth
                .checked_add(k)
                .and_then(|n| n.checked_add(ambient))
                .ok_or(())?;
            Ok((index != *i).then_some(CanonicalTerm::Bound(index)))
        })
    }

    let mut seen = std::collections::HashSet::new();
    let mut stack: Vec<(&CanonicalTerm<G>, usize)> = vec![(ex_body, 0)];
    while let Some((cur, inner_d)) = stack.pop() {
        if !seen.insert((std::ptr::from_ref(cur), inner_d)) {
            continue;
        }
        if out.len() >= 6 {
            break;
        }
        match cur {
            CanonicalTerm::Forall(_, b) if inner_d < 4 => stack.push((b, inner_d + 1)),
            CanonicalTerm::And(a, b) | CanonicalTerm::Imp(a, b) => {
                stack.push((b, inner_d));
                stack.push((a, inner_d));
            }
            CanonicalTerm::Eq(_, l, r) => {
                for (lhs, rhs) in [(l.as_ref(), r.as_ref()), (r.as_ref(), l.as_ref())] {
                    let (head, args) = lhs.application_spine();
                    if !matches!(head, CanonicalTerm::Bound(hi) if *hi == inner_d) {
                        continue;
                    }
                    // Case 1: `W @ p_0 ... @ p_{m-1} = rhs` where each `p_pos` is either a distinct
                    // inner `Bound` OR a closed/ground term (`SYO287^5`, `SYO288^5`: `W @ x @ c0` ->
                    // fresh ignored λ-binder for the ground slot!).
                    let m = args.len();
                    if m >= 1 && m <= k {
                        let mut inner_to_lam: Vec<Option<CanonicalTerm<G>>> = vec![None; inner_d];
                        let mut ok = true;
                        let mut bound_count = 0usize;
                        for (pos, a) in args.iter().enumerate() {
                            if let CanonicalTerm::Bound(bi) = a {
                                if *bi < inner_d {
                                    if inner_to_lam[*bi].is_none() {
                                        // `pos = 0` is outermost lambda (`Bound(m - 1)`), `pos = m-1` is `Bound(0)`.
                                        inner_to_lam[*bi] = Some(CanonicalTerm::Bound(m - 1 - pos));
                                        bound_count += 1;
                                        continue;
                                    } else {
                                        ok = false;
                                        break;
                                    }
                                } else if *bi == inner_d {
                                    ok = false;
                                    break;
                                }
                            }
                            if let CanonicalTerm::Lam(op, body) = a {
                                if project_tuple(op, body, m - 1 - pos, &mut inner_to_lam) {
                                    bound_count += 1;
                                    continue;
                                }
                            }
                            // Allow ground / ambient argument (independent of inner `0..=inner_d`) as ignored λ slot!
                            if unshift_canonical(a, inner_d + 1, 0).is_none() {
                                ok = false;
                                break;
                            }
                        }
                        if ok && bound_count >= 1 {
                            if let Some(mut body) = abstract_rhs(rhs, inner_d, m, &inner_to_lam) {
                                for ty in dom_tys[..m].iter().rev() {
                                    body = CanonicalTerm::Lam(ty.clone(), Arc::new(body));
                                }
                                let cand = beta_norm(&body, budget);
                                if let Ok(sc) = work_ctx.scoped_term(&cand) {
                                    if sc.core_type() == ex_ty && !out.contains(&cand) {
                                        out.push(cand);
                                    }
                                }
                            }
                        }
                    }
                    // Case 2: Ground point equation `W @ c = rhs` (at `inner_d == 0`, `k == 1`):
                    // try abstracting `c` -> `λx. rhs[c := x]` AND constant `λx. rhs`!
                    if inner_d == 0 && m == 1 && k == 1 {
                        if let (Some(c_un), Some(rhs_un)) = (
                            unshift_canonical(args[0], 1, 0),
                            unshift_canonical(rhs, 1, 0),
                        ) {
                            if let Some(pred_body) = build_leibniz_pred(&rhs_un, &c_un) {
                                let lam =
                                    CanonicalTerm::Lam(dom_tys[0].clone(), Arc::new(pred_body));
                                let cand = beta_norm(&lam, budget);
                                if let Ok(sc) = work_ctx.scoped_term(&cand) {
                                    if sc.core_type() == ex_ty && !out.contains(&cand) {
                                        out.push(cand);
                                    }
                                }
                            }
                            let const_lam = CanonicalTerm::Lam(
                                dom_tys[0].clone(),
                                Arc::new(felix_core::shift_canonical(1, 0, &rhs_un)),
                            );
                            if let Ok(sc) = work_ctx.scoped_term(&const_lam) {
                                if sc.core_type() == ex_ty && !out.contains(&const_lam) {
                                    out.push(const_lam);
                                }
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

/// Invert a tuple encoded by its eliminator: λk. k x₁ ... xₙ.
/// Only project distinct inner binders of the eliminator's return type.
fn project_tuple<G: Clone>(
    op: &CoreType,
    body: &CanonicalTerm<G>,
    param: usize,
    slots: &mut [Option<CanonicalTerm<G>>],
) -> bool {
    use CanonicalTerm as T;
    let mut args = Vec::new();
    let mut term = body;
    while let T::App(f, a) = term {
        if args.len() >= slots.len() {
            return false;
        }
        let T::Bound(i) = a.as_ref() else {
            return false;
        };
        let Some(slot) = i.checked_sub(1) else {
            return false;
        };
        if !matches!(slots.get(slot), Some(None)) || args.contains(&slot) {
            return false;
        }
        args.push(slot);
        term = f.as_ref();
    }
    if args.is_empty() || !matches!(term, T::Bound(0)) {
        return false;
    }
    let mut domains = Vec::new();
    let mut result = op;
    for _ in &args {
        let CoreType::Arrow(input, output) = result else {
            return false;
        };
        domains.push(input.as_ref());
        result = output.as_ref();
    }
    if domains.iter().any(|ty| *ty != result) {
        return false;
    }
    for (j, slot) in args.into_iter().enumerate() {
        let mut pick = T::Bound(j);
        for ty in domains.iter().rev() {
            pick = T::Lam((*ty).clone(), Arc::new(pick));
        }
        slots[slot] = Some(T::app(T::Bound(param), pick));
    }
    true
}
