use super::*;

#[derive(Clone, Debug)]
pub(super) struct ExtAxiom<G> {
    pub(super) source: ExtSource,
    /// Binary membership relation `R : Set -> Set -> Prop` in `work_ctx` space.
    pub(super) mem_rel: CanonicalTerm<G>,
    /// `true` if conclusion is `X1 = X0` instead of `X0 = X1`.
    pub(super) flipped_eq: bool,
    /// `true` if premise is `(∀x. R(x, X0) ↔ R(x, X1))` instead of two implications.
    pub(super) is_iff: bool,
    /// `true` if inner biconditional is `R(x, X1) ↔ R(x, X0)` instead of `R(x, X0) ↔ R(x, X1)`.
    pub(super) sub_flipped: bool,
    /// `true` if outer connective is `↔` (`Eq(Prop, ...)`) instead of `→`.
    pub(super) outer_is_iff: bool,
    /// `true` if outer `↔` is `(X0 = X1) ↔ (∀x. ...)` instead of `(∀x. ...) ↔ (X0 = X1)`.
    pub(super) outer_flipped: bool,
}

fn unshift_simple<G: Clone>(term: &CanonicalTerm<G>, amount: usize) -> Option<CanonicalTerm<G>> {
    if amount == 0 {
        return Some(term.clone());
    }
    match term {
        CanonicalTerm::Bound(i) => i.checked_sub(amount).map(CanonicalTerm::Bound),
        CanonicalTerm::Global(_)
        | CanonicalTerm::Intrinsic(_)
        | CanonicalTerm::LogicalSelect(_)
        | CanonicalTerm::OpaqueInteger(_)
        | CanonicalTerm::Truth
        | CanonicalTerm::Falsum => Some(term.clone()),
        CanonicalTerm::App(a, b) => Some(CanonicalTerm::App(
            Arc::new(unshift_simple(a, amount)?),
            Arc::new(unshift_simple(b, amount)?),
        )),
        _ => None,
    }
}

/// Match `R(Bound(0), Bound(arg2))` and return `R` (at depth 3).
fn match_binary_mem<G: Clone>(
    term: &CanonicalTerm<G>,
    expected_arg2: usize,
) -> Option<CanonicalTerm<G>> {
    let CanonicalTerm::App(f_x, rhs) = term else {
        return None;
    };
    if !matches!(rhs.as_ref(), CanonicalTerm::Bound(i) if *i == expected_arg2) {
        return None;
    }
    let CanonicalTerm::App(rel, lhs) = f_x.as_ref() else {
        return None;
    };
    if !matches!(lhs.as_ref(), CanonicalTerm::Bound(0)) {
        return None;
    }
    Some(rel.as_ref().clone())
}

/// Detect Set Extensionality axiom in `formula` (living in `work_ctx`):
/// 1. `∀X0:Set. ∀X1:Set. (∀X2:Set. R(X2, X0) → R(X2, X1)) → (∀X2:Set. R(X2, X1) → R(X2, X0)) → (X0 = X1)`
/// 2. `∀X0:Set. ∀X1:Set. (∀X2:Set. R(X2, X0) ↔ R(X2, X1)) → (X0 = X1)`
/// 3. `∀X0:Set. ∀X1:Set. (∀X2:Set. R(X2, X0) ↔ R(X2, X1)) ↔ (X0 = X1)` (either orientation)
fn detect_ext_axiom<G: Clone + Eq>(
    source: ExtSource,
    formula: &CanonicalTerm<G>,
) -> Option<ExtAxiom<G>> {
    let CanonicalTerm::Forall(CoreType::Set, b1) = formula else {
        return None;
    };
    let CanonicalTerm::Forall(CoreType::Set, b2) = b1.as_ref() else {
        return None;
    };

    let match_eq_vars = |t: &CanonicalTerm<G>| -> Option<bool> {
        match t {
            CanonicalTerm::Eq(CoreType::Set, l, r)
                if matches!(l.as_ref(), CanonicalTerm::Bound(1))
                    && matches!(r.as_ref(), CanonicalTerm::Bound(0)) =>
            {
                Some(false)
            }
            CanonicalTerm::Eq(CoreType::Set, l, r)
                if matches!(l.as_ref(), CanonicalTerm::Bound(0))
                    && matches!(r.as_ref(), CanonicalTerm::Bound(1)) =>
            {
                Some(true)
            }
            _ => None,
        }
    };

    let match_all_iff = |t: &CanonicalTerm<G>| -> Option<(CanonicalTerm<G>, bool)> {
        let CanonicalTerm::Forall(CoreType::Set, sub) = t else {
            return None;
        };
        let CanonicalTerm::Eq(CoreType::Prop, a, b) = sub.as_ref() else {
            return None;
        };
        if let (Some(r1), Some(r2)) = (match_binary_mem(a, 2), match_binary_mem(b, 1)) {
            if r1 == r2 {
                return Some((unshift_simple(&r1, 3)?, false));
            }
        }
        if let (Some(r1), Some(r2)) = (match_binary_mem(a, 1), match_binary_mem(b, 2)) {
            if r1 == r2 {
                return Some((unshift_simple(&r1, 3)?, true));
            }
        }
        None
    };

    // Variant 1 & 2: outer implication.
    if let CanonicalTerm::Imp(p1, rest) = b2.as_ref() {
        if let CanonicalTerm::Imp(p2, concl) = rest.as_ref() {
            let flipped_eq = match_eq_vars(concl.as_ref())?;
            if let (
                CanonicalTerm::Forall(CoreType::Set, sub1),
                CanonicalTerm::Forall(CoreType::Set, sub2),
            ) = (p1.as_ref(), p2.as_ref())
            {
                if let (CanonicalTerm::Imp(a1, b1_), CanonicalTerm::Imp(a2, b2_)) =
                    (sub1.as_ref(), sub2.as_ref())
                {
                    if let (Some(r1), Some(r2), Some(r3), Some(r4)) = (
                        match_binary_mem(a1, 2),
                        match_binary_mem(b1_, 1),
                        match_binary_mem(a2, 1),
                        match_binary_mem(b2_, 2),
                    ) {
                        if r1 == r2 && r1 == r3 && r1 == r4 {
                            let mem_rel = unshift_simple(&r1, 3)?;
                            return Some(ExtAxiom {
                                source,
                                mem_rel,
                                flipped_eq,
                                is_iff: false,
                                sub_flipped: false,
                                outer_is_iff: false,
                                outer_flipped: false,
                            });
                        }
                    }
                }
            }
        }
        // Variant 2: single biconditional `(∀x. R(x, X0) ↔ R(x, X1)) → X0 = X1`.
        if let Some(flipped_eq) = match_eq_vars(rest.as_ref()) {
            if let Some((mem_rel, sub_flipped)) = match_all_iff(p1.as_ref()) {
                return Some(ExtAxiom {
                    source,
                    mem_rel,
                    flipped_eq,
                    is_iff: true,
                    sub_flipped,
                    outer_is_iff: false,
                    outer_flipped: false,
                });
            }
        }
    }

    // Variant 3: outer biconditional `(∀x. R(x, X0) ↔ R(x, X1)) ↔ (X0 = X1)` (either side).
    if let CanonicalTerm::Eq(CoreType::Prop, lhs, rhs) = b2.as_ref() {
        if let (Some((mem_rel, sub_flipped)), Some(flipped_eq)) =
            (match_all_iff(lhs.as_ref()), match_eq_vars(rhs.as_ref()))
        {
            return Some(ExtAxiom {
                source,
                mem_rel,
                flipped_eq,
                is_iff: true,
                sub_flipped,
                outer_is_iff: true,
                outer_flipped: false,
            });
        }
        if let (Some(flipped_eq), Some((mem_rel, sub_flipped))) =
            (match_eq_vars(lhs.as_ref()), match_all_iff(rhs.as_ref()))
        {
            return Some(ExtAxiom {
                source,
                mem_rel,
                flipped_eq,
                is_iff: true,
                sub_flipped,
                outer_is_iff: true,
                outer_flipped: true,
            });
        }
    }
    None
}

pub(super) fn find_ext_axiom<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    problem: &SolverProblem<'_, G>,
) -> Option<ExtAxiom<G>> {
    for (ix, h) in ctx.hypotheses().iter().enumerate() {
        if let Some(ax) = detect_ext_axiom(ExtSource::Hyp(ix), h.term()) {
            return Some(ax);
        }
    }
    for (ix, p) in problem.premises.iter().enumerate() {
        let embedded = p.fact.term();
        if let Some(ax) = detect_ext_axiom(ExtSource::Premise(ix), embedded) {
            return Some(ax);
        }
    }
    None
}

/// Check if `term` mentions `mem_rel(_, head_sym(...))` (indicating a set-membership
/// characterization axiom for one side of `lhs = rhs`).
fn formula_characterizes_set_head<G: Clone + Eq>(
    formula: &CanonicalTerm<G>,
    mem_rel: &CanonicalTerm<G>,
    target_head: &CanonicalTerm<G>,
    depth: usize,
) -> bool {
    crate::dag::scoped_any(formula, depth, |node, d| {
        let CanonicalTerm::App(f_x, set_arg) = node else {
            return false;
        };
        let CanonicalTerm::App(rel, _) = f_x.as_ref() else {
            return false;
        };
        matching::same_under(rel, mem_rel, d)
            && matching::same_under(set_arg.application_spine().0, target_head, d)
    })
}

pub(super) fn prefers_extensionality_first<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    problem: &SolverProblem<'_, G>,
    ext: &ExtAxiom<G>,
    lhs: &CanonicalTerm<G>,
    rhs: &CanonicalTerm<G>,
) -> bool {
    let mut heads = Vec::new();
    for side in [lhs, rhs] {
        let (h, args) = side.application_spine();
        if matches!(
            h,
            CanonicalTerm::Intrinsic(felix_core::CoreIntrinsicTag::Empty)
        ) {
            continue;
        }
        if !args.is_empty() || matches!(h, CanonicalTerm::Intrinsic(_) | CanonicalTerm::Global(_)) {
            heads.push(h.clone());
        }
    }
    if heads.is_empty() {
        return false;
    }
    for (p_ix, p) in problem.premises.iter().enumerate() {
        if matches!(ext.source, ExtSource::Premise(e_ix) if e_ix == p_ix) {
            continue;
        }
        let emb = p.fact.term();
        if heads
            .iter()
            .any(|h| formula_characterizes_set_head(emb, &ext.mem_rel, h, 0))
        {
            return true;
        }
    }
    for (h_ix, hyp) in ctx.hypotheses().iter().enumerate() {
        if matches!(ext.source, ExtSource::Hyp(e_ix) if e_ix == h_ix) {
            continue;
        }
        if heads
            .iter()
            .any(|h| formula_characterizes_set_head(hyp.term(), &ext.mem_rel, h, 0))
        {
            return true;
        }
    }
    false
}

/// Guarded relation extensionality axiom:
/// `∀X0:Set. ∀X1:Set. G1(X0) → G2(X1) → (∀X2:Set. ∀X3:Set. R(op(X2, X3), X0) ↔ R(op(X2, X3), X1)) → X0 = X1`.
#[derive(Clone, Debug)]
pub(super) struct RelExtAxiom<G> {
    pub(super) source: ExtSource,
    /// Guard predicate applied to `X0` (lives under `[X0, X1]` binders, i.e., `Bound(1)` = `X0`, `Bound(0)` = `X1`).
    pub(super) guard0: CanonicalTerm<G>,
    pub(super) guard1: CanonicalTerm<G>,
    /// Inner biconditional body `lhs_prop ↔ rhs_prop` under `[X0, X1, X2, X3]`.
    pub(super) iff_lhs: CanonicalTerm<G>,
    pub(super) iff_rhs: CanonicalTerm<G>,
    pub(super) flipped_eq: bool,
}

fn detect_rel_ext_axiom<G: Clone + Eq>(
    source: ExtSource,
    formula: &CanonicalTerm<G>,
) -> Option<RelExtAxiom<G>> {
    let CanonicalTerm::Forall(CoreType::Set, b1) = formula else {
        return None;
    };
    let CanonicalTerm::Forall(CoreType::Set, b2) = b1.as_ref() else {
        return None;
    };
    let CanonicalTerm::Imp(g0, r1) = b2.as_ref() else {
        return None;
    };
    let CanonicalTerm::Imp(g1, r2) = r1.as_ref() else {
        return None;
    };
    let CanonicalTerm::Imp(ext_cond, concl) = r2.as_ref() else {
        return None;
    };
    let flipped_eq = match concl.as_ref() {
        CanonicalTerm::Eq(CoreType::Set, l, r)
            if matches!(l.as_ref(), CanonicalTerm::Bound(1))
                && matches!(r.as_ref(), CanonicalTerm::Bound(0)) =>
        {
            false
        }
        CanonicalTerm::Eq(CoreType::Set, l, r)
            if matches!(l.as_ref(), CanonicalTerm::Bound(0))
                && matches!(r.as_ref(), CanonicalTerm::Bound(1)) =>
        {
            true
        }
        _ => return None,
    };
    let CanonicalTerm::Forall(CoreType::Set, e1) = ext_cond.as_ref() else {
        return None;
    };
    let CanonicalTerm::Forall(CoreType::Set, e2) = e1.as_ref() else {
        return None;
    };
    let CanonicalTerm::Eq(CoreType::Prop, iff_lhs, iff_rhs) = e2.as_ref() else {
        return None;
    };
    Some(RelExtAxiom {
        source,
        guard0: g0.as_ref().clone(),
        guard1: g1.as_ref().clone(),
        iff_lhs: iff_lhs.as_ref().clone(),
        iff_rhs: iff_rhs.as_ref().clone(),
        flipped_eq,
    })
}

pub(super) fn find_rel_ext_axiom<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    problem: &SolverProblem<'_, G>,
) -> Option<RelExtAxiom<G>> {
    for (ix, h) in ctx.hypotheses().iter().enumerate() {
        if let Some(ax) = detect_rel_ext_axiom(ExtSource::Hyp(ix), h.term()) {
            return Some(ax);
        }
    }
    for (ix, p) in problem.premises.iter().enumerate() {
        let embedded = p.fact.term();
        if let Some(ax) = detect_rel_ext_axiom(ExtSource::Premise(ix), embedded) {
            return Some(ax);
        }
    }
    None
}
