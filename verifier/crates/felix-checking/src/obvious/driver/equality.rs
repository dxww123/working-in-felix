//! Equality introduction, alias transport, congruence and supplied extensionality.
use super::evidence::{
    find_conjunct_iter, has_local_ground_eq_for, proof_reuses_eq_leaf, proof_reuses_eq_leaf_terms,
    proof_uses_non_canon_goal_leaf, split_hyp_leaves_shallow, term_contains_subterm,
    term_has_ground_eq_for,
};
use super::relevance::has_positive_eq_conclusion;
use super::rules::{
    apply_rule_elims, complete_focused_subst, direct_premises, push_split_source,
    try_backward_chain, DirectPremises,
};
use super::*;

/// Check `lhs = rhs` by symmetry of a hypothesis or import, or by canonical definition.
pub(super) fn try_direct_equality_view(
    st: &mut DriverState<'_>,
    ctx: &ProofContext<GlobalId>,
    goal: &ScopedCheckedCore<GlobalId>,
    op_ty: &CoreType,
    lhs: &ScopedCheckedCore<GlobalId>,
    rhs: &ScopedCheckedCore<GlobalId>,
    require_canon: bool,
) -> Result<Option<BuiltProof<GlobalId>>, ObviousError> {
    // Symmetric hypothesis check.
    let swapped = CanonicalTerm::eq_term(op_ty.clone(), rhs.term().clone(), lhs.term().clone());
    for h_ix in 0..ctx.hypotheses().len() {
        if let Ok(hp) = hypothesis_proof(ctx, HypothesisIx(h_ix)) {
            if let Some(found) = find_conjunct_iter(hp, &swapped) {
                if let Some(sym) = st.try_eq_sym(ctx, found)? {
                    if st.proof_satisfies_requirement(ctx, &sym, require_canon) {
                        return Ok(Some(sym));
                    }
                    st.saw_non_canonical_proof = true;
                }
            }
        }
    }
    // Direct canonical definition view matching `lhs = rhs` (including `Exact` higher-order views!).
    if !st.defs.is_empty() {
        for obs in observe_proposition_roots(goal.term()) {
            let saved = st.auto_len();
            let mut w = st.focused_work;
            let specs_res = st.specialize_for_observation(ctx, &obs, &mut w);
            st.commit_focused(w);
            let specs = specs_res?;
            for (_, eq_pf) in specs {
                if eq_pf.statement() == goal {
                    return Ok(Some(eq_pf));
                }
                if let Some(conv) = try_convert_proof(
                    ctx,
                    &mut st.pool,
                    &mut st.stats.conversion_work_consumed,
                    eq_pf.clone(),
                    goal,
                )? {
                    return Ok(Some(conv));
                }
                if let Some(sym) = st.try_eq_sym(ctx, eq_pf)? {
                    if sym.statement() == goal {
                        return Ok(Some(sym));
                    }
                    if let Some(conv) = try_convert_proof(
                        ctx,
                        &mut st.pool,
                        &mut st.stats.conversion_work_consumed,
                        sym,
                        goal,
                    )? {
                        return Ok(Some(conv));
                    }
                }
            }
            st.truncate_auto(saved);
        }
    }
    Ok(None)
}

/// Build a congruence proof across application spines. Replace each original
/// bound variable at most once per occurrence, without traversing its replacement.
fn build_alias_term_eq(
    ctx: &ProofContext<GlobalId>,
    root: &CanonicalTerm<GlobalId>,
    aliases: &HashMap<usize, BuiltProof<GlobalId>>,
) -> Option<BuiltProof<GlobalId>> {
    enum Step<'a> {
        Visit(&'a CanonicalTerm<GlobalId>),
        CombineApp(&'a CanonicalTerm<GlobalId>),
    }
    let mut stack = vec![Step::Visit(root)];
    type AliasNormResult<'t> = (
        bool,
        &'t CanonicalTerm<GlobalId>,
        Option<BuiltProof<GlobalId>>,
    );
    let mut results: Vec<AliasNormResult<'_>> = Vec::new();
    let mut memo: HashMap<usize, AliasNormResult<'_>> = HashMap::new();
    while let Some(step) = stack.pop() {
        match step {
            Step::Visit(t) => {
                let ptr = t as *const CanonicalTerm<GlobalId> as usize;
                if let Some(cached) = memo.get(&ptr) {
                    results.push(cached.clone());
                    continue;
                }
                match t {
                    CanonicalTerm::Bound(ix) => {
                        if let Some(eq_pf) = aliases.get(ix) {
                            results.push((true, t, Some(eq_pf.clone())));
                        } else {
                            results.push((false, t, None));
                        }
                    }
                    CanonicalTerm::App(f, a) => {
                        stack.push(Step::CombineApp(t));
                        stack.push(Step::Visit(a.as_ref()));
                        stack.push(Step::Visit(f.as_ref()));
                    }
                    _ => results.push((false, t, None)),
                }
            }
            Step::CombineApp(app_term) => {
                let ptr = app_term as *const CanonicalTerm<GlobalId> as usize;
                let (ac, at, ap) = results.pop()?;
                let (fc, ft, fp) = results.pop()?;
                let res = if !fc && !ac {
                    (false, app_term, None)
                } else {
                    let f_eq = match fp {
                        Some(p) => p,
                        None => equality_reflexivity_proof(ctx.scoped_term(ft).ok()?).ok()?,
                    };
                    let a_eq = match ap {
                        Some(p) => p,
                        None => equality_reflexivity_proof(ctx.scoped_term(at).ok()?).ok()?,
                    };
                    let comb =
                        felix_kernel::equality_congruence_application_proof(f_eq, a_eq).ok()?;
                    (true, app_term, Some(comb))
                };
                memo.insert(ptr, res.clone());
                results.push(res);
            }
        }
    }
    let (changed, _, pf) = results.pop()?;
    if changed {
        pf
    } else {
        None
    }
}

/// Transport-normalized focused backward chaining (mirrors Haskell `FocusedTransportRule`,
/// `Driver.hs:6188`): when `ctx` carries direct constant aliases `Bound(ix) = Global(g)` (such as
/// theorem-header `Let C = \ComplexRing`) that cause syntactic template matching to miss a cited
/// theorem (e.g. `ringZero[C]` vs `ringZero[\ComplexRing]` in `complex_successor_power_nonzero`),
/// expand those aliases inside the goal, try one backward pass and transport its proof back.
/// At the root of a cited predicate, also expose applications named by local definitions.
pub(super) fn try_alias_normalized_backward_chain(
    st: &mut DriverState<'_>,
    ctx: &ProofContext<GlobalId>,
    goal: &ScopedCheckedCore<GlobalId>,
    depth: usize,
    rec_depth: usize,
    require_canon: bool,
) -> Result<Option<BuiltProof<GlobalId>>, ObviousError> {
    if depth == 0 || ctx.hypotheses().is_empty() {
        return Ok(None);
    }
    let mut aliases: HashMap<usize, BuiltProof<GlobalId>> = HashMap::new();
    for h_ix in 0..ctx.hypotheses().len() {
        let ht = ctx.hypotheses()[h_ix].term();
        let CanonicalTerm::Eq(_, l, r) = ht else {
            continue;
        };
        match (l.as_ref(), r.as_ref()) {
            // Expose simple local names such as M = f(E) together. Expanding
            // a whole graph or a lambda here can obscure the original rule
            // and spend the refutation budget on unrelated subterms.
            (CanonicalTerm::Bound(ix), CanonicalTerm::App(f, arg))
                if rec_depth == 0
                    && !st.cited_imports.is_empty()
                    && matches!(f.as_ref(), CanonicalTerm::Global(_))
                    && matches!(
                        arg.as_ref(),
                        CanonicalTerm::Bound(_) | CanonicalTerm::Global(_)
                    )
                    && matches!(goal.term(), CanonicalTerm::App(..))
                    && st
                        .defs
                        .local_views
                        .iter()
                        .any(|&(pos, _)| pos == ctx.hypotheses().len() - 1 - h_ix) =>
            {
                if let Ok(hp) = hypothesis_proof(ctx, HypothesisIx(h_ix)) {
                    aliases.entry(*ix).or_insert(hp);
                }
            }
            (CanonicalTerm::Bound(ix), CanonicalTerm::Global(_)) => {
                if !aliases.contains_key(ix) {
                    if let Ok(hp) = hypothesis_proof(ctx, HypothesisIx(h_ix)) {
                        aliases.insert(*ix, hp);
                    }
                }
            }
            (CanonicalTerm::Global(_), CanonicalTerm::Bound(ix)) => {
                if !aliases.contains_key(ix) {
                    if let Ok(hp) = hypothesis_proof(ctx, HypothesisIx(h_ix)) {
                        if let Some(sym) = st.try_eq_sym(ctx, hp)? {
                            aliases.insert(*ix, sym);
                        }
                    }
                }
            }
            _ => {}
        }
    }
    if aliases.is_empty() {
        return Ok(None);
    }
    let saved = st.auto_len();
    let (negated, atom) = if let Some(inner) = split_scoped_negation(goal) {
        (true, inner)
    } else {
        (false, goal.clone())
    };
    if let Some((op_ty, lhs, rhs)) = split_scoped_equality(&atom) {
        let leq = build_alias_term_eq(ctx, lhs.term(), &aliases);
        let req = build_alias_term_eq(ctx, rhs.term(), &aliases);
        if leq.is_none() && req.is_none() {
            return Ok(None);
        }
        let l_new = match &leq {
            Some(p) => split_scoped_equality(p.statement())
                .map(|(_, _, r)| r)
                .unwrap_or_else(|| lhs.clone()),
            None => lhs.clone(),
        };
        let r_new = match &req {
            Some(p) => split_scoped_equality(p.statement())
                .map(|(_, _, r)| r)
                .unwrap_or_else(|| rhs.clone()),
            None => rhs.clone(),
        };
        let Ok(eq_new) = ctx.scoped_term(&CanonicalTerm::eq_term(
            op_ty,
            l_new.term().clone(),
            r_new.term().clone(),
        )) else {
            return Ok(None);
        };
        let rw_goal = if negated {
            let Some(ng) = felix_core::negate_scoped_core(&eq_new) else {
                return Ok(None);
            };
            ng
        } else {
            eq_new
        };
        if rw_goal == *goal {
            return Ok(None);
        }
        if let Some(sub_pf) = try_backward_chain(st, ctx, &rw_goal, depth, rec_depth + 1, false)? {
            let lifted = if negated {
                let ext = ctx.extend_hypothesis(atom.clone());
                let chain = hypothesis_proof(&ext, HypothesisIx(0)).ok();
                let chain = match (chain, leq) {
                    (Some(c), Some(lp)) => {
                        if let Some(lsym) = st.try_eq_sym(&ext, lp.weaken_hypotheses(1))? {
                            st.try_eq_trans(&ext, lsym, c)?
                        } else {
                            None
                        }
                    }
                    (c, None) => c,
                    (None, Some(_)) => None,
                };
                let chain = match (chain, req) {
                    (Some(c), Some(rp)) => st.try_eq_trans(&ext, c, rp.weaken_hypotheses(1))?,
                    (c, None) => c,
                    (None, Some(_)) => None,
                };
                chain
                    .and_then(|c| {
                        negation_elimination_proof(&ext, c, sub_pf.weaken_hypotheses(1)).ok()
                    })
                    .and_then(|bot| negation_introduction_proof(ctx, atom, bot).ok())
            } else {
                let cur = match leq {
                    Some(lp) => st.try_eq_trans(ctx, lp, sub_pf)?,
                    None => Some(sub_pf),
                };
                match (cur, req) {
                    (Some(c), Some(rp)) => {
                        if let Some(rsym) = st.try_eq_sym(ctx, rp)? {
                            st.try_eq_trans(ctx, c, rsym)?
                        } else {
                            None
                        }
                    }
                    (c, None) => c,
                    (None, Some(_)) => None,
                }
            };
            if let Some(p) = lifted {
                if st.proof_satisfies_requirement(ctx, &p, require_canon) {
                    return Ok(Some(p));
                }
                st.saw_non_canonical_proof = true;
            }
        }
        st.truncate_auto(saved);
        return Ok(None);
    }
    if matches!(atom.term(), CanonicalTerm::App(_, _)) {
        if let Some(prop_eq) = build_alias_term_eq(ctx, atom.term(), &aliases) {
            if let Some((_, _, atom_new)) = split_scoped_equality(prop_eq.statement()) {
                let rw_goal = if negated {
                    let Some(ng) = felix_core::negate_scoped_core(&atom_new) else {
                        return Ok(None);
                    };
                    ng
                } else {
                    atom_new
                };
                if rw_goal != *goal {
                    if let Some(sub_pf) =
                        try_backward_chain(st, ctx, &rw_goal, depth, rec_depth + 1, false)?
                    {
                        if let Some(sym_eq) = st.try_eq_sym(ctx, prop_eq)? {
                            if let Some(lifted) = transport_prop_proof(
                                ctx,
                                sym_eq,
                                sub_pf,
                                negated,
                                &mut st.pool,
                                &mut st.stats.conversion_work_consumed,
                            )? {
                                if st.proof_satisfies_requirement(ctx, &lifted, require_canon) {
                                    return Ok(Some(lifted));
                                }
                                st.saw_non_canonical_proof = true;
                            }
                        }
                    }
                }
            }
        }
        st.truncate_auto(saved);
    }
    Ok(None)
}

/// Open one fresh logical binder and close the checked equation by lambda
/// congruence and conversion. The caller controls how the body may be proved.
pub(super) fn pointwise_equality(
    st: &mut DriverState<'_>,
    ctx: &ProofContext<GlobalId>,
    goal: &ScopedCheckedCore<GlobalId>,
    prove_body: impl FnOnce(
        &mut DriverState<'_>,
        &ProofContext<GlobalId>,
        &ScopedCheckedCore<GlobalId>,
    ) -> Result<Option<BuiltProof<GlobalId>>, ObviousError>,
) -> Result<Option<BuiltProof<GlobalId>>, ObviousError> {
    let Some((CoreType::Arrow(ref domain, _), left, right)) = split_scoped_equality(goal) else {
        return Ok(None);
    };
    let binder = domain.as_ref().clone();
    let ext = ctx.extend_binder(binder.clone());
    let Ok(x) = ext.scoped_term(&CanonicalTerm::Bound(0)) else {
        return Ok(None);
    };
    let apply = |f| {
        felix_core::apply_scoped_core(
            &felix_core::weaken_checked_scoped_core(binder.clone(), f),
            &x,
        )
    };
    let (Some(l), Some(r)) = (apply(&left), apply(&right)) else {
        return Ok(None);
    };
    let Some(target) = felix_core::equal_scoped_core(&l, &r) else {
        return Ok(None);
    };
    let Some(body) = prove_body(st, &ext, &target)? else {
        return Ok(None);
    };
    let Ok(lam) = equality_congruence_lambda_proof(binder, body) else {
        return Ok(None);
    };
    try_convert_proof(
        ctx,
        &mut st.pool,
        &mut st.stats.conversion_work_consumed,
        lam,
        goal,
    )
}

/// Completion may peel curried binders, but it cannot start completion inside
/// the new equation or seek a proof of any unmet premise.
fn complete_argument(
    st: &mut DriverState<'_>,
    ctx: &ProofContext<GlobalId>,
    goal: &ScopedCheckedCore<GlobalId>,
    depth: usize,
) -> Result<Option<BuiltProof<GlobalId>>, ObviousError> {
    if let Some(proof) = super::rules::supplied_equation(st, ctx, goal)? {
        return Ok(Some(proof));
    }
    if depth == 0 || st.endpoint_apps_rem == 0 {
        return Ok(None);
    }
    pointwise_equality(st, ctx, goal, |st, ext, target| {
        complete_argument(st, ext, target, depth - 1)
    })
}

/// Compare an available application with the desired application, preserving
/// the source proof and the proofs of all changed arguments in the derivation.
pub(super) fn try_supplied_transport(
    st: &mut DriverState<'_>,
    ctx: &ProofContext<GlobalId>,
    goal: &ScopedCheckedCore<GlobalId>,
    sources: &[(BuiltProof<GlobalId>, bool)],
    depth: usize,
    require_canon: bool,
) -> Result<Option<BuiltProof<GlobalId>>, ObviousError> {
    if depth == 0 || st.endpoint_apps_rem == 0 || !matches!(goal.term(), CanonicalTerm::App(..)) {
        return Ok(None);
    }
    if !sources.iter().any(|(p, _)| {
        let t = p.statement().term();
        matches!(t, CanonicalTerm::Forall(..) | CanonicalTerm::Imp(..))
            && has_positive_eq_conclusion(t)
    }) {
        return Ok(None);
    }
    for (source, _) in sources {
        if !matches!(source.statement().term(), CanonicalTerm::App(..)) {
            continue;
        }
        let Some(eq) = prove_cong(
            st,
            ctx,
            source.statement().term(),
            goal.term(),
            ArgumentSearch::Supplied(depth.min(MAX_FOCUSED_DEPTH)),
            false,
        )?
        else {
            continue;
        };
        if let Ok(proof) = equality_modus_ponens_proof(eq, source.clone()) {
            if st.proof_satisfies_requirement(ctx, &proof, require_canon) {
                return Ok(Some(proof));
            }
            st.saw_non_canonical_proof = true;
        }
    }
    Ok(None)
}

fn rigid_app_sig(
    t: &CanonicalTerm<GlobalId>,
) -> Option<(&CanonicalTerm<GlobalId>, Vec<&CanonicalTerm<GlobalId>>)> {
    if !matches!(t, CanonicalTerm::App(_, _)) {
        return None;
    }
    let (h, args) = t.application_spine();
    if args.is_empty()
        || !matches!(
            h,
            CanonicalTerm::Global(_)
                | CanonicalTerm::Bound(_)
                | CanonicalTerm::Intrinsic(_)
                | CanonicalTerm::LogicalSelect(_)
        )
    {
        return None;
    }
    Some((h, args))
}

#[derive(Clone, Copy)]
enum ArgumentSearch {
    Focused { depth: usize, rec_depth: usize },
    Supplied(usize),
}

/// Lift checked equalities along a common application spine. The operator
/// always receives reflexivity; only argument occurrences can request a proof.
fn prove_cong(
    st: &mut DriverState<'_>,
    ctx: &ProofContext<GlobalId>,
    a: &CanonicalTerm<GlobalId>,
    b: &CanonicalTerm<GlobalId>,
    search: ArgumentSearch,
    require_canon: bool,
) -> Result<Option<BuiltProof<GlobalId>>, ObviousError> {
    let (Some((ah, aargs)), Some((bh, bargs))) = (rigid_app_sig(a), rigid_app_sig(b)) else {
        return Ok(None);
    };
    if ah != bh || aargs.len() != bargs.len() {
        return Ok(None);
    }
    // Read the parameter types from the common operator once. First-order
    // applications are already covered by local congruence closure.
    let Ok(head_sc) = ctx.scoped_term(ah) else {
        return Ok(None);
    };
    let mut ty = head_sc.core_type();
    let higher_order = aargs.iter().zip(&bargs).any(|(&aa, &ba)| {
        let CoreType::Arrow(param, result) = ty else {
            return false;
        };
        ty = result.as_ref();
        aa != ba
            && (matches!(param.as_ref(), CoreType::Arrow(..))
                || (matches!(search, ArgumentSearch::Focused { .. })
                    && (crate::notion::contains_lambda(aa) || crate::notion::contains_lambda(ba))))
    });
    if !higher_order {
        return Ok(None);
    }
    st.charge_focused()?;
    let Ok(mut acc) = equality_reflexivity_proof(head_sc) else {
        return Ok(None);
    };
    let saved = st.auto_len();
    for (&aa, &ba) in aargs.iter().zip(bargs.iter()) {
        let Ok(asc) = ctx.scoped_term(aa) else {
            st.truncate_auto(saved);
            return Ok(None);
        };
        let arg_eq = if aa == ba {
            let Ok(r) = equality_reflexivity_proof(asc) else {
                st.truncate_auto(saved);
                return Ok(None);
            };
            r
        } else {
            let Ok(bsc) = ctx.scoped_term(ba) else {
                st.truncate_auto(saved);
                return Ok(None);
            };
            let Some(eq_goal) = felix_core::equal_scoped_core(&asc, &bsc) else {
                st.truncate_auto(saved);
                return Ok(None);
            };
            let proof = match search {
                ArgumentSearch::Focused { depth, rec_depth } => {
                    prove_focused(st, ctx, &eq_goal, depth - 1, rec_depth + 1, false, false)?
                }
                ArgumentSearch::Supplied(depth) => complete_argument(st, ctx, &eq_goal, depth)?,
            };
            let Some(pf) = proof else {
                st.truncate_auto(saved);
                return Ok(None);
            };
            pf
        };
        let Ok(next) = felix_kernel::equality_congruence_application_proof(acc, arg_eq) else {
            st.truncate_auto(saved);
            return Ok(None);
        };
        acc = next;
    }
    if st.proof_satisfies_requirement(ctx, &acc, require_canon) {
        return Ok(Some(acc));
    }
    st.saw_non_canonical_proof = true;
    st.truncate_auto(saved);
    Ok(None)
}

/// Exact Haskell `FocusedStructuralEquality` (`Driver.hs:6179`) + 1-step direct equality bridge:
/// proves `f(a1..ak) = f(b1..bk)` by recursive congruence on differing arguments (fast zero-refutation
/// slice so partial higher-order lambdas like `graphOnDomainOp(U, λy. ...) = graphOnDomainOp(U, op(N,f,g))`
/// dispatch straight to `Arrow` pointwise equality without hitting refutation!). Also bridges 1 step
/// along any direct hypothesis / 0-ary cited equality `rhs = mid` (or `lhs = mid`) whose rigid head
/// matches the opposite side.
#[allow(clippy::too_many_arguments)]
pub(super) fn try_structural_equality_with_bridge(
    st: &mut DriverState<'_>,
    ctx: &ProofContext<GlobalId>,
    op_ty: &CoreType,
    lhs: &ScopedCheckedCore<GlobalId>,
    rhs: &ScopedCheckedCore<GlobalId>,
    depth: usize,
    rec_depth: usize,
    slice_budget: bool,
    require_canon: bool,
) -> Result<Option<BuiltProof<GlobalId>>, ObviousError> {
    type SlicedProofFn<'f> =
        &'f dyn Fn(&mut DriverState<'_>) -> Result<Option<BuiltProof<GlobalId>>, ObviousError>;
    let run_sliced = |st: &mut DriverState<'_>,
                      f: SlicedProofFn<'_>|
     -> Result<Option<BuiltProof<GlobalId>>, ObviousError> {
        let saved_auto = st.auto_len();
        let saved_bf = st.best_failure.clone();
        let slice = BudgetSlice {
            focused: slice_budget.then_some(4_096),
            refutation: slice_budget.then_some(8_192),
            pool: slice_budget.then_some(100_000),
            existentials: Some(0),
            hyp_unfolds: Some(1),
            endpoints: Some(4),
            truncate_guards: true,
            ..Default::default()
        };
        let res = st.with_budget_slice(slice, f);
        match res {
            Ok(Some(p)) => Ok(Some(p)),
            Err(e) if st.is_global_exhaustion(&e) => Err(e),
            Ok(None) | Err(ObviousError::ResourceExhausted(_)) => {
                st.best_failure = saved_bf;
                st.truncate_auto(saved_auto);
                Ok(None)
            }
            Err(e) => Err(e),
        }
    };

    // 1. Direct same-head structural congruence `f(a1..ak) = f(b1..bk)`.
    if let (Some((lh, la)), Some((rh, ra))) = (rigid_app_sig(lhs.term()), rigid_app_sig(rhs.term()))
    {
        if lh == rh && la.len() == ra.len() {
            if let Some(p) = run_sliced(st, &|s| {
                prove_cong(
                    s,
                    ctx,
                    lhs.term(),
                    rhs.term(),
                    ArgumentSearch::Focused { depth, rec_depth },
                    require_canon,
                )
            })? {
                return Ok(Some(p));
            }
        }
    }

    // 2. 1-step hypothesis / 0-ary cited equality endpoint bridge matching opposite rigid head.
    let l_sig = rigid_app_sig(lhs.term()).map(|(h, a)| (h, a.len()));
    let r_sig = rigid_app_sig(rhs.term()).map(|(h, a)| (h, a.len()));
    if l_sig.is_none() && r_sig.is_none() {
        return Ok(None);
    }
    let mut eq_sources: Vec<BuiltProof<GlobalId>> = Vec::new();
    for h_ix in 0..ctx.hypotheses().len() {
        if let Ok(hp) = hypothesis_proof(ctx, HypothesisIx(h_ix)) {
            let mut leaves = Vec::new();
            push_split_source(&mut leaves, hp, false, 32);
            for (lp, _) in leaves {
                if matches!(lp.statement().term(), CanonicalTerm::Eq(ty, _, _) if ty == op_ty) {
                    eq_sources.push(lp);
                }
            }
        }
    }
    for (imp_ix, fact) in st.cited_imports {
        if matches!(fact.term(), CanonicalTerm::Eq(ty, _, _) if ty == op_ty) {
            eq_sources.push(imported_proof(ctx, *imp_ix, fact));
        }
    }
    for eq_pf in eq_sources {
        let Some((_, el, er)) = split_scoped_equality(eq_pf.statement()) else {
            continue;
        };
        // Bridge right side: `rhs = mid` (or `mid = rhs`) where `mid` shares head & arity with `lhs`.
        if let Some(ls) = l_sig {
            let mid_opt = if er.term() == rhs.term() {
                Some((el.term(), true))
            } else if el.term() == rhs.term() {
                Some((er.term(), false))
            } else {
                None
            };
            if let Some((mid, mid_is_left)) = mid_opt {
                if rigid_app_sig(mid).map(|(h, a)| (h, a.len())) == Some(ls) {
                    if let Some(cong_pf) = run_sliced(st, &|s| {
                        prove_cong(
                            s,
                            ctx,
                            lhs.term(),
                            mid,
                            ArgumentSearch::Focused { depth, rec_depth },
                            false,
                        )
                    })? {
                        let tail_eq = if mid_is_left {
                            eq_pf.clone()
                        } else if let Some(sym) = st.try_eq_sym(ctx, eq_pf.clone())? {
                            sym
                        } else {
                            continue;
                        };
                        if let Some(full) = st.try_eq_trans(ctx, cong_pf, tail_eq)? {
                            if st.proof_satisfies_requirement(ctx, &full, require_canon) {
                                return Ok(Some(full));
                            }
                            st.saw_non_canonical_proof = true;
                        }
                    }
                }
            }
        }
        // Bridge left side: `lhs = mid` (or `mid = lhs`) where `mid` shares head & arity with `rhs`.
        if let Some(rs) = r_sig {
            let mid_opt = if el.term() == lhs.term() {
                Some((er.term(), true))
            } else if er.term() == lhs.term() {
                Some((el.term(), false))
            } else {
                None
            };
            if let Some((mid, lhs_is_left)) = mid_opt {
                if rigid_app_sig(mid).map(|(h, a)| (h, a.len())) == Some(rs) {
                    if let Some(cong_pf) = run_sliced(st, &|s| {
                        prove_cong(
                            s,
                            ctx,
                            mid,
                            rhs.term(),
                            ArgumentSearch::Focused { depth, rec_depth },
                            false,
                        )
                    })? {
                        let head_eq = if lhs_is_left {
                            eq_pf.clone()
                        } else if let Some(sym) = st.try_eq_sym(ctx, eq_pf.clone())? {
                            sym
                        } else {
                            continue;
                        };
                        if let Some(full) = st.try_eq_trans(ctx, head_eq, cong_pf)? {
                            if st.proof_satisfies_requirement(ctx, &full, require_canon) {
                                return Ok(Some(full));
                            }
                            st.saw_non_canonical_proof = true;
                        }
                    }
                }
            }
        }
    }
    Ok(None)
}

/// Exact Haskell `FocusedArgumentTransport` (`Driver.hs:6184, 9698-9723`):
/// lifts an exact immediate equality `Bound(ix) = other` (or `other = Bound(ix)`) from any
/// active hypothesis or cited import (including theorem-header `Let x = rhs` `ProofAssumption`s)
/// across `goal = App(pred, Bound(ix))` via `equality_congruence_application_proof`.
/// Also rewrites a compound `arg = App(...)` along an explicitly cited conditional equality theorem
/// whose premises ALL pass `try_direct_hit_conj` (e.g. `tietze_low_set_eq_preimage`!).
#[allow(clippy::too_many_arguments)]
pub(super) fn try_argument_transport(
    st: &mut DriverState<'_>,
    ctx: &ProofContext<GlobalId>,
    goal: &ScopedCheckedCore<GlobalId>,
    depth: usize,
    rec_depth: usize,
    allow_refutation: bool,
    require_canon: bool,
    non_bound_only: bool,
) -> Result<Option<BuiltProof<GlobalId>>, ObviousError> {
    let CanonicalTerm::App(pred_t, arg_t) = goal.term() else {
        return Ok(None);
    };
    let arg_is_bound = matches!(arg_t.as_ref(), CanonicalTerm::Bound(_));
    let arg_is_app = matches!(arg_t.as_ref(), CanonicalTerm::App(_, _));
    let allow_app = arg_is_app
        && !allow_refutation
        && (!st.cited_imports.is_empty() || has_local_ground_eq_for(ctx, arg_t.as_ref()));
    if !arg_is_bound && !allow_app {
        return Ok(None);
    }
    let Ok(pred_sc) = ctx.scoped_term(pred_t) else {
        return Ok(None);
    };
    // Collect `(oriented_eq, matches_left, src_canon)` preferring non-`Bound` replacements first.
    let mut cands: Vec<(BuiltProof<GlobalId>, bool, bool)> = Vec::new();
    let mut seen_other: HashSet<CanonicalTerm<GlobalId>> = HashSet::new();
    if arg_is_bound {
        let mut sources: Vec<(BuiltProof<GlobalId>, bool)> = Vec::new();
        for h_ix in 0..ctx.hypotheses().len() {
            if let Ok(hp) = hypothesis_proof(ctx, HypothesisIx(h_ix)) {
                let is_c = st.proof_satisfies_requirement(ctx, &hp, true);
                push_split_source(&mut sources, hp, is_c, 64);
            }
        }
        for (imp_ix, fact) in st.cited_imports {
            let ip = imported_proof(ctx, *imp_ix, fact);
            let is_c = st.defs.canonical_import_terms.contains(fact.term());
            push_split_source(&mut sources, ip, is_c, 64);
        }
        for (src_pf, src_canon) in sources {
            let Some((_, left, right)) = split_scoped_equality(src_pf.statement()) else {
                continue;
            };
            let ml = left.term() == arg_t.as_ref();
            let mr = right.term() == arg_t.as_ref();
            if ml == mr {
                continue;
            }
            let other = if ml { right.term() } else { left.term() };
            let other_is_bound = matches!(other, CanonicalTerm::Bound(_));
            if non_bound_only && other_is_bound {
                continue;
            }
            if !seen_other.insert(other.clone()) {
                continue;
            }
            cands.push((src_pf, ml, src_canon));
        }
    } else if arg_is_app {
        // 1. Direct local ground equalities `arg = other` / `other = arg` in active hypotheses
        //    (e.g. `carrier[G] = carrier[R]` transporting `x ∈ carrier[R]` to `x ∈ carrier[G]`).
        const MAX_LOCAL_APP_EQ_CANDS: usize = 8;
        for (h_ix, h) in ctx.hypotheses().iter().enumerate() {
            if cands.len() >= MAX_LOCAL_APP_EQ_CANDS {
                break;
            }
            if !term_has_ground_eq_for(h.term(), arg_t.as_ref()) {
                continue;
            }
            let Ok(hp) = hypothesis_proof(ctx, HypothesisIx(h_ix)) else {
                continue;
            };
            let is_c = st.proof_satisfies_requirement(ctx, &hp, true);
            let mut sources: Vec<(BuiltProof<GlobalId>, bool)> = Vec::new();
            push_split_source(&mut sources, hp, is_c, 64);
            for (src_pf, src_canon) in sources {
                if cands.len() >= MAX_LOCAL_APP_EQ_CANDS {
                    break;
                }
                let Some((_, left, right)) = split_scoped_equality(src_pf.statement()) else {
                    continue;
                };
                let ml = left.term() == arg_t.as_ref();
                let mr = right.term() == arg_t.as_ref();
                if ml == mr {
                    continue;
                }
                let other = if ml { right.term() } else { left.term() };
                if non_bound_only && matches!(other, CanonicalTerm::Bound(_)) {
                    continue;
                }
                if seen_other.insert(other.clone()) {
                    cands.push((src_pf, ml, src_canon));
                }
            }
        }
        // 2. Rewrite `arg = f(a1..ak)` via an explicitly cited equality theorem `∀... prems → l = r`
        //    whose premises ALL close immediately via `try_direct_hit_conj`!
        let has_cited_eq = st
            .cited_imports
            .iter()
            .any(|(_, fact)| has_positive_eq_conclusion(fact.term()));
        let mut ground_facts: Vec<CanonicalTerm<GlobalId>> = Vec::new();
        if has_cited_eq {
            for h in ctx.hypotheses() {
                for hl in split_hyp_leaves_shallow(h.term(), 32) {
                    if !matches!(hl, CanonicalTerm::Forall(_, _)) {
                        ground_facts.push(hl.clone());
                    }
                }
            }
        }
        for (imp_ix, fact) in st.cited_imports.iter().take(if has_cited_eq {
            st.cited_imports.len()
        } else {
            0
        }) {
            if !has_positive_eq_conclusion(fact.term()) {
                continue;
            }
            let src_canon = st.defs.canonical_import_terms.contains(fact.term());
            let ip = imported_proof(ctx, *imp_ix, fact);
            if let Some((_, left, right)) = split_scoped_equality(ip.statement()) {
                let ml = left.term() == arg_t.as_ref();
                let mr = right.term() == arg_t.as_ref();
                if ml != mr {
                    let other = if ml { right.term() } else { left.term() };
                    if seen_other.insert(other.clone()) {
                        cands.push((ip, ml, src_canon));
                    }
                }
                continue;
            }
            if !matches!(fact.term(), CanonicalTerm::Forall(_, _)) {
                continue;
            }
            for rule in compile_projected_rules(fact.term(), 12) {
                let CanonicalTerm::Eq(_, rl, rr) = &rule.result_template else {
                    continue;
                };
                if !rule.result_positive {
                    continue;
                }
                let arity = rule.binder_types.len();
                for (pat_side, ml) in [(rl.as_ref(), true), (rr.as_ref(), false)] {
                    if !matches!(pat_side, CanonicalTerm::App(_, _)) {
                        continue;
                    }
                    let mut sub0 = vec![None; arity];
                    let mut w = st.focused_work;
                    let ok_res = match_template_exactly(
                        pat_side,
                        arg_t.as_ref(),
                        &rule.binder_types,
                        &mut sub0,
                        &mut w,
                        ObviousLimit::FocusedWorkLimit,
                    );
                    st.commit_focused(w);
                    let ok = ok_res?;
                    if !ok {
                        continue;
                    }
                    let mut completed = Vec::new();
                    if sub0.iter().all(Option::is_some) {
                        completed.push(sub0.into_iter().map(Option::unwrap).collect());
                    } else {
                        complete_focused_subst(
                            &rule.binder_types,
                            &rule.premise_leaves,
                            &ground_facts,
                            sub0,
                            &mut completed,
                            4,
                            st,
                        )?;
                    }
                    for subst_terms in completed {
                        let DirectPremises::Proved(prem_pfs) =
                            direct_premises(st, ctx, &rule.raw_premises, &subst_terms)?
                        else {
                            continue;
                        };
                        if let Some(eq_pf) = apply_rule_elims(
                            st,
                            ctx,
                            ip.clone(),
                            &rule.eliminations,
                            &subst_terms,
                            &prem_pfs,
                        )? {
                            if let Some((_, l, r)) = split_scoped_equality(eq_pf.statement()) {
                                let other = if ml { r.term() } else { l.term() };
                                if other != arg_t.as_ref() && seen_other.insert(other.clone()) {
                                    cands.push((eq_pf, ml, src_canon));
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    if cands.is_empty() {
        return Ok(None);
    }
    cands.sort_by_key(|(pf, ml, _)| {
        let is_b = split_scoped_equality(pf.statement())
            .map(|(_, l, r)| {
                matches!(
                    if *ml { r.term() } else { l.term() },
                    CanonicalTerm::Bound(_)
                )
            })
            .unwrap_or(true);
        is_b as u8
    });
    let Ok(refl_pred) = equality_reflexivity_proof(pred_sc) else {
        return Ok(None);
    };
    for (src_pf, matches_left, src_canon) in cands {
        st.charge_focused()?;
        let eq_oriented = if matches_left {
            src_pf
        } else {
            let Some(sym) = st.try_eq_sym(ctx, src_pf)? else {
                continue;
            };
            sym
        };
        let Ok(prop_eq) =
            felix_kernel::equality_congruence_application_proof(refl_pred.clone(), eq_oriented)
        else {
            continue;
        };
        let Some((CoreType::Prop, _, after_sc)) = split_scoped_equality(prop_eq.statement()) else {
            continue;
        };
        if after_sc == *goal {
            continue;
        }
        let saved = st.auto_len();
        let child_req = require_canon && !src_canon;
        if let Some(sub_pf) = prove_focused(
            st,
            ctx,
            &after_sc,
            depth - 1,
            rec_depth + 1,
            allow_refutation,
            child_req,
        )? {
            // Prevent `P(x) -> P(z) -> P(x)` canonical round-trip laundering under
            // `MustUseCanonicalDefinition` (`R15-G3-P1-2`).
            let other_arg = if let CanonicalTerm::App(_, ra) = after_sc.term() {
                ra.as_ref()
            } else {
                arg_t.as_ref()
            };
            let is_roundtrip = require_canon
                && src_canon
                && (proof_uses_non_canon_goal_leaf(st, ctx, &sub_pf, goal.term())
                    || (!term_contains_subterm(after_sc.term(), arg_t.as_ref())
                        && (proof_reuses_eq_leaf(ctx, st.cited_imports, &prop_eq, &sub_pf)
                            || proof_reuses_eq_leaf_terms(
                                ctx,
                                st.cited_imports,
                                arg_t.as_ref(),
                                other_arg,
                                &sub_pf,
                            ))));
            if is_roundtrip {
                st.saw_non_canonical_proof = true;
            } else if let Some(sym_prop) = st.try_eq_sym(ctx, prop_eq)? {
                if let Ok(built) = equality_modus_ponens_proof(sym_prop, sub_pf) {
                    if st.proof_satisfies_requirement(ctx, &built, require_canon) {
                        return Ok(Some(built));
                    }
                    st.saw_non_canonical_proof = true;
                }
            }
        }
        st.truncate_auto(saved);
    }
    Ok(None)
}

/// Exact Haskell `membershipExtensionalitySchema` (`Driver.hs:10999-11024`):
/// matches ONLY `∀A, B:Set. (∀x:Set. x ∈ A → x ∈ B) → (∀x:Set. x ∈ B → x ∈ A) → A = B`
/// (with optional symmetric `(B ⊆ A)` then `(A ⊆ B)` order!).
fn is_membership_extensionality_schema(term: &CanonicalTerm<GlobalId>) -> bool {
    let CanonicalTerm::Forall(CoreType::Set, b1) = term else {
        return false;
    };
    let CanonicalTerm::Forall(CoreType::Set, b2) = b1.as_ref() else {
        return false;
    };
    let CanonicalTerm::Imp(p1, rest) = b2.as_ref() else {
        return false;
    };
    let CanonicalTerm::Imp(p2, concl) = rest.as_ref() else {
        return false;
    };
    let mem = |x: usize, s: usize| {
        CanonicalTerm::app(
            CanonicalTerm::app(
                CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                CanonicalTerm::Bound(x),
            ),
            CanonicalTerm::Bound(s),
        )
    };
    let sub = |a: usize, b: usize| {
        CanonicalTerm::forall(CoreType::Set, CanonicalTerm::imp(mem(0, a), mem(0, b)))
    };
    let eq_ab = CanonicalTerm::eq_term(
        CoreType::Set,
        CanonicalTerm::Bound(1),
        CanonicalTerm::Bound(0),
    );
    let eq_ba = CanonicalTerm::eq_term(
        CoreType::Set,
        CanonicalTerm::Bound(0),
        CanonicalTerm::Bound(1),
    );
    if **concl != eq_ab && **concl != eq_ba {
        return false;
    }
    (**p1 == sub(2, 1) && **p2 == sub(1, 2)) || (**p1 == sub(1, 2) && **p2 == sub(2, 1))
}

#[allow(clippy::too_many_arguments)]
pub(super) fn try_membership_extensionality(
    st: &mut DriverState<'_>,
    ctx: &ProofContext<GlobalId>,
    lhs: &ScopedCheckedCore<GlobalId>,
    rhs: &ScopedCheckedCore<GlobalId>,
    depth: usize,
    rec_depth: usize,
    allow_refutation: bool,
    require_canon: bool,
) -> Result<Option<BuiltProof<GlobalId>>, ObviousError> {
    // Search strictly among supplied hypotheses & cited imports — NEVER implicit `foundation_proof`!
    let mut ext_proof_opt: Option<BuiltProof<GlobalId>> = None;
    for (imp_ix, fact) in st.cited_imports {
        if is_membership_extensionality_schema(fact.term()) {
            ext_proof_opt = Some(imported_proof(ctx, *imp_ix, fact));
            break;
        }
    }
    if ext_proof_opt.is_none() {
        for h_ix in 0..ctx.hypotheses().len() {
            if is_membership_extensionality_schema(ctx.hypotheses()[h_ix].term()) {
                if let Ok(hp) = hypothesis_proof(ctx, HypothesisIx(h_ix)) {
                    ext_proof_opt = Some(hp);
                    break;
                }
            }
        }
    }
    let Some(ext_pf) = ext_proof_opt else {
        return Ok(None);
    };
    st.extensionality_rem -= 1;
    st.stats.extensionality_attempts += 1;
    let saved = st.auto_len();
    let Ok(e1) = forall_elimination_proof(ext_pf, lhs.clone()) else {
        return Ok(None);
    };
    let Ok(e2) = forall_elimination_proof(e1, rhs.clone()) else {
        return Ok(None);
    };
    let Some((dir1, rest)) = open_scoped_implication(e2.statement()) else {
        return Ok(None);
    };
    let Some((dir2, _)) = open_scoped_implication(&rest) else {
        return Ok(None);
    };
    if let Some(p1) = prove_focused(
        st,
        ctx,
        &dir1,
        depth - 1,
        rec_depth + 1,
        allow_refutation,
        false,
    )? {
        if let Some(p2) = prove_focused(
            st,
            ctx,
            &dir2,
            depth - 1,
            rec_depth + 1,
            allow_refutation,
            false,
        )? {
            if let Ok(e3) = implication_elimination_proof(e2, p1) {
                if let Ok(mut e4) = implication_elimination_proof(e3, p2) {
                    if let Some((_, gl, _)) = split_scoped_equality(e4.statement()) {
                        if gl != *lhs {
                            if let Some(s) = st.try_eq_sym(ctx, e4.clone())? {
                                e4 = s;
                            }
                        }
                    }
                    if st.proof_satisfies_requirement(ctx, &e4, require_canon) {
                        return Ok(Some(e4));
                    }
                    st.saw_non_canonical_proof = true;
                }
            }
        }
    }
    st.truncate_auto(saved);
    Ok(None)
}

pub(super) fn build_prop_ext(
    ctx: &ProofContext<GlobalId>,
    lhs: ScopedCheckedCore<GlobalId>,
    rhs: ScopedCheckedCore<GlobalId>,
    ilr: BuiltProof<GlobalId>,
    irl: BuiltProof<GlobalId>,
) -> Option<BuiltProof<GlobalId>> {
    let pe = foundation_proof(ctx, FoundationAxiomTag::PropositionalExtensionality);
    let p1 = forall_elimination_proof(pe, lhs).ok()?;
    let p2 = forall_elimination_proof(p1, rhs).ok()?;
    let p3 = implication_elimination_proof(p2, ilr).ok()?;
    implication_elimination_proof(p3, irl).ok()
}
