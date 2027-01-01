//! Backward chaining, substitutions and elimination of matched rules.
use super::cooperative::run_ground_premise_query;
use super::evidence::{
    proof_reuses_eq_leaf, proof_uses_non_canon_goal_leaf, try_direct_hit, try_direct_hit_conj,
};
use super::*;

fn supplied_sources(
    st: &DriverState<'_>,
    ctx: &ProofContext<GlobalId>,
) -> Vec<(BuiltProof<GlobalId>, bool)> {
    // Collect candidate source proofs: local hypotheses first, then cited imports.
    let mut sources: Vec<(BuiltProof<GlobalId>, bool)> = Vec::new();
    for h_ix in 0..ctx.hypotheses().len() {
        if let Ok(hp) = hypothesis_proof(ctx, HypothesisIx(h_ix)) {
            let is_c = st.proof_satisfies_requirement(ctx, &hp, true);
            push_split_source(&mut sources, hp, is_c, 256);
        }
    }
    for (imp_ix, fact) in st.cited_imports {
        let ip = imported_proof(ctx, *imp_ix, fact);
        let is_c = st.defs.canonical_import_terms.contains(fact.term());
        push_split_source(&mut sources, ip, is_c, 256);
    }

    sources
}

fn ground_terms(sources: &[(BuiltProof<GlobalId>, bool)]) -> Vec<CanonicalTerm<GlobalId>> {
    sources
        .iter()
        .map(|(p, _)| p.statement().term())
        .filter(|t| !matches!(t, CanonicalTerm::Forall(..)))
        .cloned()
        .collect()
}

pub(super) enum DirectPremises {
    Proved(Vec<BuiltProof<GlobalId>>),
    Deferred,
    IllTyped,
}

/// Check only the instantiated premises, without launching new proof obligations.
pub(super) fn direct_premises(
    st: &mut DriverState<'_>,
    ctx: &ProofContext<GlobalId>,
    premises: &[CanonicalTerm<GlobalId>],
    subst: &[CanonicalTerm<GlobalId>],
) -> Result<DirectPremises, ObviousError> {
    let mut proofs = Vec::with_capacity(premises.len());
    for prem in premises {
        let Ok(instantiated) = ctx.scoped_term(&instantiate_slots(prem, subst)) else {
            return Ok(DirectPremises::IllTyped);
        };
        let Some(proof) = try_direct_hit_conj(st, ctx, &instantiated)? else {
            return Ok(DirectPremises::Deferred);
        };
        proofs.push(proof);
    }
    Ok(DirectPremises::Proved(proofs))
}

/// A pointwise argument requires established evidence. Projection, specialization
/// and symmetry are allowed, but the caller cannot start a new focused search.
pub(super) fn supplied_equation(
    st: &mut DriverState<'_>,
    ctx: &ProofContext<GlobalId>,
    goal: &ScopedCheckedCore<GlobalId>,
) -> Result<Option<BuiltProof<GlobalId>>, ObviousError> {
    if let Some(proof) = try_direct_hit(st, ctx, goal, false)? {
        return Ok(Some(proof));
    }
    let Some((_, left, right)) = split_scoped_equality(goal) else {
        return Ok(None);
    };
    let Some(swapped) = felix_core::equal_scoped_core(&right, &left) else {
        return Ok(None);
    };
    if let Some(proof) = try_direct_hit(st, ctx, &swapped, false)? {
        return st.try_eq_sym(ctx, proof);
    }
    if st.endpoint_apps_rem == 0 {
        return Ok(None);
    }
    let sources = supplied_sources(st, ctx);
    let ground = ground_terms(&sources);
    for (source, _) in &sources {
        let term = source.statement().term();
        if !matches!(term, CanonicalTerm::Forall(..) | CanonicalTerm::Imp(..)) {
            continue;
        }
        st.charge_focused()?;
        for rule in st.compiled_rules_cached(term).iter() {
            if !rule.result_positive || !matches!(rule.result_template, CanonicalTerm::Eq(..)) {
                continue;
            }
            let Some((slots, needs_sym)) = match_conclusion(st, goal, rule)? else {
                continue;
            };
            let mut completed = Vec::new();
            complete_focused_subst(
                &rule.binder_types,
                &rule.premise_leaves,
                &ground,
                slots,
                &mut completed,
                st.endpoint_apps_rem,
                st,
            )?;
            for subst in completed {
                if st.endpoint_apps_rem == 0 {
                    return Ok(None);
                }
                st.endpoint_apps_rem -= 1;
                if let DirectPremises::Proved(prems) =
                    direct_premises(st, ctx, &rule.raw_premises, &subst)?
                {
                    if let Some(proof) = apply_matched_rule(
                        st,
                        ctx,
                        goal,
                        source,
                        &rule.eliminations,
                        &subst,
                        &prems,
                        needs_sym,
                    )? {
                        return Ok(Some(proof));
                    }
                }
            }
        }
    }
    Ok(None)
}

/// Focused backward chaining against active local hypotheses & cited imports, with:
/// - Extended rule projection (`∀x. (A ∧ B)`, interleaved `∀`/`→`, bidirectional `Prop`-`Eq`),
/// - Eta-spine HO template matching (`match_template_exactly`),
/// - Non-positional variable completion against local hypotheses & direct imports,
/// - `ExistingPremiseQueries(2)` read-only ground `RefutationSession` queries for boolean premises!
pub(super) fn try_backward_chain(
    st: &mut DriverState<'_>,
    ctx: &ProofContext<GlobalId>,
    goal: &ScopedCheckedCore<GlobalId>,
    depth: usize,
    rec_depth: usize,
    require_canon: bool,
) -> Result<Option<BuiltProof<GlobalId>>, ObviousError> {
    let sources = supplied_sources(st, ctx);
    let ground_facts = ground_terms(&sources);

    if *goal.term() == CanonicalTerm::Falsum && depth > 1 {
        // Backward-chain contradiction against active negative leaves `¬Q` (e.g. `P ≠ F'`):
        // if `Q` is provable by backward chaining (including `eq_sym`), derive `⊥` via `¬E`!
        for (src_pf, src_canon) in &sources {
            if let Some(inner_q) = split_scoped_negation(src_pf.statement()) {
                let bd = ctx.types().len();
                let hc = ctx.hypotheses().len();
                if st.goal_is_active(bd, hc, inner_q.term())? {
                    continue;
                }
                let saved = st.auto_len();
                st.active_goals.push((bd, hc, inner_q.term().clone()));
                let q_res = try_backward_chain(st, ctx, &inner_q, depth - 1, rec_depth + 1, false);
                st.active_goals.pop();
                if let Some(q_pf) = q_res? {
                    if let Ok(bot) = negation_elimination_proof(ctx, q_pf, src_pf.clone()) {
                        if !require_canon
                            || *src_canon
                            || st.proof_satisfies_requirement(ctx, &bot, true)
                        {
                            return Ok(Some(bot));
                        }
                        st.saw_non_canonical_proof = true;
                    }
                }
                st.truncate_auto(saved);
            }
        }
    }

    // Two-pass direct-first backward chaining (mirrors Haskell `FocusedSchedule` `Direct > Deferred`):
    // Pass 1 accepts ANY rule whose premises are ALL immediately closed by `try_direct_hit` (and
    // flat conjunction splits thereof), so a wrong earlier rule (e.g. `∀y ∈ Lower(x,g,k). surreal(y)`
    // in `surreal_reciprocal_approximation_invariant` L578) NEVER burns focused/refutation/conversion
    // budget before a sibling rule (`∀y ∈ Upper(x,g,k). surreal(y)`) whose premise is literally in `ctx`!
    // Pass 2 runs full `discharge_rule_premise` on deferred candidates only if Pass 1 misses.
    enum DeferredRule {
        DirectImp {
            src_idx: usize,
            prem: ScopedCheckedCore<GlobalId>,
        },
        DirectPropEq {
            src_idx: usize,
            prem: ScopedCheckedCore<GlobalId>,
            forward: bool,
        },
        Quantified {
            src_idx: usize,
            eliminations: Vec<EliminationStep>,
            raw_premises: Vec<CanonicalTerm<GlobalId>>,
            subst_terms: Vec<CanonicalTerm<GlobalId>>,
            needs_sym: bool,
        },
    }
    let mut deferred: Vec<DeferredRule> = Vec::new();

    for (src_idx, (src_pf, src_canon)) in sources.iter().enumerate() {
        let sterm = src_pf.statement().term();
        if !matches!(
            sterm,
            CanonicalTerm::Forall(_, _)
                | CanonicalTerm::Imp(_, _)
                | CanonicalTerm::Eq(CoreType::Prop, _, _)
        ) {
            continue;
        }
        st.charge_focused()?;
        // Direct non-quantified implication / prop-eq.
        if let Some((prem, concl)) = open_scoped_implication(src_pf.statement()) {
            if concl == *goal {
                let saved = st.auto_len();
                if let Some(pp) = try_direct_hit_conj(st, ctx, &prem)? {
                    if let Ok(res) = implication_elimination_proof(src_pf.clone(), pp) {
                        if st.proof_satisfies_requirement(ctx, &res, require_canon) {
                            return Ok(Some(res));
                        }
                        st.saw_non_canonical_proof = true;
                    }
                } else {
                    deferred.push(DeferredRule::DirectImp { src_idx, prem });
                }
                st.truncate_auto(saved);
            }
            continue;
        }
        if let Some((CoreType::Prop, l, r)) = split_scoped_equality(src_pf.statement()) {
            if l == r {
                continue;
            }
            if r == *goal {
                let saved = st.auto_len();
                if let Some(pp) = try_direct_hit_conj(st, ctx, &l)? {
                    let is_roundtrip = require_canon
                        && (proof_reuses_eq_leaf(ctx, st.cited_imports, src_pf, &pp)
                            || proof_uses_non_canon_goal_leaf(st, ctx, &pp, goal.term()));
                    if !is_roundtrip {
                        if let Ok(res) = equality_modus_ponens_proof(src_pf.clone(), pp) {
                            if st.proof_satisfies_requirement(ctx, &res, require_canon) {
                                return Ok(Some(res));
                            }
                            st.saw_non_canonical_proof = true;
                        }
                    } else {
                        st.saw_non_canonical_proof = true;
                    }
                } else {
                    deferred.push(DeferredRule::DirectPropEq {
                        src_idx,
                        prem: l,
                        forward: true,
                    });
                }
                st.truncate_auto(saved);
            } else if l == *goal {
                let saved = st.auto_len();
                if let Some(pp) = try_direct_hit_conj(st, ctx, &r)? {
                    let is_roundtrip = require_canon
                        && (proof_reuses_eq_leaf(ctx, st.cited_imports, src_pf, &pp)
                            || proof_uses_non_canon_goal_leaf(st, ctx, &pp, goal.term()));
                    if !is_roundtrip {
                        if let Some(sym) = st.try_eq_sym(ctx, src_pf.clone())? {
                            if let Ok(res) = equality_modus_ponens_proof(sym, pp) {
                                if st.proof_satisfies_requirement(ctx, &res, require_canon) {
                                    return Ok(Some(res));
                                }
                                st.saw_non_canonical_proof = true;
                            }
                        }
                    } else {
                        st.saw_non_canonical_proof = true;
                    }
                } else {
                    deferred.push(DeferredRule::DirectPropEq {
                        src_idx,
                        prem: r,
                        forward: false,
                    });
                }
                st.truncate_auto(saved);
            }
            continue;
        }

        // Quantified rule projection (extended = true, splitting `∀x. A ∧ B` & `∀x. A =_Prop B`,
        // AND keeping unsplit `And` conclusions so conjunctive goals like `exact struct` statements
        // discharge in a single step!).
        let rules = st.compiled_rules_cached(sterm);
        for rule in rules.iter() {
            let Some((sub0, needs_sym)) = match_conclusion(st, goal, rule)? else {
                continue;
            };
            let mut completed: Vec<Vec<CanonicalTerm<GlobalId>>> = Vec::new();
            if sub0.iter().all(Option::is_some) {
                completed.push(sub0.into_iter().map(Option::unwrap).collect());
            } else {
                complete_focused_subst(
                    &rule.binder_types,
                    &rule.premise_leaves,
                    &ground_facts,
                    sub0.clone(),
                    &mut completed,
                    16,
                    st,
                )?;
                if completed.is_empty() && !st.cited_imports.is_empty() {
                    complete_focused_subst_via_cited_rules(
                        &rule.binder_types,
                        &rule.premise_leaves,
                        &sub0,
                        &mut completed,
                        4,
                        st,
                    )?;
                }
                if completed.is_empty() {
                    if let Some(miss) = sub0.iter().position(Option::is_none) {
                        if let Some(trace) = &mut st.trace {
                            trace.undetermined(
                                rec_depth, src_pf, goal, rule, &sub0, miss, needs_sym,
                            );
                        }
                        st.note_failure(ObviousError::UndeterminedParameter(miss));
                    }
                    continue;
                }
            }
            for subst_terms in completed {
                let saved = st.auto_len();
                match direct_premises(st, ctx, &rule.raw_premises, &subst_terms)? {
                    DirectPremises::IllTyped => {}
                    DirectPremises::Proved(prem_pfs) => {
                        if let Some(built) = apply_matched_rule(
                            st,
                            ctx,
                            goal,
                            src_pf,
                            &rule.eliminations,
                            &subst_terms,
                            &prem_pfs,
                            needs_sym,
                        )? {
                            if !require_canon
                                || *src_canon
                                || prem_pfs
                                    .iter()
                                    .any(|proof| st.proof_satisfies_requirement(ctx, proof, true))
                                || st.proof_satisfies_requirement(ctx, &built, true)
                            {
                                return Ok(Some(built));
                            }
                            st.saw_non_canonical_proof = true;
                        }
                    }
                    DirectPremises::Deferred => deferred.push(DeferredRule::Quantified {
                        src_idx,
                        eliminations: rule.eliminations.clone(),
                        raw_premises: rule.raw_premises.clone(),
                        subst_terms,
                        needs_sym,
                    }),
                }
                st.truncate_auto(saved);
            }
        }
    }

    if let Some(proof) =
        super::equality::try_supplied_transport(st, ctx, goal, &sources, depth, require_canon)?
    {
        return Ok(Some(proof));
    }

    // Pass 2: Full recursive premise discharge on deferred rule applications.
    for item in deferred {
        match item {
            DeferredRule::DirectImp { src_idx, prem } => {
                let (src_pf, _) = &sources[src_idx];
                let saved = st.auto_len();
                if let Some(pp) = discharge_rule_premise(st, ctx, &prem, depth - 1, rec_depth + 1)?
                {
                    if let Ok(res) = implication_elimination_proof(src_pf.clone(), pp) {
                        if st.proof_satisfies_requirement(ctx, &res, require_canon) {
                            return Ok(Some(res));
                        }
                        st.saw_non_canonical_proof = true;
                    }
                } else {
                    if let Some(trace) = &mut st.trace {
                        trace.direct(rec_depth, src_pf, goal, &prem, "implication");
                    }
                    st.note_failure(ObviousError::AntecedentUnavailable);
                }
                st.truncate_auto(saved);
            }
            DeferredRule::DirectPropEq {
                src_idx,
                prem,
                forward,
            } => {
                let (src_pf, _) = &sources[src_idx];
                let saved = st.auto_len();
                if let Some(pp) = discharge_rule_premise(st, ctx, &prem, depth - 1, rec_depth + 1)?
                {
                    // Prevent `Q -> p -> Q` canonical round-trip laundering (`R15-G3-P1-2`).
                    let is_roundtrip = require_canon
                        && (proof_reuses_eq_leaf(ctx, st.cited_imports, src_pf, &pp)
                            || proof_uses_non_canon_goal_leaf(st, ctx, &pp, goal.term()));
                    if is_roundtrip {
                        st.saw_non_canonical_proof = true;
                    } else {
                        let eq_pf_opt = if forward {
                            Some(src_pf.clone())
                        } else {
                            st.try_eq_sym(ctx, src_pf.clone())?
                        };
                        if let Some(eq_pf) = eq_pf_opt {
                            if let Ok(res) = equality_modus_ponens_proof(eq_pf, pp) {
                                if st.proof_satisfies_requirement(ctx, &res, require_canon) {
                                    return Ok(Some(res));
                                }
                                st.saw_non_canonical_proof = true;
                            }
                        }
                    }
                } else if let Some(trace) = &mut st.trace {
                    trace.direct(
                        rec_depth,
                        src_pf,
                        goal,
                        &prem,
                        if forward { "forward" } else { "reverse" },
                    );
                }
                st.truncate_auto(saved);
            }
            DeferredRule::Quantified {
                src_idx,
                eliminations,
                raw_premises,
                subst_terms,
                needs_sym,
            } => {
                let (src_pf, src_canon) = &sources[src_idx];
                let saved = st.auto_len();
                let mut prem_pfs = Vec::with_capacity(raw_premises.len());
                let mut all_ok = true;
                let mut any_canon = *src_canon;
                for raw_p in &raw_premises {
                    let inst_p = instantiate_slots(raw_p, &subst_terms);
                    let Ok(prem_sc) = ctx.scoped_term(&inst_p) else {
                        all_ok = false;
                        break;
                    };
                    if let Some(pp) =
                        discharge_rule_premise(st, ctx, &prem_sc, depth - 1, rec_depth + 1)?
                    {
                        any_canon |= st.proof_satisfies_requirement(ctx, &pp, true);
                        prem_pfs.push(pp);
                    } else {
                        if let Some(trace) = &mut st.trace {
                            trace.unproved(
                                rec_depth,
                                src_pf,
                                goal,
                                &eliminations,
                                &subst_terms,
                                needs_sym,
                                prem_pfs.len(),
                                &prem_sc,
                            );
                        }
                        st.note_failure(ObviousError::AntecedentUnavailable);
                        all_ok = false;
                        break;
                    }
                }
                if !all_ok {
                    st.truncate_auto(saved);
                    continue;
                }
                if let Some(built) = apply_matched_rule(
                    st,
                    ctx,
                    goal,
                    src_pf,
                    &eliminations,
                    &subst_terms,
                    &prem_pfs,
                    needs_sym,
                )? {
                    if !require_canon
                        || any_canon
                        || st.proof_satisfies_requirement(ctx, &built, true)
                    {
                        return Ok(Some(built));
                    }
                    st.saw_non_canonical_proof = true;
                }
                st.truncate_auto(saved);
            }
        }
    }
    Ok(None)
}

type ConclusionMatch = (Vec<Option<CanonicalTerm<GlobalId>>>, bool);

/// Preserve direct orientation first, trying symmetry only for equality.
fn match_conclusion(
    st: &mut DriverState<'_>,
    goal: &ScopedCheckedCore<GlobalId>,
    rule: &crate::obvious::match_term::CompiledRule,
) -> Result<Option<ConclusionMatch>, ObviousError> {
    let mut attempt = |pattern: &CanonicalTerm<GlobalId>, needs_sym| {
        let mut slots = vec![None; rule.binder_types.len()];
        let mut work = st.focused_work;
        let matched = match_template_exactly(
            pattern,
            goal.term(),
            &rule.binder_types,
            &mut slots,
            &mut work,
            ObviousLimit::FocusedWorkLimit,
        );
        st.commit_focused(work);
        Ok::<_, ObviousError>(matched?.then_some((slots, needs_sym)))
    };
    if let Some(matched) = attempt(&rule.result_template, false)? {
        return Ok(Some(matched));
    }
    if let (CanonicalTerm::Eq(ty, l, r), CanonicalTerm::Eq(ty_goal, _, _)) =
        (&rule.result_template, goal.term())
    {
        if ty == ty_goal {
            return attempt(&CanonicalTerm::Eq(ty.clone(), r.clone(), l.clone()), true);
        }
    }
    Ok(None)
}

#[allow(clippy::too_many_arguments)]
fn apply_matched_rule(
    st: &mut DriverState<'_>,
    ctx: &ProofContext<GlobalId>,
    goal: &ScopedCheckedCore<GlobalId>,
    source: &BuiltProof<GlobalId>,
    eliminations: &[EliminationStep],
    subst: &[CanonicalTerm<GlobalId>],
    premises: &[BuiltProof<GlobalId>],
    needs_sym: bool,
) -> Result<Option<BuiltProof<GlobalId>>, ObviousError> {
    let Some(mut proof) = apply_rule_elims(st, ctx, source.clone(), eliminations, subst, premises)?
    else {
        return Ok(None);
    };
    if needs_sym {
        let Some(sym) = st.try_eq_sym(ctx, proof)? else {
            return Ok(None);
        };
        proof = sym;
    }
    if proof.statement() == goal {
        Ok(Some(proof))
    } else {
        try_convert_proof(
            ctx,
            &mut st.pool,
            &mut st.stats.conversion_work_consumed,
            proof,
            goal,
        )
    }
}

pub(super) fn push_split_source(
    out: &mut Vec<(BuiltProof<GlobalId>, bool)>,
    root: BuiltProof<GlobalId>,
    is_canon: bool,
    cap: usize,
) {
    let mut stack = vec![root];
    let mut count = 0usize;
    let mut internal = 0usize;
    while let Some(cur) = stack.pop() {
        if count >= cap || internal >= cap * 4 {
            break;
        }
        if matches!(cur.statement().term(), CanonicalTerm::And(_, _)) {
            internal += 1;
            if let Ok(r) = conjunction_right_proof(cur.clone()) {
                stack.push(r);
            }
            if let Ok(l) = conjunction_left_proof(cur) {
                stack.push(l);
            }
        } else {
            count += 1;
            out.push((cur, is_canon));
        }
    }
}

/// 2-step rule-conclusion completion for undetermined parameters in parent-inheritance / chaining
/// rules (e.g. `∀S, X, G. rel_coord_struct(S, X, G) → coordinate_datum(S)` where `S` is bound to
/// `GeneratedCoordinates(g0, x0, a0)` and another cited theorem produces
/// `rel_coord_struct(GeneratedCoordinates(?g, ?x, ?a), ?x, ?g)`!). Purely suggests candidate
/// substitutions — every premise is still proved and kernel-checked by `discharge_rule_premise`.
fn complete_focused_subst_via_cited_rules(
    binder_types: &[CoreType],
    premise_leaves: &[crate::obvious::match_term::PremisePattern],
    init: &[Option<CanonicalTerm<GlobalId>>],
    out: &mut Vec<Vec<CanonicalTerm<GlobalId>>>,
    cap: usize,
    st: &mut DriverState<'_>,
) -> Result<(), ObviousError> {
    let arity = binder_types.len();
    let dummy_full: Vec<CanonicalTerm<GlobalId>> = init
        .iter()
        .map(|o| o.clone().unwrap_or(CanonicalTerm::Truth))
        .collect();
    for leaf in premise_leaves {
        if out.len() >= cap {
            break;
        }
        if !leaf.positive || !matches!(leaf.formula, CanonicalTerm::App(_, _)) {
            continue;
        }
        if !leaf.free_slots.iter().any(|&s| init[s].is_none())
            || !leaf.free_slots.iter().any(|&s| init[s].is_some())
        {
            continue;
        }
        let (p_head, p_args) = leaf.formula.application_spine();
        if !matches!(p_head, CanonicalTerm::Global(_)) || p_args.len() < 2 {
            continue;
        }
        for (_, fact) in st.cited_imports {
            if out.len() >= cap {
                break;
            }
            if !matches!(fact.term(), CanonicalTerm::Forall(_, _)) {
                continue;
            }
            for c_rule in compile_projected_rules(fact.term(), 8) {
                if out.len() >= cap {
                    break;
                }
                if !c_rule.result_positive
                    || !matches!(c_rule.result_template, CanonicalTerm::App(_, _))
                {
                    continue;
                }
                let (c_head, c_args) = c_rule.result_template.application_spine();
                if c_head != p_head || c_args.len() != p_args.len() {
                    continue;
                }
                let c_arity = c_rule.binder_types.len();
                let mut c_sub: Vec<Option<CanonicalTerm<GlobalId>>> = vec![None; c_arity];
                let mut matched_ground = true;
                for (&pa, &ca) in p_args.iter().zip(c_args.iter()) {
                    let mut p_slots = std::collections::BTreeSet::new();
                    crate::notion::formula_index::collect_outer_binder_slots(
                        pa,
                        arity,
                        &mut p_slots,
                    );
                    if p_slots.iter().all(|&s| init[s].is_some()) {
                        let ground_pa = instantiate_slots(pa, &dummy_full);
                        let mut w = st.focused_work;
                        let ok_res = match_template_exactly(
                            ca,
                            &ground_pa,
                            &c_rule.binder_types,
                            &mut c_sub,
                            &mut w,
                            ObviousLimit::FocusedWorkLimit,
                        );
                        st.commit_focused(w);
                        let ok = ok_res?;
                        if !ok {
                            matched_ground = false;
                            break;
                        }
                    }
                }
                if !matched_ground {
                    continue;
                }
                let c_dummy: Vec<CanonicalTerm<GlobalId>> = c_sub
                    .iter()
                    .map(|o| o.clone().unwrap_or(CanonicalTerm::Truth))
                    .collect();
                let mut trial = init.to_vec();
                let mut ok_fill = true;
                for (&pa, &ca) in p_args.iter().zip(c_args.iter()) {
                    let mut p_slots = std::collections::BTreeSet::new();
                    crate::notion::formula_index::collect_outer_binder_slots(
                        pa,
                        arity,
                        &mut p_slots,
                    );
                    if p_slots.iter().all(|&s| trial[s].is_some()) {
                        continue;
                    }
                    let mut c_slots = std::collections::BTreeSet::new();
                    crate::notion::formula_index::collect_outer_binder_slots(
                        ca,
                        c_arity,
                        &mut c_slots,
                    );
                    if !c_slots.iter().all(|&s| c_sub[s].is_some()) {
                        ok_fill = false;
                        break;
                    }
                    let ground_ca = instantiate_slots(ca, &c_dummy);
                    let mut w = st.focused_work;
                    let ok_res = match_template_exactly(
                        pa,
                        &ground_ca,
                        binder_types,
                        &mut trial,
                        &mut w,
                        ObviousLimit::FocusedWorkLimit,
                    );
                    st.commit_focused(w);
                    let ok = ok_res?;
                    if !ok {
                        ok_fill = false;
                        break;
                    }
                }
                if ok_fill && trial.iter().all(Option::is_some) {
                    let full: Vec<CanonicalTerm<GlobalId>> =
                        trial.into_iter().map(Option::unwrap).collect();
                    if !out.contains(&full) {
                        out.push(full);
                    }
                }
            }
        }
    }
    Ok(())
}

pub(super) fn complete_focused_subst(
    binder_types: &[CoreType],
    premise_leaves: &[crate::obvious::match_term::PremisePattern],
    ground_facts: &[CanonicalTerm<GlobalId>],
    init: Vec<Option<CanonicalTerm<GlobalId>>>,
    out: &mut Vec<Vec<CanonicalTerm<GlobalId>>>,
    cap: usize,
    st: &mut DriverState<'_>,
) -> Result<(), ObviousError> {
    let arity = binder_types.len();
    let mut work = vec![init];
    while let Some(sub) = work.pop() {
        if out.len() >= cap {
            break;
        }
        if sub.iter().all(Option::is_some) {
            let full: Vec<CanonicalTerm<GlobalId>> = sub.into_iter().map(Option::unwrap).collect();
            if !out.contains(&full) {
                out.push(full);
            }
            continue;
        }
        // Rank unbound premise leaves: positive non-equality first, then positive equality, then negative.
        // If one leaf yields 0 direct matches (e.g. a derived `α ≠ ∅` or header `Let` equality not present
        // literally in `ground_facts`), advance to the next unbound leaf before discarding `sub`!
        let mut unbound_leaves: Vec<usize> = premise_leaves
            .iter()
            .enumerate()
            .filter(|(_, l)| l.free_slots.iter().any(|&s| sub[s].is_none()))
            .map(|(i, _)| i)
            .collect();
        if unbound_leaves.is_empty() {
            continue;
        }
        unbound_leaves.sort_by_key(|&i| {
            let l = &premise_leaves[i];
            if !l.positive {
                2u8
            } else if matches!(l.formula, CanonicalTerm::Eq(_, _, _)) {
                1u8
            } else {
                0u8
            }
        });
        for li in unbound_leaves {
            let leaf = &premise_leaves[li];
            let mut matched_any = false;
            // Reflexive equality self-match for header-`Let` rules (`∀α, I. I = f(α) → P(I)` matched
            // against `P(f(a))` sets `I := f(a)`, leaving `f(a) = f(α)` which self-matches `α := a`!).
            if leaf.positive {
                if let CanonicalTerm::Eq(_, l, r) = &leaf.formula {
                    let mut l_slots = std::collections::BTreeSet::new();
                    let mut r_slots = std::collections::BTreeSet::new();
                    crate::notion::formula_index::collect_outer_binder_slots(
                        l,
                        arity,
                        &mut l_slots,
                    );
                    crate::notion::formula_index::collect_outer_binder_slots(
                        r,
                        arity,
                        &mut r_slots,
                    );
                    let l_ground = l_slots.iter().all(|&s| sub[s].is_some());
                    let r_ground = r_slots.iter().all(|&s| sub[s].is_some());
                    if l_ground != r_ground {
                        let dummy_full: Vec<CanonicalTerm<GlobalId>> = sub
                            .iter()
                            .map(|o| o.clone().unwrap_or(CanonicalTerm::Truth))
                            .collect();
                        let (pat_side, ground_side) = if l_ground {
                            (r.as_ref(), instantiate_slots(l, &dummy_full))
                        } else {
                            (l.as_ref(), instantiate_slots(r, &dummy_full))
                        };
                        let mut trial = sub.clone();
                        let mut w = st.focused_work;
                        let ok_res = match_template_exactly(
                            pat_side,
                            &ground_side,
                            binder_types,
                            &mut trial,
                            &mut w,
                            ObviousLimit::FocusedWorkLimit,
                        );
                        st.commit_focused(w);
                        let ok = ok_res?;
                        if ok && trial != sub {
                            matched_any = true;
                            work.push(trial);
                        }
                    }
                }
            }
            let pat_full = if leaf.positive {
                leaf.formula.clone()
            } else {
                CanonicalTerm::not(leaf.formula.clone())
            };
            let swapped_eq = if leaf.positive {
                if let CanonicalTerm::Eq(ty, l, r) = &leaf.formula {
                    Some(CanonicalTerm::eq_term(
                        ty.clone(),
                        r.as_ref().clone(),
                        l.as_ref().clone(),
                    ))
                } else {
                    None
                }
            } else {
                None
            };
            for gf in ground_facts {
                if work.len() >= cap * 2 {
                    break;
                }
                let mut trial = sub.clone();
                let mut w = st.focused_work;
                let ok_res = match_template_exactly(
                    &pat_full,
                    gf,
                    binder_types,
                    &mut trial,
                    &mut w,
                    ObviousLimit::FocusedWorkLimit,
                );
                st.commit_focused(w);
                let ok = ok_res?;
                if ok {
                    matched_any = true;
                    work.push(trial);
                } else if let Some(ref sw) = swapped_eq {
                    if work.len() < cap * 2 {
                        let mut trial2 = sub.clone();
                        let mut w2 = st.focused_work;
                        let ok2_res = match_template_exactly(
                            sw,
                            gf,
                            binder_types,
                            &mut trial2,
                            &mut w2,
                            ObviousLimit::FocusedWorkLimit,
                        );
                        st.commit_focused(w2);
                        let ok2 = ok2_res?;
                        if ok2 {
                            matched_any = true;
                            work.push(trial2);
                        }
                    }
                }
            }
            if matched_any {
                break;
            }
        }
    }
    Ok(())
}

pub(super) fn apply_rule_elims(
    st: &mut DriverState<'_>,
    ctx: &ProofContext<GlobalId>,
    mut cur: BuiltProof<GlobalId>,
    elims: &[EliminationStep],
    subst: &[CanonicalTerm<GlobalId>],
    prems: &[BuiltProof<GlobalId>],
) -> Result<Option<BuiltProof<GlobalId>>, ObviousError> {
    for step in elims {
        cur = match step {
            EliminationStep::Instantiate(slot) => {
                let Ok(arg) = ctx.scoped_term(&subst[*slot]) else {
                    return Ok(None);
                };
                let Ok(next) = forall_elimination_proof(cur, arg) else {
                    return Ok(None);
                };
                next
            }
            EliminationStep::ApplyPremise(pidx) => {
                let Ok(next) = implication_elimination_proof(cur, prems[*pidx].clone()) else {
                    return Ok(None);
                };
                next
            }
            EliminationStep::ApplyPremiseDisj { premise_idx, left } => {
                let Some((prem_sc, _)) = open_scoped_implication(cur.statement()) else {
                    return Ok(None);
                };
                let Some((dl, dr)) = split_scoped_disjunction(&prem_sc) else {
                    return Ok(None);
                };
                let disj_pf = if *left {
                    let Ok(d) = disjunction_left_proof(ctx, prems[*premise_idx].clone(), dr) else {
                        return Ok(None);
                    };
                    d
                } else {
                    let Ok(d) = disjunction_right_proof(ctx, dl, prems[*premise_idx].clone())
                    else {
                        return Ok(None);
                    };
                    d
                };
                let Ok(next) = implication_elimination_proof(cur, disj_pf) else {
                    return Ok(None);
                };
                next
            }
            EliminationStep::ConjLeft => {
                let Ok(next) = conjunction_left_proof(cur) else {
                    return Ok(None);
                };
                next
            }
            EliminationStep::ConjRight => {
                let Ok(next) = conjunction_right_proof(cur) else {
                    return Ok(None);
                };
                next
            }
            EliminationStep::IffApply {
                forward,
                premise_idx,
            } => {
                let oriented = if *forward {
                    cur
                } else {
                    let Some(sym) = st.try_eq_sym(ctx, cur)? else {
                        return Ok(None);
                    };
                    sym
                };
                let Ok(next) = equality_modus_ponens_proof(oriented, prems[*premise_idx].clone())
                else {
                    return Ok(None);
                };
                next
            }
        };
    }
    Ok(Some(cur))
}

/// Discharge one theorem premise during backward chaining:
/// 1. Try focused search (without full refutation first, fast!).
/// 2. If `premise_queries_rem > 0` (`ExistingPremiseQueries(2)`), run a bounded read-only
///    ground `RefutationSession` query (`obvious-premise-queries.tex`: De Morgan, excluded middle, etc.!).
fn discharge_rule_premise(
    st: &mut DriverState<'_>,
    ctx: &ProofContext<GlobalId>,
    prem: &ScopedCheckedCore<GlobalId>,
    depth: usize,
    rec_depth: usize,
) -> Result<Option<BuiltProof<GlobalId>>, ObviousError> {
    if let Some(p) = try_direct_hit(st, ctx, prem, false)? {
        return Ok(Some(p));
    }
    // Exact Haskell `Driver.hs:5970` (`permitsSeededScopeOpening`): speculative backward-chaining
    // theorem antecedents NEVER spend the root request's `SuppliedExistentials(2)` allowance,
    // and slice `focused_work` (<=16,384), `refutation_work` (<=16,384), `ConversionPool`
    // (<=1,000,000), `witness_attempts_rem` (<=4), and `hyp_unfolds_rem` (<=2) so a wrong
    // recursive antecedent cannot drain the root request budget (`R15-G7-P2-9`).
    let saved_auto = st.auto_len();
    let p_res = st.with_budget_slice(
        BudgetSlice {
            focused: Some(16_384),
            refutation: Some(16_384),
            pool: Some(1_000_000),
            witnesses: Some(4),
            existentials: Some(0),
            hyp_unfolds: Some(2),
            truncate_guards: true,
            ..Default::default()
        },
        |st| prove_focused(st, ctx, prem, depth.min(5), rec_depth, false, false),
    );
    match p_res {
        Ok(Some(p)) => return Ok(Some(p)),
        Err(e) if st.is_global_exhaustion(&e) => return Err(e),
        Ok(None) | Err(ObviousError::ResourceExhausted(_)) => {
            st.truncate_auto(saved_auto);
        }
        Err(e) => return Err(e),
    }
    if st.premise_queries_rem > 0 && st.refutation_work > 0 {
        st.premise_queries_rem -= 1;
        st.stats.premise_queries_started += 1;
        return run_ground_premise_query(st, ctx, prem);
    }
    Ok(None)
}
