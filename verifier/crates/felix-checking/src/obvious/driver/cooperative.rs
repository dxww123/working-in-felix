//! Ground probes and cooperative refutation with on-demand definition views.
use super::evidence::split_hyp_leaves_shallow;
use super::relevance::{primary_observation_head, RelevanceKeys};
use super::*;

/// Bounded read-only ground refutation query for `ExistingPremiseQueries(2)` (`Driver.hs`):
/// proves boolean/CC/small-E-match theorem antecedents (e.g. De Morgan, excluded middle,
/// `obvious-premise-queries.tex`) WITHOUT publishing transitive definition closures, WITHOUT
/// universal enumeration, WITHOUT overwriting `st.best_failure` (`AntecedentUnavailable`!),
/// and WITHOUT letting a speculative wrong rule instantiation (like `magma_mul_graph(reduct[A])`)
/// exhaust the root request's `10,000,000`-unit refutation budget!
pub(super) fn run_ground_premise_query(
    st: &mut DriverState<'_>,
    ctx: &ProofContext<GlobalId>,
    prem: &ScopedCheckedCore<GlobalId>,
) -> Result<Option<BuiltProof<GlobalId>>, ObviousError> {
    if st.refutation_work == 0 {
        return Ok(None);
    }
    let rem_branches = st
        .budget
        .branch_node_limit
        .saturating_sub(st.stats.branch_nodes_created)
        .min(64);
    if rem_branches == 0 {
        return Ok(None);
    }
    let rem_rules = st
        .budget
        .rule_instance_limit
        .saturating_sub(st.stats.rule_instances_admitted)
        .min(64);
    let mut inputs: Vec<RefutationInput> =
        Vec::with_capacity(ctx.hypotheses().len() + st.cited_imports.len());
    for h_ix in 0..ctx.hypotheses().len() {
        if let Ok(hp) = hypothesis_proof(ctx, HypothesisIx(h_ix)) {
            inputs.push(RefutationInput {
                proof: hp,
                is_canonical: false,
            });
        }
    }
    for (imp_ix, fact) in st.cited_imports {
        inputs.push(RefutationInput {
            proof: imported_proof(ctx, *imp_ix, fact),
            is_canonical: false,
        });
    }
    let slice_work = st.refutation_work.min(32_768);
    let limits = RefutationLimits {
        work_limit: slice_work,
        ground_term_limit: st.budget.ground_term_limit.min(8_192),
        branch_node_limit: rem_branches,
        rule_instance_limit: rem_rules,
        universals: crate::obvious::UniversalPolicy::Disabled,
        require_canonical: false,
    };
    let mut sess = match RefutationSession::start(ctx, inputs, prem, limits) {
        Ok(s) => s,
        Err(e @ ObviousError::ResourceExhausted(ObviousLimit::RefutationWorkLimit)) => {
            st.refutation_work = st.refutation_work.saturating_sub(slice_work);
            st.stats.refutation_work_consumed += slice_work;
            if st.refutation_work == 0 {
                return Err(e);
            }
            return Ok(None);
        }
        Err(_) => return Ok(None),
    };
    let prog = sess.advance(
        ctx,
        &mut st.pool,
        &mut st.stats.conversion_work_consumed,
        slice_work,
    );
    st.refutation_work = st.refutation_work.saturating_sub(sess.stats.work_consumed);
    st.stats.refutation_work_consumed += sess.stats.work_consumed;
    st.stats.branch_nodes_created += sess.stats.branch_nodes_created;
    st.stats.rule_instances_admitted += sess.stats.rule_instances_admitted;
    match prog {
        RefutationProgress::Proved(pf) => Ok(Some(pf)),
        RefutationProgress::Exhausted(
            e @ ObviousError::ResourceExhausted(
                ObviousLimit::ConversionPoolLimit | ObviousLimit::ConversionOperationLimit,
            ),
        ) => Err(e),
        _ => Ok(None),
    }
}

/// Zero-split, zero-rule local alpha + congruence-closure check used inside focused premises
/// (`allow_refutation == false`). Handles `a = b, P(a) ⊢ P(b)`, `a = b, c = b ⊢ f(a) = f(c)`,
/// `A =_Prop B, A ⊢ B`, and direct contradictory pairs without touching `st.best_failure` or
/// `ExistingPremiseQueries(2)`.
pub(super) fn try_prove_by_local_cc(
    st: &mut DriverState<'_>,
    ctx: &ProofContext<GlobalId>,
    goal: &ScopedCheckedCore<GlobalId>,
    require_canon: bool,
) -> Result<Option<BuiltProof<GlobalId>>, ObviousError> {
    if st.refutation_work == 0 || (ctx.hypotheses().is_empty() && st.cited_imports.is_empty()) {
        return Ok(None);
    }
    let has_useful_leaf = |t: &CanonicalTerm<GlobalId>| -> bool {
        split_hyp_leaves_shallow(t, 32).into_iter().any(|leaf| {
            matches!(
                leaf,
                CanonicalTerm::Eq(_, _, _) | CanonicalTerm::Not(_) | CanonicalTerm::Falsum
            )
        })
    };
    let mut worth_running = matches!(
        goal.term(),
        CanonicalTerm::Or(_, _) | CanonicalTerm::Not(_) | CanonicalTerm::Falsum
    );
    if !worth_running {
        worth_running = ctx.hypotheses().iter().any(|h| has_useful_leaf(h.term()));
    }
    if !worth_running {
        worth_running = st.cited_imports.iter().any(|(_, fact)| {
            let mut inner = fact.term();
            while let CanonicalTerm::Forall(_, b) = inner {
                inner = b.as_ref();
            }
            if matches!(fact.term(), CanonicalTerm::Forall(_, _)) {
                matches!(inner, CanonicalTerm::Eq(CoreType::Set, _, _))
            } else {
                has_useful_leaf(fact.term())
            }
        });
    }
    if !worth_running {
        return Ok(None);
    }
    let mut inputs: Vec<RefutationInput> =
        Vec::with_capacity(ctx.hypotheses().len() + st.cited_imports.len());
    for h_ix in 0..ctx.hypotheses().len() {
        if let Ok(hp) = hypothesis_proof(ctx, HypothesisIx(h_ix)) {
            let is_c = require_canon && st.proof_satisfies_requirement(ctx, &hp, true);
            inputs.push(RefutationInput {
                proof: hp,
                is_canonical: is_c,
            });
        }
    }
    let mut has_unit_eq_rule = false;
    for (imp_ix, fact) in st.cited_imports {
        let mut inner = fact.term();
        while let CanonicalTerm::Forall(_, b) = inner {
            inner = b.as_ref();
        }
        let is_ground = !matches!(fact.term(), CanonicalTerm::Forall(_, _));
        let is_unit_set_eq = !is_ground && matches!(inner, CanonicalTerm::Eq(CoreType::Set, _, _));
        if is_ground || is_unit_set_eq {
            if is_unit_set_eq {
                has_unit_eq_rule = true;
            }
            let ip = imported_proof(ctx, *imp_ix, fact);
            let is_c = require_canon && st.defs.canonical_import_terms.contains(fact.term());
            inputs.push(RefutationInput {
                proof: ip,
                is_canonical: is_c,
            });
        }
    }
    let rem_branches = st
        .budget
        .branch_node_limit
        .saturating_sub(st.stats.branch_nodes_created);
    if rem_branches == 0 {
        return Ok(None);
    }
    let rem_rules = st
        .budget
        .rule_instance_limit
        .saturating_sub(st.stats.rule_instances_admitted);
    let slice_work = st.refutation_work.min(16_384);
    let limits = RefutationLimits {
        work_limit: slice_work,
        ground_term_limit: st.budget.ground_term_limit.min(4_096),
        branch_node_limit: 1.min(rem_branches),
        rule_instance_limit: if has_unit_eq_rule {
            32.min(rem_rules)
        } else {
            0
        },
        universals: crate::obvious::UniversalPolicy::Disabled,
        require_canonical: require_canon,
    };
    let mut sess = match RefutationSession::start(ctx, inputs, goal, limits) {
        Ok(s) => s,
        Err(e @ ObviousError::ResourceExhausted(ObviousLimit::RefutationWorkLimit)) => {
            st.refutation_work = st.refutation_work.saturating_sub(slice_work);
            st.stats.refutation_work_consumed += slice_work;
            if st.refutation_work == 0 {
                return Err(e);
            }
            return Ok(None);
        }
        Err(_) => return Ok(None),
    };
    let prog = sess.advance(
        ctx,
        &mut st.pool,
        &mut st.stats.conversion_work_consumed,
        slice_work,
    );
    st.refutation_work = st.refutation_work.saturating_sub(sess.stats.work_consumed);
    st.stats.refutation_work_consumed += sess.stats.work_consumed;
    st.stats.rule_instances_admitted += sess.stats.rule_instances_admitted;
    st.stats.branch_nodes_created += sess.stats.branch_nodes_created;
    match prog {
        RefutationProgress::Proved(pf) => Ok(Some(pf)),
        RefutationProgress::Saturated {
            missing_canonical: true,
        } => {
            st.saw_non_canonical_proof = true;
            Ok(None)
        }
        RefutationProgress::Exhausted(
            e @ ObviousError::ResourceExhausted(
                ObviousLimit::ConversionPoolLimit | ObviousLimit::ConversionOperationLimit,
            ),
        ) => Err(e),
        _ => Ok(None),
    }
}

/// Lightweight ground refutation probe (`branch<=64, rule<=256, work<=32_768`, no definition
/// publishing, no universal enumeration) run BEFORE unfolding a defined `Predicate`/`Membership`
/// goal so immediate boolean/CC goals (`P ∨ Q, ¬Q ⊢ P`) close without unfolding while goals with
/// quantifiers inside their definiens (`orderEmbedding(...)`) keep the full request refutation budget.
pub(super) fn run_fast_ground_probe(
    st: &mut DriverState<'_>,
    ctx: &ProofContext<GlobalId>,
    goal: &ScopedCheckedCore<GlobalId>,
    require_canon: bool,
) -> Result<Option<BuiltProof<GlobalId>>, ObviousError> {
    if st.refutation_work == 0 {
        return Ok(None);
    }
    let rem_branches = st
        .budget
        .branch_node_limit
        .saturating_sub(st.stats.branch_nodes_created)
        .min(64);
    if rem_branches == 0 {
        return Ok(None);
    }
    let rem_rules = st
        .budget
        .rule_instance_limit
        .saturating_sub(st.stats.rule_instances_admitted)
        .min(256);
    let mut inputs: Vec<RefutationInput> =
        Vec::with_capacity(ctx.hypotheses().len() + st.cited_imports.len());
    for h_ix in 0..ctx.hypotheses().len() {
        if let Ok(hp) = hypothesis_proof(ctx, HypothesisIx(h_ix)) {
            let is_c = require_canon && st.proof_satisfies_requirement(ctx, &hp, true);
            inputs.push(RefutationInput {
                proof: hp,
                is_canonical: is_c,
            });
        }
    }
    for (imp_ix, fact) in st.cited_imports {
        let ip = imported_proof(ctx, *imp_ix, fact);
        let is_c = require_canon && st.defs.canonical_import_terms.contains(fact.term());
        inputs.push(RefutationInput {
            proof: ip,
            is_canonical: is_c,
        });
    }
    let slice_work = st.refutation_work.min(32_768);
    let limits = RefutationLimits {
        work_limit: slice_work,
        ground_term_limit: st.budget.ground_term_limit.min(8_192),
        branch_node_limit: rem_branches,
        rule_instance_limit: rem_rules,
        universals: crate::obvious::UniversalPolicy::Disabled,
        require_canonical: require_canon,
    };
    let mut sess = match RefutationSession::start(ctx, inputs, goal, limits) {
        Ok(s) => s,
        Err(e @ ObviousError::ResourceExhausted(ObviousLimit::RefutationWorkLimit)) => {
            st.refutation_work = st.refutation_work.saturating_sub(slice_work);
            st.stats.refutation_work_consumed += slice_work;
            if st.refutation_work == 0 {
                return Err(e);
            }
            return Ok(None);
        }
        Err(_) => return Ok(None),
    };
    let prog = sess.advance(
        ctx,
        &mut st.pool,
        &mut st.stats.conversion_work_consumed,
        slice_work,
    );
    st.refutation_work = st.refutation_work.saturating_sub(sess.stats.work_consumed);
    st.stats.refutation_work_consumed += sess.stats.work_consumed;
    st.stats.branch_nodes_created += sess.stats.branch_nodes_created;
    st.stats.rule_instances_admitted += sess.stats.rule_instances_admitted;
    match prog {
        RefutationProgress::Proved(pf) => Ok(Some(pf)),
        RefutationProgress::Saturated {
            missing_canonical: true,
        } => {
            st.saw_non_canonical_proof = true;
            Ok(None)
        }
        RefutationProgress::Exhausted(
            e @ ObviousError::ResourceExhausted(
                ObviousLimit::ConversionPoolLimit | ObviousLimit::ConversionOperationLimit,
            ),
        ) => Err(e),
        _ => Ok(None),
    }
}

/// Cooperative resumable certified `RefutationSession` + lazy canonical `DefinitionCatalogue`
/// equation/fact publication (`resume_with_input`, up to `fact_domain_limit` passes!).
pub(super) fn run_cooperative_refutation(
    st: &mut DriverState<'_>,
    ctx: &ProofContext<GlobalId>,
    goal: &ScopedCheckedCore<GlobalId>,
    require_canon: bool,
    allow_irrelevant_defs: bool,
    can_open_existential_later: bool,
) -> Result<(Option<BuiltProof<GlobalId>>, bool), ObviousError> {
    if st.refutation_work == 0 {
        return Ok((None, false));
    }
    let mut inputs: Vec<RefutationInput> = Vec::new();
    for h_ix in 0..ctx.hypotheses().len() {
        if let Ok(hp) = hypothesis_proof(ctx, HypothesisIx(h_ix)) {
            let is_c = st.proof_satisfies_requirement(ctx, &hp, true);
            inputs.push(RefutationInput {
                proof: hp,
                is_canonical: is_c,
            });
        }
    }
    for (imp_ix, fact) in st.cited_imports {
        let ip = imported_proof(ctx, *imp_ix, fact);
        let is_c = st.defs.canonical_import_terms.contains(fact.term());
        inputs.push(RefutationInput {
            proof: ip,
            is_canonical: is_c,
        });
    }
    let rem_branches = st
        .budget
        .branch_node_limit
        .saturating_sub(st.stats.branch_nodes_created);
    if rem_branches == 0 {
        return Ok((None, false));
    }
    let rem_rules = st
        .budget
        .rule_instance_limit
        .saturating_sub(st.stats.rule_instances_admitted);
    let rem_universals = match st.policy.universals {
        crate::obvious::UniversalPolicy::Disabled => crate::obvious::UniversalPolicy::Disabled,
        crate::obvious::UniversalPolicy::Existing(a) => {
            let left = a.saturating_sub(st.stats.universal_attempts);
            if left == 0 {
                crate::obvious::UniversalPolicy::Disabled
            } else {
                crate::obvious::UniversalPolicy::Existing(left)
            }
        }
        crate::obvious::UniversalPolicy::Hinted(a, h) => {
            let left_a = a.saturating_sub(st.stats.universal_attempts);
            let left_h = h.saturating_sub(st.stats.universal_hint_steps);
            if left_a == 0 {
                crate::obvious::UniversalPolicy::Disabled
            } else if left_h == 0 {
                crate::obvious::UniversalPolicy::Existing(left_a)
            } else {
                crate::obvious::UniversalPolicy::Hinted(left_a, left_h)
            }
        }
    };
    let limits = RefutationLimits {
        work_limit: st.refutation_work,
        ground_term_limit: st.budget.ground_term_limit,
        branch_node_limit: rem_branches,
        rule_instance_limit: rem_rules,
        universals: rem_universals,
        require_canonical: require_canon,
    };
    let mut sess = match RefutationSession::start(ctx, inputs, goal, limits) {
        Ok(s) => s,
        Err(ObviousError::ResourceExhausted(lim)) => {
            if lim == ObviousLimit::RefutationWorkLimit {
                st.stats.refutation_work_consumed += st.refutation_work;
                st.refutation_work = 0;
            }
            return Err(ObviousError::ResourceExhausted(lim));
        }
        Err(_) => return Ok((None, false)),
    };

    let mut published_defs: HashSet<CanonicalTerm<GlobalId>> = HashSet::new();
    let mut scanned_formula_ids: HashSet<usize> = HashSet::new();
    let mut rel_rounds_done = 0usize;
    let mut fallback_rounds_done = 0usize;
    let mut skipped_irrelevant = false;
    let defer_empty_keys_for_exists = !allow_irrelevant_defs
        && can_open_existential_later
        && st.existential_openings_rem > 0
        && matches!(goal.term(), CanonicalTerm::Falsum)
        && ctx.hypotheses().iter().any(|h| {
            split_hyp_leaves_shallow(h.term(), 16)
                .into_iter()
                .any(|leaf| matches!(leaf, CanonicalTerm::Exists(_, _)))
        });
    let max_def_rounds = if st.defs.is_empty() {
        0
    } else {
        st.budget.fact_domain_limit.max(3)
    };
    let mut prev_work = 0usize;

    loop {
        let prog = sess.advance(
            ctx,
            &mut st.pool,
            &mut st.stats.conversion_work_consumed,
            REFUTATION_QUANTUM,
        );
        let delta = sess.stats.work_consumed.saturating_sub(prev_work);
        prev_work = sess.stats.work_consumed;
        st.refutation_work = st.refutation_work.saturating_sub(delta);
        st.stats.refutation_work_consumed += delta;

        match prog {
            RefutationProgress::Proved(pf) => {
                st.stats.branch_nodes_created += sess.stats.branch_nodes_created;
                st.stats.rule_instances_admitted += sess.stats.rule_instances_admitted;
                st.stats.universal_attempts += sess.stats.universal_attempts;
                st.stats.universal_hint_steps += sess.stats.universal_hint_steps;
                return Ok((Some(pf), false));
            }
            RefutationProgress::Pending => {
                if st.refutation_work == 0 {
                    return Err(ObviousError::ResourceExhausted(
                        ObviousLimit::RefutationWorkLimit,
                    ));
                }
                continue;
            }
            RefutationProgress::Saturated { missing_canonical } => {
                if missing_canonical {
                    st.saw_non_canonical_proof = true;
                }
                // Try lazily publishing newly unfolded canonical definition views into the
                // LIVE `RefutationSession` via `resume_with_input`, prioritizing goal-relevant
                // formulas first so unrelated structure hypotheses (e.g. `ring(R)`) do not flood
                // congruence closure before focused goal unfolding / existential opening runs!
                let can_rel = rel_rounds_done < max_def_rounds;
                let can_fb = fallback_rounds_done < max_def_rounds;
                if can_rel || can_fb {
                    let (added, used_fallback, deferred_irr) = publish_definition_views_to_session(
                        st,
                        ctx,
                        goal.term(),
                        &mut sess,
                        &mut published_defs,
                        &mut scanned_formula_ids,
                        can_rel,
                        can_fb && allow_irrelevant_defs,
                        defer_empty_keys_for_exists,
                    )?;
                    if deferred_irr {
                        skipped_irrelevant = true;
                    }
                    if used_fallback {
                        fallback_rounds_done += 1;
                    } else if added > 0 {
                        rel_rounds_done += 1;
                    }
                    if added > 0 {
                        continue;
                    }
                }
                st.stats.branch_nodes_created += sess.stats.branch_nodes_created;
                st.stats.rule_instances_admitted += sess.stats.rule_instances_admitted;
                st.stats.universal_attempts += sess.stats.universal_attempts;
                st.stats.universal_hint_steps += sess.stats.universal_hint_steps;
                st.note_failure(if missing_canonical {
                    ObviousError::CanonicalDefinitionEvidenceRequired
                } else {
                    ObviousError::RefutationSaturated
                });
                return Ok((None, skipped_irrelevant));
            }
            RefutationProgress::Exhausted(e) => {
                st.stats.branch_nodes_created += sess.stats.branch_nodes_created;
                st.stats.rule_instances_admitted += sess.stats.rule_instances_admitted;
                st.stats.universal_attempts += sess.stats.universal_attempts;
                st.stats.universal_hint_steps += sess.stats.universal_hint_steps;
                match e {
                    ObviousError::ResourceExhausted(
                        ObviousLimit::RefutationWorkLimit
                        | ObviousLimit::ConversionPoolLimit
                        | ObviousLimit::ConversionOperationLimit,
                    ) => return Err(e),
                    _ => {
                        st.note_failure(e);
                        return Ok((None, false));
                    }
                }
            }
        }
    }
}

/// Inspect ground formulas & terms currently in `sess.catalogue` and publish specialized
/// canonical definition equations `f(args) = rhs` and `(e ∈ S(args)) = rhs` via `resume_with_input`!
#[allow(clippy::too_many_arguments)]
fn publish_definition_views_to_session(
    st: &mut DriverState<'_>,
    ctx: &ProofContext<GlobalId>,
    goal_term: &CanonicalTerm<GlobalId>,
    sess: &mut RefutationSession,
    published: &mut HashSet<CanonicalTerm<GlobalId>>,
    scanned_formula_ids: &mut HashSet<usize>,
    allow_relevant: bool,
    allow_fallback: bool,
    defer_empty_keys_for_exists: bool,
) -> Result<(usize, bool, bool), ObviousError> {
    let mut direct_keys = RelevanceKeys::from_term(goal_term);
    if direct_keys.is_empty() {
        for (_, fact) in st.cited_imports {
            direct_keys.extend_from_term(fact.term());
        }
    }
    let mut keys = direct_keys.clone();
    keys.close_under_exact_equalities(ctx, goal_term);
    let mut new_proofs: Vec<BuiltProof<GlobalId>> = Vec::new();
    let fcount = sess.catalogue.formula_count().min(384);
    let mut scored: Vec<(usize, usize, CanonicalTerm<GlobalId>)> = Vec::new();
    for i in 0..fcount {
        if scanned_formula_ids.contains(&i) {
            continue;
        }
        let ft = sess
            .catalogue
            .formula_term(crate::obvious::search::FormulaId(i as u32))
            .clone();
        let core_ft = match &ft {
            CanonicalTerm::Not(inner) => inner.as_ref(),
            other => other,
        };
        let local_pred_bonus = if !st.defs.local_views.is_empty()
            && matches!(core_ft, CanonicalTerm::App(_, _))
            && matches!(core_ft.application_spine().0, CanonicalTerm::Bound(_))
        {
            1_000
        } else {
            0
        };
        let sc = direct_keys
            .score(&ft)
            .saturating_mul(8)
            .saturating_add(keys.score(&ft))
            .saturating_add(local_pred_bonus);
        scored.push((sc, i, ft));
    }
    scored.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
    let mut head_counts: HashMap<Option<GlobalId>, usize> = HashMap::new();
    let mut formula_terms: Vec<(usize, usize, usize, CanonicalTerm<GlobalId>)> =
        Vec::with_capacity(fcount);
    for (sc, i, ft) in scored {
        let hk = primary_observation_head(&ft);
        let entry = head_counts.entry(hk).or_insert(0);
        let occ = *entry;
        *entry += 1;
        formula_terms.push((occ, sc, i, ft));
    }
    formula_terms.sort_by(|a, b| {
        a.0.cmp(&b.0)
            .then_with(|| b.1.cmp(&a.1))
            .then_with(|| a.2.cmp(&b.2))
    });
    let collect_tier = |st: &mut DriverState<'_>,
                        published: &mut HashSet<CanonicalTerm<GlobalId>>,
                        scanned: &mut HashSet<usize>,
                        new_proofs: &mut Vec<BuiltProof<GlobalId>>,
                        only_relevant: bool|
     -> Result<(), ObviousError> {
        for (_, sc, fidx, ft) in &formula_terms {
            if only_relevant && *sc == 0 {
                continue;
            }
            if !only_relevant && *sc > 0 {
                continue;
            }
            if new_proofs.len() >= 32 {
                break;
            }
            let mut hit_cap = false;
            for obs in observe_proposition_roots(ft) {
                if new_proofs.len() >= 32 {
                    hit_cap = true;
                    break;
                }
                let mut w = st.focused_work;
                let specs_res = st.specialize_for_observation(ctx, &obs, &mut w);
                st.commit_focused(w);
                let specs = specs_res?;
                for (_, eq_pf) in specs {
                    if published.insert(eq_pf.statement().term().clone()) {
                        new_proofs.push(eq_pf);
                    }
                }
            }
            // Also unfold nested defined `Global` subterms (`f(c)` where `c` is defined).
            for (gid, args, full_t) in collect_nested_defined_terms(ft, &st.defs, 12) {
                if new_proofs.len() >= 32 {
                    hit_cap = true;
                    break;
                }
                let specs = st.defs.specialize_global_app_inner(
                    ctx,
                    gid,
                    &args,
                    &full_t,
                    &mut st.auto_imports,
                    st.cited_imports,
                    &mut st.pool,
                    &mut st.stats.conversion_work_consumed,
                )?;
                for eq_pf in specs {
                    if published.insert(eq_pf.statement().term().clone()) {
                        new_proofs.push(eq_pf);
                    }
                }
            }
            if !hit_cap {
                scanned.insert(*fidx);
            }
        }
        Ok(())
    };
    let has_relevant = formula_terms.iter().any(|(_, sc, _, _)| *sc > 0);
    let has_irrelevant = formula_terms.iter().any(|(_, sc, _, _)| *sc == 0);
    let mut used_fallback = false;
    let mut deferred_irrelevant = false;
    if has_relevant && allow_relevant {
        collect_tier(st, published, scanned_formula_ids, &mut new_proofs, true)?;
    }
    if new_proofs.is_empty() && has_irrelevant {
        // When `keys` is empty and no existential awaits Step 11, publish immediately without
        // forcing an extra session round-trip; otherwise honor `allow_fallback` so focused goal
        // unfolding / existential opening runs BEFORE unrelated ambient hypotheses (e.g. `ring(R)`).
        let can_publish_irr = allow_fallback || (keys.is_empty() && !defer_empty_keys_for_exists);
        if can_publish_irr {
            used_fallback = true;
            collect_tier(st, published, scanned_formula_ids, &mut new_proofs, false)?;
        } else {
            deferred_irrelevant = true;
        }
    }
    let mut added = 0usize;
    let work_before = sess.stats.work_consumed;
    for pf in new_proofs {
        match sess.resume_with_input(
            ctx,
            RefutationInput {
                proof: pf,
                is_canonical: true,
            },
        ) {
            Ok(()) => added += 1,
            Err(e @ ObviousError::ResourceExhausted(ObviousLimit::RefutationWorkLimit)) => {
                let delta = sess.stats.work_consumed.saturating_sub(work_before);
                st.refutation_work = st.refutation_work.saturating_sub(delta);
                st.stats.refutation_work_consumed += delta;
                return Err(e);
            }
            Err(_) => break,
        }
    }
    Ok((added, used_fallback, deferred_irrelevant))
}
