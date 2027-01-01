//! The two stages share a single classification of the complete input.
//! Focused passes construct new views and cannot reuse a parent's answer.
use super::*;
use engines::goal_split::RootConjCache;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Classification {
    pub(crate) higher: bool,
    pub(crate) active_ho: bool,
}

fn type_has_prop_domain(mut ty: &felix_core::CoreType) -> bool {
    while let felix_core::CoreType::Arrow(dom, cod) = ty {
        if **dom == felix_core::CoreType::Prop {
            return true;
        }
        ty = cod.as_ref();
    }
    false
}

fn node_has_active_ho<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    term: &felix_core::CanonicalTerm<G>,
) -> bool {
    use felix_core::{CanonicalTerm::*, CoreType};
    match term {
        Forall(ty, _) | Exists(ty, _) | Lam(ty, _) => *ty != CoreType::Set,
        Eq(ty, ..) => !matches!(ty, CoreType::Set | CoreType::Prop),
        App(f, _) => matches!(f.as_ref(), Lam(..)),
        Global(g) => ctx
            .global_typing()
            .lookup(g)
            .is_some_and(|ty| type_has_prop_domain(&ty)),
        _ => false,
    }
}

fn goal_needs_ho_cong<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &felix_core::CanonicalTerm<G>,
) -> bool {
    use felix_core::{CanonicalTerm::*, CoreType};
    let mut cur = goal;
    let mut work_ctx = None::<ProofContext<G>>;
    for _ in 0..24 {
        match cur {
            Forall(ty, b) => {
                let next = work_ctx
                    .as_ref()
                    .unwrap_or(ctx)
                    .extend_binder(ty.clone());
                work_ctx = Some(next);
                cur = b.as_ref();
            }
            Imp(_, b) => {
                cur = b.as_ref();
            }
            _ => break,
        }
    }
    let Eq(_, l, r) = cur else {
        return false;
    };
    if l == r {
        return false;
    }
    let (hl, al) = l.application_spine();
    let (hr, ar) = r.application_spine();
    if hl != hr || al.is_empty() || al.len() != ar.len() {
        return false;
    }
    let c = work_ctx.as_ref().unwrap_or(ctx);
    al.iter().zip(ar.iter()).any(|(x, y)| {
        x != y
            && (matches!(x, Lam(..) | Forall(..) | Exists(..))
                || matches!(y, Lam(..) | Forall(..) | Exists(..))
                || c.scoped_term(x)
                    .ok()
                    .is_some_and(|sc| *sc.core_type() != CoreType::Set))
    })
}

fn eq_def_body_under_forall_imp<G>(
    mut term: &felix_core::CanonicalTerm<G>,
) -> Option<&felix_core::CanonicalTerm<G>> {
    let mut imp_count = 0usize;
    for _ in 0..48 {
        match term {
            felix_core::CanonicalTerm::Forall(_, b) => {
                term = b.as_ref();
            }
            felix_core::CanonicalTerm::Imp(_, b) => {
                imp_count += 1;
                if imp_count > 4 {
                    return None;
                }
                term = b.as_ref();
            }
            felix_core::CanonicalTerm::Eq(..) => return Some(term),
            _ => return None,
        }
    }
    None
}

/// Single-pass metered classification separating general higher-order syntax (`higher`,
/// including opaque `Set`-valued `HO_Global(..., λx:Set. ...)` handled natively by
/// `superposition`'s `abs_fof` mode) from active higher-order constructs (`active_ho`)
/// that genuinely require `ho_reduce` / HO profile search.
pub(crate) fn classify_full<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
) -> Option<Classification> {
    let mut credit = 0usize;
    let mut higher = false;
    let mut active_ho = false;
    for ty in p.ctx.types().iter() {
        budget.prepay(1, &mut credit).then_some(())?;
        if *ty != felix_core::CoreType::Set {
            higher = true;
            active_ho = true;
        }
    }
    let mut seen = crate::dag::visited();
    let mut todo = Vec::new();
    // Visit `lam_active = true` roots FIRST (the goal + inner `Eq(..)` bodies of short-guard
    // `<= 4 Imp` equational definitions like `∀x̄. f(x̄) = graph(A, λ...)`), then full premises
    // and hypotheses with `lam_active = false`. This keeps multi-guard `Set-DER` Horn theorems
    // whose antecedents mention `Lam` (`Forall^16(Imp^23(Eq(..)))`) at `active_ho = false` while
    // guaranteeing shared `Arc<Lam>` nodes in goals or `Eq`-defs are seen with `lam_active = true`.
    let goal_root = std::iter::once((p.goal.term(), true));
    let eq_def_bodies = p
        .premises
        .iter()
        .filter_map(|pr| eq_def_body_under_forall_imp(pr.fact.term()).map(|eq| (eq, true)));
    let prem_roots = p.premises.iter().map(|pr| (pr.fact.term(), false));
    let hyp_roots = p.ctx.hypotheses().iter().map(|h| (h.term(), false));
    for (root, lam_active) in goal_root
        .chain(eq_def_bodies)
        .chain(prem_roots)
        .chain(hyp_roots)
    {
        if seen.contains(&std::ptr::from_ref(root)) {
            continue;
        }
        budget.prepay(1, &mut credit).then_some(())?;
        todo.push(root);
        while let Some(node) = todo.pop() {
            if !seen.insert(std::ptr::from_ref(node)) {
                continue;
            }
            if !higher {
                higher = engines::ho_reduce::higher_order(p.ctx, node);
            }
            if !active_ho {
                active_ho = node_has_active_ho(p.ctx, node)
                    || (lam_active && matches!(node, felix_core::CanonicalTerm::Lam(..)));
            }
            for child in crate::dag::children(node) {
                budget.prepay(1, &mut credit).then_some(())?;
                todo.push(child);
            }
        }
    }
    if higher && !active_ho && goal_needs_ho_cong(p.ctx, p.goal.term()) {
        active_ho = true;
    }
    // Even an opaque lambda in a local definition may need a higher-order
    // instance. Give it that opportunity if the cheaper first-order view failed.
    Some(Classification {
        higher,
        active_ho: active_ho || (budget.local_retry && higher),
    })
}

#[derive(Default)]
struct Analysis {
    class: Option<Classification>,
    interrupted_direct: bool,
    interrupted_prop_inst: bool,
    front_ran_all: bool,
    tried_t1_declared: bool,
}

impl Analysis {
    fn inspect<G: Clone + Ord>(
        &mut self,
        problem: &SolverProblem<'_, G>,
        budget: &mut BudgetTracker,
        totals: &mut SolveStats,
    ) -> Result<Classification, IncompleteReason> {
        if let Some(known) = self.class {
            return Ok(known);
        }
        let before = budget.remaining_work();
        let result = classify_full(problem, budget);
        totals.work_used = totals
            .work_used
            .saturating_add(before - budget.remaining_work());
        self.class = result;
        result.ok_or(IncompleteReason::BudgetExhausted)
    }
}

fn has_non_set_quantifier<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    totals: &mut SolveStats,
) -> bool {
    let before = budget.remaining_work();
    let mut credit = 0usize;
    let mut seen = crate::dag::visited();
    let mut todo = Vec::new();
    let mut found = false;
    'outer: for root in crate::dag::roots(problem) {
        todo.push(root);
        while let Some(node) = todo.pop() {
            if !seen.insert(std::ptr::from_ref(node)) {
                continue;
            }
            if !budget.prepay(1, &mut credit) {
                break 'outer;
            }
            if matches!(
                node,
                felix_core::CanonicalTerm::Forall(ty, _)
                    | felix_core::CanonicalTerm::Exists(ty, _)
                    if *ty != felix_core::CoreType::Set
            ) {
                found = true;
                break 'outer;
            }
            for child in crate::dag::children(node) {
                todo.push(child);
            }
        }
    }
    totals.work_used = totals
        .work_used
        .saturating_add(before.saturating_sub(budget.remaining_work()));
    found
}

/// Probe the imported facts before the full context when a local obligation
/// has multiple ambient foundation axioms. The view is strictly smaller, and
/// the caller retains the full premise table for every subsequent pass.
fn early_declared<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    cfg: &SolverConfig,
    budget: &mut BudgetTracker,
    totals: &mut SolveStats,
) -> Result<Option<SolvedProof<G>>, IncompleteReason> {
    if !cfg.enable_superposition
        || !cfg.tier2.enabled
        || cfg.budget.max_work < 16_384
        || problem.ctx.hypotheses().is_empty()
        || !(4..=64).contains(&problem.premises.len())
    {
        return Ok(None);
    }
    let slots = relevance::declared_indices(problem);
    if slots.is_empty() || slots.len() + 2 > problem.premises.len() {
        return Ok(None);
    }
    let cap = (budget.remaining_work() / 4).min(4_096);
    let mut trial = budget.with_work_cap(cap);
    trial.reserve_full_fallback();
    let superposition = Pass {
        name: engines::superposition::ENGINE_NAME,
        run: engines::superposition::run,
        cap,
    };
    let mut proof = None;
    for pass in front(cfg, false, problem.goal.term()).chain([superposition]) {
        if trial.remaining_work() == 0 {
            break;
        }
        match pass.try_proof_subset_with_cache(
            problem,
            Some(&slots),
            &mut trial,
            cfg.budget.max_proof_nodes,
            totals,
            None,
            false,
        ) {
            Ok(found) => {
                proof = Some(found);
                break;
            }
            Err(IncompleteReason::Rejected(why)) => {
                trial.reject(why);
                break;
            }
            Err(_) => {}
        }
    }
    budget.settle(cap, &trial);
    if let Some(err) = budget.rejection() {
        return Err(err);
    }
    Ok(proof)
}

pub(super) fn search<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    cfg: &SolverConfig,
    totals: &mut SolveStats,
) -> Result<SolvedProof<G>, IncompleteReason> {
    let first = portfolio(problem, cfg, totals, false);
    if !matches!(first, Err(IncompleteReason::BudgetExhausted)) || !can_retry_local(problem, cfg) {
        return first;
    }

    if let Some(proof) = local_probes(problem, cfg, totals)? {
        return Ok(proof);
    }

    // Only the default policy gets this additional portfolio. Keep clause and
    // proof-node limits unchanged. Use new search state (including the root
    // conjunction cache) and account for both attempts in the same totals.
    let mut retry = *cfg;
    retry.tier2.work_multiplier *= 4;
    let result = portfolio(problem, &retry, totals, true);
    if !matches!(result, Err(reason) if !reason.is_rejected()) {
        return result;
    }
    // The earlier reversed view splits the goal. On a higher-order miss,
    // also try the unsplit problem with the ordinary instantiation policy.
    // Limit this to a third of one default deep search, with no recursion
    // into the portfolio and no sharing of cached conjunction proofs.
    if problem.premises.len() < 2 || !engines::ho_reduce::has_ho_features(problem) {
        return first;
    }
    let Some(mut limits) = tier3_allowance(
        cfg,
        IncompleteReason::BudgetExhausted,
        problem.premises.len(),
    ) else {
        return first;
    };
    limits.max_work /= 3;
    let mut budget = BudgetTracker::new_tier3(limits);
    let reversed: Vec<_> = (0..problem.premises.len()).rev().collect();
    let pass = Pass {
        name: engines::ho_reduce::ENGINE_NAME,
        run: engines::ho_reduce::run,
        cap: usize::MAX,
    };
    let result = pass.try_proof_subset_with_cache(
        problem,
        Some(&reversed),
        &mut budget,
        limits.max_proof_nodes,
        totals,
        None,
        false,
    );
    if let Some(reason) = budget.rejection() {
        return Err(reason);
    }
    match result {
        // Saturating a different view does not resolve the first cutoff.
        Err(reason) if !reason.is_rejected() => first,
        result => result,
    }
}

fn can_retry_local<G: Clone + Ord>(problem: &SolverProblem<'_, G>, cfg: &SolverConfig) -> bool {
    // Keep the v1 advisor's schedule and budget contract. Only the plain
    // search can start this additional local portfolio.
    #[cfg(feature = "guidance")]
    if crate::guidance::active() {
        return false;
    }
    *cfg == SolverConfig::enabled_default()
        && !problem.ctx.types().is_empty()
        && !problem.ctx.hypotheses().is_empty()
        && (1..=64).contains(&problem.premises.len())
}

/// Adjacent proof steps often supply a witness and its properties together.
/// Search a few short prefixes before expanding older definitions. Retain the
/// original types and premise slots, then discharge the temporary assumptions
/// against their original indices before returning a proof.
fn local_probes<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    cfg: &SolverConfig,
    totals: &mut SolveStats,
) -> Result<Option<SolvedProof<G>>, IncompleteReason> {
    let ctx = problem.ctx;
    let Some(deep) = allowance(
        cfg,
        IncompleteReason::BudgetExhausted,
        problem.premises.len(),
    ) else {
        return Ok(None);
    };
    // Each prefix gets at most a quarter of a tier-two allowance.
    let slice = SolverBudget {
        max_work: deep.max_work / 4,
        ..deep
    };
    for count in [4, 8, 16] {
        if count >= ctx.hypotheses().len() {
            break;
        }
        let recent: Vec<_> = (0..count).collect();
        if let Some(proof) = local_view(
            problem,
            &recent,
            None,
            engines::SearchProfile::Standard,
            slice,
            totals,
        )? {
            return Ok(Some(proof));
        }
    }
    // A relevant first-order fact may occur on either side of a higher-order
    // definition. Start with those facts and the cited declarations. Restore
    // older definitions, then the full premise list, in independent trials.
    let first_order: Vec<_> = ctx
        .hypotheses()
        .iter()
        .enumerate()
        .filter_map(|(i, h)| (!engines::ho_reduce::term_has_ho(ctx, h.term())).then_some(i))
        .collect();
    let declared = relevance::declared_indices(problem);
    let half = SolverBudget {
        max_work: deep.max_work / 2,
        ..deep
    };
    // A goal may need several earlier steps together. In long contexts
    // trim the oldest eighth to reduce unrelated ground instances while
    // retaining more evidence than any of the short prefixes.
    let len = ctx.hypotheses().len();
    if len > 16 && !declared.is_empty() {
        let recent: Vec<_> = (0..len - len / 8).collect();
        if let Some(proof) = local_view(
            problem,
            &recent,
            Some(&declared),
            engines::SearchProfile::Ground,
            half,
            totals,
        )? {
            return Ok(Some(proof));
        }
    }
    if !declared.is_empty() && !first_order.is_empty() && first_order.len() < ctx.hypotheses().len()
    {
        for profile in [
            engines::SearchProfile::SetQuantifiers,
            engines::SearchProfile::Compact,
        ] {
            if let Some(proof) = local_view(
                problem,
                &first_order,
                Some(&declared),
                profile,
                half,
                totals,
            )? {
                return Ok(Some(proof));
            }
        }
    }
    for subset in [Some(declared.as_slice()), None] {
        if subset.is_some() && (declared.is_empty() || declared.len() == problem.premises.len()) {
            continue;
        }
        let mut budget = BudgetTracker::new_tier2(half);
        budget.profile = engines::SearchProfile::SetQuantifiers;
        let result = Pass::select(problem, true).try_proof_subset_with_cache(
            problem,
            subset,
            &mut budget,
            half.max_proof_nodes,
            totals,
            None,
            false,
        );
        if let Some(reason) = budget.rejection() {
            return Err(reason);
        }
        match result {
            Ok(proof) => return Ok(Some(proof)),
            Err(reason) if reason.is_rejected() => return Err(reason),
            Err(_) => {}
        }
    }
    // Split before higher-order instantiation. Reverse the premise order
    // to vary which instances are tried first, keeping the original slots.
    let reversed: Vec<_> = (0..problem.premises.len()).rev().collect();
    let split = Pass {
        name: engines::goal_split::ENGINE_NAME,
        run: engines::goal_split::run,
        cap: usize::MAX,
    };
    let mut budget = BudgetTracker::new_tier2(half);
    let result = split.try_proof_subset_with_cache(
        problem,
        Some(&reversed),
        &mut budget,
        half.max_proof_nodes,
        totals,
        None,
        false,
    );
    if let Some(reason) = budget.rejection() {
        return Err(reason);
    }
    match result {
        Ok(proof) => Ok(Some(proof)),
        Err(reason) if reason.is_rejected() => Err(reason),
        Err(_) => Ok(None),
    }
}

fn local_view<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    indices: &[usize],
    premise_order: Option<&[usize]>,
    profile: engines::SearchProfile,
    limits: SolverBudget,
    totals: &mut SolveStats,
) -> Result<Option<SolvedProof<G>>, IncompleteReason> {
    let ctx = problem.ctx;
    let Some(nodes) = local_definitions::restoration_nodes(indices)
        .and_then(|extra| limits.max_proof_nodes.checked_sub(extra))
    else {
        return Ok(None);
    };
    let projected = ProofContext::scoped(
        ctx.foundation().clone(),
        ctx.global_typing().clone(),
        ctx.types().clone(),
        indices
            .iter()
            .map(|&i| ctx.hypotheses()[i].clone())
            .collect(),
    );
    let view = SolverProblem {
        ctx: &projected,
        ..problem.clone()
    };
    let mut budget = BudgetTracker::new_tier2(limits);
    budget.profile = profile;
    // Ground simplification also helps chains of equalities whose terms
    // contain lambdas. Conversely, several conjuncts may benefit from
    // sharing a higher-order instance constructed before the split.
    let pass = match profile {
        engines::SearchProfile::Ground => Pass {
            name: engines::goal_split::ENGINE_NAME,
            run: engines::goal_split::run,
            cap: usize::MAX,
        },
        engines::SearchProfile::Compact => Pass {
            name: engines::ho_reduce::ENGINE_NAME,
            run: engines::ho_reduce::run,
            cap: usize::MAX,
        },
        _ => Pass::select(&view, true),
    };
    // A projected first-order problem can spend its existing work on a
    // deeper split search without changing the ordinary tier-two schedule.
    budget.local_retry =
        premise_order.is_some() && pass.name == engines::superposition::ENGINE_NAME;
    // The reconstructor maps projected imports back to original premise slots.
    let result = pass.try_proof_subset_with_cache(
        &view,
        premise_order,
        &mut budget,
        nodes,
        totals,
        None,
        false,
    );
    let restored = match result {
        Ok(proof) => {
            local_definitions::restore(problem, indices, proof, limits.max_proof_nodes, &mut budget)
        }
        Err(reason) if reason.is_rejected() => return Err(reason),
        Err(_) => None,
    };
    if let Some(reason) = budget.rejection() {
        return Err(reason);
    }
    Ok(restored)
}

fn portfolio<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    cfg: &SolverConfig,
    totals: &mut SolveStats,
    local_retry: bool,
) -> Result<SolvedProof<G>, IncompleteReason> {
    let mut view = Analysis::default();
    let mut conj_cache = engines::goal_split::has_root_conjunction(problem.goal.term())
        .then(|| RootConjCache::new(problem));
    let mut budget = BudgetTracker::new(cfg.budget);
    budget.local_retry = local_retry;
    #[cfg(feature = "guidance")]
    let mut tried_projection = false;
    #[cfg(not(feature = "guidance"))]
    let tried_projection = false;
    #[cfg(feature = "guidance")]
    if crate::guidance::plans_search() {
        let before = budget.remaining_work();
        if let Some(proof) = guided::attempt(problem, cfg, &mut budget, totals)? {
            return Ok(proof);
        }
        // A guided miss used to run initial() with a reduced budget and then
        // repeat it at full strength before Tier 2. Keep all advice costs in
        // totals, but skip the redundant reduced run whenever the same retry
        // would be allowed. One-tier configurations still share their cap.
        tried_projection = budget.remaining_work() < before;
        if tried_projection
            && allowance(cfg, IncompleteReason::BudgetExhausted, problem.premises.len()).is_some()
        {
            budget = BudgetTracker::new(cfg.budget);
        }
    }
    if !tried_projection {
        if let Some(proof) = early_declared(problem, cfg, &mut budget, totals)? {
            return Ok(proof);
        }
    }
    let first = initial(
        problem,
        cfg,
        &mut budget,
        totals,
        &mut view,
        conj_cache.as_mut(),
    );
    if let Some(rejected) = budget.rejection() {
        return Err(rejected);
    }
    let reason = match first {
        Ok(proof) => return Ok(proof),
        Err(reason) => reason,
    };
    let deep = allowance(cfg, reason, problem.premises.len()).ok_or(reason)?;
    let mut extended = BudgetTracker::new_tier2(deep);
    extended.local_retry = local_retry;
    let class = view.inspect(problem, &mut extended, totals)?;
    let higher = class.higher;
    let active_ho = class.active_ho;
    let has_set_der_t2 = engines::ho_reduce::has_set_der_premise(problem, false);
    if extended.remaining_work() == 0 {
        return Err(IncompleteReason::BudgetExhausted);
    }
    // A direct pass can be the very first exhausted engine on a wide input.
    // Retry it only in that case, paying for every inspected slot again.
    if view.interrupted_direct {
        let pass = Pass {
            name: engines::direct::ENGINE_NAME,
            run: engines::direct::run,
            cap: usize::MAX,
        };
        match pass.try_proof(problem, &mut extended, deep.max_proof_nodes, totals) {
            Ok(proof) => return Ok(proof),
            Err(reason) if reason.is_rejected() || extended.remaining_work() == 0 => {
                return Err(reason)
            }
            _ => {}
        }
    }
    // When goal-aware Tier-1 `root_prop_inst_cap` cut `prop_inst` short below the
    // full `2_048` cap and Tier-1 did not prove the problem, grant one bounded
    // Tier-2 `prop_inst` retry at `2_048` (zero Tier-1 overhead, 100% completeness).
    if view.interrupted_prop_inst
        && cfg.enable_prop_inst
        && extended.remaining_work() >= 4_096
    {
        let pass = Pass {
            name: engines::prop_inst::ENGINE_NAME,
            run: engines::prop_inst::run,
            cap: 2_048,
        };
        match pass.try_proof(problem, &mut extended, deep.max_proof_nodes, totals) {
            Ok(proof) => return Ok(proof),
            Err(reason) if reason.is_rejected() || extended.remaining_work() == 0 => {
                return Err(reason)
            }
            _ => {}
        }
    }
    // Reducing more definitions can hide a short proof among many irrelevant
    // instances. Retry the original problem with fewer expansions before deep
    // search. Charge the retry to this tier, including its unsuccessful work.
    let mut ran_set_quantifiers = false;
    if !problem.ctx.hypotheses().is_empty()
        && problem.premises.len() <= 64
        && extended.remaining_work() >= cfg.budget.max_work.saturating_mul(2)
    {
        if active_ho {
            let declared = relevance::declared_indices(problem);
            let try_declared = !declared.is_empty() && declared.len() < problem.premises.len();
            // Prefer the focused `declared` subset (`Ground`, sharing `RootConjCache`)
            // before paying for full-premise `Compact` when foundation axioms are attached.
            if try_declared {
                if let Some(proof) = retry_initial(
                    problem,
                    Some(&declared),
                    cfg,
                    None,
                    None,
                    &mut extended,
                    totals,
                    engines::SearchProfile::Ground,
                    conj_cache.as_mut(),
                    false,
                )? {
                    return Ok(proof);
                }
            }
            // Promote cheap `SetQuantifiers` retry from Tier-3 to early Tier-2 when
            // non-`Set` quantifiers exist (zero cost when `!has_non_set_quantifier`).
            if extended.remaining_work() >= cfg.budget.max_work.saturating_mul(2)
                && has_non_set_quantifier(problem, &mut extended, totals)
            {
                ran_set_quantifiers = true;
                if let Some(proof) = retry_initial(
                    problem,
                    None,
                    cfg,
                    Some(true),
                    Some(true),
                    &mut extended,
                    totals,
                    engines::SearchProfile::SetQuantifiers,
                    conj_cache.as_mut(),
                    view.front_ran_all,
                )? {
                    return Ok(proof);
                }
            }
            if extended.remaining_work() >= cfg.budget.max_work.saturating_mul(2) {
                if let Some(proof) = retry_initial(
                    problem,
                    None,
                    cfg,
                    Some(higher),
                    Some(true),
                    &mut extended,
                    totals,
                    engines::SearchProfile::Compact,
                    conj_cache.as_mut(),
                    view.front_ran_all,
                )? {
                    return Ok(proof);
                }
            }
            if !try_declared
                && extended.remaining_work() >= cfg.budget.max_work.saturating_mul(2)
            {
                if let Some(proof) = retry_initial(
                    problem,
                    None,
                    cfg,
                    Some(higher),
                    Some(true),
                    &mut extended,
                    totals,
                    engines::SearchProfile::Ground,
                    conj_cache.as_mut(),
                    view.front_ran_all,
                )? {
                    return Ok(proof);
                }
            }
        } else {
            let selected_t1 =
                Pass::select_view_classified(problem, false, Some(higher), Some(false)).name;
            if higher && has_set_der_t2 {
                // Route inert-HO `Set-DER` problems to a fast
                // single-strategy Tier-1-budget `ho_reduce` (`Set-DER` + `abs_fof`) pass
                // instead of duplicating raw `superposition`!
                let mut retry = extended.compact_retry(cfg.budget);
                retry.profile = engines::SearchProfile::Compact;
                let cap = retry.remaining_work();
                let pass = Pass::select_view_for_tier(problem, 2, Some(higher), Some(false));
                let result = pass.try_proof_subset_with_cache(
                    problem,
                    None,
                    &mut retry,
                    cfg.budget.max_proof_nodes,
                    totals,
                    conj_cache.as_mut(),
                    view.front_ran_all,
                );
                extended.settle(cap, &retry);
                if let Some(reason) = extended.rejection() {
                    return Err(reason);
                }
                match result {
                    Ok(proof) => return Ok(proof),
                    Err(reason) if reason.is_rejected() => return Err(reason),
                    Err(_) => {}
                }
            } else if selected_t1 != engines::superposition::ENGINE_NAME {
                // Early Tier-2 single-strategy `superposition` fast-probe for local `!active_ho`
                // `goal_split` obligations. Try an unsplit `abs_fof` / FO proof before
                // allocating Tier-2 work to individual leaves.
                if selected_t1 == engines::goal_split::ENGINE_NAME
                    && !problem.premises.is_empty()
                    && extended.remaining_work() >= 16_384
                {
                    let sup_subset = tier1_subset_indices(problem, true);
                    let mut sup_slice = extended.with_tier1_cap(8_192);
                    let cap = sup_slice.remaining_work();
                    let sup_pass = Pass {
                        name: engines::superposition::ENGINE_NAME,
                        run: engines::superposition::run,
                        cap: usize::MAX,
                    };
                    let sup_res = sup_pass.try_proof_subset_with_cache(
                        problem,
                        sup_subset.as_deref(),
                        &mut sup_slice,
                        deep.max_proof_nodes,
                        totals,
                        None,
                        false,
                    );
                    extended.settle(cap, &sup_slice);
                    if let Some(reason) = extended.rejection() {
                        return Err(reason);
                    }
                    match sup_res {
                        Ok(proof) => return Ok(proof),
                        Err(reason) if reason.is_rejected() => return Err(reason),
                        Err(_) => {}
                    }
                }
                if let Some(proof) = retry_initial(
                    problem,
                    None,
                    cfg,
                    Some(higher),
                    Some(false),
                    &mut extended,
                    totals,
                    engines::SearchProfile::Compact,
                    conj_cache.as_mut(),
                    view.front_ran_all,
                )? {
                    return Ok(proof);
                }
            }
        }
    }
    let mut fo_subset_saturated = false;
    let result = fallback(
        problem,
        cfg,
        deep,
        class,
        false,
        view.tried_t1_declared,
        &mut fo_subset_saturated,
        &mut extended,
        totals,
        conj_cache.as_mut(),
    );
    if let Some(reason) = extended.rejection() {
        return Err(reason);
    }
    let Err(t2_reason) = result else {
        return result;
    };
    // Tier-3 deep escalation: triggers ONLY when BOTH Tier-1 and Tier-2 return non-saturated
    // `Incomplete` under default (or larger) budgets. Hard problems receive deep
    // saturation passes (6x Tier-2 work with LRS + FSD + AVATAR).
    if let Some(tier3) = tier3_allowance(cfg, t2_reason, problem.premises.len()) {
        let mut deep3 = BudgetTracker::new_tier3(tier3);
        deep3.local_retry = local_retry;
        if active_ho && !problem.ctx.hypotheses().is_empty() && problem.premises.len() <= 64 {
            // Reserve most of tier 3 for the normal deep search. On genuine active-HO
            // local obligations, run targeted profile passes directly (sharing
            // `RootConjCache`) instead of re-running full `fallback()` 4 times.
            use engines::SearchProfile;
            if !ran_set_quantifiers && has_non_set_quantifier(problem, &mut deep3, totals) {
                if let Some(proof) = retry_initial(
                    problem,
                    None,
                    cfg,
                    Some(true),
                    Some(true),
                    &mut deep3,
                    totals,
                    SearchProfile::SetQuantifiers,
                    conj_cache.as_mut(),
                    view.front_ran_all,
                )? {
                    return Ok(proof);
                }
            }
            for profile in [
                SearchProfile::Opaque,
                SearchProfile::Ground,
                SearchProfile::Leaf,
                SearchProfile::Compact,
            ] {
                let limits = SolverBudget {
                    max_work: (deep.max_work / 2).min(deep3.remaining_work() / 3),
                    ..deep
                };
                if limits.max_work < 1_024 {
                    continue;
                }
                let mut child = BudgetTracker::new_tier2(limits);
                child.local_retry = local_retry;
                child.profile = profile;
                let mut saturated = false;
                let found = fallback(
                    problem,
                    cfg,
                    limits,
                    class,
                    true,
                    false,
                    &mut saturated,
                    &mut child,
                    totals,
                    conj_cache.as_mut(),
                );
                deep3.settle(limits.max_work, &child);
                if let Some(reason) = deep3.rejection() {
                    return Err(reason);
                }
                match found {
                    Ok(proof) => return Ok(proof),
                    Err(reason) if reason.is_rejected() => return Err(reason),
                    Err(_) => {}
                }
            }
        }
        #[cfg(feature = "guidance")]
        if crate::guidance::synthesizes() {
            if let Some(proof) = guided::attempt_cut_lemmas(
                problem,
                cfg,
                higher,
                &mut deep3,
                tier3.max_proof_nodes,
                totals,
            )? {
                return Ok(proof);
            }
            if let Some(reason) = deep3.rejection() {
                return Err(reason);
            }
            if deep3.remaining_work() == 0 {
                return Err(IncompleteReason::BudgetExhausted);
            }
        }
        #[cfg(feature = "guidance")]
        if crate::guidance::plans_search() {
            if let Some(proof) = guided::attempt_deep(
                3,
                problem,
                cfg,
                higher,
                &mut deep3,
                tier3.max_proof_nodes,
                totals,
            )? {
                return Ok(proof);
            }
            if let Some(reason) = deep3.rejection() {
                return Err(reason);
            }
            if deep3.remaining_work() == 0 {
                return Err(IncompleteReason::BudgetExhausted);
            }
        }
        if !active_ho && problem.premises.len() <= 64 {
            // Pure-FO and inert `abs_fof` problems gain nothing from HO profile churn.
            // Instead run a single-strategy T1-schedule escalation pass with Tier-2
            // work/clause headroom (for higher-order `Set-DER` problems, try `declared`
            // first so attached foundation axioms do not pollute the simplified problem).
            let has_set_der_t3 =
                has_set_der_t2 || engines::ho_reduce::has_set_der_premise(problem, true);
            if higher && has_set_der_t3 {
                let declared = relevance::declared_indices(problem);
                if !declared.is_empty() && declared.len() < problem.premises.len() {
                    let cap = deep.max_work.min(deep3.remaining_work() / 3);
                    if cap >= 1_024 {
                        let chosen: Vec<_> = declared
                            .iter()
                            .map(|&i| problem.premises[i].clone())
                            .collect();
                        let focused = SolverProblem {
                            premises: &chosen,
                            ..problem.clone()
                        };
                        let mut pass = Pass::select_view_for_tier(
                            &focused,
                            3,
                            Some(higher),
                            Some(false),
                        );
                        pass.cap = cap;
                        // Preserve Tier-3 state for `ho_reduce` (`Set-DER` + `abs_fof`)
                        // but use Tier-1 state for `goal_split` to avoid Tier-3 `apply_root_set_der`.
                        let mut sub_b = if pass.name == engines::ho_reduce::ENGINE_NAME {
                            deep3.with_work_cap(cap)
                        } else {
                            deep3.with_tier1_cap(cap)
                        };
                        let found = pass.try_proof_subset_with_cache(
                            problem,
                            Some(&declared),
                            &mut sub_b,
                            tier3.max_proof_nodes,
                            totals,
                            conj_cache.as_mut(),
                            false,
                        );
                        deep3.settle(cap, &sub_b);
                        if let Some(reason) = deep3.rejection() {
                            return Err(reason);
                        }
                        match found {
                            Ok(proof) => return Ok(proof),
                            Err(reason) if reason.is_rejected() => return Err(reason),
                            Err(_) => {}
                        }
                    }
                }
                let cap = deep.max_work.min(deep3.remaining_work() / 3);
                if cap >= 1_024 {
                    let mut pass = Pass::select_view_for_tier(
                        problem,
                        3,
                        Some(higher),
                        Some(false),
                    );
                    pass.cap = cap;
                    let mut sub_b = if pass.name == engines::ho_reduce::ENGINE_NAME {
                        deep3.with_work_cap(cap)
                    } else {
                        deep3.with_tier1_cap(cap)
                    };
                    let found = pass.try_proof_subset_with_cache(
                        problem,
                        None,
                        &mut sub_b,
                        tier3.max_proof_nodes,
                        totals,
                        conj_cache.as_mut(),
                        view.front_ran_all,
                    );
                    deep3.settle(cap, &sub_b);
                    if let Some(reason) = deep3.rejection() {
                        return Err(reason);
                    }
                    match found {
                        Ok(proof) => return Ok(proof),
                        Err(reason) if reason.is_rejected() => return Err(reason),
                        Err(_) => {}
                    }
                }
            } else {
                let cap = deep.max_work.min(deep3.remaining_work() / 3);
                if cap >= 1_024 {
                    let mut t1_deep = deep3.with_tier1_cap(cap);
                    let pass = Pass {
                        name: engines::superposition::ENGINE_NAME,
                        run: engines::superposition::run,
                        cap,
                    };
                    let found =
                        pass.try_proof(problem, &mut t1_deep, tier3.max_proof_nodes, totals);
                    deep3.settle(cap, &t1_deep);
                    if let Some(reason) = deep3.rejection() {
                        return Err(reason);
                    }
                    match found {
                        Ok(proof) => return Ok(proof),
                        Err(reason) if reason.is_rejected() => return Err(reason),
                        Err(_) => {}
                    }
                }
            }
        }
        let wide_policy = relevance::wide::Projection::select(
            problem.premises.len(),
            cfg.budget.max_clauses,
            higher,
        );
        let mut ran_pure_fo = false;
        if higher && !fo_subset_saturated {
            match pure_fo_subset(problem, &mut deep3, tier3.max_proof_nodes, totals) {
                PureFoProbe::Proved(proof) => return Ok(proof),
                PureFoProbe::Saturated => {}
                PureFoProbe::Incomplete => {
                    ran_pure_fo = true;
                }
                PureFoProbe::NotApplicable => {}
            }
            if let Some(reason) = deep3.rejection() {
                return Err(reason);
            }
            if deep3.remaining_work() == 0 {
                return Err(IncompleteReason::BudgetExhausted);
            }
        }
        if higher && !ran_pure_fo {
            if let Some(proof) =
                without_guarded_cong(problem, &mut deep3, tier3.max_proof_nodes, totals)
            {
                return Ok(proof);
            }
            if let Some(reason) = deep3.rejection() {
                return Err(reason);
            }
            if deep3.remaining_work() == 0 {
                return Err(IncompleteReason::BudgetExhausted);
            }
        }
        if let Some(policy) = wide_policy {
            if let Some(proof) = relevance::wide::attempt(
                policy,
                problem,
                &mut deep3,
                tier3.max_proof_nodes,
                totals,
            ) {
                return Ok(proof);
            }
            if let Some(reason) = deep3.rejection() {
                return Err(reason);
            }
            if deep3.remaining_work() == 0 {
                return Err(IncompleteReason::BudgetExhausted);
            }
        }
        let res3 = Pass::select_view_for_tier(
            problem,
            3,
            Some(higher),
            Some(active_ho),
        )
        .try_proof_with_cache(
            problem,
            &mut deep3,
            tier3.max_proof_nodes,
            totals,
            conj_cache.as_mut(),
        );
        if let Some(reason) = deep3.rejection() {
            return Err(reason);
        }
        return res3;
    }
    Err(t2_reason)
}

fn tier3_allowance(
    cfg: &SolverConfig,
    reason: IncompleteReason,
    premises_len: usize,
) -> Option<SolverBudget> {
    use IncompleteReason::*;
    let first = cfg.budget;
    let tier = cfg.tier2;
    if !cfg.enable_superposition
        || !tier.enabled
        || first.max_work < 16_384
        || tier.work_multiplier < 16
        || !matches!(reason, BudgetExhausted | ClauseLimit | ReconstructionLimit)
    {
        return None;
    }
    let t2_base = first.max_work.saturating_mul(tier.work_multiplier.max(1));
    let t3_base = t2_base.saturating_mul(6);
    let huge_headroom = if premises_len > 4096 {
        premises_len.saturating_mul(4).min(262_144).min(t3_base)
    } else {
        0
    };
    Some(SolverBudget {
        max_work: t3_base.saturating_add(huge_headroom),
        max_clauses: first
            .max_clauses
            .saturating_mul(tier.clause_multiplier.max(1))
            .saturating_mul(3)
            .min(49_152.max(first.max_clauses)),
        max_proof_nodes: first
            .max_proof_nodes
            .saturating_mul(tier.proof_node_multiplier.max(1))
            .min(196_608.max(first.max_proof_nodes)),
    })
}

fn allowance(
    cfg: &SolverConfig,
    reason: IncompleteReason,
    premises_len: usize,
) -> Option<SolverBudget> {
    use IncompleteReason::*;
    let first = cfg.budget;
    let tier = cfg.tier2;
    if !cfg.enable_superposition
        || !tier.enabled
        || first.max_work < 1024
        || !matches!(reason, BudgetExhausted | ClauseLimit | ReconstructionLimit)
    {
        return None;
    }
    // Huge theories (> 4096 premises, e.g. TPTP 10k-71k premise Mizar/SEU/TOP files) spend
    // substantial work in `dag::classify`, `interrupted_direct`, and SInE graph construction.
    // Add bounded scan headroom so SInE-projected superposition still receives full search work.
    let tier2_base = first.max_work.saturating_mul(tier.work_multiplier.max(1));
    let huge_headroom = if premises_len > 4096 {
        premises_len
            .saturating_mul(6)
            .min(524_288)
            .min(tier2_base.saturating_mul(2))
    } else {
        0
    };
    Some(SolverBudget {
        max_work: tier2_base.saturating_add(huge_headroom),
        max_clauses: first
            .max_clauses
            .saturating_mul(tier.clause_multiplier.max(1)),
        max_proof_nodes: first
            .max_proof_nodes
            .saturating_mul(tier.proof_node_multiplier.max(1))
            .min(180_000.max(first.max_proof_nodes)),
    })
}

#[allow(clippy::too_many_arguments)]
fn retry_initial<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    subset_indices: Option<&[usize]>,
    cfg: &SolverConfig,
    higher: Option<bool>,
    active_ho: Option<bool>,
    parent: &mut BudgetTracker,
    totals: &mut SolveStats,
    profile: engines::SearchProfile,
    conj_cache: Option<&mut RootConjCache<G>>,
    front_ran: bool,
) -> Result<Option<SolvedProof<G>>, IncompleteReason> {
    let mut retry = parent.compact_retry(cfg.budget);
    retry.profile = profile;
    let cap = retry.remaining_work();
    let pass = if let Some(indices) = subset_indices {
        let chosen: Vec<_> = indices
            .iter()
            .filter_map(|&i| problem.premises.get(i).cloned())
            .collect();
        if chosen.len() != indices.len() {
            return Err(parent.reject(RejectionReason::Premise));
        }
        let focused = SolverProblem {
            premises: &chosen,
            ..problem.clone()
        };
        let before_cls = retry.remaining_work();
        let (sub_higher, sub_active) = match classify_full(&focused, &mut retry) {
            Some(c) => (Some(c.higher), Some(c.active_ho)),
            None => (higher, active_ho),
        };
        totals.work_used = totals
            .work_used
            .saturating_add(before_cls.saturating_sub(retry.remaining_work()));
        Pass::select_view_classified(&focused, false, sub_higher, sub_active)
    } else {
        Pass::select_view_classified(problem, false, higher, active_ho)
    };
    let result = pass.try_proof_subset_with_cache(
        problem,
        subset_indices,
        &mut retry,
        cfg.budget.max_proof_nodes,
        totals,
        conj_cache,
        front_ran && subset_indices.is_none(),
    );
    parent.settle(cap, &retry);
    if let Some(reason) = parent.rejection() {
        return Err(reason);
    }
    match result {
        Ok(proof) => Ok(Some(proof)),
        Err(reason) if reason.is_rejected() => Err(reason),
        Err(_) => Ok(None),
    }
}

#[derive(Default)]
struct GoalFoundationMentions {
    empty: bool,
    pair: bool,
    union: bool,
    power: bool,
    sep: bool,
    repl: bool,
    univ: bool,
    choice: bool,
    ord_pair: bool,
    fst: bool,
    snd: bool,
    set_eq: bool,
    prop_eq: bool,
}

fn is_heavy_foundation(tag: felix_core::FoundationAxiomTag) -> bool {
    use felix_core::FoundationAxiomTag;
    matches!(
        tag,
        FoundationAxiomTag::PairSetCharacteristic
            | FoundationAxiomTag::FamilyUnionCharacteristic
            | FoundationAxiomTag::PowerSetCharacteristic
            | FoundationAxiomTag::SeparationCharacteristic
            | FoundationAxiomTag::ReplacementCharacteristic
            | FoundationAxiomTag::SetExtensionality
    )
}

fn foundation_mentioned_in_goal(
    tag: felix_core::FoundationAxiomTag,
    m: &GoalFoundationMentions,
) -> bool {
    use felix_core::FoundationAxiomTag;
    match tag {
        FoundationAxiomTag::EmptyCharacteristic => m.empty,
        FoundationAxiomTag::PairSetCharacteristic => m.pair,
        FoundationAxiomTag::FamilyUnionCharacteristic => m.union,
        FoundationAxiomTag::PowerSetCharacteristic => m.power,
        FoundationAxiomTag::SeparationCharacteristic => m.sep,
        FoundationAxiomTag::ReplacementCharacteristic => m.repl,
        FoundationAxiomTag::SetExtensionality => m.set_eq,
        FoundationAxiomTag::PropositionalExtensionality => m.prop_eq,
        FoundationAxiomTag::UnivOfContains
        | FoundationAxiomTag::UnivOfTransitive
        | FoundationAxiomTag::UnivOfFamilyUnionClosed
        | FoundationAxiomTag::UnivOfPowerSetClosed
        | FoundationAxiomTag::UnivOfReplacementClosed
        | FoundationAxiomTag::UnivOfMinimal => m.univ,
        FoundationAxiomTag::GlobalChoiceMember => m.choice,
        FoundationAxiomTag::OrderedPairInjective => m.ord_pair,
        FoundationAxiomTag::OrderedPairFirst => m.ord_pair || m.fst,
        FoundationAxiomTag::OrderedPairSecond => m.ord_pair || m.snd,
        FoundationAxiomTag::SetInduction | FoundationAxiomTag::DoubleNegationElim => false,
    }
}

fn scan_goal_foundation_mentions<G>(goal: &felix_core::CanonicalTerm<G>) -> GoalFoundationMentions {
    use felix_core::{CanonicalTerm, CoreIntrinsicTag, CoreType};
    let mut m = GoalFoundationMentions::default();
    let mut visited = 0usize;
    crate::dag::any([goal], |t| {
        visited += 1;
        if visited > 512 {
            return true;
        }
        match t {
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty) => m.empty = true,
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::PairSet) => m.pair = true,
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::FamilyUnion) => m.union = true,
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::PowerSet) => m.power = true,
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::Sep) => m.sep = true,
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::Repl) => m.repl = true,
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::UnivOf) => m.univ = true,
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::GlobalChoice) => m.choice = true,
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::OrderedPair) => m.ord_pair = true,
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::FirstProjection) => m.fst = true,
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::SecondProjection) => m.snd = true,
            CanonicalTerm::Eq(CoreType::Set, ..) => m.set_eq = true,
            CanonicalTerm::Eq(CoreType::Prop, ..) => m.prop_eq = true,
            _ => {}
        }
        false
    });
    m
}

/// Unified Tier-1 foundation-stripping premise subset selector:
/// - When `declared` (`PremiseSource::Imported`) is empty (foundation-only obligations),
///   keep all cheap foundation axioms + goal-mentioned heavy foundations, dropping only
///   unmentioned heavy foundations.
/// - When `declared` is non-empty and `for_superposition` is true (`superposition` main pass
///   or Tier-1/Tier-2 `superposition` fast-probes), drop ALL unmentioned foundation axioms
///   (including `Empty`, `OrderedPair*`, `GlobalChoice*`, and unmentioned heavy foundations).
/// - When `declared` is non-empty and `for_superposition` is false (`goal_split` / `ho_reduce`),
///   trigger only when a heavy foundation axiom is attached; probe pure `declared` when the
///   goal does not mention `Sep`/`Repl`/`PowerSet`/`Eq(Set)`, else strip unmentioned
///   foundations when at least one heavy foundation is unmentioned.
fn tier1_subset_indices<G>(
    problem: &SolverProblem<'_, G>,
    for_superposition: bool,
) -> Option<Vec<usize>> {
    let mut has_foundation = false;
    let mut has_imported = false;
    let mut has_heavy = false;
    let mut has_fnd_sep = false;
    let mut has_fnd_repl = false;
    let mut has_fnd_power = false;
    let mut has_fnd_ext = false;
    for p in problem.premises {
        match p.source {
            PremiseSource::Imported => has_imported = true,
            PremiseSource::Foundation(tag) => {
                has_foundation = true;
                if is_heavy_foundation(tag) {
                    has_heavy = true;
                }
                match tag {
                    felix_core::FoundationAxiomTag::SeparationCharacteristic => has_fnd_sep = true,
                    felix_core::FoundationAxiomTag::ReplacementCharacteristic => {
                        has_fnd_repl = true
                    }
                    felix_core::FoundationAxiomTag::PowerSetCharacteristic => has_fnd_power = true,
                    felix_core::FoundationAxiomTag::SetExtensionality => has_fnd_ext = true,
                    _ => {}
                }
            }
        }
    }
    if !has_foundation {
        return None;
    }
    if !has_imported {
        if !has_heavy {
            return None;
        }
        let m = scan_goal_foundation_mentions(problem.goal.term());
        let mut keep = Vec::with_capacity(problem.premises.len());
        for (ix, p) in problem.premises.iter().enumerate() {
            let drop_heavy = match p.source {
                PremiseSource::Imported => false,
                PremiseSource::Foundation(tag) => {
                    is_heavy_foundation(tag) && !foundation_mentioned_in_goal(tag, &m)
                }
            };
            if !drop_heavy {
                keep.push(ix);
            }
        }
        return (!keep.is_empty() && keep.len() < problem.premises.len()).then_some(keep);
    }
    if for_superposition {
        let m = scan_goal_foundation_mentions(problem.goal.term());
        let mut keep = Vec::with_capacity(problem.premises.len());
        for (ix, p) in problem.premises.iter().enumerate() {
            let keep_it = match p.source {
                PremiseSource::Imported => true,
                PremiseSource::Foundation(tag) => foundation_mentioned_in_goal(tag, &m),
            };
            if keep_it {
                keep.push(ix);
            }
        }
        return (!keep.is_empty() && keep.len() < problem.premises.len()).then_some(keep);
    }
    if !has_heavy {
        return None;
    }
    let m = scan_goal_foundation_mentions(problem.goal.term());
    let blocks_pure_declared = (has_fnd_sep && m.sep)
        || (has_fnd_repl && m.repl)
        || (has_fnd_power && m.power)
        || (has_fnd_ext && m.set_eq);
    if !blocks_pure_declared {
        let keep: Vec<usize> = problem
            .premises
            .iter()
            .enumerate()
            .filter_map(|(ix, p)| matches!(p.source, PremiseSource::Imported).then_some(ix))
            .collect();
        return (!keep.is_empty() && keep.len() < problem.premises.len()).then_some(keep);
    }
    let has_unmentioned_heavy = problem.premises.iter().any(|p| match p.source {
        PremiseSource::Foundation(tag) => {
            is_heavy_foundation(tag) && !foundation_mentioned_in_goal(tag, &m)
        }
        PremiseSource::Imported => false,
    });
    if !has_unmentioned_heavy {
        return None;
    }
    let mut keep = Vec::with_capacity(problem.premises.len());
    for (ix, p) in problem.premises.iter().enumerate() {
        let keep_it = match p.source {
            PremiseSource::Imported => true,
            PremiseSource::Foundation(tag) => foundation_mentioned_in_goal(tag, &m),
        };
        if keep_it {
            keep.push(ix);
        }
    }
    (!keep.is_empty() && keep.len() < problem.premises.len()).then_some(keep)
}

fn initial<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    cfg: &SolverConfig,
    budget: &mut BudgetTracker,
    totals: &mut SolveStats,
    view: &mut Analysis,
    mut conj_cache: Option<&mut RootConjCache<G>>,
) -> Result<SolvedProof<G>, IncompleteReason> {
    let nodes = cfg.budget.max_proof_nodes;
    let mut reason = IncompleteReason::UnsupportedFragment;
    for pass in front(cfg, problem.premises.len() > 64, problem.goal.term()) {
        if budget.remaining_work() == 0 {
            return Err(IncompleteReason::BudgetExhausted);
        }
        if pass.name == engines::prop_inst::ENGINE_NAME {
            if let Some(proof) = relevance::sparse_instantiation(problem, budget, nodes, totals) {
                return Ok(proof);
            }
        }
        let direct = pass.name == engines::direct::ENGINE_NAME;
        let is_prop_inst = pass.name == engines::prop_inst::ENGINE_NAME;
        let pass_cap = pass.cap;
        match pass.try_proof(problem, budget, nodes, totals) {
            Ok(proof) => return Ok(proof),
            Err(err) if err.is_rejected() => return Err(err),
            Err(err) => {
                reason = err;
                view.interrupted_direct |= direct && err == IncompleteReason::BudgetExhausted;
                view.interrupted_prop_inst |= is_prop_inst
                    && err == IncompleteReason::BudgetExhausted
                    && pass_cap < 2_048;
            }
        }
    }
    view.front_ran_all = cfg.enable_direct
        && cfg.enable_congruence
        && cfg.enable_prop_inst
        && !view.interrupted_direct;
    if !cfg.enable_superposition {
        return Err(reason);
    }
    let class = view.inspect(problem, budget, totals)?;
    use engines::{positive, set_builders};
    for (name, relevant, run) in [
        (
            set_builders::ENGINE_NAME,
            set_builders::should_attempt as fn(&SolverProblem<'_, G>) -> bool,
            set_builders::run as Run<G>,
        ),
        (positive::ENGINE_NAME, positive::relevant, positive::run),
    ] {
        if budget.remaining_work() == 0 {
            return Err(IncompleteReason::BudgetExhausted);
        }
        if relevant(problem) {
            let pass = Pass {
                name,
                run,
                cap: 4096,
            };
            match pass.try_proof(problem, budget, nodes, totals) {
                Ok(proof) => return Ok(proof),
                Err(reason) if reason.is_rejected() => return Err(reason),
                _ => {}
            }
        }
    }
    if budget.remaining_work() == 0 {
        return Err(IncompleteReason::BudgetExhausted);
    }
    let local_compact = !problem.ctx.hypotheses().is_empty()
        && !problem.premises.is_empty()
        && problem.premises.len() <= 64;
    let selected_full =
        Pass::select_view_classified(problem, false, Some(class.higher), Some(class.active_ho));
    // Bounded Tier-1 `superposition` fast-probe for local `!active_ho` `goal_split`
    // obligations: solves unsplit multi-conjunct local goals in 200..1,280 work without
    // per-leaf `direct`/`congruence`/`prop_inst`/`clausify` overhead (zero overhead on
    // closed-context external problems, `premises.len() > 64`, or `active_ho`/`ho_reduce`).
    if local_compact
        && !class.active_ho
        && budget.remaining_work() >= 4_096
        && selected_full.name == engines::goal_split::ENGINE_NAME
    {
        let sup_subset = tier1_subset_indices(problem, true);
        let sup_pass = Pass {
            name: engines::superposition::ENGINE_NAME,
            run: engines::superposition::run,
            cap: 1_280,
        };
        let sup_res = sup_pass.try_proof_subset_with_cache(
            problem,
            sup_subset.as_deref(),
            budget,
            nodes,
            totals,
            None,
            false,
        );
        if let Some(rejected) = budget.rejection() {
            return Err(rejected);
        }
        match sup_res {
            Ok(proof) => return Ok(proof),
            Err(err) if err.is_rejected() => return Err(err),
            Err(_) => {}
        }
    }
    if budget.remaining_work() == 0 {
        return Err(IncompleteReason::BudgetExhausted);
    }
    // Tier-1 foundation-stripped subset probe: drops unmentioned foundation noise inside
    // 50% (foundation-only), 35% (`ho_reduce`), or 40% (`superposition` / `goal_split`)
    // of remaining Tier-1 work (sharing `RootConjCache`) so full `problem.premises`
    // retains ample headroom.
    let t1_subset = if local_compact {
        tier1_subset_indices(
            problem,
            selected_full.name == engines::superposition::ENGINE_NAME,
        )
    } else {
        None
    };
    if let Some(ref keep) = t1_subset {
        if budget.remaining_work() >= 1_024 {
            let chosen: Vec<_> = keep
                .iter()
                .map(|&i| problem.premises[i].clone())
                .collect();
            let focused = SolverProblem {
                premises: &chosen,
                ..problem.clone()
            };
            let has_declared = problem
                .premises
                .iter()
                .any(|p| matches!(p.source, PremiseSource::Imported));
            let decl_pct = if !has_declared {
                50
            } else if selected_full.name == engines::ho_reduce::ENGINE_NAME {
                35
            } else {
                40
            };
            let decl_cap = crate::engines::percent(budget.remaining_work(), decl_pct)
                .max(512)
                .min(budget.remaining_work());
            let mut decl_slice = budget.with_work_cap(decl_cap);
            let before_cls = decl_slice.remaining_work();
            let (sub_higher, sub_active) = match classify_full(&focused, &mut decl_slice) {
                Some(c) => (Some(c.higher), Some(c.active_ho)),
                None => (Some(class.higher), Some(class.active_ho)),
            };
            totals.work_used = totals
                .work_used
                .saturating_add(before_cls.saturating_sub(decl_slice.remaining_work()));
            let decl_res = Pass::select_view_classified(&focused, false, sub_higher, sub_active)
                .try_proof_subset_with_cache(
                    problem,
                    Some(keep),
                    &mut decl_slice,
                    nodes,
                    totals,
                    conj_cache.as_deref_mut(),
                    false,
                );
            budget.settle(decl_cap, &decl_slice);
            if (decl_cap >= 12_288 || matches!(decl_res, Err(IncompleteReason::Saturated)))
                && keep.as_slice() == relevance::declared_indices(problem).as_slice()
            {
                view.tried_t1_declared = true;
            }
            if let Some(rejected) = budget.rejection() {
                return Err(rejected);
            }
            match decl_res {
                Ok(proof) => return Ok(proof),
                Err(err) if err.is_rejected() => return Err(err),
                Err(_) => {}
            }
        }
    }
    if budget.remaining_work() == 0 {
        return Err(IncompleteReason::BudgetExhausted);
    }
    selected_full.try_proof_subset_with_cache(
        problem,
        None,
        budget,
        nodes,
        totals,
        conj_cache,
        view.front_ran_all,
    )
}

#[allow(clippy::too_many_arguments)]
fn fallback<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    cfg: &SolverConfig,
    deep: SolverBudget,
    class: Classification,
    skip_fo_probes: bool,
    skip_shallow_declared: bool,
    fo_subset_saturated: &mut bool,
    extended: &mut BudgetTracker,
    totals: &mut SolveStats,
    mut conj_cache: Option<&mut RootConjCache<G>>,
) -> Result<SolvedProof<G>, IncompleteReason> {
    let higher = class.higher;
    let active_ho = class.active_ho;
    #[cfg(feature = "guidance")]
    if !skip_fo_probes && crate::guidance::plans_search() {
        if let Some(proof) = guided::attempt_deep(
            2,
            problem,
            cfg,
            higher,
            extended,
            deep.max_proof_nodes,
            totals,
        )? {
            return Ok(proof);
        }
        if let Some(reason) = extended.rejection() {
            return Err(reason);
        }
        if extended.remaining_work() == 0 {
            return Err(IncompleteReason::BudgetExhausted);
        }
    }
    use relevance::wide;
    let wide_policy =
        wide::Projection::select(problem.premises.len(), cfg.budget.max_clauses, higher);
    let mut ran_pure_fo = false;
    if higher && !skip_fo_probes {
        match pure_fo_subset(problem, extended, deep.max_proof_nodes, totals) {
            PureFoProbe::Proved(proof) => return Ok(proof),
            PureFoProbe::Saturated => {
                *fo_subset_saturated = true;
            }
            PureFoProbe::Incomplete => {
                ran_pure_fo = true;
            }
            PureFoProbe::NotApplicable => {}
        }
        if let Some(reason) = extended.rejection() {
            return Err(reason);
        }
        if extended.remaining_work() == 0 {
            return Err(IncompleteReason::BudgetExhausted);
        }
    }
    if higher && !ran_pure_fo {
        if let Some(proof) =
            without_guarded_cong(problem, extended, deep.max_proof_nodes, totals)
        {
            return Ok(proof);
        }
        if let Some(reason) = extended.rejection() {
            return Err(reason);
        }
        if extended.remaining_work() == 0 {
            return Err(IncompleteReason::BudgetExhausted);
        }
    }
    if let Some(policy) = wide_policy {
        if let Some(proof) = wide::attempt(policy, problem, extended, deep.max_proof_nodes, totals)
        {
            return Ok(proof);
        }
        if let Some(reason) = extended.rejection() {
            return Err(reason);
        }
    }
    // Local definitions and assumptions can close a higher-order obligation
    // without instantiating unrelated global schemas.
    if !problem.premises.is_empty()
        && !problem.ctx.hypotheses().is_empty()
        && matches!(problem.goal.term(), felix_core::CanonicalTerm::Exists(..))
        && higher
    {
        let local = SolverProblem {
            premises: &[],
            ..problem.clone()
        };
        if let Some(proof) = shallow(&local, extended, deep.max_proof_nodes, totals, 16384) {
            return Ok(proof);
        }
    }
    // Prefer a projection retaining all first-order local facts before
    // truncating the context or expanding definitions. Every view gets
    // the same cumulative budget, and a rejected projection is terminal.
    let run_probe = |extended: &mut BudgetTracker,
                         totals: &mut SolveStats,
                         conj_cache: Option<&mut RootConjCache<G>>,
                         probe_ix: usize|
     -> Result<Option<SolvedProof<G>>, IncompleteReason> {
        if let Some(reason) = extended.rejection() {
            return Err(reason);
        }
        if extended.remaining_work() == 0 {
            return Err(IncompleteReason::BudgetExhausted);
        }
        let found = match probe_ix {
            0 => opaque_heads_with_options(
                problem,
                extended,
                deep.max_proof_nodes,
                totals,
                skip_fo_probes,
            ),
            1 => relevance::shallow_views_with_options(
                problem,
                extended,
                deep.max_proof_nodes,
                totals,
                skip_fo_probes,
                skip_shallow_declared,
                conj_cache,
            ),
            2 => local_definitions::attempt(problem, extended, deep.max_proof_nodes, totals),
            3 if !skip_fo_probes => {
                first_order_prefix(problem, extended, deep.max_proof_nodes, totals)
            }
            4 => relevance::try_focused_with_options(
                problem,
                extended,
                deep.max_proof_nodes,
                totals,
                skip_fo_probes,
                conj_cache,
            ),
            _ => None,
        };
        Ok(found)
    };
    for probe_ix in 0..5 {
        if let Some(proof) = run_probe(extended, totals, conj_cache.as_deref_mut(), probe_ix)? {
            return Ok(proof);
        }
    }
    if let Some(reason) = extended.rejection() {
        return Err(reason);
    }
    if extended.remaining_work() == 0 {
        return Err(IncompleteReason::BudgetExhausted);
    }
    Pass::select_view_classified(problem, true, Some(higher), Some(active_ho))
        .try_proof_with_cache(
            problem,
            extended,
            deep.max_proof_nodes,
            totals,
            conj_cache,
        )
}

#[cfg(test)]
mod tests {
    use super::*;
    use felix_core::{checked_foundation, CanonicalTerm, CoreType, GlobalTyping};
    use felix_kernel::ProofContext;

    #[test]
    fn local_views_replay_only_with_the_original_evidence() {
        use CanonicalTerm::{Global, Truth};
        let gt = GlobalTyping::from_lookup(|_: &u32| Some(CoreType::Prop));
        let rule = CanonicalTerm::imp(Global(1), Global(2));
        let fact = felix_core::check_canonical_core(&gt, &rule).unwrap();
        let other = felix_core::check_canonical_core(&gt, &Global(3)).unwrap();
        let ctx =
            ProofContext::root(checked_foundation().unwrap(), gt).extend_binder(CoreType::Set);
        let truth = ctx.scoped_term(&Truth).unwrap();
        let mut ctx = ctx;
        for _ in 0..5 {
            ctx = ctx.extend_hypothesis(truth.clone());
        }
        let ctx = ctx.extend_hypothesis(ctx.scoped_term(&Global(1)).unwrap());
        let goal = ctx.scoped_term(&Global(2)).unwrap();
        let premises = [
            SolverPremise {
                name: "unrelated",
                fact: &other,
                source: PremiseSource::Imported,
            },
            SolverPremise {
                name: "implication",
                fact: &fact,
                source: PremiseSource::Imported,
            },
        ];
        let problem = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &premises,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let mut stats = SolveStats::default();
        let mut cfg = SolverConfig::enabled_default();
        let recent = local_probes(&problem, &cfg, &mut stats)
            .unwrap()
            .expect("the recent premise implies the goal");
        assert!(stats.work_used > 0);
        let reordered = local_view(
            &problem,
            &[0, 3, 5],
            Some(&[1, 0]),
            engines::SearchProfile::Compact,
            cfg.budget,
            &mut stats,
        )
        .unwrap()
        .expect("the rule still applies in a non-contiguous view");
        for proof in [recent, reordered] {
            assert!(proof.used_premises.contains(&1));
            let imports: Vec<_> = proof
                .used_premises
                .iter()
                .map(|&i| premises[i].fact.clone())
                .collect();
            let replay = |hyps: &[felix_core::ScopedCheckedCore<u32>]| {
                felix_kernel::replay_derivation(
                    ctx.foundation(),
                    ctx.global_typing(),
                    &imports,
                    ctx.types(),
                    hyps,
                    proof.proof.derivation(),
                )
            };
            assert_eq!(replay(ctx.hypotheses()).unwrap(), goal);
            assert!(replay(&vec![truth.clone(); ctx.hypotheses().len()]).is_err());
        }
        assert!(can_retry_local(&problem, &cfg));
        #[cfg(feature = "guidance")]
        {
            use crate::guidance::{self, Advisor, Guidance, ModelIdentity};
            struct NoAdvice;
            impl Advisor for NoAdvice {}
            let policy = Guidance::new(
                ModelIdentity {
                    model: [17; 32],
                    configuration: [33; 32],
                    version: 7,
                },
                std::sync::Arc::new(NoAdvice),
            );
            guidance::enter(&policy, || assert!(!can_retry_local(&problem, &cfg)));
            assert!(can_retry_local(&problem, &cfg));
        }
        cfg.budget.max_work /= 2;
        assert!(!can_retry_local(&problem, &cfg));
    }

    #[test]
    fn local_retry_preserves_positional_arguments_and_replays() {
        use CanonicalTerm::{Bound, Global, Truth};
        use CoreType::{Prop, Set};

        // The two distinct parameters of the rule are instantiated by the
        // same constant. The rigid tail pushes the template past twelve slots.
        let gt = GlobalTyping::from_lookup(|id: &u32| match *id {
            1 => Some(Set),
            2 => Some(CoreType::arrow(Set, CoreType::arrow(Set, Set))),
            3 => Some(CoreType::arrow(CoreType::arrow(Set, Set), Prop)),
            _ => None,
        });
        let app = CanonicalTerm::app;
        let pair = |a, b| app(app(Global(2), a), b);
        let predicate = |a, b| {
            let tail = (0..12).fold(Bound(0), |t, _| pair(Global(1), t));
            app(Global(3), CanonicalTerm::lam(Set, pair(a, pair(b, tail))))
        };
        let rule = CanonicalTerm::forall(
            Set,
            CanonicalTerm::forall(Set, predicate(Bound(2), Bound(1))),
        );
        let fact = felix_core::check_canonical_core(&gt, &rule).unwrap();
        let ctx = ProofContext::root(checked_foundation().unwrap(), gt).extend_binder(Set);
        let ctx = ctx.extend_hypothesis(ctx.scoped_term(&Truth).unwrap());
        let premises = [SolverPremise {
            name: "rule",
            fact: &fact,
            source: PremiseSource::Imported,
        }];
        let goal = ctx.scoped_term(&predicate(Global(1), Global(1))).unwrap();
        let problem = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &premises,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let mut cfg = SolverConfig::enabled_default();
        assert!(can_retry_local(&problem, &cfg));
        cfg.tier2.enabled = false;
        assert!(!can_retry_local(&problem, &cfg));
        cfg.tier2.enabled = true;
        cfg.budget.max_work = 1;
        assert!(!can_retry_local(&problem, &cfg));
        let mut budget = BudgetTracker::new(SolverBudget::default());
        budget.local_retry = true;
        let mut rec = ProofReconstructor::new(&ctx, &premises, 0, 8192);
        let EngineResult::Proved { proof, .. } =
            engines::superposition::run(&problem, &mut budget, &mut rec)
        else {
            panic!("positional template should match the instantiated rule");
        };
        let replayed = felix_kernel::replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &[fact],
            ctx.types(),
            ctx.hypotheses(),
            proof.derivation(),
        )
        .unwrap();
        assert_eq!(replayed, goal);
    }

    #[test]
    fn non_set_quantifier_detector_distinguishes_fo_and_ho() {
        let s2s = CoreType::arrow(CoreType::Set, CoreType::Set);
        let gt = GlobalTyping::from_lookup(move |id: &u32| match *id {
            1 => Some(CoreType::arrow(CoreType::Set, CoreType::Prop)),
            2 => Some(CoreType::arrow(s2s.clone(), CoreType::Prop)),
            _ => None,
        });
        let ctx = ProofContext::root(checked_foundation().unwrap(), gt);
        let fo = CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::app(CanonicalTerm::Global(1), CanonicalTerm::Bound(0)),
        );
        let ho = CanonicalTerm::forall(
            CoreType::arrow(CoreType::Set, CoreType::Set),
            CanonicalTerm::app(CanonicalTerm::Global(2), CanonicalTerm::Bound(0)),
        );
        let fo_goal = ctx.scoped_term(&fo).unwrap();
        let ho_goal = ctx.scoped_term(&ho).unwrap();
        let fo_prob = SolverProblem {
            ctx: &ctx,
            goal: &fo_goal,
            premises: &[],
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let ho_prob = SolverProblem {
            ctx: &ctx,
            goal: &ho_goal,
            premises: &[],
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let mut b = BudgetTracker::new(SolverBudget::default());
        let mut stats = SolveStats::default();
        assert!(!has_non_set_quantifier(&fo_prob, &mut b, &mut stats));
        assert!(has_non_set_quantifier(&ho_prob, &mut b, &mut stats));
    }

    #[cfg(feature = "workload")]
    #[test]
    fn pure_fo_dispatch_skips_ho_profile_churn_and_runs_single_t1_escalation() {
        let ss2s = CoreType::arrow(CoreType::Set, CoreType::arrow(CoreType::Set, CoreType::Set));
        let gt = GlobalTyping::from_lookup(move |id: &u32| match *id {
            1..=6 => Some(CoreType::Set),
            10 => Some(ss2s.clone()),
            _ => None,
        });
        let root = ProofContext::root(checked_foundation().unwrap(), gt);
        let h = |x, y| CanonicalTerm::app(CanonicalTerm::app(CanonicalTerm::Global(10), x), y);
        let c = |id| CanonicalTerm::Global(id);
        // Associativity + commutativity with a small clause cap hits ClauseLimit across
        // Tier-1, Tier-2, and Tier-3.
        let assoc = CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::forall(
                    CoreType::Set,
                    CanonicalTerm::eq_term(
                        CoreType::Set,
                        h(h(CanonicalTerm::Bound(2), CanonicalTerm::Bound(1)), CanonicalTerm::Bound(0)),
                        h(CanonicalTerm::Bound(2), h(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0))),
                    ),
                ),
            ),
        );
        let comm = CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::eq_term(
                    CoreType::Set,
                    h(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                    h(CanonicalTerm::Bound(0), CanonicalTerm::Bound(1)),
                ),
            ),
        );
        let assoc_fact = root.scoped_term(&assoc).unwrap().close().unwrap();
        let comm_fact = root.scoped_term(&comm).unwrap().close().unwrap();
        let hyp1 = root
            .scoped_term(&CanonicalTerm::eq_term(CoreType::Set, h(c(1), c(2)), c(3)))
            .unwrap();
        let hyp2 = root
            .scoped_term(&CanonicalTerm::eq_term(CoreType::Set, h(c(3), c(4)), c(5)))
            .unwrap();
        let ctx = root.extend_hypothesis(hyp1).extend_hypothesis(hyp2);
        let goal = ctx
            .scoped_term(&CanonicalTerm::eq_term(
                CoreType::Set,
                h(c(1), h(c(2), h(c(4), c(5)))),
                c(6),
            ))
            .unwrap();
        let prems = [
            SolverPremise {
                name: "assoc",
                fact: &assoc_fact,
                source: PremiseSource::Imported,
            },
            SolverPremise {
                name: "comm",
                fact: &comm_fact,
                source: PremiseSource::Imported,
            },
        ];
        let problem = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &prems,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let mut cfg = SolverConfig::enabled_default();
        cfg.budget.max_clauses = 16;
        cfg.tier2.clause_multiplier = 2;
        let (outcome, trace) = crate::workload::observe(|| crate::solve(&problem, &cfg));
        assert!(matches!(outcome, SolveOutcome::Incomplete { .. }));
        // Front passes must never be re-run by `retry_initial`.
        assert_eq!(
            trace.passes.iter().filter(|p| p.engine == "direct").count(),
            1
        );
        assert_eq!(
            trace
                .passes
                .iter()
                .filter(|p| p.engine == "congruence")
                .count(),
            1
        );
        let prop_inst_passes: Vec<_> = trace
            .passes
            .iter()
            .filter(|p| p.engine == "prop_inst")
            .collect();
        assert!(
            prop_inst_passes.len() <= 2 && prop_inst_passes[0].tier == 1,
            "prop_inst may run T1 plus at most one T2 interrupted_prop_inst retry, got {:?}",
            prop_inst_passes
                .iter()
                .map(|p| (p.tier, p.cap, p.result))
                .collect::<Vec<_>>()
        );
        // Pure-FO superposition must NOT run duplicate Compact/SetQuantifiers/4-profile retries:
        // expect 1 T1 + 1 T2 + 1 T3-T1-schedule escalation + 1 T3 = 4 superposition passes total!
        let sup_passes: Vec<_> = trace
            .passes
            .iter()
            .filter(|p| p.engine == "superposition")
            .collect();
        assert_eq!(
            sup_passes.len(),
            4,
            "expected exactly 4 superposition passes (T1, T2, T3 T1-schedule, T3), got {:?}",
            sup_passes
                .iter()
                .map(|p| (p.tier, p.cap, p.result))
                .collect::<Vec<_>>()
        );
        assert_eq!(sup_passes[0].tier, 1);
        assert_eq!(sup_passes[1].tier, 2);
        assert_eq!(sup_passes[2].tier, 1);
        assert_eq!(sup_passes[3].tier, 3);
    }

    #[test]
    fn classify_full_separates_inert_abs_fof_from_active_ho() {
        let s2s = CoreType::arrow(CoreType::Set, CoreType::Set);
        let s2p = CoreType::arrow(CoreType::Set, CoreType::Prop);
        let p2s = CoreType::arrow(CoreType::Prop, CoreType::Set);
        let ho_set_op = CoreType::arrow(CoreType::Set, CoreType::arrow(s2s.clone(), CoreType::Set));
        let ho_pred = CoreType::arrow(s2s.clone(), CoreType::Prop);
        let gt = GlobalTyping::from_lookup(move |id: &u32| match *id {
            1 | 2 => Some(CoreType::Set),
            3 => Some(s2s.clone()),
            4 => Some(s2p.clone()),
            5 => Some(ho_set_op.clone()), // op : Set -> (Set -> Set) -> Set
            6 => Some(ho_pred.clone()),   // Q : (Set -> Set) -> Prop
            7 => Some(p2s.clone()),       // bool_fn : Prop -> Set
            _ => None,
        });
        let ctx = ProofContext::root(checked_foundation().unwrap(), gt);
        let run_cls = |term: &CanonicalTerm<u32>| {
            let goal = ctx.scoped_term(term).unwrap();
            let prob = SolverProblem {
                ctx: &ctx,
                goal: &goal,
                premises: &[],
                task_mode: SolverTaskMode::Theorem,
                import_base: 0,
            };
            let mut b = BudgetTracker::new(SolverBudget::default());
            classify_full(&prob, &mut b).unwrap()
        };

        // 1. Pure FO
        assert_eq!(
            run_cls(&CanonicalTerm::app(
                CanonicalTerm::Global(4),
                CanonicalTerm::Global(1)
            )),
            Classification {
                higher: false,
                active_ho: false
            }
        );
        // 2a. Inert Set-valued `op(c1, λx:Set. f(x))` ONLY in a hypothesis:
        //     `higher == true`, `active_ho == false`.
        let lam_s = CanonicalTerm::lam(
            CoreType::Set,
            CanonicalTerm::app(CanonicalTerm::Global(3), CanonicalTerm::Bound(0)),
        );
        let inert_atom = CanonicalTerm::app(
            CanonicalTerm::Global(4),
            CanonicalTerm::app(
                CanonicalTerm::app(CanonicalTerm::Global(5), CanonicalTerm::Global(1)),
                lam_s.clone(),
            ),
        );
        {
            let h_inert = ctx.scoped_term(&inert_atom).unwrap();
            let hyp_ctx = ctx.extend_hypothesis(h_inert);
            let fo_goal = hyp_ctx
                .scoped_term(&CanonicalTerm::app(
                    CanonicalTerm::Global(4),
                    CanonicalTerm::Global(2),
                ))
                .unwrap();
            let prob = SolverProblem {
                ctx: &hyp_ctx,
                goal: &fo_goal,
                premises: &[],
                task_mode: SolverTaskMode::Theorem,
                import_base: 0,
            };
            let mut b = BudgetTracker::new(SolverBudget::default());
            assert_eq!(
                classify_full(&prob, &mut b).unwrap(),
                Classification {
                    higher: true,
                    active_ho: false
                }
            );
        }
        // 2b. A `Set`-valued `Lam` directly inside the goal activates HO.
        assert_eq!(
            run_cls(&inert_atom),
            Classification {
                higher: true,
                active_ho: true
            }
        );
        // 2c. An `Eq`-bodied premise containing `Lam` activates HO.
        {
            let eq_lam_prem = CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::eq_term(
                    CoreType::Set,
                    CanonicalTerm::app(CanonicalTerm::Global(3), CanonicalTerm::Bound(0)),
                    CanonicalTerm::app(
                        CanonicalTerm::app(CanonicalTerm::Global(5), CanonicalTerm::Bound(0)),
                        lam_s.clone(),
                    ),
                ),
            );
            let prem_fact = ctx.scoped_term(&eq_lam_prem).unwrap().close().unwrap();
            let prems = [SolverPremise {
                name: "def_with_lam",
                fact: &prem_fact,
                source: PremiseSource::Imported,
            }];
            let fo_goal = ctx
                .scoped_term(&CanonicalTerm::app(
                    CanonicalTerm::Global(4),
                    CanonicalTerm::Global(1),
                ))
                .unwrap();
            let prob = SolverProblem {
                ctx: &ctx,
                goal: &fo_goal,
                premises: &prems,
                task_mode: SolverTaskMode::Theorem,
                import_base: 0,
            };
            let mut b = BudgetTracker::new(SolverBudget::default());
            assert_eq!(
                classify_full(&prob, &mut b).unwrap(),
                Classification {
                    higher: true,
                    active_ho: true
                }
            );
        }
        // 2d. Multi-guard `> 4 Imp` Horn theorem ending in
        //     `Eq(Set, ..)` whose antecedents mention `Lam(Set, ..)` must stay `active_ho == false`!
        {
            let mut body = CanonicalTerm::eq_term(
                CoreType::Set,
                CanonicalTerm::app(CanonicalTerm::Global(3), CanonicalTerm::Bound(0)),
                CanonicalTerm::Global(1),
            );
            let ant_with_lam = CanonicalTerm::app(
                CanonicalTerm::Global(4),
                CanonicalTerm::app(
                    CanonicalTerm::app(CanonicalTerm::Global(5), CanonicalTerm::Bound(0)),
                    lam_s.clone(),
                ),
            );
            for _ in 0..6 {
                body = CanonicalTerm::imp(ant_with_lam.clone(), body);
            }
            let horn_prem = CanonicalTerm::forall(CoreType::Set, body);
            let prem_fact = ctx.scoped_term(&horn_prem).unwrap().close().unwrap();
            let prems = [SolverPremise {
                name: "horn_set_der_with_lam_ant",
                fact: &prem_fact,
                source: PremiseSource::Imported,
            }];
            let fo_goal = ctx
                .scoped_term(&CanonicalTerm::app(
                    CanonicalTerm::Global(4),
                    CanonicalTerm::Global(1),
                ))
                .unwrap();
            let prob = SolverProblem {
                ctx: &ctx,
                goal: &fo_goal,
                premises: &prems,
                task_mode: SolverTaskMode::Theorem,
                import_base: 0,
            };
            let mut b = BudgetTracker::new(SolverBudget::default());
            assert_eq!(
                classify_full(&prob, &mut b).unwrap(),
                Classification {
                    higher: true,
                    active_ho: false
                }
            );
        }
        // 3. `Forall` over `Set -> Set` -> active_ho
        let forall_ho = CanonicalTerm::forall(
            CoreType::arrow(CoreType::Set, CoreType::Set),
            CanonicalTerm::app(CanonicalTerm::Global(6), CanonicalTerm::Bound(0)),
        );
        assert_eq!(
            run_cls(&forall_ho),
            Classification {
                higher: true,
                active_ho: true
            }
        );
        // 4. `Eq` over `Set -> Set` -> active_ho
        let eq_arrow = CanonicalTerm::eq_term(
            CoreType::arrow(CoreType::Set, CoreType::Set),
            CanonicalTerm::Global(3),
            lam_s.clone(),
        );
        assert_eq!(
            run_cls(&eq_arrow),
            Classification {
                higher: true,
                active_ho: true
            }
        );
        // 5. β-redex `(λx:Set. f(x)) @ c1` -> active_ho
        let beta = CanonicalTerm::app(
            CanonicalTerm::Global(4),
            CanonicalTerm::app(lam_s, CanonicalTerm::Global(1)),
        );
        assert_eq!(
            run_cls(&beta),
            Classification {
                higher: true,
                active_ho: true
            }
        );
        // 6. `$o`-domain `bool_fn(⊤) = c1` -> active_ho
        let bool_dom = CanonicalTerm::eq_term(
            CoreType::Set,
            CanonicalTerm::app(CanonicalTerm::Global(7), CanonicalTerm::Truth),
            CanonicalTerm::Global(1),
        );
        assert_eq!(
            run_cls(&bool_dom),
            Classification {
                higher: true,
                active_ho: true
            }
        );
    }

    #[cfg(feature = "workload")]
    #[test]
    fn inert_abs_fof_dispatch_skips_ho_profile_churn_and_duplicate_front_work() {
        let s2s = CoreType::arrow(CoreType::Set, CoreType::Set);
        let ss2s = CoreType::arrow(CoreType::Set, s2s.clone());
        let ho_op = CoreType::arrow(CoreType::Set, CoreType::arrow(s2s.clone(), CoreType::Set));
        let gt = GlobalTyping::from_lookup(move |id: &u32| match *id {
            1..=6 => Some(CoreType::Set),
            9 => Some(s2s.clone()),
            10 => Some(ss2s.clone()),
            11 => Some(ho_op.clone()), // inert HO wrapper: Set -> (Set -> Set) -> Set
            _ => None,
        });
        let root = ProofContext::root(checked_foundation().unwrap(), gt);
        let h = |x, y| CanonicalTerm::app(CanonicalTerm::app(CanonicalTerm::Global(10), x), y);
        let c = |id| CanonicalTerm::Global(id);
        let op_lam = CanonicalTerm::app(
            CanonicalTerm::app(CanonicalTerm::Global(11), c(1)),
            CanonicalTerm::lam(
                CoreType::Set,
                CanonicalTerm::app(CanonicalTerm::Global(9), CanonicalTerm::Bound(0)),
            ),
        );
        let assoc = CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::forall(
                    CoreType::Set,
                    CanonicalTerm::eq_term(
                        CoreType::Set,
                        h(
                            h(CanonicalTerm::Bound(2), CanonicalTerm::Bound(1)),
                            CanonicalTerm::Bound(0),
                        ),
                        h(
                            CanonicalTerm::Bound(2),
                            h(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                        ),
                    ),
                ),
            ),
        );
        let comm = CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::eq_term(
                    CoreType::Set,
                    h(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                    h(CanonicalTerm::Bound(0), CanonicalTerm::Bound(1)),
                ),
            ),
        );
        let assoc_fact = root.scoped_term(&assoc).unwrap().close().unwrap();
        let comm_fact = root.scoped_term(&comm).unwrap().close().unwrap();
        let hyp1 = root
            .scoped_term(&CanonicalTerm::eq_term(CoreType::Set, h(op_lam, c(2)), c(3)))
            .unwrap();
        let hyp2 = root
            .scoped_term(&CanonicalTerm::eq_term(CoreType::Set, h(c(3), c(4)), c(5)))
            .unwrap();
        let ctx = root.extend_hypothesis(hyp1).extend_hypothesis(hyp2);
        let goal = ctx
            .scoped_term(&CanonicalTerm::eq_term(
                CoreType::Set,
                h(c(1), h(c(2), h(c(4), c(5)))),
                c(6),
            ))
            .unwrap();
        let prems = [
            SolverPremise {
                name: "assoc",
                fact: &assoc_fact,
                source: PremiseSource::Imported,
            },
            SolverPremise {
                name: "comm",
                fact: &comm_fact,
                source: PremiseSource::Imported,
            },
        ];
        let problem = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &prems,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let mut b_cls = BudgetTracker::new(SolverBudget::default());
        assert_eq!(
            classify_full(&problem, &mut b_cls).unwrap(),
            Classification {
                higher: true,
                active_ho: false
            }
        );

        let mut cfg = SolverConfig::enabled_default();
        cfg.budget.max_clauses = 16;
        cfg.tier2.clause_multiplier = 2;
        let (outcome, trace) = crate::workload::observe(|| crate::solve(&problem, &cfg));
        assert!(matches!(outcome, SolveOutcome::Incomplete { .. }));
        assert_eq!(trace.passes.iter().filter(|p| p.engine == "direct").count(), 1);
        assert_eq!(
            trace.passes.iter().filter(|p| p.engine == "congruence").count(),
            1
        );
        assert_eq!(
            trace.passes.iter().filter(|p| p.engine == "prop_inst").count(),
            1
        );
        assert_eq!(
            trace.passes.iter().filter(|p| p.engine == "ho_reduce").count(),
            0,
            "inert abs_fof problem must bypass ho_reduce and Tier-3 4-profile HO churn"
        );
        let sup_passes: Vec<_> = trace
            .passes
            .iter()
            .filter(|p| p.engine == "superposition")
            .collect();
        assert!(
            sup_passes.len() <= 5,
            "inert abs_fof must skip Tier-2 Compact/Ground and Tier-3 4-profile HO churn, got {:?}",
            sup_passes
                .iter()
                .map(|p| (p.tier, p.cap, p.result))
                .collect::<Vec<_>>()
        );
        assert_eq!(sup_passes.first().map(|p| p.tier), Some(1));
        assert_eq!(sup_passes.last().map(|p| p.tier), Some(3));
        // Tier-3 escalation must run single T1-schedule pass right before the final Tier-3 pass.
        assert_eq!(sup_passes[sup_passes.len() - 2].tier, 1);
    }

    #[cfg(feature = "workload")]
    #[test]
    fn bug_e_tier3_active_ho_profile_loop_reaches_declared_subset_views() {
        let s2s = CoreType::arrow(CoreType::Set, CoreType::Set);
        let ss2s = CoreType::arrow(CoreType::Set, s2s.clone());
        let ho_op = CoreType::arrow(CoreType::Set, CoreType::arrow(s2s.clone(), CoreType::Set));
        let gt = GlobalTyping::from_lookup(move |id: &u32| match *id {
            1..=6 => Some(CoreType::Set),
            9 => Some(s2s.clone()),
            10 => Some(ss2s.clone()),
            11 => Some(ho_op.clone()),
            _ => None,
        });
        let base_root = ProofContext::root(checked_foundation().unwrap(), gt);
        let h = |x, y| CanonicalTerm::app(CanonicalTerm::app(CanonicalTerm::Global(10), x), y);
        let c = |id| CanonicalTerm::Global(id);
        let assoc = CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::forall(
                    CoreType::Set,
                    CanonicalTerm::eq_term(
                        CoreType::Set,
                        h(
                            h(CanonicalTerm::Bound(2), CanonicalTerm::Bound(1)),
                            CanonicalTerm::Bound(0),
                        ),
                        h(
                            CanonicalTerm::Bound(2),
                            h(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                        ),
                    ),
                ),
            ),
        );
        let comm = CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::eq_term(
                    CoreType::Set,
                    h(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                    h(CanonicalTerm::Bound(0), CanonicalTerm::Bound(1)),
                ),
            ),
        );
        let assoc_fact = base_root.scoped_term(&assoc).unwrap().close().unwrap();
        let comm_fact = base_root.scoped_term(&comm).unwrap().close().unwrap();
        let tag = felix_core::FoundationAxiomTag::SeparationCharacteristic;
        let sep_fact = base_root
            .foundation()
            .axiom_frozen(tag)
            .clone()
            .eliminate_void::<u32>();
        let root = base_root.extend_binder(CoreType::Set);
        let hyp1 = root
            .scoped_term(&CanonicalTerm::eq_term(
                CoreType::Set,
                h(CanonicalTerm::Bound(0), c(2)),
                c(3),
            ))
            .unwrap();
        let hyp2 = root
            .scoped_term(&CanonicalTerm::eq_term(CoreType::Set, h(c(3), c(4)), c(5)))
            .unwrap();
        let ctx = root.extend_hypothesis(hyp1).extend_hypothesis(hyp2);
        let goal = ctx
            .scoped_term(&CanonicalTerm::eq_term(
                CoreType::Set,
                h(
                    CanonicalTerm::app(
                        CanonicalTerm::app(CanonicalTerm::Global(11), CanonicalTerm::Bound(0)),
                        CanonicalTerm::lam(
                            CoreType::Set,
                            CanonicalTerm::app(CanonicalTerm::Global(9), CanonicalTerm::Bound(0)),
                        ),
                    ),
                    h(c(2), h(c(4), c(5))),
                ),
                c(6),
            ))
            .unwrap();
        let prems = [
            SolverPremise {
                name: "assoc",
                fact: &assoc_fact,
                source: PremiseSource::Imported,
            },
            SolverPremise {
                name: "comm",
                fact: &comm_fact,
                source: PremiseSource::Imported,
            },
            SolverPremise {
                name: "sep",
                fact: &sep_fact,
                source: PremiseSource::Foundation(tag),
            },
        ];
        let problem = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &prems,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let mut cfg = SolverConfig::enabled_default();
        cfg.budget.max_clauses = 16;
        cfg.tier2.clause_multiplier = 2;
        let (outcome, trace) = crate::workload::observe(|| {
            crate::workload::run_engine(&problem, &cfg, crate::workload::Strategy::Default)
        });
        assert!(matches!(outcome, SolveOutcome::Incomplete { .. }));
        // Verify Tier-3 active_ho profile loop invokes `fallback()` and reaches declared subset
        // passes (`v.len() < 3`) multiple times across Tier-2 + Tier-3 profile retries!
        let subset_passes = trace
            .passes
            .iter()
            .filter(|p| p.view.as_ref().is_some_and(|v| v.len() < 3))
            .count();
        assert!(
            subset_passes >= 4,
            "Tier-3 active_ho fallback profile loop must run declared subset views, saw {subset_passes}"
        );
        // Verify Tier-1 heavy-foundation `declared`-first fires when `SeparationCharacteristic`
        // is attached without appearing in goal/hyps; because it hits `ClauseLimit` (not
        // `Saturated`) at 16 clauses, Tier-2 keeps `shallow_views`'s higher-clause-limit
        // declared pass (`3` total pre-tier2 declared passes: T1 declared + T2 Ground + T2 shallow).
        let t2_pre_proj_declared = trace
            .passes
            .iter()
            .take_while(|p| p.tier < 2)
            .filter(|p| p.view.as_ref().is_some_and(|v| v.len() < 3))
            .count();
        assert_eq!(
            t2_pre_proj_declared, 3,
            "expected T1 declared-first (ClauseLimit) + T2 Ground + T2 shallow_views declared, saw {t2_pre_proj_declared}"
        );
    }

    #[test]
    fn r41a_root_prop_inst_cap_is_goal_aware() {
        let cfg = SolverConfig::enabled_default();
        let a = CanonicalTerm::<u32>::Global(1);
        let b = CanonicalTerm::<u32>::Global(2);
        let and_goal = CanonicalTerm::and(a.clone(), b.clone());
        let eq_set_goal = CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::imp(
                a.clone(),
                CanonicalTerm::eq_term(CoreType::Set, CanonicalTerm::Bound(0), b.clone()),
            ),
        );
        let atom_goal = CanonicalTerm::app(a, b);
        assert_eq!(root_prop_inst_cap(&cfg, false, &and_goal), 512);
        assert_eq!(root_prop_inst_cap(&cfg, false, &eq_set_goal), 896);
        assert_eq!(root_prop_inst_cap(&cfg, false, &atom_goal), 768);
        assert_eq!(root_prop_inst_cap(&cfg, true, &and_goal), 1_365);
        let mut no_sup = cfg.clone();
        no_sup.enable_superposition = false;
        assert_eq!(
            root_prop_inst_cap(&no_sup, false, &and_goal),
            no_sup.budget.max_work
        );
    }

    #[cfg(feature = "workload")]
    #[test]
    fn r41a_tier1_heavy_foundation_declared_first_fires_and_replays() {
        use felix_core::{CoreIntrinsicTag, FoundationAxiomTag};
        let s2p = CoreType::arrow(CoreType::Set, CoreType::Prop);
        let gt = GlobalTyping::from_lookup(move |id: &u32| match *id {
            1..=3 => Some(CoreType::Set),
            10..=12 => Some(s2p.clone()),
            _ => None,
        });
        let root = ProofContext::root(checked_foundation().unwrap(), gt);
        let p1 = |x| CanonicalTerm::app(CanonicalTerm::Global(10), x);
        let p2 = |x| CanonicalTerm::app(CanonicalTerm::Global(11), x);
        let p3 = |x| CanonicalTerm::app(CanonicalTerm::Global(12), x);
        // Rule requires 2 steps + `Exists` so `direct`/`congruence` cannot close it, and
        // `PowerSetCharacteristic` is attached without appearing in the goal.
        let rule = root
            .scoped_term(&CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::imp(
                    p1(CanonicalTerm::Bound(0)),
                    CanonicalTerm::exists(
                        CoreType::Set,
                        CanonicalTerm::and(
                            p2(CanonicalTerm::Bound(0)),
                            p3(CanonicalTerm::Bound(1)),
                        ),
                    ),
                ),
            ))
            .unwrap()
            .close()
            .unwrap();
        let pow_tag = FoundationAxiomTag::PowerSetCharacteristic;
        let pow_fact = root
            .foundation()
            .axiom_frozen(pow_tag)
            .clone()
            .eliminate_void::<u32>();
        let h = root.scoped_term(&p1(CanonicalTerm::Global(1))).unwrap();
        let ctx = root.extend_hypothesis(h);
        let goal = ctx
            .scoped_term(&CanonicalTerm::exists(
                CoreType::Set,
                CanonicalTerm::and(
                    p2(CanonicalTerm::Bound(0)),
                    p3(CanonicalTerm::Global(1)),
                ),
            ))
            .unwrap();
        let prems = [
            SolverPremise {
                name: "rule",
                fact: &rule,
                source: PremiseSource::Imported,
            },
            SolverPremise {
                name: "powerset",
                fact: &pow_fact,
                source: PremiseSource::Foundation(pow_tag),
            },
        ];
        let problem = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &prems,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        assert_eq!(
            tier1_subset_indices(&problem, false),
            Some(vec![0]),
            "unmentioned PowerSetCharacteristic must trigger Tier-1 subset [0]"
        );
        // Also verify mentioning `PowerSet` directly in the goal keeps PowerSetCharacteristic!
        let pow_goal = ctx
            .scoped_term(&p3(CanonicalTerm::app(
                CanonicalTerm::Intrinsic(CoreIntrinsicTag::PowerSet),
                CanonicalTerm::Global(1),
            )))
            .unwrap();
        let pow_prob = SolverProblem {
            goal: &pow_goal,
            ..problem.clone()
        };
        assert_eq!(
            tier1_subset_indices(&pow_prob, false),
            None,
            "PowerSet directly in goal must keep PowerSetCharacteristic (no subset drop)"
        );

        let mut cfg = SolverConfig::enabled_default();
        cfg.enable_prop_inst = false;
        let (outcome, trace) = crate::workload::observe(|| {
            crate::workload::run_engine(&problem, &cfg, crate::workload::Strategy::Default)
        });
        let SolveOutcome::Proved(solved) = outcome else {
            panic!("Tier-1 declared-first probe must prove problem");
        };
        let win_pass = trace.passes.last().expect("at least one pass");
        assert_eq!(win_pass.tier, 1);
        assert_eq!(
            win_pass.view.as_deref(),
            Some(&[0usize][..]),
            "Tier-1 declared-first must run and win on declared subset [0] before full premises"
        );
        let imports: Vec<_> = solved
            .used_premises
            .iter()
            .map(|&i| prems[i].fact.clone())
            .collect();
        let rep = felix_kernel::replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &imports,
            ctx.types(),
            ctx.hypotheses(),
            solved.proof.derivation(),
        )
        .expect("kernel replay must succeed");
        assert_eq!(rep.term(), goal.term());
    }

    #[cfg(feature = "workload")]
    #[test]
    fn r43a_keep_cheap_foundation_and_interrupted_prop_inst_tier2_retry() {
        use felix_core::{CoreIntrinsicTag, FoundationAxiomTag};
        let s2p = CoreType::arrow(CoreType::Set, CoreType::Prop);
        let gt = GlobalTyping::from_lookup(move |id: &u32| match *id {
            1..=3 => Some(CoreType::Set),
            10..=12 => Some(s2p.clone()),
            _ => None,
        });
        let root = ProofContext::root(checked_foundation().unwrap(), gt);
        let p1 = |x| CanonicalTerm::app(CanonicalTerm::Global(10), x);
        let p2 = |x| CanonicalTerm::app(CanonicalTerm::Global(11), x);
        let empty_tag = FoundationAxiomTag::EmptyCharacteristic;
        let pair_inj_tag = FoundationAxiomTag::OrderedPairInjective;
        let sep_tag = FoundationAxiomTag::SeparationCharacteristic;
        let empty_fact = root
            .foundation()
            .axiom_frozen(empty_tag)
            .clone()
            .eliminate_void::<u32>();
        let pair_inj_fact = root
            .foundation()
            .axiom_frozen(pair_inj_tag)
            .clone()
            .eliminate_void::<u32>();
        let sep_fact = root
            .foundation()
            .axiom_frozen(sep_tag)
            .clone()
            .eliminate_void::<u32>();
        // Foundation-only premises (`declared_indices == []`): `keep_cheap_foundation_indices`
        // preserves `Empty` and `OrderedPairInjective` while dropping unmentioned `Separation`
        // even when an opaque `Sep` term appears in local hypotheses!
        let prems = [
            SolverPremise {
                name: "empty",
                fact: &empty_fact,
                source: PremiseSource::Foundation(empty_tag),
            },
            SolverPremise {
                name: "pair_inj",
                fact: &pair_inj_fact,
                source: PremiseSource::Foundation(pair_inj_tag),
            },
            SolverPremise {
                name: "sep",
                fact: &sep_fact,
                source: PremiseSource::Foundation(sep_tag),
            },
        ];
        let sep_term = CanonicalTerm::app(
            CanonicalTerm::app(
                CanonicalTerm::Intrinsic(CoreIntrinsicTag::Sep),
                CanonicalTerm::Global(1),
            ),
            CanonicalTerm::lam(CoreType::Set, p1(CanonicalTerm::Bound(0))),
        );
        let h_sep = root.scoped_term(&p1(sep_term)).unwrap();
        let ctx_sep = root.extend_hypothesis(h_sep);
        let goal_no_sep = ctx_sep.scoped_term(&p2(CanonicalTerm::Global(2))).unwrap();
        let prob_sep = SolverProblem {
            ctx: &ctx_sep,
            goal: &goal_no_sep,
            premises: &prems,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        assert!(relevance::declared_indices(&prob_sep).is_empty());
        assert_eq!(
            tier1_subset_indices(&prob_sep, false),
            Some(vec![0, 1]),
            "tier1_subset_indices must keep Empty/OrderedPairInjective and drop unmentioned Sep when declared == [] even if hyp contains opaque Sep"
        );

        // Part B: When Tier-1 `prop_inst` hits BudgetExhausted at cap < 2_048, Tier-2 runs
        // exactly one bounded `prop_inst` retry at cap = 2_048.
        let s2p = CoreType::arrow(CoreType::Set, CoreType::Prop);
        let gt2 = GlobalTyping::from_lookup(move |id: &u32| match *id {
            1..=700 => Some(CoreType::Set),
            800 | 801 => Some(s2p.clone()),
            _ => None,
        });
        let r2 = ProofContext::root(checked_foundation().unwrap(), gt2);
        let p = |x| CanonicalTerm::app(CanonicalTerm::Global(800), x);
        let q = |x| CanonicalTerm::app(CanonicalTerm::Global(801), x);
        let step_rule = r2
            .scoped_term(&CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::imp(p(CanonicalTerm::Bound(0)), q(CanonicalTerm::Bound(0))),
            ))
            .unwrap()
            .close()
            .unwrap();
        let mut ctx2 = r2;
        for c in 1..=600u32 {
            let hc = ctx2.scoped_term(&p(CanonicalTerm::Global(c))).unwrap();
            ctx2 = ctx2.extend_hypothesis(hc);
        }
        let goal2 = ctx2
            .scoped_term(&CanonicalTerm::and(
                q(CanonicalTerm::Global(650)),
                q(CanonicalTerm::Global(651)),
            ))
            .unwrap();
        let p_step = [SolverPremise {
            name: "p_imp_q",
            fact: &step_rule,
            source: PremiseSource::Imported,
        }];
        let prob2 = SolverProblem {
            ctx: &ctx2,
            goal: &goal2,
            premises: &p_step,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let mut cfg = SolverConfig::enabled_default();
        cfg.budget.max_work = 16_384;
        cfg.budget.max_clauses = 2;
        cfg.tier2.work_multiplier = 1;
        cfg.tier2.clause_multiplier = 1;
        let (_out, trace) = crate::workload::observe(|| {
            crate::workload::run_engine(&prob2, &cfg, crate::workload::Strategy::Default)
        });
        let pi_passes: Vec<_> = trace
            .passes
            .iter()
            .filter(|p| p.engine == "prop_inst")
            .collect();
        assert_eq!(
            pi_passes.len(),
            2,
            "expected T1 (cap 512) + T2 retry (cap 2048), got {:?}",
            pi_passes
                .iter()
                .map(|p| (p.tier, p.cap, p.result))
                .collect::<Vec<_>>()
        );
        assert_eq!(pi_passes[0].tier, 1);
        assert_eq!(pi_passes[0].cap, 512);
        assert_eq!(pi_passes[1].tier, 2);
        assert_eq!(pi_passes[1].cap, 2_048);
    }

    #[cfg(feature = "workload")]
    #[test]
    fn r43a_local_non_active_ho_goal_split_fast_superposition_probe_fires_and_skips_closed_or_active_ho() {
        let s2p = CoreType::arrow(CoreType::Set, CoreType::Prop);
        let ho_ty = CoreType::arrow(CoreType::arrow(CoreType::Set, CoreType::Set), CoreType::Prop);
        let gt = GlobalTyping::from_lookup(move |id: &u32| match *id {
            1..=4 => Some(CoreType::Set),
            10..=14 => Some(s2p.clone()),
            20 => Some(ho_ty.clone()),
            _ => None,
        });
        let root = ProofContext::root(checked_foundation().unwrap(), gt);
        let p1 = |x| CanonicalTerm::app(CanonicalTerm::Global(10), x);
        let p2 = |x| CanonicalTerm::app(CanonicalTerm::Global(11), x);
        let p3 = |x| CanonicalTerm::app(CanonicalTerm::Global(12), x);
        let a = CanonicalTerm::Global(1);
        // Rule: `∀x. p1(x) -> (p2(x) /\ p3(x))`, provable by superposition when `prop_inst` is off.
        let r1 = root
            .scoped_term(&CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::imp(
                    p1(CanonicalTerm::Bound(0)),
                    CanonicalTerm::and(p2(CanonicalTerm::Bound(0)), p3(CanonicalTerm::Bound(0))),
                ),
            ))
            .unwrap()
            .close()
            .unwrap();
        let prems = [SolverPremise {
            name: "r1",
            fact: &r1,
            source: PremiseSource::Imported,
        }];
        let mut cfg = SolverConfig::enabled_default();
        cfg.enable_prop_inst = false;

        // Case A: Local `!active_ho` `And` obligation -> Tier-1 `superposition` fast-probe (cap 1_280) wins!
        let h_p1 = root.scoped_term(&p1(a.clone())).unwrap();
        let local_ctx = root.extend_hypothesis(h_p1);
        let local_goal = local_ctx
            .scoped_term(&CanonicalTerm::and(p2(a.clone()), p3(a.clone())))
            .unwrap();
        let local_prob = SolverProblem {
            ctx: &local_ctx,
            goal: &local_goal,
            premises: &prems,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let (out_a, trace_a) = crate::workload::observe(|| {
            crate::workload::run_engine(&local_prob, &cfg, crate::workload::Strategy::Default)
        });
        let SolveOutcome::Proved(solved_a) = out_a else {
            panic!("local !active_ho goal_split fast-probe must prove");
        };
        let win_a = trace_a.passes.last().expect("at least one pass");
        assert_eq!(win_a.tier, 1);
        assert_eq!(win_a.engine, engines::superposition::ENGINE_NAME);
        assert_eq!(win_a.cap, 1_280);
        let imports_a: Vec<_> = solved_a
            .used_premises
            .iter()
            .map(|&i| prems[i].fact.clone())
            .collect();
        let rep_a = felix_kernel::replay_derivation(
            local_ctx.foundation(),
            local_ctx.global_typing(),
            &imports_a,
            local_ctx.types(),
            local_ctx.hypotheses(),
            solved_a.proof.derivation(),
        )
        .expect("kernel replay must succeed");
        assert_eq!(rep_a.term(), local_goal.term());

        // Case B: Closed-context (`ctx.hypotheses().is_empty()`) `And` obligation -> skips fast-probe!
        let closed_goal = root
            .scoped_term(&CanonicalTerm::imp(
                p1(a.clone()),
                CanonicalTerm::and(p2(a.clone()), p3(a.clone())),
            ))
            .unwrap();
        let closed_prob = SolverProblem {
            ctx: &root,
            goal: &closed_goal,
            premises: &prems,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let (_out_b, trace_b) = crate::workload::observe(|| {
            crate::workload::run_engine(&closed_prob, &cfg, crate::workload::Strategy::Default)
        });
        assert!(
            !trace_b
                .passes
                .iter()
                .any(|p| p.tier == 1 && p.engine == engines::superposition::ENGINE_NAME && p.cap == 1_280),
            "closed-context problem must skip Tier-1 local superposition fast-probe, got {:?}",
            trace_b
                .passes
                .iter()
                .map(|p| (p.tier, p.engine, p.cap))
                .collect::<Vec<_>>()
        );

        // Case C: Local `active_ho` `And` obligation -> skips fast-probe!
        let ho_rule = root
            .scoped_term(&CanonicalTerm::forall(
                CoreType::arrow(CoreType::Set, CoreType::Set),
                CanonicalTerm::app(CanonicalTerm::Global(20), CanonicalTerm::Bound(0)),
            ))
            .unwrap()
            .close()
            .unwrap();
        let prems_ho = [
            SolverPremise {
                name: "r1",
                fact: &r1,
                source: PremiseSource::Imported,
            },
            SolverPremise {
                name: "ho_rule",
                fact: &ho_rule,
                source: PremiseSource::Imported,
            },
        ];
        let ho_prob = SolverProblem {
            ctx: &local_ctx,
            goal: &local_goal,
            premises: &prems_ho,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let (_out_c, trace_c) = crate::workload::observe(|| {
            crate::workload::run_engine(&ho_prob, &cfg, crate::workload::Strategy::Default)
        });
        assert!(
            !trace_c
                .passes
                .iter()
                .any(|p| p.tier == 1 && p.engine == engines::superposition::ENGINE_NAME && p.cap == 1_280),
            "active_ho problem must skip Tier-1 local superposition fast-probe, got {:?}",
            trace_c
                .passes
                .iter()
                .map(|p| (p.tier, p.engine, p.cap))
                .collect::<Vec<_>>()
        );
    }

    #[cfg(feature = "workload")]
    #[test]
    fn r44a_tier1_subset_drops_unmentioned_cheap_fnd_when_declared_nonempty_and_keeps_when_empty() {
        use felix_core::{CoreIntrinsicTag, FoundationAxiomTag};
        let s2p = CoreType::arrow(CoreType::Set, CoreType::Prop);
        let gt = GlobalTyping::from_lookup(move |id: &u32| match *id {
            1..=3 => Some(CoreType::Set),
            10..=12 => Some(s2p.clone()),
            _ => None,
        });
        let root = ProofContext::root(checked_foundation().unwrap(), gt);
        let p1 = |x| CanonicalTerm::app(CanonicalTerm::Global(10), x);
        let p2 = |x| CanonicalTerm::app(CanonicalTerm::Global(11), x);
        let rule = root
            .scoped_term(&CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::imp(p1(CanonicalTerm::Bound(0)), p2(CanonicalTerm::Bound(0))),
            ))
            .unwrap()
            .close()
            .unwrap();
        let fnd_fact = |tag: FoundationAxiomTag| {
            root.foundation()
                .axiom_frozen(tag)
                .clone()
                .eliminate_void::<u32>()
        };
        let empty_f = fnd_fact(FoundationAxiomTag::EmptyCharacteristic);
        let pair_inj_f = fnd_fact(FoundationAxiomTag::OrderedPairInjective);
        let pairset_f = fnd_fact(FoundationAxiomTag::PairSetCharacteristic);
        let pow_f = fnd_fact(FoundationAxiomTag::PowerSetCharacteristic);
        let ext_f = fnd_fact(FoundationAxiomTag::SetExtensionality);
        let sep_f = fnd_fact(FoundationAxiomTag::SeparationCharacteristic);

        let h1 = root.scoped_term(&p1(CanonicalTerm::Global(1))).unwrap();
        let ctx = root.extend_hypothesis(h1);
        let atom_goal = ctx.scoped_term(&p2(CanonicalTerm::Global(1))).unwrap();

        // 1. Foundation-only (`declared == []`): keep cheap foundations, drop unmentioned heavy `Sep`.
        let prems_fnd_only = [
            SolverPremise {
                name: "empty",
                fact: &empty_f,
                source: PremiseSource::Foundation(FoundationAxiomTag::EmptyCharacteristic),
            },
            SolverPremise {
                name: "pair_inj",
                fact: &pair_inj_f,
                source: PremiseSource::Foundation(FoundationAxiomTag::OrderedPairInjective),
            },
            SolverPremise {
                name: "sep",
                fact: &sep_f,
                source: PremiseSource::Foundation(FoundationAxiomTag::SeparationCharacteristic),
            },
        ];
        let prob_fnd_only = SolverProblem {
            ctx: &ctx,
            goal: &atom_goal,
            premises: &prems_fnd_only,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        assert_eq!(tier1_subset_indices(&prob_fnd_only, true), Some(vec![0, 1]));
        assert_eq!(tier1_subset_indices(&prob_fnd_only, false), Some(vec![0, 1]));

        // 2. Non-empty `declared` + cheap foundations only:
        //    - `for_superposition == true` drops unmentioned cheap foundations (`Some([0])`).
        //    - `for_superposition == false` (`goal_split`/`ho_reduce`) skips (`None`, zero miss cost).
        let prems_cheap = [
            SolverPremise {
                name: "rule",
                fact: &rule,
                source: PremiseSource::Imported,
            },
            SolverPremise {
                name: "empty",
                fact: &empty_f,
                source: PremiseSource::Foundation(FoundationAxiomTag::EmptyCharacteristic),
            },
            SolverPremise {
                name: "pair_inj",
                fact: &pair_inj_f,
                source: PremiseSource::Foundation(FoundationAxiomTag::OrderedPairInjective),
            },
        ];
        let prob_cheap = SolverProblem {
            ctx: &ctx,
            goal: &atom_goal,
            premises: &prems_cheap,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        assert_eq!(tier1_subset_indices(&prob_cheap, true), Some(vec![0]));
        assert_eq!(tier1_subset_indices(&prob_cheap, false), None);

        // When goal explicitly mentions `Empty`, `for_superposition` keeps `Empty` too (`[0, 1]`).
        let empty_goal = ctx
            .scoped_term(&p2(CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty)))
            .unwrap();
        let prob_empty_goal = SolverProblem {
            goal: &empty_goal,
            ..prob_cheap.clone()
        };
        assert_eq!(tier1_subset_indices(&prob_empty_goal, true), Some(vec![0, 1]));

        // 3. Non-empty `declared` + heavy foundations on `GS`/`HO` (`for_superposition == false`):
        //    - Goal mentioning only `{x}` (`PairSet`) still probes pure `declared` (`[0]`).
        //    - Goal with `Eq(Set)` + unmentioned `PowerSet` probes `strip_unmentioned_fnd` (`[0, 3]`).
        let prems_heavy = [
            SolverPremise {
                name: "rule",
                fact: &rule,
                source: PremiseSource::Imported,
            },
            SolverPremise {
                name: "empty",
                fact: &empty_f,
                source: PremiseSource::Foundation(FoundationAxiomTag::EmptyCharacteristic),
            },
            SolverPremise {
                name: "pairset",
                fact: &pairset_f,
                source: PremiseSource::Foundation(FoundationAxiomTag::PairSetCharacteristic),
            },
            SolverPremise {
                name: "ext",
                fact: &ext_f,
                source: PremiseSource::Foundation(FoundationAxiomTag::SetExtensionality),
            },
            SolverPremise {
                name: "pow",
                fact: &pow_f,
                source: PremiseSource::Foundation(FoundationAxiomTag::PowerSetCharacteristic),
            },
        ];
        let pairset_goal = ctx
            .scoped_term(&p2(CanonicalTerm::app(
                CanonicalTerm::app(
                    CanonicalTerm::Intrinsic(CoreIntrinsicTag::PairSet),
                    CanonicalTerm::Global(1),
                ),
                CanonicalTerm::Global(2),
            )))
            .unwrap();
        let prob_pairset = SolverProblem {
            ctx: &ctx,
            goal: &pairset_goal,
            premises: &prems_heavy,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        assert_eq!(tier1_subset_indices(&prob_pairset, false), Some(vec![0]));
        let eq_goal = ctx
            .scoped_term(&CanonicalTerm::eq_term(
                CoreType::Set,
                CanonicalTerm::Global(1),
                CanonicalTerm::Global(2),
            ))
            .unwrap();
        let prob_eq = SolverProblem {
            ctx: &ctx,
            goal: &eq_goal,
            premises: &prems_heavy,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        assert_eq!(tier1_subset_indices(&prob_eq, false), Some(vec![0, 3]));

        // 4. End-to-end kernel-replayed solve check: `superposition` wins on `[0]` in Tier-1!
        let mut cfg = SolverConfig::enabled_default();
        cfg.enable_prop_inst = false;
        let (out, trace) = crate::workload::observe(|| {
            crate::workload::run_engine(&prob_cheap, &cfg, crate::workload::Strategy::Default)
        });
        let SolveOutcome::Proved(solved) = out else {
            panic!("superposition subset [0] must prove prob_cheap");
        };
        let win = trace.passes.last().expect("at least one pass");
        assert_eq!(win.tier, 1);
        assert_eq!(win.engine, engines::superposition::ENGINE_NAME);
        assert_eq!(win.view.as_deref(), Some(&[0usize][..]));
        let imports: Vec<_> = solved
            .used_premises
            .iter()
            .map(|&i| prems_cheap[i].fact.clone())
            .collect();
        let rep = felix_kernel::replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &imports,
            ctx.types(),
            ctx.hypotheses(),
            solved.proof.derivation(),
        )
        .expect("kernel replay must succeed");
        assert_eq!(rep.term(), atom_goal.term());
    }
}
