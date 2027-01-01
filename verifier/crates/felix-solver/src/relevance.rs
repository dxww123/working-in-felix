//! Bounded relevance passes for declarations with large local contexts.
//! Every reduction keeps the original ambient binder context. Projection
//! affects search only. The user sees a proof in the original premise order.
use crate::engines::{self, BudgetTracker};
use crate::strategy::restore_slots;
use crate::strategy::Pass;
use crate::{PremiseSource, SolveStats, SolvedProof, SolverBudget, SolverProblem};
use felix_core::{CanonicalTerm, CoreType, FoundationAxiomTag};
mod membership;
pub(crate) mod symbols;
pub(crate) mod wide;

/// Restrict an early instantiation pass to premises reached by rare
/// symbols. Keep the normal portfolio and its complete inputs on a miss.
/// Premise identities are positions, including when several names coincide.
pub(super) fn sparse_instantiation<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    nodes: usize,
    totals: &mut SolveStats,
) -> Option<SolvedProof<G>> {
    let n = problem.premises.len();
    // One index entry per statement. Skip this optional projection if the
    // scan alone would consume more than a quarter of the remaining work.
    let cost = n
        .saturating_add(problem.ctx.hypotheses().len())
        .saturating_add(1);
    if n <= 64 || cost > budget.remaining_work() / 4 {
        return None;
    }
    let cap = budget.remaining_work() / 4;
    let mut scan = budget.with_work_cap(cap);
    let levels = wide::rank(problem, &mut scan);
    let spent = budget.settle(cap, &scan);
    totals.work_used = totals.work_used.saturating_add(spent);
    let levels = levels?;
    let keep: Vec<_> = levels
        .iter()
        .enumerate()
        .filter_map(|(i, &depth)| (depth != u8::MAX).then_some(i))
        .collect();
    // Only pay for an extra instantiation round on a real reduction.
    if keep.is_empty() || keep.len() > n / 2 {
        return None;
    }
    let chosen: Vec<_> = keep.iter().map(|&i| problem.premises[i].clone()).collect();
    let focused = SolverProblem {
        premises: &chosen,
        ..problem.clone()
    };
    let pass = Pass {
        name: engines::prop_inst::ENGINE_NAME,
        run: engines::prop_inst::run,
        cap: (budget.remaining_work() / 4).min(2048),
    };
    restore_slots(
        pass.try_proof(&focused, budget, nodes, totals).ok()?,
        &keep,
        budget,
    )
}

fn local_views_enabled<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &BudgetTracker,
) -> bool {
    !problem.ctx.types().is_empty()
        && budget.rejection().is_none()
        && budget.remaining_work() >= 4096
        && (1..=128).contains(&problem.premises.len())
}

/// First round of local projections. A shallow proof on a reduced set of
/// premises avoids expanding definitions. Each losing view must leave
/// enough allowance to try the original ordered prefix before deeper splits.
#[cfg(test)]
pub(super) fn shallow_views<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    max_nodes: usize,
    totals: &mut SolveStats,
) -> Option<SolvedProof<G>> {
    shallow_views_with_options(problem, budget, max_nodes, totals, false, false, None)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn shallow_views_with_options<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    max_nodes: usize,
    totals: &mut SolveStats,
    skip_fo_probes: bool,
    skip_shallow_declared: bool,
    conj_cache: Option<&mut engines::goal_split::RootConjCache<G>>,
) -> Option<SolvedProof<G>> {
    if !local_views_enabled(problem, budget) {
        return None;
    }
    let ctx = problem.ctx;
    // Splitting local disjunctions multiplies the branches for each
    // conjunct. First check whether the cited laws alone prove the result.
    if matches!(problem.goal.term(), CanonicalTerm::And(..))
        && ctx
            .hypotheses()
            .iter()
            .any(|h| matches!(h.term(), CanonicalTerm::Or(..)))
    {
        let empty = felix_kernel::ProofContext::scoped(
            ctx.foundation().clone(),
            ctx.global_typing().clone(),
            ctx.types().clone(),
            Vec::new(),
        );
        let independent = SolverProblem {
            ctx: &empty,
            ..problem.clone()
        };
        if let Some(proof) = simple_pass(&independent, budget, max_nodes, totals) {
            return Some(proof);
        }
    }
    let higher = engines::ho_reduce::has_ho_features(problem);
    if higher && bound_head(problem) {
        return None;
    }
    // Dropping a local lambda may expose a first-order split. Use the
    // shallow policy here, since deeper splitting can multiply independent
    // disjunctions. The work is charged to the same tier-two budget.
    if (!skip_fo_probes || budget.profile == engines::SearchProfile::Opaque)
        && higher
        && !engines::ho_reduce::term_has_ho(ctx, problem.goal.term())
    {
        if let Some(proof) = opaque_lambdas(problem, budget, max_nodes, totals) {
            return Some(proof);
        }
    }
    if skip_shallow_declared {
        return None;
    }
    let declared = declared_indices(problem);
    if !worth_projecting(problem, &declared, higher) {
        return None;
    }
    simple_pass_subset(problem, &declared, budget, max_nodes, totals, conj_cache)
}

fn bound_head<G: Clone + Ord>(problem: &SolverProblem<'_, G>) -> bool {
    matches!(
        problem.goal.term().application_spine().0,
        CanonicalTerm::Bound(_)
    )
}

fn worth_projecting<G>(problem: &SolverProblem<'_, G>, declared: &[usize], higher: bool) -> bool {
    // Pair injectivity and the empty-set law are inexpensive. Dropping
    // these alone rarely reduces branching and can starve a full search.
    let cheap = problem.premises.iter().all(|p| {
        matches!(
            p.source,
            PremiseSource::Imported
                | PremiseSource::Foundation(
                    FoundationAxiomTag::EmptyCharacteristic
                        | FoundationAxiomTag::OrderedPairInjective
                )
        )
    });
    !declared.is_empty() && declared.len() < problem.premises.len() && (higher || !cheap)
}

/// Second round. Earlier trials have already tried the shallow variants.
#[cfg(test)]
pub(super) fn try_focused<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    max_nodes: usize,
    totals: &mut SolveStats,
) -> Option<SolvedProof<G>> {
    try_focused_with_options(problem, budget, max_nodes, totals, false, None)
}

pub(super) fn try_focused_with_options<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    max_nodes: usize,
    totals: &mut SolveStats,
    skip_fo_probes: bool,
    mut conj_cache: Option<&mut engines::goal_split::RootConjCache<G>>,
) -> Option<SolvedProof<G>> {
    if !local_views_enabled(problem, budget) {
        return None;
    }
    let higher = engines::ho_reduce::has_ho_features(problem);
    let declared = declared_indices(problem);
    // A local predicate needs the definition of its head.
    if higher && bound_head(problem) && worth_projecting(problem, &declared, higher) {
        return project(
            problem,
            &declared,
            budget,
            max_nodes,
            totals,
            skip_fo_probes,
            conj_cache,
        );
    }
    if let Some(proof) = membership::attempt(problem, higher, budget, max_nodes, totals) {
        return Some(proof);
    }
    if worth_projecting(problem, &declared, higher) {
        if let Some(proof) = project(
            problem,
            &declared,
            budget,
            max_nodes,
            totals,
            skip_fo_probes,
            conj_cache.as_deref_mut(),
        ) {
            return Some(proof);
        }
    }
    if higher {
        return None;
    }
    let selected = selected_indices(problem);
    if selected.is_empty() || selected == declared || selected.len() + 1 >= problem.premises.len() {
        return None;
    }
    project(
        problem,
        &selected,
        budget,
        max_nodes,
        totals,
        skip_fo_probes,
        conj_cache,
    )
}

/// A membership goal in a variable set can have a direct first-order
/// explanation. Keep local facts sharing a free variable with the goal,
/// including bundled literals. Leave nested general rules for the full pass.
fn membership_facts<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    candidates: &[usize],
    scan: &mut BudgetTracker,
) -> Option<Vec<usize>> {
    use felix_core::{canonical_free_indices_with, CanonicalTerm::*, CoreIntrinsicTag};
    let goal = problem.goal.term();
    if !matches!(goal.application_spine(), (Intrinsic(CoreIntrinsicTag::Member), args)
        if matches!(args.as_slice(), [_, Bound(_)]))
    {
        return None;
    }
    let mut step = || scan.consume_work(1).then_some(()).ok_or(());
    let variables = canonical_free_indices_with(&mut step, goal).ok()?;
    let mut keep = Vec::new();
    'fact: for &index in candidates {
        let fact = problem.ctx.hypotheses()[index].term();
        let mut parts = vec![fact];
        while let Some(part) = parts.pop() {
            step().ok()?;
            match part {
                And(a, b) => parts.extend([a.as_ref(), b.as_ref()]),
                Not(a) => parts.push(a),
                App(..) | Eq(CoreType::Set, ..) => (),
                _ => continue 'fact,
            }
        }
        if !variables.is_disjoint(&canonical_free_indices_with(&mut step, fact).ok()?) {
            keep.push(index);
        }
    }
    (!keep.is_empty()).then_some(keep)
}

fn opaque_lambdas<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    max_nodes: usize,
    totals: &mut SolveStats,
) -> Option<SolvedProof<G>> {
    use crate::strategy::local_definitions::{restoration_nodes, restore};
    let ctx = problem.ctx;
    if ctx.hypotheses().len() > 128 {
        return None;
    }
    let keep: Vec<usize> = ctx
        .hypotheses()
        .iter()
        .enumerate()
        .filter_map(|(i, h)| (!engines::ho_reduce::term_has_ho(ctx, h.term())).then_some(i))
        .collect();
    if keep.len() == ctx.hypotheses().len() || keep.is_empty() {
        return None;
    }
    // A local comprehension often pulls in constructor laws whose only
    // purpose was to expand that comprehension. For an atomic predicate,
    // try the explicitly supplied rules on the same reduced context.
    // The normal full pass retains both the lambda and foundation laws.
    let declared = declared_indices(problem);
    let explicit = matches!(problem.goal.term(), CanonicalTerm::App(..))
        && !declared.is_empty()
        && declared.len() < problem.premises.len();
    let cap = 2048.min(budget.remaining_work() / 16);
    let mut scan = budget.with_work_cap(cap);
    let keep = if explicit {
        membership_facts(problem, &keep, &mut scan).unwrap_or(keep)
    } else {
        keep
    };
    let spent = budget.settle(cap, &scan);
    totals.work_used = totals.work_used.saturating_add(spent);
    let reduced = felix_kernel::ProofContext::scoped(
        ctx.foundation().clone(),
        ctx.global_typing().clone(),
        ctx.types().clone(),
        keep.iter().map(|&i| ctx.hypotheses()[i].clone()).collect(),
    );
    let chosen: Vec<_>;
    let premises = if explicit {
        chosen = declared
            .iter()
            .map(|&i| problem.premises[i].clone())
            .collect();
        chosen.as_slice()
    } else {
        problem.premises
    };
    let focused = SolverProblem {
        ctx: &reduced,
        premises,
        ..problem.clone()
    };
    let nodes = max_nodes.checked_sub(restoration_nodes(&keep)?)?;
    // Multi-conjunct goals split the `opaque_lambdas` allowance across leaves (`3 / (2 * N)`),
    // so give conjunctions a 2x cap ceiling while keeping single goals at the tight 1x cap.
    let cap_ceiling = if engines::goal_split::has_root_conjunction(problem.goal.term()) {
        SolverBudget::default().max_work.saturating_mul(2)
    } else {
        SolverBudget::default().max_work
    };
    let cap = (budget.remaining_work() / 6).min(cap_ceiling);
    let mut trial = budget.with_tier1_cap(cap);
    let before_cls = trial.remaining_work();
    let (sub_higher, sub_active) =
        match crate::strategy::dispatch::classify_full(&focused, &mut trial) {
            Some(c) => (Some(c.higher), Some(c.active_ho)),
            None => (None, None),
        };
    totals.work_used = totals
        .work_used
        .saturating_add(before_cls.saturating_sub(trial.remaining_work()));
    let proof = Pass::select_view_classified(&focused, false, sub_higher, sub_active)
        .try_proof(&focused, &mut trial, nodes, totals);
    budget.settle(cap, &trial);
    let proof = match proof {
        Ok(p) => Ok(p),
        Err(err) if err.is_rejected() => return None,
        Err(err)
            if budget.profile == engines::SearchProfile::Standard
                && sub_active == Some(true)
                && budget.remaining_work() >= 32_768 =>
        {
            // When premises still carry HO schemas after stripping local `Lam` hyps,
            // immediately probe the same reduced problem under `SearchProfile::Opaque`
            // with a 12k cap, reserving Tier-2 work for subsequent probes.
            let opaque_cap = (budget.remaining_work() / 16).min(12_288);
            if opaque_cap >= 1_024 {
                let mut opq = budget.with_tier1_cap(opaque_cap);
                opq.profile = engines::SearchProfile::Opaque;
                let res = Pass::select_view_classified(&focused, false, sub_higher, sub_active)
                    .try_proof(&focused, &mut opq, nodes, totals);
                budget.settle(opaque_cap, &opq);
                res
            } else {
                Err(err)
            }
        }
        Err(err) => Err(err),
    };
    let proof = proof.ok()?;
    let proof = if explicit {
        restore_slots(proof, &declared, budget)?
    } else {
        proof
    };
    restore(problem, &keep, proof, max_nodes, budget)
}

fn project<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    indices: &[usize],
    budget: &mut BudgetTracker,
    max_nodes: usize,
    totals: &mut SolveStats,
    skip_fo_probes: bool,
    mut conj_cache: Option<&mut engines::goal_split::RootConjCache<G>>,
) -> Option<SolvedProof<G>> {
    let chosen: Vec<_> = indices
        .iter()
        .map(|&i| problem.premises[i].clone())
        .collect();
    let focused = SolverProblem {
        premises: &chosen,
        ..problem.clone()
    };
    let before_cls = budget.remaining_work();
    let sub_class = crate::strategy::dispatch::classify_full(&focused, budget);
    totals.work_used = totals
        .work_used
        .saturating_add(before_cls.saturating_sub(budget.remaining_work()));
    let (sub_higher, sub_active) = match sub_class {
        Some(c) => (Some(c.higher), Some(c.active_ho)),
        None => (None, None),
    };
    // For a locally defined predicate, unfolding is driven by its own
    // definition and the explicitly cited equations. Give this reduction
    // one full turn before mixing in automatic set constructors.
    let local_predicate = matches!(
        problem.goal.term().application_spine().0,
        CanonicalTerm::Bound(_)
    ) && problem
        .ctx
        .types()
        .iter()
        .any(|ty| matches!(ty, CoreType::Arrow(..)));
    if local_predicate {
        if let Ok(proof) =
            Pass::select_view_classified(&focused, true, sub_higher, sub_active)
                .try_proof_subset_with_cache(
                    problem,
                    Some(indices),
                    budget,
                    max_nodes,
                    totals,
                    conj_cache.as_deref_mut(),
                    false,
                )
        {
            return Some(proof);
        }
    }
    let mut result = None;
    if !skip_fo_probes
        && !engines::goal_split::should_attempt(&focused)
        && engines::ho_reduce::has_ho_features(&focused)
    {
        result = crate::strategy::first_order_prefix(&focused, budget, max_nodes, totals);
    }
    if !skip_fo_probes && result.is_none() && engines::ho_reduce::has_ho_features(&focused) {
        result = first_order_hypotheses(&focused, budget, max_nodes, totals);
    }
    if let Some(solved) = result {
        return restore_slots(solved, indices, budget);
    }
    if !local_predicate {
        let mut pass = Pass::select_view_classified(&focused, true, sub_higher, sub_active);
        pass.cap = budget.remaining_work() / 2;
        if let Ok(proof) = pass.try_proof_subset_with_cache(
            problem,
            Some(indices),
            budget,
            max_nodes,
            totals,
            conj_cache,
            false,
        ) {
            return Some(proof);
        }
    }
    None
}

/// A first-order characterization often sits beside the lambda defining
/// it. Keep the characterization and any older first-order assumptions,
/// preserving order. Discharge this temporary context with the original
/// hypotheses through implication introduction and elimination.
fn first_order_hypotheses<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    max_nodes: usize,
    totals: &mut SolveStats,
) -> Option<SolvedProof<G>> {
    use crate::strategy::local_definitions::{restoration_nodes, restore};
    use engines::ho_reduce::term_has_ho;
    let ctx = problem.ctx;
    let hyps = ctx.hypotheses();
    if hyps.len() > 128 || budget.remaining_work() < 4096 || term_has_ho(ctx, problem.goal.term()) {
        return None;
    }
    // Some set comprehensions are accompanied by a pointwise law. If
    // the goal does not mention the defined variable, try leaving the
    // entire definition opaque, including its expansion law.
    if matches!(problem.goal.term(), CanonicalTerm::Forall(..)) {
        if let Some(proof) = opaque_comprehensions(problem, budget, max_nodes, totals) {
            return Some(proof);
        }
    }
    let indices: Vec<_> = hyps
        .iter()
        .enumerate()
        .filter_map(|(i, h)| (!term_has_ho(ctx, h.term())).then_some(i))
        .collect();
    if indices.iter().copied().eq(0..indices.len()) {
        return None;
    }
    let local = felix_kernel::ProofContext::scoped(
        ctx.foundation().clone(),
        ctx.global_typing().clone(),
        ctx.types().clone(),
        indices.iter().map(|&i| hyps[i].clone()).collect(),
    );
    let reduced = SolverProblem {
        ctx: &local,
        ..problem.clone()
    };
    if engines::ho_reduce::has_ho_features(&reduced) {
        return None;
    }
    let nodes = max_nodes.checked_sub(restoration_nodes(&indices)?)?;
    let mut pass = Pass::select(&reduced, true);
    pass.cap = budget.remaining_work() / 3 * 2;
    let solved = pass.try_proof(&reduced, budget, nodes, totals).ok()?;
    restore(problem, &indices, solved, max_nodes, budget)
}

fn opaque_comprehensions<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    max_nodes: usize,
    totals: &mut SolveStats,
) -> Option<SolvedProof<G>> {
    use crate::strategy::local_definitions::{defined, restoration_nodes, restore};
    use engines::ho_reduce::term_has_ho;
    let ctx = problem.ctx;
    let hyps = ctx.hypotheses();
    let goal_vars =
        felix_core::canonical_free_indices_with(&mut || Ok::<_, ()>(()), problem.goal.term())
            .ok()?;
    let opaque: std::collections::BTreeSet<_> = hyps
        .iter()
        .filter(|h| term_has_ho(ctx, h.term()))
        .filter_map(|h| defined(h.term()))
        .filter(|v| !goal_vars.contains(v))
        .collect();
    if opaque.is_empty() {
        return None;
    }
    let keep: Vec<_> = hyps
        .iter()
        .enumerate()
        .filter_map(|(i, h)| (!defined(h.term()).is_some_and(|v| opaque.contains(&v))).then_some(i))
        .collect();
    let local = felix_kernel::ProofContext::scoped(
        ctx.foundation().clone(),
        ctx.global_typing().clone(),
        ctx.types().clone(),
        keep.iter().map(|&i| hyps[i].clone()).collect(),
    );
    let smaller = SolverProblem {
        ctx: &local,
        ..problem.clone()
    };
    let nodes = max_nodes.checked_sub(restoration_nodes(&keep)?)?;
    let solved = simple_pass(&smaller, budget, nodes, totals)?;
    restore(problem, &keep, solved, max_nodes, budget)
}

fn simple_pass<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    max_nodes: usize,
    totals: &mut SolveStats,
) -> Option<SolvedProof<G>> {
    let cap = (budget.remaining_work() / 3).min(SolverBudget::default().max_work);
    if cap == 0 || budget.rejection().is_some() {
        return None;
    }
    let mut slice = budget.with_tier1_cap(cap);
    let result = Pass::select(problem, false).try_proof(problem, &mut slice, max_nodes, totals);
    budget.settle(cap, &slice);
    result.ok()
}

fn simple_pass_subset<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    indices: &[usize],
    budget: &mut BudgetTracker,
    max_nodes: usize,
    totals: &mut SolveStats,
    conj_cache: Option<&mut engines::goal_split::RootConjCache<G>>,
) -> Option<SolvedProof<G>> {
    let cap = (budget.remaining_work() / 3).min(SolverBudget::default().max_work);
    if cap == 0 || budget.rejection().is_some() {
        return None;
    }
    let chosen: Vec<_> = indices
        .iter()
        .map(|&i| problem.premises[i].clone())
        .collect();
    let focused = SolverProblem {
        premises: &chosen,
        ..problem.clone()
    };
    let mut slice = budget.with_tier1_cap(cap);
    let before_cls = slice.remaining_work();
    let (sub_higher, sub_active) = match crate::strategy::dispatch::classify_full(&focused, &mut slice)
    {
        Some(c) => (Some(c.higher), Some(c.active_ho)),
        None => (None, None),
    };
    totals.work_used = totals
        .work_used
        .saturating_add(before_cls.saturating_sub(slice.remaining_work()));
    let result = Pass::select_view_classified(&focused, false, sub_higher, sub_active)
        .try_proof_subset_with_cache(
            problem,
            Some(indices),
            &mut slice,
            max_nodes,
            totals,
            conj_cache,
            false,
        );
    budget.settle(cap, &slice);
    result.ok()
}

pub(crate) fn declared_indices<G>(problem: &SolverProblem<'_, G>) -> Vec<usize> {
    problem
        .premises
        .iter()
        .enumerate()
        .filter_map(|(i, p)| matches!(p.source, PremiseSource::Imported).then_some(i))
        .collect()
}

fn selected_indices<G: Clone + Ord>(problem: &SolverProblem<'_, G>) -> Vec<usize> {
    use FoundationAxiomTag::*;
    let constructors = [
        EmptyCharacteristic,
        PairSetCharacteristic,
        FamilyUnionCharacteristic,
        PowerSetCharacteristic,
    ];
    let goal = problem.goal.term();
    let laws = constructors.map(|tag| {
        problem
            .ctx
            .foundation()
            .axiom_frozen(tag)
            .clone()
            .eliminate_void::<G>()
    });
    let mut selected = Vec::new();
    let omit_definitions = problem
        .premises
        .iter()
        .any(|p| expands_unrelated_definition(p.fact.term(), goal));
    for (ix, p) in problem.premises.iter().enumerate() {
        let primitive = match p.source {
            PremiseSource::Foundation(tag) => constructors.contains(&tag),
            PremiseSource::Imported => laws.iter().any(|law| law.term() == p.fact.term()),
        };
        if (!primitive || omit_definitions)
            && !expands_unrelated_definition(p.fact.term(), goal)
            && !algebraic_identity(p.fact.term())
        {
            selected.push(ix);
        }
    }
    selected
}

fn body<G>(mut t: &CanonicalTerm<G>) -> &CanonicalTerm<G> {
    while let CanonicalTerm::Forall(_, b) = t {
        t = b;
    }
    t
}

fn expands_unrelated_definition<G: Eq>(term: &CanonicalTerm<G>, goal: &CanonicalTerm<G>) -> bool {
    use CanonicalTerm::*;
    if !matches!(goal, And(..)) {
        return false;
    }
    let Eq(CoreType::Prop, l, r) = body(term) else {
        return false;
    };
    let (head, _) = l.application_spine();
    if !matches!(head, Global(_)) || !matches!(r.as_ref(), And(..)) {
        return false;
    }
    fn contains<G: std::cmp::Eq>(t: &CanonicalTerm<G>, needle: &CanonicalTerm<G>) -> bool {
        crate::dag::any([t], |node| node == needle)
    }
    fn nested_universal<G>(term: &CanonicalTerm<G>) -> bool {
        let mut todo = vec![term];
        let mut seen = std::collections::HashSet::new();
        while let Some(node) = todo.pop() {
            if !seen.insert(std::ptr::from_ref(node)) {
                continue;
            }
            match node {
                Forall(..) => return true,
                And(a, b) => {
                    todo.push(a);
                    todo.push(b);
                }
                _ => {}
            }
        }
        false
    }
    nested_universal(r) && !contains(goal, head)
}

/// Ignore unconditional equations between two compound applications in this
/// pass. Retain ordinary definitions and guarded rewrites.
fn algebraic_identity<G: Eq>(term: &CanonicalTerm<G>) -> bool {
    use CanonicalTerm::*;
    // Single-argument aliases commonly expose an abstract structure through
    // a projection. They must remain available for the focused pass.
    if !matches!(term,Forall(_,b) if matches!(b.as_ref(),Forall(..))) {
        return false;
    }
    let Eq(CoreType::Set, l, r) = body(term) else {
        return false;
    };
    let (lh, args) = l.application_spine();
    let (rh, _) = r.application_spine();
    matches!(l.as_ref(), App(..))
        && matches!(r.as_ref(), App(..))
        && (lh == rh || args.iter().any(|a| matches!(a, App(..))))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{SolverBudget, SolverPremise, SolverTaskMode};
    use felix_core::{checked_foundation, GlobalTyping};
    use felix_kernel::{replay_derivation, ProofContext};

    #[test]
    fn atomic_projection_restores_both_hypotheses_and_import_slots() {
        use felix_core::{
            CoreIntrinsicTag,
            CoreType::{Prop, Set},
        };
        use CanonicalTerm::{Bound, Global, Intrinsic, Lam};
        let gt = GlobalTyping::from_lookup(|_: &u32| {
            Some(CoreType::arrow(Set, CoreType::arrow(Set, Prop)))
        });
        let root = ProofContext::root(checked_foundation().unwrap(), gt);
        let pred = |a, b| CanonicalTerm::app(CanonicalTerm::app(Global(7), a), b);
        let mem = |a, b| {
            CanonicalTerm::app(
                CanonicalTerm::app(Intrinsic(CoreIntrinsicTag::Member), a),
                b,
            )
        };
        let schema = CanonicalTerm::forall(
            Set,
            CanonicalTerm::forall(
                Set,
                CanonicalTerm::imp(pred(Bound(1), Bound(0)), mem(Bound(1), Bound(0))),
            ),
        );
        let rule = root.scoped_term(&schema).unwrap().close().unwrap();
        let tag = FoundationAxiomTag::FamilyUnionCharacteristic;
        let union = root.foundation().axiom_frozen(tag).eliminate_void::<u32>();
        let premises = [
            SolverPremise {
                name: "union",
                source: PremiseSource::Foundation(tag),
                fact: &union,
            },
            SolverPremise {
                name: "fact",
                source: PremiseSource::Imported,
                fact: &rule,
            },
        ];
        let mut ctx = root
            .extend_binder(Set)
            .extend_binder(Set)
            .extend_binder(Set);
        let lambda = Lam(Set, Bound(0).into());
        for fact in [
            pred(Bound(0), Bound(1)),
            CanonicalTerm::eq_term(CoreType::arrow(Set, Set), lambda.clone(), lambda),
            pred(Bound(2), Bound(2)),
            CanonicalTerm::forall(Set, pred(Bound(0), Bound(3))),
        ] {
            ctx = ctx.extend_hypothesis(ctx.scoped_term(&fact).unwrap());
        }
        let goal = ctx.scoped_term(&mem(Bound(0), Bound(1))).unwrap();
        let problem = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &premises,
            task_mode: SolverTaskMode::Theorem,
            import_base: 1,
        };
        let mut budget = BudgetTracker::new_tier2(SolverBudget::default());
        let mut tiny = budget.with_work_cap(1);
        assert!(membership_facts(&problem, &[0, 1, 3], &mut tiny).is_none());
        assert_eq!(tiny.remaining_work(), 0);
        assert_eq!(
            membership_facts(&problem, &[0, 1, 3], &mut budget).unwrap(),
            [3]
        );
        let before = budget.remaining_work();
        let mut totals = SolveStats::default();
        let proof = opaque_lambdas(&problem, &mut budget, 256, &mut totals).unwrap();
        assert_eq!(proof.used_premises, [1]);
        assert_eq!(totals.work_used, before - budget.remaining_work());
        let replay = |imports: &[felix_core::FrozenCheckedCore<u32>]| {
            replay_derivation(
                ctx.foundation(),
                ctx.global_typing(),
                imports,
                ctx.types(),
                ctx.hypotheses(),
                proof.proof.derivation(),
            )
        };
        assert!(replay(std::slice::from_ref(&rule)).is_err());
        assert_eq!(replay(&[union, rule]).unwrap(), goal);
    }

    #[test]
    fn independent_proof_ignores_fresh_local_disjunctions() {
        use CanonicalTerm::{And, Global, Or};
        let gt = GlobalTyping::from_lookup(|_: &u32| Some(CoreType::Prop));
        let root = ProofContext::root(checked_foundation().unwrap(), gt);
        let law = root.scoped_term(&Global(11)).unwrap().close().unwrap();
        let premises = [SolverPremise {
            name: "unrelated label",
            source: PremiseSource::Imported,
            fact: &law,
        }];
        let mut ctx = root.extend_binder(CoreType::Set);
        for i in 100..108 {
            let hyp = ctx
                .scoped_term(&Or(Global(i).into(), Global(i + 10).into()))
                .unwrap();
            ctx = ctx.extend_hypothesis(hyp);
        }
        let goal = ctx
            .scoped_term(&And(Global(11).into(), Global(11).into()))
            .unwrap();
        let problem = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &premises,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let mut budget = BudgetTracker::new_tier2(SolverBudget::default());
        let before = budget.remaining_work();
        let mut totals = SolveStats::default();
        let proof = shallow_views(&problem, &mut budget, 256, &mut totals).unwrap();
        assert_eq!(proof.used_premises, [0]);
        assert_eq!(totals.work_used, before - budget.remaining_work());
        assert!(totals.work_used <= before / 3);
        let replay = |hyps| {
            replay_derivation(
                ctx.foundation(),
                ctx.global_typing(),
                std::slice::from_ref(&law),
                ctx.types(),
                hyps,
                proof.proof.derivation(),
            )
        };
        assert_eq!(replay(ctx.hypotheses()).unwrap().term(), goal.term());
        assert_eq!(replay(&[]).unwrap().term(), goal.term());
    }
    #[test]
    fn focused_proof_uses_original_slots_after_an_existing_import() {
        let gt = GlobalTyping::from_lookup(|_: &u32| Some(CoreType::Prop));
        let root = ProofContext::root(checked_foundation().unwrap(), gt);
        let prop = root
            .scoped_term(&CanonicalTerm::Global(7))
            .unwrap()
            .close()
            .unwrap();
        let tag = FoundationAxiomTag::PairSetCharacteristic;
        let law = root
            .foundation()
            .axiom_frozen(tag)
            .clone()
            .eliminate_void::<u32>();
        let ctx = root.extend_binder(CoreType::Set);
        let goal = ctx.scoped_term(prop.term()).unwrap();
        let premises = [
            SolverPremise {
                name: "constructor",
                fact: &law,
                source: PremiseSource::Imported,
            },
            SolverPremise {
                name: "pair",
                fact: &law,
                source: PremiseSource::Foundation(tag),
            },
            SolverPremise {
                name: "prop",
                fact: &prop,
                source: PremiseSource::Imported,
            },
        ];
        let problem = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &premises,
            task_mode: SolverTaskMode::Theorem,
            import_base: 1,
        };
        let mut budget = BudgetTracker::new_tier2(SolverBudget::default());
        let before = budget.remaining_work();
        let mut totals = SolveStats {
            work_used: 7,
            clauses_generated: 3,
            ..SolveStats::default()
        };
        let solved = try_focused(&problem, &mut budget, 256, &mut totals).unwrap();
        assert_eq!(solved.used_premises, vec![2]);
        assert_eq!(solved.stats.work_used, totals.work_used);
        assert_eq!(totals.work_used - 7, before - budget.remaining_work());
        assert_eq!(solved.stats.clauses_generated, totals.clauses_generated);
        let proof = solved.proof.derivation();
        let imports = [law.clone(), prop.clone()];
        let replayed = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &imports,
            ctx.types(),
            ctx.hypotheses(),
            proof,
        )
        .unwrap();
        assert_eq!(replayed.term(), goal.term());
        assert!(replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            std::slice::from_ref(&law),
            ctx.types(),
            ctx.hypotheses(),
            proof
        )
        .is_err());
        let mut small = budget.with_work_cap(1);
        assert!(try_focused(&problem, &mut small, 256, &mut totals).is_none());
        assert_eq!(small.remaining_work(), 1);
    }

    #[test]
    fn opaque_profile_runs_opaque_lambdas_even_when_skip_fo_probes_is_true() {
        use CanonicalTerm::{And, App, Bound, Global, Lam};
        use CoreType::{Prop, Set};
        let gt = GlobalTyping::from_lookup(|id: &u32| match *id {
            1 | 2 => Some(CoreType::arrow(Set, Prop)),
            _ => None,
        });
        let root = ProofContext::root(checked_foundation().unwrap(), gt);
        let p = |x| App(Global(1).into(), x);
        let q = |x| App(Global(2).into(), x);
        let rule = root
            .scoped_term(&CanonicalTerm::forall(
                Set,
                CanonicalTerm::imp(p(Bound(0).into()), q(Bound(0).into())),
            ))
            .unwrap()
            .close()
            .unwrap();
        let premises = [SolverPremise {
            name: "p_imp_q",
            source: PremiseSource::Imported,
            fact: &rule,
        }];
        let lam_id = Lam(Set, Bound(0).into());
        let mut ctx = root.extend_binder(Set);
        for fact in [
            p(Bound(0).into()),
            CanonicalTerm::eq_term(CoreType::arrow(Set, Set), lam_id.clone(), lam_id),
        ] {
            ctx = ctx.extend_hypothesis(ctx.scoped_term(&fact).unwrap());
        }
        // Conjunction goal with pure-FO goal + HO distractor hyp,
        // tested under `SearchProfile::Opaque` with `skip_fo_probes = true`.
        let goal = ctx
            .scoped_term(&And(q(Bound(0).into()).into(), p(Bound(0).into()).into()))
            .unwrap();
        let problem = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &premises,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let mut budget = BudgetTracker::new_tier2(SolverBudget {
            max_work: 65_536,
            ..Default::default()
        });
        budget.profile = engines::SearchProfile::Opaque;
        let mut totals = SolveStats::default();
        let solved =
            shallow_views_with_options(&problem, &mut budget, 512, &mut totals, true, false, None)
            .expect("SearchProfile::Opaque must still invoke opaque_lambdas when skip_fo_probes is true");
        assert_eq!(solved.used_premises, [0]);
        let replayed = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            std::slice::from_ref(&rule),
            ctx.types(),
            ctx.hypotheses(),
            solved.proof.derivation(),
        )
        .expect("kernel replay must succeed");
        assert_eq!(replayed.term(), goal.term());
    }
}
