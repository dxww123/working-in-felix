//! Select formulas before any renaming or Skolemization. A theory larger
//! than the initial clause budget may never reach clause-level SInE.
//! A miss is inconclusive. The normal retry still sees the whole problem.

use super::{restore_slots, symbols, BudgetTracker, Pass, SolveStats, SolvedProof, SolverProblem};

fn build_graph<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    scan: &mut BudgetTracker,
) -> Option<(symbols::SymbolGraph<G>, Vec<u8>)> {
    // Charge each index row before allocating it, and each block of term
    // visits before descent. Never use a truncated index for selection.
    let rows = problem
        .premises
        .len()
        .checked_add(problem.ctx.hypotheses().len())?
        .checked_add(1)?;
    scan.consume_work(rows).then_some(())?;
    // Each prepaid row includes reading its root. Descendants draw on the
    // shared block counter, so a long single formula cannot hide in one row.
    let mut credit = rows;
    let graph = symbols::SymbolGraph::build(
        problem.ctx,
        problem.goal.term(),
        problem.premises.iter().map(|p| p.fact.term()),
        Default::default(),
        || scan.prepay(1, &mut credit).then_some(()),
    )?;
    let levels = graph.levels(20, 12, 5, false);
    // The trigger table is borrowed. Materializing a projected input copies
    // the reached slots, and must fit in the analysis slice as well.
    // If the default loose profile already pulled in > half the theory (bridge-symbol
    // explosion), do not charge the unusable loose subset so tighter profiles can run.
    let reached = levels.iter().filter(|&&d| d != u8::MAX).count();
    if reached <= levels.len() / 2 && reached <= scan.max_clauses() {
        scan.consume_work(reached).then_some((graph, levels))
    } else {
        Some((graph, levels))
    }
}

fn subset_fingerprint(keep: &[usize]) -> u64 {
    let mut h = (keep.len() as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    for &i in keep {
        h = h
            .rotate_left(13)
            .wrapping_mul(0x100_0000_01B3)
            ^ (i as u64).wrapping_add(0x517C_C1B7_2722_0A95);
    }
    h
}

pub(super) fn rank<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    scan: &mut BudgetTracker,
) -> Option<Vec<u8>> {
    build_graph(problem, scan).map(|(_, levels)| levels)
}

/// In a large theory one bridge symbol may pull in an entire unrelated
/// subtheory. Start with direct triggers, then include bridges, then
/// longer chains. For theories that already fit, use one bridge probe.
/// Shares are taken from the remaining budget after earlier attempts.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Projection {
    Compact,
    CompactHigher,
    Oversized,
}

impl Projection {
    pub(crate) fn select(rows: usize, limit: usize, higher: bool) -> Option<Self> {
        if rows > limit {
            Some(Self::Oversized)
        } else if rows >= 32 && !higher {
            Some(Self::Compact)
        } else if rows >= 64 && higher {
            Some(Self::CompactHigher)
        } else {
            None
        }
    }

    fn probes(self) -> &'static [(u8, usize)] {
        match self {
            Self::Compact => &[(2, 8)],
            Self::CompactHigher => &[(1, 8)],
            Self::Oversized => &[(1, 5), (2, 5), (5, 2)],
        }
    }
}

fn try_subset<G: Clone + Ord>(
    policy: Projection,
    problem: &SolverProblem<'_, G>,
    keep: &[usize],
    divisor: usize,
    budget: &mut BudgetTracker,
    max_nodes: usize,
    totals: &mut SolveStats,
) -> Result<Option<SolvedProof<G>>, ()> {
    let chosen: Vec<_> = keep.iter().map(|&i| problem.premises[i].clone()).collect();
    let focused = SolverProblem {
        premises: &chosen,
        ..problem.clone()
    };
    let mut pass = Pass::select(&focused, true);
    // When the full problem fits, avoid multiplying recursive `goal_split` branches on
    // SInE projections: on `CompactHigher` (e.g. Mizar40/Isabelle/HOL4 100+ axiom theories
    // with conjunctive/existential goals), route directly to `superposition` on the SInE
    // subset instead of discarding the projection!
    if policy == Projection::Compact && pass.name != crate::engines::superposition::ENGINE_NAME {
        return Err(());
    }
    if policy == Projection::CompactHigher && pass.name == crate::engines::goal_split::ENGINE_NAME {
        pass = Pass {
            name: crate::engines::superposition::ENGINE_NAME,
            run: crate::engines::superposition::run,
            cap: usize::MAX,
        };
    }
    pass.cap = budget.remaining_work() / divisor;
    if pass.cap == 0 {
        return Err(());
    }
    match pass.try_proof(&focused, budget, max_nodes, totals) {
        Ok(proof) => Ok(restore_slots(proof, keep, budget)),
        Err(why) if why.is_rejected() => Err(()),
        Err(_) => Ok(None),
    }
}

pub(crate) fn attempt<G: Clone + Ord>(
    policy: Projection,
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    max_nodes: usize,
    totals: &mut SolveStats,
) -> Option<SolvedProof<G>> {
    let default_cap = budget.remaining_work() / 4;
    let cap = if policy == Projection::Oversized
        && (problem.premises.len() > default_cap
            || (problem.premises.len() >= 16_384
                && problem.premises.len().saturating_mul(3) > default_cap))
    {
        // Huge theories (e.g. 50k–100k axioms) exceed a quarter-budget scan cap;
        // permit up to 3/4 of the Tier-2 allowance so formula-level SInE can prune
        // before clausification instead of dying on full-theory clausification.
        (budget.remaining_work().saturating_mul(3)) / 4
    } else {
        default_cap
    };
    if budget.rejection().is_some() || problem.premises.len() > cap {
        return None;
    }
    let mut scan = budget.with_work_cap(cap);
    let built = build_graph(problem, &mut scan);
    let spent = budget.settle(cap, &scan);
    totals.work_used = totals.work_used.saturating_add(spent);
    let (graph, levels) = built?;

    // Keep only strict expansions. Preserve order and import identity.
    let mut tried_hashes: Vec<u64> = Vec::new();
    let mut previous = 0;
    for &(depth, divisor) in policy.probes() {
        let keep: Vec<_> = levels
            .iter()
            .enumerate()
            .filter_map(|(i, &level)| (level <= depth).then_some(i))
            .collect();
        if keep.len() > levels.len() / 2 || keep.len() > budget.max_clauses() {
            break;
        }
        if keep.len() == previous {
            continue;
        }
        previous = keep.len();
        tried_hashes.push(subset_fingerprint(&keep));
        match try_subset(policy, problem, &keep, divisor, budget, max_nodes, totals) {
            Ok(Some(proof)) => return Some(proof),
            Ok(None) => {}
            Err(()) => return None,
        }
    }

    // If no active premise shares any symbol with the goal (or goal has no symbols),
    // tighter SInE profiles can never select a smaller useful subset.
    if !graph.has_seed_overlap() {
        return None;
    }

    // If the default tolerance (2.0, sgt=12) either pulled in too many premises
    // or failed to find a refutation, probe tighter and Vampire-disjunction SInE
    // profiles using the already built symbol graph (zero extra AST scan cost).
    let extra_profiles: &[(usize, usize, bool, &[u8], usize)] = match policy {
        Projection::Oversized => &[
            (10, 0, false, &[1, 2, 3, 5], 4),
            (13, 8, true, &[2, 4], 3),
        ],
        Projection::Compact if levels.len() >= 64 => &[
            (10, 0, false, &[2, 4], 6),
            (13, 8, true, &[3], 5),
        ],
        Projection::CompactHigher if levels.len() >= 64 => &[
            (10, 0, false, &[2], 7),
            (12, 8, true, &[2], 7),
        ],
        Projection::Compact | Projection::CompactHigher => &[],
    };
    let max_keep_ratio = match policy {
        Projection::Oversized => (levels.len().saturating_mul(3)) / 4,
        Projection::Compact | Projection::CompactHigher => levels.len() / 2,
    };
    for &(tol_tenths, max_sgt, vamp_disj, depths, divisor) in extra_profiles {
        let eval_cost = (levels.len() / 64).max(1);
        if budget.rejection().is_some()
            || budget.remaining_work() < 2048.max(eval_cost)
            || !budget.consume_work(eval_cost)
        {
            break;
        }
        totals.work_used = totals.work_used.saturating_add(eval_cost);
        let max_d = depths.iter().copied().max().unwrap_or(1);
        let alt_levels = graph.levels(tol_tenths, max_sgt, max_d, vamp_disj);
        for &depth in depths {
            let keep: Vec<_> = alt_levels
                .iter()
                .enumerate()
                .filter_map(|(i, &level)| (level <= depth).then_some(i))
                .collect();
            if keep.is_empty() || keep.len() > max_keep_ratio || keep.len() > budget.max_clauses() {
                break;
            }
            let fp = subset_fingerprint(&keep);
            if tried_hashes.contains(&fp) {
                continue;
            }
            tried_hashes.push(fp);
            match try_subset(policy, problem, &keep, divisor, budget, max_nodes, totals) {
                Ok(Some(proof)) => return Some(proof),
                Ok(None) => {}
                Err(()) => return None,
            }
        }
    }
    None
}
