//! A bounded pass for quantified unit equations and one ground disequality.
//! Only the two sides of the goal and ground facts seed the search. A round
//! matches patterns against a frozen congruence index, then repairs it before
//! the next round. This can match a repeated variable on syntactically
//! different but already equal arguments. Either orientation of a rule is
//! admissible if all its variables are determined by the matched side.
//!
//! The graph is private search state. A hit must expand to ordinary
//! demodulations of the negative literal followed by equality resolution.
//! The caller reconstructs and checks that refutation like any other.

mod explain;
mod graph;
mod matching;
mod polynomial;
#[cfg(test)]
mod tests;

use super::calculus::ClauseArena;
use super::cnf::RawInputClause;
use super::search::SaturationOutcome;
use super::term::{ClauseId, FoAtom, FoLit, FoTerm, SymId, VarId};
use crate::engines::BudgetTracker;
use graph::{Graph, Reason};
use matching::{Pattern, Search};
use std::collections::BTreeSet;

type Id = usize;
type Bindings = Vec<(VarId, Id)>;
type Attempt<T> = Result<T, Miss>;
#[derive(Debug)]
enum Miss {
    Work,
    Capacity,
    Unsupported,
    FixedPoint,
    Oversize,
}

// Bound recursive term construction and congruence explanations independently
// of caller-configurable work and clause limits.
const MAX_SIZE: usize = 128;
const MAX_PATH: usize = 128;

struct Meter<'a> {
    tracker: &'a mut BudgetTracker,
    credit: usize,
    node_limit: usize,
    generated: usize,
}

impl Meter<'_> {
    fn visit(&mut self, n: usize) -> Attempt<()> {
        self.tracker
            .prepay(n, &mut self.credit)
            .then_some(())
            .ok_or(Miss::Work)
    }

    // Count each new candidate substitution and each materialized inference.
    // Even a redundant or overlarge instance costs work and a candidate slot.
    fn emit(&mut self) -> Attempt<()> {
        if self.generated >= self.tracker.max_clauses() {
            return Err(Miss::Capacity);
        }
        if !self.tracker.consume_work(1) {
            return Err(Miss::Work);
        }
        self.generated += 1;
        Ok(())
    }
}

pub(super) fn is_equation(input: &RawInputClause) -> bool {
    unit(input).is_some()
}

fn unit(input: &RawInputClause) -> Option<(bool, &FoTerm, &FoTerm)> {
    let [FoLit {
        positive,
        atom: FoAtom::Eq(l, r),
    }] = input.lits.as_slice()
    else {
        return None;
    };
    Some((*positive, l, r))
}

// Count and collect variables together. Reject a deep or wide input before
// building a substitution or traversing it recursively.
fn variables(root: &FoTerm, space: &mut usize, meter: &mut Meter<'_>) -> Attempt<BTreeSet<VarId>> {
    let mut vars = BTreeSet::new();
    let mut pending = vec![root];
    while let Some(t) = pending.pop() {
        meter.visit(1)?;
        *space = space.checked_sub(1).ok_or(Miss::Oversize)?;
        match t {
            FoTerm::Var(v) => {
                vars.insert(*v);
            }
            FoTerm::App(_, args) => {
                if args.len() > space.saturating_sub(pending.len()) {
                    return Err(Miss::Oversize);
                }
                pending.extend(args);
            }
        }
    }
    Ok(vars)
}

fn attempt(
    inputs: &[RawInputClause],
    many_sorted: bool,
    meter: &mut Meter<'_>,
) -> Attempt<(ClauseArena, ClauseId)> {
    let mut patterns = vec![];
    let mut goal = None;
    let mut facts = vec![];
    for (slot, cl) in inputs.iter().enumerate() {
        meter.visit(1)?;
        let (positive, l, r) = unit(cl).ok_or(Miss::Unsupported)?;
        let mut space = MAX_SIZE;
        let left = variables(l, &mut space, meter)?;
        let right = variables(r, &mut space, meter)?;
        let ground = left.is_empty() && right.is_empty();
        if positive {
            if ground {
                facts.push((slot, l, r));
                continue;
            }
            if right.is_subset(&left) && (!many_sorted || l.head_sym().is_some()) {
                patterns.push(Pattern::new(slot, l, r, l));
            }
            if left.is_subset(&right) && (!many_sorted || r.head_sym().is_some()) {
                patterns.push(Pattern::new(slot, l, r, r));
            }
        } else if goal.is_none() && ground {
            goal = Some((slot, l, r));
        } else {
            return Err(Miss::Unsupported);
        }
    }
    let (slot, left, right) = goal.ok_or(Miss::Unsupported)?;
    if patterns.is_empty() {
        return Err(Miss::Unsupported);
    }
    let mut graph = Graph::default();
    let empty = Bindings::new();
    meter.generated = inputs.len();
    if !many_sorted && inputs.len() >= 3 {
        if let Ok(proof) = polynomial::normalize(inputs, slot, left, right, meter) {
            return Ok(proof);
        }
    }
    let l = graph.add(left, &empty, meter)?;
    let r = graph.add(right, &empty, meter)?;
    for (slot, a, b) in facts {
        let x = graph.add(a, &empty, meter)?;
        let y = graph.add(b, &empty, meter)?;
        graph.merge(x, y, Reason::input(slot), meter)?;
    }
    let mut search = Search::default();
    'rounds: loop {
        let classes = graph.rebuild(meter)?;
        if graph.connected(l, r, meter)? {
            break;
        }
        let mut changed = false;
        for pattern in &patterns {
            if search.matches(pattern, &classes, &mut graph, meter)? {
                changed = true;
                if graph.connected(l, r, meter)? {
                    break 'rounds;
                }
            }
        }
        if !changed {
            return Err(Miss::FixedPoint);
        }
    }
    graph.proof(inputs, slot, l, r, meter)
}

pub(super) fn probe(
    inputs: &[RawInputClause],
    many_sorted: bool,
    budget: &mut BudgetTracker,
) -> Option<SaturationOutcome> {
    if !budget.is_tier2() || inputs.len() < 2 {
        return None;
    }
    let cap = budget.remaining_work() / 16;
    let node_limit = budget.max_clauses().saturating_sub(inputs.len());
    if cap == 0 || node_limit < 3 {
        return None;
    }
    let mut slice = budget.with_work_cap(cap);
    let mut meter = Meter {
        tracker: &mut slice,
        credit: 0,
        node_limit,
        generated: 0,
    };
    let result = attempt(inputs, many_sorted, &mut meter);
    let clauses_generated = meter.generated;
    let work_used = budget.settle(cap, &slice);
    Some(match result {
        Ok((arena, empty_clause)) => SaturationOutcome::Refuted {
            arena,
            empty_clause,
            work_used,
            clauses_generated,
        },
        // Exhaustion here only ends a bounded probe. Even a fixed point in
        // this fragment says nothing about satisfiability.
        Err(_) => SaturationOutcome::Saturated {
            complete: false,
            work_used,
            clauses_generated,
        },
    })
}
