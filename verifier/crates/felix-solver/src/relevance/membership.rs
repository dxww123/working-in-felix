//! A lambda describing a set or family may be accompanied by an ordinary
//! first-order membership law. Prefer the latter when goal variables can
//! be connected by their pointwise definitions and typing conditions.
use super::{engines, BudgetTracker, Pass, PremiseSource, SolveStats, SolvedProof, SolverProblem};
use crate::strategy::local_definitions::{restoration_nodes, restore};
use engines::ho_reduce::term_has_ho;
use felix_core::{
    canonical_free_indices_with, counted_canonical_globals, CanonicalTerm as Term,
    CoreIntrinsicTag as Tag,
    CoreType::{Prop, Set},
};
use felix_kernel::ProofContext;
use std::collections::BTreeSet;
use Term::*;
mod conditional;
mod contracts;
mod definitions;
mod intervals;
mod links;
#[cfg(test)]
mod tests;

type Vars = BTreeSet<usize>;

fn variables<G: Clone>(term: &Term<G>, depth: usize, scan: &mut BudgetTracker) -> Option<Vars> {
    let ids =
        canonical_free_indices_with(&mut || scan.consume_work(1).then_some(()).ok_or(()), term)
            .ok()?;
    Some(
        ids.into_iter()
            .filter_map(|i| i.checked_sub(depth))
            .collect(),
    )
}

fn visible<G: Clone + Ord>(symbols: &BTreeSet<G>, term: &Term<G>) -> bool {
    match term.application_spine().0 {
        Global(g) => symbols.contains(g),
        Intrinsic(_) => true,
        _ => false,
    }
}

struct Link {
    index: usize,
    anchors: Vars,
    introduced: Vars,
}

struct Selection<G> {
    globals: BTreeSet<G>,
    goal: Vars,
    links: Vec<Link>,
}

impl<G: Clone + Ord> Selection<G> {
    /// Follow the left side of equations, but only if it is anchored by
    /// known rigid variables. Conjunctions are considered one atom at a time.
    fn inspect(
        &mut self,
        index: usize,
        root: &Term<G>,
        goal: &Term<G>,
        scan: &mut BudgetTracker,
    ) -> Option<()> {
        let mut pending = vec![(0, root)];
        while let Some((depth, atom)) = pending.pop() {
            if !scan.consume_work(1) || self.links.len() >= 256 {
                return None;
            }
            if let And(a, b) = atom {
                pending.extend([(depth, a.as_ref()), (depth, b.as_ref())]);
                continue;
            }
            if let Forall(Set, t) = atom {
                if depth == 0 {
                    let output = match t.as_ref() {
                        Imp(_, b) => b.as_ref(),
                        term => term,
                    };
                    pending.push((1, output));
                }
                continue;
            }
            let (anchor, expansion) = match atom {
                Eq(Set, left, right)
                    if matches!(left.as_ref(),Bound(i) if depth==0 && self.goal.contains(i)
                        && (!matches!(right.as_ref(),App(..)) || visible(&self.globals,right)))
                        || (visible(&self.globals, left)
                            && (depth == 0 || visible(&self.globals, right))) =>
                {
                    (left.as_ref(), Some(right.as_ref()))
                }
                Eq(Prop, left, right) if depth > 0 && visible(&self.globals, left) => {
                    (left.as_ref(), Some(right.as_ref()))
                }
                Imp(left, right) if matches!(goal,Eq(Prop,a,b) if left==a || left==b) => {
                    (left.as_ref(), Some(right.as_ref()))
                }
                App(_, set) if matches!(atom.application_spine().0, Intrinsic(Tag::Member)) => {
                    if !matches!(set.as_ref(), Bound(_))
                        && !matches!(set.application_spine().0, Global(g) if self.globals.contains(g))
                    {
                        continue;
                    }
                    (atom, None)
                }
                App(..) if visible(&self.globals, atom) => (atom, None),
                // Goal parameters can expand to a singleton and another
                // set. Preserve an explicit negative membership between
                // those inputs, without introducing further variables.
                Not(t)
                    if depth == 0
                        && matches!(goal, App(..))
                        && matches!(t.application_spine().0, Intrinsic(Tag::Member)) =>
                {
                    (t.as_ref(), None)
                }
                _ => continue,
            };
            let anchors = variables(anchor, depth, scan)?;
            if anchors.is_empty() {
                continue;
            }
            let introduced = if let Some(rhs) = expansion {
                variables(rhs, depth, scan)?
            } else {
                Vars::new()
            };
            self.links.push(Link {
                index,
                anchors,
                introduced,
            });
        }
        Some(())
    }

    fn indices(self, scan: &mut BudgetTracker) -> Option<Vec<usize>> {
        let mut known = self.goal;
        let mut result = Vars::new();
        for _ in 0..4 {
            let before = known.len();
            for link in &self.links {
                if !scan.consume_work(1) {
                    return None;
                }
                if link.anchors.is_subset(&known) {
                    known.extend(&link.introduced);
                    result.insert(link.index);
                }
            }
            if known.len() == before {
                break;
            }
        }
        (!result.is_empty()).then(|| result.into_iter().collect())
    }
}

fn select<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    scan: &mut BudgetTracker,
) -> Option<Vec<usize>> {
    let mut globals = BTreeSet::new();
    let mut membership = false;
    for p in problem.premises {
        if !matches!(p.source, PremiseSource::Imported) {
            continue;
        }
        let term = p.fact.term();
        let cap = scan.remaining_work() as u64;
        let (symbols, remaining) = counted_canonical_globals(cap, term);
        scan.deduct((cap - remaining) as usize);
        globals.extend(symbols.ok()?);
        let mut body = term;
        while let Forall(Set, b) | Imp(_, b) = body {
            body = b;
        }
        membership |=
            matches!(body,Eq(Prop,a,_) if matches!(a.application_spine().0,Intrinsic(Tag::Member)));
    }
    if !membership {
        return None;
    }
    if let Some(indices) = contracts::select(problem, &globals, scan) {
        return Some(indices);
    }
    let goal = variables(problem.goal.term(), 0, scan)?;
    if goal.is_empty() {
        return None;
    }
    let mut selection = Selection {
        globals,
        goal,
        links: Vec::new(),
    };
    let mut opaque = false;
    for (index, h) in problem.ctx.hypotheses().iter().enumerate() {
        if term_has_ho(problem.ctx, h.term()) {
            opaque = true;
            continue;
        }
        selection.inspect(index, h.term(), problem.goal.term(), scan)?;
    }
    if !opaque {
        return None;
    }
    let indices = selection.indices(scan)?;
    (indices.len() < problem.ctx.hypotheses().len()).then_some(indices)
}

pub(super) fn attempt<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    higher: bool,
    budget: &mut BudgetTracker,
    max_nodes: usize,
    totals: &mut SolveStats,
) -> Option<SolvedProof<G>> {
    let ctx = problem.ctx;
    let alias_goal = match problem.goal.term() {
        Eq(Set, a, b) => matches!((a.as_ref(), b.as_ref()), (Bound(_), Bound(_))),
        App(h, x) => matches!((h.as_ref(), x.as_ref()), (Global(_), App(..))),
        _ => false,
    };
    if !higher && !alias_goal {
        return None;
    }
    if !(4..=96).contains(&ctx.hypotheses().len())
        || problem.premises.len() > 32
        || budget.remaining_work() < 16384
    {
        return None;
    }
    let cap = 4096.min(budget.remaining_work() / 16);
    let mut scan = budget.with_work_cap(cap);
    let selected = if term_has_ho(ctx, problem.goal.term()) {
        contracts::separation(ctx, problem.goal.term(), &mut scan)
    } else {
        intervals::select(problem, &mut scan)
            .or_else(|| contracts::rewrite(ctx, problem.goal.term(), &mut scan))
            .or_else(|| links::direct(ctx, problem.goal.term(), &mut scan))
            .or_else(|| definitions::select(problem, &mut scan))
            .or_else(|| conditional::select(problem, &mut scan))
            .or_else(|| {
                if !higher {
                    return None;
                }
                let indices = select(problem, &mut scan)?;
                // Extensional equality of two applications splits into
                // independent directions, each with a witness search.
                let bidirectional = matches!(problem.goal.term(), Eq(Set,l,r)
                    if matches!(l.as_ref(),App(..)) && matches!(r.as_ref(),App(..)));
                Some(links::Slice {
                    indices,
                    primitive: false,
                    cap: if bidirectional { 49152 } else { 32768 },
                })
            })
    };
    let spent = budget.settle(cap, &scan);
    totals.work_used = totals.work_used.saturating_add(spent);
    let links::Slice {
        indices,
        primitive,
        cap,
    } = selected?;
    let nodes = max_nodes.checked_sub(restoration_nodes(&indices)?)?;
    let local = ProofContext::scoped(
        ctx.foundation().clone(),
        ctx.global_typing().clone(),
        ctx.types().clone(),
        indices
            .iter()
            .map(|&i| ctx.hypotheses()[i].clone())
            .collect(),
    );
    // A local existential case split may depend on a primitive union
    // characteristic. Otherwise prefer the cited first-order rules.
    let primitive = primitive
        || local
            .hypotheses()
            .iter()
            .any(|h| matches!(h.term(),Imp(_,b) if matches!(b.as_ref(),Exists(..))));
    let keep: Vec<_> = problem
        .premises
        .iter()
        .enumerate()
        .filter_map(|(i, p)| {
            (primitive || matches!(p.source, PremiseSource::Imported)).then_some(i)
        })
        .collect();
    let premises: Vec<_> = keep.iter().map(|&i| problem.premises[i].clone()).collect();
    let focused = SolverProblem {
        ctx: &local,
        premises: &premises,
        ..problem.clone()
    };
    // A conjunction shares this slice across its branches. On retry let
    // both sides draw from the remaining budget before abandoning the view.
    let cap = if budget.local_retry && matches!(problem.goal.term(), And(..)) {
        cap.saturating_mul(2)
    } else {
        cap
    };
    let pass = Pass {
        name: engines::goal_split::ENGINE_NAME,
        run: engines::goal_split::run,
        // Preserve at least one sixth for fallback and a third when
        // only a single direction is being searched.
        cap: cap.min(budget.remaining_work() / 6 * if cap > 32768 { 5 } else { 4 }),
    };
    let solved = pass.try_proof(&focused, budget, nodes, totals).ok()?;
    let solved = super::restore_slots(solved, &keep, budget)?;
    restore(problem, &indices, solved, max_nodes, budget)
}
