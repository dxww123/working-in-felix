//! Search a bounded path when a fixed normal form requires unavailable
//! guards. Candidate edges come from equations in scope. The selected
//! path must be proved edge by edge, including every guard.
use super::*;
use crate::engines::patterns::extract_conj;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

mod reduction;
mod rules;
use reduction::Reduction;
use rules::{Operation, Permutation};

const MAX_FACTORS: usize = 8;
const MAX_EDGES: usize = 48;
const MAX_VISITS: usize = 384;

pub(super) fn prove<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let Term::Eq(CoreType::Set, l, r) = problem.goal.term() else {
        return None;
    };
    let mut search = [r, l]
        .into_iter()
        .find_map(|t| Search::new(problem, t, budget))?;
    let path = search.path(l, r, budget)?;
    let mut proof = None;
    for step in path.windows(2) {
        let edge = search.replay(problem.ctx, &step[0], &step[1], budget, rec)?;
        proof = Some(match proof {
            None => edge,
            Some(prefix) => rec.prove_trans_in(problem.ctx, prefix, edge).ok()?,
        });
    }
    proof
}

struct Search<'a, G> {
    op: Operation<'a, G>,
    rules: Vec<Permutation<'a, G>>,
    reductions: Vec<Reduction<'a, G>>,
    allow_derived: bool,
    facts: BTreeSet<&'a Term<G>>,
    aliases: BTreeMap<&'a Term<G>, Vec<&'a Term<G>>>,
    cache: BTreeMap<Term<G>, Vec<Term<G>>>,
}

impl<'a, G: Clone + Ord> Search<'a, G> {
    fn new(
        problem: &'a SolverProblem<'_, G>,
        t: &'a Term<G>,
        budget: &mut BudgetTracker,
    ) -> Option<Self> {
        let op = Operation::of(t)?;
        let rules: Vec<_> = problem
            .premises
            .iter()
            .filter_map(|p| Permutation::from(p.fact.term(), &op, problem.ctx, budget))
            .take(8)
            .collect();
        if rules.is_empty() {
            return None;
        }
        let reductions = Reduction::collect(problem, &op);
        // A closure theorem can establish domain guards that have no
        // exact local witness until an intermediate product is formed.
        let allow_derived = !reductions.is_empty()
            || problem.premises.iter().any(|p| {
                let mut t = p.fact.term();
                while let Term::Forall(_, b) | Term::Imp(_, b) = t {
                    t = b;
                }
                matches!(t, Term::App(..))
                    && t.application_spine()
                        .1
                        .iter()
                        .any(|a| op.split(a).is_some())
            });
        let mut search = Self {
            reductions,
            allow_derived,
            op,
            rules,
            facts: BTreeSet::new(),
            aliases: BTreeMap::new(),
            cache: BTreeMap::new(),
        };
        for h in problem.ctx.hypotheses() {
            search.record(h.term(), 12);
        }
        Some(search)
    }

    fn record(&mut self, t: &'a Term<G>, depth: usize) {
        if !self.facts.insert(t) {
            return;
        }
        if let Term::Eq(CoreType::Set, a, b) = t {
            self.aliases.entry(a).or_default().push(b);
            self.aliases.entry(b).or_default().push(a);
        } else if let Some((_, a, b)) = extract_conj(t) {
            if depth > 0 {
                self.record(a, depth - 1);
                self.record(b, depth - 1);
            }
        }
    }

    /// Enumerate one changed node at a time. Neighbours of shared
    /// subexpressions are independent of the enclosing operation.
    fn edges(
        &mut self,
        t: &Term<G>,
        budget: &mut BudgetTracker,
        depth: usize,
    ) -> Option<Vec<Term<G>>> {
        if let Some(edges) = self.cache.get(t) {
            return Some(edges.clone());
        }
        if depth >= MAX_FACTORS || !budget.consume_work(1) {
            return None;
        }
        let mut out = Vec::new();
        out.extend(self.reductions.iter().filter_map(|r| r.next(t)));
        if let Some((x, y)) = self.op.split(t) {
            for rule in &self.rules {
                rule.alternatives(t, &self.facts, &mut out, self.allow_derived);
            }
            let left = self.edges(x, budget, depth + 1)?;
            let right = self.edges(y, budget, depth + 1)?;
            out.extend(left.into_iter().map(|a| self.op.app(a, y.clone())));
            out.extend(right.into_iter().map(|b| self.op.app(x.clone(), b)));
        } else if self.reductions.iter().any(|r| r.distributes(t, &self.op)) {
            let Term::App(f, x) = t else { return None };
            let args = self.edges(x, budget, depth + 1)?;
            out.extend(args.into_iter().map(|y| Term::app(f.as_ref().clone(), y)));
        }
        if let Some(eq) = self.aliases.get(t) {
            out.extend(eq.iter().take(MAX_FACTORS).map(|a| (*a).clone()));
        }
        out.truncate(MAX_EDGES);
        self.cache.insert(t.clone(), out.clone());
        Some(out)
    }

    /// Expand the smaller frontier. The shared cap covers both sides,
    /// including branches that never appear in the returned derivation.
    fn path(
        &mut self,
        l: &Term<G>,
        r: &Term<G>,
        budget: &mut BudgetTracker,
    ) -> Option<Vec<Term<G>>> {
        let mut front = [Front::new(l), Front::new(r)];
        for _ in 0..MAX_VISITS {
            let left = front[0].queue.len();
            let right = front[1].queue.len();
            if (left == 0 && right == 0) || !budget.consume_work(1) {
                return None;
            }
            let side = usize::from(left == 0 || (right > 0 && left > right));
            let current = front[side].queue.pop_front()?;
            for next in self.edges(&current, budget, 0)? {
                if front[side].parent.contains_key(&next) {
                    continue;
                }
                front[side]
                    .parent
                    .insert(next.clone(), Some(current.clone()));
                if front[1 - side].parent.contains_key(&next) {
                    let mut path = front[0].ancestors(&next);
                    path.reverse();
                    path.extend(front[1].ancestors(&next).into_iter().skip(1));
                    return Some(path);
                }
                front[side].queue.push_back(next);
            }
        }
        None
    }

    fn replay(
        &self,
        ctx: &ProofContext<G>,
        a: &Term<G>,
        b: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        if a == b {
            return rec.prove_refl(&ctx.scoped_term(a).ok()?).ok();
        }
        for rule in &self.reductions {
            if let Some(proof) = rule.local_proof(ctx, a, b, budget, rec) {
                return Some(proof);
            }
        }
        for (x, y, reverse) in [(a, b, false), (b, a, true)] {
            let eq = Term::Eq(CoreType::Set, x.clone().into(), y.clone().into());
            if self.facts.contains(&eq) {
                let proof = backchain::prove(ctx, &eq, budget, rec, 4)?;
                return if reverse {
                    rec.prove_symm_in(ctx, proof).ok()
                } else {
                    Some(proof)
                };
            }
        }
        if let (Some((x, y)), Some((u, v))) = (self.op.split(a), self.op.split(b)) {
            if x != u && y != v {
                return self.step(ctx, rec, budget, a, b);
            }
        }
        if let (Term::App(f, x), Term::App(g, y)) = (a, b) {
            if f == g || x == y {
                let op = self.replay(ctx, f, g, budget, rec)?;
                let arg = self.replay(ctx, x, y, budget, rec)?;
                return rec.prove_cong_app(op, arg).ok();
            }
        }
        self.step(ctx, rec, budget, a, b)
    }

    // A guard on a composite operand can follow from a guard on its
    // local name. Transport the proved guard along the actual equation.
    fn step(
        &self,
        ctx: &ProofContext<G>,
        rec: &mut ProofReconstructor<'_, G>,
        budget: &mut BudgetTracker,
        a: &Term<G>,
        b: &Term<G>,
    ) -> Option<BuiltProof<G>> {
        use crate::engines::patterns::substitution::{build_leibniz_pred, replace_subterm};
        equation::step_with(ctx, rec, budget, a, Some(b), |guard, budget, r| {
            for input in guard.application_spine().1 {
                let Some(aliases) = self.aliases.get(input) else {
                    continue;
                };
                for &name in aliases.iter().take(MAX_FACTORS) {
                    if !budget.consume_work(1) {
                        return None;
                    }
                    if !matches!(name, Term::Bound(_)) {
                        continue;
                    }
                    let (folded, changed) = replace_subterm(guard, input, name, 0);
                    if !changed {
                        continue;
                    }
                    let mut trial = r.clone();
                    let Some(known) = backchain::prove(ctx, &folded, budget, &mut trial, 8) else {
                        continue;
                    };
                    let eq = self.replay(ctx, name, input, budget, &mut trial)?;
                    let predicate = build_leibniz_pred(guard, input)?;
                    let result = trial
                        .prove_subst_eq_in(ctx, known, eq, &predicate, guard)
                        .ok()?;
                    *r = trial;
                    return Some(result);
                }
            }
            None
        })
    }
}

struct Front<G> {
    queue: VecDeque<Term<G>>,
    parent: BTreeMap<Term<G>, Option<Term<G>>>,
}

impl<G: Clone + Ord> Front<G> {
    fn new(t: &Term<G>) -> Self {
        Self {
            queue: VecDeque::from([t.clone()]),
            parent: BTreeMap::from([(t.clone(), None)]),
        }
    }
    fn ancestors(&self, t: &Term<G>) -> Vec<Term<G>> {
        let mut out = vec![t.clone()];
        let mut t = t.clone();
        while let Some(parent) = &self.parent[&t] {
            out.push(parent.clone());
            t = parent.clone();
        }
        out
    }
}
