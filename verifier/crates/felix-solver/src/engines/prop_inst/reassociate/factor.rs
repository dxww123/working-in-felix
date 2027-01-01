//! Factor common arguments in a guarded binary operation.  The factor list
//! is only a hint: all permutations and reassociations require matching,
//! instantiated equalities with proofs for their preconditions.

use super::*;
use crate::engines::patterns::extract_conj;
use CanonicalTerm as Term;

mod path;

/// Share the work slice between both equalities. Intermediate proof
/// references are committed only when both sides can be reconstructed.
pub(in crate::engines::prop_inst) fn conjunction<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    work: &mut usize,
) -> Option<BuiltProof<G>> {
    let Term::And(a, b) = problem.goal.term() else {
        return None;
    };
    if ![a, b]
        .iter()
        .all(|t| matches!(t.as_ref(), Term::Eq(CoreType::Set, ..)))
    {
        return None;
    }
    let mut slice = budget.with_work_cap((budget.remaining_work() / 2).min(1024));
    let start = slice.remaining_work();
    let mut trial = rec.clone();
    let result = (|| {
        let mut one = |t: &Term<G>| {
            let target = problem.ctx.scoped_term(t).ok()?;
            let part = SolverProblem {
                goal: &target,
                ..problem.clone()
            };
            prove(&part, &mut slice, &mut trial)
        };
        let left = one(a)?;
        let right = one(b)?;
        trial.prove_and_intro(left, right).ok()
    })();
    let spent = budget.settle(start, &slice);
    *work += spent;
    if result.is_some() {
        *rec = trial;
    }
    result
}

pub(super) fn prove<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let mut fast = rec.clone();
    if let Some(proof) = factorized(problem, budget, &mut fast) {
        *rec = fast;
        return Some(proof);
    }
    path::prove(problem, budget, rec)
}

fn factorized<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let Term::Eq(CoreType::Set, l, r) = problem.goal.term() else {
        return None;
    };
    let Term::App(f, arg) = l.as_ref() else {
        return None;
    };
    let Term::App(h, _) = arg.as_ref() else {
        return None;
    };
    let Term::App(pair, _) = h.as_ref() else {
        return None;
    };
    if !matches!(
        pair.as_ref(),
        Term::Intrinsic(CoreIntrinsicTag::OrderedPair)
    ) {
        return None;
    }
    let mut algebra = Algebra {
        op: f,
        pair,
        ctx: problem.ctx,
        budget,
        rec,
    };
    let (a, b) = algebra.split(l)?;
    algebra.split(a)?;
    algebra.split(b)?;
    let mut shared = Vec::new();
    let mut lhs = Vec::new();
    let mut rhs = algebra.factors(r)?;
    for x in algebra.factors(l)? {
        if let Some(i) = rhs.iter().position(|y| *y == x) {
            shared.push(x);
            rhs.remove(i);
        } else {
            lhs.push(x);
        }
    }
    let mut groups = Vec::new();
    for t in shared {
        groups.push(Group {
            l: t.clone(),
            r: t.clone(),
            proof: algebra.refl(t)?,
        });
    }
    groups.extend(algebra.local_groups(lhs, rhs)?);
    let left = algebra.arrange(l, &groups, false)?;
    let right = algebra.arrange(r, &groups, true)?;
    let mut steps = groups.into_iter().rev();
    let mut bridge = steps.next()?.proof;
    for step in steps {
        bridge = algebra.congruent(step.proof, bridge)?;
    }
    let first = algebra.rec.prove_trans_in(problem.ctx, left, bridge).ok()?;
    let inverse = algebra.rec.prove_symm_in(problem.ctx, right).ok()?;
    algebra.rec.prove_trans_in(problem.ctx, first, inverse).ok()
}

struct Group<G> {
    l: Term<G>,
    r: Term<G>,
    proof: BuiltProof<G>,
}

struct Algebra<'a, 'b, G> {
    op: &'a Term<G>,
    pair: &'a Term<G>,
    ctx: &'a ProofContext<G>,
    budget: &'a mut BudgetTracker,
    rec: &'a mut ProofReconstructor<'b, G>,
}

impl<G: Clone + Ord> Algebra<'_, '_, G> {
    fn split<'t>(&self, t: &'t Term<G>) -> Option<(&'t Term<G>, &'t Term<G>)> {
        let Term::App(op, args) = t else { return None };
        let Term::App(first, y) = args.as_ref() else {
            return None;
        };
        let Term::App(pair, x) = first.as_ref() else {
            return None;
        };
        (op.as_ref() == self.op && pair.as_ref() == self.pair).then_some((x, y))
    }

    fn app(&self, x: &Term<G>, y: &Term<G>) -> Term<G> {
        Term::app(
            self.op.clone(),
            Term::app(Term::app(self.pair.clone(), x.clone()), y.clone()),
        )
    }

    fn factors<'t>(&self, t: &'t Term<G>) -> Option<Vec<&'t Term<G>>> {
        let mut out = Vec::new();
        let mut stack = vec![t];
        while let Some(term) = stack.pop() {
            if let Some((x, y)) = self.split(term) {
                stack.push(y);
                stack.push(x);
            } else {
                out.push(term);
            }
            if out.len() + stack.len() > 8 {
                return None;
            }
        }
        Some(out)
    }

    fn refl(&mut self, t: &Term<G>) -> Option<BuiltProof<G>> {
        self.rec.prove_refl(&self.ctx.scoped_term(t).ok()?).ok()
    }

    fn congruent(&mut self, l: BuiltProof<G>, r: BuiltProof<G>) -> Option<BuiltProof<G>> {
        let pair = self.refl(self.pair)?;
        let left = self.rec.prove_cong_app(pair, l).ok()?;
        let both = self.rec.prove_cong_app(left, r).ok()?;
        let op = self.refl(self.op)?;
        self.rec.prove_cong_app(op, both).ok()
    }

    /// Greedily cover the unmatched factors with explicit local
    /// equations. The bounded path search can still try different pairings.
    fn local_groups(
        &mut self,
        mut lhs: Vec<&Term<G>>,
        mut rhs: Vec<&Term<G>>,
    ) -> Option<Vec<Group<G>>> {
        if lhs.len() != rhs.len() || !lhs.len().is_multiple_of(2) {
            return None;
        }
        let mut out = Vec::new();
        let mut pending: Vec<_> = self
            .ctx
            .hypotheses()
            .iter()
            .rev()
            .map(|h| h.term())
            .collect();
        while !lhs.is_empty() {
            let t = pending.pop()?;
            if !self.budget.consume_work(1) {
                return None;
            }
            if let Some((_, a, b)) = extract_conj(t) {
                pending.extend([b, a]);
                continue;
            }
            let Term::Eq(CoreType::Set, x, y) = t else {
                continue;
            };
            for (l, r, rev) in [(x, y, false), (y, x, true)] {
                let (Some(a), Some(b)) = (self.without_pair(&lhs, l), self.without_pair(&rhs, r))
                else {
                    continue;
                };
                let mut proof = backchain::prove(self.ctx, t, self.budget, self.rec, 4)?;
                if rev {
                    proof = self.rec.prove_symm_in(self.ctx, proof).ok()?;
                }
                out.push(Group {
                    l: l.as_ref().clone(),
                    r: r.as_ref().clone(),
                    proof,
                });
                lhs = a;
                rhs = b;
                break;
            }
        }
        Some(out)
    }

    fn without_pair<'t>(&self, terms: &[&'t Term<G>], t: &Term<G>) -> Option<Vec<&'t Term<G>>> {
        let (x, y) = self.split(t)?;
        let mut next = terms.to_vec();
        for item in [x, y] {
            next.remove(next.iter().position(|v| *v == item)?);
        }
        Some(next)
    }

    fn step(&mut self, l: &Term<G>, r: &Term<G>) -> Option<BuiltProof<G>> {
        equation::step(self.ctx, self.rec, self.budget, l, Some(r))
    }

    fn pull(&mut self, t: &Term<G>, wanted: &Term<G>) -> Option<(Term<G>, BuiltProof<G>)> {
        let (a, b) = self.split(t)?;
        if a == wanted {
            return Some((b.clone(), self.refl(t)?));
        }
        if b == wanted {
            return Some((a.clone(), self.step(t, &self.app(b, a))?));
        }
        let (x, y, swap) = if self.factors(a)?.contains(&wanted) {
            (a, b, None)
        } else {
            (b, a, Some(self.step(t, &self.app(b, a))?))
        };
        let (remaining, sub) = self.pull(x, wanted)?;
        let fixed = self.refl(y)?;
        let lifted = self.congruent(sub, fixed)?;
        let start = if let Some(swap) = swap {
            self.rec.prove_trans_in(self.ctx, swap, lifted).ok()?
        } else {
            lifted
        };
        let lhs = self.app(&self.app(wanted, &remaining), y);
        let end = self.app(&remaining, y);
        let assoc = self.step(&lhs, &self.app(wanted, &end))?;
        Some((end, self.rec.prove_trans_in(self.ctx, start, assoc).ok()?))
    }

    fn pull_group(&mut self, t: &Term<G>, group: &Term<G>) -> Option<(Term<G>, BuiltProof<G>)> {
        let Some((a, b)) = self.split(group) else {
            return self.pull(t, group);
        };
        let (rest, first) = self.pull(t, a)?;
        let (tail, second) = self.pull(&rest, b)?;
        let fixed = self.refl(a)?;
        let middle = self.congruent(fixed, second)?;
        let prefix = self.rec.prove_trans_in(self.ctx, first, middle).ok()?;
        let assoc = self.step(&self.app(a, &self.app(b, &tail)), &self.app(group, &tail))?;
        Some((tail, self.rec.prove_trans_in(self.ctx, prefix, assoc).ok()?))
    }

    fn arrange(&mut self, t: &Term<G>, groups: &[Group<G>], right: bool) -> Option<BuiltProof<G>> {
        let (group, others) = groups.split_first()?;
        let target = if right { &group.r } else { &group.l };
        if others.is_empty() {
            return if t == target {
                self.refl(t)
            } else {
                self.step(t, target)
            };
        }
        let (rest, first) = self.pull_group(t, target)?;
        let other = self.arrange(&rest, others, right)?;
        let fixed = self.refl(target)?;
        let lifted = self.congruent(fixed, other)?;
        self.rec.prove_trans_in(self.ctx, first, lifted).ok()
    }
}
