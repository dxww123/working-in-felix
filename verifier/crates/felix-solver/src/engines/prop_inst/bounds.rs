//! Construct a witness below finitely many bounds. One comparison extends
//! an already proved existential. Eliminating that existential once per
//! extension avoids a binary tree of independent proof searches.
use super::*;
use felix_core::{instantiate_canonical, shift_canonical};
use CanonicalTerm as Term;

const MAX_BOUNDS: usize = 12;

fn tail<G>(mut t: &Term<G>) -> (usize, usize, &Term<G>) {
    let mut n = 0;
    let mut steps = 0;
    while let Term::Forall(_, b) | Term::Imp(_, b) = t {
        n += usize::from(matches!(t, Term::Forall(..)));
        steps += 1;
        t = b;
    }
    (n, steps, t)
}

fn relation<G: Eq>(t: &Term<G>) -> Option<&Term<G>> {
    let Term::Or(a, b) = tail(t).2 else {
        return None;
    };
    let (h, x) = a.application_spine();
    let (k, y) = b.application_spine();
    if let ([u, v], [w, z]) = (x.as_slice(), y.as_slice()) {
        if h == k && u == z && v == w && matches!(h, Term::Global(_)) {
            return Some(h);
        }
    }
    None
}

pub(super) fn try_prove<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    work: &mut usize,
) -> Option<BuiltProof<G>> {
    let Term::Exists(CoreType::Set, body) = problem.goal.term() else {
        return None;
    };
    let head = problem
        .premises
        .iter()
        .find_map(|p| relation(p.fact.term()))?;
    let mut levels = Vec::new();
    let mut remaining = body.as_ref().clone();
    while let Some((next, bound)) = remove_bound(&remaining, head, MAX_BOUNDS * 2) {
        if levels.len() >= MAX_BOUNDS {
            return None;
        }
        levels.push((remaining, bound));
        remaining = next;
    }
    if levels.len() < 2 {
        return None;
    }
    let mut slice = budget.with_work_cap((budget.remaining_work() / 2).min(1024));
    let before = slice.remaining_work();
    let mut trial = rec.clone();
    let mut search = Search {
        head,
        budget: &mut slice,
        rec: &mut trial,
    };
    let proof = search.minimum(problem.ctx, levels);
    let used = budget.settle(before, &slice);
    *work += used;
    if proof.is_some() {
        *rec = trial;
    }
    proof
}

/// Remove one comparison while retaining the original bracketing of the
/// other conjuncts. Arbitrary auxiliary predicates stay in every prefix.
fn remove_bound<G: Clone + Eq>(
    body: &Term<G>,
    head: &Term<G>,
    depth: usize,
) -> Option<(Term<G>, Term<G>)> {
    if depth == 0 {
        return None;
    }
    let Term::And(l, r) = body else { return None };
    for (t, other, rev) in [(r, l, false), (l, r, true)] {
        if let Term::App(f, v) = t.as_ref() {
            if matches!(f.as_ref(),Term::App(h,x) if h.as_ref()==head&&matches!(x.as_ref(),Term::Bound(0)))
                && !contains_bound_below(v, 1)
            {
                return Some((other.as_ref().clone(), unshift_canonical(1, 0, v)));
            }
        }
        if let Some((next, x)) = remove_bound(t, head, depth - 1) {
            let rest = if rev {
                Term::And(next.into(), other.clone())
            } else {
                Term::And(other.clone(), next.into())
            };
            return Some((rest, x));
        }
    }
    None
}

struct Search<'a, 'p, G> {
    head: &'a Term<G>,
    budget: &'a mut BudgetTracker,
    rec: &'a mut ProofReconstructor<'p, G>,
}

impl<G: Clone + Ord> Search<'_, '_, G> {
    fn rel(&self, x: &Term<G>, y: &Term<G>) -> Term<G> {
        Term::app(Term::app(self.head.clone(), x.clone()), y.clone())
    }

    fn minimum(
        &mut self,
        ctx: &ProofContext<G>,
        mut levels: Vec<(Term<G>, Term<G>)>,
    ) -> Option<BuiltProof<G>> {
        let (mut body, first) = levels.pop()?;
        let mut previous = self.witness(ctx, &body, &first)?;
        while let Some((next, bound)) = levels.pop() {
            let scope = ctx.extend_binder(CoreType::Set);
            let known = scope.scoped_term(&body).ok()?;
            let child = scope.extend_hypothesis(known.clone());
            let new = shift_canonical(1, 0, &bound);
            let old = Term::Bound(0);
            let extended = shift_canonical(1, 1, &next);
            let left = self.rel(&old, &new);
            let right = self.rel(&new, &old);
            let disjunction = Term::Or(left.clone().into(), right.clone().into());
            let total = self.infer(&child, &disjunction)?;
            let a = self.branch(&child, &left, &extended, &old)?;
            let b = self.branch(&child, &right, &extended, &new)?;
            let proof = self.rec.prove_or_elim_in(&child, total, a, b).ok()?;
            let implication = self.rec.prove_imp_intro(known, proof).ok()?;
            let result = ctx
                .scoped_term(&Term::Exists(CoreType::Set, next.clone().into()))
                .ok()?;
            previous = self
                .rec
                .prove_exists_elim_in(ctx, previous, result, implication)
                .ok()?;
            body = next;
        }
        Some(previous)
    }

    fn branch(
        &mut self,
        ctx: &ProofContext<G>,
        hyp: &Term<G>,
        body: &Term<G>,
        x: &Term<G>,
    ) -> Option<BuiltProof<G>> {
        let fact = ctx.scoped_term(hyp).ok()?;
        let proof = self.witness(&ctx.extend_hypothesis(fact.clone()), body, x)?;
        self.rec.prove_imp_intro(fact, proof).ok()
    }

    fn witness(
        &mut self,
        ctx: &ProofContext<G>,
        body: &Term<G>,
        x: &Term<G>,
    ) -> Option<BuiltProof<G>> {
        let proof = self.build(ctx, &instantiate_canonical(x, body), 2 * MAX_BOUNDS)?;
        let witness = ctx.scoped_term(x).ok()?;
        let statement = ctx.extend_binder(CoreType::Set).scoped_term(body).ok()?;
        self.rec
            .prove_exists_intro_in(ctx, witness, statement, proof)
            .ok()
    }

    fn build(&mut self, ctx: &ProofContext<G>, t: &Term<G>, depth: usize) -> Option<BuiltProof<G>> {
        if depth == 0 || !self.budget.consume_work(1) {
            return None;
        }
        if let Term::And(a, b) = t {
            let l = self.build(ctx, a, depth - 1)?;
            let r = self.build(ctx, b, depth - 1)?;
            return self.rec.prove_and_intro(l, r).ok();
        }
        if t.application_spine().0 == self.head && !self.local(ctx, t) {
            return self.infer(ctx, t);
        }
        backchain::prove(ctx, t, self.budget, self.rec, 4)
    }

    fn local(&self, ctx: &ProofContext<G>, t: &Term<G>) -> bool {
        ctx.hypotheses()
            .iter()
            .any(|h| h.term() == t || backchain::contains_conjunct(h.term(), t, MAX_BOUNDS))
    }

    fn infer(&mut self, ctx: &ProofContext<G>, goal: &Term<G>) -> Option<BuiltProof<G>> {
        for (i, p) in self.rec.premises().iter().enumerate() {
            let (n, steps, pattern) = tail(p.fact.term());
            if n > MAX_BOUNDS || steps > 2 * MAX_BOUNDS {
                continue;
            }
            let mut slots = vec![None; n];
            if !match_pattern(pattern, goal, n, 0, &mut slots) {
                continue;
            }
            if !self.budget.consume_work(1) {
                return None;
            }
            // The opened existential is the only possible intermediate
            // point when deriving a new bound by transitivity.
            let args = slots.into_iter().map(|v| v.unwrap_or(Term::Bound(0)));
            let mut trial = self.rec.clone();
            let source = trial.use_premise_in(ctx, i).ok()?;
            let proof = backchain::apply_with(ctx, source, steps, args, &mut trial, |g, r| {
                if g.application_spine().0 == self.head && !self.local(ctx, g) {
                    return None;
                }
                backchain::prove(ctx, g, self.budget, r, 4)
            });
            if let Some(proof) = proof {
                *self.rec = trial;
                return Some(proof);
            }
        }
        None
    }
}
