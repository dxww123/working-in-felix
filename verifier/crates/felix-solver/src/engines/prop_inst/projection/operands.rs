//! A guarded relation can require a different grouping of its arguments.
//! Try one equation at the operand root before matching the relation.
//! Reconstruct the original target by application congruence and equality MP.
use super::*;
pub(super) mod algebra;
mod contract;
mod difference;
mod expand;
mod inclusion;

pub(super) use expand::{derive as expand_goal, relevant as can_expand};
mod joint;
mod obtain;
mod pointwise;
mod witnesses;

/// Prioritize cancellation over blind rewriting only when both images
/// are taken at the same arguments and a contraction rule is available.
pub(super) fn translation<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    work: &mut usize,
) -> Option<BuiltProof<G>> {
    if !difference::relevant(problem) {
        return None;
    }
    attempt(budget, rec, work, |b, r| {
        difference::derive(problem.ctx, problem.goal.term(), b, r, MAX_DEPTH)
    })
}

/// A higher-order rewrite may return the application of a supplied
/// lambda. Contract the outer redex and ask the kernel to check conversion.
pub(super) fn reduce_application<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    proof: BuiltProof<G>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    if let Term::Eq(ty, l, r) = proof.statement().term() {
        if let Term::App(f, x) = r.as_ref() {
            if let Term::Lam(_, b) = f.as_ref() {
                if prop_term_size_bounded(r, 1024) > 1024 {
                    return None;
                }
                let result = felix_core::instantiate_canonical(x, b);
                let target = Term::Eq(ty.clone(), l.clone(), Arc::new(result));
                return rec
                    .prove_convert_in(ctx, proof, &ctx.scoped_term(&target).ok()?)
                    .ok();
            }
        }
    }
    Some(proof)
}

impl<G: Clone + Ord> Local<'_, G> {
    /// When two constructors expose the same representation, compare
    /// their results before expanding aliases in any of their arguments.
    pub(super) fn paired_rewrite(
        &mut self,
        a: &Term<G>,
        b: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        if !matches!((a, b), (Term::App(..), Term::App(..)))
            || a.application_spine().0 != b.application_spine().0
        {
            return None;
        }
        let mut trial = rec.clone();
        let mut attempt = || {
            let l = self.apply(a, budget, &mut trial, true);
            if l.is_none() {
                // There may be several local equations for the same
                // application. Pick the one matching the other image
                // instead of committing to the first local rewrite.
                self.direct(a, &mut trial)?;
                let right = self.apply(b, budget, &mut trial, true)?;
                let Term::Eq(_, _, image) = right.statement().term() else {
                    return None;
                };
                let first = self.congruence(a, image, &mut trial)?;
                let last = trial.prove_symm_in(self.ctx, right).ok()?;
                return trial.prove_trans_in(self.ctx, first, last).ok();
            }
            let l = l?;
            let r = self.apply(b, budget, &mut trial, true)?;
            let (Term::Eq(_, _, x), Term::Eq(_, _, y)) =
                (l.statement().term(), r.statement().term())
            else {
                return None;
            };
            if !self.compatible(x, y, MAX_DEPTH) {
                return None;
            }
            let mid = self.congruence(x, y, &mut trial)?;
            let first = trial.prove_trans_in(self.ctx, l, mid).ok()?;
            let last = trial.prove_symm_in(self.ctx, r).ok()?;
            trial.prove_trans_in(self.ctx, first, last).ok()
        };
        let proof = attempt();
        if proof.is_some() {
            *rec = trial;
        } else {
            self.discard_cache();
        }
        proof
    }

    pub(super) fn input(
        &mut self,
        g: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
        depth: usize,
    ) -> Option<BuiltProof<G>> {
        if depth == 0 || !budget.consume_work(1) {
            return None;
        }
        if let Term::And(a, b) = g {
            if let Some(pf) = self
                .known(g, rec)
                .or_else(|| self.paired_input(g, budget, rec))
            {
                return Some(pf);
            }
            let left = self.input(a, budget, rec, depth - 1)?;
            let right = self.input(b, budget, rec, depth - 1)?;
            return rec.prove_and_intro(left, right).ok();
        }
        if let Term::Or(a, b) = g {
            if let Some(pf) = self.guard(a, budget, rec, 1) {
                return rec
                    .prove_or_left_in(self.ctx, pf, self.ctx.scoped_term(b).ok()?)
                    .ok();
            }
            let pf = self.guard(b, budget, rec, 1)?;
            return rec
                .prove_or_right_in(self.ctx, self.ctx.scoped_term(a).ok()?, pf)
                .ok();
        }
        self.known(g, rec)
            .or_else(|| self.by_equivalence(g, budget, rec, depth - 1))
            .or_else(|| self.apply_at(g, budget, rec, false, depth - 1))
            .or_else(|| inclusion::local(self, g, budget, rec))
    }

    /// A single visible type declaration can establish several properties
    /// of the same value. Keep the output intact when matching the rule,
    /// so all hidden parameters come from one and the same declaration.
    fn paired_input(
        &mut self,
        goal: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        for (i, p) in rec.premises().iter().enumerate().take(MAX_RULES) {
            let rule = p.fact.term();
            let (n, steps, output) = conclusion(rule);
            if n == 0 || n > MAX_DEPTH || steps != n + 1 || !matches!(output, Term::And(..)) {
                continue;
            }
            if !budget.consume_work(1) {
                return None;
            }
            let mut slots = vec![None; n];
            if !match_pattern(output, goal, n, 0, &mut slots) {
                continue;
            }
            if slots.iter().any(Option::is_none) {
                self.bind_from_atoms(rule, &mut slots, budget)?;
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            let mut trial = rec.clone();
            let source = trial.use_premise_in(self.ctx, i).ok()?;
            if let Some(pf) = backchain::apply_with(
                self.ctx,
                source,
                steps,
                args.into_iter(),
                &mut trial,
                |g, r| self.known(g, r),
            ) {
                *rec = trial;
                return Some(pf);
            }
            self.discard_cache();
        }
        None
    }
}

pub(super) fn relevant<G: Clone + Ord>(problem: &SolverProblem<'_, G>) -> bool {
    let goal = problem.goal.term();
    if contract::relevant(problem) || inclusion::relevant(problem) {
        return true;
    }
    if matches!(goal, Term::Exists(..)) {
        return witnesses::relevant(problem) || pointwise::relevant(problem);
    }
    if matches!(goal, Term::And(..)) {
        return joint::relevant(problem) || obtain::relevant(problem);
    }
    let (head, args) = goal.application_spine();
    let relation = matches!(goal, Term::App(..))
        && args.len() == 2
        && args.iter().all(|x| matches!(x, Term::App(..)))
        && problem.premises.iter().any(|p| {
            let (_, _, t) = conclusion(p.fact.term());
            matches!(t, Term::App(..)) && t.application_spine().0 == head
        });
    let equality = matches!(goal, Term::Eq(CoreType::Set, ..))
        && problem.ctx.hypotheses().iter().any(|h| {
            matches!(h.term(),Term::Eq(CoreType::Set,l,r)
            if matches!(l.as_ref(),Term::Bound(_))&&matches!(r.as_ref(),Term::App(..)))
        });
    (equality || relation) && problem.premises.iter().any(|p|{
        let (n,steps,t)=conclusion(p.fact.term());
        n>0 && steps>n && matches!(t,Term::Eq(CoreType::Set,a,b) if matches!((a.as_ref(),b.as_ref()),(Term::App(..),Term::App(..))))
    })
}

pub(super) fn derive<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let ctx = problem.ctx;
    if inclusion::relevant(problem) {
        let mut trial = rec.clone();
        if let Some(pf) = inclusion::derive(problem, budget, &mut trial) {
            *rec = trial;
            return Some(pf);
        }
    }
    if obtain::relevant(problem) {
        if let Some(pf) = obtain::derive(problem, budget, rec) {
            return Some(pf);
        }
    }
    if contract::relevant(problem) {
        let mut trial = rec.clone();
        if let Some(pf) = contract::named::prove_named(ctx, problem.goal.term(), budget, &mut trial)
        {
            *rec = trial;
            return Some(pf);
        }
        let mut trial = rec.clone();
        if let Some(pf) = contract::prove(ctx, problem.goal.term(), budget, &mut trial, MAX_DEPTH) {
            *rec = trial;
            return Some(pf);
        }
    }
    let mut local = Local::new(ctx, budget)?;
    if matches!(problem.goal.term(), Term::Exists(..)) {
        if witnesses::relevant(problem) {
            let mut trial = rec.clone();
            if let Some(pf) = witnesses::derive(&mut local, problem.goal.term(), budget, &mut trial)
            {
                *rec = trial;
                return Some(pf);
            }
            local.discard_cache();
        }
        return pointwise::derive(&mut local, problem, budget, rec);
    }
    if matches!(problem.goal.term(), Term::And(..)) {
        return joint::prove(&mut local, problem.goal.term(), budget, rec);
    }
    if let Term::Eq(CoreType::Set, l, r) = problem.goal.term() {
        return local.equal(l, r, budget, rec, MAX_DEPTH);
    }
    relation(&mut local, problem.goal.term(), budget, rec)
}

/// One guarded rewrite of a relation argument can expose a usable rule.
/// The same operation applies to conditions under existential binders.
pub(super) fn relation<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let ctx = local.ctx;
    let (head, args) = goal.application_spine();
    let [a, b] = args.as_slice() else { return None };
    let mut trial = rec.clone();
    if let Some(pf) = local.apply(goal, budget, &mut trial, false) {
        *rec = trial;
        return Some(pf);
    }
    local.discard_cache();
    for (index, term) in [(1, *b), (0, *a)] {
        for (i, p) in rec.premises().iter().enumerate().take(MAX_RULES) {
            let (n, steps, t) = conclusion(p.fact.term());
            let Term::Eq(CoreType::Set, l, r) = t else {
                continue;
            };
            if n > MAX_DEPTH || steps > MAX_DEPTH * 2 {
                continue;
            }
            for (from, to, flip) in [(l, r, false), (r, l, true)] {
                if !matches!(from.as_ref(), Term::App(..)) {
                    continue;
                }
                if !budget.consume_work(1) {
                    return None;
                }
                let mut slots = vec![None; n];
                if !match_pattern(from, term, n, 0, &mut slots) {
                    continue;
                }
                let Some(values) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                    continue;
                };
                let other = instantiate_many(to, &values);
                let (x, y) = if index == 0 {
                    (&other, *b)
                } else {
                    (*a, &other)
                };
                let next = Term::app(Term::app(head.clone(), x.clone()), y.clone());
                let mut trial = rec.clone();
                let Some(known) = local.apply(&next, budget, &mut trial, false) else {
                    local.discard_cache();
                    continue;
                };
                let source = trial.use_premise_in(ctx, i).ok()?;
                let Some(mut step) = backchain::apply(
                    ctx,
                    source,
                    steps,
                    values.into_iter(),
                    budget,
                    &mut trial,
                    MAX_DEPTH,
                ) else {
                    local.discard_cache();
                    continue;
                };
                if !flip {
                    step = trial.prove_symm_in(ctx, step).ok()?;
                }
                let fixed = if index == 0 { *b } else { *a };
                let refl = trial.prove_refl(&ctx.scoped_term(fixed).ok()?).ok()?;
                let (left, right) = if index == 0 {
                    (step, refl)
                } else {
                    (refl, step)
                };
                let relation = trial.prove_refl(&ctx.scoped_term(head).ok()?).ok()?;
                let first = trial.prove_cong_app(relation, left).ok()?;
                let both = trial.prove_cong_app(first, right).ok()?;
                let proof = trial.prove_eq_mp(both, known).ok()?;
                *rec = trial;
                return Some(proof);
            }
        }
    }
    None
}
