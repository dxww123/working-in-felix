//! Specialize guarded equations at ground applications. An equation can
//! expose a lambda that determines a higher-order argument to the next rule.
//! No guessing of lambda bodies or instantiation of the goal's free variables.
use super::*;
use crate::engines::prop_inst::{backchain, match_pattern, projection};
use CanonicalTerm as T;

mod contracts;
mod observation;
mod transport;

struct Law<'a, G> {
    index: usize,
    arity: usize,
    steps: usize,
    output: &'a T<G>,
}

impl<'a, G> Law<'a, G> {
    fn parse(index: usize, mut t: &'a T<G>) -> Option<Self> {
        let mut arity = 0;
        let mut steps = 0;
        while let T::Forall(_, b) | T::Imp(_, b) = t {
            if steps == 32 {
                return None;
            }
            arity += usize::from(matches!(t, T::Forall(..)));
            steps += 1;
            t = b;
        }
        Some(Self {
            index,
            arity,
            steps,
            output: t,
        })
    }
}

impl<G: Clone + Ord> Law<'_, G> {
    fn instantiate(
        &self,
        ctx: &ProofContext<G>,
        from: &T<G>,
        to: &T<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let mut slots = vec![None; self.arity];
        if !match_pattern(from, to, self.arity, 0, &mut slots) {
            return None;
        }
        let args = slots.into_iter().collect::<Option<Vec<_>>>()?;
        let mut trial = rec.clone();
        let source = trial.use_premise_in(ctx, self.index).ok()?;
        let pf = backchain::apply_with(
            ctx,
            source,
            self.steps,
            args.into_iter(),
            &mut trial,
            |a, rec| {
                let normalized = beta_norm_checked(a, budget)?;
                let pf = contracts::guard(ctx, &normalized, budget, rec)
                    .or_else(|| projection::known_instance(ctx, &normalized, budget, rec))
                    .or_else(|| backchain::prove(ctx, &normalized, budget, rec, MAX_STRIP_DEPTH))?;
                rec.prove_convert_in(ctx, pf, &ctx.scoped_term(a).ok()?)
                    .ok()
            },
        )?;
        let norm = beta_norm_checked(pf.statement().term(), budget)?;
        let pf = trial
            .prove_convert_in(ctx, pf, &ctx.scoped_term(&norm).ok()?)
            .ok()?;
        *rec = trial;
        Some(pf)
    }
}

struct Chain<'a, G> {
    laws: Vec<Law<'a, G>>,
    budget: &'a mut BudgetTracker,
}

pub(super) fn try_prove<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    if matches!(problem.goal.term().application_spine().0, T::Bound(_)) {
        return None;
    }
    let relevant = |t: &T<G>| matches!(t, T::Eq(CoreType::Set, _, r) if term_has_ho_syntactic(r));
    if !problem
        .premises
        .iter()
        .any(|p| term_has_ho_syntactic(p.fact.term()))
    {
        return None;
    }
    let laws: Vec<_> = problem
        .premises
        .iter()
        .enumerate()
        .filter_map(|(i, p)| Law::parse(i, p.fact.term()))
        .collect();
    if !laws.iter().any(|l| relevant(l.output))
        && !problem.ctx.hypotheses().iter().any(|h| relevant(h.term()))
        && !matches!(problem.goal.term(),T::Eq(CoreType::Set,l,_) if term_has_ho_syntactic(l))
    {
        return None;
    }
    let mut chain = Chain { laws, budget };
    if let Some(proof) = chain.observation(problem.ctx, problem.goal.term(), rec) {
        return Some(proof);
    }
    if let Some(proof) = chain.transport(problem.ctx, problem.goal.term(), rec) {
        return Some(proof);
    }
    let mut trial = rec.clone();
    let normalized = beta_norm_checked(problem.goal.term(), chain.budget)?;
    let pf = chain.solve(problem.ctx, &normalized, &mut trial, MAX_STRIP_DEPTH)?;
    let pf = trial.prove_convert_in(problem.ctx, pf, problem.goal).ok()?;
    *rec = trial;
    Some(pf)
}

impl<G: Clone + Ord> Chain<'_, G> {
    fn solve(
        &mut self,
        ctx: &ProofContext<G>,
        goal: &T<G>,
        rec: &mut ProofReconstructor<'_, G>,
        depth: usize,
    ) -> Option<BuiltProof<G>> {
        if depth == 0 || !self.budget.consume_work(1) {
            return None;
        }
        match goal {
            T::Forall(ty, body) => {
                let inner = ctx.extend_binder(ty.clone());
                let pf = self.solve(&inner, body, rec, depth - 1)?;
                rec.prove_forall_intro_in(ctx, ty.clone(), pf).ok()
            }
            T::Imp(a, b) => {
                let a = ctx.scoped_term(a).ok()?;
                let inner = ctx.extend_hypothesis(a.clone());
                let pf = self.solve(&inner, b, rec, depth - 1)?;
                rec.prove_imp_intro(a, pf).ok()
            }
            T::Eq(CoreType::Set, a, b) if a == b => rec.prove_refl(&ctx.scoped_term(a).ok()?).ok(),
            T::App(..) | T::Eq(CoreType::Set, ..) => self.rewrite(ctx, goal, rec, depth),
            _ => None,
        }
    }

    fn rewrite(
        &mut self,
        ctx: &ProofContext<G>,
        goal: &T<G>,
        rec: &mut ProofReconstructor<'_, G>,
        depth: usize,
    ) -> Option<BuiltProof<G>> {
        if let T::App(..) = goal {
            for law in &self.laws {
                if !matches!(law.output, T::App(..)) {
                    continue;
                }
                if !self.budget.consume_work(1) {
                    return None;
                }
                if let Some(pf) = law.instantiate(ctx, law.output, goal, self.budget, rec) {
                    if pf.statement().term() == goal {
                        return Some(pf);
                    }
                }
            }
        }
        let mut terms = Vec::new();
        collect(goal, &mut terms, self.budget)?;
        for t in &terms {
            for law in &self.laws {
                let T::Eq(CoreType::Set, l, _) = law.output else {
                    continue;
                };
                if !matches!(l.as_ref(), T::App(..))
                    || l.application_spine().0 != t.application_spine().0
                {
                    continue;
                }
                if !self.budget.consume_work(1) {
                    return None;
                }
                let Some(eq) = law.instantiate(ctx, l, t, self.budget, rec) else {
                    continue;
                };
                return self.step(ctx, goal, eq, rec, depth);
            }
        }
        if matches!(goal, T::Eq(CoreType::Set, ..)) {
            if let Some(proof) = contracts::projected(ctx, goal, self.budget, rec) {
                return Some(proof);
            }
        }
        // A local name may stand for a higher-order definition or for an
        // application that feeds an equational rule. Follow actual occurrences.
        for (ix, h) in ctx.hypotheses().iter().enumerate() {
            let T::Eq(CoreType::Set, l, r) = h.term() else {
                continue;
            };
            if !matches!(l.as_ref(), T::Bound(_) | T::Global(_)) || !contains_term(goal, l, 0) {
                continue;
            }
            // An alias can also align two already exposed terms. Only
            // expand it if its value occurs on the opposite side.
            let aligns = matches!(goal,T::Eq(CoreType::Set,a,b)
                if (contains_term(a,l,0) && contains_term(b,r,0))
                || (contains_term(b,l,0) && contains_term(a,r,0)));
            if !aligns && !term_has_ho_syntactic(r) && !self.laws.iter().any(|law| {
                matches!(law.output,T::Eq(_, pattern, _) if contains_term(pattern,r.application_spine().0,0))
            }) { continue; }
            let eq = rec.use_hypothesis_in(ctx, ix).ok()?;
            return self.step(ctx, goal, eq, rec, depth);
        }
        None
    }

    fn step(
        &mut self,
        ctx: &ProofContext<G>,
        goal: &T<G>,
        eq: BuiltProof<G>,
        rec: &mut ProofReconstructor<'_, G>,
        depth: usize,
    ) -> Option<BuiltProof<G>> {
        let T::Eq(_, left, right) = eq.statement().term() else {
            return None;
        };
        let (next, changed) = replace_subterm(goal, left, right, 0);
        if !changed || &next == goal || term_size_bounded(&next, 1024) > 1024 {
            return None;
        }
        let predicate = build_leibniz_pred(goal, left)?;
        let proof = self.solve(ctx, &next, rec, depth - 1)?;
        let reverse = rec.prove_symm_in(ctx, eq).ok()?;
        rec.prove_subst_eq_in(ctx, proof, reverse, &predicate, goal)
            .ok()
    }
}

fn collect<'a, G>(t: &'a T<G>, out: &mut Vec<&'a T<G>>, budget: &mut BudgetTracker) -> Option<()> {
    let mut seen = std::collections::HashSet::new();
    let mut todo = vec![(t, false)];
    while let Some((cur, done)) = todo.pop() {
        if done {
            out.push(cur);
            continue;
        }
        if !seen.insert(std::ptr::from_ref(cur)) {
            continue;
        }
        if !budget.consume_work(1) {
            return None;
        }
        if let T::App(a, b) | T::Eq(_, a, b) = cur {
            if matches!(cur, T::App(..)) {
                todo.push((cur, true));
            }
            todo.extend([(b.as_ref(), false), (a.as_ref(), false)]);
        }
    }
    Some(())
}
