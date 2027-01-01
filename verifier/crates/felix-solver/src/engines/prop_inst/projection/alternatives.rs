//! A finite classification may describe compound values. Decompose each
//! case using a proved injectivity law, and derive one of the requested
//! alternatives by congruence. All branches must prove the same goal.
use super::*;
use CoreType::{Prop, Set};
use Term::{And, App, Bound, Eq, Imp, Or};

pub(super) fn relevant<G>(problem: &SolverProblem<'_, G>) -> bool {
    match problem.goal.term() {
        Or(..) => {}
        And(..)
            if problem.premises.len() <= MAX_RULES
                && backchain::quantified::conjuncts(problem.goal.term())
                    .is_some_and(|parts| parts.iter().all(|p| matches!(p, App(..)))) => {}
        _ => return false,
    }
    problem.premises.iter().any(|p| {
        matches!(conclusion(p.fact.term()).2, Eq(Prop, _, right) if matches!(right.as_ref(), Or(..)))
    })
}

pub(super) fn derive<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let mut local = Local::new(p.ctx, budget)?;
    for (i, rule) in p.premises.iter().enumerate() {
        let (n, steps, out) = conclusion(rule.fact.term());
        let Eq(Prop, left, right) = out else {
            continue;
        };
        if !matches!(right.as_ref(), Or(..)) || n > MAX_DEPTH || steps > MAX_DEPTH * 2 {
            continue;
        }
        for (j, h) in p.ctx.hypotheses().iter().enumerate() {
            if !budget.consume_work(1) {
                return None;
            }
            let mut slots = vec![None; n];
            if !match_pattern(left, h.term(), n, 0, &mut slots) {
                continue;
            }
            local.bind_from_equalities(rule.fact.term(), &mut slots, budget)?;
            if slots.iter().any(Option::is_none) {
                complete_definitions(rule.fact.term(), &mut slots, budget)?;
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            let mut trial = rec.clone();
            let src = trial.use_premise_in(p.ctx, i).ok()?;
            let Some(eq) =
                backchain::apply_with(p.ctx, src, steps, args.into_iter(), &mut trial, |g, r| {
                    local.guard(g, budget, r, 4)
                })
            else {
                local.discard_cache();
                continue;
            };
            let input = trial.use_hypothesis_in(p.ctx, j).ok()?;
            let cases = trial.prove_eq_mp(eq, input).ok()?;
            if let Some(pf) =
                prove_cases(p.ctx, p.goal.term(), cases, budget, &mut trial, MAX_DEPTH)
            {
                *rec = trial;
                return Some(pf);
            }
            local.discard_cache();
        }
    }
    None
}

/// Missing names in a case theorem may be defined in terms of arguments
/// fixed by its left side. Require a fully determined term and re-prove
/// each equality when the rule is actually instantiated.
fn complete_definitions<G: Clone + Ord>(
    rule: &Term<G>,
    slots: &mut [Option<Term<G>>],
    budget: &mut BudgetTracker,
) -> Option<()> {
    fn fill<G: Clone + Ord>(
        t: &Term<G>,
        slots: &[Option<Term<G>>],
        budget: &mut BudgetTracker,
        depth: usize,
    ) -> Option<Term<G>> {
        if depth == 0 || !budget.consume_work(1) {
            return None;
        }
        match t {
            Bound(i) => slots[slots.len().checked_sub(i + 1)?].clone(),
            App(a, b) => Some(Term::app(
                fill(a, slots, budget, depth - 1)?,
                fill(b, slots, budget, depth - 1)?,
            )),
            Term::Intrinsic(..) | Term::Global(..) => Some(t.clone()),
            _ => None,
        }
    }
    let (_, mut out) = strip_foralls(rule);
    while let Imp(g, b) = out {
        out = b;
        let Eq(Set, l, r) = g.as_ref() else {
            continue;
        };
        let Bound(i) = l.as_ref() else {
            continue;
        };
        let index = slots.len().checked_sub(i + 1)?;
        if slots[index].is_some() {
            continue;
        }
        if let Some(value) = fill(r, slots, budget, MAX_DEPTH) {
            if prop_term_size_bounded(&value, 1024) < 1024 {
                slots[index] = Some(value);
            }
        }
    }
    Some(())
}

fn prove_cases<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    cases: BuiltProof<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !budget.consume_work(1) {
        return None;
    }
    if let Or(a, b) = cases.statement().term() {
        let mut branch = |g: &Term<G>| {
            let hyp = ctx.scoped_term(g).ok()?;
            let inner = ctx.extend_hypothesis(hyp.clone());
            let pf = rec.use_hypothesis_in(&inner, 0).ok()?;
            let result = prove_cases(&inner, goal, pf, budget, rec, depth - 1)?;
            rec.prove_imp_intro(hyp, result).ok()
        };
        let left = branch(a)?;
        let right = branch(b)?;
        return rec.prove_or_elim_in(ctx, cases, left, right).ok();
    }
    let components = facts::unpack::decompose(ctx, cases, budget, rec)?;
    let g = components.statement().clone();
    let child = ctx.extend_hypothesis(g.clone());
    let mut db = Local::new(&child, budget)?;
    let solution = choose(&mut db, goal, budget, rec, MAX_DEPTH)?;
    let branch = rec.prove_imp_intro(g, solution).ok()?;
    rec.prove_imp_elim(branch, components).ok()
}

fn choose<G: Clone + Ord>(
    db: &mut Local<'_, G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !budget.consume_work(1) {
        return None;
    }
    let ctx = db.ctx;
    if let And(a, b) = goal {
        let left = choose(db, a, budget, rec, depth - 1)?;
        let right = choose(db, b, budget, rec, depth - 1)?;
        return rec.prove_and_intro(left, right).ok();
    }
    if matches!(goal, App(..)) {
        return db
            .known(goal, rec)
            .or_else(|| db.closure_case(goal, budget, rec));
    }
    if let Or(a, b) = goal {
        if let Some(pf) = choose(db, a, budget, rec, depth - 1) {
            return rec.prove_or_left_in(ctx, pf, ctx.scoped_term(b).ok()?).ok();
        }
        let pf = choose(db, b, budget, rec, depth - 1)?;
        return rec
            .prove_or_right_in(ctx, ctx.scoped_term(a).ok()?, pf)
            .ok();
    }
    let Eq(Set, a, b) = goal else {
        return None;
    };
    db.by_components(a, b, budget, rec, MAX_DEPTH)
}

impl<G: Clone + Ord> Local<'_, G> {
    /// Each component of a classified tuple can be an application of
    /// a constructor. Use a local closure law with its actual inputs.
    fn closure_case(
        &mut self,
        goal: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        for (i, h) in self.ctx.hypotheses().iter().enumerate() {
            let (n, steps, out) = conclusion(h.term());
            if n == 0
                || n > MAX_DEPTH
                || steps > MAX_DEPTH * 2
                || !matches!(out, App(..))
                || out.application_spine().0 != goal.application_spine().0
            {
                continue;
            }
            let mut slots = vec![None; n];
            if !self.match_output(out, goal, &mut slots, budget, MAX_DEPTH) {
                continue;
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            let mut trial = rec.clone();
            let rule = trial.use_hypothesis_in(self.ctx, i).ok()?;
            let run = || {
                let proof = backchain::apply_with(
                    self.ctx,
                    rule,
                    steps,
                    args.into_iter(),
                    &mut trial,
                    |g, r| self.guard(g, budget, r, 4),
                )?;
                let change = self.by_components(
                    proof.statement().term(),
                    goal,
                    budget,
                    &mut trial,
                    MAX_DEPTH,
                )?;
                trial.prove_eq_mp(change, proof).ok()
            };
            if let Some(pf) = run() {
                *rec = trial;
                return Some(pf);
            }
            self.discard_cache();
        }
        None
    }
}
