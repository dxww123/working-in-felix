//! Prove a pointwise contract from the projections of local quantified
//! assumptions. Specialize at the variables already introduced for the
//! goal. Local equations can align arguments and guards, but every use
//! requires an ordinary congruence and an explicit derivation.
use super::*;
use crate::engines::patterns::extract_conj;
use CanonicalTerm as Term;
mod alternatives;
mod compare;
mod criteria;
mod facts;
mod finite;
mod graph_ext;
mod guarded;
mod guarded_chain;
mod inline;
mod inverse_graph;
mod join;
pub(super) mod lifting;
mod map_laws;
pub(super) mod mapped_product;
mod monotone;
mod nested;
mod operands;
mod ordered;
mod outputs;
mod pack;
mod predicate_cases;
mod projected_graph;
mod projected_map;
mod reorder;
mod specialize;
#[cfg(test)]
mod tests;
mod transport;
mod tuple;
mod witness;
mod witness_fields;
use facts::Local;

const MAX_DEPTH: usize = 16;
const MAX_RULES: usize = 24;

/// Keep premise slots and source order intact. Limit matching rules, not
/// unrelated premises. Beyond the original short prefix, charge for each
/// inspected premise and reserve most of the slice for proof construction.
struct RuleScan<'a, G> {
    premises: &'a [SolverPremise<'a, G>],
    next: usize,
    matches: usize,
}

impl<'a, G: Clone + Ord> RuleScan<'a, G> {
    fn new(premises: &'a [SolverPremise<'a, G>], budget: &BudgetTracker) -> Self {
        let limit = MAX_RULES + budget.remaining_work() / 4;
        Self {
            premises: &premises[..premises.len().min(limit)],
            next: 0,
            matches: 0,
        }
    }

    fn find<R>(
        &mut self,
        budget: &mut BudgetTracker,
        mut select: impl FnMut(usize, &'a Term<G>) -> Option<R>,
    ) -> Option<R> {
        if self.matches == MAX_RULES {
            return None;
        }
        while let Some(p) = self.premises.get(self.next) {
            let i = self.next;
            if i >= MAX_RULES && !budget.consume_work(1) {
                return None;
            }
            self.next += 1;
            if let Some(rule) = select(i, p.fact.term()) {
                self.matches += 1;
                return Some(rule);
            }
        }
        None
    }
}

pub(super) fn via_witness_alias<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    work: &mut usize,
) -> Option<BuiltProof<G>> {
    let Term::Exists(CoreType::Set, body) = problem.goal.term() else {
        return None;
    };
    if !matches!(body.as_ref(), Term::And(..)) || !facts::witness_alias::relevant(problem) {
        return None;
    }
    attempt(budget, rec, work, |b, r| {
        facts::witness_alias::derive(problem, body, b, r)
    })
}

pub(super) fn try_prove<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    work: &mut usize,
) -> Option<BuiltProof<G>> {
    if let Some(pf) = facts::shared::try_prove(problem, budget, rec, work) {
        return Some(pf);
    }
    if let Some(pf) = facts::comprehension::try_prove(problem, budget, rec, work) {
        return Some(pf);
    }
    if facts::image_iff::relevant(problem) {
        if let Some(pf) = attempt(budget, rec, work, |b, r| {
            facts::image_iff::derive(problem, b, r)
        }) {
            return Some(pf);
        }
    }
    if let Some(id) = facts::range::cover::source(problem) {
        if let Some(pf) = attempt(budget, rec, work, |b, r| {
            facts::range::cover::derive(problem, id, b, r)
        }) {
            return Some(pf);
        }
    }
    if facts::range::exclude_image::relevant(problem) {
        if let Some(pf) = attempt(budget, rec, work, |b, r| {
            facts::range::exclude_image::derive(problem.ctx, problem.goal.term(), b, r)
        }) {
            return Some(pf);
        }
    }
    if facts::range::restrict::relevant(problem) {
        if let Some(pf) = attempt(budget, rec, work, |b, r| {
            facts::range::restrict::derive(problem, b, r)
        }) {
            return Some(pf);
        }
    }
    if facts::structures::relevant(problem) {
        if let Some(pf) = attempt(budget, rec, work, |b, r| {
            facts::structures::derive(problem, b, r)
        }) {
            return Some(pf);
        }
    }
    if specialize::relevant(problem) {
        if let Some(pf) = attempt(budget, rec, work, |b, r| specialize::derive(problem, b, r)) {
            return Some(pf);
        }
    }
    if transport::relevant(problem) {
        if let Some(pf) = attempt(budget, rec, work, |b, r| transport::derive(problem, b, r)) {
            return Some(pf);
        }
    }
    if let Some(pf) = facts::packages::try_prove(problem, budget, rec, work) {
        return Some(pf);
    }
    if facts::correlate::relevant(problem) {
        if let Some(pf) = attempt(budget, rec, work, |b, r| {
            facts::correlate::derive(problem, b, r)
        }) {
            return Some(pf);
        }
    }
    if facts::coordinate_chain::relevant(problem) {
        if let Some(pf) = attempt(budget, rec, work, |b, r| {
            facts::coordinate_chain::derive(problem, b, r)
        }) {
            return Some(pf);
        }
    }
    if facts::composition::relevant(problem) {
        if let Some(proof) = attempt(budget, rec, work, |b, r| {
            facts::composition::derive(problem, b, r)
        }) {
            return Some(proof);
        }
    }
    if let Some(proof) = guarded_chain::try_prove(problem, budget, rec, work) {
        return Some(proof);
    }
    if let Some(def) = facts::range::closure::definition(problem) {
        if let Some(proof) = attempt(budget, rec, work, |b, r| {
            facts::range::closure::derive(problem.ctx, problem.goal.term(), def, 0, b, r)
        }) {
            return Some(proof);
        }
    }
    if matches!(problem.goal.term(), Term::Forall(..) | Term::Imp(..)) {
        if let Some(proof) = operands::translation(problem, budget, rec, work) {
            return Some(proof);
        }
    }
    if graph_ext::relevant(problem) {
        if let Some(pf) = attempt(budget, rec, work, |b, r| graph_ext::derive(problem, b, r)) {
            return Some(pf);
        }
    }
    if inverse_graph::relevant(problem) {
        if let Some(pf) = attempt(budget, rec, work, |b, r| {
            inverse_graph::derive(problem, b, r)
        }) {
            return Some(pf);
        }
    }
    if let Some(slot) = facts::choice::relevant(problem) {
        if let Some(pf) = attempt(budget, rec, work, |b, r| {
            facts::choice::derive(problem, slot, b, r)
        }) {
            return Some(pf);
        }
    }
    if let Some(pf) = facts::graph_forms::try_prove(problem, budget, rec, work) {
        return Some(pf);
    }
    if facts::excluded::relevant(problem) {
        if let Some(pf) = attempt(budget, rec, work, |b, r| {
            facts::excluded::derive(problem, b, r)
        }) {
            return Some(pf);
        }
    }
    if map_laws::relevant(problem) {
        if let Some(pf) = attempt(budget, rec, work, |b, r| {
            map_laws::derive(problem.ctx, problem.goal.term(), b, r)
        }) {
            return Some(pf);
        }
    }
    if facts::witness_map::relevant(problem) {
        if let Some(pf) = attempt(budget, rec, work, |b, r| {
            facts::witness_map::derive(problem, b, r)
        }) {
            return Some(pf);
        }
    }
    if facts::evaluation::relevant(problem) {
        if let Some(pf) = attempt(budget, rec, work, |b, r| {
            facts::evaluation::derive(problem, b, r)
        }) {
            return Some(pf);
        }
    }
    if facts::evaluation::pointwise::relevant(problem) {
        if let Some(pf) = attempt(budget, rec, work, |b, r| {
            facts::evaluation::pointwise::derive(problem, b, r)
        }) {
            return Some(pf);
        }
    }
    if matches!(problem.goal.term(), Term::App(..))
        && problem
            .premises
            .iter()
            .any(|p| outputs::relevant(p.fact.term()))
    {
        if let Some(pf) = attempt(budget, rec, work, |budget, rec| {
            outputs::derive(problem, budget, rec)
        }) {
            return Some(pf);
        }
    }
    if matches!(problem.goal.term(), Term::App(..)) && problem.premises.len() >= 2 {
        if let Some(pf) = attempt(budget, rec, work, |budget, rec| {
            join::derive(problem, budget, rec)
        }) {
            return Some(pf);
        }
    }
    if nested::relevant(problem) {
        if let Some(pf) = attempt(budget, rec, work, |b, r| nested::derive(problem, b, r)) {
            return Some(pf);
        }
    }
    if alternatives::relevant(problem) {
        let proof = attempt(budget, rec, work, |b, r| {
            alternatives::derive(problem, b, r)
        });
        if proof.is_some() || matches!(problem.goal.term(), Term::Or(..)) {
            return proof;
        }
    }
    if criteria::relevant(problem) {
        if let Some(proof) = attempt(budget, rec, work, |budget, rec| {
            Local::new(problem.ctx, budget)?.compare_outputs(
                problem.goal.term(),
                budget,
                rec,
                MAX_DEPTH,
            )
        }) {
            return Some(proof);
        }
    }
    if matches!(problem.goal.term(), Term::And(..) | Term::App(..)) {
        if !problem.ctx.hypotheses().iter().any(|h| {
            matches!(h.term(), Term::Forall(_, body) if matches!(body.as_ref(), Term::Eq(CoreType::Prop, ..)))
        }) {
            return None;
        }
        return attempt(budget, rec, work, |budget, rec| {
            Local::new(problem.ctx, budget)?.embedded(problem.goal.term(), budget, rec)
        });
    }
    if let Term::Exists(CoreType::Set, body) = problem.goal.term() {
        if matches!(body.as_ref(), Term::Exists(CoreType::Set, ..)) {
            return attempt(budget, rec, work, |budget, rec| {
                tuple::derive(problem, budget, rec)
            });
        }
        if !matches!(body.as_ref(), Term::And(..)) {
            return None;
        }
        if witness_fields::relevant(problem) {
            if let Some(pf) = attempt(budget, rec, work, |b, r| {
                witness_fields::derive(problem, body, b, r)
            }) {
                return Some(pf);
            }
        }
        if let Some(pf) = attempt(budget, rec, work, |budget, rec| {
            witness::derive(problem, body, budget, rec)
        }) {
            return Some(pf);
        }
        return attempt(budget, rec, work, |budget, rec| {
            let mut local = Local::new(problem.ctx, budget)?;
            for (i, p) in problem.premises.iter().enumerate() {
                if !matches!(conclusion(p.fact.term()).2, Term::Exists(..)) {
                    continue;
                }
                let mut trial = rec.clone();
                let rule = trial.use_premise_in(problem.ctx, i).ok()?;
                if let Some(pf) =
                    local.use_rule(rule, problem.goal.term(), budget, &mut trial, MAX_DEPTH)
                {
                    *rec = trial;
                    return Some(pf);
                }
                local.discard_cache();
            }
            local.embedded(problem.goal.term(), budget, rec)
        });
    }
    if finite::relevant(problem.ctx, problem.goal.term()) {
        if let Some(pf) = attempt(budget, rec, work, |budget, rec| {
            finite::solve(problem.ctx, problem.goal.term(), budget, rec)
        }) {
            return Some(pf);
        }
    }
    if !matches!(problem.goal.term(), Term::Forall(..))
        || !problem
            .ctx
            .hypotheses()
            .iter()
            .any(|h| matches!(h.term(), Term::Forall(..)))
        || !problem.premises.iter().any(|p| {
            matches!(
                conclusion(p.fact.term()).2,
                Term::Eq(CoreType::Set, ..) | Term::App(..) | Term::And(..)
            )
        })
    {
        return None;
    }
    attempt(budget, rec, work, |budget, rec| {
        build(problem.ctx, problem.goal.term(), budget, rec, MAX_DEPTH * 2)
    })
}

fn attempt<'a, G: Clone + Ord>(
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'a, G>,
    work: &mut usize,
    action: impl FnOnce(&mut BudgetTracker, &mut ProofReconstructor<'a, G>) -> Option<BuiltProof<G>>,
) -> Option<BuiltProof<G>> {
    let mut slice = budget.with_work_cap((budget.remaining_work() / 2).min(1024));
    let before = slice.remaining_work();
    let mut trial = rec.clone();
    let proof = action(&mut slice, &mut trial);
    let spent = budget.settle(before, &slice);
    *work += spent;
    if proof.is_some() {
        *rec = trial;
    }
    proof
}

fn conclusion<G>(mut t: &Term<G>) -> (usize, usize, &Term<G>) {
    let mut n = 0;
    let mut steps = 0;
    while let Term::Forall(_, b) | Term::Imp(_, b) = t {
        n += usize::from(matches!(t, Term::Forall(..)));
        steps += 1;
        t = b;
    }
    (n, steps, t)
}

fn build<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !budget.consume_work(1) {
        return None;
    }
    match goal {
        Term::Forall(ty, body) => {
            let child = ctx.extend_binder(ty.clone());
            let proof = build(&child, body, budget, rec, depth - 1)?;
            rec.prove_forall_intro_in(ctx, ty.clone(), proof).ok()
        }
        Term::Imp(a, b) => {
            let hyp = ctx.scoped_term(a).ok()?;
            let child = ctx.extend_hypothesis(hyp.clone());
            let proof = build(&child, b, budget, rec, depth - 1)?;
            rec.prove_imp_intro(hyp, proof).ok()
        }
        Term::And(a, b) => {
            if let Some(proof) = facts::bundle::prove(ctx, goal, budget, rec) {
                return Some(proof);
            }
            let left = build(ctx, a, budget, rec, depth - 1)?;
            let right = build(ctx, b, budget, rec, depth - 1)?;
            rec.prove_and_intro(left, right).ok()
        }
        _ => {
            let mut local = Local::new(ctx, budget)?;
            if matches!(goal,Term::Eq(CoreType::Set, ..)) && ctx.hypotheses().first().is_some_and(|h|matches!(h.term(),Term::App(..))) && rec.premises().iter().any(|p|matches!(conclusion(p.fact.term()).2,Term::Eq(CoreType::Prop,_,b) if matches!(b.as_ref(),Term::Forall(..)))) {
                local.contracts(goal,ctx.hypotheses().first()?.term(),budget,rec)?;
            }
            if let Some(proof) = local.guard(goal, budget, rec, 4) {
                return Some(proof);
            }
            match goal {
                Term::Eq(CoreType::Set, a, b) => local.equal(a, b, budget, rec, 2 * MAX_DEPTH),
                Term::App(..) => local
                    .apply(goal, budget, rec, false)
                    .or_else(|| local.through_inclusion(goal, budget, rec)),
                _ => None,
            }
        }
    }
}

impl<G: Clone + Ord> Local<'_, G> {
    fn equal(
        &mut self,
        a: &Term<G>,
        b: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
        depth: usize,
    ) -> Option<BuiltProof<G>> {
        if depth == 0 || !budget.consume_work(1) {
            return None;
        }
        if self.compatible(a, b, MAX_DEPTH) {
            return self.congruence(a, b, rec);
        }
        if let Some(proof) = self.compare_instances(a, b, budget, rec) {
            return Some(proof);
        }
        if let Some(proof) = self.paired_rewrite(a, b, budget, rec) {
            return Some(proof);
        }
        // Equal rigid constructors can be checked argument by argument.
        // Keep applications that are rewrite targets intact until their
        // top-level law has had a chance to fire.
        if let (Term::App(f, x), Term::App(g, y)) = (a, b) {
            let head = a.application_spine().0;
            if head == b.application_spine().0
                && RuleScan::new(rec.premises(), budget)
                    .find(budget, |_, rule| match conclusion(rule).2 {
                        Term::Eq(CoreType::Set, lhs, _) if lhs.application_spine().0 == head => {
                            Some(())
                        }
                        _ => None,
                    })
                    .is_none()
            {
                let fun = self.equal(f, g, budget, rec, depth - 1)?;
                let arg = self.equal(x, y, budget, rec, depth - 1)?;
                return rec.prove_cong_app(fun, arg).ok();
            }
        }
        for (x, y, rev) in [(a, b, false), (b, a, true)] {
            if let Some(step) = self.rewrite(x, budget, rec, depth) {
                let Term::Eq(_, _, middle) = step.statement().term() else {
                    return None;
                };
                if middle.as_ref() == x {
                    continue;
                }
                let tail = self.equal(middle, y, budget, rec, depth - 1)?;
                let proof = rec.prove_trans_in(self.ctx, step, tail).ok()?;
                return if rev {
                    rec.prove_symm_in(self.ctx, proof).ok()
                } else {
                    Some(proof)
                };
            }
        }
        None
    }

    /// Rewrite just one application per step. A rigid variable is unfolded
    /// only where a rule specifically requires a constructor at that position.
    fn rewrite(
        &mut self,
        t: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
        depth: usize,
    ) -> Option<BuiltProof<G>> {
        let Term::App(f, x) = t else { return None };
        if depth == 0 || !budget.consume_work(1) {
            return None;
        }
        if let Some(eq) = self.direct(t, rec) {
            return Some(eq);
        }
        if let Some(eq) = self.apply(t, budget, rec, true) {
            return Some(eq);
        }
        if let Some(fp) = self.rewrite(f, budget, rec, depth - 1) {
            let xp = rec.prove_refl(&self.ctx.scoped_term(x).ok()?).ok()?;
            return rec.prove_cong_app(fp, xp).ok();
        }
        let xp = self.rewrite(x, budget, rec, depth - 1)?;
        let fp = rec.prove_refl(&self.ctx.scoped_term(f).ok()?).ok()?;
        rec.prove_cong_app(fp, xp).ok()
    }

    fn apply(
        &mut self,
        t: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
        rewrite: bool,
    ) -> Option<BuiltProof<G>> {
        self.apply_at(t, budget, rec, rewrite, 4)
    }

    /// Prove a rewrite condition that is only one output of a contract.
    /// Matching an output is insufficient until we discharge all inputs.
    fn guard_from_output(
        &mut self,
        goal: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
        depth: usize,
    ) -> Option<BuiltProof<G>> {
        if depth == 0 || !matches!(goal, Term::App(..)) {
            return None;
        }
        let head = goal.application_spine().0;
        let mut scan = RuleScan::new(rec.premises(), budget);
        while let Some((i, n, steps, parts)) = scan.find(budget, |i, rule| {
            let (n, steps, tail) = conclusion(rule);
            if steps > MAX_DEPTH * 2 || n > MAX_DEPTH || !matches!(tail, Term::And(..)) {
                return None;
            }
            let mut parts = backchain::quantified::conjuncts(tail)?;
            parts
                .retain(|part| matches!(part, Term::App(..)) && part.application_spine().0 == head);
            (!parts.is_empty()).then_some((i, n, steps, parts))
        }) {
            for part in parts {
                if !budget.consume_work(1) {
                    return None;
                }
                let mut slots = vec![None; n];
                if !match_pattern(part, goal, n, 0, &mut slots) {
                    continue;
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
                    |g, r| self.guard(g, budget, r, depth - 1),
                ) {
                    let result = backchain::project(self.ctx, pf, goal, &mut trial)?;
                    *rec = trial;
                    return Some(result);
                }
                self.discard_cache();
            }
        }
        None
    }
    fn apply_at(
        &mut self,
        t: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
        rewrite: bool,
        depth: usize,
    ) -> Option<BuiltProof<G>> {
        let head = t.application_spine().0;
        let mut scan = RuleScan::new(rec.premises(), budget);
        while let Some((i, rule, n, steps, pattern)) = scan.find(budget, |i, rule| {
            let (n, steps, end) = conclusion(rule);
            let pattern = match (rewrite, end) {
                (true, Term::Eq(CoreType::Set, a, _)) => a.as_ref(),
                (false, Term::App(..)) => end,
                _ => return None,
            };
            if n > MAX_DEPTH || steps > 2 * MAX_DEPTH || !matches!(pattern, Term::App(..)) {
                return None;
            }
            let candidate = pattern.application_spine().0;
            if candidate != head
                && !self.compatible(candidate, head, 1)
                && !matches!(candidate, Term::Bound(_))
            {
                return None;
            }
            Some((i, rule, n, steps, pattern))
        }) {
            if !budget.consume_work(1) {
                return None;
            }
            let mut slots = vec![None; n];
            if !match_pattern(pattern, t, n, 0, &mut slots) {
                slots.fill(None);
                if !self.matches(pattern, t, &mut slots, MAX_DEPTH) {
                    continue;
                }
            }
            if slots.iter().any(Option::is_none) {
                self.bind_from_equalities(rule, &mut slots, budget)?;
                if slots.iter().any(Option::is_none)
                    && self.bind_from_atoms(rule, &mut slots, budget).is_none()
                {
                    continue;
                }
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            let instance = instantiate_many(pattern, &args);
            if !self.compatible(&instance, t, MAX_DEPTH) {
                continue;
            }
            let mut trial = rec.clone();
            let src = trial.use_premise_in(self.ctx, i).ok()?;
            let Some(mut proof) = backchain::apply_with(
                self.ctx,
                src,
                steps,
                args.into_iter(),
                &mut trial,
                |g, r| {
                    self.guard(g, budget, r, depth.min(MAX_DEPTH))
                        .or_else(|| self.guard_from_output(g, budget, r, depth))
                        .or_else(|| self.input(g, budget, r, depth))
                        .or_else(|| backchain::prove(self.ctx, g, budget, r, MAX_DEPTH))
                },
            ) else {
                self.discard_cache();
                continue;
            };
            if t != &instance {
                if rewrite {
                    let before = self.congruence(t, &instance, &mut trial)?;
                    proof = trial.prove_trans_in(self.ctx, before, proof).ok()?;
                } else {
                    let conversion = self.congruence(&instance, t, &mut trial)?;
                    proof = trial.prove_eq_mp(conversion, proof).ok()?;
                }
            }
            if rewrite {
                proof = operands::reduce_application(self.ctx, proof, &mut trial)?;
            }
            *rec = trial;
            return Some(proof);
        }
        None
    }
}

pub(super) fn via_operands<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    work: &mut usize,
) -> Option<BuiltProof<G>> {
    if facts::range::image_composition::relevant(problem) {
        if let Some(pf) = attempt(budget, rec, work, |b, r| {
            facts::range::image_composition::derive(problem, b, r)
        }) {
            return Some(pf);
        }
    }
    if predicate_cases::relevant(problem) {
        if let Some(pf) = attempt(budget, rec, work, |b, r| {
            predicate_cases::derive(problem, b, r)
        }) {
            return Some(pf);
        }
    }
    if facts::coordinates::relevant(problem) {
        if let Some(pf) = attempt(budget, rec, work, |b, r| {
            facts::coordinates::derive(problem, b, r)
        }) {
            return Some(pf);
        }
    }
    if facts::evaluated_law::relevant(problem) {
        if let Some(pf) = attempt(budget, rec, work, |b, r| {
            facts::evaluated_law::derive(problem, b, r)
        }) {
            return Some(pf);
        }
    }
    if lifting::chain::yields_witness(problem) {
        if let Some(pf) = attempt(budget, rec, work, |b, r| {
            lifting::chain::eliminate(problem, b, r)
        }) {
            return Some(pf);
        }
    }
    if facts::range::preimage::relevant(problem) {
        if let Some(proof) = attempt(budget, rec, work, |b, r| {
            facts::range::preimage::derive(problem, b, r)
        }) {
            return Some(proof);
        }
    }
    if pack::bidirectional::relevant(problem) {
        return attempt(budget, rec, work, |b, r| {
            pack::bidirectional::derive(problem, b, r)
        });
    }
    if projected_graph::relevant(problem) {
        if let Some(pf) = attempt(budget, rec, work, |b, r| {
            projected_graph::derive(problem, b, r)
        }) {
            return Some(pf);
        }
    }
    if projected_map::relevant(problem) {
        if let Some(pf) = attempt(budget, rec, work, |b, r| {
            projected_map::derive(problem, b, r)
        }) {
            return Some(pf);
        }
    }
    if facts::range::relevant(problem) {
        if let Some(pf) = attempt(budget, rec, work, |b, r| {
            facts::range::derive(problem, b, r)
        }) {
            return Some(pf);
        }
    }
    if facts::constructors::relevant(problem) {
        if let Some(pf) = attempt(budget, rec, work, |b, r| {
            facts::constructors::derive(problem, b, r)
        }) {
            return Some(pf);
        }
    }
    if let Some(pf) = facts::rows::try_prove(problem, budget, rec, work) {
        return Some(pf);
    }
    if facts::contract::relevant(problem) {
        if let Some(pf) = attempt(budget, rec, work, |b, r| {
            facts::contract::derive(problem, b, r)
        }) {
            return Some(pf);
        }
    }
    if ordered::relevant(problem) {
        if let Some(pf) = attempt(budget, rec, work, |b, r| ordered::derive(problem, b, r)) {
            return Some(pf);
        }
    }
    if reorder::relevant(problem) {
        if let Some(pf) = attempt(budget, rec, work, |b, r| reorder::derive(problem, b, r)) {
            return Some(pf);
        }
    }
    if facts::equational::relevant(problem) {
        if let Some(pf) = attempt(budget, rec, work, |b, r| {
            facts::equational::derive(problem, b, r)
        }) {
            return Some(pf);
        }
    }
    if monotone::relevant(problem) {
        if let Some(pf) = attempt(budget, rec, work, |b, r| monotone::derive(problem, b, r)) {
            return Some(pf);
        }
    }
    if inline::relevant(problem) {
        if let Some(pf) = attempt(budget, rec, work, |budget, rec| {
            Local::new(problem.ctx, budget)?.inlined(problem.goal.term(), budget, rec, MAX_DEPTH)
        }) {
            return Some(pf);
        }
    }
    if matches!(problem.goal.term(), Term::Eq(CoreType::Set, ..)) {
        if let Some(proof) = operands::translation(problem, budget, rec, work) {
            return Some(proof);
        }
    }
    if let Some(pf) = operands::algebra::try_prove(problem, budget, rec, work) {
        return Some(pf);
    }
    if operands::relevant(problem) {
        if let Some(proof) = attempt(budget, rec, work, |budget, rec| {
            operands::derive(problem, budget, rec)
        }) {
            return Some(proof);
        }
    }
    if operands::can_expand(problem) {
        if let Some(pf) = attempt(budget, rec, work, |budget, rec| {
            operands::expand_goal(problem.ctx, problem.goal.term(), budget, rec, MAX_DEPTH)
        }) {
            return Some(pf);
        }
    }
    if pack::relevant(problem) {
        return attempt(budget, rec, work, |budget, rec| {
            pack::derive(problem, budget, rec)
        });
    }
    if pack::resolve::relevant(problem) {
        if let Some(pf) = attempt(budget, rec, work, |b, r| {
            pack::resolve::derive(problem, b, r)
        }) {
            return Some(pf);
        }
    }
    if !guarded::relevant(problem) {
        return None;
    }
    attempt(budget, rec, work, |budget, rec| {
        guarded::derive(problem, budget, rec)
    })
}

/// Check an atomic guard against direct projections and guarded instances.
/// Do not scan the large imported rule set a second time.
pub(super) fn local_atom<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    Local::new(ctx, budget)?.known(goal, rec)
}

/// Discharge a normalized higher-order input from local projections only.
pub(in crate::engines) fn known_instance<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    fn visit<G: Clone + Ord>(
        ctx: &ProofContext<G>,
        goal: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
        depth: usize,
    ) -> Option<BuiltProof<G>> {
        if depth == 0 || !budget.consume_work(1) {
            return None;
        }
        if let Some(i) = ctx.hypotheses().iter().position(|h| h.term() == goal) {
            return rec.use_hypothesis_in(ctx, i).ok();
        }
        match goal {
            Term::Forall(ty, b) => {
                let child = ctx.extend_binder(ty.clone());
                let pf = visit(&child, b, budget, rec, depth - 1)?;
                rec.prove_forall_intro_in(ctx, ty.clone(), pf).ok()
            }
            Term::Imp(a, b) => {
                let a = ctx.scoped_term(a).ok()?;
                let child = ctx.extend_hypothesis(a.clone());
                let pf = visit(&child, b, budget, rec, depth - 1)?;
                rec.prove_imp_intro(a, pf).ok()
            }
            _ => {
                let mut local = Local::new(ctx, budget)?;
                local
                    .guard(goal, budget, rec, 4)
                    .or_else(|| local.input(goal, budget, rec, MAX_DEPTH))
            }
        }
    }
    visit(ctx, goal, budget, rec, MAX_DEPTH)
}
