//! A focused pass for relational definitions. Open the source witnesses, derive
//! atomic consequences, then build the target with the same rigid witnesses.
//! Every forward extension has a proof, including each rewritten application.
mod guarded;
mod rules;
#[cfg(test)]
mod tests;
use super::{prop_inst::match_pattern, BudgetTracker, EngineResult};
use crate::{IncompleteReason, ProofReconstructor, SolverProblem};
use felix_core::{instantiate_canonical, shift_canonical, CanonicalTerm as Term, CoreType};
use felix_kernel::{BuiltProof as Proof, ProofContext as Context};
use std::collections::BTreeMap;

pub(crate) const ENGINE_NAME: &str = "positive";
const MAX_FACTS: usize = 96;
const MAX_OPEN: usize = 6;

pub(crate) fn relevant<G: Clone + Ord>(problem: &SolverProblem<'_, G>) -> bool {
    if problem.ctx.hypotheses().len() > 40 {
        return false;
    }
    let mut t = problem.goal.term();
    while let Term::Forall(CoreType::Set, body) = t {
        t = body;
    }
    matches!(t, Term::Eq(CoreType::Prop, _, _))
        && problem.premises.iter().any(|p| {
            let mut t = p.fact.term();
            while let Term::Forall(CoreType::Set, b) | Term::Imp(_, b) = t {
                t = b;
            }
            matches!(t,Term::Eq(CoreType::Prop,_,rhs) if matches!(rhs.as_ref(),Term::Exists(..)))
        })
}

pub(crate) fn run<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> EngineResult<G> {
    let start = budget.remaining_work();
    let rules = rules::Rules::index(problem, budget);
    let mut search = Search { rec, budget, rules };
    let result = search.iff(problem.ctx, problem.goal.term(), 0);
    let work_used = start - budget.remaining_work();
    match result {
        Some(proof) => EngineResult::Proved {
            proof,
            work_used,
            clauses_generated: 0,
        },
        None => EngineResult::Incomplete {
            reason: IncompleteReason::UnsupportedFragment,
            work_used,
            clauses_generated: 0,
        },
    }
}

type Facts<G> = BTreeMap<Term<G>, Proof<G>>;

struct Search<'a, 'p, G> {
    rules: rules::Rules<G>,
    rec: &'a mut ProofReconstructor<'p, G>,
    budget: &'a mut BudgetTracker,
}

impl<G: Clone + Ord> Search<'_, '_, G> {
    fn iff(&mut self, ctx: &Context<G>, goal: &Term<G>, depth: usize) -> Option<Proof<G>> {
        if depth > 8 || !self.budget.consume_work(1) {
            return None;
        }
        if let Term::Forall(CoreType::Set, b) = goal {
            let child = ctx.extend_binder(CoreType::Set);
            let proof = self.iff(&child, b, depth + 1)?;
            return self
                .rec
                .prove_forall_intro_in(ctx, CoreType::Set, proof)
                .ok();
        }
        let Term::Eq(CoreType::Prop, a, b) = goal else {
            return None;
        };
        let left = ctx.scoped_term(a).ok()?;
        let right = ctx.scoped_term(b).ok()?;
        let mut direction = |lhs: &felix_core::ScopedCheckedCore<G>, rhs: &Term<G>| {
            let child = ctx.extend_hypothesis(lhs.clone());
            let proved = self.derive(&child, rhs, 0)?;
            self.rec.prove_imp_intro(lhs.clone(), proved).ok()
        };
        let ab = direction(&left, b)?;
        let ba = direction(&right, a)?;
        self.rec
            .prove_prop_eq_from_iff_in(ctx, left, right, ab, ba)
            .ok()
    }

    fn derive(&mut self, ctx: &Context<G>, goal: &Term<G>, opened: usize) -> Option<Proof<G>> {
        if !self.budget.consume_work(1) {
            return None;
        }
        let mut facts = Facts::new();
        let mut queue = Vec::new();
        for i in 0..ctx.hypotheses().len() {
            let pf = self.rec.use_hypothesis_in(ctx, i).ok()?;
            self.add(&mut facts, &mut queue, pf)?;
        }
        // Re-entering under a witness refreshes every proof in the new context.
        // Only open an existential if its body has no rigid local witness yet.
        let mut pos = 0;
        while pos < queue.len() {
            if !self.budget.consume_work(1) {
                return None;
            }
            let t = queue[pos].clone();
            pos += 1;
            let pf = facts[&t].clone();
            if let Term::Exists(CoreType::Set, b) = &t {
                if opened >= MAX_OPEN || super::patterns::already_opened(ctx, b) {
                    continue;
                }
                let inside = ctx.extend_binder(CoreType::Set);
                let body = inside.scoped_term(b).ok()?;
                let child = inside.extend_hypothesis(body.clone());
                let inner = self.derive(&child, &shift_canonical(1, 0, goal), opened + 1)?;
                let arrow = self.rec.prove_imp_intro(body, inner).ok()?;
                return self
                    .rec
                    .prove_exists_elim_in(ctx, pf, ctx.scoped_term(goal).ok()?, arrow)
                    .ok();
            }
            if !matches!(t, Term::App(..)) {
                continue;
            }
            for eq in self.expansions(ctx, &facts, &t) {
                let rhs = self.rec.prove_eq_mp(eq, pf.clone()).ok()?;
                self.add(&mut facts, &mut queue, rhs)?;
            }
        }
        self.consequences(ctx, &mut facts, &mut queue)?;
        self.build(ctx, &facts, goal, opened, 0)
    }

    fn add(
        &mut self,
        facts: &mut Facts<G>,
        queue: &mut Vec<Term<G>>,
        proof: Proof<G>,
    ) -> Option<()> {
        if !self.budget.consume_work(1) || facts.len() >= MAX_FACTS {
            return None;
        }
        let t = proof.statement().term().clone();
        if facts.contains_key(&t) {
            return Some(());
        }
        facts.insert(t.clone(), proof.clone());
        if matches!(t, Term::And(..)) {
            let a = self.rec.prove_and_left(proof.clone()).ok()?;
            let b = self.rec.prove_and_right(proof).ok()?;
            self.add(facts, queue, a)?;
            self.add(facts, queue, b)?;
        } else {
            queue.push(t);
        }
        Some(())
    }

    // Equivalences are used left to right. Any guards must be independently
    // available in the current context after instantiation.
    fn expansions(&mut self, ctx: &Context<G>, facts: &Facts<G>, t: &Term<G>) -> Vec<Proof<G>> {
        let mut out = vec![];
        if let Term::App(f, arg) = t {
            for (eq, p) in facts {
                if let Term::Eq(CoreType::Set, l, r) = eq {
                    let oriented = if l == arg && matches!(r.as_ref(), Term::App(..)) {
                        Some(p.clone())
                    } else if r == arg
                        && matches!(r.as_ref(), Term::Bound(_))
                        && matches!(l.as_ref(), Term::App(..))
                    {
                        self.rec.prove_symm_in(ctx, p.clone()).ok()
                    } else {
                        None
                    };
                    if let Some(p) = oriented {
                        if let Ok(Some(refl)) =
                            ctx.scoped_term(f).map(|s| self.rec.prove_refl(&s).ok())
                        {
                            if let Ok(p) = self.rec.prove_cong_app(refl, p) {
                                out.push(p);
                            }
                        }
                    }
                }
            }
        }
        for i in self.rules.candidates(t) {
            if !self.budget.consume_work(1) {
                break;
            }
            let Some((n, l)) = rules::pattern(self.rec.premises()[i].fact.term()) else {
                continue;
            };
            let mut slots = vec![None; n];
            if !match_pattern(l, t, n, 0, &mut slots) {
                continue;
            }
            let Some(mut inst) = self.instantiate(ctx, i, slots) else {
                continue;
            };
            while let Term::Imp(h, _) = inst.statement().term() {
                let Some(guard) = facts.get(h.as_ref()) else {
                    break;
                };
                let Ok(applied) = self.rec.prove_imp_elim(inst.clone(), guard.clone()) else {
                    break;
                };
                inst = applied;
            }
            if matches!(inst.statement().term(),Term::Eq(CoreType::Prop,left,_) if left.as_ref()==t)
            {
                out.push(inst);
            }
        }
        out
    }

    fn instantiate(
        &mut self,
        ctx: &Context<G>,
        i: usize,
        slots: Vec<Option<Term<G>>>,
    ) -> Option<Proof<G>> {
        let mut pf = self.rec.use_premise_in(ctx, i).ok()?;
        for arg in slots {
            pf = self
                .rec
                .prove_forall_elim(pf, ctx.scoped_term(&arg?).ok()?)
                .ok()?;
        }
        Some(pf)
    }

    /// Instantiate local subset and uniqueness implications on the rigid
    /// witnesses. Preserve the premises of every successful implication.
    fn consequences(
        &mut self,
        ctx: &Context<G>,
        facts: &mut Facts<G>,
        queue: &mut Vec<Term<G>>,
    ) -> Option<()> {
        let types = ctx.types();
        let variables = types
            .iter()
            .enumerate()
            .filter(|(_, ty)| **ty == CoreType::Set)
            .take(MAX_OPEN)
            .map(|(i, _)| Term::Bound(i))
            .collect::<Vec<_>>();
        for rule in facts.values().cloned().collect::<Vec<_>>() {
            let mut t = rule.statement().term();
            let mut n = 0;
            while let Term::Forall(CoreType::Set, b) = t {
                t = b;
                n += 1;
            }
            if !(1..=3).contains(&n) || !matches!(t, Term::Imp(..)) {
                continue;
            }
            let mut table = vec![(rule, 0)];
            while let Some((pf, k)) = table.pop() {
                if !self.budget.consume_work(1) {
                    return None;
                }
                if k < n {
                    for v in &variables {
                        let inst = self
                            .rec
                            .prove_forall_elim(pf.clone(), ctx.scoped_term(v).ok()?)
                            .ok()?;
                        table.push((inst, k + 1));
                    }
                } else if let Term::Imp(h, _) = pf.statement().term() {
                    let guard = if let Term::And(x, y) = h.as_ref() {
                        match (facts.get(x.as_ref()), facts.get(y.as_ref())) {
                            (Some(a), Some(b)) => {
                                self.rec.prove_and_intro(a.clone(), b.clone()).ok()
                            }
                            _ => None,
                        }
                    } else {
                        facts.get(h.as_ref()).cloned()
                    };
                    if let Some(g) = guard {
                        let new = self.rec.prove_imp_elim(pf, g).ok()?;
                        self.add(facts, queue, new)?;
                    }
                }
            }
        }
        Some(())
    }

    fn congruent(
        &mut self,
        ctx: &Context<G>,
        facts: &Facts<G>,
        lhs: &Term<G>,
        rhs: &Term<G>,
        depth: usize,
    ) -> Option<Proof<G>> {
        if depth > 12 || !self.budget.consume_work(1) {
            return None;
        }
        if lhs == rhs {
            return self.rec.prove_refl(&ctx.scoped_term(lhs).ok()?).ok();
        }
        match (lhs, rhs) {
            (Term::Bound(_), Term::Bound(_)) => {
                for (t, pf) in facts {
                    if let Term::Eq(CoreType::Set, a, b) = t {
                        if a.as_ref() == lhs && b.as_ref() == rhs {
                            return Some(pf.clone());
                        }
                        if b.as_ref() == lhs && a.as_ref() == rhs {
                            return self.rec.prove_symm_in(ctx, pf.clone()).ok();
                        }
                    }
                }
                None
            }
            (Term::App(f, x), Term::App(g, y)) => {
                let functions = self.congruent(ctx, facts, f, g, depth + 1)?;
                let args = self.congruent(ctx, facts, x, y, depth + 1)?;
                self.rec.prove_cong_app(functions, args).ok()
            }
            _ => None,
        }
    }

    fn build(
        &mut self,
        ctx: &Context<G>,
        facts: &Facts<G>,
        goal: &Term<G>,
        opened: usize,
        depth: usize,
    ) -> Option<Proof<G>> {
        if depth > 16 || !self.budget.consume_work(1) {
            return None;
        }
        if let Some(pf) = facts.get(goal) {
            return Some(pf.clone());
        }
        match goal {
            Term::Eq(CoreType::Set, l, r) => self
                .congruent(ctx, facts, l, r, 0)
                .or_else(|| self.guarded_equality(ctx, facts, goal, opened, depth)),
            Term::And(x, y) => {
                let a = self.build(ctx, facts, x, opened, depth + 1)?;
                let b = self.build(ctx, facts, y, opened, depth + 1)?;
                self.rec.prove_and_intro(a, b).ok()
            }
            Term::Exists(CoreType::Set, b) => {
                let body = ctx.extend_binder(CoreType::Set).scoped_term(b).ok()?;
                for index in 0..opened {
                    let w = Term::Bound(index);
                    let t = instantiate_canonical(&w, b);
                    if let Some(pf) = self.build(ctx, facts, &t, opened, depth + 1) {
                        return self
                            .rec
                            .prove_exists_intro_in(ctx, ctx.scoped_term(&w).ok()?, body, pf)
                            .ok();
                    }
                }
                None
            }
            Term::App(..) => {
                for eq in self.expansions(ctx, facts, goal) {
                    let Term::Eq(CoreType::Prop, _, r) = eq.statement().term() else {
                        continue;
                    };
                    if let Some(pf) = self.build(ctx, facts, r, opened, depth + 1) {
                        let back = self.rec.prove_symm_in(ctx, eq).ok()?;
                        return self.rec.prove_eq_mp(back, pf).ok();
                    }
                }
                for (t, p) in facts {
                    if !matches!(t, Term::App(..)) {
                        continue;
                    }
                    if let Some(eq) = self.congruent(ctx, facts, t, goal, 0) {
                        return self.rec.prove_eq_mp(eq, p.clone()).ok();
                    }
                }
                None
            }
            _ => None,
        }
    }
}
