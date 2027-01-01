//! Focused search on explicit finite sets. Antecedents split by constructors,
//! while conclusions select a witness before introducing membership. All
//! equations used for unfolding come from the current problem's premises.
use super::{prop_inst::match_pattern, BudgetTracker, EngineResult};
use crate::{IncompleteReason, ProofReconstructor, SolverProblem};
use felix_core::{
    instantiate_canonical, shift_canonical, CanonicalTerm as Term, CoreIntrinsicTag as Tag,
    CoreType::{self, Prop, Set},
};
use felix_kernel::{BuiltProof as Proof, ProofContext as Context};

mod cases;
mod equations;
mod leaf;
mod membership;
mod projection;
#[cfg(test)]
mod tests;
use membership::{binary, constructor};

pub(crate) const ENGINE_NAME: &str = "set_builders";
const MAX_BINDERS: usize = 12;
const MAX_DEPTH: usize = 96;
const MAX_ITEMS: usize = 16;

fn schema<G>(mut term: &Term<G>) -> Option<(usize, &Term<G>)> {
    let mut count = 0;
    while let Term::Forall(Set, body) = term {
        count += 1;
        if count > MAX_BINDERS {
            return None;
        }
        term = body;
    }
    Some((count, term))
}

pub(crate) fn should_attempt<G: Clone + Ord>(problem: &SolverProblem<'_, G>) -> bool {
    if problem.premises.len() > 96 || problem.ctx.hypotheses().len() > 64 {
        return false;
    }
    let finite = |term: &Term<G>| matches!(schema(term), Some((_, Term::Eq(Set, _, rhs))) if constructor(rhs));
    let membership =
        |term: &Term<G>| binary(term, Tag::Member).is_some_and(|(_, set)| constructor(set));
    problem.ctx.hypotheses().iter().any(|h| finite(h.term()))
        || problem.premises.iter().any(|p| finite(p.fact.term()))
        || schema(problem.goal.term()).is_some_and(|(_, t)| match t {
            Term::Eq(Prop, a, b) | Term::Imp(a, b) => membership(a) || membership(b),
            _ => membership(t),
        })
}

pub(crate) fn run<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> EngineResult<G> {
    let start = budget.remaining_work();
    let mut engine = Search { rec, budget };
    let proof = engine
        .attempt(|s| {
            s.prove(
                problem.ctx,
                problem.goal.term(),
                problem.ctx.hypotheses().len(),
                0,
            )
        })
        .or_else(|| engine.attempt(|s| s.derive_from_member(problem.ctx, problem.goal.term())));
    let work_used = start - budget.remaining_work();
    match proof {
        Some(proof) if proof.statement() == problem.goal => EngineResult::Proved {
            proof,
            work_used,
            clauses_generated: 0,
        },
        _ => EngineResult::Incomplete {
            reason: if budget.remaining_work() == 0 {
                IncompleteReason::BudgetExhausted
            } else if rec.remaining_nodes() == 0 {
                IncompleteReason::ReconstructionLimit
            } else {
                IncompleteReason::UnsupportedFragment
            },
            work_used,
            clauses_generated: 0,
        },
    }
}

struct Search<'a, 'p, G> {
    rec: &'a mut ProofReconstructor<'p, G>,
    budget: &'a mut BudgetTracker,
}

fn rhs<G>(proof: &Proof<G>) -> Option<&Term<G>> {
    match proof.statement().term() {
        Term::Eq(_, _, b) => Some(b),
        _ => None,
    }
}

impl<G: Clone + Ord> Search<'_, '_, G> {
    /// Throw away imports allocated by a losing alternative. Both the
    /// search and the reconstruction attempt still count against the caps.
    fn attempt(&mut self, f: impl FnOnce(&mut Self) -> Option<Proof<G>>) -> Option<Proof<G>> {
        let mark = self.rec.import_mark();
        let result = f(self);
        if result.is_none() {
            self.rec.rollback_imports(mark);
        }
        result
    }

    fn instantiate(
        &mut self,
        ctx: &Context<G>,
        index: usize,
        args: &[Term<G>],
    ) -> Option<Proof<G>> {
        let mut proof = self.rec.use_premise_in(ctx, index).ok()?;
        for arg in args {
            proof = self
                .rec
                .prove_forall_elim(proof, ctx.scoped_term(arg).ok()?)
                .ok()?;
        }
        Some(proof)
    }

    /// Match a universally quantified equation and instantiate every binder.
    /// Neither a name nor the presence of a constructor supplies an axiom.
    fn rule(&mut self, ctx: &Context<G>, ty: CoreType, lhs: &Term<G>) -> Option<Proof<G>> {
        for i in 0..self.rec.premises().len() {
            self.budget.consume_work(1).then_some(())?;
            let Some((n, Term::Eq(kind, pat, right))) = schema(self.rec.premises()[i].fact.term())
            else {
                continue;
            };
            if kind != &ty
                || (ty == Set && !constructor(right))
                || matches!(pat.as_ref(), Term::Bound(_))
            {
                continue;
            }
            let mut slots = vec![None; n];
            if !match_pattern(pat, lhs, n, 0, &mut slots) {
                continue;
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            let pf = self.instantiate(ctx, i, &args)?;
            if matches!(pf.statement().term(), Term::Eq(t, a, _) if *t == ty && a.as_ref() == lhs) {
                return Some(pf);
            }
        }
        None
    }

    fn reverse_mp(&mut self, ctx: &Context<G>, eq: Proof<G>, proof: Proof<G>) -> Option<Proof<G>> {
        let rev = self.rec.prove_symm_in(ctx, eq).ok()?;
        self.rec.prove_eq_mp(rev, proof).ok()
    }

    fn arrow(
        &mut self,
        ctx: &Context<G>,
        hyp: &Term<G>,
        goal: &Term<G>,
        seen: usize,
        depth: usize,
    ) -> Option<Proof<G>> {
        let a = ctx.scoped_term(hyp).ok()?;
        let body = self.prove(&ctx.extend_hypothesis(a.clone()), goal, seen, depth)?;
        self.rec.prove_imp_intro(a, body).ok()
    }

    /// 'seen' counts older hypotheses, not de Bruijn positions. Under a new
    /// binder the kernel shifts all existing hypotheses, so every case reads
    /// its assumptions from the active context and never splices a stale proof.
    fn prove(
        &mut self,
        ctx: &Context<G>,
        goal: &Term<G>,
        seen: usize,
        depth: usize,
    ) -> Option<Proof<G>> {
        if depth >= MAX_DEPTH || !self.budget.consume_work(1) {
            return None;
        }
        let depth = depth + 1;
        if seen < ctx.hypotheses().len() {
            return self.eliminate(ctx, goal, seen, depth);
        }
        match goal {
            Term::Forall(Set, b) => {
                let pf = self.prove(&ctx.extend_binder(Set), b, seen, depth)?;
                self.rec.prove_forall_intro_in(ctx, Set, pf).ok()
            }
            Term::Imp(a, b) => self.arrow(ctx, a, b, seen, depth),
            Term::Eq(Prop, a, b) => {
                let ab = self.arrow(ctx, a, b, seen, depth)?;
                let ba = self.arrow(ctx, b, a, seen, depth)?;
                self.rec
                    .prove_prop_eq_from_iff_in(
                        ctx,
                        ctx.scoped_term(a).ok()?,
                        ctx.scoped_term(b).ok()?,
                        ab,
                        ba,
                    )
                    .ok()
            }
            Term::And(a, b) => {
                let left = self.prove(ctx, a, seen, depth)?;
                let right = self.prove(ctx, b, seen, depth)?;
                self.rec.prove_and_intro(left, right).ok()
            }
            Term::Or(a, b) => {
                if let Some(left) = self.attempt(|s| s.prove(ctx, a, seen, depth)) {
                    self.rec
                        .prove_or_left_in(ctx, left, ctx.scoped_term(b).ok()?)
                        .ok()
                } else {
                    let right = self.prove(ctx, b, seen, depth)?;
                    self.rec
                        .prove_or_right_in(ctx, ctx.scoped_term(a).ok()?, right)
                        .ok()
                }
            }
            Term::Eq(Set, a, b) => self
                .equality(ctx, a, b)
                .or_else(|| self.contradiction(ctx, goal))
                .or_else(|| self.membership_rule(ctx, goal))
                .or_else(|| self.equations(ctx, a, b, 4)),
            Term::Exists(Set, _) => self
                .attempt(|s| s.witness(ctx, goal))
                .or_else(|| self.derive_from_conjunct(ctx, goal, depth)),
            Term::App(..) => {
                if let Some((item, set)) = binary(goal, Tag::Member) {
                    if let Some(pf) = self.attempt(|s| s.introduce_member(ctx, item, set)) {
                        return Some(pf);
                    }
                }
                // A finite branch often leaves x = a, while a ∈ B lives
                // inside a conjunction in the original context.
                if binary(goal, Tag::Member).is_some() && depth > 1 {
                    if let Some(pf) = self.attempt(|s| s.projected_member(ctx, goal)) {
                        return Some(pf);
                    }
                }
                let Some(eq) = self.rule(ctx, Prop, goal) else {
                    return self.membership_rule(ctx, goal);
                };
                let pf = self.prove(ctx, rhs(&eq)?, seen, depth)?;
                self.reverse_mp(ctx, eq, pf)
            }
            _ => None,
        }
    }

    fn eliminate(
        &mut self,
        ctx: &Context<G>,
        goal: &Term<G>,
        seen: usize,
        depth: usize,
    ) -> Option<Proof<G>> {
        let ix = ctx.hypotheses().len() - 1 - seen;
        let seen = seen + 1;
        let pf = self.rec.use_hypothesis_in(ctx, ix).ok()?;
        let fact = ctx.hypotheses()[ix].term();
        let added = match fact {
            Term::Falsum => {
                return self
                    .rec
                    .prove_ex_falso(pf, &ctx.scoped_term(goal).ok()?)
                    .ok()
            }
            Term::Or(a, b) => {
                let left = self.arrow(ctx, a, goal, seen, depth)?;
                let right = self.arrow(ctx, b, goal, seen, depth)?;
                return self.rec.prove_or_elim_in(ctx, pf, left, right).ok();
            }
            Term::And(_, _) => {
                let a = self.rec.prove_and_left(pf.clone()).ok()?;
                let b = self.rec.prove_and_right(pf).ok()?;
                let extended = ctx.extend_hypothesis(a.statement().clone());
                let body = self.arrow(&extended, b.statement().term(), goal, seen, depth)?;
                let both = self.rec.prove_imp_intro(a.statement().clone(), body).ok()?;
                let last = self.rec.prove_imp_elim(both, a).ok()?;
                return self.rec.prove_imp_elim(last, b).ok();
            }
            Term::Exists(Set, b) => {
                let inner = ctx.extend_binder(Set);
                let body = self.arrow(&inner, b, &shift_canonical(1, 0, goal), seen, depth)?;
                return self
                    .rec
                    .prove_exists_elim_in(ctx, pf, ctx.scoped_term(goal).ok()?, body)
                    .ok();
            }
            _ if binary(fact, Tag::Member).is_some() => {
                if let Some(projected) = self.attempt(|s| s.project_from_member(ctx, &pf, goal)) {
                    return Some(projected);
                }
                // An opaque set at a leaf can still supply a membership fact.
                let Some(next) = self.attempt(|s| s.eliminate_member(ctx, pf)) else {
                    return self.prove(ctx, goal, seen, depth);
                };
                next
            }
            Term::Eq(Set, a, b)
                if binary(a, Tag::OrderedPair).is_some()
                    && binary(b, Tag::OrderedPair).is_some() =>
            {
                let eq = self.rule(ctx, Prop, fact)?;
                self.rec.prove_eq_mp(eq, pf).ok()?
            }
            _ => return self.prove(ctx, goal, seen, depth),
        };
        let step = self.arrow(ctx, added.statement().term(), goal, seen, depth)?;
        self.rec.prove_imp_elim(step, added).ok()
    }
}
