//! Unfold the receiver of an application, specialize a guarded evaluation
//! law at its exposed lambda and let congruence close the resulting equation.
//! Previously proved conjuncts can supply equality under another constructor.
use super::*;
use crate::engines::patterns::substitution::{build_leibniz_pred, replace_subterm};
use crate::engines::prop_inst::backchain::apply_with;
use CoreType::Set;

#[cfg(test)]
mod tests;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Definition,
    Evaluation,
    Reduction,
    Projection,
}
use Kind::{Definition, Evaluation, Projection, Reduction};

struct Law<'a, G> {
    index: usize,
    arity: usize,
    steps: usize,
    lhs: &'a T<G>,
    kind: Kind,
}

impl<'a, G> Law<'a, G> {
    fn parse(index: usize, mut t: &'a T<G>) -> Option<Self> {
        let mut arity = 0;
        let mut steps = 0;
        while let T::Forall(_, b) | T::Imp(_, b) = t {
            if steps >= MAX_RULE_STEPS {
                return None;
            }
            steps += 1;
            arity += usize::from(matches!(t, T::Forall(..)));
            t = b;
        }
        let T::Eq(Set, l, r) = t else { return None };
        if arity == 0 || !matches!(l.as_ref(), T::App(..)) {
            return None;
        }
        let kind = match r.as_ref() {
            T::App(f, _) if matches!(f.as_ref(), T::Bound(i) if *i < arity) => Evaluation,
            T::App(_, x) if matches!(x.as_ref(), T::Lam(..)) => Definition,
            T::App(..) | T::Bound(_) if arity < steps => Reduction,
            T::Bound(_) if matches!(l.as_ref(), T::App(_, p) if matches!(p.as_ref(), T::App(..))) => {
                Projection
            }
            _ => return None,
        };
        Some(Self {
            index,
            arity,
            steps,
            lhs: l,
            kind,
        })
    }
}

pub(super) struct Plan<'a, G>(Vec<Law<'a, G>>);

fn application<G>(t: &T<G>) -> Option<(&T<G>, &T<G>)> {
    let T::App(f, _) = t else { return None };
    let T::App(op, receiver) = f.as_ref() else {
        return None;
    };
    Some((op, receiver))
}

// An alias only guides matching. The final congruence proof still has
// to justify its occurrence using a local equality.
fn resolve<'a, G: Clone + Ord>(ctx: &'a ProofContext<G>, input: &'a T<G>) -> &'a T<G> {
    if matches!(input, T::Bound(_) | T::Global(_)) {
        for h in ctx.hypotheses() {
            if let T::Eq(Set, a, b) = h.term() {
                if a.as_ref() == input && matches!(b.as_ref(), T::App(..)) {
                    return b;
                }
                if b.as_ref() == input && matches!(a.as_ref(), T::App(..)) {
                    return a;
                }
            }
        }
    }
    input
}

pub(super) fn plan<'a, G: Clone + Ord>(p: &'a SolverProblem<'_, G>) -> Option<Plan<'a, G>> {
    if p.premises.len() > MAX_FACTS || p.premises.len() < 2 {
        return None;
    }
    let mut first = p.goal.term();
    for _ in 0..MAX_RULE_STEPS {
        let T::And(l, _) = first else { break };
        first = l;
    }
    let T::Eq(Set, a, b) = first else { return None };
    if application(a).is_none() && application(b).is_none() {
        return None;
    }
    let laws: Vec<_> = p
        .premises
        .iter()
        .enumerate()
        .filter_map(|(i, p)| Law::parse(i, p.fact.term()))
        .collect();
    if !laws.iter().any(|l| l.kind == Definition) {
        return None;
    }
    let applicable = |side: &T<G>| {
        application(side).is_some_and(|(op, receiver)| {
            if !laws.iter().any(|l| {
                l.kind == Evaluation && application(l.lhs).is_some_and(|(head, _)| head == op)
            }) {
                return false;
            }
            let input = resolve(p.ctx, receiver);
            laws.iter().any(|l| {
                l.kind == Definition
                    && match_pred_def_pattern(l.lhs, input, l.arity, &mut vec![None; l.arity])
            })
        })
    };
    (applicable(a) || applicable(b)).then_some(Plan(laws))
}

fn specialize<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    laws: &[Law<'_, G>],
    target: &T<G>,
    kind: Kind,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    for law in laws.iter().filter(|l| l.kind == kind) {
        budget.consume_work(1).then_some(())?;
        let mut args = vec![None; law.arity];
        if !match_pred_def_pattern(law.lhs, target, law.arity, &mut args) {
            continue;
        }
        let Some(args) = args.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        budget.consume_work(law.steps).then_some(())?;
        let mark = rec.checkpoint();
        let source = rec.use_premise_in(ctx, law.index).ok()?;
        if let Some(pf) = apply_with(ctx, source, law.steps, args.into_iter(), rec, |a, r| {
            justify(ctx, a, budget, r, MAX_RULE_STEPS)
        }) {
            return Some(pf);
        }
        rec.rollback(mark);
    }
    None
}

fn evaluate<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    laws: &[Law<'_, G>],
    side: &T<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<(Option<BuiltProof<G>>, BuiltProof<G>)> {
    let T::App(f, x) = side else { return None };
    let T::App(op, receiver) = f.as_ref() else {
        return None;
    };
    if !laws.iter().any(|l| {
        l.kind == Evaluation && application(l.lhs).is_some_and(|(head, _)| head == op.as_ref())
    }) {
        return None;
    }
    if matches!(receiver.as_ref(), T::Bound(_) | T::Global(_)) {
        budget.consume_work(ctx.hypotheses().len()).then_some(())?;
    }
    let input = resolve(ctx, receiver);
    let Some(def) = specialize(ctx, laws, input, Definition, budget, rec) else {
        let app = T::App(T::App(op.clone(), input.clone().into()).into(), x.clone());
        return specialize(ctx, laws, &app, Reduction, budget, rec).map(|pf| (None, pf));
    };
    let T::Eq(Set, _, graph) = def.statement().term() else {
        return None;
    };
    let application = T::App(T::App(op.clone(), graph.clone()).into(), x.clone());
    let mut law = specialize(ctx, laws, &application, Evaluation, budget, rec)?;
    if let T::Eq(Set, l, r) = law.statement().term() {
        if let T::App(g, y) = r.as_ref() {
            if let T::Lam(_, body) = g.as_ref() {
                let norm = felix_core::instantiate_canonical(y, body);
                let target = ctx.scoped_term(&T::Eq(Set, l.clone(), norm.into())).ok()?;
                law = rec.prove_convert_in(ctx, law, &target).ok()?;
            }
        }
    }
    Some((Some(def), law))
}

// An alias can denote a different presentation of the same object:
// a = c and ∀x. P x → (... ∧ b(x) = c) give b(t) = a when P t is known.
fn via_guard<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    arg: &T<G>,
    alias: BuiltProof<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let T::Eq(Set, value, _) = alias.statement().term() else {
        return None;
    };
    let x = ctx.scoped_term(arg).ok()?;
    if x.core_type() != &Set {
        return None;
    }
    for (i, h) in ctx.hypotheses().iter().enumerate() {
        budget.consume_work(1).then_some(())?;
        let T::Forall(Set, b) = h.term() else {
            continue;
        };
        let T::Imp(guard, tail) = b.as_ref() else {
            continue;
        };
        if !matches!(tail.as_ref(), T::Eq(Set, ..) | T::And(..)) {
            continue;
        }
        let guard = felix_core::instantiate_canonical(arg, guard);
        let Some(j) = ctx.hypotheses().iter().position(|h| h.term() == &guard) else {
            continue;
        };
        let mark = rec.checkpoint();
        let pf = rec.use_hypothesis_in(ctx, i).ok()?;
        let pf = rec.prove_forall_elim(pf, x.clone()).ok()?;
        let guard = rec.use_hypothesis_in(ctx, j).ok()?;
        let pf = rec.prove_imp_elim(pf, guard).ok()?;
        let mut parts = Vec::new();
        leaves(pf, &mut parts, rec)?;
        for part in parts {
            let T::Eq(Set, a, b) = part.statement().term() else {
                continue;
            };
            let eq = if b == value {
                part
            } else if a == value {
                rec.prove_symm_in(ctx, part).ok()?
            } else {
                continue;
            };
            return rec.prove_trans_in(ctx, eq, alias).ok();
        }
        rec.rollback(mark);
    }
    None
}

// Congruence treats a lambda as an opaque term. A local name captured
// by its body can be exposed by one capture-avoiding substitution.
fn under_lambda<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &T<G>,
    facts: &[BuiltProof<G>],
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let T::Eq(Set, l, r) = goal else { return None };
    let lambdas = [l, r].map(|s| match s.as_ref() {
        T::App(_, b) if matches!(b.as_ref(), T::Lam(..)) => Some(b.as_ref()),
        _ => None,
    });
    if lambdas.iter().all(Option::is_none) {
        return None;
    }
    for (i, h) in ctx.hypotheses().iter().enumerate() {
        budget.consume_work(1).then_some(())?;
        let T::Eq(Set, left, right) = h.term() else {
            continue;
        };
        for (name, value, reverse) in [(left, right, true), (right, left, false)] {
            if !matches!(name.as_ref(), T::Bound(_) | T::App(..))
                || !matches!(value.as_ref(), T::App(..))
            {
                continue;
            }
            if !lambdas
                .iter()
                .flatten()
                .any(|t| replace_subterm(t, name, value, 0).1)
            {
                continue;
            }
            let predicate = build_leibniz_pred(goal, name)?;
            let mut eq = rec.use_hypothesis_in(ctx, i).ok()?;
            if reverse {
                eq = rec.prove_symm_in(ctx, eq).ok()?;
            }
            let (next, _) = replace_subterm(goal, name, value, 0);
            let mark = rec.checkpoint();
            let pf = if let Some(pf) = ground(ctx, &next, facts, budget, rec) {
                pf
            } else {
                rec.rollback(mark);
                let arg = [l, r].into_iter().find_map(|s| match s.as_ref() {
                    T::App(_, x) if !matches!(x.as_ref(), T::Lam(..)) => Some(x.as_ref()),
                    _ => None,
                })?;
                eq = via_guard(ctx, arg, eq, budget, rec)?;
                let T::Eq(Set, repl, _) = eq.statement().term() else {
                    return None;
                };
                let (next, _) = replace_subterm(goal, name, repl, 0);
                ground(ctx, &next, facts, budget, rec)?
            };
            return rec.prove_subst_eq_in(ctx, pf, eq, &predicate, goal).ok();
        }
    }
    None
}

impl<G: Clone + Ord> Plan<'_, G> {
    pub(super) fn prove(
        self,
        problem: &SolverProblem<'_, G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        self.derive(
            problem.ctx,
            problem.goal.term(),
            &mut Vec::new(),
            budget,
            rec,
            MAX_RULE_STEPS,
        )
    }

    // A constructor argument exposes its fields to projection equations.
    // Avoid enumerating subterms of the lambda body.
    fn project(
        &self,
        ctx: &ProofContext<G>,
        side: &T<G>,
        facts: &mut Vec<BuiltProof<G>>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) {
        let T::App(_, arg) = side else { return };
        if !matches!(arg.as_ref(), T::App(..)) {
            return;
        }
        for projection in self
            .0
            .iter()
            .filter(|l| l.kind == Projection)
            .take(MAX_ALTERNATIVES)
        {
            let T::App(op, _) = projection.lhs else {
                continue;
            };
            if !matches!(op.as_ref(), T::Global(_) | T::Intrinsic(_)) {
                continue;
            }
            let term = T::App(op.clone(), arg.clone());
            let law = std::slice::from_ref(projection);
            if let Some(pf) = specialize(ctx, law, &term, Projection, budget, rec) {
                facts.push(pf);
            }
        }
    }

    fn derive(
        &self,
        ctx: &ProofContext<G>,
        goal: &T<G>,
        facts: &mut Vec<BuiltProof<G>>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
        fuel: usize,
    ) -> Option<BuiltProof<G>> {
        if fuel == 0 || facts.len() >= MAX_FACTS || !budget.consume_work(1) {
            return None;
        }
        if let T::And(l, r) = goal {
            let a = self.derive(ctx, l, facts, budget, rec, fuel - 1)?;
            let b = self.derive(ctx, r, facts, budget, rec, fuel - 1)?;
            return rec.prove_and_intro(a, b).ok();
        }
        let T::Eq(Set, a, b) = goal else { return None };
        let before = facts.len();
        let mut seen = false;
        for side in [a, b] {
            let mark = rec.checkpoint();
            if let Some((def, law)) = evaluate(ctx, &self.0, side, budget, rec) {
                facts.extend(def);
                self.project(ctx, side, facts, budget, rec);
                if let T::Eq(Set, _, rhs) = law.statement().term() {
                    if let Some(reduced) = specialize(ctx, &self.0, rhs, Reduction, budget, rec) {
                        facts.push(reduced);
                    }
                }
                facts.push(law);
                seen = true;
            } else {
                rec.rollback(mark);
                if let Some(def) = specialize(ctx, &self.0, side, Definition, budget, rec) {
                    facts.push(def);
                }
            }
        }
        if !seen {
            return None;
        }
        let mark = rec.checkpoint();
        let pf = ground(ctx, goal, facts, budget, rec).or_else(|| {
            rec.rollback(mark);
            under_lambda(ctx, goal, facts, budget, rec)
        })?;
        facts.truncate(before);
        facts.push(pf.clone());
        Some(pf)
    }
}
