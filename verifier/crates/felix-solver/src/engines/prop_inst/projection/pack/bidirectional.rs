//! Prove a predicate equivalent to a package of witnesses using two
//! independent guarded implications. Open each witness only inside the
//! reverse direction. No witnesses may escape the existential eliminator.
use super::*;
use felix_core::shift_canonical;

pub(in super::super) fn relevant<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> bool {
    let Eq(Prop, l, r) = p.goal.term() else {
        return false;
    };
    let atom = match (l.as_ref(), r.as_ref()) {
        (App(..), Exists(Set, ..)) => l,
        (Exists(Set, ..), App(..)) => r,
        _ => return false,
    };
    let mut obtain = false;
    let mut consume = false;
    for rule in p.premises {
        let (_, _, out) = conclusion(rule.fact.term());
        obtain |= matches!(out, Exists(Set, ..));
        consume |=
            matches!(out, App(..)) && out.application_spine().0 == atom.application_spine().0;
    }
    obtain && consume
}
pub(in super::super) fn derive<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    align::folded(p.ctx, p.goal.term(), budget, rec, |goal, limit, r| {
        let Eq(Prop, a, b) = goal else {
            return None;
        };
        let a = p.ctx.scoped_term(a).ok()?;
        let b = p.ctx.scoped_term(b).ok()?;
        let mut direction = |input: &ScopedCheckedCore<G>, target: &ScopedCheckedCore<G>| {
            let ctx = p.ctx.extend_hypothesis(input.clone());
            let pf = if matches!(input.term(), Exists(Set, ..)) {
                let given = r.use_hypothesis_in(&ctx, 0).ok()?;
                unpack(p, &ctx, given, target.term(), limit, r, MAX_DEPTH)?
            } else {
                let sub = SolverProblem {
                    ctx: &ctx,
                    goal: target,
                    ..p.clone()
                };
                super::derive(&sub, limit, r)?
            };
            r.prove_imp_intro(input.clone(), pf).ok()
        };
        let ab = direction(&a, &b)?;
        let ba = direction(&b, &a)?;
        r.prove_prop_eq_from_iff_in(p.ctx, a, b, ab, ba).ok()
    })
}
fn unpack<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    ctx: &ProofContext<G>,
    given: BuiltProof<G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !budget.consume_work(1) {
        return None;
    }
    let Exists(Set, body) = given.statement().term() else {
        return None;
    };
    let inner = ctx.extend_binder(Set);
    let hyp = inner.scoped_term(body).ok()?;
    let branch = inner.extend_hypothesis(hyp.clone());
    let target = shift_canonical(1, 0, goal);
    let nested = backchain::quantified::conjuncts(body)?
        .into_iter()
        .find(|t| matches!(t, Exists(Set, ..)));
    let result = if let Some(next) = nested {
        let mut fact = rec.use_hypothesis_in(&branch, 0).ok()?;
        if next != body.as_ref() {
            fact = backchain::project(&branch, fact, next, rec)?;
        }
        unpack(p, &branch, fact, &target, budget, rec, depth - 1)?
    } else {
        let out = branch.scoped_term(&target).ok()?;
        let sub = SolverProblem {
            ctx: &branch,
            goal: &out,
            ..p.clone()
        };
        consume(&sub, budget, rec)?
    };
    let implication = rec.prove_imp_intro(hyp, result).ok()?;
    rec.prove_exists_elim_in(ctx, given, ctx.scoped_term(goal).ok()?, implication)
        .ok()
}

fn consume<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    for (i, premise) in p.premises.iter().enumerate().take(MAX_RULES) {
        let (types, mut out) = strip_foralls(premise.fact.term());
        if types.len() > MAX_RULES || types.iter().any(|t| t != &Set) {
            continue;
        }
        let mut guards = vec![];
        while let Imp(g, b) = out {
            if guards.len() >= 2 * MAX_RULES {
                return None;
            }
            guards.push(g.as_ref());
            out = b;
        }
        if !matches!(out, App(..))
            || out.application_spine().0 != p.goal.term().application_spine().0
        {
            continue;
        }
        let mut trial = rec.clone();
        if let Some(proof) = inputs::apply(p, i, &guards, types.len(), budget, &mut trial) {
            *rec = trial;
            return Some(proof);
        }
    }
    None
}
