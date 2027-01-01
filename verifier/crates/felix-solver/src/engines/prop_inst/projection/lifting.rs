//! Transport a proved equivalence through a common prefix of quantifiers,
//! guards and conjunctions. Preserve the witness of an existential and
//! expose the guard only inside the branch in which it is available.
use super::*;
mod aliases;
pub(super) mod chain;
mod relay;
mod under_guards;
use felix_core::shift_canonical;
use CoreType::Prop;
use Term::{And, Bound, Eq, Exists, Forall, Imp};

pub(in super::super) fn try_prove<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    work: &mut usize,
) -> Option<BuiltProof<G>> {
    let Eq(Prop, a, b) = problem.goal.term() else {
        return None;
    };
    if under_guards::relevant(problem) {
        if let Some(pf) = attempt(budget, rec, work, |b, r| {
            under_guards::derive(problem, b, r)
        }) {
            return Some(pf);
        }
    }
    if chain::relevant(problem) {
        if let Some(pf) = attempt(budget, rec, work, |b, r| chain::derive(problem, b, r)) {
            return Some(pf);
        }
    }
    if aliases::relevant(problem) {
        return attempt(budget, rec, work, |limit, r| {
            aliases::derive(problem, limit, r)
        });
    }
    if !matches!(b.as_ref(), Forall(..) | Exists(..)) {
        return None;
    }
    attempt(budget, rec, work, |budget, rec| {
        for (is_local, i, t) in problem
            .ctx
            .hypotheses()
            .iter()
            .enumerate()
            .map(|(i, h)| (true, i, h.term()))
            .chain(
                problem
                    .premises
                    .iter()
                    .enumerate()
                    .map(|(i, p)| (false, i, p.fact.term())),
            )
        {
            let (n, steps, out) = conclusion(t);
            let Eq(Prop, l, r) = out else {
                continue;
            };
            if !matches!(r.as_ref(), And(..) | Forall(..) | Exists(..))
                || steps > MAX_DEPTH * 2
                || n > MAX_DEPTH
            {
                continue;
            }
            if !budget.consume_work(1) {
                return None;
            }
            let mut slots = vec![None; n];
            if !match_pattern(l, a, n, 0, &mut slots) {
                continue;
            }
            if slots.iter().any(Option::is_none) {
                let db = Local::new(problem.ctx, budget)?;
                db.bind_from_equalities(t, &mut slots, budget)?;
                if slots.iter().any(Option::is_none)
                    && db.bind_from_atoms(t, &mut slots, budget).is_none()
                {
                    continue;
                }
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            let mut trial = rec.clone();
            let ctx = problem.ctx;
            let source = if is_local {
                trial.use_hypothesis_in(ctx, i)
            } else {
                trial.use_premise_in(ctx, i)
            }
            .ok()?;
            let mut middle = instantiate_many(r, &args);
            let Some(eq) =
                backchain::apply_with(ctx, source, steps, args.into_iter(), &mut trial, |g, r| {
                    local_input(ctx, g, budget, r)
                })
            else {
                continue;
            };
            let mut prefix = eq;
            while let And(left, right) = &middle {
                let mut local = Local::new(ctx, budget)?;
                let proof = local.guard(left, budget, &mut trial, 4)?;
                let tail = drop_known(ctx, proof, right, &mut trial)?;
                prefix = trial.prove_trans_in(ctx, prefix, tail).ok()?;
                middle = right.as_ref().clone();
            }
            if let Some(tail) = bridge(ctx, &middle, b, budget, &mut trial) {
                let pf = trial.prove_trans_in(ctx, prefix, tail).ok()?;
                *rec = trial;
                return Some(pf);
            }
        }
        None
    })
}

fn drop_known<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    pf: BuiltProof<G>,
    b: &Term<G>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let a = ctx
        .scoped_term(&And(pf.statement().term().clone().into(), b.clone().into()))
        .ok()?;
    let b = ctx.scoped_term(b).ok()?;
    let given = rec
        .use_hypothesis_in(&ctx.extend_hypothesis(a.clone()), 0)
        .ok()?;
    let right = rec.prove_and_right(given).ok()?;
    let ab = rec.prove_imp_intro(a.clone(), right).ok()?;
    let right = rec
        .use_hypothesis_in(&ctx.extend_hypothesis(b.clone()), 0)
        .ok()?;
    let both = rec.prove_and_intro(pf.weaken_hypotheses(1), right).ok()?;
    let ba = rec.prove_imp_intro(b.clone(), both).ok()?;
    rec.prove_prop_eq_from_iff_in(ctx, a, b, ab, ba).ok()
}

fn bridge<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    a: &Term<G>,
    b: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    if let Some(pf) = specialize(ctx, a, b, budget, rec) {
        return Some(pf);
    }
    let mut direct = rec.clone();
    if let Some(pf) = lift(ctx, a, b, budget, &mut direct) {
        *rec = direct;
        return Some(pf);
    }
    for (i, h) in ctx.hypotheses().iter().enumerate() {
        let Eq(Prop, x, y) = h.term() else {
            continue;
        };
        if !matches!(x.as_ref(), Forall(..) | Exists(..))
            || !matches!(y.as_ref(), Forall(..) | Exists(..))
        {
            continue;
        }
        if !budget.consume_work(1) {
            return None;
        }
        let mut trial = rec.clone();
        let Some(left) = lift(ctx, a, x, budget, &mut trial) else {
            continue;
        };
        let Some(right) = lift(ctx, y, b, budget, &mut trial) else {
            continue;
        };
        let center = trial.use_hypothesis_in(ctx, i).ok()?;
        let step = trial.prove_trans_in(ctx, left, center).ok()?;
        let result = trial.prove_trans_in(ctx, step, right).ok()?;
        *rec = trial;
        return Some(result);
    }
    None
}

fn specialize<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    a: &Term<G>,
    b: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let target = Eq(Prop, a.clone().into(), b.clone().into());
    let reverse = Eq(Prop, b.clone().into(), a.clone().into());
    let rules = ctx
        .hypotheses()
        .iter()
        .enumerate()
        .map(|(i, h)| (true, i, h.term()))
        .chain(
            rec.premises()
                .iter()
                .enumerate()
                .map(|(i, p)| (false, i, p.fact.term())),
        );
    for (local, i, t) in rules {
        let (n, steps, out) = conclusion(t);
        if steps > MAX_DEPTH * 2 || n > MAX_DEPTH || !matches!(out, Eq(Prop, ..)) {
            continue;
        }
        for (pattern, rev) in [(&target, false), (&reverse, true)] {
            if !budget.consume_work(1) {
                return None;
            }
            let mut slots = vec![None; n];
            if !match_pattern(out, pattern, n, 0, &mut slots) {
                continue;
            }
            let mut db = Local::new(ctx, budget)?;
            if slots.iter().any(Option::is_none) {
                db.bind_from_equalities(t, &mut slots, budget)?;
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            let mut trial = rec.clone();
            let source = if local {
                trial.use_hypothesis_in(ctx, i)
            } else {
                trial.use_premise_in(ctx, i)
            }
            .ok()?;
            let Some(pf) =
                backchain::apply_with(ctx, source, steps, args.into_iter(), &mut trial, |g, r| {
                    db.guard(g, budget, r, 4)
                })
            else {
                continue;
            };
            let result = if rev {
                trial.prove_symm_in(ctx, pf).ok()?
            } else {
                pf
            };
            *rec = trial;
            return Some(result);
        }
    }
    None
}

fn lift<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    a: &Term<G>,
    b: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let mut direction = |x: &Term<G>, y: &Term<G>| {
        let hyp = ctx.scoped_term(x).ok()?;
        let child = ctx.extend_hypothesis(hyp.clone());
        let output = map_body(&child, y, budget, rec, MAX_DEPTH)?;
        rec.prove_imp_intro(hyp, output).ok()
    };
    let forward = direction(a, b)?;
    let backward = direction(b, a)?;
    rec.prove_prop_eq_from_iff_in(
        ctx,
        ctx.scoped_term(a).ok()?,
        ctx.scoped_term(b).ok()?,
        forward,
        backward,
    )
    .ok()
}

fn map_body<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    target: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !budget.consume_work(1) {
        return None;
    }
    let source = ctx.hypotheses().first()?.term();
    if let Some(eq) = specialize(ctx, source, target, budget, rec) {
        let pf = rec.use_hypothesis_in(ctx, 0).ok()?;
        return rec.prove_eq_mp(eq, pf).ok();
    }
    if matches!((source, target), (Exists(..), Exists(..))) {
        if let Some(pf) = relay::route(ctx, target, budget, rec, depth) {
            return Some(pf);
        }
    }
    descend(ctx, target, budget, rec, depth)
}

fn local_input<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    g: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    if let Some(i) = ctx.hypotheses().iter().position(|h| h.term() == g) {
        return rec.use_hypothesis_in(ctx, i).ok();
    }
    Local::new(ctx, budget)?.guard(g, budget, rec, 5)
}

fn descend<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    target: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 {
        return None;
    }
    let source = ctx.hypotheses().first()?.term();
    if matches!((source, target), (Term::App(..), Term::App(..))) {
        if source.application_spine().0 != target.application_spine().0 {
            if let Some(eq) = chain::atomic(ctx, source, target, budget, rec) {
                let pf = rec.use_hypothesis_in(ctx, 0).ok()?;
                return rec.prove_eq_mp(eq, pf).ok();
            }
        }
        let mut db = Local::new(ctx, budget)?;
        let eq = pack::pointwise_eq::bridge(&mut db, source, target, budget, rec, MAX_DEPTH)?;
        let pf = rec.use_hypothesis_in(ctx, 0).ok()?;
        return rec.prove_eq_mp(eq, pf).ok();
    }
    let mut cut = |sub: &ProofContext<G>,
                   pf: BuiltProof<G>,
                   goal: &Term<G>,
                   rec: &mut ProofReconstructor<'_, G>| {
        let premise = pf.statement().clone();
        let result = map_body(
            &sub.extend_hypothesis(premise.clone()),
            goal,
            budget,
            rec,
            depth - 1,
        )?;
        let imp = rec.prove_imp_intro(premise, result).ok()?;
        rec.prove_imp_elim(imp, pf).ok()
    };
    match (source, target) {
        (Forall(t, _), Forall(u, b)) if t == u => {
            let inner = ctx.extend_binder(t.clone());
            let all = rec.use_hypothesis_in(&inner, 0).ok()?;
            let fact = rec
                .prove_forall_elim(all, inner.scoped_term(&Bound(0)).ok()?)
                .ok()?;
            let body = cut(&inner, fact, b, rec)?;
            rec.prove_forall_intro_in(ctx, t.clone(), body).ok()
        }
        (Imp(p, _), Imp(q, b)) if p == q => {
            let hyp = ctx.scoped_term(p).ok()?;
            let inner = ctx.extend_hypothesis(hyp.clone());
            let rule = rec.use_hypothesis_in(&inner, 1).ok()?;
            let arg = rec.use_hypothesis_in(&inner, 0).ok()?;
            let fact = rec.prove_imp_elim(rule, arg).ok()?;
            let body = cut(&inner, fact, b, rec)?;
            rec.prove_imp_intro(hyp, body).ok()
        }
        (And(p, _), And(q, b)) if p == q => {
            let both = rec.use_hypothesis_in(ctx, 0).ok()?;
            let known = rec.prove_and_left(both.clone()).ok()?;
            let premise = known.statement().clone();
            let inner = ctx.extend_hypothesis(premise.clone());
            let fact = rec.prove_and_right(both).ok()?.weaken_hypotheses(1);
            let right = cut(&inner, fact, b, rec)?;
            let cond = rec.prove_imp_intro(premise, right).ok()?;
            let result = rec.prove_imp_elim(cond, known.clone()).ok()?;
            rec.prove_and_intro(known, result).ok()
        }
        (Exists(t, a), Exists(u, b)) if t == u => {
            let inner = ctx.extend_binder(t.clone());
            let premise = inner.scoped_term(a).ok()?;
            let case = inner.extend_hypothesis(premise.clone());
            let right = map_body(&case, b, budget, rec, depth - 1)?;
            let witness = case.scoped_term(&Bound(0)).ok()?;
            let body = case
                .extend_binder(t.clone())
                .scoped_term(&shift_canonical(1, 1, b))
                .ok()?;
            let ex = rec
                .prove_exists_intro_in(&case, witness, body, right)
                .ok()?;
            let cond = rec.prove_imp_intro(premise, ex).ok()?;
            let original = rec.use_hypothesis_in(ctx, 0).ok()?;
            rec.prove_exists_elim_in(ctx, original, ctx.scoped_term(target).ok()?, cond)
                .ok()
        }
        _ => None,
    }
}
