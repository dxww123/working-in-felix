//! Build a predicate defined by a conjunction including a universal property.
//! A prior instance may supply shared fields. Its other fields cannot be reused.
use super::*;
#[cfg(test)]
mod tests;
use CoreType::{Prop, Set};
use Term::{And, App, Eq, Forall, Imp};

pub(in super::super) fn try_prove<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
    work: &mut usize,
) -> Option<BuiltProof<G>> {
    if !matches!(p.goal.term(), App(..))
        || p.premises.len() > MAX_RULES
        || p.ctx.hypotheses().len() > 112
    {
        return None;
    }
    let (head, params) = p.goal.term().application_spine();
    if !(2..=MAX_DEPTH).contains(&params.len())
        || !p
            .ctx
            .hypotheses()
            .iter()
            .take(MAX_DEPTH)
            .any(|h| matches!(h.term(), Forall(..)))
    {
        return None;
    }
    let (ix, n, defn) = p.premises.iter().enumerate().find_map(|(i, pr)| {
        let (n, steps, t) = conclusion(pr.fact.term());
        let Eq(Prop, l, r) = t else { return None };
        if steps != n
            || n != params.len()
            || l.application_spine().0 != head
            || !matches!(r.as_ref(), And(..))
        {
            return None;
        }
        let parts = backchain::conjuncts(r)?;
        (parts.iter().any(|t| matches!(t, Forall(..)))
            && parts.iter().any(|t| matches!(t, Eq(Set, ..))))
        .then_some((i, n, l))
    })?;
    attempt(b, r, work, |b, r| {
        let ctx = p.ctx;
        b.consume_work(ctx.hypotheses().len() + p.premises.len())
            .then_some(())?;
        let mut db = Local::projected(ctx, b)?;
        let apply = |fact: BuiltProof<G>, r: &mut ProofReconstructor<'_, G>| {
            let mut slots = vec![None; n];
            if !match_pattern(defn, fact.statement().term(), n, 0, &mut slots) {
                return None;
            }
            let mut rule = r.use_premise_in(ctx, ix).ok()?;
            for a in slots {
                rule = r.prove_forall_elim(rule, ctx.scoped_term(&a?).ok()?).ok()?;
            }
            r.prove_eq_mp(rule, fact).ok()
        };
        let mut out = r.use_premise_in(ctx, ix).ok()?;
        let mut slots = vec![None; n];
        if !match_pattern(defn, p.goal.term(), n, 0, &mut slots) {
            return None;
        }
        for a in slots {
            out = r.prove_forall_elim(out, ctx.scoped_term(&a?).ok()?).ok()?;
        }
        let Eq(Prop, _, wanted) = out.statement().term() else {
            return None;
        };
        let mut sources = vec![];
        for (i, h) in ctx.hypotheses().iter().enumerate() {
            let Forall(Set, body) = h.term() else {
                continue;
            };
            let Imp(g, fields) = body.as_ref() else {
                continue;
            };
            if !matches!(fields.as_ref(), And(..)) {
                continue;
            }
            b.consume_work(1).then_some(())?;
            for part in backchain::conjuncts(fields)? {
                let (op, args) = part.application_spine();
                if op != head || args.len() != params.len() {
                    continue;
                }
                let mut slot = [None];
                if !match_pattern(args[0], params[0], 1, 0, &mut slot) {
                    continue;
                }
                let [Some(arg)] = slot else { continue };
                let guard = felix_core::instantiate_canonical(&arg, g);
                let Some(pf) = db.known(&guard, r) else {
                    continue;
                };
                let src = r.use_hypothesis_in(ctx, i).ok()?;
                let step = r.prove_forall_elim(src, ctx.scoped_term(&arg).ok()?).ok()?;
                let full = r.prove_imp_elim(step, pf).ok()?;
                let needle = felix_core::instantiate_canonical(&arg, part);
                let instance = backchain::project(ctx, full, &needle, r)?;
                b.consume_work(n + 4).then_some(())?;
                sources.push(apply(instance, r)?);
                break;
            }
            if sources.len() >= 4 {
                break;
            }
        }
        if sources.is_empty() {
            return None;
        }
        let pf = fields(&mut db, wanted, &sources, b, r, MAX_DEPTH)?;
        let back = r.prove_symm_in(ctx, out).ok()?;
        r.prove_eq_mp(back, pf).ok()
    })
}

fn fields<G: Clone + Ord>(
    db: &mut Local<'_, G>,
    goal: &Term<G>,
    sources: &[BuiltProof<G>],
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !b.consume_work(1) {
        return None;
    }
    if let And(l, t) = goal {
        let a = fields(db, l, sources, b, r, depth - 1)?;
        let c = fields(db, t, sources, b, r, depth - 1)?;
        return r.prove_and_intro(a, c).ok();
    }
    if let Some(pf) = db.known(goal, r) {
        return Some(pf);
    }
    let ctx = db.ctx;
    for src in sources {
        b.consume_work(1).then_some(())?;
        for t in backchain::conjuncts(src.statement().term())? {
            if t == goal {
                return backchain::project(ctx, src.clone(), t, r);
            }
            if matches!(goal, App(..)) && db.compatible(t, goal, MAX_DEPTH) {
                let part = backchain::project(ctx, src.clone(), t, r)?;
                let eq = db.congruence(t, goal, r)?;
                return r.prove_eq_mp(eq, part).ok();
            }
        }
    }
    if !matches!(goal, App(..)) {
        return None;
    }
    for i in 0..r.premises().len() {
        let (n, steps, out) = conclusion(r.premises()[i].fact.term());
        if n > MAX_DEPTH || steps > MAX_DEPTH * 2 || steps == n || !matches!(out, And(..)) {
            continue;
        }
        b.consume_work(1).then_some(())?;
        let args = backchain::conjuncts(out)?.into_iter().find_map(|part| {
            let mut slots = vec![None; n];
            if !match_pattern(part, goal, n, 0, &mut slots) {
                return None;
            }
            slots.into_iter().collect::<Option<Vec<_>>>()
        });
        let Some(args) = args else { continue };
        b.consume_work(steps + 2).then_some(())?;
        let pr = r.use_premise_in(ctx, i).ok()?;
        let full =
            backchain::apply_with(ctx, pr, steps, args.into_iter(), r, |g, r| db.known(g, r))?;
        return backchain::project(ctx, full, goal, r);
    }
    None
}
