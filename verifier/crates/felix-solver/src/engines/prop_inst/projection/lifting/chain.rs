//! Compose two guarded equivalences, optionally through an intermediate
//! local law. Parameters are constrained by the connected endpoint first.
//! A candidate is usable only after all the instantiated guards replay.
use super::*;
use CoreType::Set;
use Term::App;

pub(super) fn relevant<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> bool {
    let Eq(Prop, _, right) = p.goal.term() else {
        return false;
    };
    if !matches!(right.as_ref(), Forall(..) | Exists(..)) {
        return false;
    }
    let mut atomic = false;
    let mut quantified = false;
    for rule in p.premises.iter().take(MAX_RULES) {
        let (_, _, end) = conclusion(rule.fact.term());
        if let Eq(Prop, l, r) = end {
            if !matches!(l.as_ref(), App(..)) {
                continue;
            }
            atomic |= matches!(r.as_ref(), App(..));
            quantified |=
                std::mem::discriminant(r.as_ref()) == std::mem::discriminant(right.as_ref());
        }
    }
    atomic && quantified
}

pub(super) fn derive<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let ctx = p.ctx;
    let Eq(Prop, a, b) = p.goal.term() else {
        return None;
    };
    let db = Local::projected(ctx, budget)?;
    for (j, r) in p.premises.iter().take(MAX_RULES).enumerate() {
        let (_, _, term) = conclusion(r.fact.term());
        let Eq(Prop, l, y) = term else {
            continue;
        };
        if !matches!(l.as_ref(), App(..))
            || std::mem::discriminant(y.as_ref()) != std::mem::discriminant(b.as_ref())
        {
            continue;
        }
        let Some(rows) = instances(&db, r.fact.term(), None, budget) else {
            continue;
        };
        for args in rows {
            let left = instantiate_many(l, &args);
            let right = instantiate_many(y, &args);
            let mut trial = rec.clone();
            let Some(prefix) = connect(ctx, a, &left, budget, &mut trial) else {
                continue;
            };
            let Some(center) = apply(ctx, j, args, budget, &mut trial) else {
                continue;
            };
            let Some(tail) = lift(ctx, &right, b, budget, &mut trial) else {
                continue;
            };
            let first = trial.prove_trans_in(ctx, prefix, center).ok()?;
            let result = trial.prove_trans_in(ctx, first, tail).ok()?;
            *rec = trial;
            return Some(result);
        }
    }
    None
}
fn connect<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    a: &Term<G>,
    b: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    if matches!(a, App(..)) {
        return atomic(ctx, a, b, budget, rec);
    }
    let mut db = Local::projected(ctx, budget)?;
    for (i, h) in ctx.hypotheses().iter().enumerate() {
        let Eq(Prop, x, y) = h.term() else {
            continue;
        };
        if std::mem::discriminant(a) != std::mem::discriminant(x.as_ref())
            || !db.compatible(y, b, MAX_DEPTH)
        {
            continue;
        }
        let mut trial = rec.clone();
        let Some(l) = lift(ctx, a, x, budget, &mut trial) else {
            continue;
        };
        let m = trial.use_hypothesis_in(ctx, i).ok()?;
        let lm = trial.prove_trans_in(ctx, l, m).ok()?;
        let r = db.congruence(y, b, &mut trial)?;
        let result = trial.prove_trans_in(ctx, lm, r).ok()?;
        *rec = trial;
        return Some(result);
    }
    None
}

pub(super) fn atomic<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    a: &Term<G>,
    b: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let mut db = Local::projected(ctx, budget)?;
    for (i, p) in rec.premises().iter().enumerate().take(MAX_RULES) {
        let (_, _, t) = conclusion(p.fact.term());
        let Eq(Prop, l, r) = t else {
            continue;
        };
        if !matches!((l.as_ref(), r.as_ref()), (App(..), App(..))) {
            continue;
        }
        for (from, to, rev) in [(a, b, false), (b, a, true)] {
            if l.application_spine().0 != from.application_spine().0
                || r.application_spine().0 != to.application_spine().0
            {
                continue;
            }
            let Some(rows) = instances(&db, p.fact.term(), Some((l, from, 0)), budget) else {
                continue;
            };
            for args in rows {
                let rhs = instantiate_many(r, &args);
                if !db.compatible(&rhs, to, MAX_DEPTH) {
                    continue;
                }
                let mut trial = rec.clone();
                let Some(first) = apply(ctx, i, args, budget, &mut trial) else {
                    continue;
                };
                let congr = db.congruence(&rhs, to, &mut trial)?;
                let result = trial.prove_trans_in(ctx, first, congr).ok()?;
                let result = if rev {
                    trial.prove_symm_in(ctx, result).ok()?
                } else {
                    result
                };
                *rec = trial;
                return Some(result);
            }
        }
    }
    None
}
fn instances<G: Clone + Ord>(
    db: &Local<'_, G>,
    rule: &Term<G>,
    bind: Option<(&Term<G>, &Term<G>, usize)>,
    budget: &mut BudgetTracker,
) -> Option<Vec<Vec<Term<G>>>> {
    let (types, mut t) = strip_foralls(rule);
    if types.len() > MAX_RULES || types.iter().any(|ty| ty != &Set) {
        return None;
    }
    let mut slots = vec![None; types.len()];
    if let Some((lhs, goal, extra)) = bind {
        if extra > MAX_DEPTH {
            return None;
        }
        slots.resize(types.len() + extra, None);
        if !match_pattern(lhs, goal, slots.len(), 0, &mut slots) {
            return None;
        }
        slots.truncate(types.len());
    }
    let mut guards = Vec::new();
    while let Imp(g, b) = t {
        if guards.len() >= MAX_RULES {
            return None;
        }
        guards.push(g.as_ref());
        t = b;
    }
    Some(
        pack::inputs::candidates(db, &guards, slots, budget)?
            .into_iter()
            .filter_map(|r| r.into_iter().collect())
            .collect(),
    )
}
fn apply<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    index: usize,
    args: Vec<Term<G>>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let rule = rec.use_premise_in(ctx, index).ok()?;
    let steps = conclusion(rule.statement().term()).1;
    if !budget.consume_work(steps) {
        return None;
    }
    let mut db = Local::projected(ctx, budget)?;
    backchain::apply_with(ctx, rule, steps, args.into_iter(), rec, |g, r| {
        db.guard(g, budget, r, 4)
    })
}

/// Prove an existential antecedent from a concrete local instance, then
/// eliminate the universal on the other side of the equivalence. The new
/// witness is independently checked against every conjunct of the body.
pub(in super::super) fn yields_witness<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> bool {
    matches!(p.goal.term(), Exists(..))
        && p.premises.iter().take(MAX_RULES).any(|r| {
            matches!(conclusion(r.fact.term()).2,Eq(Prop,a,b)
            if matches!(a.as_ref(),Exists(..)) && matches!(b.as_ref(),Forall(..)) &&
               matches!(conclusion(b).2,Exists(..)))
        })
}

pub(in super::super) fn eliminate<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let ctx = p.ctx;
    let goal = p.goal.term();
    let db = Local::projected(ctx, budget)?;
    for (i, rule) in p.premises.iter().take(MAX_RULES).enumerate() {
        let Eq(Prop, l, r) = conclusion(rule.fact.term()).2 else {
            continue;
        };
        if !matches!(l.as_ref(), Exists(..)) || !matches!(r.as_ref(), Forall(..)) {
            continue;
        }
        let (extra, _, end) = conclusion(r);
        let Some(opts) = instances(&db, rule.fact.term(), Some((end, goal, extra)), budget) else {
            continue;
        };
        for args in opts {
            let rhs = instantiate_many(r, &args);
            let (n, steps, out) = conclusion(&rhs);
            if steps > 2 * MAX_DEPTH || n > MAX_DEPTH || !budget.consume_work(steps) {
                continue;
            }
            let mut slots = vec![None; n];
            if !match_pattern(out, goal, n, 0, &mut slots) {
                continue;
            }
            let Some(values) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            let mut trial = rec.clone();
            let Some(eq) = apply(ctx, i, args, budget, &mut trial) else {
                continue;
            };
            let Eq(_, left, _) = eq.statement().term() else {
                continue;
            };
            let Some(initial) = introduce(ctx, left, budget, &mut trial) else {
                continue;
            };
            let all = trial.prove_eq_mp(eq, initial).ok()?;
            let mut local = Local::projected(ctx, budget)?;
            if let Some(done) =
                backchain::apply_with(ctx, all, steps, values.into_iter(), &mut trial, |g, r| {
                    local.guard(g, budget, r, MAX_DEPTH)
                })
            {
                *rec = trial;
                return Some(done);
            }
        }
    }
    None
}
fn introduce<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    left: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let Exists(Set, body) = left else {
        return None;
    };
    let mut local = Local::projected(ctx, budget)?;
    for pattern in backchain::quantified::conjuncts(body)?.into_iter().rev() {
        if !matches!(pattern, App(..)) {
            continue;
        }
        for fact in ctx
            .hypotheses()
            .iter()
            .flat_map(|h| backchain::quantified::conjuncts(h.term()).unwrap_or_default())
        {
            if !matches!(fact, App(..))
                || pattern.application_spine().0 != fact.application_spine().0
            {
                continue;
            }
            if !budget.consume_work(1) {
                return None;
            }
            let mut slots = [None];
            if !match_pattern(pattern, fact, 1, 0, &mut slots) {
                continue;
            }
            let [Some(x)] = slots else {
                continue;
            };
            let target = felix_core::instantiate_canonical(&x, body);
            let mut trial = rec.clone();
            let Some(pf) = local.guard(&target, budget, &mut trial, MAX_DEPTH) else {
                local.discard_cache();
                continue;
            };
            let hint = ctx.extend_binder(Set).scoped_term(body).ok()?;
            let done = trial
                .prove_exists_intro_in(ctx, ctx.scoped_term(&x).ok()?, hint, pf)
                .ok()?;
            *rec = trial;
            return Some(done);
        }
    }
    None
}
