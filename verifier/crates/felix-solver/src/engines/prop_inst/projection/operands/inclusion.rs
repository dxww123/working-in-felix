//! Eliminate an inclusion-like predicate using its supplied definition.
//! For R(A,B) ↔ ∀x. P(x,A) → P(x,B), match both observations to fix A,
//! B and x. The predicate R may itself be the result of a guarded rule.
use super::*;

fn definition<G>(p: &Term<G>) -> Option<(&Term<G>, &Term<G>, &Term<G>)> {
    let (n, steps, t) = conclusion(p);
    if n == 0 || n != steps || n > MAX_DEPTH {
        return None;
    }
    let Term::Eq(CoreType::Prop, left, right) = t else {
        return None;
    };
    let Term::Forall(_, body) = right.as_ref() else {
        return None;
    };
    let Term::Imp(a, b) = body.as_ref() else {
        return None;
    };
    if !matches!((a.as_ref(), b.as_ref()), (Term::App(..), Term::App(..))) {
        return None;
    }
    Some((left, a, b))
}

pub(super) fn relevant<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> bool {
    if !matches!(p.goal.term(), Term::App(..)) {
        return false;
    }
    p.premises.iter().take(MAX_RULES).any(|law| {
        let Some((left, _, to)) = definition(law.fact.term()) else {
            return false;
        };
        to.application_spine().0 == p.goal.term().application_spine().0
            && p.premises.iter().take(MAX_RULES).any(|q| {
                let (n, k, t) = conclusion(q.fact.term());
                k > n
                    && matches!(t, Term::App(..))
                    && t.application_spine().0 == left.application_spine().0
            })
    })
}

pub(super) fn derive<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let mut local = Local::new(p.ctx, budget)?;
    transport(&mut local, p.goal.term(), budget, rec, true)
}

pub(super) fn local<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    target: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    if !matches!(target, Term::App(..))
        || !rec.premises().iter().take(MAX_RULES).any(|p| {
            definition(p.fact.term())
                .is_some_and(|(_, _, to)| to.application_spine().0 == target.application_spine().0)
        })
    {
        return None;
    }
    transport(local, target, budget, rec, false)
}

fn transport<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    target: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    allow_rules: bool,
) -> Option<BuiltProof<G>> {
    let ctx = local.ctx;
    let facts = joint::atoms(ctx);
    for (i, law) in rec.premises().iter().enumerate().take(MAX_RULES) {
        let Some((left, from, to)) = definition(law.fact.term()) else {
            continue;
        };
        let n = conclusion(law.fact.term()).0;
        let mut slots = vec![None; n + 1];
        if !match_pattern(to, target, n + 1, 0, &mut slots) {
            continue;
        }
        for &fact in &facts {
            if !matches!(fact, Term::App(..))
                || fact.application_spine().0 != from.application_spine().0
            {
                continue;
            }
            if !budget.consume_work(1) {
                return None;
            }
            let mut next = slots.clone();
            if !match_pattern(from, fact, n + 1, 0, &mut next) {
                continue;
            }
            let Some(mut args) = next.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            let subject = args.pop()?;
            let goal = instantiate_many(left, &args);
            let mut trial = rec.clone();
            let known = local.known(&goal, &mut trial).or_else(|| {
                if !allow_rules {
                    return None;
                }
                apply(local, &goal, budget, &mut trial)
            });
            let Some(known) = known else {
                local.discard_cache();
                continue;
            };
            let rule = trial.use_premise_in(ctx, i).ok()?;
            let eq =
                backchain::apply_with(ctx, rule, n, args.into_iter(), &mut trial, |_, _| None)?;
            let universal = trial.prove_eq_mp(eq, known).ok()?;
            let arrow = trial
                .prove_forall_elim(universal, ctx.scoped_term(&subject).ok()?)
                .ok()?;
            let input = local.known(fact, &mut trial)?;
            let pf = trial.prove_imp_elim(arrow, input).ok()?;
            *rec = trial;
            return Some(pf);
        }
    }
    None
}

fn apply<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let ctx = local.ctx;
    for (i, p) in rec.premises().iter().enumerate().take(MAX_RULES) {
        let (n, steps, t) = conclusion(p.fact.term());
        if n > MAX_DEPTH || steps > 2 * MAX_DEPTH || !matches!(t, Term::App(..)) {
            continue;
        }
        if !budget.consume_work(1) {
            return None;
        }
        let mut slots = vec![None; n];
        if !match_pattern(t, goal, n, 0, &mut slots) {
            continue;
        }
        let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        let mut trial = rec.clone();
        let theorem = trial.use_premise_in(ctx, i).ok()?;
        if let Some(pf) =
            backchain::apply_with(ctx, theorem, steps, args.into_iter(), &mut trial, |g, r| {
                local.known(g, r).or_else(|| reflexive(ctx, g, budget, r))
            })
        {
            *rec = trial;
            return Some(pf);
        }
        local.discard_cache();
    }
    None
}

fn reflexive<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    for (i, p) in rec.premises().iter().enumerate().take(MAX_RULES) {
        let Some((left, _, _)) = definition(p.fact.term()) else {
            continue;
        };
        if !budget.consume_work(1) {
            return None;
        }
        let n = conclusion(p.fact.term()).0;
        let mut slots = vec![None; n];
        if !match_pattern(left, goal, n, 0, &mut slots) {
            continue;
        }
        let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        let src = rec.use_premise_in(ctx, i).ok()?;
        let eq = backchain::apply_with(ctx, src, n, args.into_iter(), rec, |_, _| None)?;
        let Term::Eq(_, _, rhs) = eq.statement().term() else {
            return None;
        };
        let Term::Forall(ty, t) = rhs.as_ref() else {
            return None;
        };
        let Term::Imp(a, b) = t.as_ref() else {
            return None;
        };
        if a != b {
            continue;
        }
        let scope = ctx.extend_binder(ty.clone());
        let hyp = scope.scoped_term(a).ok()?;
        let proof = rec
            .use_hypothesis_in(&scope.extend_hypothesis(hyp.clone()), 0)
            .ok()?;
        let arrow = rec.prove_imp_intro(hyp, proof).ok()?;
        let universal = rec.prove_forall_intro_in(ctx, ty.clone(), arrow).ok()?;
        let converse = rec.prove_symm_in(ctx, eq).ok()?;
        return rec.prove_eq_mp(converse, universal).ok();
    }
    None
}
