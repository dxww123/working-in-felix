//! Align a guarded theorem with an expression written in terms of local
//! definitions. Normalization returns equality proofs and is only used
//! when a rigid head or a contrapositive selects a candidate theorem.
use super::*;
mod conversion;
mod forward;
mod normalize;

fn negative<G>(mut t: &Term<G>) -> Option<&Term<G>> {
    while let Term::Forall(_, b) | Term::Imp(_, b) = t {
        if let Term::Imp(a, body) = t {
            if let Term::Not(x) = a.as_ref() {
                if matches!(body.as_ref(), Term::And(..))
                    && matches!(x.as_ref(), Term::Eq(CoreType::Set, ..))
                {
                    return Some(x);
                }
            }
        }
        t = b;
    }
    None
}

pub(in super::super) fn relevant<G: Clone + Ord>(problem: &SolverProblem<'_, G>) -> bool {
    let goal = problem.goal.term();
    let contra = negative(goal).is_some();
    let equation = matches!(goal, Term::Forall(..))
        && matches!(conclusion(goal).2, Term::Eq(CoreType::Set, ..));
    if equation && conversion::relevant(problem.ctx, goal) {
        return true;
    }
    if !contra && !equation && !matches!(goal, Term::App(..)) {
        return false;
    }
    let mut law = false;
    let mut definition = false;
    for p in problem.premises.iter().take(MAX_RULES) {
        let (n, steps, end) = conclusion(p.fact.term());
        if n == 0 || steps > 2 * MAX_DEPTH {
            continue;
        }
        if matches!(end,Term::Eq(CoreType::Set,l,_) if matches!(l.as_ref(),Term::App(..))) {
            definition = true;
        }
        if equation
            && matches!(end,Term::Eq(CoreType::Prop,_,r) if matches!(r.as_ref(),Term::And(..)))
        {
            law = true;
        }
        if steps <= n {
            continue;
        }
        if contra && matches!(end, Term::Eq(CoreType::Set, ..)) {
            let mut t = p.fact.term();
            while let Term::Forall(_, b) | Term::Imp(_, b) = t {
                if matches!(t,Term::Imp(a,_) if matches!(a.as_ref(),Term::Imp(_,x) if matches!(x.as_ref(),Term::Not(..))))
                {
                    law = true;
                }
                t = b;
            }
        }
        if !contra
            && matches!(end, Term::App(..))
            && end.application_spine().0 == goal.application_spine().0
            && end != goal
        {
            law = true;
        }
    }
    law && definition
        && problem
            .ctx
            .hypotheses()
            .iter()
            .any(|h| matches!(h.term(), Term::Forall(..)))
}

pub(in super::super) fn derive<G: Clone + Ord>(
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
        Term::Forall(ty, b) => {
            let child = ctx.extend_binder(ty.clone());
            let pf = derive(&child, b, budget, rec, depth - 1)?;
            rec.prove_forall_intro_in(ctx, ty.clone(), pf).ok()
        }
        Term::Imp(a, b) => {
            let hyp = ctx.scoped_term(a).ok()?;
            let child = ctx.extend_hypothesis(hyp.clone());
            let pf = derive(&child, b, budget, rec, depth - 1)?;
            rec.prove_imp_intro(hyp, pf).ok()
        }
        Term::Eq(CoreType::Set, a, b) => forward::solve(ctx, a, b, budget, rec)
            .or_else(|| conversion::solve(ctx, a, b, budget, rec)),
        Term::And(..) => {
            let Term::Not(target) = ctx.hypotheses().first()?.term() else {
                return None;
            };
            let Term::Eq(CoreType::Set, a, b) = target.as_ref() else {
                return None;
            };
            let neg = Term::Not(Arc::new(goal.clone()));
            let child = ctx.extend_hypothesis(ctx.scoped_term(&neg).ok()?);
            let mut local = Local::new(&child, budget)?;
            let mut normal = normalize::Expansion::new(&mut local, rec);
            let left = normal.expand(a, budget, rec, MAX_DEPTH * 2)?;
            let right = normal.expand(b, budget, rec, MAX_DEPTH * 2)?;
            let (Term::Eq(_, _, x), Term::Eq(_, _, y)) =
                (left.statement().term(), right.statement().term())
            else {
                return None;
            };
            let rule = Term::Eq(CoreType::Set, x.clone(), y.clone());
            let mid = apply(&mut local, &rule, budget, rec)?;
            let first = rec.prove_trans_in(&child, left, mid).ok()?;
            let last = rec.prove_symm_in(&child, right).ok()?;
            let eq = rec.prove_trans_in(&child, first, last).ok()?;
            let not_eq = rec.use_hypothesis_in(&child, 1).ok()?;
            let contradiction = rec.prove_not_elim_in(&child, eq, not_eq).ok()?;
            rec.prove_by_contradiction_in(ctx, &ctx.scoped_term(goal).ok()?, contradiction)
                .ok()
        }
        Term::App(..) => {
            let mut local = Local::new(ctx, budget)?;
            let mut normal = normalize::Expansion::new(&mut local, rec);
            let conv = normal.expand(goal, budget, rec, MAX_DEPTH * 2)?;
            let Term::Eq(_, _, t) = conv.statement().term() else {
                return None;
            };
            if t.as_ref() == goal {
                return None;
            }
            let theorem = apply(&mut local, t, budget, rec)?;
            let reverse = rec.prove_symm_in(ctx, conv).ok()?;
            rec.prove_eq_mp(reverse, theorem).ok()
        }
        _ => None,
    }
}

fn apply<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let ctx = local.ctx;
    for (i, p) in rec.premises().iter().enumerate().take(MAX_RULES) {
        let (n, steps, out) = conclusion(p.fact.term());
        if n > MAX_DEPTH || steps > MAX_DEPTH * 2 {
            continue;
        }
        if !budget.consume_work(1) {
            return None;
        }
        let mut slots = vec![None; n];
        if !match_pattern(out, goal, n, 0, &mut slots) {
            continue;
        }
        if slots.iter().any(Option::is_none) {
            local.bind_from_atoms(p.fact.term(), &mut slots, budget)?;
        }
        let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        let mut trial = rec.clone();
        let source = trial.use_premise_in(ctx, i).ok()?;
        if let Some(pf) =
            backchain::apply_with(ctx, source, steps, args.into_iter(), &mut trial, |g, r| {
                local.guard(g, budget, r, 4).or_else(|| exclude(ctx, g, r))
            })
        {
            *rec = trial;
            return Some(pf);
        }
        local.discard_cache();
    }
    None
}

/// A negative conjunction entails that either conjunct rules out the other.
fn exclude<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let Term::Imp(a, tail) = goal else {
        return None;
    };
    let Term::Not(b) = tail.as_ref() else {
        return None;
    };
    let neg = Term::Not(Arc::new(Term::And(a.clone(), b.clone())));
    let i = ctx.hypotheses().iter().position(|h| h.term() == &neg)?;
    let x = ctx.scoped_term(a).ok()?;
    let y = ctx.scoped_term(b).ok()?;
    let one = ctx.extend_hypothesis(x.clone());
    let two = one.extend_hypothesis(y.clone());
    let l = rec.use_hypothesis_in(&two, 1).ok()?;
    let r = rec.use_hypothesis_in(&two, 0).ok()?;
    let both = rec.prove_and_intro(l, r).ok()?;
    let excluded = rec.use_hypothesis_in(&two, i + 2).ok()?;
    let contra = rec.prove_not_elim_in(&two, both, excluded).ok()?;
    let n = rec.prove_not_intro_in(&one, y, contra).ok()?;
    rec.prove_imp_intro(x, n).ok()
}
