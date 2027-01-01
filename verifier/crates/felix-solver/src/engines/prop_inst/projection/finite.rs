//! Eliminate an explicitly proved finite case distinction. One branch
//! supplies an equality for the introduced variable. Reuse that equality
//! for all outputs before discharging the alternative.
use super::*;
use crate::engines::patterns::substitution::{build_leibniz_pred, replace_subterm};
use Term::{And, Bound, Eq, Forall, Imp, Or};

pub(super) fn relevant<G: Clone + Ord>(ctx: &ProofContext<G>, goal: &Term<G>) -> bool {
    let Forall(ty, body) = goal else { return false };
    let Imp(guard, _) = body.as_ref() else {
        return false;
    };
    ctx.hypotheses().iter().any(|h|{
        matches!(h.term(), Forall(t,b) if ty==t &&
            matches!(b.as_ref(), Imp(p,q) | Eq(CoreType::Prop,p,q) if p==guard && matches!(q.as_ref(),Or(..))))
    })
}

pub(super) fn solve<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let Forall(ty, body) = goal else {
        return None;
    };
    let Imp(guard, output) = body.as_ref() else {
        return None;
    };
    let binder = ctx.extend_binder(ty.clone());
    let guard_sc = binder.scoped_term(guard).ok()?;
    let ext = binder.extend_hypothesis(guard_sc.clone());
    for (i, h) in ctx.hypotheses().iter().enumerate() {
        let Forall(t, b) = h.term() else {
            continue;
        };
        let (Imp(p, q) | Eq(CoreType::Prop, p, q)) = b.as_ref() else {
            continue;
        };
        if t != ty || p != guard || !matches!(q.as_ref(), Or(..)) {
            continue;
        }
        if !budget.consume_work(1) {
            return None;
        }
        let rule = rec.use_hypothesis_in(&ext, i + 1).ok()?;
        let pf = rec
            .prove_forall_elim(rule, ext.scoped_term(&Bound(0)).ok()?)
            .ok()?;
        let input = rec.use_hypothesis_in(&ext, 0).ok()?;
        let cases = if matches!(b.as_ref(), Imp(..)) {
            rec.prove_imp_elim(pf, input)
        } else {
            rec.prove_eq_mp(pf, input)
        }
        .ok()?;
        if let Some(proof) = branches(&ext, cases, &Bound(0), output, budget, rec, MAX_DEPTH) {
            let implication = rec.prove_imp_intro(guard_sc, proof).ok()?;
            return rec.prove_forall_intro_in(ctx, ty.clone(), implication).ok();
        }
    }
    None
}

pub(super) fn branches<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    choice: BuiltProof<G>,
    subject: &Term<G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !budget.consume_work(1) {
        return None;
    }
    match choice.statement().term() {
        Or(a, b) => {
            let mut branch = |arg: &Term<G>| {
                let scoped = ctx.scoped_term(arg).ok()?;
                let inner = ctx.extend_hypothesis(scoped.clone());
                let fact = rec.use_hypothesis_in(&inner, 0).ok()?;
                let proof = branches(&inner, fact, subject, goal, budget, rec, depth - 1)?;
                rec.prove_imp_intro(scoped, proof).ok()
            };
            let left = branch(a)?;
            let right = branch(b)?;
            rec.prove_or_elim_in(ctx, choice, left, right).ok()
        }
        Eq(CoreType::Set, a, b) if b.as_ref() == subject && a != b => {
            let swap = rec.prove_symm_in(ctx, choice).ok()?;
            branches(ctx, swap, subject, goal, budget, rec, depth - 1)
        }
        Eq(CoreType::Set, a, b) if a.as_ref() == subject => {
            let (target, changed) = replace_subterm(goal, a, b, 0);
            if !changed {
                return None;
            }
            let predicate = build_leibniz_pred(goal, a)?;
            let mut local = Local::projected(ctx, budget)?;
            let pf = instance(&mut local, &target, budget, rec, MAX_DEPTH)?;
            let eq = rec.prove_symm_in(ctx, choice).ok()?;
            rec.prove_subst_eq_in(ctx, pf, eq, &predicate, goal).ok()
        }
        _ => None,
    }
}

fn instance<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !budget.consume_work(1) {
        return None;
    }
    if let And(a, b) = goal {
        let left = instance(local, a, budget, rec, depth - 1)?;
        let right = instance(local, b, budget, rec, depth - 1)?;
        return rec.prove_and_intro(left, right).ok();
    }
    if let Some(pf) = local.guard(goal, budget, rec, 4) {
        return Some(pf);
    }
    if matches!(goal, Term::App(..)) {
        local.import_equations(rec, budget)?;
        return local.input(goal, budget, rec, MAX_DEPTH);
    }
    let Eq(CoreType::Set, a, b) = goal else {
        return None;
    };
    if let Some(pf) = outputs::from_equation(local, goal, budget, rec) {
        return Some(pf);
    }
    local
        .through_image(a, b, budget, rec)
        .or_else(|| local.equal(a, b, budget, rec, MAX_DEPTH))
}

/// A quantified membership condition can itself have a finite
/// characterization. Instantiate both equivalences, then use the same
/// branch eliminator as for an explicit disjunction in the local context.
pub(super) fn from_characterization<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let outer = characterization(ctx, goal, budget, rec)?;
    let Eq(_, _, right) = outer.statement().term() else {
        return None;
    };
    let Forall(CoreType::Set, body) = right.as_ref() else {
        return None;
    };
    let Imp(p, q) = body.as_ref() else {
        return None;
    };
    let binder = ctx.extend_binder(CoreType::Set);
    let hyp = binder.scoped_term(p).ok()?;
    let inner = binder.extend_hypothesis(hyp.clone());
    let eq = characterization(&inner, p, budget, rec)?;
    if !matches!(eq.statement().term(), Eq(_,_,b) if matches!(b.as_ref(),Or(..))) {
        return None;
    }
    let arg = rec.use_hypothesis_in(&inner, 0).ok()?;
    let disj = rec.prove_eq_mp(eq, arg).ok()?;
    let body = branches(&inner, disj, &Bound(0), q, budget, rec, MAX_DEPTH)?;
    let imp = rec.prove_imp_intro(hyp, body).ok()?;
    let rhs = rec.prove_forall_intro_in(ctx, CoreType::Set, imp).ok()?;
    let reverse = rec.prove_symm_in(ctx, outer).ok()?;
    rec.prove_eq_mp(reverse, rhs).ok()
}

fn characterization<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    atom: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    for (i, p) in rec.premises().iter().take(MAX_RULES).enumerate() {
        let (n, steps, out) = conclusion(p.fact.term());
        let Eq(CoreType::Prop, l, _) = out else {
            continue;
        };
        if n != steps || n > MAX_DEPTH {
            continue;
        }
        if !budget.consume_work(1) {
            return None;
        }
        let mut slots = vec![None; n];
        if !match_pattern(l, atom, n, 0, &mut slots) {
            continue;
        }
        let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        let src = rec.use_premise_in(ctx, i).ok()?;
        return backchain::apply_with(ctx, src, steps, args.into_iter(), rec, |_, _| None);
    }
    None
}
