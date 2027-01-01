//! Lift a local inclusion through a predicate defined by an existential.
//! Open the source and reuse that witness for the target, checking each
//! target condition against the projections or a supplied inclusion law.
use super::*;
use felix_core::shift_canonical;
use CoreType::{Prop, Set};
use Term::{And, App, Bound, Eq, Exists, Forall, Imp, Intrinsic};
#[cfg(test)]
mod tests;

fn member<G>(t: &Term<G>) -> bool {
    let App(f, _) = t else { return false };
    matches!(f.as_ref(),App(h,_) if matches!(h.as_ref(),Intrinsic(CoreIntrinsicTag::Member)))
}

// A single local alias may hide the constructor named in the membership
// law. This is only a prefilter. Both conversions need explicit equality.
fn exposes<G: Clone + Ord>(ctx: &ProofContext<G>, t: &Term<G>, ctor: &Term<G>) -> bool {
    let direct = |x: &Term<G>| matches!(x,App(f,_) if f.as_ref()==ctor);
    direct(t)
        || ctx.hypotheses().iter().any(|h| {
            let Eq(Set, x, y) = h.term() else {
                return false;
            };
            (x.as_ref() == t && direct(y)) || (y.as_ref() == t && direct(x))
        })
}

pub(in super::super) fn relevant<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> bool {
    let App(f, to) = p.goal.term() else {
        return false;
    };
    let App(rel, from) = f.as_ref() else {
        return false;
    };
    if !matches!(rel.as_ref(), Term::Global(_))
        || p.premises.len() > MAX_RULES
        || p.ctx.hypotheses().len() > 96
    {
        return false;
    }
    let mut constructor = None;
    let mut inclusion = false;
    for pr in p.premises {
        let (n, steps, tail) = conclusion(pr.fact.term());
        if n != steps || n > MAX_DEPTH {
            continue;
        }
        let Eq(Prop, l, r) = tail else { continue };
        if constructor.is_none()
            && matches!(r.as_ref(),Exists(Set,b) if matches!(b.as_ref(),And(..)))
            && member(l)
        {
            let App(_, set) = l.as_ref() else { continue };
            let App(head, _) = set.as_ref() else { continue };
            if matches!(head.as_ref(), Term::Global(_) | Intrinsic(_)) {
                constructor = Some(head.as_ref());
            }
        }
        if matches!(r.as_ref(),Forall(Set,b) if matches!(b.as_ref(),Imp(x,y) if member(x)&&member(y)))
            && l.application_spine().0 == rel.as_ref()
        {
            inclusion = true;
        }
    }
    inclusion
        && constructor.is_some_and(|op| exposes(p.ctx, from, op) && exposes(p.ctx, to, op))
        && p.ctx
            .hypotheses()
            .iter()
            .any(|h| matches!(h.term(),App(g,_) if matches!(g.as_ref(),App(k,_) if k==rel)))
}

pub(in super::super) fn derive<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let ctx = p.ctx;
    let goal = p.goal.term();
    b.consume_work(ctx.hypotheses().len() + p.premises.len())
        .then_some(())?;
    let mut db = Local::projected(ctx, b)?;
    let law = db.characterization_where(goal, b, r, |t| matches!(t, Forall(Set, _)))?;
    let Eq(Prop, left, right) = law.statement().term() else {
        return None;
    };
    let Forall(Set, arrow) = right.as_ref() else {
        return None;
    };
    let Imp(input, out) = arrow.as_ref() else {
        return None;
    };
    if left.as_ref() != goal || !member(input) || !member(out) {
        return None;
    }
    let scope = ctx.extend_binder(Set);
    let premise = scope.scoped_term(input).ok()?;
    let child = scope.extend_hypothesis(premise.clone());
    b.consume_work(child.hypotheses().len()).then_some(())?;
    let mut local = Local::projected(&child, b)?;
    let accepts = |t: &Term<G>| matches!(t,Exists(Set,body) if matches!(body.as_ref(),And(..)));
    let source = local.characterization_where(input, b, r, accepts)?;
    let target = local.characterization_where(out, b, r, accepts)?;
    let Eq(Prop, x, _) = source.statement().term() else {
        return None;
    };
    let known = local.known(x, r)?;
    let exists = r.prove_eq_mp(source, known).ok()?;
    let Eq(Prop, y, desired) = target.statement().term() else {
        return None;
    };
    let mapped = map(&child, exists, desired, b, r)?;
    let change = local.congruence(y, out, r)?;
    let back = r.prove_symm_in(&child, target).ok()?;
    let fact = r.prove_eq_mp(back, mapped).ok()?;
    let pf = r.prove_eq_mp(change, fact).ok()?;
    let arrow = r.prove_imp_intro(premise, pf).ok()?;
    let forall = r.prove_forall_intro_in(ctx, Set, arrow).ok()?;
    let back = r.prove_symm_in(ctx, law).ok()?;
    r.prove_eq_mp(back, forall).ok()
}

fn map<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    source: BuiltProof<G>,
    goal: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let Exists(Set, body) = source.statement().term() else {
        return None;
    };
    let Exists(Set, out) = goal else { return None };
    let scope = ctx.extend_binder(Set);
    let premise = scope.scoped_term(body).ok()?;
    let branch = scope.extend_hypothesis(premise.clone());
    b.consume_work(branch.hypotheses().len()).then_some(())?;
    let mut db = Local::projected(&branch, b)?;
    let pf = prove(&mut db, out, b, r, MAX_DEPTH)?;
    let witness = branch.scoped_term(&Bound(0)).ok()?;
    let under = branch
        .extend_binder(Set)
        .scoped_term(&shift_canonical(1, 1, out))
        .ok()?;
    let rebuilt = r.prove_exists_intro_in(&branch, witness, under, pf).ok()?;
    let arrow = r.prove_imp_intro(premise, rebuilt).ok()?;
    r.prove_exists_elim_in(ctx, source, ctx.scoped_term(goal).ok()?, arrow)
        .ok()
}

fn prove<G: Clone + Ord>(
    db: &mut Local<'_, G>,
    t: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !b.consume_work(1) {
        return None;
    }
    if let And(x, y) = t {
        let left = prove(db, x, b, r, depth - 1)?;
        let right = prove(db, y, b, r, depth - 1)?;
        return r.prove_and_intro(left, right).ok();
    }
    db.known(t, r).or_else(|| db.through_inclusion(t, b, r))
}
