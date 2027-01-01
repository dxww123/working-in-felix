//! Evaluate a named record's projected operation at an ordered pair.
//! Contract its graph law only after checking the domain. Equalities
//! used inside the resulting lambda must be independent of that binder.
use super::*;
use CoreType::Set;
#[cfg(test)]
mod tests;
use Term::{App, Eq, Intrinsic, Lam};

struct Call<'a, G> {
    apply: &'a Term<G>,
    field: &'a Term<G>,
    name: &'a Term<G>,
    arg: &'a Term<G>,
}
fn call<'a, G>(l: &'a Term<G>, right: &Term<G>) -> Option<Call<'a, G>> {
    if !matches!(right,App(_,f) if matches!(f.as_ref(),Lam(Set,_))) {
        return None;
    }
    let App(operator, arg) = l else {
        return None;
    };
    let App(apply, projection) = operator.as_ref() else {
        return None;
    };
    let App(field, name) = projection.as_ref() else {
        return None;
    };
    let App(f, _) = arg.as_ref() else {
        return None;
    };
    if !matches!(f.as_ref(),App(pair,_) if matches!(pair.as_ref(),Intrinsic(CoreIntrinsicTag::OrderedPair)))
    {
        return None;
    }
    Some(Call {
        apply,
        field,
        name,
        arg,
    })
}

pub(super) fn relevant<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> bool {
    let Eq(Set, l, t) = p.goal.term() else {
        return false;
    };
    if p.premises.len() > MAX_RULES || p.ctx.hypotheses().len() > 96 {
        return false;
    }
    let Some(c) = call(l, t).or_else(|| call(t, l)) else {
        return false;
    };
    p.ctx.hypotheses().iter().any(
        |h| matches!(h.term(), Eq(Set,x,y) if x.as_ref()==c.name && matches!(y.as_ref(),App(..))),
    ) && p.premises.iter().any(|pr| {
        let Eq(Set, l, r) = conclusion(pr.fact.term()).2 else {
            return false;
        };
        matches!(l.as_ref(), App(f, _) if f.as_ref()==c.field)
            && matches!(r.as_ref(), Term::Bound(_))
    })
}

fn rhs<G>(pf: &BuiltProof<G>) -> Option<&Term<G>> {
    let Eq(Set, _, result) = pf.statement().term() else {
        return None;
    };
    Some(result)
}
pub(super) fn derive<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let Eq(Set, l, t) = p.goal.term() else {
        return None;
    };
    let (c, flip) = if let Some(c) = call(l, t) {
        (c, false)
    } else {
        (call(t, l)?, true)
    };
    b.consume_work(1).then_some(())?;
    let ctx = p.ctx;
    let mut local = Local::projected(ctx, b)?;
    let def = local.direct(c.name, r)?;
    let body = local.apply(rhs(&def)?, b, r, true)?;
    if prop_term_size_bounded(rhs(&body)?, 4096) > 4096 {
        return None;
    }
    let expanded = r.prove_trans_in(ctx, def, body).ok()?;
    let proj = Term::app(c.field.clone(), rhs(&expanded)?.clone());
    let field = local.apply(&proj, b, r, true)?;
    let refl = r.prove_refl(&ctx.scoped_term(c.field).ok()?).ok()?;
    let projection = r.prove_cong_app(refl, expanded).ok()?;
    let op = r.prove_trans_in(ctx, projection, field).ok()?;
    let at = Term::app(Term::app(c.apply.clone(), rhs(&op)?.clone()), c.arg.clone());
    let value = local.apply(&at, b, r, true)?;
    let refl = r.prove_refl(&ctx.scoped_term(c.apply).ok()?).ok()?;
    let left = r.prove_cong_app(refl, op).ok()?;
    let arg = r.prove_refl(&ctx.scoped_term(c.arg).ok()?).ok()?;
    let left = r.prove_cong_app(left, arg).ok()?;
    let mut proof = r.prove_trans_in(ctx, left, value).ok()?;
    if flip {
        proof = r.prove_symm_in(ctx, proof).ok()?;
    }
    if proof.statement().term() == p.goal.term() {
        return Some(proof);
    }
    // Only the supplied projection laws are eligible. The resulting
    // equations are used via capture-avoiding substitution.
    for pr in p.premises {
        let (n, steps, out) = conclusion(pr.fact.term());
        let Eq(Set, l, a) = out else {
            continue;
        };
        let App(f, operand) = l.as_ref() else {
            continue;
        };
        if n != 2
            || steps != n
            || !matches!(a.as_ref(), Term::Bound(_))
            || !matches!(f.as_ref(), Intrinsic(_) | Term::Global(_))
        {
            continue;
        }
        let App(first, _) = operand.as_ref() else {
            continue;
        };
        if !matches!(first.as_ref(),App(pair,_) if matches!(pair.as_ref(),Intrinsic(CoreIntrinsicTag::OrderedPair)))
        {
            continue;
        }
        b.consume_work(1).then_some(())?;
        let term = Term::app(f.as_ref().clone(), c.arg.clone());
        if let Some(eq) = local.apply(&term, b, r, true) {
            proof = r.prove_and_intro(proof, eq).ok()?;
        }
    }
    let hyp = proof.statement().clone();
    let child = ctx.extend_hypothesis(hyp.clone());
    let pf = Local::projected(&child, b)?.known(p.goal.term(), r)?;
    let arrow = r.prove_imp_intro(hyp, pf).ok()?;
    r.prove_imp_elim(arrow, proof).ok()
}
