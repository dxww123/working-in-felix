//! Transport an atom along a chain of guarded evaluations. The head
//! symbol and every domain condition come from actual premises.
use super::*;

#[cfg(test)]
mod tests;

fn binary<G>(t: &Term<G>) -> Option<(&Term<G>, &Term<G>, &Term<G>)> {
    let Term::App(f, y) = t else { return None };
    let Term::App(op, x) = f.as_ref() else {
        return None;
    };
    Some((op, x, y))
}

pub(super) fn relevant<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> bool {
    let Some((_, t, _)) = binary(p.goal.term()) else {
        return false;
    };
    let Some((op, mut base, _)) = binary(t) else {
        return false;
    };
    let mut depth = 1;
    while let Some((inner, f, _)) = binary(base) {
        if inner != op || depth == 4 {
            return false;
        }
        depth += 1;
        base = f;
    }
    if depth < 2
        || !matches!(base, Term::Bound(_))
        || p.ctx.hypotheses().len() > 128
        || p.premises.len() > MAX_RULES
    {
        return false;
    }
    let defined = p.ctx.hypotheses().iter().any(|h| {
        let Term::Eq(CoreType::Set, a, b) = h.term() else {
            return false;
        };
        [(a, b), (b, a)].into_iter().any(|(x, y)| {
            x.as_ref() == base
                && matches!(y.as_ref(), Term::App(_, arg) if matches!(arg.as_ref(), Term::Lam(..)))
        })
    });
    defined
        && p.premises.iter().any(|p| {
            let (n, steps, end) = conclusion(p.fact.term());
            let Term::Eq(CoreType::Set, a, b) = end else {
                return false;
            };
            steps > n
                && n > 0
                && binary(a).is_some_and(|(head, _, _)| head == op)
                && matches!(b.as_ref(), Term::App(..))
        })
}

pub(super) fn derive<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let ctx = p.ctx;
    if !b.consume_work(ctx.hypotheses().len() + p.premises.len()) {
        return None;
    }
    let (pred, t, class) = binary(p.goal.term())?;
    let (op, _, _) = binary(t)?;
    let mut args = Vec::new();
    let mut inner = t;
    while let Some((_, f, x)) = binary(inner) {
        if matches!(f, Term::Bound(_)) {
            break;
        }
        inner = f;
        args.push(x);
    }
    let mut db = Local::projected(ctx, b)?;
    let mut eq = db.apply(inner, b, r, true)?;
    for arg in args.into_iter().rev() {
        // Lift u = v to at(u, x) = at(v, x), then discharge this
        // application's own guard before evaluating its right side.
        if !b.consume_work(4) {
            return None;
        }
        let op_pf = r.prove_refl(&ctx.scoped_term(op).ok()?).ok()?;
        let fun = r.prove_cong_app(op_pf, eq).ok()?;
        let arg_pf = r.prove_refl(&ctx.scoped_term(arg).ok()?).ok()?;
        let step = r.prove_cong_app(fun, arg_pf).ok()?;
        let Term::Eq(_, _, app) = step.statement().term() else {
            return None;
        };
        let next = db.apply(app, b, r, true)?;
        eq = r.prove_trans_in(ctx, step, next).ok()?;
    }
    if !b.consume_work(6) {
        return None;
    }
    let eq = r.prove_symm_in(ctx, eq).ok()?;
    let head = r.prove_refl(&ctx.scoped_term(pred).ok()?).ok()?;
    let left = r.prove_cong_app(head, eq).ok()?;
    let right = r.prove_refl(&ctx.scoped_term(class).ok()?).ok()?;
    let prop = r.prove_cong_app(left, right).ok()?;
    let Term::Eq(_, from, _) = prop.statement().term() else {
        return None;
    };
    let source = db.known(from, r)?;
    r.prove_eq_mp(prop, source).ok()
}
