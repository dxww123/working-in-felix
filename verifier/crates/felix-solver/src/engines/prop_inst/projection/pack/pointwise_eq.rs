//! Use a quantified fact under the same binders and antecedent, allowing
//! a previously proved pointwise equality to change the result.
use super::*;
use felix_core::shift_canonical;

pub(super) fn align<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    index: usize,
    part: &Term<G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let (types, left) = strip_foralls(part);
    let (expected, right) = strip_foralls(goal);
    if types.is_empty() || types != expected || types.len() > MAX_DEPTH {
        return None;
    }
    let (Imp(a, p), Imp(b, q)) = (left, right) else {
        return None;
    };
    if a != b || p.application_spine().0 != q.application_spine().0 || p == q {
        return None;
    }
    let mut ctx = ctx.clone();
    let mut scopes = Vec::new();
    for ty in types {
        let child = ctx.extend_binder(ty.clone());
        scopes.push((ctx, ty));
        ctx = child;
    }
    let n = scopes.len();
    let input = ctx.scoped_term(a).ok()?;
    let child = ctx.extend_hypothesis(input.clone());
    let root = rec.use_hypothesis_in(&child, index + 1).ok()?;
    let mut fact = backchain::project(&child, root, &shift_canonical(n, 0, part), rec)?;
    for j in (0..n).rev() {
        fact = rec
            .prove_forall_elim(fact, child.scoped_term(&Bound(j)).ok()?)
            .ok()?;
    }
    let h = rec.use_hypothesis_in(&child, 0).ok()?;
    let result = rec.prove_imp_elim(fact, h).ok()?;
    let mut db = Local::new(&child, budget)?;
    let step = bridge(&mut db, p, q, budget, rec, MAX_DEPTH)?;
    let mut out = rec.prove_eq_mp(step, result).ok()?;
    out = rec.prove_imp_intro(input, out).ok()?;
    for (parent, ty) in scopes.into_iter().rev() {
        out = rec.prove_forall_intro_in(&parent, ty, out).ok()?;
    }
    Some(out)
}

pub(in super::super) fn bridge<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    a: &Term<G>,
    b: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !budget.consume_work(1) {
        return None;
    }
    if local.compatible(a, b, depth) {
        return local.congruence(a, b, rec);
    }
    let (App(f, x), App(g, y)) = (a, b) else {
        return None;
    };
    if x == y || a.application_spine().0 == b.application_spine().0 {
        let goal = Eq(Set, a.clone().into(), b.clone().into());
        if local.ctx.scoped_term(&goal).is_ok() {
            if let Some(eq) = local.guard(&goal, budget, rec, 4) {
                return Some(eq);
            }
            let reverse = Eq(Set, b.clone().into(), a.clone().into());
            if let Some(eq) = local.guard(&reverse, budget, rec, 4) {
                return rec.prove_symm_in(local.ctx, eq).ok();
            }
        }
    }
    let head = bridge(local, f, g, budget, rec, depth - 1)?;
    let arg = bridge(local, x, y, budget, rec, depth - 1)?;
    rec.prove_cong_app(head, arg).ok()
}
