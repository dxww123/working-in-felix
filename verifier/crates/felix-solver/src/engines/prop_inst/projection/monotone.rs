//! Connect two known bounds by lifting local comparisons through a binary
//! operation. Neither monotonicity, commutativity nor transitivity is
//! built in. Each edge requires an applicable supplied rule and its guards.
use super::*;

fn binary<G>(t: &Term<G>) -> Option<(&Term<G>, &Term<G>, &Term<G>)> {
    if let Term::App(f, y) = t {
        if let Term::App(h, x) = f.as_ref() {
            return Some((h, x, y));
        }
    }
    None
}

fn pair<G: Clone>(h: &Term<G>, a: &Term<G>, b: &Term<G>) -> Term<G> {
    Term::app(Term::app(h.clone(), a.clone()), b.clone())
}

pub(super) fn relevant<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> bool {
    let Some((rel, _, _)) = binary(p.goal.term()) else {
        return false;
    };
    if !matches!(rel, Term::Global(_)) || p.ctx.hypotheses().len() > 128 {
        return false;
    }
    p.premises.iter().take(MAX_RULES).any(|pr| {
        let (n, steps, out) = conclusion(pr.fact.term());
        let Some((h, a, b)) = binary(out) else {
            return false;
        };
        h == rel
            && n > 0
            && steps > n
            && matches!((binary(a),binary(b)),(Some((f,_,_)),Some((g,_,_))) if f==g)
    })
}

pub(super) fn derive<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let (rel, a, b) = binary(p.goal.term())?;
    let mut local = Local::new(p.ctx, budget)?;
    let (mut lowers, mut uppers) = (Vec::new(), Vec::new());
    for hyp in p.ctx.hypotheses() {
        if !budget.consume_work(1) {
            return None;
        }
        for term in backchain::conjuncts(hyp.term()).into_iter().flatten() {
            let Some((_, x, y)) = binary(term) else {
                continue;
            };
            if binary(y).is_some() && local.compatible(x, a, MAX_DEPTH) && !lowers.contains(&term) {
                lowers.push(term);
            }
            if binary(x).is_some() && local.compatible(y, b, MAX_DEPTH) && !uppers.contains(&term) {
                uppers.push(term);
            }
        }
    }
    for lo in lowers {
        let (_, x, l) = binary(lo)?;
        for hi in &uppers {
            if !budget.consume_work(1) {
                return None;
            }
            let (_, r, y) = binary(hi)?;
            let (f, m, n) = binary(r)?;
            if binary(l)?.0 != f {
                continue;
            }
            let mid = pair(rel, l, r);
            let mut trial = rec.clone();
            let mut run = || {
                let bridge =
                    prove(&mut local, &mid, &[], budget, &mut trial, MAX_DEPTH).or_else(|| {
                        if m == n {
                            return None;
                        }
                        let swapped = pair(f, n, m);
                        let source = pair(rel, l, &swapped);
                        let pf = prove(&mut local, &source, &[], budget, &mut trial, MAX_DEPTH)?;
                        let eq = Term::Eq(CoreType::Set, swapped.into(), r.clone().into());
                        let swap = prove(&mut local, &eq, &[], budget, &mut trial, MAX_DEPTH)?;
                        let fun = p.ctx.scoped_term(&Term::app(rel.clone(), l.clone())).ok()?;
                        let refl = trial.prove_refl(&fun).ok()?;
                        let cong = trial.prove_cong_app(refl, swap).ok()?;
                        trial.prove_eq_mp(cong, pf).ok()
                    })?;
                let start = local.known(lo, &mut trial)?;
                let first = prove(
                    &mut local,
                    &pair(rel, x, r),
                    &[start, bridge],
                    budget,
                    &mut trial,
                    MAX_DEPTH,
                )?;
                let end = local.known(hi, &mut trial)?;
                let target = pair(rel, x, y);
                let pf = prove(
                    &mut local,
                    &target,
                    &[first, end],
                    budget,
                    &mut trial,
                    MAX_DEPTH,
                )?;
                if target == *p.goal.term() {
                    return Some(pf);
                }
                let eq = local.congruence(&target, p.goal.term(), &mut trial)?;
                trial.prove_eq_mp(eq, pf).ok()
            };
            if let Some(pf) = run() {
                *rec = trial;
                return Some(pf);
            }
            local.discard_cache();
        }
    }
    None
}

/// A missing middle argument is determined only from the two certified
/// edges. Ordinary side conditions must be fully determined by the goal.
fn prove<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    goal: &Term<G>,
    edges: &[BuiltProof<G>],
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !budget.consume_work(1) {
        return None;
    }
    if let Some(pf) = local.known(goal, rec) {
        return Some(pf);
    }
    if let Term::And(a, b) = goal {
        let left = prove(local, a, &[], budget, rec, depth - 1)?;
        let right = prove(local, b, &[], budget, rec, depth - 1)?;
        return rec.prove_and_intro(left, right).ok();
    }
    for (i, p) in rec.premises().iter().take(MAX_RULES).enumerate() {
        let (n, steps, out) = conclusion(p.fact.term());
        if n > MAX_DEPTH
            || steps > MAX_DEPTH * 2
            || std::mem::discriminant(goal) != std::mem::discriminant(out)
        {
            continue;
        }
        if matches!(goal, Term::App(..)) && goal.application_spine().0 != out.application_spine().0
        {
            continue;
        }
        if !budget.consume_work(1) {
            return None;
        }
        let mut slots = vec![None; n];
        if !match_pattern(out, goal, n, 0, &mut slots) {
            continue;
        }
        if !edges.is_empty() {
            let mut rule = p.fact.term();
            while let Term::Forall(_, next) = rule {
                rule = next;
            }
            while let Term::Imp(g, next) = rule {
                for pf in edges {
                    let mut updated = slots.clone();
                    if match_pattern(g, pf.statement().term(), n, 0, &mut updated) {
                        slots = updated;
                        break;
                    }
                }
                rule = next;
            }
        }
        let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        let mut trial = rec.clone();
        let rule = trial.use_premise_in(local.ctx, i).ok()?;
        if let Some(pf) = backchain::apply_with(
            local.ctx,
            rule,
            steps,
            args.into_iter(),
            &mut trial,
            |g, r| {
                if let Some(pf) = edges.iter().find(|pf| pf.statement().term() == g) {
                    return Some(pf.clone());
                }
                prove(local, g, &[], budget, r, depth - 1)
            },
        ) {
            *rec = trial;
            return Some(pf);
        }
        local.discard_cache();
    }
    None
}
