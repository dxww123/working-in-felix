//! Derive the types of arguments to a pointwise operation using
//! application and inclusion laws explicitly present in the problem.
use super::*;
use CoreType::Prop;
#[cfg(test)]
mod tests;

fn member<G>(t: &Term<G>) -> Option<(&Term<G>, &Term<G>)> {
    let App(p, domain) = t else {
        return None;
    };
    let App(rel, x) = p.as_ref() else {
        return None;
    };
    matches!(rel.as_ref(), Term::Intrinsic(CoreIntrinsicTag::Member)).then_some((x, domain))
}

fn inclusion<G>(law: &Term<G>) -> Option<(&Term<G>, &Term<G>)> {
    let (n, steps, out) = conclusion(law);
    if n != 2 || n != steps {
        return None;
    }
    let Eq(Prop, rel, all) = out else {
        return None;
    };
    let Forall(Set, body) = all.as_ref() else {
        return None;
    };
    let Imp(a, t) = body.as_ref() else {
        return None;
    };
    let (x, _) = member(a)?;
    let (y, _) = member(t)?;
    if !matches!((x, y), (Bound(0), Bound(0))) {
        return None;
    }
    Some((rel, t))
}

pub(super) fn relevant<G: Clone + Ord>(p: &SolverProblem<'_, G>, goal: &Term<G>) -> bool {
    let Some((App(f, _), _)) = member(goal) else {
        return false;
    };
    let Lam(Set, body) = f.as_ref() else {
        return false;
    };
    eligible(body, p.premises)
}
pub(super) fn operation<G: Clone + Ord>(goal: &Term<G>, premises: &[SolverPremise<'_, G>]) -> bool {
    member(goal).is_some_and(|(t, _)| eligible(t, premises))
}

fn eligible<G: Clone + Ord>(body: &Term<G>, premises: &[SolverPremise<'_, G>]) -> bool {
    let App(_, pair) = body else {
        return false;
    };
    let App(first, _) = pair.as_ref() else {
        return false;
    };
    let App(rel, _) = first.as_ref() else {
        return false;
    };
    matches!(rel.as_ref(), Term::Intrinsic(CoreIntrinsicTag::OrderedPair))
        && premises
            .iter()
            .any(|pr| inclusion(pr.fact.term()).is_some())
}

pub(super) fn derive<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    goal: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let (x, _) = member(goal)?;
    if let Some(pf) = local.known(goal, r) {
        return Some(pf);
    }
    if matches!(x, App(..)) {
        return local.apply(goal, b, r, false);
    }
    through(local, goal, b, r, 4)
}

fn through<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    goal: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !b.consume_work(1) {
        return None;
    }
    if let Some(pf) = local.known(goal, r) {
        return Some(pf);
    }
    for (i, pr) in r.premises().iter().enumerate() {
        let Some((rel, out)) = inclusion(pr.fact.term()) else {
            continue;
        };
        let mut slots = vec![None; 3];
        if !match_pattern(out, goal, 3, 0, &mut slots) {
            continue;
        }
        let Some(x) = slots.pop()? else {
            continue;
        };
        let head = rel.application_spine().0;
        for h in local.ctx.hypotheses() {
            let Some(parts) = backchain::conjuncts(h.term()) else {
                continue;
            };
            for part in parts {
                if !matches!(part, App(..)) || part.application_spine().0 != head {
                    continue;
                }
                b.consume_work(1).then_some(())?;
                let mut next = slots.clone();
                if !match_pattern(rel, part, 2, 0, &mut next) {
                    continue;
                }
                let Some(args) = next.into_iter().collect::<Option<Vec<_>>>() else {
                    continue;
                };
                b.consume_work(4).then_some(())?;
                let mark = r.checkpoint();
                let run = || {
                    let src = r.use_premise_in(local.ctx, i).ok()?;
                    let iff =
                        backchain::apply_with(local.ctx, src, 2, args.into_iter(), r, |_, _| None)?;
                    let fact = local.known(part, r)?;
                    let all = r.prove_eq_mp(iff, fact).ok()?;
                    let rule = r
                        .prove_forall_elim(all, local.ctx.scoped_term(&x).ok()?)
                        .ok()?;
                    let Imp(input, _) = rule.statement().term() else {
                        return None;
                    };
                    let arg = through(local, input, b, r, depth - 1)?;
                    r.prove_imp_elim(rule, arg).ok()
                };
                if let Some(pf) = run() {
                    return Some(pf);
                }
                r.rollback(mark);
                local.discard_cache();
            }
        }
    }
    None
}
