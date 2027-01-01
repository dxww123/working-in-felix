//! A witness can be supplied together with an unnamed characterization.
//! Use the same witness to prove the requested properties. Fold a named
//! property only through an explicitly supplied defining equivalence.
use super::*;

pub(super) fn derive<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let Exists(Set, body) = problem.goal.term() else {
        return None;
    };
    let And(..) = body.as_ref() else {
        return None;
    };
    let targets = backchain::conjuncts(body)?;
    if !problem.premises.iter().any(|p|{
        let (_,_,end)=conclusion(p.fact.term());
        matches!(end,Eq(Prop,l,r) if matches!(r.as_ref(),And(..)) && targets.iter().any(|t|matches!(t,App(..)) && t.application_spine().0==l.application_spine().0))
    }){return None;}
    let ctx = problem.ctx;
    let mut local = Local::new(ctx, budget)?;
    for (index, p) in problem.premises.iter().enumerate() {
        let (types, mut t) = strip_foralls(p.fact.term());
        if types.len() > MAX_RULES || types.iter().any(|ty| ty != &Set) {
            continue;
        }
        let mut guards = Vec::new();
        while let Imp(g, b) = t {
            guards.push(g.as_ref());
            t = b;
        }
        if guards.len() > 2 * MAX_RULES || !matches!(t, And(..)) {
            continue;
        }
        if !backchain::conjuncts(t)?
            .iter()
            .any(|q| matches!(q, Exists(Set, ..)))
        {
            continue;
        }
        let Some(options) = inputs::candidates(&local, &guards, vec![None; types.len()], budget)
        else {
            continue;
        };
        for row in options {
            let Some(args) = row.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            let steps = types.len() + guards.len();
            if !budget.consume_work(steps) {
                return None;
            }
            let mut trial = rec.clone();
            let source = trial.use_premise_in(ctx, index).ok()?;
            let pf =
                backchain::apply_with(ctx, source, steps, args.into_iter(), &mut trial, |g, r| {
                    local
                        .guard(g, budget, r, 3)
                        .or_else(|| by_equation(&mut local, g, budget, r))
                });
            if let Some(bundle) = pf {
                for part in backchain::conjuncts(bundle.statement().term())? {
                    if !matches!(part, Exists(Set, ..)) {
                        continue;
                    }
                    let mut branch = trial.clone();
                    let fact = backchain::project(ctx, bundle.clone(), part, &mut branch)?;
                    if let Some(pf) = fold(ctx, fact, problem.goal.term(), budget, &mut branch) {
                        *rec = branch;
                        return Some(pf);
                    }
                }
            }
            local.discard_cache();
        }
    }
    None
}

/// A guard R(u,v) can be recovered from a local R(w,v) if a guarded
/// equation with sides matching both u and w is available.
fn by_equation<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let App(f, v) = goal else {
        return None;
    };
    let App(h, u) = f.as_ref() else {
        return None;
    };
    for (j, hyp) in local.ctx.hypotheses().iter().enumerate() {
        let App(k, z) = hyp.term() else {
            continue;
        };
        let App(other, w) = k.as_ref() else {
            continue;
        };
        if h != other || v != z {
            continue;
        }
        let target = Eq(Set, u.clone(), w.clone());
        for (i, p) in rec.premises().iter().take(MAX_RULES).enumerate() {
            let (n, steps, out) = conclusion(p.fact.term());
            if n > MAX_DEPTH || steps > 2 * MAX_DEPTH || !matches!(out, Eq(Set, ..)) {
                continue;
            }
            if !budget.consume_work(1) {
                return None;
            }
            let mut slots = vec![None; n];
            if !match_pattern(out, &target, n, 0, &mut slots) {
                continue;
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            let mut trial = rec.clone();
            let rule = trial.use_premise_in(local.ctx, i).ok()?;
            let Some(pf) = backchain::apply_with(
                local.ctx,
                rule,
                steps,
                args.into_iter(),
                &mut trial,
                |g, r| local.guard(g, budget, r, 2),
            ) else {
                local.discard_cache();
                continue;
            };
            let back = trial.prove_symm_in(local.ctx, pf).ok()?;
            let op = trial.prove_refl(&local.ctx.scoped_term(h).ok()?).ok()?;
            let fixed = trial.prove_refl(&local.ctx.scoped_term(v).ok()?).ok()?;
            let prefix = trial.prove_cong_app(op, back).ok()?;
            let change = trial.prove_cong_app(prefix, fixed).ok()?;
            let known = trial.use_hypothesis_in(local.ctx, j).ok()?;
            let proof = trial.prove_eq_mp(change, known).ok()?;
            *rec = trial;
            return Some(proof);
        }
    }
    None
}

fn fold<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    fact: BuiltProof<G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let (Exists(Set, from), Exists(Set, to)) = (fact.statement().term(), goal) else {
        return None;
    };
    let scope = ctx.extend_binder(Set);
    let source = scope.scoped_term(from).ok()?;
    let child = scope.extend_hypothesis(source.clone());
    let mut db = Local::new(&child, budget)?;
    let proof = build(&mut db, to, budget, rec, MAX_DEPTH)?;
    let witness = child.scoped_term(&Bound(0)).ok()?;
    let body = child
        .extend_binder(Set)
        .scoped_term(&felix_core::shift_canonical(1, 1, to))
        .ok()?;
    let exists = rec
        .prove_exists_intro_in(&child, witness, body, proof)
        .ok()?;
    let use_it = rec.prove_imp_intro(source, exists).ok()?;
    rec.prove_exists_elim_in(ctx, fact, ctx.scoped_term(goal).ok()?, use_it)
        .ok()
}

fn build<G: Clone + Ord>(
    db: &mut Local<'_, G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !budget.consume_work(1) {
        return None;
    }
    if let And(a, b) = goal {
        let l = build(db, a, budget, rec, depth - 1)?;
        let r = build(db, b, budget, rec, depth - 1)?;
        return rec.prove_and_intro(l, r).ok();
    }
    db.known(goal, rec)
        .or_else(|| named(db.ctx, goal, budget, rec, false))
}
