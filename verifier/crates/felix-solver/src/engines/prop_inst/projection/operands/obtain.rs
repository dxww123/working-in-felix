//! Instantiate a local existential at a named value so one of its
//! properties can discharge a pending input. Open the witness locally;
//! neither the statement nor the certificate may depend on its name.
use super::*;
use backchain::quantified::conjuncts;

pub(super) fn relevant<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> bool {
    matches!(p.goal.term(), Term::And(..))
        && p.ctx.hypotheses().iter().any(|h| {
            let (n, steps, t) = conclusion(h.term());
            n == 1 && steps == 2 && matches!(t, Term::Exists(..))
        })
        && p.premises.iter().take(MAX_RULES).any(|p| {
            let (n, steps, t) = conclusion(p.fact.term());
            n > 0 && steps == n + 1 && matches!(t, Term::And(..))
        })
}

pub(super) fn derive<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let ctx = p.ctx;
    let mut local = Local::new(ctx, budget)?;
    for (i, h) in ctx.hypotheses().iter().enumerate() {
        let Term::Forall(CoreType::Set, body) = h.term() else {
            continue;
        };
        let Term::Imp(input, out) = body.as_ref() else {
            continue;
        };
        let Term::Exists(CoreType::Set, facts) = out.as_ref() else {
            continue;
        };
        for arg in candidates(ctx, facts, budget)? {
            let mut trial = rec.clone();
            let goal = felix_core::instantiate_canonical(&arg, input);
            let Some(known) = local.input(&goal, budget, &mut trial, MAX_DEPTH) else {
                local.discard_cache();
                continue;
            };
            let rule = trial.use_hypothesis_in(ctx, i).ok()?;
            let rule = trial
                .prove_forall_elim(rule, ctx.scoped_term(&arg).ok()?)
                .ok()?;
            let source = trial.prove_imp_elim(rule, known).ok()?;
            if let Some(pf) = open(ctx, source, p.goal.term(), budget, &mut trial) {
                *rec = trial;
                return Some(pf);
            }
            local.discard_cache();
        }
    }
    None
}

/// A concrete application H(a) in a local equality can instantiate the
/// parameter of ∀x. G(x) → ∃y. P(y, H(x)). Never choose y at this point.
fn candidates<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    body: &Term<G>,
    budget: &mut BudgetTracker,
) -> Option<Vec<Term<G>>> {
    let mut args = Vec::new();
    for atom in conjuncts(body)? {
        for t in atom.application_spine().1 {
            if !matches!(t, Term::App(..))
                || !contains_bound_below(t, 2)
                || contains_bound_below(t, 1)
            {
                continue;
            }
            for h in ctx.hypotheses() {
                let Term::Eq(CoreType::Set, a, b) = h.term() else {
                    continue;
                };
                for side in [a, b] {
                    if !matches!(side.as_ref(), Term::App(..))
                        || side.application_spine().0 != t.application_spine().0
                    {
                        continue;
                    }
                    if !budget.consume_work(1) {
                        return None;
                    }
                    let mut slots = [None, None];
                    if match_pattern(t, side, 2, 0, &mut slots) {
                        if let Some(x) = slots[0].take() {
                            if !args.contains(&x) {
                                args.push(x);
                            }
                            if args.len() >= MAX_DEPTH {
                                return Some(args);
                            }
                        }
                    }
                }
            }
        }
    }
    Some(args)
}

fn open<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    source: BuiltProof<G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let Term::Exists(ty, body) = source.statement().term() else {
        return None;
    };
    let scope = ctx.extend_binder(ty.clone());
    let hyp = scope.scoped_term(body).ok()?;
    let child = scope.extend_hypothesis(hyp.clone());
    let want = felix_core::shift_canonical(1, 0, goal);
    for (i, p) in rec.premises().iter().enumerate().take(MAX_RULES) {
        let (n, steps, out) = conclusion(p.fact.term());
        if n == 0 || n > MAX_DEPTH || steps != n + 1 || !matches!(out, Term::And(..)) {
            continue;
        }
        let (_, guarded) = strip_foralls(p.fact.term());
        let Term::Imp(guard, _) = guarded else {
            continue;
        };
        for t in conjuncts(body)? {
            if !budget.consume_work(1) {
                return None;
            }
            let mut slots = vec![None; n];
            if !match_pattern(guard, t, n, 0, &mut slots) {
                continue;
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            let mut trial = rec.clone();
            let src = trial.use_premise_in(&child, i).ok()?;
            let assumptions = trial.use_hypothesis_in(&child, 0).ok()?;
            let given = if body.as_ref() == t {
                assumptions
            } else {
                backchain::project(&child, assumptions, t, &mut trial)?
            };
            let outputs =
                backchain::apply_with(&child, src, steps, args.into_iter(), &mut trial, |_, _| {
                    Some(given.clone())
                })?;
            let extra = outputs.statement().clone();
            let extended = child.extend_hypothesis(extra.clone());
            let Some(result) =
                Local::new(&extended, budget)?.input(&want, budget, &mut trial, MAX_DEPTH)
            else {
                continue;
            };
            let implication = trial.prove_imp_intro(extra, result).ok()?;
            let result = trial.prove_imp_elim(implication, outputs).ok()?;
            let branch = trial.prove_imp_intro(hyp.clone(), result).ok()?;
            let proof = trial
                .prove_exists_elim_in(ctx, source.clone(), ctx.scoped_term(goal).ok()?, branch)
                .ok()?;
            *rec = trial;
            return Some(proof);
        }
    }
    None
}
