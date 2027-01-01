//! Apply a conditional equation with parameters fixed partly by its output
//! and partly by the contracts on its inputs. Keep every matched guard
//! explicit, including transports through locally defined aliases.
use super::*;
use CoreType::Set;
use Term::*;

type Slots<G> = Vec<Option<Term<G>>>;

struct Law<'a, G> {
    index: usize,
    output: &'a Term<G>,
    arity: usize,
    guards: Vec<&'a Term<G>>,
}

fn law<G>(i: usize, term: &Term<G>) -> Option<Law<'_, G>> {
    let (types, mut term) = strip_foralls(term);
    if types.is_empty() || types.len() > MAX_RULES || !types.iter().all(|t| t == &Set) {
        return None;
    }
    let mut guards = Vec::new();
    while let Imp(guard, b) = term {
        if !matches!(guard.as_ref(), App(..)) || guards.len() >= MAX_RULES {
            return None;
        }
        guards.push(guard.as_ref());
        term = b;
    }
    if guards.is_empty()
        || !matches!(term,Eq(Set,l,r) if matches!(l.as_ref(),Bound(_)) && matches!(r.as_ref(),App(..)))
    {
        return None;
    }
    Some(Law {
        index: i,
        output: term,
        arity: types.len(),
        guards,
    })
}

pub(super) fn relevant<G: Clone + Ord>(problem: &SolverProblem<'_, G>) -> bool {
    matches!(problem.goal.term(),Eq(Set,l,r) if matches!(l.as_ref(),Bound(_)) && matches!(r.as_ref(),App(..)))
        && problem
            .premises
            .iter()
            .take(MAX_RULES)
            .any(|p| law(0, p.fact.term()).is_some())
}

fn choose<G: Clone + Ord>(
    local: &Local<'_, G>,
    rule: &Law<'_, G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
) -> Option<Vec<Term<G>>> {
    let mut slots: Slots<G> = vec![None; rule.arity];
    if !local.matches(rule.output, goal, &mut slots, MAX_DEPTH) {
        return None;
    }
    // Conditions nearest the conclusion have more parameters determined.
    // A partial match only selects a candidate. It never authorizes a guard.
    for guard in rule.guards.iter().rev() {
        if slots.iter().all(Option::is_some) {
            break;
        }
        let head = guard.application_spine().0;
        for h in local.ctx.hypotheses() {
            let Some(parts) = backchain::quantified::conjuncts(h.term()) else {
                continue;
            };
            let mut matched = false;
            for part in parts {
                if part.application_spine().0 != head {
                    continue;
                }
                if !budget.consume_work(1) {
                    return None;
                }
                let mut next = slots.clone();
                if local.matches(guard, part, &mut next, MAX_DEPTH) {
                    slots = next;
                    matched = true;
                    break;
                }
            }
            if matched {
                break;
            }
        }
    }
    slots.into_iter().collect()
}

pub(super) fn transport<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    a: &Term<G>,
    b: &Term<G>,
    rec: &mut ProofReconstructor<'_, G>,
    budget: &mut BudgetTracker,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !budget.consume_work(1) {
        return None;
    }
    if local.compatible(a, b, depth) {
        return local.congruence(a, b, rec);
    }
    if matches!(a, Bound(_)) && matches!(b, App(..)) {
        let def = local.direct(a, rec)?;
        let Eq(Set, _, expanded) = def.statement().term() else {
            return None;
        };
        let tail = transport(local, expanded, b, rec, budget, depth - 1)?;
        return rec.prove_trans_in(local.ctx, def, tail).ok();
    }
    let (App(f, x), App(g, y)) = (a, b) else {
        return None;
    };
    let function = transport(local, f, g, rec, budget, depth - 1)?;
    let arg = transport(local, x, y, rec, budget, depth - 1)?;
    rec.prove_cong_app(function, arg).ok()
}

fn guard<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    if !budget.consume_work(1) {
        return None;
    }
    if let Some(pf) = local.known(goal, rec) {
        return Some(pf);
    }
    let ctx = local.ctx;
    let (head, args) = goal.application_spine();
    let mut support = Vec::new();
    for h in ctx.hypotheses() {
        let Some(parts) = backchain::quantified::conjuncts(h.term()) else {
            continue;
        };
        for fact in parts {
            if !budget.consume_work(1) {
                return None;
            }
            let (op, inputs) = fact.application_spine();
            if op != head || inputs.len() != args.len() || inputs.first() != args.first() {
                continue;
            }
            if let Some(eq) = transport(local, fact, goal, rec, budget, MAX_DEPTH) {
                let source = local.known(fact, rec)?;
                return rec.prove_eq_mp(eq, source).ok();
            }
            if support.len() < 4 {
                support.push(local.known(fact, rec)?);
            }
        }
    }
    backchain::witnesses::residual(ctx, goal, support, budget, rec)
}

pub(super) fn derive<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let ctx = problem.ctx;
    let mut local = Local::new(ctx, budget)?;
    for (i, p) in problem.premises.iter().take(MAX_RULES).enumerate() {
        let Some(rule) = law(i, p.fact.term()) else {
            continue;
        };
        let Some(args) = choose(&local, &rule, problem.goal.term(), budget) else {
            continue;
        };
        let mut trial = rec.clone();
        let src = trial.use_premise_in(ctx, rule.index).ok()?;
        let Some(mut proof) = backchain::apply_with(
            ctx,
            src,
            rule.arity + rule.guards.len(),
            args.into_iter(),
            &mut trial,
            |t, r| guard(&mut local, t, budget, r),
        ) else {
            local.discard_cache();
            continue;
        };
        let (Eq(Set, a, b), Eq(Set, x, y)) = (proof.statement().term(), problem.goal.term()) else {
            return None;
        };
        if a != x {
            continue;
        }
        if b != y {
            let link = local.congruence(b, y, &mut trial)?;
            proof = trial.prove_trans_in(ctx, proof, link).ok()?;
        }
        *rec = trial;
        return Some(proof);
    }
    None
}
