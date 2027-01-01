//! Reuse guarded theorems with several outputs. Match each requested
//! output before proving any input: all projections share the outer
//! substitution, but each inner universal has its own argument list.
use super::*;
mod assign;
mod evidence;
pub(super) mod named;
use backchain::quantified::conjuncts;

struct Schema<'a, G> {
    n: usize,
    guards: Vec<&'a Term<G>>,
    outputs: Vec<&'a Term<G>>,
}

fn schema<'a, G: Clone + Ord>(mut rule: &'a Term<G>, goal: &Term<G>) -> Option<Schema<'a, G>> {
    let mut n = 0;
    let existential = matches!(goal, Term::Exists(..));
    // A direct existential output is matched as a whole. None of its
    // parameters is enumerated as a possible witness.
    let arity_limit = if existential {
        2 * MAX_DEPTH
    } else {
        MAX_DEPTH
    };
    while let Term::Forall(CoreType::Set, b) = rule {
        n += 1;
        if n > MAX_POOL_FACTS {
            return None;
        }
        rule = b;
    }
    let mut guards = Vec::new();
    while let Term::Imp(g, b) = rule {
        guards.push(g.as_ref());
        if n + guards.len() > MAX_POOL_FACTS {
            return None;
        }
        rule = b;
    }
    // A single atomic output can bind a wide prefix without enumerating
    // projections or witnesses. Restrict that path to the requested head
    // and charge its slots before allocating the substitution.
    let direct = matches!((rule, goal), (Term::App(..), Term::App(..)))
        && rule.application_spine().0 == goal.application_spine().0;
    if !direct && (n > arity_limit || guards.len() > 2 * MAX_DEPTH) {
        return None;
    }
    let eligible = if existential {
        matches!(rule, Term::Exists(..))
    } else if matches!(rule, Term::Forall(..)) {
        guards.iter().any(|g| matches!(g, Term::Forall(..)))
            && matches!(conclusion(rule).2, Term::App(..))
    } else {
        matches!(
            rule,
            Term::Eq(CoreType::Set, ..) | Term::And(..) | Term::App(..)
        )
    };
    if n == 0 || guards.is_empty() || !eligible {
        return None;
    }
    let outputs = conjuncts(rule)?;
    if !guards
        .iter()
        .chain(outputs.iter())
        .any(|t| matches!(t, Term::Forall(..)))
    {
        return None;
    }
    Some(Schema { n, guards, outputs })
}

pub(super) fn relevant<G: Clone + Ord>(problem: &SolverProblem<'_, G>) -> bool {
    matches!(
        problem.goal.term(),
        Term::And(..)
            | Term::Exists(..)
            | Term::Forall(..)
            | Term::App(..)
            | Term::Eq(CoreType::Set | CoreType::Prop, ..)
    ) && problem.premises.iter().take(MAX_RULES).any(|p| {
        let Some(rule) = schema(p.fact.term(), problem.goal.term()) else {
            return false;
        };
        if let [Term::Forall(..)] = rule.outputs.as_slice() {
            let target = conclusion(problem.goal.term()).2;
            return matches!(target, Term::App(..))
                && target.application_spine().0
                    == conclusion(rule.outputs[0]).2.application_spine().0;
        }
        true
    })
}

pub(super) fn prove<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !budget.consume_work(1) {
        return None;
    }
    match goal {
        Term::Forall(ty, b) => {
            let child = ctx.extend_binder(ty.clone());
            let pf = prove(&child, b, budget, rec, depth - 1)?;
            return rec.prove_forall_intro_in(ctx, ty.clone(), pf).ok();
        }
        Term::Imp(a, b) => {
            let hyp = ctx.scoped_term(a).ok()?;
            let child = ctx.extend_hypothesis(hyp.clone());
            let pf = prove(&child, b, budget, rec, depth - 1)?;
            return rec.prove_imp_intro(hyp, pf).ok();
        }
        _ => {}
    }
    let mut local = Local::new(ctx, budget)?;
    let facts = joint::atoms(ctx);
    if let Term::And(a, b) = goal {
        let mut trial = rec.clone();
        if let Some(proof) = shared_output(&mut local, a, b, budget, &mut trial, depth - 1) {
            *rec = trial;
            return Some(proof);
        }
        local.discard_cache();
    }
    for (i, p) in rec.premises().iter().enumerate().take(MAX_RULES) {
        let Some(rule) = schema(p.fact.term(), goal) else {
            continue;
        };
        if matches!(rule.outputs.as_slice(), [Term::App(..)]) && !budget.consume_work(rule.n) {
            return None;
        }
        let mut slots = vec![None; rule.n];
        if !align(&local, &rule.outputs, goal, &mut slots, budget) {
            continue;
        }
        let Some(args) = assign::complete(&local, &rule, &facts, slots, budget, rec) else {
            continue;
        };
        let mut trial = rec.clone();
        let source = trial.use_premise_in(ctx, i).ok()?;
        let Some(proof) = backchain::apply_with(
            ctx,
            source,
            rule.n + rule.guards.len(),
            args.into_iter(),
            &mut trial,
            |g, r| evidence::guard(&mut local, g, &facts, budget, r),
        )
        .and_then(|result| {
            evidence::project(&mut local, result, goal, budget, &mut trial, MAX_DEPTH)
        }) else {
            local.discard_cache();
            continue;
        };
        *rec = trial;
        return Some(proof);
    }
    None
}

/// Two equations describe the same pointwise value. Prove one
/// evaluation and use a theorem relating its two representations.
fn shared_output<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    first: &Term<G>,
    second: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    let (Term::Eq(CoreType::Set, x, a), Term::Eq(CoreType::Set, y, b)) = (first, second) else {
        return None;
    };
    if x != y || !matches!(x.as_ref(), Term::App(..)) {
        return None;
    }
    let ab = Term::Eq(CoreType::Set, b.clone(), a.clone());
    let reverse = prove(local.ctx, &ab, budget, rec, depth)?;
    let step = rec.prove_symm_in(local.ctx, reverse).ok()?;
    let left = local.equal(x, a, budget, rec, MAX_DEPTH)?;
    let right = rec.prove_trans_in(local.ctx, left.clone(), step).ok()?;
    rec.prove_and_intro(left, right).ok()
}

fn align<G: Clone + Ord>(
    local: &Local<'_, G>,
    outputs: &[&Term<G>],
    goal: &Term<G>,
    slots: &mut [Option<Term<G>>],
    budget: &mut BudgetTracker,
) -> bool {
    if !budget.consume_work(1) {
        return false;
    }
    if let Term::And(a, b) = goal {
        return align(local, outputs, b, slots, budget) && align(local, outputs, a, slots, budget);
    }
    for t in outputs.iter().rev() {
        let (m, steps, tail) = conclusion(t);
        if m > MAX_DEPTH || steps > 2 * MAX_DEPTH {
            continue;
        }
        if let Some(args) = bind_output(local, tail, goal, slots, m, budget) {
            slots.clone_from_slice(&args[..slots.len()]);
            return true;
        }
    }
    false
}

fn bind_output<G: Clone + Ord>(
    local: &Local<'_, G>,
    tail: &Term<G>,
    goal: &Term<G>,
    slots: &[Option<Term<G>>],
    m: usize,
    budget: &mut BudgetTracker,
) -> Option<Vec<Option<Term<G>>>> {
    for part in conjuncts(tail)? {
        if std::mem::discriminant(part) != std::mem::discriminant(goal) {
            continue;
        }
        if !budget.consume_work(1) {
            return None;
        }
        let mut args = slots.to_vec();
        args.resize(args.len() + m, None);
        let (pat, target) = match (part, goal) {
            (Term::Eq(CoreType::Set, l, _), Term::Eq(CoreType::Set, x, _)) if m > 0 => {
                (l.as_ref(), x.as_ref())
            }
            _ => (part, goal),
        };
        let mut matched = local.matches(pat, target, &mut args, MAX_DEPTH);
        if !matched
            && matches!(pat, Term::App(..))
            && (m > 0 || pat.application_spine().0 == target.application_spine().0)
        {
            args[..slots.len()].clone_from_slice(slots);
            args[slots.len()..].fill(None);
            matched = local.match_output(pat, target, &mut args, budget, MAX_DEPTH);
        }
        if !matched && m == 0 && matches!(pat, Term::Exists(..)) {
            args.clone_from_slice(slots);
            matched = local.under(pat, target, &mut args, 0, budget, MAX_DEPTH * 2);
        }
        if matched && args[slots.len()..].iter().all(Option::is_some) {
            return Some(args);
        }
    }
    None
}
