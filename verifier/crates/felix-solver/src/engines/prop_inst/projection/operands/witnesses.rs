//! Extract a tuple of witnesses from local quantified facts. A quantified
//! comparison can force a particular outer witness even if all the local
//! names have identical types. Do not enumerate products of candidates.
use super::*;
use backchain::quantified::conjuncts;

pub(super) fn relevant<G: Clone + Ord>(problem: &SolverProblem<'_, G>) -> bool {
    let Term::Exists(_, second) = problem.goal.term() else {
        return false;
    };
    matches!(second.as_ref(), Term::Exists(..))
        && problem
            .ctx
            .hypotheses()
            .iter()
            .any(|h| matches!(h.term(), Term::Forall(..)))
}

pub(super) fn derive<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let mut n = 0;
    let mut body = goal;
    while let Term::Exists(CoreType::Set, b) = body {
        n += 1;
        if n > MAX_DEPTH {
            return None;
        }
        body = b;
    }
    let facts = joint::atoms(local.ctx);
    let aliases = facts
        .iter()
        .filter_map(|&t| {
            let Term::Eq(CoreType::Set, a, b) = t else {
                return None;
            };
            let Term::Bound(i) = a.as_ref() else {
                return None;
            };
            matches!(b.as_ref(), Term::App(..)).then_some((*i, b.as_ref()))
        })
        .collect::<BTreeMap<_, _>>();
    let mut slots = vec![None; n];
    for part in conjuncts(body)? {
        if !matches!(part, Term::Forall(..)) {
            continue;
        }
        for &fact in &facts {
            if !matches!(fact, Term::Forall(..)) {
                continue;
            }
            let mut next = slots.clone();
            if bind(part, fact, 0, &aliases, &mut next, budget, MAX_DEPTH * 2) {
                slots = next;
                break;
            }
        }
    }
    let args = slots.into_iter().collect::<Option<Vec<_>>>()?;
    introduce(local, goal, &args, budget, rec, MAX_DEPTH * 2)
}

fn bind<G: Clone + Ord>(
    pat: &Term<G>,
    fact: &Term<G>,
    inner: usize,
    aliases: &BTreeMap<usize, &Term<G>>,
    slots: &mut [Option<Term<G>>],
    budget: &mut BudgetTracker,
    depth: usize,
) -> bool {
    use Term::*;
    if depth == 0 || !budget.consume_work(1) {
        return false;
    }
    match (pat, fact) {
        (App(..), Bound(i)) if *i >= inner => {
            let Some(value) = aliases.get(&(i - inner)) else {
                return false;
            };
            let expanded = felix_core::shift_canonical(inner, 0, value);
            bind(pat, &expanded, inner, aliases, slots, budget, depth - 1)
        }
        (Forall(t, a), Forall(u, b)) | (Exists(t, a), Exists(u, b)) if t == u => {
            bind(a, b, inner + 1, aliases, slots, budget, depth - 1)
        }
        (App(f, x), App(g, y))
        | (Imp(f, x), Imp(g, y))
        | (And(f, x), And(g, y))
        | (Eq(_, f, x), Eq(_, g, y)) => {
            bind(f, g, inner, aliases, slots, budget, depth - 1)
                && bind(x, y, inner, aliases, slots, budget, depth - 1)
        }
        _ => match_pattern(pat, fact, slots.len(), inner, slots),
    }
}

fn introduce<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    goal: &Term<G>,
    args: &[Term<G>],
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !budget.consume_work(1) {
        return None;
    }
    let ctx = local.ctx;
    if let Some((arg, rest)) = args.split_first() {
        let Term::Exists(ty, body) = goal else {
            return None;
        };
        let inst = felix_core::instantiate_canonical(arg, body);
        let fact = introduce(local, &inst, rest, budget, rec, depth - 1)?;
        let child = ctx.extend_binder(ty.clone());
        return rec
            .prove_exists_intro_in(
                ctx,
                ctx.scoped_term(arg).ok()?,
                child.scoped_term(body).ok()?,
                fact,
            )
            .ok();
    }
    if let Term::And(a, b) = goal {
        let l = introduce(local, a, args, budget, rec, depth - 1)?;
        let r = introduce(local, b, args, budget, rec, depth - 1)?;
        return rec.prove_and_intro(l, r).ok();
    }
    local
        .known(goal, rec)
        .or_else(|| local.quantified(goal, rec))
}
