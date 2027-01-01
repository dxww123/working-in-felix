//! A conjunct can itself be a guarded universal, such as the elimination
//! rule of a closure operation. Match its result against the goal before
//! specializing the outer theorem. Inputs can come from another projection
//! of that theorem, optionally unfolded through a supplied equivalence.
use super::*;

fn specialize<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    index: usize,
    part: &Term<G>,
    mut slots: Vec<Option<Term<G>>>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let rule = rec.premises()[index].fact.term();
    let (types, mut rest) = strip_foralls(rule);
    if types.len() != slots.len() || types.iter().any(|t| *t != CoreType::Set) {
        return None;
    }
    let mut steps = slots.len();
    while let Term::Imp(guard, tail) = rest {
        if !budget.consume_work(1) {
            return None;
        }
        steps += 1;
        rest = tail;
        if let Some(next) = witness::defined(guard, &slots) {
            slots = next;
        }
    }
    if slots.iter().any(Option::is_none) {
        local.bind_from_atoms(rule, &mut slots, budget)?;
    }
    let args = slots.into_iter().collect::<Option<Vec<_>>>()?;
    let selected = instantiate_many(part, &args);
    let theorem = rec.use_premise_in(local.ctx, index).ok()?;
    let whole = backchain::apply_with(local.ctx, theorem, steps, args.into_iter(), rec, |g, r| {
        if let Term::Eq(_, x, y) = g {
            if x == y {
                return r.prove_refl(&local.ctx.scoped_term(x).ok()?).ok();
            }
        }
        local.known(g, r)
    })?;
    backchain::project(local.ctx, whole, &selected, rec)
}

fn atom<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    index: usize,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    if let Some(known) = local.known(goal, rec) {
        return Some(known);
    }
    let (n, _, body) = conclusion(rec.premises()[index].fact.term());
    for part in backchain::conjuncts(body)? {
        if !budget.consume_work(1) {
            return None;
        }
        if matches!(part, Term::App(..)) {
            let mut slots = vec![None; n];
            if match_pattern(part, goal, n, 0, &mut slots) {
                let mark = rec.checkpoint();
                if let Some(pf) = specialize(local, index, part, slots, budget, rec) {
                    return Some(pf);
                }
                local.discard_cache();
                rec.rollback(mark);
                if rec.rejection().is_some() {
                    return None;
                }
            }
        }
    }
    None
}

fn input<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    index: usize,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !budget.consume_work(1) {
        return None;
    }
    if let Term::And(a, b) = goal {
        let left = input(local, index, a, budget, rec, depth - 1)?;
        let right = input(local, index, b, budget, rec, depth - 1)?;
        return rec.prove_and_intro(left, right).ok();
    }
    if !matches!(goal, Term::App(..)) {
        return local.known(goal, rec);
    }
    if let Some(pf) = atom(local, index, goal, budget, rec) {
        return Some(pf);
    }
    if rec.rejection().is_some() {
        return None;
    }
    for (i, p) in rec.premises().iter().take(MAX_RULES).enumerate() {
        let (n, steps, end) = conclusion(p.fact.term());
        let Term::Eq(CoreType::Prop, left, right) = end else {
            continue;
        };
        if n != steps || n > MAX_DEPTH || !matches!(right.as_ref(), Term::And(..)) {
            continue;
        }
        for part in backchain::conjuncts(right)? {
            if !budget.consume_work(1) {
                return None;
            }
            let mut slots = vec![None; n];
            if !match_pattern(part, goal, n, 0, &mut slots) {
                continue;
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            let need = instantiate_many(left, &args);
            let proof = atom(local, index, &need, budget, rec)?;
            let source = rec.use_premise_in(local.ctx, i).ok()?;
            let eq =
                backchain::apply_with(local.ctx, source, n, args.into_iter(), rec, |_, _| None)?;
            let unfolded = rec.prove_eq_mp(eq, proof).ok()?;
            return backchain::project(local.ctx, unfolded, goal, rec);
        }
    }
    None
}

// Direct projections have priority. Only defer rules whose guarded output
// has the same rigid head as the goal.
pub(super) fn relevant<G: Eq>(mut t: &Term<G>, goal: &Term<G>) -> bool {
    let mut guarded = false;
    for _ in 0..MAX_DEPTH {
        match t {
            Term::Forall(CoreType::Set, b) if !guarded => t = b,
            Term::Imp(_, b) => {
                guarded = true;
                t = b;
            }
            Term::App(..) if guarded => {
                let mut actual = goal;
                for _ in 0..MAX_DEPTH {
                    match (t, actual) {
                        (Term::App(f, _), Term::App(g, _)) => {
                            t = f;
                            actual = g;
                        }
                        _ => {
                            return matches!(t, Term::Global(_) | Term::Intrinsic(_)) && t == actual
                        }
                    }
                }
                return false;
            }
            _ => return false,
        }
    }
    false
}

pub(super) fn derive<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    index: usize,
    part: &Term<G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let (k, steps, target) = conclusion(part);
    let (n, _, _) = conclusion(rec.premises()[index].fact.term());
    let mut slots = vec![None; n + k];
    if !local.match_output(target, goal, &mut slots, budget, MAX_DEPTH) {
        return None;
    }
    let args = slots.split_off(n).into_iter().collect::<Option<Vec<_>>>()?;
    let under = specialize(local, index, part, slots, budget, rec)?;
    let pf = backchain::apply_with(local.ctx, under, steps, args.into_iter(), rec, |g, r| {
        input(local, index, g, budget, r, MAX_DEPTH)
    })?;
    if pf.statement().term() == goal {
        return Some(pf);
    }
    let eq = local.by_components(pf.statement().term(), goal, budget, rec, MAX_DEPTH)?;
    rec.prove_eq_mp(eq, pf).ok()
}
