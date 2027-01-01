//! Guarded rules whose arguments are hidden behind a local equality, or
//! whose existential conclusion groups conjuncts differently from the goal.
//! Reassociation is a search hint. Projection and existential elimination
//! reconstruct every changed formula in the kernel.
use super::*;
use felix_core::shift_canonical;
mod index;
pub(in crate::engines::prop_inst) use index::AtomIndex;
#[cfg(test)]
mod tests;

fn relevant<G: Clone + Eq>(rule: &CanonicalTerm<G>, head: &CanonicalTerm<G>) -> bool {
    use CanonicalTerm::*;
    let mut tail = rule;
    let mut quantified = false;
    for _ in 0..MAX_SPINE {
        match tail {
            Forall(_, body) => tail = body,
            Imp(guard, body) => {
                quantified |= matches!(guard.as_ref(), Forall(..) | Exists(..));
                tail = body;
            }
            App(..) => return quantified && tail.application_spine().0 == head,
            _ => return false,
        }
    }
    false
}

pub(super) fn applied<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    use CanonicalTerm::*;
    let ctx = problem.ctx;
    let goal = problem.goal.term();
    let (head, args) = goal.application_spine();
    if args.len() > MAX_SPINE
        || problem.premises.len() > 64
        || !problem
            .premises
            .iter()
            .any(|p| relevant(p.fact.term(), head))
    {
        return None;
    }
    let mut trial = rec.clone();
    if let Some(pf) = prove(ctx, goal, budget, &mut trial, MAX_DEPTH) {
        *rec = trial;
        return Some(pf);
    }
    // Change just one application argument, and only using an actual
    // equality. Avoid searching combinations of unrelated substitutions.
    for (ix, h) in ctx.hypotheses().iter().enumerate() {
        let Eq(_, left, right) = h.term() else {
            continue;
        };
        for (position, &arg) in args.iter().enumerate() {
            let (replacement, reverse) = if arg == left.as_ref() {
                (right, false)
            } else if arg == right.as_ref() {
                (left, true)
            } else {
                continue;
            };
            if replacement.as_ref() == arg {
                continue;
            }
            if !budget.consume_work(1) {
                return None;
            }
            let rewritten = args.iter().enumerate().fold(head.clone(), |f, (i, &x)| {
                CanonicalTerm::app(
                    f,
                    if i == position {
                        replacement.as_ref().clone()
                    } else {
                        x.clone()
                    },
                )
            });
            let mut trial = rec.clone();
            let Some(pf) = prove(ctx, &rewritten, budget, &mut trial, MAX_DEPTH) else {
                continue;
            };
            let alias = trial.use_hypothesis_in(ctx, ix).ok()?;
            let mut eq = trial.prove_refl(&ctx.scoped_term(head).ok()?).ok()?;
            for (i, &x) in args.iter().enumerate() {
                let step = if i != position {
                    trial.prove_refl(&ctx.scoped_term(x).ok()?).ok()?
                } else if reverse {
                    alias.clone()
                } else {
                    trial.prove_symm_in(ctx, alias.clone()).ok()?
                };
                eq = trial.prove_cong_app(eq, step).ok()?;
            }
            let proof = trial.prove_eq_mp(eq, pf).ok()?;
            *rec = trial;
            return Some(proof);
        }
    }
    None
}

pub(in crate::engines) fn conjuncts<G>(term: &CanonicalTerm<G>) -> Option<Vec<&CanonicalTerm<G>>> {
    let mut result = vec![];
    let mut pending = vec![term];
    while let Some(cur) = pending.pop() {
        if pending.len() + result.len() >= MAX_SPINE {
            return None;
        }
        if let CanonicalTerm::And(a, b) = cur {
            pending.push(b);
            pending.push(a);
        } else {
            result.push(cur);
        }
    }
    Some(result)
}

/// Only outer rule arguments are flexible. The witnesses stay rigid under
/// their original binders. Greedy matching avoids factorial permutations.
pub(super) fn match_exists<G: Clone + Ord>(
    mut pattern: &CanonicalTerm<G>,
    mut goal: &CanonicalTerm<G>,
    slots: &mut [Option<CanonicalTerm<G>>],
    budget: &mut BudgetTracker,
) -> bool {
    use CanonicalTerm::Exists;
    let mut inner = 0;
    while let (Exists(a, p), Exists(b, g)) = (pattern, goal) {
        if a != b || inner >= MAX_DEPTH {
            return false;
        }
        inner += 1;
        pattern = p;
        goal = g;
    }
    if inner == 0 {
        return false;
    }
    let (Some(patterns), Some(targets)) = (conjuncts(pattern), conjuncts(goal)) else {
        return false;
    };
    if patterns.len() < targets.len() || targets.len() < 2 {
        return false;
    }
    let same_size = patterns.len() == targets.len();
    slots.fill(None);
    let mut used = vec![false; targets.len()];
    'patterns: for pat in patterns {
        for (i, target) in targets.iter().enumerate() {
            if used[i] {
                continue;
            }
            if !budget.consume_work(1) {
                return false;
            }
            let mut test = slots.to_vec();
            if match_pattern(pat, target, slots.len(), inner, &mut test) {
                used[i] = true;
                slots.clone_from_slice(&test);
                continue 'patterns;
            }
        }
    }
    let missing = used.into_iter().filter(|b| !*b).count();
    missing == 0
        || (same_size && missing == 1 && targets.len() >= 3 && budget.remaining_work() >= 96)
}

/// A rule returning witnesses can have additional parameters used only
/// by its assumptions. Recover these from the typed local facts, with
/// all candidate values subsequently checked against every guard.
pub(in crate::engines::prop_inst) fn bind_inputs<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    mut rule: &CanonicalTerm<G>,
    slots: &mut [Option<CanonicalTerm<G>>],
    budget: &mut BudgetTracker,
) -> Option<()> {
    use CanonicalTerm::*;
    for _ in 0..slots.len() {
        let Forall(CoreType::Set, b) = rule else {
            return None;
        };
        rule = b;
    }
    let mut known = AtomIndex::new();
    for h in ctx.hypotheses() {
        if let Some(atoms) = conjuncts(h.term()) {
            for atom in atoms.into_iter().filter(|a| matches!(a, App(..))) {
                known.insert(atom, budget)?;
            }
        }
    }
    while let Imp(g, b) = rule {
        if !budget.consume_work(1) {
            return None;
        }
        if matches!(g.as_ref(), App(..)) {
            known.matching(g, slots, budget);
            if slots.iter().all(Option::is_some) {
                break;
            }
        }
        rule = b;
    }
    Some(())
}

/// Open each existing witness and reintroduce it at the same type and
/// position. The proof under the binder is closed before elimination.
pub(in crate::engines::prop_inst) fn regroup<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    source: BuiltProof<G>,
    goal: &CanonicalTerm<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    open(ctx, source, goal, budget, rec, depth, 0)
}

fn open<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    source: BuiltProof<G>,
    goal: &CanonicalTerm<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
    opened: usize,
) -> Option<BuiltProof<G>> {
    use CanonicalTerm::*;
    if depth == 0 || !budget.consume_work(1) {
        return None;
    }
    if source.statement().term() == goal {
        return Some(source);
    }
    // A guarded existential may store some properties of the first
    // witness before the next existential. Keep those projections in
    // scope while descending through the remaining binders.
    if matches!(goal, Exists(..)) && matches!(source.statement().term(), And(..)) {
        for part in conjuncts(source.statement().term())? {
            if !matches!(part, Exists(..)) || !budget.consume_work(1) {
                continue;
            }
            let mut trial = rec.clone();
            let sub = project(ctx, source.clone(), part, &mut trial)?;
            if let Some(pf) = open(ctx, sub, goal, budget, &mut trial, depth - 1, opened) {
                *rec = trial;
                return Some(pf);
            }
        }
        return None;
    }
    if let (Exists(a, old), Exists(b, new)) = (source.statement().term(), goal) {
        if a != b {
            return None;
        }
        let child = ctx.extend_binder(a.clone());
        let hyp = child.scoped_term(old).ok()?;
        let ext = child.extend_hypothesis(hyp.clone());
        let fact = rec.use_hypothesis_in(&ext, 0).ok()?;
        let inner = open(&ext, fact, new, budget, rec, depth - 1, opened + 1)?;
        let subject = ext.scoped_term(&Bound(0)).ok()?;
        let body = ext
            .extend_binder(b.clone())
            .scoped_term(&shift_canonical(1, 1, new))
            .ok()?;
        let intro = rec.prove_exists_intro_in(&ext, subject, body, inner).ok()?;
        let arrow = rec.prove_imp_intro(hyp, intro).ok()?;
        return rec
            .prove_exists_elim_in(ctx, source, ctx.scoped_term(goal).ok()?, arrow)
            .ok();
    }
    witnesses::repack(ctx, opened, goal, budget, rec)
}
