//! Rewrite only a side that disagrees with its target. A local operator
//! name may have several aliases. Match the syntactic constructor first,
//! then use proven aliases at positions where the pattern requires one.
use super::*;

pub(super) fn align<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    a: &Term<G>,
    b: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
    nested: bool,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !budget.consume_work(1) {
        return None;
    }
    if local.compatible(a, b, 2 * MAX_DEPTH) {
        return local.congruence(a, b, rec);
    }
    for (x, y, flip) in [(a, b, false), (b, a, true)] {
        if !matches!(x, Term::App(..)) {
            continue;
        }
        let mut trial = rec.clone();
        let step = if nested {
            reduce(local, x, budget, &mut trial, MAX_DEPTH)
        } else {
            apply(local, x, budget, &mut trial)
        };
        let Some(step) = step else {
            local.discard_cache();
            continue;
        };
        let Term::Eq(_, _, next) = step.statement().term() else {
            return None;
        };
        if next.as_ref() == x || prop_term_size_bounded(next, 512) > 512 {
            local.discard_cache();
            continue;
        }
        let Some(rest) = align(local, next, y, budget, &mut trial, depth - 1, nested) else {
            local.discard_cache();
            continue;
        };
        let forward = trial.prove_trans_in(local.ctx, step, rest).ok()?;
        let proof = if flip {
            trial.prove_symm_in(local.ctx, forward).ok()?
        } else {
            forward
        };
        *rec = trial;
        return Some(proof);
    }
    let (Term::App(f, x), Term::App(g, y)) = (a, b) else {
        return None;
    };
    let fun = align(local, f, g, budget, rec, depth - 1, nested)?;
    let arg = align(local, x, y, budget, rec, depth - 1, nested)?;
    rec.prove_cong_app(fun, arg).ok()
}

/// Expose a redex beneath a constructor when no outer rule matches.
/// Contextual equations must decrease size, so operation aliases that
/// merely rename an operator do not cycle.
fn reduce<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    t: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    let Term::App(f, x) = t else {
        return None;
    };
    if depth == 0 || !budget.consume_work(1) {
        return None;
    }
    if let Some(rule) = apply(local, t, budget, rec) {
        return Some(rule);
    }
    let size = prop_term_size_bounded(t, 512);
    let ctx = local.ctx;
    for atom in joint::atoms(ctx) {
        let Term::Eq(CoreType::Set, l, r) = atom else {
            continue;
        };
        if !matches!(l.as_ref(), Term::App(..))
            || l.application_spine().0 != t.application_spine().0
            || prop_term_size_bounded(r, size) >= size
            || !local.compatible(t, l, MAX_DEPTH)
        {
            continue;
        }
        if !budget.consume_work(1) {
            return None;
        }
        let head = local.congruence(t, l, rec)?;
        let fact = local.known(atom, rec)?;
        return rec.prove_trans_in(ctx, head, fact).ok();
    }
    if let Some(step) = reduce(local, f, budget, rec, depth - 1) {
        let arg = rec.prove_refl(&ctx.scoped_term(x).ok()?).ok()?;
        return rec.prove_cong_app(step, arg).ok();
    }
    let step = reduce(local, x, budget, rec, depth - 1)?;
    let fun = rec.prove_refl(&ctx.scoped_term(f).ok()?).ok()?;
    rec.prove_cong_app(fun, step).ok()
}

fn apply<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    t: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let ctx = local.ctx;
    let (op, args) = t.application_spine();
    for (i, p) in rec.premises().iter().enumerate().take(MAX_RULES) {
        let (n, steps, tail) = conclusion(p.fact.term());
        let Term::Eq(CoreType::Set, a, b) = tail else {
            continue;
        };
        if n == 0 || n > MAX_DEPTH || steps > MAX_DEPTH * 2 || same_shape(a, b, MAX_DEPTH) {
            continue;
        }
        let (head, inputs) = a.application_spine();
        if head != op || inputs.len() != args.len() {
            continue;
        }
        if !budget.consume_work(1) {
            return None;
        }
        let mut slots = vec![None; n];
        if !matches(local, a, t, &mut slots, MAX_DEPTH) {
            continue;
        }
        if slots.iter().any(Option::is_none) {
            fill(local, p.fact.term(), &mut slots, budget)?;
        }
        let Some(values) = slots.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        let instance = instantiate_many(a, &values);
        if !local.compatible(t, &instance, MAX_DEPTH) {
            continue;
        }
        let mut trial = rec.clone();
        let source = trial.use_premise_in(ctx, i).ok()?;
        let Some(pf) = backchain::apply_with(
            ctx,
            source,
            steps,
            values.into_iter(),
            &mut trial,
            |g, r| local.input(g, budget, r, MAX_DEPTH),
        ) else {
            local.discard_cache();
            continue;
        };
        let pre = local.congruence(t, &instance, &mut trial)?;
        let proof = trial.prove_trans_in(ctx, pre, pf).ok()?;
        *rec = trial;
        return Some(proof);
    }
    None
}

fn matches<G: Clone + Ord>(
    local: &Local<'_, G>,
    p: &Term<G>,
    t: &Term<G>,
    slots: &mut [Option<Term<G>>],
    depth: usize,
) -> bool {
    if depth == 0 {
        return false;
    }
    if let (Term::App(f, x), Term::App(g, y)) = (p, t) {
        let mut trial = slots.to_vec();
        if matches(local, f, g, &mut trial, depth - 1)
            && matches(local, x, y, &mut trial, depth - 1)
        {
            slots.clone_from_slice(&trial);
            return true;
        }
    }
    local.matches(p, t, slots, depth)
}

/// Pure permutations are not oriented rewrites. The bidirectional
/// factor search handles those separately.
fn same_shape<G: Eq>(a: &Term<G>, b: &Term<G>, depth: usize) -> bool {
    if depth == 0 {
        return true;
    }
    match (a, b) {
        (Term::Bound(_), Term::Bound(_)) => true,
        (Term::App(f, x), Term::App(g, y)) => {
            same_shape(f, g, depth - 1) && same_shape(x, y, depth - 1)
        }
        _ => a == b,
    }
}

fn fill<G: Clone + Ord>(
    local: &Local<'_, G>,
    mut rule: &Term<G>,
    slots: &mut [Option<Term<G>>],
    budget: &mut BudgetTracker,
) -> Option<()> {
    let facts = joint::atoms(local.ctx);
    let mut n = slots.len();
    while let Term::Forall(_, b) | Term::Imp(_, b) = rule {
        if let Term::Imp(a, _) = rule {
            // The guard may precede more parameters. Place all its
            // variables in the same scope as the conclusion.
            let pattern = felix_core::shift_canonical(n, 0, a);
            for &h in &facts {
                if pattern.application_spine().0 != h.application_spine().0 {
                    continue;
                }
                if !budget.consume_work(1) {
                    return None;
                }
                let mut next = slots.to_vec();
                if local.matches(&pattern, h, &mut next, MAX_DEPTH)
                    && next.iter().all(Option::is_some)
                {
                    slots.clone_from_slice(&next);
                    return Some(());
                }
            }
        } else {
            n = n.checked_sub(1)?;
        }
        rule = b;
    }
    Some(())
}
