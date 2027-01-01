//! Pre-CNF bounded βη-normalization and duplicate check for raw lambda premises.
use super::*;

/// O(DAG size) check whether `term` contains any `CanonicalTerm::Lam` node (zero β/η redexes
/// can exist without a `Lam`, keeping pure FOF problems at zero overhead).
#[inline]
pub(super) fn has_lambda<G>(term: &CanonicalTerm<G>) -> bool {
    crate::dag::any([term], |n| matches!(n, CanonicalTerm::Lam(..)))
}

fn bounded_tree_size<G>(root: &CanonicalTerm<G>, cap: usize) -> usize {
    let mut count = 0usize;
    let mut stack = vec![root];
    while let Some(node) = stack.pop() {
        count += 1;
        if count > cap {
            return count;
        }
        match node {
            CanonicalTerm::App(a, b)
            | CanonicalTerm::And(a, b)
            | CanonicalTerm::Or(a, b)
            | CanonicalTerm::Imp(a, b)
            | CanonicalTerm::Eq(_, a, b) => {
                stack.push(b);
                stack.push(a);
            }
            CanonicalTerm::Not(a)
            | CanonicalTerm::Lam(_, a)
            | CanonicalTerm::Forall(_, a)
            | CanonicalTerm::Exists(_, a) => stack.push(a),
            _ => {}
        }
    }
    count
}

/// Count free occurrences of `Bound(0)` inside `body` (capped at `cap`).
fn count_free_zero<G>(body: &CanonicalTerm<G>, cap: usize) -> usize {
    let mut occ = 0usize;
    let mut stack = vec![(body, 0usize)];
    while let Some((node, depth)) = stack.pop() {
        match node {
            CanonicalTerm::Bound(i) if *i == depth => {
                occ += 1;
                if occ >= cap {
                    return occ;
                }
            }
            CanonicalTerm::App(a, b)
            | CanonicalTerm::And(a, b)
            | CanonicalTerm::Or(a, b)
            | CanonicalTerm::Imp(a, b)
            | CanonicalTerm::Eq(_, a, b) => {
                stack.push((b, depth));
                stack.push((a, depth));
            }
            CanonicalTerm::Not(a) => stack.push((a, depth)),
            CanonicalTerm::Lam(_, a)
            | CanonicalTerm::Forall(_, a)
            | CanonicalTerm::Exists(_, a) => stack.push((a, depth + 1)),
            _ => {}
        }
    }
    occ
}

/// Bounded pre-CNF βη-normalization guarded against term-size blowup (and kernel
/// `ConversionFailure::LimitExhausted`). Returns `Some(norm)` iff `norm != *term` and
/// `size(norm) <= min(2 * size(term) + 32, 2048)` within `max_steps` β/η steps.
/// Returns `None` if `term` has no lambdas, is already βη-normal, exceeds size/step bounds,
/// or hits work exhaustion (caller checks `work.check()`).
pub(super) fn beta_eta_norm_if_safe<G: Clone + PartialEq>(
    term: &CanonicalTerm<G>,
    max_steps: usize,
    work: &mut Work<'_>,
) -> Option<CanonicalTerm<G>> {
    if !has_lambda(term) {
        return None;
    }
    let orig_size = bounded_tree_size(term, 1024);
    if orig_size > 1024 {
        return None;
    }
    let max_growth = orig_size.saturating_mul(2).saturating_add(32).min(2048);
    let mut steps = max_steps;
    let mut node_budget = max_growth.saturating_mul(2).min(4096);
    let norm = beta_eta_norm_bounded(term, &mut steps, &mut node_budget, work)?;
    if norm == *term {
        return None;
    }
    if bounded_tree_size(&norm, max_growth + 1) > max_growth {
        return None;
    }
    Some(norm)
}

fn beta_eta_norm_bounded<G: Clone>(
    term: &CanonicalTerm<G>,
    steps: &mut usize,
    node_budget: &mut usize,
    work: &mut Work<'_>,
) -> Option<CanonicalTerm<G>> {
    work.charge(1)?;
    if *node_budget == 0 {
        return None;
    }
    *node_budget -= 1;
    Some(match term {
        CanonicalTerm::App(f, a) => {
            let fn_ = beta_eta_norm_bounded(f, steps, node_budget, work)?;
            let an = beta_eta_norm_bounded(a, steps, node_budget, work)?;
            if let CanonicalTerm::Lam(_, body) = &fn_ {
                if *steps == 0 {
                    return None;
                }
                let occ = count_free_zero(body, 9);
                if occ > 1 {
                    let arg_sz = bounded_tree_size(&an, *node_budget + 1);
                    let extra = (occ - 1).saturating_mul(arg_sz);
                    if extra > *node_budget {
                        return None;
                    }
                    *node_budget -= extra;
                }
                *steps -= 1;
                let inst = felix_core::instantiate_canonical(&an, body);
                return beta_eta_norm_bounded(&inst, steps, node_budget, work);
            }
            CanonicalTerm::App(Arc::new(fn_), Arc::new(an))
        }
        CanonicalTerm::Lam(ty, body) => {
            let bn = beta_eta_norm_bounded(body, steps, node_budget, work)?;
            if let CanonicalTerm::App(f, arg) = &bn {
                if matches!(arg.as_ref(), CanonicalTerm::Bound(0)) && !free_mentions_zero(f, 0) {
                    if *steps == 0 {
                        return None;
                    }
                    *steps -= 1;
                    return Some(unshift_one(f, 0));
                }
            }
            CanonicalTerm::Lam(ty.clone(), Arc::new(bn))
        }
        CanonicalTerm::Not(a) => {
            CanonicalTerm::Not(Arc::new(beta_eta_norm_bounded(a, steps, node_budget, work)?))
        }
        CanonicalTerm::And(a, b) => CanonicalTerm::And(
            Arc::new(beta_eta_norm_bounded(a, steps, node_budget, work)?),
            Arc::new(beta_eta_norm_bounded(b, steps, node_budget, work)?),
        ),
        CanonicalTerm::Or(a, b) => CanonicalTerm::Or(
            Arc::new(beta_eta_norm_bounded(a, steps, node_budget, work)?),
            Arc::new(beta_eta_norm_bounded(b, steps, node_budget, work)?),
        ),
        CanonicalTerm::Imp(a, b) => CanonicalTerm::Imp(
            Arc::new(beta_eta_norm_bounded(a, steps, node_budget, work)?),
            Arc::new(beta_eta_norm_bounded(b, steps, node_budget, work)?),
        ),
        CanonicalTerm::Eq(ty, a, b) => CanonicalTerm::Eq(
            ty.clone(),
            Arc::new(beta_eta_norm_bounded(a, steps, node_budget, work)?),
            Arc::new(beta_eta_norm_bounded(b, steps, node_budget, work)?),
        ),
        CanonicalTerm::Forall(ty, b) => CanonicalTerm::Forall(
            ty.clone(),
            Arc::new(beta_eta_norm_bounded(b, steps, node_budget, work)?),
        ),
        CanonicalTerm::Exists(ty, b) => CanonicalTerm::Exists(
            ty.clone(),
            Arc::new(beta_eta_norm_bounded(b, steps, node_budget, work)?),
        ),
        _ => term.clone(),
    })
}

pub(super) fn shadowed<G: Clone + Ord>(
    term: &CanonicalTerm<G>,
    ctx: &ProofContext<G>,
    work: &mut Work<'_>,
) -> Result<bool, IncompleteReason> {
    let Some(normal) = beta_eta_norm_if_safe(term, 256, work) else {
        work.check()?;
        return Ok(false);
    };
    work.spend(ctx.hypotheses().len())?;
    Ok(ctx.hypotheses().iter().any(|h| h.term() == &normal))
}

fn free_mentions_zero<G>(term: &CanonicalTerm<G>, depth: usize) -> bool {
    match term {
        CanonicalTerm::Bound(i) => *i == depth,
        CanonicalTerm::App(a, b)
        | CanonicalTerm::And(a, b)
        | CanonicalTerm::Or(a, b)
        | CanonicalTerm::Imp(a, b)
        | CanonicalTerm::Eq(_, a, b) => {
            free_mentions_zero(a, depth) || free_mentions_zero(b, depth)
        }
        CanonicalTerm::Not(a) => free_mentions_zero(a, depth),
        CanonicalTerm::Lam(_, b) | CanonicalTerm::Forall(_, b) | CanonicalTerm::Exists(_, b) => {
            free_mentions_zero(b, depth + 1)
        }
        _ => false,
    }
}

fn unshift_one<G: Clone>(term: &CanonicalTerm<G>, cutoff: usize) -> CanonicalTerm<G> {
    match term {
        CanonicalTerm::Bound(i) if *i > cutoff => CanonicalTerm::Bound(*i - 1),
        CanonicalTerm::App(a, b) => CanonicalTerm::App(
            Arc::new(unshift_one(a, cutoff)),
            Arc::new(unshift_one(b, cutoff)),
        ),
        CanonicalTerm::Lam(ty, b) => {
            CanonicalTerm::Lam(ty.clone(), Arc::new(unshift_one(b, cutoff + 1)))
        }
        CanonicalTerm::Not(a) => CanonicalTerm::Not(Arc::new(unshift_one(a, cutoff))),
        CanonicalTerm::And(a, b) => CanonicalTerm::And(
            Arc::new(unshift_one(a, cutoff)),
            Arc::new(unshift_one(b, cutoff)),
        ),
        CanonicalTerm::Or(a, b) => CanonicalTerm::Or(
            Arc::new(unshift_one(a, cutoff)),
            Arc::new(unshift_one(b, cutoff)),
        ),
        CanonicalTerm::Imp(a, b) => CanonicalTerm::Imp(
            Arc::new(unshift_one(a, cutoff)),
            Arc::new(unshift_one(b, cutoff)),
        ),
        CanonicalTerm::Eq(ty, a, b) => CanonicalTerm::Eq(
            ty.clone(),
            Arc::new(unshift_one(a, cutoff)),
            Arc::new(unshift_one(b, cutoff)),
        ),
        CanonicalTerm::Forall(ty, b) => {
            CanonicalTerm::Forall(ty.clone(), Arc::new(unshift_one(b, cutoff + 1)))
        }
        CanonicalTerm::Exists(ty, b) => {
            CanonicalTerm::Exists(ty.clone(), Arc::new(unshift_one(b, cutoff + 1)))
        }
        _ => term.clone(),
    }
}
