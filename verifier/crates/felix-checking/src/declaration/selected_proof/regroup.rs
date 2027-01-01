//! Transport between two parenthesizations of the same conjunction.
//! Work only under matching logical binders. Never move an item across a
//! quantifier or an implication, and preserve repeated occurrences.
use crate::identity::GlobalId;
use crate::kernel_helpers::{self as kernel, Build, Ctx, Proof, Term};
use felix_core::{CanonicalTerm, CoreType, ScopedCheckedCore};
use felix_kernel::{
    conjunction_introduction_proof, conjunction_left_proof, conjunction_right_proof,
};

// Bound both the speculative match and the proof reconstruction. If either
// runs out of work, the caller can still try the existing search paths.
const WORK: usize = 8192;
const DEPTH: usize = 96;

// Visit shared subterms once per occurrence to preserve multiplicities.
// Reverse order lets assemble consume the leftmost leaf with pop().
fn split<T>(
    value: T,
    fuel: &mut usize,
    mut children: impl FnMut(&T) -> Build<Option<(T, T)>>,
) -> Build<Vec<T>> {
    let mut stack = vec![value];
    let mut out = Vec::new();
    while let Some(t) = stack.pop() {
        *fuel = fuel.checked_sub(1).ok_or("conjunction work limit")?;
        if let Some((l, r)) = children(&t)? {
            stack.push(l);
            stack.push(r);
        } else {
            out.push(t);
        }
    }
    Ok(out)
}

fn assemble<T>(
    shape: &Term,
    leaves: &mut Vec<T>,
    depth: usize,
    fuel: &mut usize,
    visit: &mut impl FnMut(T, &Term, usize, &mut usize) -> Build<T>,
    join: fn(T, T) -> Build<T>,
) -> Build<T> {
    if let CanonicalTerm::And(l, r) = shape {
        let next = depth.checked_sub(1).ok_or("conjunction depth limit")?;
        *fuel = fuel.checked_sub(1).ok_or("conjunction work limit")?;
        let a = assemble(l, leaves, next, fuel, visit, join)?;
        let b = assemble(r, leaves, next, fuel, visit, join)?;
        join(a, b)
    } else {
        visit(leaves.pop().ok_or("missing conjunct")?, shape, depth, fuel)
    }
}

/// Copy the concrete goal's leaves into the cited result's grouping. The
/// usual selected matcher still checks every binder, argument and premise.
fn align(goal: Term, shape: &Term, depth: usize, fuel: &mut usize) -> Build<Term> {
    use CanonicalTerm::*;
    let next = depth.checked_sub(1).ok_or("logical depth limit")?;
    *fuel = fuel.checked_sub(1).ok_or("logical work limit")?;
    match (&goal, shape) {
        (And(..), And(..)) => {
            let mut xs = split(goal, fuel, |t| {
                Ok(match t {
                    And(a, b) => Some(((**a).clone(), (**b).clone())),
                    _ => None,
                })
            })?;
            let regrouped = assemble(shape, &mut xs, depth, fuel, &mut align, |l, r| {
                Ok(Term::and(l, r))
            })?;
            if !xs.is_empty() {
                return Err("extra conjunct".into());
            }
            Ok(regrouped)
        }
        (Exists(a, x), Exists(b, y)) if a == b => Ok(Term::exists(
            a.clone(),
            align((**x).clone(), y, next, fuel)?,
        )),
        (Forall(a, x), Forall(b, y)) if a == b => Ok(Term::forall(
            a.clone(),
            align((**x).clone(), y, next, fuel)?,
        )),
        (Imp(a, b), Imp(x, y)) => Ok(Term::imp(
            align((**a).clone(), x, next, fuel)?,
            align((**b).clone(), y, next, fuel)?,
        )),
        _ => Ok(goal),
    }
}

pub(super) fn aligned_goal(
    ctx: &Ctx,
    goal: &Term,
    pattern: &Term,
) -> Option<ScopedCheckedCore<GlobalId>> {
    if !matches!((goal, pattern), (Term::Exists(..), Term::Exists(..))) {
        return None;
    }
    let mut fuel = WORK;
    let aligned = align(goal.clone(), pattern, DEPTH, &mut fuel).ok()?;
    if aligned == *goal {
        return None;
    }
    ctx.scoped_term(&aligned).ok()
}

/// Convert the derived statement back to the requested grouping, including
/// contravariance in antecedents. Every step uses existing kernel rules.
fn transport(ctx: &Ctx, proof: Proof, goal: &Term, depth: usize, fuel: &mut usize) -> Build {
    use CanonicalTerm::*;
    let source = proof.statement().term();
    if source == goal {
        return Ok(proof);
    }
    let next = depth.checked_sub(1).ok_or("logical depth limit")?;
    *fuel = fuel.checked_sub(1).ok_or("logical work limit")?;
    match (source, goal) {
        (And(..), And(..)) => {
            let mut xs = split(proof, fuel, |p| {
                if !matches!(p.statement().term(), And(..)) {
                    return Ok(None);
                }
                Ok(Some((
                    conjunction_left_proof(p.clone()).map_err(|_| "left projection")?,
                    conjunction_right_proof(p.clone()).map_err(|_| "right projection")?,
                )))
            })?;
            let result = assemble(
                goal,
                &mut xs,
                depth,
                fuel,
                &mut |p, t, d, w| transport(ctx, p, t, d, w),
                |l, r| conjunction_introduction_proof(l, r).map_err(|_| "join failed".into()),
            )?;
            if !xs.is_empty() {
                return Err("extra conjunct".into());
            }
            Ok(result)
        }
        // Open the source and reuse its very same witness at index zero.
        (Exists(CoreType::Set, _), Exists(CoreType::Set, body)) => {
            kernel::exists_e(ctx, proof, goal, |inner| {
                let p = transport(inner, kernel::indexed_hyp(inner, 0)?, body, next, fuel)?;
                kernel::exists_i(inner, &kernel::shift(goal), &Bound(0), p)
            })
        }
        // Introduce the source as a hypothesis so extending the binder
        // context shifts any free variables in the source as well.
        (Forall(CoreType::Set, _), Forall(CoreType::Set, body)) => {
            kernel::with_proof(ctx, proof, |extended| {
                kernel::introduce_set_foralls(extended, 1, |inner| {
                    let p = kernel::specialize(inner, kernel::indexed_hyp(inner, 0)?, &[Bound(0)])?;
                    transport(inner, p, body, next, fuel)
                })
            })
        }
        (Imp(prem, _), Imp(want, concl)) => kernel::assume(ctx, want, |inner| {
            let guard = transport(inner, kernel::indexed_hyp(inner, 0)?, prem, next, fuel)?;
            let p = kernel::mp(proof.weaken_hypotheses(1), guard)?;
            transport(inner, p, concl, next, fuel)
        }),
        _ => Err("different propositions".into()),
    }
}

pub(super) fn prove(ctx: &Ctx, proof: Proof, target: &Term) -> Option<Proof> {
    let mut fuel = WORK;
    let result = transport(ctx, proof, target, DEPTH, &mut fuel).ok()?;
    (result.statement().term() == target).then_some(result)
}
