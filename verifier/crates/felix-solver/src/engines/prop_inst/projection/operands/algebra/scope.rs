//! Local names for structures need the carrier and operation equations
//! proved about their values. Use equality substitution on an imported
//! package, then compose the projections needed for chained aliases.
use super::*;
use crate::engines::patterns::substitution::{build_leibniz_pred, replace_subterm};

const MAX_EXTRA: usize = 48;
type Name<'a, G> = (usize, &'a Term<G>, &'a Term<G>);
type Edge<'a, G> = (&'a Term<G>, &'a Term<G>, BuiltProof<G>);

pub(super) fn prepare<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    if ctx.hypotheses().len() > MAX_POOL_FACTS {
        return None;
    }
    let names = aliases(ctx);
    let mut facts = components(ctx, &names, budget, rec)?;
    import(ctx, &names, &mut facts, budget, rec)?;
    let equations = projections(ctx, &facts, rec)?;
    let extra = join(ctx, &equations, budget, rec)?;
    facts.extend(extra);
    combine(facts, rec)
}

fn aliases<G: Clone + Ord>(ctx: &ProofContext<G>) -> Vec<Name<'_, G>> {
    ctx.hypotheses()
        .iter()
        .enumerate()
        .filter_map(|(i, h)| {
            let Term::Eq(CoreType::Set, name, value) = h.term() else {
                return None;
            };
            if !matches!(name.as_ref(), Term::Bound(_))
                || !matches!(value.as_ref(), Term::Global(_))
            {
                return None;
            }
            Some((i, name.as_ref(), value.as_ref()))
        })
        .take(MAX_DEPTH)
        .collect()
}

fn components<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    names: &[Name<'_, G>],
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<Vec<BuiltProof<G>>> {
    let mut facts = Vec::new();
    // A local description may identify a component only under its
    // locally bound name. Transport it also to the concrete structure.
    for (i, hyp) in ctx.hypotheses().iter().enumerate() {
        for part in backchain::quantified::conjuncts(hyp.term())? {
            let Term::Eq(CoreType::Set, l, r) = part else {
                continue;
            };
            let Term::App(f, x) = l.as_ref() else {
                continue;
            };
            if !matches!(f.as_ref(), Term::Global(_)) || !matches!(r.as_ref(), Term::Global(_)) {
                continue;
            }
            let Some(&(j, _, _)) = names.iter().find(|(_, name, _)| *name == x.as_ref()) else {
                continue;
            };
            if !budget.consume_work(1) || facts.len() >= MAX_DEPTH {
                return None;
            }
            let source = rec.use_hypothesis_in(ctx, i).ok()?;
            let eq = if part == hyp.term() {
                source
            } else {
                backchain::project(ctx, source, part, rec)?
            };
            let named = rec.use_hypothesis_in(ctx, j).ok()?;
            let rev = rec.prove_symm_in(ctx, named).ok()?;
            let func = rec.prove_refl(&ctx.scoped_term(f).ok()?).ok()?;
            let edge = rec.prove_cong_app(func, rev).ok()?;
            facts.push(rec.prove_trans_in(ctx, edge, eq).ok()?);
        }
    }
    Some(facts)
}

fn import<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    names: &[Name<'_, G>],
    facts: &mut Vec<BuiltProof<G>>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<()> {
    for (i, p) in rec.premises().iter().enumerate().take(MAX_RULES) {
        let t = p.fact.term();
        if !matches!(
            t,
            Term::Eq(CoreType::Set, ..) | Term::And(..) | Term::App(..)
        ) || prop_term_size_bounded(t, 256) > 256
        {
            continue;
        }
        if facts.len() >= MAX_EXTRA || !budget.consume_work(1) {
            return None;
        }
        let source = rec.use_premise_in(ctx, i).ok()?;
        facts.push(source.clone());
        for &(j, name, value) in names {
            let (next, changed) = replace_subterm(t, value, name, 0);
            if !changed {
                continue;
            }
            if facts.len() >= MAX_EXTRA || !budget.consume_work(1) {
                return None;
            }
            let predicate = build_leibniz_pred(t, value)?;
            let equality = rec.use_hypothesis_in(ctx, j).ok()?;
            let reverse = rec.prove_symm_in(ctx, equality).ok()?;
            let named = rec
                .prove_subst_eq_in(ctx, source.clone(), reverse, &predicate, &next)
                .ok()?;
            facts.push(named);
        }
    }
    Some(())
}

fn projections<'a, G: Clone + Ord>(
    ctx: &ProofContext<G>,
    facts: &'a [BuiltProof<G>],
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<Vec<Edge<'a, G>>> {
    let mut equations = Vec::new();
    for fact in facts {
        for part in backchain::quantified::conjuncts(fact.statement().term())? {
            let Term::Eq(CoreType::Set, l, r) = part else {
                continue;
            };
            if equations.len() >= MAX_EXTRA {
                return None;
            }
            let step = if part == fact.statement().term() {
                fact.clone()
            } else {
                backchain::project(ctx, fact.clone(), part, rec)?
            };
            equations.push((l.as_ref(), r.as_ref(), step));
        }
    }
    Some(equations)
}

fn join<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    edges: &[Edge<'_, G>],
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<Vec<BuiltProof<G>>> {
    let mut result = Vec::new();
    for (i, (l, r, proof)) in edges.iter().enumerate() {
        for (j, (s, t, other)) in edges.iter().enumerate() {
            if i == j {
                continue;
            }
            let reverse = r == t && j > i && l != s;
            if !reverse && (r != s || l == t) {
                continue;
            }
            if !budget.consume_work(1) {
                return None;
            }
            let next = if reverse {
                rec.prove_symm_in(ctx, other.clone()).ok()?
            } else {
                other.clone()
            };
            result.push(rec.prove_trans_in(ctx, proof.clone(), next).ok()?);
            if result.len() >= MAX_EXTRA {
                return Some(result);
            }
        }
    }
    Some(result)
}

fn combine<G: Clone + Ord>(
    mut facts: Vec<BuiltProof<G>>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    while facts.len() > 1 {
        let mut next = Vec::new();
        let mut iter = facts.into_iter();
        while let Some(left) = iter.next() {
            next.push(if let Some(right) = iter.next() {
                rec.prove_and_intro(left, right).ok()?
            } else {
                left
            });
        }
        facts = next;
    }
    facts.pop()
}
