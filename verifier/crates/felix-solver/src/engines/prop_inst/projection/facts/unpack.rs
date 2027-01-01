//! Unpack a relation defined using existential tuples. An equation between
//! compound terms supplies component equations only through an explicit
//! implication or equivalence from the input problem.
use super::*;
use felix_core::{instantiate_canonical, shift_canonical};
use CoreType::{Prop, Set};
use Term::{And, App, Bound, Eq, Exists, Imp};

pub(super) fn open<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    source: BuiltProof<G>,
    depth: usize,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    if depth >= MAX_DEPTH || !budget.consume_work(1) {
        return None;
    }
    let Exists(Set, body) = source.statement().term() else {
        return None;
    };
    let scope = ctx.extend_binder(Set);
    let premise = scope.scoped_term(body).ok()?;
    let inner = scope.extend_hypothesis(premise.clone());
    let target = shift_canonical(1, 0, goal);
    let facts = backchain::quantified::conjuncts(body)?;
    let given = rec.use_hypothesis_in(&inner, 0).ok()?;
    let pf = if let Some(next) = facts.iter().find(|t| matches!(t, Exists(Set, ..))) {
        let nested = backchain::project(&inner, given, next, rec)?;
        open(&inner, &target, nested, depth + 1, budget, rec)?
    } else {
        let relation = facts.into_iter().find(
            |f| matches!(f,Eq(Set,x,y) if matches!((x.as_ref(),y.as_ref()),(App(..),App(..)))),
        )?;
        let eq = backchain::project(&inner, given, relation, rec)?;
        let components = decompose(&inner, eq, budget, rec)?;
        let condition = components.statement().clone();
        let child = inner.extend_hypothesis(condition.clone());
        let mut local = Local::new(&child, budget)?;
        let Exists(Set, out) = &target else {
            return None;
        };
        let mut found = None;
        for index in 0..=depth {
            if !budget.consume_work(1) {
                return None;
            }
            let witness = Bound(index);
            let instance = instantiate_canonical(&witness, out);
            let mut trial = rec.clone();
            if let Some(pf) = local.guard(&instance, budget, &mut trial, MAX_DEPTH) {
                let out = child.extend_binder(Set).scoped_term(out).ok()?;
                found = Some(
                    trial
                        .prove_exists_intro_in(&child, child.scoped_term(&witness).ok()?, out, pf)
                        .ok()?,
                );
                *rec = trial;
                break;
            }
            local.discard_cache();
        }
        let intro = rec.prove_imp_intro(condition, found?).ok()?;
        rec.prove_imp_elim(intro, components).ok()?
    };
    let branch = rec.prove_imp_intro(premise, pf).ok()?;
    rec.prove_exists_elim_in(ctx, source, ctx.scoped_term(goal).ok()?, branch)
        .ok()
}

pub(in super::super) fn decompose<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    source: BuiltProof<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    for (i, p) in rec.premises().iter().enumerate() {
        let (types, body) = strip_foralls(p.fact.term());
        if types.len() > MAX_DEPTH {
            continue;
        }
        let (from, to) = match body {
            Eq(Prop, l, r) | Imp(l, r) => (l, r),
            _ => continue,
        };
        if !matches!(to.as_ref(), And(..)) || !budget.consume_work(1) {
            continue;
        }
        let mut slots = vec![None; types.len()];
        if !match_pattern(from, source.statement().term(), slots.len(), 0, &mut slots) {
            continue;
        }
        let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        let proof = rec.use_premise_in(ctx, i).ok()?;
        let proof =
            backchain::apply_with(ctx, proof, args.len(), args.into_iter(), rec, |_, _| None)?;
        return match body {
            Eq(..) => rec.prove_eq_mp(proof, source).ok(),
            _ => rec.prove_imp_elim(proof, source).ok(),
        };
    }
    None
}
