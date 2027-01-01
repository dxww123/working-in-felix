//! Expand a pair of defined predicates and lift a pointwise relation between
//! their bodies. Directional local definitions are substituted once, in
//! binder order. The substitution trace is also used to close the proof.
use super::*;
use crate::engines::patterns::substitution::{build_leibniz_pred, replace_subterm};
use CoreType::Set;
use Term::App;

pub(super) fn relevant<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> bool {
    let Eq(Prop, a, b) = p.goal.term() else {
        return false;
    };
    if !matches!((a.as_ref(), b.as_ref()), (App(..), App(..))) {
        return false;
    }
    // The connecting law may relate the atomic bodies directly or
    // relate quantified subformulas beneath the outer guards.
    [a,b].iter().all(|term|
        p.premises.iter().any(|r|matches!(conclusion(r.fact.term()).2,Eq(Prop,x,y)
            if x.application_spine().0==term.application_spine().0 && matches!(y.as_ref(),And(..)|Forall(..)|Exists(..))))
    ) && p.ctx.hypotheses().iter().any(|h|matches!(h.term(),Forall(..)) &&
        matches!(conclusion(h.term()).2,Eq(Prop,..)))
}

struct Alias<'a, G> {
    index: usize,
    name: &'a Term<G>,
    value: &'a Term<G>,
}
struct Rewrite<'a, G> {
    index: usize,
    name: &'a Term<G>,
    old: Term<G>,
}

fn expand<'a, G: Clone + Ord>(
    aliases: &[Alias<'a, G>],
    source: &Term<G>,
    budget: &mut BudgetTracker,
) -> Option<(Term<G>, Vec<Rewrite<'a, G>>)> {
    let mut steps = Vec::new();
    let mut t = source.clone();
    for a in aliases {
        if !budget.consume_work(1) {
            return None;
        }
        let (next, found) = replace_subterm(&t, a.name, a.value, 0);
        if !found {
            continue;
        }
        if prop_term_size_bounded(&next, 1024) > 1024 {
            return None;
        }
        steps.push(Rewrite {
            index: a.index,
            name: a.name,
            old: t,
        });
        t = next;
    }
    Some((t, steps))
}

pub(super) fn derive<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let ctx = p.ctx;
    let mut aliases: Vec<_> = ctx
        .hypotheses()
        .iter()
        .enumerate()
        .filter_map(|(index, h)| {
            let Eq(Set, x, y) = h.term() else {
                return None;
            };
            let Bound(v) = x.as_ref() else {
                return None;
            };
            if contains_bound_below(y, v + 1) || prop_term_size_bounded(y, 64) > 64 {
                return None;
            }
            Some(Alias {
                index,
                name: x.as_ref(),
                value: y.as_ref(),
            })
        })
        .collect();
    if aliases.len() > MAX_RULES {
        return None;
    }
    aliases.sort_by_key(|a| a.name);
    aliases.dedup_by_key(|a| a.name);
    let (goal, steps) = expand(&aliases, p.goal.term(), budget)?;
    let Eq(Prop, a, b) = &goal else {
        return None;
    };
    let mut context = ctx.clone();
    let mut facts = Vec::new();
    for (i, h) in ctx.hypotheses().iter().enumerate() {
        if matches!(h.term(),Eq(Set,x,_) if matches!(x.as_ref(),Bound(_))) {
            continue;
        }
        if matches!(h.term(), Forall(..)) && !matches!(conclusion(h.term()).2, Eq(Prop, ..)) {
            continue;
        }
        let (term, changes) = expand(&aliases, h.term(), budget)?;
        if changes.is_empty() {
            continue;
        }
        let mut fact = rec.use_hypothesis_in(ctx, i).ok()?;
        for (idx, step) in changes.iter().enumerate() {
            let next = changes.get(idx + 1).map_or(&term, |s| &s.old);
            let pred = build_leibniz_pred(&step.old, step.name)?;
            let eq = rec.use_hypothesis_in(ctx, step.index).ok()?;
            fact = rec.prove_subst_eq_in(ctx, fact, eq, &pred, next).ok()?;
        }
        context = context.extend_hypothesis(fact.statement().clone());
        facts.push(fact);
    }
    let mut db = Local::new(&context, budget)?;
    let left = db.expand_predicate(a, budget, rec)?;
    let right = db.expand_predicate(b, budget, rec)?;
    let (Eq(_, _, x), Eq(_, _, y)) = (left.statement().term(), right.statement().term()) else {
        return None;
    };
    let mid = lift(&context, x, y, budget, rec)?;
    let forward = rec.prove_trans_in(&context, left, mid).ok()?;
    let rev = rec.prove_symm_in(&context, right).ok()?;
    let mut result = rec.prove_trans_in(&context, forward, rev).ok()?;
    while let Some(fact) = facts.pop() {
        let implication = rec.prove_imp_intro(fact.statement().clone(), result).ok()?;
        result = rec
            .prove_imp_elim(implication, fact.weaken_hypotheses(facts.len()))
            .ok()?;
    }
    for step in steps.into_iter().rev() {
        let pred = build_leibniz_pred(&step.old, step.name)?;
        let eq = rec.use_hypothesis_in(ctx, step.index).ok()?;
        let back = rec.prove_symm_in(ctx, eq).ok()?;
        result = rec
            .prove_subst_eq_in(ctx, result, back, &pred, &step.old)
            .ok()?;
    }
    Some(result)
}

impl<G: Clone + Ord> Local<'_, G> {
    fn expand_predicate(
        &mut self,
        t: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let ctx = self.ctx;
        for (i, p) in rec.premises().iter().enumerate() {
            let (n, steps, out) = conclusion(p.fact.term());
            let Eq(Prop, a, _) = out else {
                continue;
            };
            if n > MAX_DEPTH || steps > MAX_DEPTH * 2 || !budget.consume_work(1) {
                continue;
            }
            let mut slots = vec![None; n];
            if !match_pattern(a, t, n, 0, &mut slots) {
                continue;
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            let source = rec.use_premise_in(ctx, i).ok()?;
            let mut prefix =
                backchain::apply_with(ctx, source, steps, args.into_iter(), rec, |g, r| {
                    self.guard(g, budget, r, 4)
                })?;
            while let Eq(Prop, _, expr) = prefix.statement().term() {
                let And(g, r) = expr.as_ref() else {
                    break;
                };
                let given = self.guard(g, budget, rec, 4)?;
                let step = drop_known(ctx, given, r, rec)?;
                prefix = rec.prove_trans_in(ctx, prefix, step).ok()?;
            }
            return Some(prefix);
        }
        None
    }
}
