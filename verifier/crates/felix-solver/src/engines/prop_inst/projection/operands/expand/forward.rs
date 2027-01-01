//! A pointwise equality may depend on the components of a compound input.
//! Unfold that input at the introduced variable and make the entire
//! definition available for both sides of the calculation.
use super::*;

pub(super) fn solve<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    a: &Term<G>,
    b: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let given = ctx.hypotheses().first()?.term();
    for (i, p) in rec.premises().iter().enumerate().take(MAX_RULES) {
        let (n, steps, t) = conclusion(p.fact.term());
        let Term::Eq(CoreType::Prop, l, r) = t else {
            continue;
        };
        if n > MAX_DEPTH || n != steps || !matches!(r.as_ref(), Term::And(..)) {
            continue;
        }
        if !budget.consume_work(1) {
            return None;
        }
        let mut slots = vec![None; n];
        if !match_pattern(l, given, n, 0, &mut slots) {
            continue;
        }
        let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        let source = rec.use_premise_in(ctx, i).ok()?;
        let eq = backchain::apply_with(ctx, source, n, args.into_iter(), rec, |_, _| None)?;
        let input = rec.use_hypothesis_in(ctx, 0).ok()?;
        let facts = rec.prove_eq_mp(eq, input).ok()?;
        let left = rec.prove_and_left(facts.clone()).ok()?;
        let right = rec.prove_and_right(facts).ok()?;
        let prefix = ctx.extend_hypothesis(left.statement().clone());
        let child = prefix.extend_hypothesis(right.statement().clone());
        let mut local = Local::new(&child, budget)?;
        let mut norm = normalize::Expansion::new(&mut local, rec);
        norm.reduce = true;
        let first = norm.expand(a, budget, rec, 2 * MAX_DEPTH)?;
        let last = norm.expand(b, budget, rec, 2 * MAX_DEPTH)?;
        let last = rec.prove_symm_in(&child, last).ok()?;
        let result = rec.prove_trans_in(&child, first, last).ok()?;
        let inner = rec
            .prove_imp_intro(right.statement().clone(), result)
            .ok()?;
        let one = rec.prove_imp_elim(inner, right.weaken_hypotheses(1)).ok()?;
        let outer = rec.prove_imp_intro(left.statement().clone(), one).ok()?;
        return rec.prove_imp_elim(outer, left).ok();
    }
    None
}

/// From a proved ¬A and a supplied equivalence A ↔ B, infer ¬B.
pub(super) fn negative<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    term: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let Term::Not(target) = term else {
        return None;
    };
    let ctx = local.ctx;
    for (i, p) in rec.premises().iter().enumerate().take(MAX_RULES) {
        let (n, steps, t) = conclusion(p.fact.term());
        let Term::Eq(CoreType::Prop, l, r) = t else {
            continue;
        };
        if n > MAX_DEPTH || n != steps {
            continue;
        }
        if !budget.consume_work(1) {
            return None;
        }
        let mut slots = vec![None; n];
        if !match_pattern(r, target, n, 0, &mut slots) {
            continue;
        }
        let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        let not_a = Term::Not(Arc::new(instantiate_many(l, &args)));
        let Some(neg) = local.known(&not_a, rec) else {
            continue;
        };
        let src = rec.use_premise_in(ctx, i).ok()?;
        let eq = backchain::apply_with(ctx, src, n, args.into_iter(), rec, |_, _| None)?;
        let reverse = rec.prove_symm_in(ctx, eq).ok()?;
        let hyp = ctx.scoped_term(target).ok()?;
        let child = ctx.extend_hypothesis(hyp.clone());
        let positive = rec.use_hypothesis_in(&child, 0).ok()?;
        let left = rec
            .prove_eq_mp(reverse.weaken_hypotheses(1), positive)
            .ok()?;
        let contradiction = rec
            .prove_not_elim_in(&child, left, neg.weaken_hypotheses(1))
            .ok()?;
        return rec.prove_not_intro_in(ctx, hyp, contradiction).ok();
    }
    None
}
