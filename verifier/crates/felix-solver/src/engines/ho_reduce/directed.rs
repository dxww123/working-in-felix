//! Expose a higher-order rule's conclusion by unfolding definitions occurring
//! in the goal. Equational rewriting and matching are independent: each use
//! of an equality is discharged by Leibniz substitution on the way back.

use super::*;
use crate::engines::prop_inst::backchain;

pub(super) fn try_prove<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let ctx = problem.ctx;
    let mut def_credit = 0usize;
    let mut defs: Vec<_> = Vec::new();
    for (i, p) in problem.premises.iter().enumerate() {
        if !budget.prepay(1, &mut def_credit) {
            return None;
        }
        if let Some(d) =
            try_extract_eq_def(ctx, FactRef::Premise(i), p.fact.term(), budget, &mut def_credit)
                .filter(|d| !d.is_guarded())
        {
            defs.push(d);
        }
    }
    if defs.is_empty() {
        return None;
    }
    link_aliases(problem, &mut defs, budget);
    definitions::filter_acyclic_defs(
        ctx,
        |ix| problem.premises.get(ix).map(|p| p.fact.term()),
        &[],
        &mut defs,
        budget,
    );
    if defs.is_empty() {
        return None;
    }
    let mut trial = rec.clone();
    let mut goal = problem.goal.term().clone();
    let mut wrappers = Vec::new();
    let mut exposed = false;
    for _ in 0..MAX_ROUNDS {
        if !budget.consume_work(1) {
            return None;
        }
        let (occ, eq, rhs) = if exposed {
            let Some(rewrite) = fold_alias(ctx, &goal, &mut trial) else {
                break;
            };
            rewrite
        } else {
            next_rewrite(ctx, &goal, &defs, &mut trial, budget)?
        };
        let pred_body = build_leibniz_pred(&goal, &occ)?;
        let (target, changed) = replace_subterm(&goal, &occ, &rhs, 0);
        if !changed || term_size_bounded(&target, 1024) > 1024 {
            return None;
        }
        let target_sc = ctx.scoped_term(&target).ok()?;
        let norm = beta_norm_checked(&target, budget)?;
        wrappers.push(HoWrapper::RewriteGoal {
            outer_ctx: ctx.clone(),
            orig_goal: goal,
            eq_symm_pf: trial.prove_symm_in(ctx, eq).ok()?,
            pred_body,
        });
        if norm != target {
            wrappers.push(HoWrapper::ConvertGoal {
                outer_ctx: ctx.clone(),
                target_goal: target_sc,
            });
        }
        goal = norm;
        exposed = !defs.iter().any(|d| contains_term(&goal, &d.head, 0));
    }
    let pf = backchain::prove(ctx, &goal, budget, &mut trial, 14)?;
    let pf = unwind_wrappers(pf, wrappers, &mut trial).ok()?;
    *rec = trial;
    Some(pf)
}

fn link_aliases<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    defs: &mut Vec<EqDef<G>>,
    budget: &mut BudgetTracker,
) {
    let mut used = BTreeSet::new();
    for def in defs.iter() {
        if let FactRef::Premise(i) = def.source {
            used.insert(i);
        }
    }
    for _ in 0..MAX_ROUNDS {
        let initial = defs.len();
        for (i, p) in problem.premises.iter().enumerate() {
            if used.contains(&i) {
                continue;
            }
            let mut t = p.fact.term();
            while let CanonicalTerm::Forall(_, b) = t {
                t = b;
            }
            let CanonicalTerm::Eq(CoreType::Set, _, rhs) = t else {
                continue;
            };
            if !budget.consume_work(1) {
                return;
            }
            let head = rhs.application_spine().0;
            if !defs.iter().any(|d| &d.head == head) {
                continue;
            }
            let mut link_credit = 0usize;
            if let Some(def) = definitions::extract_linked(
                problem.ctx,
                FactRef::Premise(i),
                p.fact.term(),
                defs,
                budget,
                &mut link_credit,
            ) {
                defs.push(def);
                used.insert(i);
            }
        }
        if defs.len() == initial {
            break;
        }
    }
}

/// After unfolding, two occurrences of the same argument may have
/// different spellings. Fold the application only if the matching rigid
/// name is already present, so no fresh subterm is introduced.
fn fold_alias<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &CanonicalTerm<G>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<(CanonicalTerm<G>, BuiltProof<G>, CanonicalTerm<G>)> {
    use CanonicalTerm::*;
    for (i, h) in ctx.hypotheses().iter().enumerate() {
        let Eq(CoreType::Set, l, r) = h.term() else {
            continue;
        };
        for (x, y, rev) in [(l, r, false), (r, l, true)] {
            if matches!(x.as_ref(), App(..))
                && matches!(y.as_ref(), Bound(_) | Global(_))
                && contains_term(goal, x, 0)
                && contains_term(goal, y, 0)
            {
                let mut proof = rec.use_hypothesis_in(ctx, i).ok()?;
                if rev {
                    proof = rec.prove_symm_in(ctx, proof).ok()?;
                }
                return Some((x.as_ref().clone(), proof, y.as_ref().clone()));
            }
        }
    }
    None
}

fn next_rewrite<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &CanonicalTerm<G>,
    defs: &[EqDef<G>],
    rec: &mut ProofReconstructor<'_, G>,
    budget: &mut BudgetTracker,
) -> Option<(CanonicalTerm<G>, BuiltProof<G>, CanonicalTerm<G>)> {
    let mut scan_credit = 0;
    for def in defs {
        let mut occurrences = BTreeSet::new();
        collect_def_occurrences(
            goal,
            def,
            0,
            true,
            &mut occurrences,
            budget,
            &mut scan_credit,
        )?;
        if let Some(occ) = occurrences.into_iter().next() {
            let (pf, rhs) = prove_unfold_eq(ctx, def, &occ, rec, budget).ok()?;
            return Some((occ, pf, rhs));
        }
    }
    for (ix, h) in ctx.hypotheses().iter().enumerate() {
        let CanonicalTerm::Eq(CoreType::Set, l, r) = h.term() else {
            continue;
        };
        if matches!(
            l.as_ref(),
            CanonicalTerm::Bound(_) | CanonicalTerm::Global(_)
        ) && contains_term(goal, l, 0)
            && defs.iter().any(|d| contains_term(r, &d.head, 0))
        {
            return Some((
                l.as_ref().clone(),
                rec.use_hypothesis_in(ctx, ix).ok()?,
                r.as_ref().clone(),
            ));
        }
    }
    None
}
