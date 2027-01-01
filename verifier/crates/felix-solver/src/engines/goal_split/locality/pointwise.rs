//! Prove two pointwise inclusions when a relation is defined by a witness.
//! A local existence theorem supplies a witness in one direction. In the
//! converse direction a finite exhaustion theorem reduces the fresh witness
//! to ground congruence cases, without opening unrelated disjunctions.
use super::*;

fn exhaustion<G>(t: &T<G>) -> bool {
    matches!(t, T::Forall(CoreType::Set, b) if matches!(b.as_ref(), T::Imp(_,r) if matches!(r.as_ref(), T::Or(..))))
}

fn definition<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &T<G>,
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    budget
        .consume_work((ctx.hypotheses().len() + problem.premises.len()).div_ceil(8))
        .then_some(())?;
    // The general splitter deliberately treats a positive existential
    // as non-invertible. Here the local rule supplies its witness.
    let Some(d) = find_best_goal_pred_def(ctx, goal, problem, true) else {
        let rule = rules(ctx, goal, rec.premises(), true, budget)?
            .into_iter()
            .next()?;
        return rule.instantiate(ctx, rec);
    };
    let n = match d.kind {
        GoalRuleKind::GuardedIff { num_guards } => num_guards,
        GoalRuleKind::UnguardedIff => 0,
        _ => return None,
    };
    let rule = Rule {
        source: d.source,
        args: d.args,
        path: Vec::new(),
    };
    let mut pf = rule.instantiate(ctx, rec)?;
    for _ in 0..n {
        let T::Imp(g, _) = pf.statement().term() else {
            return None;
        };
        let g = justify(ctx, g, budget, rec, MAX_RULE_STEPS)?;
        pf = rec.prove_imp_elim(pf, g).ok()?;
    }
    if d.flipped {
        pf = rec.prove_symm_in(ctx, pf).ok()?;
    }
    matches!(pf.statement().term(), T::Eq(CoreType::Prop,a,_) if a.as_ref()==goal).then_some(pf)
}

fn split<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    cases: BuiltProof<G>,
    goal: &T<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    budget.consume_work(1).then_some(())?;
    let depth = depth.checked_sub(1)?;
    let T::Or(l, r) = cases.statement().term() else {
        return None;
    };
    let mut branch = |side: &T<G>| {
        let h = ctx.scoped_term(side).ok()?;
        let ext = ctx.extend_hypothesis(h.clone());
        let pf = if matches!(side, T::Or(..)) {
            let disj = rec.use_hypothesis_in(&ext, 0).ok()?;
            split(&ext, disj, goal, budget, rec, depth)?
        } else {
            justify(&ext, goal, budget, rec, MAX_RULE_STEPS)?
        };
        rec.prove_imp_intro(h, pf).ok()
    };
    let a = branch(l)?;
    let b = branch(r)?;
    rec.prove_or_elim_in(ctx, cases, a, b).ok()
}

fn apply_local<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &T<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let introduce = matches!(goal, T::Exists(..));
    let x = ctx.scoped_term(&T::Bound(0)).ok()?;
    for (i, h) in ctx.hypotheses().iter().enumerate().rev() {
        budget.consume_work(1).then_some(())?;
        let T::Forall(ty, _) = h.term() else { continue };
        let suitable = if introduce {
            cover(h.term())
        } else {
            exhaustion(h.term())
        };
        if ty != x.core_type() || !suitable {
            continue;
        }
        let checkpoint = rec.checkpoint();
        let result = (|| {
            let h = rec.use_hypothesis_in(ctx, i).ok()?;
            let h = rec.prove_forall_elim(h, x.clone()).ok()?;
            let T::Imp(g, _) = h.statement().term() else {
                return None;
            };
            let arg = justify(ctx, g, budget, rec, MAX_RULE_STEPS)?;
            let conclusion = rec.prove_imp_elim(h, arg).ok()?;
            if introduce {
                eliminate(ctx, conclusion, goal, budget, rec)
            } else {
                split(ctx, conclusion, goal, budget, rec, MAX_RULE_STEPS)
            }
        })();
        if result.is_some() {
            return result;
        }
        rec.rollback(checkpoint);
    }
    None
}

fn eliminate<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    exists: BuiltProof<G>,
    goal: &T<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let T::Exists(ty, b) = exists.statement().term() else {
        return None;
    };
    let inner = ctx.extend_binder(ty.clone());
    let assume = inner.scoped_term(b).ok()?;
    let inner = inner.extend_hypothesis(assume.clone());
    let shifted = felix_core::shift_canonical(1, 0, goal);
    let pf = if let T::Exists(wty, body) = &shifted {
        if wty != ty {
            return None;
        }
        let w = inner.scoped_term(&T::Bound(0)).ok()?;
        let target = felix_core::instantiate_canonical(w.term(), body);
        let proof = justify(&inner, &target, budget, rec, MAX_RULE_STEPS)?;
        let body = inner.extend_binder(ty.clone()).scoped_term(body).ok()?;
        rec.prove_exists_intro_in(&inner, w, body, proof).ok()?
    } else {
        apply_local(&inner, &shifted, budget, rec)?
    };
    let imp = rec.prove_imp_intro(assume, pf).ok()?;
    rec.prove_exists_elim_in(ctx, exists, ctx.scoped_term(goal).ok()?, imp)
        .ok()
}

fn inclusion<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    term: &T<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let T::Forall(CoreType::Set, b) = term else {
        return None;
    };
    let T::Imp(from, to) = b.as_ref() else {
        return None;
    };
    let ctx = problem.ctx.extend_binder(CoreType::Set);
    let from = ctx.scoped_term(from).ok()?;
    let ctx = ctx.extend_hypothesis(from.clone());
    let checkpoint = rec.checkpoint();
    let body = if let Some(eq) = definition(&ctx, from.term(), problem, budget, rec) {
        let h = rec.use_hypothesis_in(&ctx, 0).ok()?;
        let exists = rec.prove_eq_mp(eq, h).ok()?;
        eliminate(&ctx, exists, to, budget, rec)?
    } else {
        rec.rollback(checkpoint);
        let eq = definition(&ctx, to, problem, budget, rec)?;
        let T::Eq(CoreType::Prop, _, goal) = eq.statement().term() else {
            return None;
        };
        if !matches!(goal.as_ref(), T::Exists(..)) {
            return None;
        }
        let pf = apply_local(&ctx, goal, budget, rec)?;
        let eq = rec.prove_symm_in(&ctx, eq).ok()?;
        rec.prove_eq_mp(eq, pf).ok()?
    };
    let imp = rec.prove_imp_intro(from, body).ok()?;
    rec.prove_forall_intro_in(problem.ctx, CoreType::Set, imp)
        .ok()
}

pub(super) fn prove_ext<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let ctx = problem.ctx;
    budget
        .consume_work((ctx.hypotheses().len() + problem.premises.len()).div_ceil(8))
        .then_some(())?;
    let ax = find_ext_axiom(ctx, problem)?;
    if ax.is_iff {
        return None;
    }
    let goal = problem.goal.term();
    let def = if matches!(goal, T::App(..)) {
        Some(definition(ctx, goal, problem, budget, rec)?)
    } else {
        None
    };
    let target = match def.as_ref().map(|p| p.statement().term()) {
        Some(T::Eq(CoreType::Prop, _, rhs)) => rhs.as_ref(),
        _ => goal,
    };
    let T::Eq(CoreType::Set, l, r) = target else {
        return None;
    };
    let (a, b) = if ax.flipped_eq { (r, l) } else { (l, r) };
    let rule = Rule {
        source: ax.source,
        args: vec![a.as_ref().clone(), b.as_ref().clone()],
        path: Vec::new(),
    };
    let mut pf = rule.instantiate(ctx, rec)?;
    for _ in 0..2 {
        let T::Imp(guard, _) = pf.statement().term() else {
            return None;
        };
        let arg = inclusion(problem, guard, budget, rec)?;
        pf = rec.prove_imp_elim(pf, arg).ok()?;
    }
    if let Some(eq) = def {
        let eq = rec.prove_symm_in(ctx, eq).ok()?;
        pf = rec.prove_eq_mp(eq, pf).ok()?;
    }
    (pf.statement().term() == goal).then_some(pf)
}

pub(super) fn candidate<G: Clone + Ord>(problem: &SolverProblem<'_, G>) -> bool {
    let hyps = problem.ctx.hypotheses();
    matches!(problem.goal.term(), T::App(..) | T::Eq(CoreType::Set, ..))
        && problem.premises.len() <= MAX_FACTS
        && hyps.iter().any(|h| exhaustion(h.term()))
        && hyps.iter().any(|h| cover(h.term()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{PremiseSource, SolverBudget, SolverPremise, SolverTaskMode};
    use felix_core::{checked_foundation, GlobalTyping};
    use felix_kernel::replay_derivation;

    // R x (image f) ↔ ∃z. R z D ∧ f z = x. A local exhaustive
    // description of D proves image f ⊆ B. A local existence
    // theorem supplies the reverse inclusion. Remove the image
    // fact for one branch to make the first inclusion invalid.
    fn check(all_cases: bool, max_work: usize) -> bool {
        use CoreType::{Prop, Set};
        let types = GlobalTyping::from_lookup(|id: &u32| match *id {
            0 => Some(CoreType::arrow(Set, CoreType::arrow(Set, Prop))),
            1 | 5 => Some(CoreType::arrow(Set, Set)),
            2..=4 | 6 | 7 => Some(Set),
            _ => None,
        });
        let mut ctx = ProofContext::root(checked_foundation().unwrap(), types);
        let g = |i| T::Global(i);
        let x = T::Bound(0);
        let image = T::app(g(1), g(2));
        let rel = |x, domain| T::app(T::app(g(0), x), domain);
        let f = |x| T::app(g(5), x);
        let eq = |x, y| T::eq_term(Set, x, y);
        let all = |p| T::forall(Set, p);
        let exists = T::exists(
            Set,
            T::and(rel(x.clone(), g(3)), eq(f(x.clone()), T::Bound(1))),
        );
        let def = all(T::eq_term(
            Prop,
            rel(x.clone(), image.clone()),
            exists.clone(),
        ));
        let incl = |a, b| {
            all(T::imp(
                rel(x.clone(), T::Bound(a)),
                rel(x.clone(), T::Bound(b)),
            ))
        };
        let ext = all(all(T::imp(
            incl(2, 1),
            T::imp(incl(1, 2), eq(T::Bound(1), T::Bound(0))),
        )));
        let def = ctx.scoped_term(&def).unwrap().close().unwrap();
        let ext = ctx.scoped_term(&ext).unwrap().close().unwrap();
        let premises = [
            SolverPremise {
                name: "definition",
                fact: &def,
                source: PremiseSource::Imported,
            },
            SolverPremise {
                name: "extensionality",
                fact: &ext,
                source: PremiseSource::Imported,
            },
        ];
        let mut facts = vec![
            all(T::imp(
                rel(x.clone(), g(3)),
                T::or(eq(x.clone(), g(6)), eq(x.clone(), g(7))),
            )),
            all(T::imp(rel(x.clone(), g(4)), exists)),
            rel(f(g(6)), g(4)),
        ];
        if all_cases {
            facts.push(rel(f(g(7)), g(4)));
        }
        for h in facts {
            ctx = ctx.extend_hypothesis(ctx.scoped_term(&h).unwrap());
        }
        let goal = ctx.scoped_term(&eq(image, g(4))).unwrap();
        let problem = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &premises,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let mut rec = ProofReconstructor::new(&ctx, &premises, 0, 8192);
        let mut budget = BudgetTracker::new(SolverBudget {
            max_work,
            ..Default::default()
        });
        let result = attempt_root(&problem, &mut budget, &mut rec);
        let used = rec.into_used_premises();
        let spent = max_work - budget.remaining_work();
        assert!(spent > 0 && spent <= max_work / 2);
        match result {
            Some(EngineResult::Proved {
                proof,
                work_used,
                clauses_generated,
            }) => {
                assert_eq!(spent, work_used);
                assert_eq!(clauses_generated, 0);
                assert_eq!(used.len(), 2);
                let imports: Vec<_> = used.iter().map(|&i| premises[i].fact.clone()).collect();
                let replayed = replay_derivation(
                    ctx.foundation(),
                    ctx.global_typing(),
                    &imports,
                    ctx.types(),
                    ctx.hypotheses(),
                    proof.derivation(),
                )
                .unwrap();
                assert_eq!(replayed.term(), goal.term());
                true
            }
            None => {
                assert!(used.is_empty());
                false
            }
            Some(EngineResult::Incomplete { reason, .. }) => panic!("rejection {reason:?}"),
        }
    }
    #[test]
    fn proves_both_inclusions_and_replays() {
        assert!(check(true, 8192));
    }
    #[test]
    fn missing_case_rolls_back() {
        assert!(!check(false, 8192));
    }
    #[test]
    fn small_budget_preserves_fallback() {
        assert!(!check(true, 6));
    }
}
