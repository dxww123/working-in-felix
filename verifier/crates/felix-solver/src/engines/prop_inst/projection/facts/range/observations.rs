//! Prove an exclusion from incompatible observations. An equality x = c
//! would carry any known F(x) = y to F(c) = y. A local proof of its
//! negation therefore excludes the proposed equality.
use super::*;
impl<G: Clone + Ord> Local<'_, G> {
    pub(super) fn incompatible_observations(
        ctx: &ProofContext<G>,
        equality: BuiltProof<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let statement = equality.statement().clone();
        let child = ctx.extend_hypothesis(statement.clone());
        let mut local = Local::new(&child, budget)?;
        for i in 0..local.pool.facts.len() {
            let Not(t) = &local.pool.facts[i].term else {
                continue;
            };
            let Eq(Set, left, right) = t.as_ref() else {
                continue;
            };
            let (left, right) = (left.clone(), right.clone());
            for j in 0..local.pool.facts.len() {
                let Eq(Set, a, b) = &local.pool.facts[j].term else {
                    continue;
                };
                if !budget.consume_work(1) {
                    return None;
                }
                let (App(f, x), App(g, y)) = (a.as_ref(), left.as_ref()) else {
                    continue;
                };
                if !local.compatible(b, &right, MAX_DEPTH) {
                    continue;
                }
                let (f, x, b) = (f.clone(), x.clone(), b.clone());
                let mut trial = rec.clone();
                let mut attempt = || {
                    let head = local.by_components(&f, g, budget, &mut trial, MAX_DEPTH)?;
                    let arg = local.by_components(&x, y, budget, &mut trial, MAX_DEPTH)?;
                    let lifted = trial.prove_cong_app(head, arg).ok()?;
                    let inv = trial.prove_symm_in(&child, lifted).ok()?;
                    let source = local.pool.materialize(j, &child, &mut trial).ok()?;
                    let l = trial.prove_trans_in(&child, inv, source).ok()?;
                    let r = local.congruence(&b, &right, &mut trial)?;
                    let pos = trial.prove_trans_in(&child, l, r).ok()?;
                    let neg = local.pool.materialize(i, &child, &mut trial).ok()?;
                    trial.prove_not_elim_in(&child, pos, neg).ok()
                };
                if let Some(absurd) = attempt() {
                    let imp = trial.prove_imp_intro(statement, absurd).ok()?;
                    let contradiction = trial.prove_imp_elim(imp, equality).ok()?;
                    *rec = trial;
                    return Some(contradiction);
                }
                local.discard_cache();
            }
        }
        None
    }

    /// Match a single projection of a guarded result. Parameters missing
    /// from this projection may be supplied by explicit local equations.
    pub(super) fn member_projection(
        &mut self,
        goal: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        member(goal)?;
        for (i, p) in rec.premises().iter().take(MAX_RULES).enumerate() {
            let (n, steps, out) = conclusion(p.fact.term());
            if n == 0
                || n > MAX_DEPTH
                || n == steps
                || steps > 2 * MAX_DEPTH
                || !matches!(out, And(..))
            {
                continue;
            }
            for part in backchain::conjuncts(out)? {
                if member(part).is_none() {
                    continue;
                }
                if !budget.consume_work(steps) {
                    return None;
                }
                let mut slots = vec![None; n];
                if !self.matches(part, goal, &mut slots, MAX_DEPTH) {
                    continue;
                }
                self.bind_from_equalities(p.fact.term(), &mut slots, budget)?;
                let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                    continue;
                };
                let need = instantiate_many(part, &args);
                let mut trial = rec.clone();
                let attempt = || {
                    let rule = trial.use_premise_in(self.ctx, i).ok()?;
                    let result = backchain::apply_with(
                        self.ctx,
                        rule,
                        steps,
                        args.into_iter(),
                        &mut trial,
                        |g, r| {
                            self.guard(g, budget, r, 4).or_else(|| {
                                if let Eq(Set, a, b) = g {
                                    self.link(a, b, budget, r)
                                } else {
                                    None
                                }
                            })
                        },
                    )?;
                    let pf = backchain::project(self.ctx, result, &need, &mut trial)?;
                    let eq = self.congruence(&need, goal, &mut trial)?;
                    trial.prove_eq_mp(eq, pf).ok()
                };
                if let Some(pf) = attempt() {
                    *rec = trial;
                    return Some(pf);
                }
                self.discard_cache();
            }
        }
        None
    }
}
