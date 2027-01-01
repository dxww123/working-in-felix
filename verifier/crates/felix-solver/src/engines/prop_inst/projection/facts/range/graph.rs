use super::*;

pub(super) fn transport<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    proof: BuiltProof<G>,
    eq: BuiltProof<G>,
    set: &Term<G>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let pred = rec
        .prove_refl(&ctx.scoped_term(&Intrinsic(CoreIntrinsicTag::Member)).ok()?)
        .ok()?;
    let fixed = rec.prove_refl(&ctx.scoped_term(set).ok()?).ok()?;
    let left = rec.prove_cong_app(pred, eq).ok()?;
    let change = rec.prove_cong_app(left, fixed).ok()?;
    rec.prove_eq_mp(change, proof).ok()
}

impl<G: Clone + Ord> Local<'_, G> {
    pub(super) fn image_bound(
        &mut self,
        guard: &Term<G>,
        goal: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let mut trial = rec.clone();
        if let Some(pf) = self.open_image(guard, goal, budget, &mut trial) {
            *rec = trial;
            Some(pf)
        } else {
            self.discard_cache();
            None
        }
    }

    fn open_image(
        &mut self,
        guard: &Term<G>,
        goal: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let def =
            self.characterization_where(guard, budget, rec, |t| matches!(t, Exists(Set, ..)))?;
        let Eq(Prop, left, _) = def.statement().term() else {
            return None;
        };
        let input = self.known(left, rec)?;
        let fact = rec.prove_eq_mp(def, input).ok()?;
        let Exists(Set, body) = fact.statement().term() else {
            return None;
        };
        let inner = self.ctx.extend_binder(Set);
        let witness = inner.scoped_term(body).ok()?;
        let child = inner.extend_hypothesis(witness.clone());
        let target = felix_core::shift_canonical(1, 0, goal);
        let mut local = Local::projected(&child, budget)?;
        let result = local.using_pair(body, &target, budget, rec)?;
        let arrow = rec.prove_imp_intro(witness, result).ok()?;
        rec.prove_exists_elim_in(self.ctx, fact, self.ctx.scoped_term(goal).ok()?, arrow)
            .ok()
    }

    fn using_pair(
        &mut self,
        bundle: &Term<G>,
        goal: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let (element, set) = member(goal)?;
        for fact in backchain::conjuncts(bundle)? {
            let Some((App(f, y), _)) = member(fact) else {
                continue;
            };
            if y.as_ref() != element
                || !matches!(f.as_ref(),App(h,_) if matches!(h.as_ref(),Intrinsic(CoreIntrinsicTag::OrderedPair)))
            {
                continue;
            }
            for (i, p) in rec.premises().iter().take(MAX_RULES).enumerate() {
                let (n, steps, end) = conclusion(p.fact.term());
                if !matches!(end, Eq(Set, ..)) || n > MAX_DEPTH || steps > 2 * MAX_DEPTH {
                    continue;
                }
                let (_, mut body) = strip_foralls(p.fact.term());
                while let Imp(g, b) = body {
                    body = b;
                    if !budget.consume_work(1) {
                        return None;
                    }
                    let mut slots = vec![None; n];
                    if !match_pattern(g, fact, n, 0, &mut slots) {
                        continue;
                    }
                    let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                        continue;
                    };
                    let mut trial = rec.clone();
                    let run = || {
                        let law = trial.use_premise_in(self.ctx, i).ok()?;
                        let eq = backchain::apply_with(
                            self.ctx,
                            law,
                            steps,
                            args.into_iter(),
                            &mut trial,
                            |q, r| self.typed(q, budget, r),
                        )?;
                        let Eq(Set, from, to) = eq.statement().term() else {
                            return None;
                        };
                        if to.as_ref() != element {
                            return None;
                        }
                        let member = Term::app(
                            Term::app(Intrinsic(CoreIntrinsicTag::Member), from.as_ref().clone()),
                            set.clone(),
                        );
                        let known = self.typed(&member, budget, &mut trial)?;
                        transport(self.ctx, known, eq, set, &mut trial)
                    };
                    if let Some(pf) = run() {
                        *rec = trial;
                        return Some(pf);
                    }
                    self.discard_cache();
                }
            }
        }
        None
    }

    fn typed(
        &mut self,
        goal: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        if let Some(pf) = self.known(goal, rec) {
            return Some(pf);
        }
        for (i, p) in rec.premises().iter().take(MAX_RULES).enumerate() {
            let (n, steps, out) = conclusion(p.fact.term());
            if n > MAX_DEPTH
                || steps > 2 * MAX_DEPTH
                || std::mem::discriminant(goal) != std::mem::discriminant(out)
            {
                continue;
            }
            if !budget.consume_work(1) {
                return None;
            }
            let mut slots = vec![None; n];
            if !match_pattern(out, goal, n, 0, &mut slots) {
                continue;
            }
            if slots.iter().any(Option::is_none) {
                self.bind_from_atoms(p.fact.term(), &mut slots, budget)?;
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            let mut trial = rec.clone();
            let law = trial.use_premise_in(self.ctx, i).ok()?;
            if let Some(pf) = backchain::apply_with(
                self.ctx,
                law,
                steps,
                args.into_iter(),
                &mut trial,
                |g, r| {
                    self.known(g, r)
                        .or_else(|| self.through_inclusion(g, budget, r))
                },
            ) {
                *rec = trial;
                return Some(pf);
            }
            self.discard_cache();
        }
        None
    }
}
