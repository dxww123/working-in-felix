use super::*;

impl<G: Clone + Ord> Reduction<G> {
    pub(super) fn candidates(
        &mut self,
        round: &Round<G>,
        rules: &Rules<G>,
        budget: &mut BudgetTracker,
    ) -> Result<Candidates<G>, IncompleteReason> {
        // Collect typed candidate terms in STRICT RELEVANCE PRIORITY ORDER:
        // ambient binders -> goal & goal pred abstractions -> local hyps -> SInE-sorted
        // connected premises -> built-ins & combinators (eliminates `BTreeSet` lex eviction!).
        let mut credit = 0;
        let mut by_ty: TyCandMap<G> = BTreeMap::new();
        for (idx, ty) in crate::engines::patterns::outer_bindings(self.work_ctx.types()) {
            push_ty_cand(&mut by_ty, ty.clone(), CanonicalTerm::Bound(idx), 32);
        }

        let mut goal_pred_lams: Vec<CanonicalTerm<G>> = Vec::new();
        collect_goal_pred_abstractions(&self.work_ctx, self.work_goal.term(), &mut goal_pred_lams);
        let mut exhaustion_lams: Vec<CanonicalTerm<G>> = Vec::new();
        candidates::collect_induction_exhaustion_preds(
            &self.work_ctx,
            &rules.ho_axioms,
            &round.embedded_premises,
            &mut exhaustion_lams,
        );
        let set_to_prop_ty = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
        let mut sorted_prem_ixs: Vec<(u8, usize)> = (0..round.embedded_premises.len())
            .filter(|&ix| round.is_connected(FactRef::Premise(ix)))
            .map(|ix| (round.prem_levels.get(ix).copied().unwrap_or(0), ix))
            .collect();
        sorted_prem_ixs.sort_unstable();
        let mut gen_ind_lams: Vec<CanonicalTerm<G>> = Vec::new();
        if !exhaustion_lams.is_empty()
            || rules
                .guarded_facts
                .iter()
                .any(|gf| gf.prefix_types.iter().any(|t| *t == set_to_prop_ty))
        {
            candidates::collect_generalized_induction_preds(
                &self.work_ctx,
                self.work_goal.term(),
                &mut gen_ind_lams,
            );
        }
        if !exhaustion_lams.is_empty() {
            candidates::collect_rewritten_goal_induction_preds(
                &self.work_ctx,
                self.work_goal.term(),
                &round.embedded_premises,
                &sorted_prem_ixs,
                &mut goal_pred_lams,
                budget,
            );
        }
        let mut ground_guarded_pred_lams: Vec<CanonicalTerm<G>> = Vec::new();
        collect_ground_premise_guarded_preds(
            &self.work_ctx,
            self.work_goal.term(),
            &round.embedded_premises,
            &sorted_prem_ixs,
            &mut ground_guarded_pred_lams,
            budget,
        );
        for lam in &ground_guarded_pred_lams {
            if !goal_pred_lams.contains(lam) {
                goal_pred_lams.push(lam.clone());
            }
        }

        // Optional generative `InductionPred` candidates (zero overhead when unguided):
        // prepend verified λ-predicates ahead of heuristic abstractions and `by_ty` buckets.
        #[cfg(feature = "guidance")]
        let mut advised_preds: BTreeMap<CoreType, Vec<CanonicalTerm<G>>> = BTreeMap::new();
        #[cfg(feature = "guidance")]
        if crate::guidance::synthesizes() {
            fn ultimate_codomain(mut ty: &CoreType) -> &CoreType {
                while let CoreType::Arrow(_, cod) = ty {
                    ty = cod.as_ref();
                }
                ty
            }
            let mut pred_tys: Vec<CoreType> = Vec::new();
            for ty in rules
                .ho_axioms
                .iter()
                .flat_map(|ax| ax.prefix_types.iter())
                .chain(
                    rules
                        .guarded_facts
                        .iter()
                        .flat_map(|gf| gf.prefix_types.iter()),
                )
            {
                if matches!(ty, CoreType::Arrow(_, _))
                    && *ultimate_codomain(ty) == CoreType::Prop
                    && !pred_tys.contains(ty)
                {
                    pred_tys.push(ty.clone());
                }
            }
            // Prioritize unary `$i > $o` predicates first, capped at 2 distinct predicate types.
            if let Some(pos) = pred_tys.iter().position(|t| *t == set_to_prop_ty) {
                if pos > 0 {
                    let s2p = pred_tys.remove(pos);
                    pred_tys.insert(0, s2p);
                }
            }
            pred_tys.truncate(2);
            if !pred_tys.is_empty() {
                let tier = if budget.is_tier3() {
                    3
                } else if budget.is_tier2() {
                    2
                } else {
                    1
                };
                let max_p = crate::guidance::MAX_SYNTH_PREMISES;
                let prem_refs: Vec<&CanonicalTerm<G>> = sorted_prem_ixs
                    .iter()
                    .take(max_p)
                    .map(|&(_, ix)| &round.embedded_premises[ix])
                    .collect();
                let prem_trunc = sorted_prem_ixs.len() < round.embedded_premises.len()
                    || sorted_prem_ixs.len() > max_p;
                for pred_ty in pred_tys {
                    let verified = crate::guidance::suggest_terms(
                        crate::guidance::SynthesisTask::InductionPred,
                        tier,
                        &self.work_ctx,
                        &self.work_goal,
                        &prem_refs,
                        round.embedded_premises.len(),
                        prem_trunc,
                        &pred_ty,
                    );
                    if !verified.is_empty() {
                        let terms: Vec<CanonicalTerm<G>> = verified
                            .into_iter()
                            .take(6)
                            .map(|sc| sc.term().clone())
                            .collect();
                        advised_preds.insert(pred_ty, terms);
                    }
                }
            }
        }

        // Collect real subterms from goal/hyps/premises FIRST so concrete HO terms
        // (`W`, `K @ W`, `P`) always precede synthetic `goal_pred_lams` in multi-arg axioms!
        collect_typed_terms(
            &self.work_ctx,
            self.work_goal.term(),
            0,
            &mut by_ty,
            budget,
            &mut credit,
        )?;
        for h in self.work_ctx.hypotheses() {
            collect_typed_terms(&self.work_ctx, h.term(), 0, &mut by_ty, budget, &mut credit)?;
        }
        for lam in &goal_pred_lams {
            push_ty_cand(&mut by_ty, set_to_prop_ty.clone(), lam.clone(), 32);
        }
        for lam in &exhaustion_lams {
            push_ty_cand(&mut by_ty, set_to_prop_ty.clone(), lam.clone(), 32);
        }
        #[cfg(feature = "guidance")]
        for (pred_ty, terms) in &advised_preds {
            for lam in terms {
                push_ty_cand(&mut by_ty, pred_ty.clone(), lam.clone(), 32);
            }
        }
        for (_, ix) in &sorted_prem_ixs {
            collect_typed_terms(
                &self.work_ctx,
                &round.embedded_premises[*ix],
                0,
                &mut by_ty,
                budget,
                &mut credit,
            )?;
        }
        push_ty_cand(
            &mut by_ty,
            CoreType::Set,
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty),
            32,
        );
        push_ty_cand(&mut by_ty, CoreType::Prop, CanonicalTerm::Truth, 32);
        push_ty_cand(&mut by_ty, CoreType::Prop, CanonicalTerm::Falsum, 32);
        // Stable-sort `Set` candidates so atomic constants (`Bound`/`Global`/`Intrinsic`)
        // ALWAYS precede huge unfolded compound terms (`flx_sep @ ...`) while preserving
        // SInE priority order within each tier!
        if let Some(set_vec) = by_ty.get_mut(&CoreType::Set) {
            set_vec.sort_by_key(|t| {
                let is_compound = !matches!(
                    t,
                    CanonicalTerm::Bound(_)
                        | CanonicalTerm::Global(_)
                        | CanonicalTerm::Intrinsic(_)
                );
                (is_compound, term_size_bounded(t, 64))
            });
        }

        // Add pragmatic HO predicate/relation candidates (Leibniz equality, Cantor diagonal,
        // negated unary predicates, swapped binary relations) for needed HO types!
        let needed_ho_tys: BTreeSet<CoreType> = rules
            .ho_axioms
            .iter()
            .flat_map(|ax| ax.prefix_types.iter())
            .chain(
                rules
                    .guarded_facts
                    .iter()
                    .flat_map(|gf| gf.prefix_types.iter()),
            )
            .filter(|ty| matches!(ty, CoreType::Arrow(_, _)))
            .cloned()
            .collect();
        candidates::collect_higher_and_hyp_pred_abstractions(
            &self.work_ctx,
            self.work_goal.term(),
            &needed_ho_tys,
            &mut by_ty,
        );
        let set_set_prop =
            CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(set_to_prop_ty.clone()));
        let prop_to_prop = CoreType::Arrow(Arc::new(CoreType::Prop), Arc::new(CoreType::Prop));
        if needed_ho_tys.contains(&prop_to_prop) {
            push_ty_cand(
                &mut by_ty,
                prop_to_prop.clone(),
                CanonicalTerm::Lam(
                    CoreType::Prop,
                    Arc::new(CanonicalTerm::Not(Arc::new(CanonicalTerm::Bound(0)))),
                ),
                32,
            );
            push_ty_cand(
                &mut by_ty,
                prop_to_prop,
                CanonicalTerm::Lam(CoreType::Prop, Arc::new(CanonicalTerm::Bound(0))),
                32,
            );
        }
        let mut neg_pred_lams: Vec<CanonicalTerm<G>> = Vec::new();
        if needed_ho_tys.contains(&set_to_prop_ty) {
            let mut extra_unary: Vec<CanonicalTerm<G>> = Vec::new();
            // Prioritize problem-specific predicates (Knaster–Tarski `K @ W`, Cantor diagonal
            // `λx. ¬(R x x)`, negated predicates `λx. ¬(P x)`) ahead of generic singleton/constant
            // predicates so domain combinators are never evicted past `limit`!
            let mono_op_ty = CoreType::Arrow(
                Arc::new(set_to_prop_ty.clone()),
                Arc::new(set_to_prop_ty.clone()),
            );
            if let (Some(ops), Some(preds)) = (by_ty.get(&mono_op_ty), by_ty.get(&set_to_prop_ty)) {
                for k_op in ops.iter().take(2) {
                    for p in preds
                        .iter()
                        .filter(|p| term_size_bounded(p, 24) <= 24)
                        .take(3)
                    {
                        let kp = CanonicalTerm::App(Arc::new(k_op.clone()), Arc::new(p.clone()));
                        if term_size_bounded(&kp, 96) <= 96
                            && self.work_ctx.scoped_term(&kp).is_ok()
                        {
                            extra_unary.push(kp);
                        }
                    }
                }
            }
            if let Some(rels) = by_ty.get(&set_set_prop) {
                for r in rels.iter().take(4) {
                    let r_s1 = felix_core::shift_canonical(1, 0, r);
                    // Cantor diagonal: `λx:$i. ~(R @ x @ x)`
                    let diag = CanonicalTerm::Lam(
                        CoreType::Set,
                        Arc::new(CanonicalTerm::Not(Arc::new(CanonicalTerm::App(
                            Arc::new(CanonicalTerm::App(
                                Arc::new(r_s1),
                                Arc::new(CanonicalTerm::Bound(0)),
                            )),
                            Arc::new(CanonicalTerm::Bound(0)),
                        )))),
                    );
                    if self.work_ctx.scoped_term(&diag).is_ok() {
                        extra_unary.push(diag);
                    }
                }
            }
            // Foundational singleton equality `λx:$i. x = b` for local `Bound` Set witnesses
            // (e.g. unpacked from `∃`, Coq `forall_exists_coincide_unique_domain`) right after
            // domain combinators (`K @ W`, Cantor) and before generic negations so it is never
            // evicted past `limit = 12` in Round 2!
            if let Some(sets) = by_ty.get(&CoreType::Set) {
                for t in sets
                    .iter()
                    .filter(|t| matches!(t, CanonicalTerm::Bound(_)))
                    .take(2)
                {
                    let t_s1 = felix_core::shift_canonical(1, 0, t);
                    let eq_lam = CanonicalTerm::Lam(
                        CoreType::Set,
                        Arc::new(CanonicalTerm::Eq(
                            CoreType::Set,
                            Arc::new(CanonicalTerm::Bound(0)),
                            Arc::new(t_s1),
                        )),
                    );
                    if self.work_ctx.scoped_term(&eq_lam).is_ok() {
                        extra_unary.push(eq_lam);
                    }
                }
            }
            if let Some(preds) = by_ty.get(&set_to_prop_ty) {
                for p in preds
                    .iter()
                    .filter(|p| matches!(p, CanonicalTerm::Bound(_) | CanonicalTerm::Global(_)))
                    .take(4)
                {
                    let p_s1 = felix_core::shift_canonical(1, 0, p);
                    let neg_p = CanonicalTerm::Lam(
                        CoreType::Set,
                        Arc::new(CanonicalTerm::Not(Arc::new(CanonicalTerm::App(
                            Arc::new(p_s1),
                            Arc::new(CanonicalTerm::Bound(0)),
                        )))),
                    );
                    if self.work_ctx.scoped_term(&neg_p).is_ok() {
                        if !neg_pred_lams.contains(&neg_p) {
                            neg_pred_lams.push(neg_p.clone());
                        }
                        extra_unary.push(neg_p);
                    }
                }
                for p in preds.iter().take(3) {
                    if matches!(p, CanonicalTerm::Bound(_) | CanonicalTerm::Global(_)) {
                        continue;
                    }
                    let p_s1 = felix_core::shift_canonical(1, 0, p);
                    let neg_p = CanonicalTerm::Lam(
                        CoreType::Set,
                        Arc::new(CanonicalTerm::Not(Arc::new(CanonicalTerm::App(
                            Arc::new(p_s1),
                            Arc::new(CanonicalTerm::Bound(0)),
                        )))),
                    );
                    if self.work_ctx.scoped_term(&neg_p).is_ok() {
                        extra_unary.push(neg_p);
                    }
                }
            }
            if let Some(sets) = by_ty.get(&CoreType::Set) {
                if let Some(t) = sets.iter().find(|t| matches!(t, CanonicalTerm::Global(_))) {
                    let t_s1 = felix_core::shift_canonical(1, 0, t);
                    let eq_lam = CanonicalTerm::Lam(
                        CoreType::Set,
                        Arc::new(CanonicalTerm::Eq(
                            CoreType::Set,
                            Arc::new(CanonicalTerm::Bound(0)),
                            Arc::new(t_s1),
                        )),
                    );
                    if self.work_ctx.scoped_term(&eq_lam).is_ok() {
                        extra_unary.push(eq_lam);
                    }
                }
            }
            // Negated-equality predicates `λx:$i. ¬(x = t)` (plus `cS @ c0`, `NUM814^5`!)
            let set_to_set_ty = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
            let mut neq_targets: Vec<CanonicalTerm<G>> = Vec::new();
            if let Some(sets) = by_ty.get(&CoreType::Set) {
                for t in sets.iter().take(3) {
                    neq_targets.push(t.clone());
                }
                if let (Some(c0), Some(funs)) = (sets.first(), by_ty.get(&set_to_set_ty)) {
                    if let Some(s_fn) = funs.first() {
                        neq_targets.push(CanonicalTerm::App(
                            Arc::new(s_fn.clone()),
                            Arc::new(c0.clone()),
                        ));
                    }
                }
            }
            for t in neq_targets.into_iter().take(4) {
                let t_s1 = felix_core::shift_canonical(1, 0, &t);
                let neq_lam = CanonicalTerm::Lam(
                    CoreType::Set,
                    Arc::new(CanonicalTerm::Not(Arc::new(CanonicalTerm::Eq(
                        CoreType::Set,
                        Arc::new(CanonicalTerm::Bound(0)),
                        Arc::new(t_s1),
                    )))),
                );
                if self.work_ctx.scoped_term(&neq_lam).is_ok() {
                    extra_unary.push(neq_lam);
                }
            }
            // Constant truth/falsity predicates `λx:$i. ⊤`, `λx:$i. ⊥` last so domain predicates
            // always precede generic primitive bindings.
            extra_unary.push(CanonicalTerm::Lam(
                CoreType::Set,
                Arc::new(CanonicalTerm::Truth),
            ));
            extra_unary.push(CanonicalTerm::Lam(
                CoreType::Set,
                Arc::new(CanonicalTerm::Falsum),
            ));
            for e in extra_unary {
                push_ty_cand(&mut by_ty, set_to_prop_ty.clone(), e, 32);
            }
        }
        // Kleene diagonal candidate `λx:$i. F @ (c @ x @ x)` (`COM024^5`!)
        let set_to_set_ty = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
        let set_set_set_ty =
            CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(set_to_set_ty.clone()));
        if needed_ho_tys.contains(&set_to_set_ty) {
            let mut extra_funs: Vec<CanonicalTerm<G>> = Vec::new();
            if let (Some(funs), Some(bins)) =
                (by_ty.get(&set_to_set_ty), by_ty.get(&set_set_set_ty))
            {
                for f in funs.iter().take(3) {
                    let f1 = felix_core::shift_canonical(1, 0, f);
                    for c in bins.iter().take(2) {
                        let c1 = felix_core::shift_canonical(1, 0, c);
                        let diag = CanonicalTerm::Lam(
                            CoreType::Set,
                            Arc::new(CanonicalTerm::App(
                                Arc::new(f1.clone()),
                                Arc::new(CanonicalTerm::App(
                                    Arc::new(CanonicalTerm::App(
                                        Arc::new(c1),
                                        Arc::new(CanonicalTerm::Bound(0)),
                                    )),
                                    Arc::new(CanonicalTerm::Bound(0)),
                                )),
                            )),
                        );
                        if self.work_ctx.scoped_term(&diag).is_ok() {
                            extra_funs.push(diag);
                        }
                    }
                }
            }
            for e in extra_funs {
                push_ty_cand(&mut by_ty, set_to_set_ty.clone(), e, 32);
            }
        }
        let mut goal_rel_lams: Vec<CanonicalTerm<G>> = Vec::new();
        if needed_ho_tys.contains(&set_set_prop) {
            // 2-ary goal predicate abstractions (`MSC021^5`, `SYO275^5`) + guarded 2-ary
            // induction predicates (`Nat.diff_induct` with ground premise `conj_0`)!
            collect_goal_rel_abstractions_with_guards(
                &self.work_ctx,
                self.work_goal.term(),
                &round.embedded_premises,
                &sorted_prem_ixs,
                &mut goal_rel_lams,
                budget,
            );
            for gr in &goal_rel_lams {
                push_ty_cand(&mut by_ty, set_set_prop.clone(), gr.clone(), 32);
            }
            let mut extra_bin: Vec<CanonicalTerm<G>> = Vec::new();
            // Leibniz equality `λx:$i. λy:$i. x = y`
            extra_bin.push(CanonicalTerm::Lam(
                CoreType::Set,
                Arc::new(CanonicalTerm::Lam(
                    CoreType::Set,
                    Arc::new(CanonicalTerm::Eq(
                        CoreType::Set,
                        Arc::new(CanonicalTerm::Bound(1)),
                        Arc::new(CanonicalTerm::Bound(0)),
                    )),
                )),
            ));
            // Swapped binary relations `λx:$i. λy:$i. R @ y @ x`
            if let Some(rels) = by_ty.get(&set_set_prop) {
                for r in rels.iter().take(3) {
                    let r_s2 = felix_core::shift_canonical(2, 0, r);
                    let swapped = CanonicalTerm::Lam(
                        CoreType::Set,
                        Arc::new(CanonicalTerm::Lam(
                            CoreType::Set,
                            Arc::new(CanonicalTerm::App(
                                Arc::new(CanonicalTerm::App(
                                    Arc::new(r_s2),
                                    Arc::new(CanonicalTerm::Bound(0)),
                                )),
                                Arc::new(CanonicalTerm::Bound(1)),
                            )),
                        )),
                    );
                    if self.work_ctx.scoped_term(&swapped).is_ok() {
                        extra_bin.push(swapped);
                    }
                }
            }
            for e in extra_bin {
                push_ty_cand(&mut by_ty, set_set_prop.clone(), e, 32);
            }
        }

        // 1-step partial application synthesis for needed higher-order `Arrow` types
        // that currently have NO direct candidates (or < 4 for multi-arg HO arrow types).
        let needed_arrow_tys: BTreeSet<CoreType> = rules
            .ho_axioms
            .iter()
            .flat_map(|ax| ax.prefix_types.iter())
            .chain(
                rules
                    .guarded_facts
                    .iter()
                    .flat_map(|gf| gf.prefix_types.iter()),
            )
            .filter(|ty| match ty {
                CoreType::Arrow(_, cod) => {
                    let cap = if matches!(cod.as_ref(), CoreType::Arrow(_, _)) {
                        4
                    } else {
                        1
                    };
                    by_ty.get(*ty).is_none_or(|v| v.len() < cap)
                }
                _ => false,
            })
            .cloned()
            .collect();
        if !needed_arrow_tys.is_empty() {
            let mut synthesized: Vec<(CoreType, CanonicalTerm<G>)> = Vec::new();
            for (f_ty, f_terms) in &by_ty {
                let CoreType::Arrow(dom, cod) = f_ty else {
                    continue;
                };
                if !needed_arrow_tys.contains(cod.as_ref()) {
                    continue;
                }
                let Some(arg_terms) = by_ty.get(dom.as_ref()) else {
                    continue;
                };
                for f in f_terms.iter().take(4) {
                    for a in arg_terms.iter().take(4) {
                        let app = CanonicalTerm::App(Arc::new(f.clone()), Arc::new(a.clone()));
                        if term_size(&app) <= 32 && self.work_ctx.scoped_term(&app).is_ok() {
                            synthesized.push((cod.as_ref().clone(), app));
                            if synthesized.len() >= 16 {
                                break;
                            }
                        }
                    }
                    if synthesized.len() >= 16 {
                        break;
                    }
                }
            }
            for (ty, app) in synthesized {
                push_ty_cand(&mut by_ty, ty, app, 32);
            }
        }

        // Snapshot formulas to scan for trigger matches (goal + hyps + SInE-connected premises!).
        let local_formula_count = 1 + self.work_ctx.hypotheses().len();
        let mut scan_formulas: Vec<CanonicalTerm<G>> =
            Vec::with_capacity(local_formula_count + sorted_prem_ixs.len());
        scan_formulas.push(self.work_goal.term().clone());
        for h in self.work_ctx.hypotheses() {
            scan_formulas.push(h.term().clone());
        }
        for &(_, ix) in &sorted_prem_ixs {
            scan_formulas.push(round.embedded_premises[ix].clone());
        }

        Ok(Candidates {
            #[cfg(feature = "guidance")]
            advised_preds,
            goal_pred_lams,
            ground_guarded_pred_lams,
            gen_ind_lams,
            exhaustion_lams,
            neg_pred_lams,
            goal_rel_lams,
            by_ty,
            set_to_prop_ty,
            set_set_prop_ty: set_set_prop,
            local_formula_count,
            scan_formulas,
            sorted_prem_ixs,
        })
    }
}
