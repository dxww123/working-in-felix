use super::*;

impl<G: Clone + Ord> Reduction<G> {
    pub(super) fn eliminate_boolean_exists(
        &mut self,
        round: &Round<G>,
        budget: &mut BudgetTracker,
        reconstructor: &mut ProofReconstructor<'_, G>,
    ) {
        // Step 1.5: Eliminate `$o`-existential premises/hyps `∀Y_1:Set...Y_m:Set. ∃x:Prop. φ(Ȳ, x)`
        // (`0 <= m <= 3`) into pure FOF `∀Ȳ:Set. φ(Ȳ, ⊤) ∨ φ(Ȳ, ⊥)` via `prove_by_bool_cases_in`!
        {
            let mut bool_ex_cands: Vec<(u8, FactRef, usize, CanonicalTerm<G>)> = Vec::new();
            let detect_bool_ex = |t: &CanonicalTerm<G>| -> Option<(usize, CanonicalTerm<G>)> {
                let mut m = 0usize;
                let mut cur = t;
                while let CanonicalTerm::Forall(CoreType::Set, b) = cur {
                    m += 1;
                    cur = b.as_ref();
                    if m > 3 {
                        return None;
                    }
                }
                if let CanonicalTerm::Exists(CoreType::Prop, body) = cur {
                    Some((m, body.as_ref().clone()))
                } else {
                    None
                }
            };
            for (ix, h) in self.work_ctx.hypotheses().iter().enumerate() {
                let src = hyp_ref(&self.work_ctx, ix);
                if let Some((m, body)) = detect_bool_ex(h.term()) {
                    bool_ex_cands.push((0, src, m, body));
                }
            }
            for (ix, emb) in round.embedded_premises.iter().enumerate() {
                let src = FactRef::Premise(ix);
                if !round.is_connected(src) {
                    continue;
                }
                if let Some((m, body)) = detect_bool_ex(emb) {
                    bool_ex_cands.push((fact_sine_level(src, &round.prem_levels), src, m, body));
                }
            }
            bool_ex_cands.sort_by_key(|c| c.0);
            for (_, src, m, body) in bool_ex_cands.into_iter().take(4) {
                let body_top = beta_norm(
                    &felix_core::instantiate_canonical(&CanonicalTerm::Truth, &body),
                    budget,
                );
                let body_bot = beta_norm(
                    &felix_core::instantiate_canonical(&CanonicalTerm::Falsum, &body),
                    budget,
                );
                let disj =
                    CanonicalTerm::Or(Arc::new(body_top.clone()), Arc::new(body_bot.clone()));
                let mut full_stmt = disj.clone();
                for _ in 0..m {
                    full_stmt = CanonicalTerm::Forall(CoreType::Set, Arc::new(full_stmt));
                }
                if self.known_hyps.contains(&full_stmt) || term_size_bounded(&full_stmt, 384) > 384
                {
                    continue;
                }
                if !budget.consume_work(4) {
                    break;
                }
                let mut trial_rec = reconstructor.clone();
                let res = (|| -> Result<BuiltProof<G>, ReconstructError> {
                    let mut ctxs = Vec::with_capacity(m + 1);
                    ctxs.push(self.work_ctx.clone());
                    for _ in 0..m {
                        let next = ctxs.last().unwrap().extend_binder(CoreType::Set);
                        ctxs.push(next);
                    }
                    let ctx_y = ctxs.last().unwrap();
                    let mut ex_pf = materialize_fact(src, ctx_y, &mut trial_rec)?;
                    for slot in 0..m {
                        let b_sc = ctx_y
                            .scoped_term(&CanonicalTerm::Bound(m - 1 - slot))
                            .map_err(|_| ReconstructError::CoreCheck)?;
                        ex_pf = trial_rec.prove_forall_elim(ex_pf, b_sc)?;
                    }
                    let disj_sc = ctx_y
                        .scoped_term(&disj)
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    let ctx_yx = ctx_y.extend_binder(CoreType::Prop);
                    let body_sc = ctx_yx
                        .scoped_term(&body)
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    let ctx_yxh = ctx_yx.extend_hypothesis(body_sc.clone());
                    let x_sc = ctx_yxh
                        .scoped_term(&CanonicalTerm::Bound(0))
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    let disj_s1 = felix_core::shift_canonical(1, 0, &disj);
                    let disj_s1_sc = ctx_yxh
                        .scoped_term(&disj_s1)
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    let b_top_s1 = felix_core::shift_canonical(1, 0, &body_top);
                    let b_bot_s1 = felix_core::shift_canonical(1, 0, &body_bot);
                    let raw_top_s1 =
                        replace_subterm(&body, &CanonicalTerm::Bound(0), &CanonicalTerm::Truth, 0)
                            .0;
                    let raw_bot_s1 =
                        replace_subterm(&body, &CanonicalTerm::Bound(0), &CanonicalTerm::Falsum, 0)
                            .0;
                    let pred_body = build_leibniz_pred(&body, &CanonicalTerm::Bound(0));

                    let build_side =
                        |is_top: bool,
                         rec: &mut ProofReconstructor<'_, G>|
                         -> Result<BuiltProof<G>, ReconstructError> {
                            let val = if is_top {
                                CanonicalTerm::Truth
                            } else {
                                CanonicalTerm::Falsum
                            };
                            let eq_sc = ctx_yxh
                                .scoped_term(&CanonicalTerm::Eq(
                                    CoreType::Prop,
                                    Arc::new(CanonicalTerm::Bound(0)),
                                    Arc::new(val),
                                ))
                                .map_err(|_| ReconstructError::CoreCheck)?;
                            let b_ctx = ctx_yxh.extend_hypothesis(eq_sc);
                            let h_eq = rec.use_hypothesis_in(&b_ctx, 0)?;
                            let h_body = rec.use_hypothesis_in(&b_ctx, 1)?;
                            let target_raw = if is_top { &raw_top_s1 } else { &raw_bot_s1 };
                            let target_norm = if is_top { &b_top_s1 } else { &b_bot_s1 };
                            let mut inst_pf = if let Some(pb) = &pred_body {
                                rec.prove_subst_eq_in(&b_ctx, h_body, h_eq, pb, target_raw)?
                            } else {
                                h_body
                            };
                            if inst_pf.statement().term() != target_norm {
                                let tn_sc = b_ctx
                                    .scoped_term(target_norm)
                                    .map_err(|_| ReconstructError::CoreCheck)?;
                                inst_pf = rec.prove_convert_in(&b_ctx, inst_pf, &tn_sc)?;
                            }
                            if is_top {
                                let other_sc = b_ctx
                                    .scoped_term(&b_bot_s1)
                                    .map_err(|_| ReconstructError::CoreCheck)?;
                                rec.prove_or_left_in(&b_ctx, inst_pf, other_sc)
                            } else {
                                let other_sc = b_ctx
                                    .scoped_term(&b_top_s1)
                                    .map_err(|_| ReconstructError::CoreCheck)?;
                                rec.prove_or_right_in(&b_ctx, other_sc, inst_pf)
                            }
                        };
                    let pf_top = build_side(true, &mut trial_rec)?;
                    let pf_bot = build_side(false, &mut trial_rec)?;
                    let disj_in_yxh = trial_rec.prove_by_bool_cases_in(
                        &ctx_yxh,
                        x_sc,
                        &disj_s1_sc,
                        pf_top,
                        pf_bot,
                    )?;
                    let body_imp = trial_rec.prove_imp_intro(body_sc, disj_in_yxh)?;
                    let mut pf = trial_rec.prove_exists_elim_in(ctx_y, ex_pf, disj_sc, body_imp)?;
                    for outer_ctx in ctxs[..m].iter().rev() {
                        pf = trial_rec.prove_forall_intro_in(outer_ctx, CoreType::Set, pf)?;
                    }
                    Ok(pf)
                })();
                if let Ok(disj_pf) = res {
                    *reconstructor = trial_rec;
                    let stmt = disj_pf.statement().clone();
                    self.known_hyps.insert(stmt.term().clone());
                    self.work_ctx = self.work_ctx.extend_hypothesis(stmt.clone());
                    self.wrappers
                        .push(HoWrapper::CutLemma { stmt, pf: disj_pf });
                    self.progress = true;
                }
            }
        }
    }
}
impl<G: Clone + Ord> Reduction<G> {
    pub(super) fn eliminate_church_disjunction(
        &mut self,
        round: &Round<G>,
        budget: &mut BudgetTracker,
        reconstructor: &mut ProofReconstructor<'_, G>,
    ) {
        // Step 1.5b: Church-Disjunction Elimination (`SEU600^2` `binunionEcases`):
        // From `∀x_1..x_m:Set. [cond =>] ∀P:Prop. (A => P) => (B => P) => P` (`0 <= m <= 4`),
        // instantiate `P := A ∨ B` and discharge `A => A ∨ B` / `B => A ∨ B`, yielding pure FOF
        // `∀x̄:Set. [cond =>] (A ∨ B)` in ~10 kernel nodes!
        {
            struct ChurchDisjCand<G> {
                src: FactRef,
                m: usize,
                cond_before_p: bool,
                cond: Option<CanonicalTerm<G>>,
                a: CanonicalTerm<G>,
                b: CanonicalTerm<G>,
            }
            let detect_church_disj = |src: FactRef,
                                      t: &CanonicalTerm<G>|
             -> Option<ChurchDisjCand<G>> {
                let mut m = 0usize;
                let mut cur = t;
                while let CanonicalTerm::Forall(CoreType::Set, b) = cur {
                    m += 1;
                    cur = b.as_ref();
                    if m > 4 {
                        return None;
                    }
                }
                // Support BOTH `∀x̄:Set. cond => ∀P:Prop. (A=>P)=>(B=>P)=>P`
                // AND `∀x̄:Set. ∀P:Prop. cond => (A=>P)=>(B=>P)=>P` (`SEU600^2` `binunionEcases`!).
                let (cond_before_p, cond, p_body) = if let CanonicalTerm::Imp(c, rest) = cur {
                    if let CanonicalTerm::Forall(CoreType::Prop, pb) = rest.as_ref() {
                        (true, Some(c.as_ref().clone()), pb.as_ref())
                    } else {
                        return None;
                    }
                } else if let CanonicalTerm::Forall(CoreType::Prop, pb) = cur {
                    if let CanonicalTerm::Imp(c_s1, rest) = pb.as_ref() {
                        if let Some(c_un) = unshift_canonical(c_s1, 1, 0) {
                            if matches!(rest.as_ref(), CanonicalTerm::Imp(_, rest2) if matches!(rest2.as_ref(), CanonicalTerm::Imp(_, concl) if matches!(concl.as_ref(), CanonicalTerm::Bound(0))))
                            {
                                (false, Some(c_un), rest.as_ref())
                            } else {
                                (false, None, pb.as_ref())
                            }
                        } else {
                            (false, None, pb.as_ref())
                        }
                    } else {
                        (false, None, pb.as_ref())
                    }
                } else {
                    return None;
                };
                let CanonicalTerm::Imp(ant1, rest1) = p_body else {
                    return None;
                };
                let CanonicalTerm::Imp(ant2, concl) = rest1.as_ref() else {
                    return None;
                };
                if !matches!(concl.as_ref(), CanonicalTerm::Bound(0)) {
                    return None;
                }
                let CanonicalTerm::Imp(a_s1, p1) = ant1.as_ref() else {
                    return None;
                };
                let CanonicalTerm::Imp(b_s1, p2) = ant2.as_ref() else {
                    return None;
                };
                if !matches!(p1.as_ref(), CanonicalTerm::Bound(0))
                    || !matches!(p2.as_ref(), CanonicalTerm::Bound(0))
                {
                    return None;
                }
                let a = unshift_canonical(a_s1, 1, 0)?;
                let b = unshift_canonical(b_s1, 1, 0)?;
                Some(ChurchDisjCand {
                    src,
                    m,
                    cond_before_p,
                    cond,
                    a,
                    b,
                })
            };
            let mut cd_cands: Vec<ChurchDisjCand<G>> = Vec::new();
            for (ix, h) in self.work_ctx.hypotheses().iter().enumerate() {
                if let Some(c) = detect_church_disj(hyp_ref(&self.work_ctx, ix), h.term()) {
                    cd_cands.push(c);
                }
            }
            for (ix, emb) in round.embedded_premises.iter().enumerate() {
                let src = FactRef::Premise(ix);
                if round.is_connected(src) {
                    if let Some(c) = detect_church_disj(src, emb) {
                        cd_cands.push(c);
                    }
                }
            }
            for cd in cd_cands.into_iter().take(4) {
                let disj = CanonicalTerm::Or(Arc::new(cd.a.clone()), Arc::new(cd.b.clone()));
                let inner_stmt = match &cd.cond {
                    Some(c) => CanonicalTerm::Imp(Arc::new(c.clone()), Arc::new(disj.clone())),
                    None => disj.clone(),
                };
                let mut full_stmt = inner_stmt;
                for _ in 0..cd.m {
                    full_stmt = CanonicalTerm::Forall(CoreType::Set, Arc::new(full_stmt));
                }
                if self.known_hyps.contains(&full_stmt) || !budget.consume_work(3) {
                    continue;
                }
                let mut trial_rec = reconstructor.clone();
                let res = (|| -> Result<BuiltProof<G>, ReconstructError> {
                    let mut ctxs = Vec::with_capacity(cd.m + 1);
                    ctxs.push(self.work_ctx.clone());
                    for _ in 0..cd.m {
                        let next = ctxs.last().unwrap().extend_binder(CoreType::Set);
                        ctxs.push(next);
                    }
                    let ctx_m = ctxs.last().unwrap();
                    let (base_ctx, cond_sc_opt) = if let Some(c) = &cd.cond {
                        let c_sc = ctx_m
                            .scoped_term(c)
                            .map_err(|_| ReconstructError::CoreCheck)?;
                        (ctx_m.extend_hypothesis(c_sc.clone()), Some(c_sc))
                    } else {
                        (ctx_m.clone(), None)
                    };
                    let mut pf = materialize_fact(cd.src, &base_ctx, &mut trial_rec)?;
                    for slot in 0..cd.m {
                        let x_sc = base_ctx
                            .scoped_term(&CanonicalTerm::Bound(cd.m - 1 - slot))
                            .map_err(|_| ReconstructError::CoreCheck)?;
                        pf = trial_rec.prove_forall_elim(pf, x_sc)?;
                    }
                    let disj_sc = base_ctx
                        .scoped_term(&disj)
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    if cd.cond_before_p {
                        if cond_sc_opt.is_some() {
                            let h_c = trial_rec.use_hypothesis_in(&base_ctx, 0)?;
                            pf = trial_rec.prove_imp_elim(pf, h_c)?;
                        }
                        pf = trial_rec.prove_forall_elim(pf, disj_sc)?;
                    } else {
                        pf = trial_rec.prove_forall_elim(pf, disj_sc)?;
                        if cond_sc_opt.is_some() {
                            let h_c = trial_rec.use_hypothesis_in(&base_ctx, 0)?;
                            pf = trial_rec.prove_imp_elim(pf, h_c)?;
                        }
                    }
                    // Prove `A => A ∨ B`
                    let a_sc = base_ctx
                        .scoped_term(&cd.a)
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    let b_sc = base_ctx
                        .scoped_term(&cd.b)
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    let ctx_a = base_ctx.extend_hypothesis(a_sc.clone());
                    let h_a = trial_rec.use_hypothesis_in(&ctx_a, 0)?;
                    let b_in_a = ctx_a
                        .scoped_term(&cd.b)
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    let or_l = trial_rec.prove_or_left_in(&ctx_a, h_a, b_in_a)?;
                    let imp_l = trial_rec.prove_imp_intro(a_sc, or_l)?;
                    // Prove `B => A ∨ B`
                    let ctx_b = base_ctx.extend_hypothesis(b_sc.clone());
                    let h_b = trial_rec.use_hypothesis_in(&ctx_b, 0)?;
                    let a_in_b = ctx_b
                        .scoped_term(&cd.a)
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    let or_r = trial_rec.prove_or_right_in(&ctx_b, a_in_b, h_b)?;
                    let imp_r = trial_rec.prove_imp_intro(b_sc, or_r)?;
                    pf = trial_rec.prove_imp_elim(pf, imp_l)?;
                    pf = trial_rec.prove_imp_elim(pf, imp_r)?;
                    if let Some(c_sc) = cond_sc_opt {
                        pf = trial_rec.prove_imp_intro(c_sc, pf)?;
                    }
                    for outer_ctx in ctxs[..cd.m].iter().rev() {
                        pf = trial_rec.prove_forall_intro_in(outer_ctx, CoreType::Set, pf)?;
                    }
                    Ok(pf)
                })();
                if let Ok(cd_pf) = res {
                    *reconstructor = trial_rec;
                    let stmt = cd_pf.statement().clone();
                    self.known_hyps.insert(stmt.term().clone());
                    self.work_ctx = self.work_ctx.extend_hypothesis(stmt.clone());
                    self.wrappers.push(HoWrapper::CutLemma { stmt, pf: cd_pf });
                    self.eliminated_church_disj = true;
                    self.progress = true;
                }
            }
        }
    }
}
