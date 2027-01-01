use super::*;

impl<G: Clone + Ord> Reduction<G> {
    pub(super) fn positive_extensionality(
        &mut self,
        round: &Round<G>,
        budget: &mut BudgetTracker,
        reconstructor: &mut ProofReconstructor<'_, G>,
    ) {
        // Step 2d: Positive Functional Extensionality (`PosExt`):
        // From a hypothesis/premise `∀x_1:T_1 ... ∀x_k:T_k. (f @ x_1 ... @ x_k) =_B (g @ x_1 ... @ x_k)`
        // (`1 <= k <= 3`, `f, g` independent of `x_1..x_k`, `f != g`), derive `f =_{T_1->...->T_k->B} g`
        // via `EqualityCongruenceLambda` + native βη conversion!
        {
            struct PosExtCand<G> {
                src: FactRef,
                tys: Vec<CoreType>,
                ret_ty: CoreType,
                f: CanonicalTerm<G>,
                g: CanonicalTerm<G>,
            }
            let mut posext_cands: Vec<PosExtCand<G>> = Vec::new();
            let detect_posext =
                |src: FactRef, formula: &CanonicalTerm<G>| -> Option<PosExtCand<G>> {
                    let mut tys = Vec::new();
                    let mut cur = formula;
                    while let CanonicalTerm::Forall(ty, b) = cur {
                        tys.push(ty.clone());
                        cur = b.as_ref();
                        if tys.len() > 3 {
                            return None;
                        }
                    }
                    let k = tys.len();
                    if k == 0 {
                        return None;
                    }
                    let CanonicalTerm::Eq(ret_ty, l, r) = cur else {
                        return None;
                    };
                    // Peel `k` trailing applications `@ Bound(k-1) ... @ Bound(0)` off both sides.
                    let mut cl = l.as_ref();
                    let mut cr = r.as_ref();
                    for j in 0..k {
                        let CanonicalTerm::App(fl, al) = cl else {
                            return None;
                        };
                        let CanonicalTerm::App(fr, ar) = cr else {
                            return None;
                        };
                        if !matches!(al.as_ref(), CanonicalTerm::Bound(i) if *i == j)
                            || !matches!(ar.as_ref(), CanonicalTerm::Bound(i) if *i == j)
                        {
                            return None;
                        }
                        cl = fl.as_ref();
                        cr = fr.as_ref();
                    }
                    let f = unshift_canonical(cl, k, 0)?;
                    let g = unshift_canonical(cr, k, 0)?;
                    if f == g {
                        return None;
                    }
                    Some(PosExtCand {
                        src,
                        tys,
                        ret_ty: ret_ty.clone(),
                        f,
                        g,
                    })
                };
            for (ix, h) in self.work_ctx.hypotheses().iter().enumerate() {
                if let Some(c) = detect_posext(hyp_ref(&self.work_ctx, ix), h.term()) {
                    posext_cands.push(c);
                }
            }
            for (ix, emb) in round.embedded_premises.iter().enumerate() {
                if round.is_connected(FactRef::Premise(ix)) {
                    if let Some(c) = detect_posext(FactRef::Premise(ix), emb) {
                        posext_cands.push(c);
                    }
                }
            }
            for PosExtCand {
                src,
                tys,
                ret_ty,
                f,
                g,
            } in posext_cands
            {
                let mut fun_ty = ret_ty.clone();
                for ty in tys.iter().rev() {
                    fun_ty = CoreType::Arrow(Arc::new(ty.clone()), Arc::new(fun_ty));
                }
                let target_eq =
                    CanonicalTerm::Eq(fun_ty.clone(), Arc::new(f.clone()), Arc::new(g.clone()));
                if self.known_hyps.contains(&target_eq) {
                    continue;
                }
                if !budget.consume_work(2) {
                    break;
                }
                let mut trial_rec = reconstructor.clone();
                let res = (|| -> Result<BuiltProof<G>, ReconstructError> {
                    let k = tys.len();
                    let mut ctxs = Vec::with_capacity(k + 1);
                    ctxs.push(self.work_ctx.clone());
                    for ty in &tys {
                        let next = ctxs.last().unwrap().extend_binder(ty.clone());
                        ctxs.push(next);
                    }
                    let inner_ctx = ctxs.last().unwrap();
                    let mut pf = materialize_fact(src, inner_ctx, &mut trial_rec)?;
                    for slot in 0..k {
                        let b_sc = inner_ctx
                            .scoped_term(&CanonicalTerm::Bound(k - 1 - slot))
                            .map_err(|_| ReconstructError::CoreCheck)?;
                        pf = trial_rec.prove_forall_elim(pf, b_sc)?;
                    }
                    // Fold `k` binders back via `prove_fun_ext_in` from innermost to outermost.
                    let mut cur_ty = ret_ty.clone();
                    for depth_idx in (0..k).rev() {
                        let dom_ty = tys[depth_idx].clone();
                        cur_ty = CoreType::Arrow(Arc::new(dom_ty.clone()), Arc::new(cur_ty));
                        // Reconstruct `f` and `g` applied to the outer `depth_idx` binders in `ctxs[depth_idx]`.
                        let mut fl = if depth_idx == 0 {
                            f.clone()
                        } else {
                            felix_core::shift_canonical(depth_idx, 0, &f)
                        };
                        let mut fr = if depth_idx == 0 {
                            g.clone()
                        } else {
                            felix_core::shift_canonical(depth_idx, 0, &g)
                        };
                        for j in 0..depth_idx {
                            let b = CanonicalTerm::Bound(depth_idx - 1 - j);
                            fl = CanonicalTerm::App(Arc::new(fl), Arc::new(b.clone()));
                            fr = CanonicalTerm::App(Arc::new(fr), Arc::new(b));
                        }
                        pf = trial_rec.prove_fun_ext_in(
                            &ctxs[depth_idx],
                            dom_ty,
                            cur_ty.clone(),
                            &fl,
                            &fr,
                            pf,
                        )?;
                    }
                    Ok(pf)
                })();
                if let Ok(eq_pf) = res {
                    *reconstructor = trial_rec;
                    let stmt = eq_pf.statement().clone();
                    self.known_hyps.insert(stmt.term().clone());
                    self.work_ctx = self.work_ctx.extend_hypothesis(stmt.clone());
                    self.wrappers.push(HoWrapper::CutLemma { stmt, pf: eq_pf });
                    self.progress = true;
                }
            }
        }
    }
}
impl<G: Clone + Ord> Reduction<G> {
    pub(super) fn project_definitions(
        &mut self,
        round: &Round<G>,
        budget: &mut BudgetTracker,
        reconstructor: &mut ProofReconstructor<'_, G>,
    ) {
        // Step 2e: Argument Congruence / FO-Def Projection (`ArgCong`):
        // Project SInE-connected function equations `∀z_1:T_1...z_m:T_m. lhs =_{A_1->...->A_k->B} rhs`
        // (`0 <= m <= 2`, `1 <= k <= 3`, `B ∈ {Set, Prop}`) into pointwise FOF-clausifiable equations
        // `∀z̄, x_1..x_k. β(lhs @ x̄) =_B β(rhs @ x̄)` via `prove_cong_app` + `prove_forall_intro_in`!
        // Unlocks `th0_ho_fo_defs`, `th0_cantor`, `curried_comm_m/xl`, `th0_pos_ext_apply`, `SET557^1`,
        // `SEU466^1`, and `hard_th0` arrow-equality goals!
        {
            struct ArgCongCand<G> {
                level: u8,
                src: FactRef,
                outer_tys: Vec<CoreType>,
                arg_tys: Vec<CoreType>,
                ret_ty: CoreType,
                lhs: CanonicalTerm<G>,
                rhs: CanonicalTerm<G>,
            }
            let detect_arg_cong =
                |level: u8, src: FactRef, formula: &CanonicalTerm<G>| -> Option<ArgCongCand<G>> {
                    let mut outer_tys = Vec::new();
                    let mut cur = formula;
                    while let CanonicalTerm::Forall(ty, b) = cur {
                        if *ty != CoreType::Set {
                            return None;
                        }
                        outer_tys.push(ty.clone());
                        cur = b.as_ref();
                        if outer_tys.len() > 2 {
                            return None;
                        }
                    }
                    let CanonicalTerm::Eq(eq_ty, l, r) = cur else {
                        return None;
                    };
                    if !matches!(eq_ty, CoreType::Arrow(_, _)) || l == r {
                        return None;
                    }
                    // Branch A: Pure first-order (`Set` or single `Prop`) projection (`Step 2e`),
                    // never touching Church numerals (`two = λf. ...`).
                    let mut arg_tys = Vec::new();
                    let mut ret = eq_ty;
                    let mut fo_ok = true;
                    while let CoreType::Arrow(dom, cod) = ret {
                        if **dom != CoreType::Set && **dom != CoreType::Prop {
                            fo_ok = false;
                            break;
                        }
                        arg_tys.push(dom.as_ref().clone());
                        ret = cod.as_ref();
                        if arg_tys.len() > 3 {
                            fo_ok = false;
                            break;
                        }
                    }
                    if fo_ok
                        && matches!(ret, CoreType::Set | CoreType::Prop)
                        && !arg_tys.is_empty()
                        && (!arg_tys.contains(&CoreType::Prop) || arg_tys.len() == 1)
                    {
                        return Some(ArgCongCand {
                            level,
                            src,
                            outer_tys,
                            arg_tys,
                            ret_ty: ret.clone(),
                            lhs: l.as_ref().clone(),
                            rhs: r.as_ref().clone(),
                        });
                    }
                    // Branch B: Pointfree higher-order λ-equations (`op = λx_1:T_1..λx_k:T_k. body`
                    // or symmetric `(λx_1:T_1..λx_k:T_k. body) = op`, e.g. `sup = λx y:Rel. sup y x`
                    // or `symclp = λr:Rel. sup r (conv r)`), peeling strictly the explicit `Lam`
                    // binders into `∀x_1:T_1..∀x_k:T_k. op @ x̄ = body`. Skips Church numerals
                    // `(Set->Set)->Set->Set` and pure combinator RHSes without any `Global`/`Intrinsic`.
                    if outer_tys.is_empty() {
                        for (op_side, lam_side) in
                            [(l.as_ref(), r.as_ref()), (r.as_ref(), l.as_ref())]
                        {
                            if !matches!(
                                op_side.application_spine().0,
                                CanonicalTerm::Global(_) | CanonicalTerm::Intrinsic(_)
                            ) || !matches!(lam_side, CanonicalTerm::Lam(_, _))
                            {
                                continue;
                            }
                            let mut lam_tys = Vec::new();
                            let mut r_body = lam_side;
                            let mut cur_ty = eq_ty;
                            let mut lam_ok = true;
                            while let (
                                CanonicalTerm::Lam(lty, b),
                                CoreType::Arrow(dom, cod),
                            ) = (r_body, cur_ty)
                            {
                                if lty != dom.as_ref() || lam_tys.len() >= 3 {
                                    lam_ok = false;
                                    break;
                                }
                                lam_tys.push(lty.clone());
                                r_body = b.as_ref();
                                cur_ty = cod.as_ref();
                            }
                            if !lam_ok || lam_tys.is_empty() {
                                continue;
                            }
                            let is_church_numeral = lam_tys.len() == 2
                                && *cur_ty == CoreType::Set
                                && lam_tys[0]
                                    == CoreType::Arrow(
                                        Arc::new(CoreType::Set),
                                        Arc::new(CoreType::Set),
                                    )
                                && lam_tys[1] == CoreType::Set;
                            let body_has_global = crate::dag::any([r_body], |n| {
                                matches!(
                                    n,
                                    CanonicalTerm::Global(_) | CanonicalTerm::Intrinsic(_)
                                )
                            });
                            let shifted_op =
                                felix_core::shift_canonical(lam_tys.len(), 0, op_side);
                            let is_self_rec = contains_term(r_body, &shifted_op, 0);
                            let returns_arrow = matches!(cur_ty, CoreType::Arrow(_, _));
                            if !is_church_numeral
                                && body_has_global
                                && (is_self_rec || returns_arrow)
                            {
                                return Some(ArgCongCand {
                                    level,
                                    src,
                                    outer_tys,
                                    arg_tys: lam_tys,
                                    ret_ty: cur_ty.clone(),
                                    lhs: l.as_ref().clone(),
                                    rhs: r.as_ref().clone(),
                                });
                            }
                        }
                    }
                    None
                };

            let mut ac_cands: Vec<ArgCongCand<G>> = Vec::new();
            for (ix, h) in self.work_ctx.hypotheses().iter().enumerate() {
                if let Some(c) = detect_arg_cong(0, hyp_ref(&self.work_ctx, ix), h.term()) {
                    ac_cands.push(c);
                }
            }
            for (ix, emb) in round.embedded_premises.iter().enumerate() {
                let src = FactRef::Premise(ix);
                if round.is_connected(src) {
                    if let Some(c) =
                        detect_arg_cong(fact_sine_level(src, &round.prem_levels), src, emb)
                    {
                        ac_cands.push(c);
                    }
                }
            }
            ac_cands.sort_by_key(|c| c.level);

            let mut ac_added = 0usize;
            for cand in ac_cands {
                if ac_added >= 12 || self.work_ctx.hypotheses().len() >= 84 {
                    break;
                }
                let m = cand.outer_tys.len();
                let k = cand.arg_tys.len();
                let mut l_app = felix_core::shift_canonical(k, 0, &cand.lhs);
                let mut r_app = felix_core::shift_canonical(k, 0, &cand.rhs);
                for j in 0..k {
                    let b = CanonicalTerm::Bound(k - 1 - j);
                    l_app = CanonicalTerm::App(Arc::new(l_app), Arc::new(b.clone()));
                    r_app = CanonicalTerm::App(Arc::new(r_app), Arc::new(b));
                }
                let (Some(l_norm), Some(r_norm)) = (
                    beta_norm_checked(&l_app, budget),
                    beta_norm_checked(&r_app, budget),
                ) else {
                    continue;
                };
                if l_norm == r_norm {
                    continue;
                }
                let eq_norm = CanonicalTerm::Eq(
                    cand.ret_ty.clone(),
                    Arc::new(l_norm.clone()),
                    Arc::new(r_norm.clone()),
                );
                let mut full_stmt = eq_norm.clone();
                for ty in cand.arg_tys.iter().rev() {
                    full_stmt = CanonicalTerm::Forall(ty.clone(), Arc::new(full_stmt));
                }
                for ty in cand.outer_tys.iter().rev() {
                    full_stmt = CanonicalTerm::Forall(ty.clone(), Arc::new(full_stmt));
                }
                if self.known_hyps.contains(&full_stmt) || term_size_bounded(&full_stmt, 384) > 384
                {
                    continue;
                }
                if !budget.consume_work(2) {
                    break;
                }
                let mut trial_rec = reconstructor.clone();
                let res = (|| -> Result<BuiltProof<G>, ReconstructError> {
                    let mut all_tys = Vec::with_capacity(m + k);
                    all_tys.extend(cand.outer_tys.iter().cloned());
                    all_tys.extend(cand.arg_tys.iter().cloned());
                    let mut ctxs = Vec::with_capacity(m + k + 1);
                    ctxs.push(self.work_ctx.clone());
                    for ty in &all_tys {
                        let next = ctxs.last().unwrap().extend_binder(ty.clone());
                        ctxs.push(next);
                    }
                    let inner_ctx = ctxs.last().unwrap();
                    let mut pf = materialize_fact(cand.src, inner_ctx, &mut trial_rec)?;
                    for slot in 0..m {
                        let b_sc = inner_ctx
                            .scoped_term(&CanonicalTerm::Bound(m + k - 1 - slot))
                            .map_err(|_| ReconstructError::CoreCheck)?;
                        pf = trial_rec.prove_forall_elim(pf, b_sc)?;
                    }
                    for j in 0..k {
                        let b_sc = inner_ctx
                            .scoped_term(&CanonicalTerm::Bound(k - 1 - j))
                            .map_err(|_| ReconstructError::CoreCheck)?;
                        let b_refl = trial_rec.prove_refl(&b_sc)?;
                        pf = trial_rec.prove_cong_app(pf, b_refl)?;
                    }
                    if pf.statement().term() != &eq_norm {
                        let eq_norm_sc = inner_ctx
                            .scoped_term(&eq_norm)
                            .map_err(|_| ReconstructError::CoreCheck)?;
                        pf = trial_rec.prove_convert_in(inner_ctx, pf, &eq_norm_sc)?;
                    }
                    for (idx, ty) in all_tys.into_iter().enumerate().rev() {
                        pf = trial_rec.prove_forall_intro_in(&ctxs[idx], ty, pf)?;
                    }
                    Ok(pf)
                })();
                if let Ok(ac_pf) = res {
                    *reconstructor = trial_rec;
                    let stmt = ac_pf.statement().clone();
                    self.known_hyps.insert(stmt.term().clone());
                    self.work_ctx = self.work_ctx.extend_hypothesis(stmt.clone());
                    self.wrappers.push(HoWrapper::CutLemma { stmt, pf: ac_pf });
                    ac_added += 1;
                    self.progress = true;
                }
            }
        }
    }
}
impl<G: Clone + Ord> Reduction<G> {
    pub(super) fn eliminate_predicate_equalities(
        &mut self,
        round: &Round<G>,
        budget: &mut BudgetTracker,
        reconstructor: &mut ProofReconstructor<'_, G>,
    ) {
        // Step 2f: Vampire Leibniz Equality Elimination + Negative Extensionality (`NegExt`):
        // 1. From `∀x_1:T_1..x_m:T_m. ∀P:(A->Prop). (P @ s <=> P @ t)` or `(P @ s => P @ t)`
        //    (`0 <= m <= 2`, `P` unused in `s, t`), instantiate `P := λy:A. s =_A y` + `Refl(s)`
        //    -> `∀x̄. s =_A t` (`SYO374^5` in ~15 kernel nodes!).
        // 2. From local hypothesis `¬(f =_{A->B} g)` or `(f =_{A->B} g) → ⊥`, derive
        //    `∃x:A. ¬(f @ x =_B g @ x)` via `prove_neg_ext_in` (`SET096^1`, `SEV085^5`!).
        {
            struct LeibnizCand<G> {
                src: FactRef,
                outer_tys: Vec<CoreType>,
                a_ty: CoreType,
                s: CanonicalTerm<G>,
                t: CanonicalTerm<G>,
                is_iff: bool,
            }
            let detect_leibniz = |src: FactRef, f: &CanonicalTerm<G>| -> Option<LeibnizCand<G>> {
                let mut outer_tys = Vec::new();
                let mut cur = f;
                while let CanonicalTerm::Forall(ty, b) = cur {
                    if let CoreType::Arrow(dom, cod) = ty {
                        if **cod == CoreType::Prop {
                            let (lhs_p, rhs_p, is_iff) = match b.as_ref() {
                                CanonicalTerm::Imp(l, r) => (l.as_ref(), r.as_ref(), false),
                                CanonicalTerm::Eq(CoreType::Prop, l, r) => {
                                    (l.as_ref(), r.as_ref(), true)
                                }
                                _ => break,
                            };
                            if let (CanonicalTerm::App(pl, s_s1), CanonicalTerm::App(pr, t_s1)) =
                                (lhs_p, rhs_p)
                            {
                                if matches!(pl.as_ref(), CanonicalTerm::Bound(0))
                                    && matches!(pr.as_ref(), CanonicalTerm::Bound(0))
                                {
                                    if let (Some(s), Some(t)) = (
                                        unshift_canonical(s_s1, 1, 0),
                                        unshift_canonical(t_s1, 1, 0),
                                    ) {
                                        if s != t {
                                            return Some(LeibnizCand {
                                                src,
                                                outer_tys,
                                                a_ty: dom.as_ref().clone(),
                                                s,
                                                t,
                                                is_iff,
                                            });
                                        }
                                    }
                                }
                            }
                        }
                    }
                    if outer_tys.len() >= 2 {
                        return None;
                    }
                    outer_tys.push(ty.clone());
                    cur = b.as_ref();
                }
                None
            };
            let mut leib_cands: Vec<LeibnizCand<G>> = Vec::new();
            for (ix, h) in self.work_ctx.hypotheses().iter().enumerate() {
                if let Some(c) = detect_leibniz(hyp_ref(&self.work_ctx, ix), h.term()) {
                    leib_cands.push(c);
                }
            }
            for (ix, emb) in round.embedded_premises.iter().enumerate() {
                let src = FactRef::Premise(ix);
                if round.is_connected(src) {
                    if let Some(c) = detect_leibniz(src, emb) {
                        leib_cands.push(c);
                    }
                }
            }
            for lc in leib_cands.into_iter().take(4) {
                let eq_st = CanonicalTerm::Eq(
                    lc.a_ty.clone(),
                    Arc::new(lc.s.clone()),
                    Arc::new(lc.t.clone()),
                );
                let mut full_stmt = eq_st.clone();
                for ty in lc.outer_tys.iter().rev() {
                    full_stmt = CanonicalTerm::Forall(ty.clone(), Arc::new(full_stmt));
                }
                if self.known_hyps.contains(&full_stmt) || !budget.consume_work(3) {
                    continue;
                }
                let mut trial_rec = reconstructor.clone();
                let res = (|| -> Result<BuiltProof<G>, ReconstructError> {
                    let m = lc.outer_tys.len();
                    let mut ctxs = Vec::with_capacity(m + 1);
                    ctxs.push(self.work_ctx.clone());
                    for ty in &lc.outer_tys {
                        let next = ctxs.last().unwrap().extend_binder(ty.clone());
                        ctxs.push(next);
                    }
                    let inner_ctx = ctxs.last().unwrap();
                    let mut pf = materialize_fact(lc.src, inner_ctx, &mut trial_rec)?;
                    for slot in 0..m {
                        let x_sc = inner_ctx
                            .scoped_term(&CanonicalTerm::Bound(m - 1 - slot))
                            .map_err(|_| ReconstructError::CoreCheck)?;
                        pf = trial_rec.prove_forall_elim(pf, x_sc)?;
                    }
                    let s_s1 = felix_core::shift_canonical(1, 0, &lc.s);
                    let pred_lam = CanonicalTerm::Lam(
                        lc.a_ty.clone(),
                        Arc::new(CanonicalTerm::Eq(
                            lc.a_ty.clone(),
                            Arc::new(s_s1),
                            Arc::new(CanonicalTerm::Bound(0)),
                        )),
                    );
                    let pred_sc = inner_ctx
                        .scoped_term(&pred_lam)
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    pf = trial_rec.prove_forall_elim(pf, pred_sc)?;
                    let s_eq_s = CanonicalTerm::Eq(
                        lc.a_ty.clone(),
                        Arc::new(lc.s.clone()),
                        Arc::new(lc.s.clone()),
                    );
                    let target_beta = if lc.is_iff {
                        CanonicalTerm::Eq(CoreType::Prop, Arc::new(s_eq_s), Arc::new(eq_st.clone()))
                    } else {
                        CanonicalTerm::Imp(Arc::new(s_eq_s), Arc::new(eq_st.clone()))
                    };
                    let tb_sc = inner_ctx
                        .scoped_term(&target_beta)
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    pf = trial_rec.prove_convert_in(inner_ctx, pf, &tb_sc)?;
                    let s_sc = inner_ctx
                        .scoped_term(&lc.s)
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    let refl_s = trial_rec.prove_refl(&s_sc)?;
                    pf = if lc.is_iff {
                        trial_rec.prove_eq_mp(pf, refl_s)?
                    } else {
                        trial_rec.prove_imp_elim(pf, refl_s)?
                    };
                    for (idx, ty) in lc.outer_tys.into_iter().enumerate().rev() {
                        pf = trial_rec.prove_forall_intro_in(&ctxs[idx], ty, pf)?;
                    }
                    Ok(pf)
                })();
                if let Ok(eq_pf) = res {
                    *reconstructor = trial_rec;
                    let stmt = eq_pf.statement().clone();
                    self.known_hyps.insert(stmt.term().clone());
                    self.work_ctx = self.work_ctx.extend_hypothesis(stmt.clone());
                    self.wrappers.push(HoWrapper::CutLemma { stmt, pf: eq_pf });
                    self.progress = true;
                }
            }

            // Negative Extensionality (`NegExt`): unpack `¬(f =_{dom->cod} g)` into `∃x:dom. ¬(f x = g x)`.
            struct NegExtCand<G> {
                src: FactRef,
                dom_ty: CoreType,
                cod_ty: CoreType,
                f_t: CanonicalTerm<G>,
                g_t: CanonicalTerm<G>,
                is_imp_fal: bool,
            }
            let mut neg_ext_cands: Vec<NegExtCand<G>> = Vec::new();
            for (ix, h) in self.work_ctx.hypotheses().iter().enumerate() {
                let src = hyp_ref(&self.work_ctx, ix);
                let (eq_opt, is_imp_fal) = match h.term() {
                    CanonicalTerm::Not(inner) => (Some(inner.as_ref()), false),
                    CanonicalTerm::Imp(inner, bot)
                        if matches!(bot.as_ref(), CanonicalTerm::Falsum) =>
                    {
                        (Some(inner.as_ref()), true)
                    }
                    _ => (None, false),
                };
                if let Some(CanonicalTerm::Eq(CoreType::Arrow(dom, cod), f, g)) = eq_opt {
                    neg_ext_cands.push(NegExtCand {
                        src,
                        dom_ty: dom.as_ref().clone(),
                        cod_ty: cod.as_ref().clone(),
                        f_t: f.as_ref().clone(),
                        g_t: g.as_ref().clone(),
                        is_imp_fal,
                    });
                }
            }
            for (ix, emb) in round.embedded_premises.iter().enumerate() {
                if !round.is_connected(FactRef::Premise(ix)) {
                    continue;
                }
                let (eq_opt, is_imp_fal) = match emb {
                    CanonicalTerm::Not(inner) => (Some(inner.as_ref()), false),
                    CanonicalTerm::Imp(inner, bot)
                        if matches!(bot.as_ref(), CanonicalTerm::Falsum) =>
                    {
                        (Some(inner.as_ref()), true)
                    }
                    _ => (None, false),
                };
                if let Some(CanonicalTerm::Eq(CoreType::Arrow(dom, cod), f, g)) = eq_opt {
                    neg_ext_cands.push(NegExtCand {
                        src: FactRef::Premise(ix),
                        dom_ty: dom.as_ref().clone(),
                        cod_ty: cod.as_ref().clone(),
                        f_t: f.as_ref().clone(),
                        g_t: g.as_ref().clone(),
                        is_imp_fal,
                    });
                }
            }
            for NegExtCand {
                src,
                dom_ty,
                cod_ty,
                f_t,
                g_t,
                is_imp_fal,
            } in neg_ext_cands.into_iter().take(4)
            {
                let f_s1 = felix_core::shift_canonical(1, 0, &f_t);
                let g_s1 = felix_core::shift_canonical(1, 0, &g_t);
                let ex_t = CanonicalTerm::Exists(
                    dom_ty.clone(),
                    Arc::new(CanonicalTerm::Not(Arc::new(CanonicalTerm::Eq(
                        cod_ty.clone(),
                        Arc::new(CanonicalTerm::App(
                            Arc::new(f_s1),
                            Arc::new(CanonicalTerm::Bound(0)),
                        )),
                        Arc::new(CanonicalTerm::App(
                            Arc::new(g_s1),
                            Arc::new(CanonicalTerm::Bound(0)),
                        )),
                    )))),
                );
                if self.known_hyps.contains(&ex_t) || !budget.consume_work(4) {
                    continue;
                }
                let mut trial_rec = reconstructor.clone();
                let res = (|| -> Result<BuiltProof<G>, ReconstructError> {
                    let neq_pf = materialize_fact(src, &self.work_ctx, &mut trial_rec)?;
                    trial_rec.prove_neg_ext_in(
                        &self.work_ctx,
                        dom_ty,
                        cod_ty,
                        &f_t,
                        &g_t,
                        neq_pf,
                        is_imp_fal,
                    )
                })();
                if let Ok(ex_pf) = res {
                    *reconstructor = trial_rec;
                    let stmt = ex_pf.statement().clone();
                    self.known_hyps.insert(stmt.term().clone());
                    self.work_ctx = self.work_ctx.extend_hypothesis(stmt.clone());
                    self.wrappers.push(HoWrapper::CutLemma { stmt, pf: ex_pf });
                    self.progress = true;
                }
            }
        }
    }
}
