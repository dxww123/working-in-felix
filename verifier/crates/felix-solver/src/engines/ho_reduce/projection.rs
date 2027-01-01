use super::*;

impl<G: Clone + Ord> Reduction<G> {
    pub(super) fn project_arguments(
        &mut self,
        rules: &Rules<G>,
        cands: &Candidates<G>,
        budget: &mut BudgetTracker,
        reconstructor: &mut ProofReconstructor<'_, G>,
    ) {
        // Step 3.0: `HO-ArgCong` — project `EqDef`s with 1 `Arrow` arg mixed with `Set` args
        // by FIRST collecting actual `Arrow` argument tuples observed in applications of
        // `cand.lhs` in `cands.scan_formulas`. Fall back to `cands.by_ty.take(3)`
        // only if there are no applications of `cand.lhs` in `cands.scan_formulas`.
        if !rules.ho_arg_cong_cands.is_empty() && self.work_ctx.hypotheses().len() < 84 {
            let mut ho_ac_added = 0usize;
            for cand in &rules.ho_arg_cong_cands {
                if ho_ac_added >= 8 || self.work_ctx.hypotheses().len() >= 84 {
                    break;
                }
                let arrow_slots: Vec<usize> = cand
                    .arg_tys
                    .iter()
                    .enumerate()
                    .filter_map(|(i, ty)| matches!(ty, CoreType::Arrow(_, _)).then_some(i))
                    .collect();
                let (cand_head, cand_fixed_args) = cand.lhs.application_spine();
                let base_offset = cand_fixed_args.len();
                let mut observed_set: BTreeSet<Vec<CanonicalTerm<G>>> = BTreeSet::new();
                if matches!(
                    cand_head,
                    CanonicalTerm::Global(_) | CanonicalTerm::Intrinsic(_)
                ) {
                    for f in &cands.scan_formulas {
                        let mut st: Vec<(&CanonicalTerm<G>, usize)> = vec![(f, 0)];
                        let mut seen = std::collections::HashSet::new();
                        let mut scan_credit = 0;
                        while let Some((cur, d)) = st.pop() {
                            if !seen.insert((std::ptr::from_ref(cur), d)) {
                                continue;
                            }
                            if !budget.prepay(1, &mut scan_credit) {
                                return;
                            }
                            if let CanonicalTerm::App(_, _) = cur {
                                let (h, args) = cur.application_spine();
                                if h == cand_head {
                                    let mut tuple = Vec::with_capacity(arrow_slots.len());
                                    let mut ok = true;
                                    for &slot in &arrow_slots {
                                        let idx = base_offset + slot;
                                        if idx >= args.len() {
                                            ok = false;
                                            break;
                                        }
                                        let Some(unsh) = unshift_canonical(args[idx], d, 0) else {
                                            ok = false;
                                            break;
                                        };
                                        let norm = beta_norm(&unsh, budget);
                                        if self
                                            .work_ctx
                                            .scoped_term(&norm)
                                            .ok()
                                            .is_some_and(|sc| *sc.core_type() == cand.arg_tys[slot])
                                        {
                                            tuple.push(norm);
                                        } else {
                                            ok = false;
                                            break;
                                        }
                                    }
                                    if ok && !tuple.is_empty() {
                                        observed_set.insert(tuple);
                                        if observed_set.len() >= 4 {
                                            break;
                                        }
                                    }
                                }
                            }
                            match cur {
                                CanonicalTerm::App(a, b)
                                | CanonicalTerm::And(a, b)
                                | CanonicalTerm::Or(a, b)
                                | CanonicalTerm::Imp(a, b)
                                | CanonicalTerm::Eq(_, a, b) => {
                                    st.push((a, d));
                                    st.push((b, d));
                                }
                                CanonicalTerm::Not(a) => st.push((a, d)),
                                CanonicalTerm::Lam(_, b)
                                | CanonicalTerm::Forall(_, b)
                                | CanonicalTerm::Exists(_, b) => st.push((b, d + 1)),
                                _ => {}
                            }
                        }
                        if observed_set.len() >= 4 {
                            break;
                        }
                    }
                }
                let combos: Vec<Vec<CanonicalTerm<G>>> = if !observed_set.is_empty() {
                    observed_set.into_iter().collect()
                } else {
                    let mut c_out: Vec<Vec<CanonicalTerm<G>>> = vec![Vec::new()];
                    for &slot in &arrow_slots {
                        let Some(cands) = cands.by_ty.get(&cand.arg_tys[slot]) else {
                            c_out.clear();
                            break;
                        };
                        let mut next = Vec::new();
                        for prefix in &c_out {
                            for c in cands.iter().take(3) {
                                let mut v = prefix.clone();
                                v.push(c.clone());
                                next.push(v);
                                if next.len() >= 4 {
                                    break;
                                }
                            }
                            if next.len() >= 4 {
                                break;
                            }
                        }
                        c_out = next;
                    }
                    c_out
                };
                let set_slots: Vec<usize> = cand
                    .arg_tys
                    .iter()
                    .enumerate()
                    .filter_map(|(i, ty)| (*ty == CoreType::Set).then_some(i))
                    .collect();
                let m = cand.outer_set_count;
                let total_set_binders = m + set_slots.len();
                for arrow_vals in combos {
                    if ho_ac_added >= 8 || self.work_ctx.hypotheses().len() >= 84 {
                        break;
                    }
                    let mut l_app = felix_core::shift_canonical(set_slots.len(), 0, &cand.lhs);
                    let mut r_app = felix_core::shift_canonical(set_slots.len(), 0, &cand.rhs);
                    let mut a_pos = 0usize;
                    let mut s_pos = 0usize;
                    let mut app_args: Vec<CanonicalTerm<G>> =
                        Vec::with_capacity(cand.arg_tys.len());
                    for ty in &cand.arg_tys {
                        let arg_t = if matches!(ty, CoreType::Arrow(_, _)) {
                            let av = &arrow_vals[a_pos];
                            a_pos += 1;
                            if total_set_binders == 0 {
                                av.clone()
                            } else {
                                felix_core::shift_canonical(total_set_binders, 0, av)
                            }
                        } else {
                            let b = CanonicalTerm::Bound(set_slots.len() - 1 - s_pos);
                            s_pos += 1;
                            b
                        };
                        l_app = CanonicalTerm::App(Arc::new(l_app), Arc::new(arg_t.clone()));
                        r_app = CanonicalTerm::App(Arc::new(r_app), Arc::new(arg_t.clone()));
                        app_args.push(arg_t);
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
                    let eq_norm =
                        CanonicalTerm::Eq(cand.ret_ty.clone(), Arc::new(l_norm), Arc::new(r_norm));
                    let mut full_stmt = eq_norm.clone();
                    for _ in 0..total_set_binders {
                        full_stmt = CanonicalTerm::Forall(CoreType::Set, Arc::new(full_stmt));
                    }
                    if self.known_hyps.contains(&full_stmt)
                        || term_size_bounded(&full_stmt, 384) > 384
                    {
                        continue;
                    }
                    if !budget.consume_work(2) {
                        break;
                    }
                    let mut trial_rec = reconstructor.clone();
                    let res = (|| -> Result<BuiltProof<G>, ReconstructError> {
                        let mut ctxs = Vec::with_capacity(total_set_binders + 1);
                        ctxs.push(self.work_ctx.clone());
                        for _ in 0..total_set_binders {
                            let next = ctxs.last().unwrap().extend_binder(CoreType::Set);
                            ctxs.push(next);
                        }
                        let inner_ctx = ctxs.last().unwrap();
                        let mut pf = materialize_fact(cand.src, inner_ctx, &mut trial_rec)?;
                        for slot in 0..m {
                            let b_sc = inner_ctx
                                .scoped_term(&CanonicalTerm::Bound(total_set_binders - 1 - slot))
                                .map_err(|_| ReconstructError::CoreCheck)?;
                            pf = trial_rec.prove_forall_elim(pf, b_sc)?;
                        }
                        for arg_t in &app_args {
                            let a_sc = inner_ctx
                                .scoped_term(arg_t)
                                .map_err(|_| ReconstructError::CoreCheck)?;
                            let a_refl = trial_rec.prove_refl(&a_sc)?;
                            pf = trial_rec.prove_cong_app(pf, a_refl)?;
                        }
                        if pf.statement().term() != &eq_norm {
                            let eq_sc = inner_ctx
                                .scoped_term(&eq_norm)
                                .map_err(|_| ReconstructError::CoreCheck)?;
                            pf = trial_rec.prove_convert_in(inner_ctx, pf, &eq_sc)?;
                        }
                        for idx in (0..total_set_binders).rev() {
                            pf = trial_rec.prove_forall_intro_in(&ctxs[idx], CoreType::Set, pf)?;
                        }
                        Ok(pf)
                    })();
                    if let Ok(ac_pf) = res {
                        *reconstructor = trial_rec;
                        let stmt = ac_pf.statement().clone();
                        self.known_hyps.insert(stmt.term().clone());
                        self.work_ctx = self.work_ctx.extend_hypothesis(stmt.clone());
                        self.wrappers.push(HoWrapper::CutLemma { stmt, pf: ac_pf });
                        ho_ac_added += 1;
                        self.progress = true;
                    }
                }
            }
        }
    }
}
