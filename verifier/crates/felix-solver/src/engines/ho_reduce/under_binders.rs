use super::*;

impl<G: Clone + Ord> Reduction<G> {
    pub(super) fn unfold_under_binders(
        &mut self,
        round: &Round<G>,
        budget: &mut BudgetTracker,
        reconstructor: &mut ProofReconstructor<'_, G>,
    ) {
        let mut scan_credit = 0;
        // Step 2c: Unfold `EqDef` occurrences appearing under `1..=3` `∀x:Set. ...` binders
        // inside local hypotheses or premises, including ternary induction,
        // closing the `Set` binders back with `ForallIntro`!
        if !round.defs.is_empty() && self.unfolds_this_round < MAX_UNFOLDS_PER_ROUND {
            let mut set_q_unfold_facts: Vec<(FactRef, usize, CanonicalTerm<G>)> = Vec::new();
            let peel_set_binders = |mut t: &CanonicalTerm<G>| -> Option<(usize, CanonicalTerm<G>)> {
                let mut k = 0usize;
                while let CanonicalTerm::Forall(CoreType::Set, body) = t {
                    if k >= 3 {
                        break;
                    }
                    k += 1;
                    t = body.as_ref();
                }
                (k > 0).then(|| (k, t.clone()))
            };
            for (ix, h) in self.work_ctx.hypotheses().iter().enumerate() {
                if let Some((k, body)) = peel_set_binders(h.term()) {
                    set_q_unfold_facts.push((hyp_ref(&self.work_ctx, ix), k, body));
                }
            }
            for (ix, emb) in round.embedded_premises.iter().enumerate() {
                if round.is_connected(FactRef::Premise(ix)) {
                    if let Some((k, body)) = peel_set_binders(emb) {
                        set_q_unfold_facts.push((FactRef::Premise(ix), k, body));
                    }
                }
            }
            let def_under_binders_ok = |d: &EqDef<G>| {
                !d.is_guarded()
                    && (d.rhs_has_ho_quantifier
                        || (d.binder_types.is_empty() && d.lam_arity >= 1)
                        || d.binder_types.iter().any(|t| *t != CoreType::Set))
            };
            if !set_q_unfold_facts.is_empty() && round.defs.iter().any(def_under_binders_ok) {
                let roots = set_q_unfold_facts
                    .iter()
                    .enumerate()
                    .map(|(i, (_, _, term))| (i, term));
                let Some(index) =
                    occurrences::Index::build(roots, occurrences::Scope::Definitions, |n| {
                        budget.prepay(n, &mut scan_credit).then_some(())
                    })
                else {
                    return;
                };
                let depths: BTreeSet<_> = set_q_unfold_facts.iter().map(|t| t.1).collect();
                let mut ext_ctxs: Vec<ProofContext<G>> = Vec::with_capacity(4);
                ext_ctxs.push(self.work_ctx.clone());
                for _ in 0..3 {
                    let next = ext_ctxs.last().unwrap().extend_binder(CoreType::Set);
                    ext_ctxs.push(next);
                }
                let mut bound_unfold_pfs: Vec<BuiltProof<G>> = Vec::new();
                for def in &round.defs {
                    if self.unfolds_this_round >= MAX_UNFOLDS_PER_ROUND {
                        break;
                    }
                    if !def_under_binders_ok(def) {
                        continue;
                    }

                    let extra = def.def_arg_order.len() + def.lam_arity;
                    let mut by_source = BTreeMap::<usize, BTreeSet<CanonicalTerm<G>>>::new();
                    let mut extended = BTreeMap::new();
                    for &k in &depths {
                        let def_ext = EqDef {
                            head: felix_core::shift_canonical(k, 0, &def.head),
                            ..def.clone()
                        };
                        for hit in index.hits(&def_ext.head, 0, extra) {
                            if !budget.prepay(1, &mut scan_credit) {
                                return;
                            }
                            let (fact, depth, _) = &set_q_unfold_facts[hit.source];
                            if *fact == def.source || *depth != k {
                                continue;
                            }
                            if !budget.prepay(extra, &mut scan_credit) {
                                return;
                            }
                            if let Some(occ) = hit.application(&def_ext) {
                                by_source.entry(hit.source).or_default().insert(occ);
                            }
                        }
                        extended.insert(k, def_ext);
                    }
                    // Preserve source order and the original term tie-break.
                    for (i, occs_ext) in by_source {
                        let (f_ref, k, body) = &set_q_unfold_facts[i];
                        let k = *k;
                        let ext_ctx = &ext_ctxs[k];
                        let def_ext = &extended[&k];
                        for occ_ext in occs_ext {
                            // Only unfold occurrences that genuinely depend on at least one of the `k` binders
                            // (ground ones were already handled at depth 0).
                            if unshift_canonical(&occ_ext, k, 0).is_some() {
                                continue;
                            }
                            if self.unfolds_this_round >= MAX_UNFOLDS_PER_ROUND {
                                break;
                            }
                            // These two immutable facts and this exact occurrence
                            // cannot introduce another instance in a later round.
                            let key = (
                                def.source,
                                *f_ref,
                                self.work_ctx.types().len(),
                                occ_ext.clone(),
                            );
                            if self.bound_rewrites.contains(&key) {
                                continue;
                            }
                            if !budget.consume_work(2) {
                                break;
                            }
                            let mut rw_rec = reconstructor.clone();
                            let res = (|| -> Result<BuiltProof<G>, ReconstructError> {
                                let (eq_pf, rhs_norm) = prove_unfold_eq(
                                    ext_ctx,
                                    def_ext,
                                    &occ_ext,
                                    &mut rw_rec,
                                    budget,
                                )?;
                                if rhs_norm == occ_ext {
                                    return Err(ReconstructError::CoreCheck);
                                }
                                let (rw_body, changed) =
                                    replace_subterm(body, &occ_ext, &rhs_norm, 0);
                                if !changed || term_size_bounded(&rw_body, 512) > 512 {
                                    return Err(ReconstructError::CoreCheck);
                                }
                                let rw_body_norm = beta_norm(&rw_body, budget);
                                let mut full_stmt = rw_body_norm.clone();
                                for _ in 0..k {
                                    full_stmt =
                                        CanonicalTerm::Forall(CoreType::Set, Arc::new(full_stmt));
                                }
                                if self.known_hyps.contains(&full_stmt)
                                    || bound_unfold_pfs
                                        .iter()
                                        .any(|p| p.statement().term() == &full_stmt)
                                {
                                    return Err(ReconstructError::CoreCheck);
                                }
                                let pred_body = build_leibniz_pred(body, &occ_ext)
                                    .ok_or(ReconstructError::CoreCheck)?;
                                let mut fx_pf = materialize_fact(*f_ref, ext_ctx, &mut rw_rec)?;
                                for slot in 0..k {
                                    let x_sc = ext_ctx
                                        .scoped_term(&CanonicalTerm::Bound(k - 1 - slot))
                                        .map_err(|_| ReconstructError::CoreCheck)?;
                                    fx_pf = rw_rec.prove_forall_elim(fx_pf, x_sc)?;
                                }
                                let mut sub_pf = rw_rec.prove_subst_eq_in(
                                    ext_ctx, fx_pf, eq_pf, &pred_body, &rw_body,
                                )?;
                                if rw_body_norm != rw_body {
                                    let norm_sc = ext_ctx
                                        .scoped_term(&rw_body_norm)
                                        .map_err(|_| ReconstructError::CoreCheck)?;
                                    sub_pf = rw_rec.prove_convert_in(ext_ctx, sub_pf, &norm_sc)?;
                                }
                                for outer_idx in (0..k).rev() {
                                    sub_pf = rw_rec.prove_forall_intro_in(
                                        &ext_ctxs[outer_idx],
                                        CoreType::Set,
                                        sub_pf,
                                    )?;
                                }
                                Ok(sub_pf)
                            })();
                            if let Ok(all_pf) = res {
                                self.bound_rewrites.insert(key);
                                *reconstructor = rw_rec;
                                bound_unfold_pfs.push(all_pf);
                                self.unfolds_this_round += 1;
                            }
                        }
                    }
                }
                for (added_idx, pf_to_bind) in bound_unfold_pfs.into_iter().enumerate() {
                    let weakened = if added_idx == 0 {
                        pf_to_bind
                    } else {
                        pf_to_bind.weaken_hypotheses(added_idx)
                    };
                    let stmt = weakened.statement().clone();
                    self.known_hyps.insert(stmt.term().clone());
                    self.work_ctx = self.work_ctx.extend_hypothesis(stmt.clone());
                    self.wrappers
                        .push(HoWrapper::CutLemma { stmt, pf: weakened });
                    self.progress = true;
                }
            }
        }
    }

    /// Step 2c+: Unfold `EqDef` applications occurring inside closed `1..=3`-nested `Lam`
    /// subterms of `work_goal` (and short local hypotheses) using `occurrences::Index` +
    /// nested `prove_cong_lam`, plus budgeted `PropExt + CongLam` bi-implication expansion
    /// `λx_1..x_k. (a <=> b) = λx_1..x_k. ((a => b) & (b => a))` when a connected formula
    /// carries a conjunction under a lambda (e.g. Metamath `csbnegg`, `ralbiim`, `copab`).
    pub(super) fn unfold_inside_lambdas(
        &mut self,
        round: &Round<G>,
        budget: &mut BudgetTracker,
        reconstructor: &mut ProofReconstructor<'_, G>,
    ) {
        if self.unfolds_this_round >= MAX_UNFOLDS_PER_ROUND || reconstructor.rejection().is_some() {
            return;
        }
        let mut scan_credit = 0usize;

        // Collect distinct closed `Lam` subterms from `work_goal` and short local hypotheses,
        // tracking `in_hyp` accurately even when a lambda occurs in both goal and hypothesis.
        struct LamEntry<G> {
            lam: CanonicalTerm<G>,
            dom_tys: Vec<CoreType>,
            body: CanonicalTerm<G>,
            in_hyp: bool,
        }
        let mut lam_entries: Vec<LamEntry<G>> = Vec::new();
        let mut lam_index: BTreeMap<CanonicalTerm<G>, usize> = BTreeMap::new();
        let peel_lams = |mut t: &CanonicalTerm<G>| -> (Vec<CoreType>, CanonicalTerm<G>) {
            let mut doms = Vec::new();
            while let CanonicalTerm::Lam(ty, b) = t {
                if doms.len() >= 3 {
                    break;
                }
                doms.push(ty.clone());
                t = b.as_ref();
            }
            (doms, t.clone())
        };
        let max_lam_size = if budget.is_tier2() { 192 } else { 96 };
        let mut collect_lams = |root: &CanonicalTerm<G>, from_hyp: bool| -> bool {
            crate::dag::scoped(root, 0, |node, d| {
                if !budget.prepay(1, &mut scan_credit) {
                    return None;
                }
                if matches!(node, CanonicalTerm::Lam(_, _))
                    && term_size_bounded(node, max_lam_size) <= max_lam_size
                {
                    if let Some(closed) = unshift_canonical(node, d, 0) {
                        if let Some(&idx) = lam_index.get(&closed) {
                            if from_hyp {
                                lam_entries[idx].in_hyp = true;
                            }
                        } else if lam_entries.len() < 16 {
                            let (dom_tys, body) = peel_lams(&closed);
                            let idx = lam_entries.len();
                            lam_index.insert(closed.clone(), idx);
                            lam_entries.push(LamEntry {
                                lam: closed,
                                dom_tys,
                                body,
                                in_hyp: from_hyp,
                            });
                        }
                    }
                }
                Some(())
            })
            .is_some()
        };
        let goal_snap = self.work_goal.term().clone();
        if !collect_lams(&goal_snap, false) {
            return;
        }
        let hyp_snaps: Vec<(FactRef, CanonicalTerm<G>)> = self
            .work_ctx
            .hypotheses()
            .iter()
            .enumerate()
            .filter(|(_, h)| term_size_bounded(h.term(), 256) <= 256)
            .take(16)
            .map(|(i, h)| (hyp_ref(&self.work_ctx, i), h.term().clone()))
            .collect();
        for (_, ht) in &hyp_snaps {
            if !collect_lams(ht, true) {
                return;
            }
        }
        if lam_entries.is_empty() {
            return;
        }

        // Build `body_index` ONCE over all peeled lambda bodies first (O(|bodies|)), then extract
        // orientable FO equational defs (e.g. `∀x y. sub(x,y) = add(x, neg(y))`) with honest
        // budget billing and run cross-set acyclicity filtering (`round.defs ∪ fo_defs`) ONLY when
        // at least one FO definition head actually occurs inside `body_index`!
        let roots = lam_entries
            .iter()
            .enumerate()
            .map(|(i, e)| (i, &e.body));
        let Some(body_index) =
            occurrences::Index::build(roots, occurrences::Scope::Definitions, |n| {
                budget.prepay(n, &mut scan_credit).then_some(())
            })
        else {
            return;
        };

        let round_heads: BTreeSet<&CanonicalTerm<G>> = round.defs.iter().map(|d| &d.head).collect();
        let mut fo_defs: Vec<EqDef<G>> = Vec::new();
        let mut any_fo_hit = false;
        let mut maybe_push_fo = |src: FactRef, term: &CanonicalTerm<G>| {
            if let Some(d) = definitions::try_extract_fo_eq_def(src, term) {
                if !round_heads.contains(&d.head) {
                    if !any_fo_hit && !body_index.hits(&d.head, 0, d.def_arg_order.len()).is_empty()
                    {
                        any_fo_hit = true;
                    }
                    fo_defs.push(d);
                }
            }
        };
        for (ix, h) in self.work_ctx.hypotheses().iter().enumerate() {
            if !budget.prepay(1, &mut scan_credit) {
                return;
            }
            maybe_push_fo(hyp_ref(&self.work_ctx, ix), h.term());
        }
        for (ix, emb) in round.embedded_premises.iter().enumerate() {
            let src = FactRef::Premise(ix);
            if round.is_connected(src) {
                if !budget.prepay(1, &mut scan_credit) {
                    return;
                }
                maybe_push_fo(src, emb);
            }
        }
        if any_fo_hit {
            definitions::filter_acyclic_defs_with_base(
                &self.work_ctx,
                |ix| round.embedded_premises.get(ix),
                &round.prem_levels,
                &round.defs,
                &mut fo_defs,
                budget,
            );
            fo_defs.sort_by_key(|d| fact_sine_level(d.source, &round.prem_levels));
        } else {
            fo_defs.clear();
        }

        let mut def_hit_by_lam: Vec<Option<(bool, usize, CanonicalTerm<G>)>> =
            vec![None; lam_entries.len()];
        if !round.defs.is_empty() || !fo_defs.is_empty() {
            let depths: BTreeSet<usize> = lam_entries.iter().map(|e| e.dom_tys.len()).collect();
            for (is_fo, defs_slice) in [(false, round.defs.as_slice()), (true, fo_defs.as_slice())]
            {
                for (def_ix, def) in defs_slice.iter().enumerate() {
                    if def.is_guarded() {
                        continue;
                    }
                    if def_hit_by_lam.iter().all(Option::is_some) {
                        break;
                    }
                    let extra = def.def_arg_order.len() + def.lam_arity;
                    for &k in &depths {
                        let def_ext = EqDef {
                            head: felix_core::shift_canonical(k, 0, &def.head),
                            ..def.clone()
                        };
                        for hit in body_index.hits(&def_ext.head, 0, extra) {
                            if !budget.prepay(extra.saturating_add(1), &mut scan_credit) {
                                return;
                            }
                            let entry = &lam_entries[hit.source];
                            if entry.dom_tys.len() != k
                                || def_hit_by_lam[hit.source].is_some()
                                || self.unfolded_terms.contains(&entry.lam)
                            {
                                continue;
                            }
                            if let Some(occ) = hit.application(&def_ext) {
                                if unshift_canonical(&occ, k, 0).is_none() {
                                    def_hit_by_lam[hit.source] = Some((is_fo, def_ix, occ));
                                }
                            }
                        }
                    }
                }
            }
        }

        // Only scan for `Lam(_, And(..))` when at least one lambda has an `Eq(Prop, a, b)` body,
        // and bill every visited node honestly via `budget.prepay`.
        let has_prop_eq_lam = lam_entries.iter().enumerate().any(|(i, e)| {
            def_hit_by_lam[i].is_none()
                && !self.unfolded_terms.contains(&e.lam)
                && matches!(&e.body, CanonicalTerm::Eq(CoreType::Prop, a, b) if a != b && term_size_bounded(&e.body, 128) <= 128)
        });
        let has_lam_and = if has_prop_eq_lam {
            let mut visited: std::collections::HashSet<*const CanonicalTerm<G>> =
                std::collections::HashSet::new();
            let mut scan_lam_and = |root: &CanonicalTerm<G>| -> Option<bool> {
                let mut stack = vec![root];
                while let Some(node) = stack.pop() {
                    if !visited.insert(std::ptr::from_ref(node)) {
                        continue;
                    }
                    if !budget.prepay(1, &mut scan_credit) {
                        return None;
                    }
                    if let CanonicalTerm::Lam(_, b) = node {
                        if matches!(b.as_ref(), CanonicalTerm::And(_, _)) {
                            return Some(true);
                        }
                    }
                    match node {
                        CanonicalTerm::App(a, b)
                        | CanonicalTerm::And(a, b)
                        | CanonicalTerm::Or(a, b)
                        | CanonicalTerm::Imp(a, b)
                        | CanonicalTerm::Eq(_, a, b) => {
                            stack.push(a);
                            stack.push(b);
                        }
                        CanonicalTerm::Not(a)
                        | CanonicalTerm::Lam(_, a)
                        | CanonicalTerm::Forall(_, a)
                        | CanonicalTerm::Exists(_, a) => stack.push(a),
                        _ => {}
                    }
                }
                Some(false)
            };
            let mut found = false;
            match scan_lam_and(&goal_snap) {
                Some(true) => found = true,
                Some(false) => {
                    let mut budget_ok = true;
                    for h in self.work_ctx.hypotheses() {
                        match scan_lam_and(h.term()) {
                            Some(true) => {
                                found = true;
                                break;
                            }
                            Some(false) => {}
                            None => {
                                budget_ok = false;
                                break;
                            }
                        }
                    }
                    if budget_ok && !found {
                        for (ix, p) in round.embedded_premises.iter().enumerate() {
                            if round.is_connected(FactRef::Premise(ix)) {
                                match scan_lam_and(p) {
                                    Some(true) => {
                                        found = true;
                                        break;
                                    }
                                    Some(false) => {}
                                    None => break,
                                }
                            }
                        }
                    }
                }
                None => {}
            }
            found
        } else {
            false
        };

        for (lam_ix, entry) in lam_entries.into_iter().enumerate() {
            if self.unfolds_this_round >= MAX_UNFOLDS_PER_ROUND
                || reconstructor.rejection().is_some()
            {
                break;
            }
            let LamEntry {
                lam,
                dom_tys,
                body,
                in_hyp,
            } = entry;
            if self.unfolded_terms.contains(&lam) {
                continue;
            }
            let k = dom_tys.len();
            let mut ext_ctx = self.work_ctx.clone();
            for ty in &dom_tys {
                ext_ctx = ext_ctx.extend_binder(ty.clone());
            }
            let mut derived_lam_eq: Option<(BuiltProof<G>, CanonicalTerm<G>)> = None;

            // 1. Unfold the indexed HO or FO `EqDef` occurrence inside `body` and lift via `k` `prove_cong_lam`s.
            if let Some((is_fo, def_ix, occ)) = def_hit_by_lam[lam_ix].take() {
                if !budget.consume_work(2) {
                    return;
                }
                let def = if is_fo {
                    &fo_defs[def_ix]
                } else {
                    &round.defs[def_ix]
                };
                let def_ext = EqDef {
                    head: felix_core::shift_canonical(k, 0, &def.head),
                    ..def.clone()
                };
                let mut rw_rec = reconstructor.clone();
                let res = (|| -> Result<(BuiltProof<G>, CanonicalTerm<G>), ReconstructError> {
                    let (eq_pf, rhs_norm) =
                        prove_unfold_eq(&ext_ctx, &def_ext, &occ, &mut rw_rec, budget)?;
                    if rhs_norm == occ {
                        return Err(ReconstructError::CoreCheck);
                    }
                    let (body_rw, changed) = replace_subterm(&body, &occ, &rhs_norm, 0);
                    if !changed || term_size_bounded(&body_rw, 512) > 512 {
                        return Err(ReconstructError::CoreCheck);
                    }
                    let body_norm = beta_norm_checked(&body_rw, budget)
                        .ok_or(ReconstructError::CoreCheck)?;
                    if body_norm == body {
                        return Err(ReconstructError::CoreCheck);
                    }
                    let body_sc = ext_ctx
                        .scoped_term(&body)
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    let body_ty = body_sc.core_type().clone();
                    let mut body_eq = if occ == body {
                        eq_pf
                    } else {
                        let pred_inner = build_leibniz_pred(&body, &occ)
                            .ok_or(ReconstructError::CoreCheck)?;
                        let pred_eq = CanonicalTerm::Eq(
                            body_ty.clone(),
                            Arc::new(felix_core::shift_canonical(1, 0, &body)),
                            Arc::new(pred_inner),
                        );
                        let target_eq = CanonicalTerm::Eq(
                            body_ty.clone(),
                            Arc::new(body.clone()),
                            Arc::new(body_rw.clone()),
                        );
                        let refl_body = rw_rec.prove_refl(&body_sc)?;
                        rw_rec.prove_subst_eq_in(
                            &ext_ctx,
                            refl_body,
                            eq_pf,
                            &pred_eq,
                            &target_eq,
                        )?
                    };
                    if body_norm != body_rw {
                        let target_norm = CanonicalTerm::Eq(
                            body_ty,
                            Arc::new(body.clone()),
                            Arc::new(body_norm.clone()),
                        );
                        let target_sc = ext_ctx
                            .scoped_term(&target_norm)
                            .map_err(|_| ReconstructError::CoreCheck)?;
                        body_eq = rw_rec.prove_convert_in(&ext_ctx, body_eq, &target_sc)?;
                    }
                    let mut lam_eq = body_eq;
                    let mut new_lam = body_norm;
                    for ty in dom_tys.iter().rev() {
                        lam_eq = rw_rec.prove_cong_lam(ty.clone(), lam_eq)?;
                        new_lam = CanonicalTerm::Lam(ty.clone(), Arc::new(new_lam));
                    }
                    Ok((lam_eq, new_lam))
                })();
                if rw_rec.rejection().is_some() {
                    return;
                }
                if let Ok((lam_eq, new_lam)) = res {
                    *reconstructor = rw_rec;
                    derived_lam_eq = Some((lam_eq, new_lam));
                }
            }

            // 2. Try `PropExt` + nested `CongLam` bi-implication expansion:
            //    `λx_1..x_k. (a =_Prop b)  =  λx_1..x_k. ((a => b) & (b => a))`
            if derived_lam_eq.is_none() && has_lam_and {
                if let CanonicalTerm::Eq(CoreType::Prop, a, b) = &body {
                    if a != b && term_size_bounded(&body, 128) <= 128 && budget.consume_work(2) {
                        let mut rw_rec = reconstructor.clone();
                        let res =
                            (|| -> Result<(BuiltProof<G>, CanonicalTerm<G>), ReconstructError> {
                                let lhs_t = body.clone();
                                let ab_t = CanonicalTerm::Imp(a.clone(), b.clone());
                                let ba_t = CanonicalTerm::Imp(b.clone(), a.clone());
                                let rhs_t = CanonicalTerm::And(
                                    Arc::new(ab_t.clone()),
                                    Arc::new(ba_t.clone()),
                                );
                                let lhs_sc = ext_ctx
                                    .scoped_term(&lhs_t)
                                    .map_err(|_| ReconstructError::CoreCheck)?;
                                let rhs_sc = ext_ctx
                                    .scoped_term(&rhs_t)
                                    .map_err(|_| ReconstructError::CoreCheck)?;
                                let a_sc = ext_ctx
                                    .scoped_term(a)
                                    .map_err(|_| ReconstructError::CoreCheck)?;
                                let b_sc = ext_ctx
                                    .scoped_term(b)
                                    .map_err(|_| ReconstructError::CoreCheck)?;

                                // Forward: `(a = b) => ((a => b) & (b => a))`
                                let ctx_l = ext_ctx.extend_hypothesis(lhs_sc.clone());
                                let ctx_la = ctx_l.extend_hypothesis(a_sc.clone());
                                let h_eq_la = rw_rec.use_hypothesis_in(&ctx_la, 1)?;
                                let h_a = rw_rec.use_hypothesis_in(&ctx_la, 0)?;
                                let b_pf = rw_rec.prove_eq_mp(h_eq_la, h_a)?;
                                let ab_pf = rw_rec.prove_imp_intro(a_sc.clone(), b_pf)?;

                                let ctx_lb = ctx_l.extend_hypothesis(b_sc.clone());
                                let h_eq_lb = rw_rec.use_hypothesis_in(&ctx_lb, 1)?;
                                let h_eq_sym = rw_rec.prove_symm_in(&ctx_lb, h_eq_lb)?;
                                let h_b = rw_rec.use_hypothesis_in(&ctx_lb, 0)?;
                                let a_pf = rw_rec.prove_eq_mp(h_eq_sym, h_b)?;
                                let ba_pf = rw_rec.prove_imp_intro(b_sc.clone(), a_pf)?;

                                let and_pf = rw_rec.prove_and_intro(ab_pf, ba_pf)?;
                                let fwd_pf = rw_rec.prove_imp_intro(lhs_sc.clone(), and_pf)?;

                                // Backward: `((a => b) & (b => a)) => (a = b)`
                                let ctx_r = ext_ctx.extend_hypothesis(rhs_sc.clone());
                                let h_and = rw_rec.use_hypothesis_in(&ctx_r, 0)?;
                                let left_imp = rw_rec.prove_and_left(h_and.clone())?;
                                let right_imp = rw_rec.prove_and_right(h_and)?;
                                let eq_from_iff = rw_rec.prove_prop_eq_from_iff_in(
                                    &ctx_r,
                                    a_sc,
                                    b_sc,
                                    left_imp,
                                    right_imp,
                                )?;
                                let bwd_pf = rw_rec.prove_imp_intro(rhs_sc.clone(), eq_from_iff)?;

                                let body_eq = rw_rec.prove_prop_eq_from_iff_in(
                                    &ext_ctx, lhs_sc, rhs_sc, fwd_pf, bwd_pf,
                                )?;
                                let mut lam_eq = body_eq;
                                let mut new_lam = rhs_t;
                                for ty in dom_tys.iter().rev() {
                                    lam_eq = rw_rec.prove_cong_lam(ty.clone(), lam_eq)?;
                                    new_lam = CanonicalTerm::Lam(ty.clone(), Arc::new(new_lam));
                                }
                                Ok((lam_eq, new_lam))
                            })();
                        if rw_rec.rejection().is_some() {
                            return;
                        }
                        if let Ok((lam_eq, new_lam)) = res {
                            *reconstructor = rw_rec;
                            derived_lam_eq = Some((lam_eq, new_lam));
                        }
                    }
                }
            }

            let Some((lam_eq, new_lam)) = derived_lam_eq else {
                continue;
            };
            self.unfolded_terms.insert(lam.clone());
            self.unfolds_this_round += 1;

            // Apply `lam_eq` to `work_goal` if `lam` appears in it, provided the equality
            // stays compact enough to retain as a bridge hypothesis when needed.
            let eq_t = lam_eq.statement().term().clone();
            let orig_goal = self.work_goal.term().clone();
            let (rw_goal, goal_changed) = replace_subterm(&orig_goal, &lam, &new_lam, 0);
            if goal_changed
                && term_size_bounded(&eq_t, 384) <= 384
                && term_size_bounded(&rw_goal, 1536) <= 1536
            {
                if let (Some(pred_body), Ok(rw_goal_sc)) = (
                    build_leibniz_pred(&orig_goal, &lam),
                    self.work_ctx.scoped_term(&rw_goal),
                ) {
                    let mut sym_rec = reconstructor.clone();
                    let sym_res = sym_rec.prove_symm_in(&self.work_ctx, lam_eq.clone());
                    if sym_rec.rejection().is_some() {
                        return;
                    }
                    if let Ok(eq_symm_pf) = sym_res {
                        *reconstructor = sym_rec;
                        self.wrappers.push(HoWrapper::RewriteGoal {
                            outer_ctx: self.work_ctx.clone(),
                            orig_goal,
                            eq_symm_pf,
                            pred_body,
                        });
                        self.work_goal = rw_goal_sc;
                        self.goal_unfolded = true;
                        self.progress = true;
                    }
                }
            }

            // Also bind `lam_eq` (and rewrite matching short local hypotheses) whenever the lambda
            // appears in a hypothesis or `work_ctx` has ample room.
            if (in_hyp || goal_changed || self.work_ctx.hypotheses().len() < 48)
                && self.work_ctx.hypotheses().len() < 72
            {
                let mut to_bind: Vec<BuiltProof<G>> = Vec::new();
                if !self.known_hyps.contains(&eq_t) && term_size_bounded(&eq_t, 384) <= 384 {
                    to_bind.push(lam_eq.clone());
                }
                for (f_ref, f_t) in &hyp_snaps {
                    if to_bind.len() >= 4 || self.rewritten_facts.contains(&(*f_ref, lam.clone())) {
                        continue;
                    }
                    let (rw_h, h_changed) = replace_subterm(f_t, &lam, &new_lam, 0);
                    if !h_changed || term_size_bounded(&rw_h, 384) > 384 {
                        continue;
                    }
                    self.rewritten_facts.insert((*f_ref, lam.clone()));
                    if self.known_hyps.contains(&rw_h)
                        || to_bind.iter().any(|p| p.statement().term() == &rw_h)
                    {
                        continue;
                    }
                    if let Some(pred_body) = build_leibniz_pred(f_t, &lam) {
                        let mut rw_rec = reconstructor.clone();
                        let res = (|| -> Result<BuiltProof<G>, ReconstructError> {
                            let h_pf = materialize_fact(*f_ref, &self.work_ctx, &mut rw_rec)?;
                            rw_rec.prove_subst_eq_in(
                                &self.work_ctx,
                                h_pf,
                                lam_eq.clone(),
                                &pred_body,
                                &rw_h,
                            )
                        })();
                        if rw_rec.rejection().is_some() {
                            return;
                        }
                        if let Ok(new_h_pf) = res {
                            *reconstructor = rw_rec;
                            to_bind.push(new_h_pf);
                        }
                    }
                }
                for (added_idx, pf_to_bind) in to_bind.into_iter().enumerate() {
                    let weakened = if added_idx == 0 {
                        pf_to_bind
                    } else {
                        pf_to_bind.weaken_hypotheses(added_idx)
                    };
                    let stmt = weakened.statement().clone();
                    self.known_hyps.insert(stmt.term().clone());
                    self.work_ctx = self.work_ctx.extend_hypothesis(stmt.clone());
                    self.wrappers
                        .push(HoWrapper::CutLemma { stmt, pf: weakened });
                    self.progress = true;
                }
            }
        }
    }
}
