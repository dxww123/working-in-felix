use super::*;

impl<G: Clone + Ord> Reduction<G> {
    pub(super) fn prepare(
        &mut self,
        problem: &SolverProblem<'_, G>,
        tautology_premises: &mut Option<Vec<bool>>,
        budget: &mut BudgetTracker,
        reconstructor: &mut ProofReconstructor<'_, G>,
    ) -> Result<Round<G>, IncompleteReason> {
        // --- Compute embedded premises + HO-side SInE BEFORE premise βη-normalization ---
        // Prevents disconnected distractor λ-definitions (`df_0..df_99 = λx. n_hub @ x`) from
        // η-reducing into `work_ctx` hypotheses and polluting `active_syms` / budgets!
        // Imported solver facts are closed. Changing ambient binders
        // cannot shift any occurrence in a closed term.
        let embedded_premises: Vec<_> = problem
            .premises
            .iter()
            .map(|p| p.fact.term().clone())
            .collect();

        // Filter closed universally quantified Propositional + EUF tautology premises ONCE per
        // `ho_reduce::run` (cached on `Search` across recursive `descend` calls!) so `ho_reduce`
        // never instantiates Metamath Hilbert rules or triggers spurious `$o` splits.
        if tautology_premises.is_none() {
            let mut flags = vec![false; embedded_premises.len()];
            let mut taut_credit = 0usize;
            let mut taut_work_cap = (budget.remaining_work() / 16).min(1024);
            if budget.remaining_work() >= 512 && taut_work_cap >= 16 {
                for (ix, emb) in embedded_premises.iter().enumerate() {
                    let before = budget.remaining_work();
                    let (is_taut, cost) =
                        crate::engines::superposition::is_qf_euf_tautology_with_work(emb);
                    if !budget.prepay(cost, &mut taut_credit) {
                        break;
                    }
                    taut_work_cap =
                        taut_work_cap.saturating_sub(before - budget.remaining_work());
                    if is_taut {
                        flags[ix] = true;
                    }
                    if taut_work_cap == 0 || budget.remaining_work() == 0 {
                        break;
                    }
                }
            }
            *tautology_premises = Some(flags);
        }
        let taut_flags = tautology_premises.as_deref().unwrap_or(&[]);
        let taut_count = taut_flags.iter().filter(|&&f| f).count();

        let mut defs: Vec<EqDef<G>> = Vec::new();
        let mut def_credit = 0usize;
        for (ix, h) in self.work_ctx.hypotheses().iter().enumerate() {
            if !budget.prepay(1, &mut def_credit) {
                return Err(IncompleteReason::BudgetExhausted);
            }
            if let Some(d) = try_extract_eq_def(
                &self.work_ctx,
                hyp_ref(&self.work_ctx, ix),
                h.term(),
                budget,
                &mut def_credit,
            ) {
                defs.push(d);
            }
        }
        for (ix, embedded) in embedded_premises.iter().enumerate() {
            if taut_flags.get(ix).copied().unwrap_or(false) {
                continue;
            }
            if !budget.prepay(1, &mut def_credit) {
                return Err(IncompleteReason::BudgetExhausted);
            }
            if let Some(d) = try_extract_eq_def(
                &self.work_ctx,
                FactRef::Premise(ix),
                embedded,
                budget,
                &mut def_credit,
            ) {
                defs.push(d);
            }
        }

        // Compute HO-side SInE relevance levels for active premises (skipping tautology premises
        // natively in `SymbolGraph` so they stay at level `255` without poisoning the fallback!).
        let (prem_levels, has_seed_syms) = compute_ho_sine_levels_with_seeds(
            &self.work_ctx,
            self.work_goal.term(),
            &embedded_premises,
            taut_flags,
            &defs,
            budget,
        )?;
        let active_prem_count = embedded_premises.len().saturating_sub(taut_count);
        let has_sine_filter = active_prem_count >= 32
            && (has_seed_syms
                || prem_levels
                    .iter()
                    .enumerate()
                    .any(|(ix, &l)| !taut_flags.get(ix).copied().unwrap_or(false) && l < 255));
        let is_connected =
            |src: FactRef| -> bool { !has_sine_filter || fact_sine_level(src, &prem_levels) < 255 };

        // βη-normalize local hypotheses and SInE-connected premises that contain a β/η-redex
        // (so premises, hypotheses, instances, and goals share the exact same βη-normal form
        // and lowering `SymId` in `superposition`!).
        let mut norm_candidates: Vec<(FactRef, CanonicalTerm<G>)> = self
            .work_ctx
            .hypotheses()
            .iter()
            .enumerate()
            .map(|(i, h)| (hyp_ref(&self.work_ctx, i), h.term().clone()))
            .collect();
        let mut shadowed_premises: BTreeSet<usize> = self.shadowed_premises.clone();
        for (ix, &is_taut) in taut_flags.iter().enumerate() {
            if is_taut {
                shadowed_premises.insert(ix);
                self.shadowed_premises.insert(ix);
            }
        }
        for (p_ix, emb) in embedded_premises.iter().enumerate() {
            if !shadowed_premises.contains(&p_ix) && is_connected(FactRef::Premise(p_ix)) {
                norm_candidates.push((FactRef::Premise(p_ix), emb.clone()));
            }
        }
        let mut added_norm_hyps = false;
        for (f_ref, f_term) in norm_candidates {
            if !has_beta_redex(&f_term) {
                continue;
            }
            let norm = beta_norm(&f_term, budget);
            if norm != f_term {
                if self.known_hyps.contains(&norm) {
                    if let FactRef::Premise(p_ix) = f_ref {
                        shadowed_premises.insert(p_ix);
                    }
                } else {
                    if !budget.consume_work(1) {
                        break;
                    }
                    let mut trial_rec = reconstructor.clone();
                    if let Ok(norm_sc) = self.work_ctx.scoped_term(&norm) {
                        if let Ok(f_pf) = materialize_fact(f_ref, &self.work_ctx, &mut trial_rec) {
                            if let Ok(conv_pf) =
                                trial_rec.prove_convert_in(&self.work_ctx, f_pf, &norm_sc)
                            {
                                *reconstructor = trial_rec;
                                let stmt = conv_pf.statement().clone();
                                self.work_ctx = self.work_ctx.extend_hypothesis(stmt.clone());
                                self.wrappers
                                    .push(HoWrapper::CutLemma { stmt, pf: conv_pf });
                                self.known_hyps.insert(norm);
                                added_norm_hyps = true;
                                self.progress = true;
                                if let FactRef::Premise(p_ix) = f_ref {
                                    shadowed_premises.insert(p_ix);
                                }
                            }
                        }
                    }
                }
            }
        }
        let is_connected = |src: FactRef| -> bool {
            if let FactRef::Premise(p_ix) = src {
                if shadowed_premises.contains(&p_ix) {
                    return false;
                }
            }
            !has_sine_filter || fact_sine_level(src, &prem_levels) < 255
        };
        let added_ho_der = self.eliminate_ho_eq_antecedents(
            &embedded_premises,
            &is_connected,
            budget,
            reconstructor,
        );
        let sine_connected =
            |src: FactRef| -> bool { !has_sine_filter || fact_sine_level(src, &prem_levels) < 255 };
        let added_set_der = self.eliminate_set_der(
            &embedded_premises,
            &mut shadowed_premises,
            &sine_connected,
            budget,
            reconstructor,
        );
        self.shadowed_premises
            .extend(shadowed_premises.iter().copied());
        let is_connected = |src: FactRef| -> bool {
            if let FactRef::Premise(p_ix) = src {
                if shadowed_premises.contains(&p_ix) {
                    return false;
                }
            }
            !has_sine_filter || fact_sine_level(src, &prem_levels) < 255
        };
        // Unpack conjunctive local hypotheses (e.g. derived from instantiating bundled HOL4
        // `CONJUNCTS` axioms like `∀f. G(f) => ∀P. (D1 & D2 & ... & D6)` in Round 1+) AND
        // SInE-connected conjunctive higher-order premises up to depth 8 so every conjunct
        // is immediately visible to `try_extract_eq_def`, `try_extract_ho_axiom`, and `interleaved_ho`!
        let mut added_unpacked_prems = false;
        let max_unpack_hyps = problem
            .ctx
            .hypotheses()
            .len()
            .saturating_add(48)
            .clamp(128, 192);
        if !budget.limit_expansion()
            && self.work_ctx.hypotheses().len() < max_unpack_hyps
            && reconstructor.rejection().is_none()
        {
            let mut unpacked_cnt = 0usize;
            let mut hyp_scan_credit = 0usize;
            let mut hyp_snap: Vec<(FactRef, CanonicalTerm<G>)> = Vec::new();
            for (ix, h) in self.work_ctx.hypotheses().iter().enumerate() {
                if !budget.prepay(1, &mut hyp_scan_credit) {
                    break;
                }
                let t = h.term();
                if extract_conj(t).is_some() && term_size_bounded(t, 1024) <= 1024 {
                    hyp_snap.push((hyp_ref(&self.work_ctx, ix), t.clone()));
                }
            }
            if hyp_snap.len() > 1 {
                let goal_g = {
                    let mut cur = self.work_goal.term();
                    for _ in 0..8 {
                        match cur {
                            CanonicalTerm::Forall(_, b)
                            | CanonicalTerm::Imp(_, b)
                            | CanonicalTerm::Not(b)
                            | CanonicalTerm::Exists(_, b) => cur = b.as_ref(),
                            _ => break,
                        }
                    }
                    let (head, args) = cur.application_spine();
                    match head {
                        CanonicalTerm::Global(g) => Some(g),
                        CanonicalTerm::Intrinsic(felix_core::CoreIntrinsicTag::Member)
                            if args.len() == 2 =>
                        {
                            match args[1].application_spine().0 {
                                CanonicalTerm::Global(g) => Some(g),
                                _ => match args[0].application_spine().0 {
                                    CanonicalTerm::Global(g) => Some(g),
                                    _ => None,
                                },
                            }
                        }
                        CanonicalTerm::Eq(_, l, r) => match l.application_spine().0 {
                            CanonicalTerm::Global(g) => Some(g),
                            _ => match r.application_spine().0 {
                                CanonicalTerm::Global(g) => Some(g),
                                _ => None,
                            },
                        },
                        _ => None,
                    }
                };
                if let Some(g) = goal_g {
                    hyp_snap.sort_by_key(|(_, t)| {
                        let mut visited = 0usize;
                        let mut found = false;
                        crate::dag::any([t], |n| {
                            if matches!(n, CanonicalTerm::Global(x) if x == g) {
                                found = true;
                                return true;
                            }
                            visited += 1;
                            visited >= 256
                        });
                        !found
                    });
                }
            }
            for (h_ref, root_t) in hyp_snap {
                if unpacked_cnt >= 24
                    || self.work_ctx.hypotheses().len() >= max_unpack_hyps
                    || reconstructor.rejection().is_some()
                {
                    break;
                }
                let mut has_new_leaf = false;
                let mut check_stack = vec![(&root_t, 0usize)];
                while let Some((node, d)) = check_stack.pop() {
                    if d < 8 {
                        if let Some((_, a, b)) = extract_conj(node) {
                            check_stack.push((b, d + 1));
                            check_stack.push((a, d + 1));
                            continue;
                        }
                    }
                    if !self.known_hyps.contains(node) {
                        has_new_leaf = true;
                        break;
                    }
                }
                if !has_new_leaf || !budget.consume_work(1) {
                    continue;
                }
                let mut trial_rec = reconstructor.clone();
                let Ok(root_pf) = materialize_fact(h_ref, &self.work_ctx, &mut trial_rec) else {
                    if trial_rec.rejection().is_some() {
                        break;
                    }
                    continue;
                };
                let mut pf_stack: Vec<(BuiltProof<G>, usize)> = vec![(root_pf, 0)];
                let mut leaves: Vec<BuiltProof<G>> = Vec::new();
                let mut split_failed = false;
                let mut hit_node_limit = false;
                while let Some((pf, d)) = pf_stack.pop() {
                    if d < 8 {
                        if let Some((is_classical, a_t, b_t)) = extract_conj(pf.statement().term())
                        {
                            if !budget.consume_work(1) {
                                split_failed = true;
                                break;
                            }
                            let a_t = a_t.clone();
                            let b_t = b_t.clone();
                            let split_res = if is_classical {
                                (|| -> Result<(BuiltProof<G>, BuiltProof<G>), ReconstructError> {
                                    let a_sc = self
                                        .work_ctx
                                        .scoped_term(&a_t)
                                        .map_err(|_| ReconstructError::CoreCheck)?;
                                    let b_sc = self
                                        .work_ctx
                                        .scoped_term(&b_t)
                                        .map_err(|_| ReconstructError::CoreCheck)?;
                                    let l = trial_rec.prove_classical_and_left_in(
                                        &self.work_ctx,
                                        a_sc,
                                        &b_t,
                                        pf.clone(),
                                    )?;
                                    let r = trial_rec.prove_classical_and_right_in(
                                        &self.work_ctx,
                                        &a_t,
                                        b_sc,
                                        pf.clone(),
                                    )?;
                                    Ok((l, r))
                                })()
                            } else {
                                trial_rec
                                    .prove_and_left(pf.clone())
                                    .and_then(|l| {
                                        trial_rec.prove_and_right(pf.clone()).map(|r| (l, r))
                                    })
                            };
                            match split_res {
                                Ok((l_pf, r_pf)) => {
                                    pf_stack.push((r_pf, d + 1));
                                    pf_stack.push((l_pf, d + 1));
                                    continue;
                                }
                                Err(err) => {
                                    split_failed = true;
                                    if matches!(err, ReconstructError::ProofNodeLimitExceeded) {
                                        hit_node_limit = true;
                                    }
                                    break;
                                }
                            }
                        }
                    }
                    leaves.push(pf);
                }
                if trial_rec.rejection().is_some() || hit_node_limit {
                    break;
                }
                if split_failed {
                    continue;
                }
                let new_leaves: Vec<BuiltProof<G>> = leaves
                    .into_iter()
                    .filter(|pf| !self.known_hyps.contains(pf.statement().term()))
                    .collect();
                if new_leaves.is_empty() {
                    continue;
                }
                *reconstructor = trial_rec;
                // Each `leaf_pf` references a local hypothesis in the pre-batch `work_ctx`;
                // weaken by `pushed_here` as earlier leaves extend `self.work_ctx`.
                let mut pushed_here = 0usize;
                for mut leaf_pf in new_leaves {
                    if unpacked_cnt >= 24 || self.work_ctx.hypotheses().len() >= max_unpack_hyps {
                        break;
                    }
                    let lt = leaf_pf.statement().term().clone();
                    if self.known_hyps.insert(lt) {
                        if pushed_here > 0 {
                            leaf_pf = leaf_pf.weaken_hypotheses(pushed_here);
                        }
                        let stmt = leaf_pf.statement().clone();
                        self.work_ctx = self.work_ctx.extend_hypothesis(stmt.clone());
                        self.wrappers.push(HoWrapper::CutLemma { stmt, pf: leaf_pf });
                        unpacked_cnt += 1;
                        pushed_here += 1;
                        added_unpacked_prems = true;
                        self.progress = true;
                    }
                }
            }
            let mut prem_scan_credit = 0usize;
            let mut prem_order: Vec<(u8, usize)> = Vec::new();
            for (ix, t) in embedded_premises.iter().enumerate() {
                if !is_connected(FactRef::Premise(ix)) {
                    continue;
                }
                if !budget.prepay(1, &mut prem_scan_credit) {
                    break;
                }
                if extract_conj(t).is_some()
                    && term_size_bounded(t, 512) <= 512
                    && term_has_ho_syntactic(t)
                {
                    prem_order.push((prem_levels.get(ix).copied().unwrap_or(0), ix));
                }
            }
            prem_order.sort_unstable();
            for (_, p_ix) in prem_order {
                if unpacked_cnt >= 24
                    || self.work_ctx.hypotheses().len() >= max_unpack_hyps
                    || reconstructor.rejection().is_some()
                {
                    break;
                }
                let root_t = &embedded_premises[p_ix];
                // Quick pre-check: collect leaf conjuncts (linear-spine depth <= 24, <= 32 leaves)
                // and skip if all already known.
                let mut has_new_leaf = false;
                let mut check_leaves = 0usize;
                let mut check_stack = vec![(root_t, 0usize)];
                while let Some((node, d)) = check_stack.pop() {
                    if d < 24 && check_leaves + check_stack.len() < 32 {
                        if let Some((_, a, b)) = extract_conj(node) {
                            check_stack.push((b, d + 1));
                            check_stack.push((a, d + 1));
                            continue;
                        }
                    }
                    check_leaves += 1;
                    if !self.known_hyps.contains(node) {
                        has_new_leaf = true;
                        break;
                    }
                }
                if !has_new_leaf {
                    continue;
                }
                if !budget.consume_work(1) {
                    break;
                }
                let mut trial_rec = reconstructor.clone();
                let Ok(root_pf) =
                    materialize_fact(FactRef::Premise(p_ix), &self.work_ctx, &mut trial_rec)
                else {
                    if trial_rec.rejection().is_some() {
                        break;
                    }
                    continue;
                };
                // Iteratively split `And` / classical conjunctions up to depth 24 (<= 32 leaves).
                let mut pf_stack: Vec<(BuiltProof<G>, usize)> = vec![(root_pf, 0)];
                let mut leaves: Vec<BuiltProof<G>> = Vec::new();
                let mut split_failed = false;
                let mut hit_node_limit = false;
                while let Some((pf, d)) = pf_stack.pop() {
                    if d < 24 && leaves.len() + pf_stack.len() < 32 {
                        if let Some((is_classical, a_t, b_t)) = extract_conj(pf.statement().term())
                        {
                            if !budget.consume_work(1) {
                                split_failed = true;
                                break;
                            }
                            let a_t = a_t.clone();
                            let b_t = b_t.clone();
                            let split_res = if is_classical {
                                (|| -> Result<(BuiltProof<G>, BuiltProof<G>), ReconstructError> {
                                    let a_sc = self
                                        .work_ctx
                                        .scoped_term(&a_t)
                                        .map_err(|_| ReconstructError::CoreCheck)?;
                                    let b_sc = self
                                        .work_ctx
                                        .scoped_term(&b_t)
                                        .map_err(|_| ReconstructError::CoreCheck)?;
                                    let l = trial_rec.prove_classical_and_left_in(
                                        &self.work_ctx,
                                        a_sc,
                                        &b_t,
                                        pf.clone(),
                                    )?;
                                    let r = trial_rec.prove_classical_and_right_in(
                                        &self.work_ctx,
                                        &a_t,
                                        b_sc,
                                        pf.clone(),
                                    )?;
                                    Ok((l, r))
                                })()
                            } else {
                                trial_rec
                                    .prove_and_left(pf.clone())
                                    .and_then(|l| {
                                        trial_rec.prove_and_right(pf.clone()).map(|r| (l, r))
                                    })
                            };
                            match split_res {
                                Ok((l_pf, r_pf)) => {
                                    pf_stack.push((r_pf, d + 1));
                                    pf_stack.push((l_pf, d + 1));
                                    continue;
                                }
                                Err(err) => {
                                    split_failed = true;
                                    if matches!(err, ReconstructError::ProofNodeLimitExceeded) {
                                        hit_node_limit = true;
                                    }
                                    break;
                                }
                            }
                        }
                    }
                    leaves.push(pf);
                }
                if trial_rec.rejection().is_some() || hit_node_limit {
                    break;
                }
                if split_failed {
                    continue;
                }
                // Filter strictly to new leaves before committing `trial_rec` once.
                // Note: every `leaf_pf` is derived purely from closed `FactRef::Premise(p_ix)`
                // (no `Hyp` rule nodes), so extending `self.work_ctx` with earlier leaves does
                // not require `weaken_hypotheses` on subsequent leaves in this batch.
                let new_leaves: Vec<BuiltProof<G>> = leaves
                    .into_iter()
                    .filter(|pf| !self.known_hyps.contains(pf.statement().term()))
                    .collect();
                if new_leaves.is_empty() {
                    continue;
                }
                *reconstructor = trial_rec;
                for leaf_pf in new_leaves {
                    if unpacked_cnt >= 24 || self.work_ctx.hypotheses().len() >= max_unpack_hyps {
                        break;
                    }
                    let lt = leaf_pf.statement().term().clone();
                    if self.known_hyps.insert(lt) {
                        let stmt = leaf_pf.statement().clone();
                        self.work_ctx = self.work_ctx.extend_hypothesis(stmt.clone());
                        self.wrappers.push(HoWrapper::CutLemma { stmt, pf: leaf_pf });
                        unpacked_cnt += 1;
                        added_unpacked_prems = true;
                        self.progress = true;
                    }
                }
            }

            // Goal-relevant deep conjunction unpacking for giant bundled axioms (`> 512` nodes,
            // e.g. `SWX163^1` 250-conjunct `alg444_1` or HOL4 `THEOREM_CONJUNCTS`): walk all
            // top-level conjunct leaves (up to 512, no depth limit), select only the top 16
            // leaves sharing selective goal/hyp global symbols, and materialize them with
            // shared-prefix `AndLeft`/`AndRight` memoization (`O(depth)` nodes instead of `O(N^2)`).
            if unpacked_cnt < 24
                && self.work_ctx.hypotheses().len() < max_unpack_hyps
                && reconstructor.rejection().is_none()
            {
                let mut goal_syms: BTreeSet<G> = BTreeSet::new();
                crate::dag::any([self.work_goal.term()], |n| {
                    if let CanonicalTerm::Global(g) = n {
                        goal_syms.insert(g.clone());
                    }
                    false
                });
                for h in self.work_ctx.hypotheses().iter().take(16) {
                    crate::dag::any([h.term()], |n| {
                        if let CanonicalTerm::Global(g) = n {
                            goal_syms.insert(g.clone());
                        }
                        false
                    });
                }
                if !goal_syms.is_empty() {
                    let mut giant_scan_credit = 0usize;
                    let mut giant_prems: Vec<(u8, usize)> = Vec::new();
                    for (ix, t) in embedded_premises.iter().enumerate() {
                        if !is_connected(FactRef::Premise(ix)) {
                            continue;
                        }
                        if !budget.prepay(1, &mut giant_scan_credit) {
                            break;
                        }
                        if extract_conj(t).is_some() && term_size_bounded(t, 513) > 512 {
                            giant_prems.push((prem_levels.get(ix).copied().unwrap_or(0), ix));
                        }
                    }
                    giant_prems.sort_unstable();
                    for (_, p_ix) in giant_prems.into_iter().take(2) {
                        if unpacked_cnt >= 24
                            || self.work_ctx.hypotheses().len() >= max_unpack_hyps
                            || reconstructor.rejection().is_some()
                            || !budget.consume_work(1)
                        {
                            break;
                        }
                        let root_t = &embedded_premises[p_ix];
                        let mut leaves: Vec<(&CanonicalTerm<G>, Vec<bool>)> = Vec::new();
                        let mut stack: Vec<(&CanonicalTerm<G>, Vec<bool>)> =
                            vec![(root_t, Vec::new())];
                        while let Some((node, path)) = stack.pop() {
                            if leaves.len() >= 512 || !budget.prepay(1, &mut giant_scan_credit) {
                                break;
                            }
                            if let Some((_, a, b)) = extract_conj(node) {
                                let mut pr = path.clone();
                                pr.push(true);
                                let mut pl = path;
                                pl.push(false);
                                stack.push((b, pr));
                                stack.push((a, pl));
                            } else {
                                leaves.push((node, path));
                            }
                        }
                        if leaves.len() < 2 {
                            continue;
                        }
                        // Compute per-symbol leaf frequency so pervasive type guards (`g_s*`)
                        // appearing in > 50% of leaves are ignored in favor of rare goal symbols.
                        let mut doc_freq: BTreeMap<G, usize> = BTreeMap::new();
                        let mut leaf_goal_syms: Vec<BTreeSet<G>> = Vec::with_capacity(leaves.len());
                        let mut giant_exhausted = false;
                        for &(lt, _) in &leaves {
                            if !budget.prepay(4, &mut giant_scan_credit) {
                                giant_exhausted = true;
                                break;
                            }
                            let mut syms = BTreeSet::new();
                            crate::dag::any([lt], |n| {
                                if !budget.prepay(1, &mut giant_scan_credit) {
                                    giant_exhausted = true;
                                    return true;
                                }
                                if let CanonicalTerm::Global(g) = n {
                                    if goal_syms.contains(g) {
                                        syms.insert(g.clone());
                                    }
                                }
                                false
                            });
                            if giant_exhausted {
                                break;
                            }
                            for g in &syms {
                                *doc_freq.entry(g.clone()).or_insert(0) += 1;
                            }
                            leaf_goal_syms.push(syms);
                        }
                        if giant_exhausted {
                            break;
                        }
                        let freq_cap = (leaves.len() / 2).max(2);
                        let mut scored: Vec<(usize, usize, usize)> = Vec::new();
                        for (li, (lt, _)) in leaves.iter().enumerate() {
                            if self.known_hyps.contains(*lt) {
                                continue;
                            }
                            let score: usize = leaf_goal_syms[li]
                                .iter()
                                .filter(|g| doc_freq.get(*g).copied().unwrap_or(usize::MAX) <= freq_cap)
                                .count();
                            if score > 0 && term_size_bounded(lt, 1024) <= 1024 {
                                scored.push((score, term_size_bounded(lt, 512), li));
                            }
                        }
                        if scored.is_empty() {
                            continue;
                        }
                        scored.sort_by_key(|&(sc, sz, li)| (std::cmp::Reverse(sc), sz, li));
                        let mut trial_rec = reconstructor.clone();
                        let Ok(root_pf) =
                            materialize_fact(FactRef::Premise(p_ix), &self.work_ctx, &mut trial_rec)
                        else {
                            if trial_rec.rejection().is_some() {
                                break;
                            }
                            continue;
                        };
                        let mut memo: BTreeMap<Vec<bool>, BuiltProof<G>> = BTreeMap::new();
                        memo.insert(Vec::new(), root_pf);
                        let mut built_leaves: Vec<BuiltProof<G>> = Vec::new();
                        let mut hit_rej_or_limit = false;
                        for (_, _, li) in scored.into_iter().take(16) {
                            let path = &leaves[li].1;
                            // Find longest already-materialized prefix of `path`.
                            let mut cur_prefix = Vec::with_capacity(path.len());
                            let mut start_step = 0usize;
                            for step in (0..=path.len()).rev() {
                                if memo.contains_key(&path[..step]) {
                                    cur_prefix.extend_from_slice(&path[..step]);
                                    start_step = step;
                                    break;
                                }
                            }
                            let mut cur_pf = memo[&cur_prefix].clone();
                            let mut ok = true;
                            for &go_right in &path[start_step..] {
                                if !budget.consume_work(1) {
                                    ok = false;
                                    break;
                                }
                                let Some((is_classical, a_t, b_t)) =
                                    extract_conj(cur_pf.statement().term())
                                else {
                                    ok = false;
                                    break;
                                };
                                let a_t = a_t.clone();
                                let b_t = b_t.clone();
                                let step_res = if is_classical {
                                    if go_right {
                                        self.work_ctx
                                            .scoped_term(&b_t)
                                            .map_err(|_| ReconstructError::CoreCheck)
                                            .and_then(|b_sc| {
                                                trial_rec.prove_classical_and_right_in(
                                                    &self.work_ctx,
                                                    &a_t,
                                                    b_sc,
                                                    cur_pf.clone(),
                                                )
                                            })
                                    } else {
                                        self.work_ctx
                                            .scoped_term(&a_t)
                                            .map_err(|_| ReconstructError::CoreCheck)
                                            .and_then(|a_sc| {
                                                trial_rec.prove_classical_and_left_in(
                                                    &self.work_ctx,
                                                    a_sc,
                                                    &b_t,
                                                    cur_pf.clone(),
                                                )
                                            })
                                    }
                                } else if go_right {
                                    trial_rec.prove_and_right(cur_pf.clone())
                                } else {
                                    trial_rec.prove_and_left(cur_pf.clone())
                                };
                                match step_res {
                                    Ok(next_pf) => {
                                        cur_prefix.push(go_right);
                                        if memo.len() < 1024 {
                                            memo.insert(cur_prefix.clone(), next_pf.clone());
                                        }
                                        cur_pf = next_pf;
                                    }
                                    Err(err) => {
                                        ok = false;
                                        if err.reason().is_rejected()
                                            || matches!(err, ReconstructError::ProofNodeLimitExceeded)
                                        {
                                            hit_rej_or_limit = true;
                                        }
                                        break;
                                    }
                                }
                            }
                            if hit_rej_or_limit {
                                break;
                            }
                            if ok {
                                built_leaves.push(cur_pf);
                            }
                        }
                        if trial_rec.rejection().is_some() || built_leaves.is_empty() {
                            continue;
                        }
                        *reconstructor = trial_rec;
                        for leaf_pf in built_leaves {
                            if unpacked_cnt >= 24
                                || self.work_ctx.hypotheses().len() >= max_unpack_hyps
                            {
                                break;
                            }
                            let lt = leaf_pf.statement().term().clone();
                            if self.known_hyps.insert(lt) {
                                let stmt = leaf_pf.statement().clone();
                                self.work_ctx = self.work_ctx.extend_hypothesis(stmt.clone());
                                self.wrappers.push(HoWrapper::CutLemma { stmt, pf: leaf_pf });
                                unpacked_cnt += 1;
                                added_unpacked_prems = true;
                                self.progress = true;
                            }
                        }
                    }
                }
            }

            // Quantified/guarded conjunctive premise distribution: unpack SInE-connected premises
            // of the form `Q_1 ... Q_m (A_1 ∧ ... ∧ A_n)` (`1 <= m <= 4`, each `Q_i` is `∀x:ty`
            // or `G =>`, e.g. HOL4 `CONJUNCTS`/`SIMP` bundles like `∀f. guard(f) => ∀P. (D1 & ... & D6)`)
            // into individual `Q_1 ... Q_m A_j` hypotheses (or directly unguarded `A_j` when `A_j`
            // is closed w.r.t. the outer binders and `Q_1 ... Q_m` is locally dischargeable!).
            if unpacked_cnt < 24
                && self.work_ctx.hypotheses().len() < max_unpack_hyps
                && reconstructor.rejection().is_none()
            {
                #[derive(Clone)]
                enum QStep<'a, G> {
                    Forall(&'a CoreType),
                    Imp(&'a CanonicalTerm<G>),
                }
                fn closed_inhabitant<G>(ty: &CoreType) -> CanonicalTerm<G> {
                    match ty {
                        CoreType::Set => CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty),
                        CoreType::Prop => CanonicalTerm::Truth,
                        CoreType::Arrow(dom, cod) => CanonicalTerm::Lam(
                            dom.as_ref().clone(),
                            Arc::new(closed_inhabitant(cod)),
                        ),
                    }
                }
                let mut q_scan_credit = 0usize;
                let mut q_prems: Vec<(u8, usize)> = Vec::new();
                for (ix, t) in embedded_premises.iter().enumerate() {
                    if !is_connected(FactRef::Premise(ix)) || extract_conj(t).is_some() {
                        continue;
                    }
                    if !budget.prepay(1, &mut q_scan_credit) {
                        break;
                    }
                    let mut cur = t;
                    let mut m = 0usize;
                    while m < 4 {
                        if extract_conj(cur).is_some() {
                            break;
                        }
                        match cur {
                            CanonicalTerm::Forall(_, b) | CanonicalTerm::Imp(_, b) => {
                                m += 1;
                                cur = b.as_ref();
                            }
                            _ => break,
                        }
                    }
                    if m > 0
                        && extract_conj(cur).is_some()
                        && term_size_bounded(t, 1536) <= 1536
                        && term_has_ho_syntactic(t)
                    {
                        q_prems.push((prem_levels.get(ix).copied().unwrap_or(0), ix));
                    }
                }
                q_prems.sort_unstable();
                for (_, p_ix) in q_prems.into_iter().take(6) {
                    if unpacked_cnt >= 24
                        || self.work_ctx.hypotheses().len() >= max_unpack_hyps
                        || reconstructor.rejection().is_some()
                    {
                        break;
                    }
                    let root_t = &embedded_premises[p_ix];
                    let mut prefix: Vec<QStep<'_, G>> = Vec::new();
                    let mut cur = root_t;
                    while prefix.len() < 4 {
                        if extract_conj(cur).is_some() {
                            break;
                        }
                        match cur {
                            CanonicalTerm::Forall(ty, b) => {
                                prefix.push(QStep::Forall(ty));
                                cur = b.as_ref();
                            }
                            CanonicalTerm::Imp(g, b) => {
                                prefix.push(QStep::Imp(g.as_ref()));
                                cur = b.as_ref();
                            }
                            _ => break,
                        }
                    }
                    let num_foralls = prefix
                        .iter()
                        .filter(|s| matches!(s, QStep::Forall(_)))
                        .count();
                    let num_imps = prefix.len() - num_foralls;
                    let mut leaves: Vec<(&CanonicalTerm<G>, Vec<bool>)> = Vec::new();
                    let mut stack: Vec<(&CanonicalTerm<G>, Vec<bool>, usize)> =
                        vec![(cur, Vec::new(), 0)];
                    while let Some((node, path, d)) = stack.pop() {
                        if leaves.len() >= 24 {
                            break;
                        }
                        if d < 24 && leaves.len() + stack.len() < 24 {
                            if let Some((_, a, b)) = extract_conj(node) {
                                let mut pr = path.clone();
                                pr.push(true);
                                let mut pl = path;
                                pl.push(false);
                                stack.push((b, pr, d + 1));
                                stack.push((a, pl, d + 1));
                                continue;
                            }
                        }
                        leaves.push((node, path));
                    }
                    if leaves.len() < 2 {
                        continue;
                    }
                    let wrap_prefix = |leaf: &CanonicalTerm<G>| -> CanonicalTerm<G> {
                        let mut acc = leaf.clone();
                        for step in prefix.iter().rev() {
                            acc = match step {
                                QStep::Forall(ty) => {
                                    CanonicalTerm::Forall((*ty).clone(), Arc::new(acc))
                                }
                                QStep::Imp(g) => {
                                    CanonicalTerm::Imp(Arc::new((*g).clone()), Arc::new(acc))
                                }
                            };
                        }
                        acc
                    };
                    // Quick check before billing or proof work: does any leaf produce a new
                    // unguarded (vacuous) or prefix-distributed hypothesis?
                    let any_vac_new = leaves.iter().any(|(lt, _)| {
                        unshift_canonical(lt, num_foralls, 0)
                            .is_some_and(|u| !self.known_hyps.contains(&u))
                    });
                    let any_wrapped_new = leaves
                        .iter()
                        .any(|(lt, _)| !self.known_hyps.contains(&wrap_prefix(lt)));
                    if !any_vac_new && !any_wrapped_new {
                        continue;
                    }
                    if !budget.consume_work(1) {
                        break;
                    }
                    // Attempt once to discharge `prefix` directly in `self.work_ctx` for any
                    // vacuous (closed w.r.t. outer binders) leaf conjuncts.
                    let mut trial_rec = reconstructor.clone();
                    let discharged_root: Option<BuiltProof<G>> = if any_vac_new {
                        let cp = trial_rec.checkpoint();
                        let res = (|| -> Option<BuiltProof<G>> {
                            let mut pf = materialize_fact(
                                FactRef::Premise(p_ix),
                                &self.work_ctx,
                                &mut trial_rec,
                            )
                            .ok()?;
                            let n_types = self.work_ctx.types().len();
                            for _ in 0..prefix.len() {
                                let cur_stmt = pf.statement().term().clone();
                                match &cur_stmt {
                                    CanonicalTerm::Forall(ty, body) => {
                                        let subst0 = |term: &CanonicalTerm<G>,
                                                      arg: &CanonicalTerm<G>|
                                         -> Option<CanonicalTerm<G>> {
                                            crate::dag::scoped_replace(term, 0, |node, loc| {
                                                if let CanonicalTerm::Bound(idx) = node {
                                                    if let Some(rel) = idx.checked_sub(loc) {
                                                        if rel == 0 {
                                                            return Ok(Some(
                                                                felix_core::shift_canonical(
                                                                    loc, 0, arg,
                                                                ),
                                                            ));
                                                        }
                                                        return Ok(Some(CanonicalTerm::Bound(
                                                            *idx - 1,
                                                        )));
                                                    }
                                                }
                                                Ok(None)
                                            })
                                        };
                                        let mut chosen: Option<CanonicalTerm<G>> = None;
                                        if let CanonicalTerm::Imp(guard, _) = body.as_ref() {
                                            for bi in 0..n_types {
                                                let cand = CanonicalTerm::Bound(bi);
                                                if self
                                                    .work_ctx
                                                    .scoped_term(&cand)
                                                    .is_ok_and(|sc| sc.core_type() == ty)
                                                {
                                                    if let Some(inst_g) =
                                                        subst0(guard.as_ref(), &cand)
                                                    {
                                                        if self
                                                            .work_ctx
                                                            .hypotheses()
                                                            .iter()
                                                            .any(|h| h.term() == &inst_g)
                                                        {
                                                            chosen = Some(cand);
                                                            break;
                                                        }
                                                    }
                                                }
                                            }
                                            if chosen.is_none() {
                                                let fallback = closed_inhabitant(ty);
                                                if let Some(inst_g) =
                                                    subst0(guard.as_ref(), &fallback)
                                                {
                                                    if self
                                                        .work_ctx
                                                        .hypotheses()
                                                        .iter()
                                                        .any(|h| h.term() == &inst_g)
                                                    {
                                                        chosen = Some(fallback);
                                                    }
                                                }
                                            }
                                        } else {
                                            chosen = Some(closed_inhabitant(ty));
                                        }
                                        let arg_t = chosen?;
                                        let arg_sc = self.work_ctx.scoped_term(&arg_t).ok()?;
                                        pf = trial_rec.prove_forall_elim(pf, arg_sc).ok()?;
                                    }
                                    CanonicalTerm::Imp(guard, _) => {
                                        let h_pos = self
                                            .work_ctx
                                            .hypotheses()
                                            .iter()
                                            .position(|h| h.term() == guard.as_ref())?;
                                        let h_pf = trial_rec
                                            .use_hypothesis_in(&self.work_ctx, h_pos)
                                            .ok()?;
                                        pf = trial_rec.prove_imp_elim(pf, h_pf).ok()?;
                                    }
                                    _ => return None,
                                }
                            }
                            Some(pf)
                        })();
                        if res.is_none() {
                            trial_rec.rollback(cp);
                        }
                        res
                    } else {
                        None
                    };
                    if discharged_root.is_none() && !any_wrapped_new {
                        continue;
                    }
                    // Build inner distributed context lazily only if at least one non-vacuous leaf
                    // needs `Q_1 ... Q_m` wrapped around it.
                    enum Frame<G> {
                        Forall(ProofContext<G>, CoreType),
                        Imp(ScopedCheckedCore<G>),
                    }
                    let mut inner_built: Option<(ProofContext<G>, Vec<Frame<G>>, BuiltProof<G>)> =
                        None;
                    let mut built_leaves: Vec<BuiltProof<G>> = Vec::new();
                    let mut hit_rej_or_limit = false;
                    for (lt, path) in &leaves {
                        if let (Some(ref d_root), Some(unsh)) =
                            (&discharged_root, unshift_canonical(lt, num_foralls, 0))
                        {
                            if self.known_hyps.contains(&unsh) {
                                continue;
                            }
                            let mut cur_pf = d_root.clone();
                            let mut ok = true;
                            for &go_right in path {
                                if !budget.consume_work(1) {
                                    ok = false;
                                    break;
                                }
                                let Some((is_classical, a_t, b_t)) =
                                    extract_conj(cur_pf.statement().term())
                                else {
                                    ok = false;
                                    break;
                                };
                                let a_t = a_t.clone();
                                let b_t = b_t.clone();
                                let step_res = if is_classical {
                                    if go_right {
                                        self.work_ctx
                                            .scoped_term(&b_t)
                                            .map_err(|_| ReconstructError::CoreCheck)
                                            .and_then(|b_sc| {
                                                trial_rec.prove_classical_and_right_in(
                                                    &self.work_ctx,
                                                    &a_t,
                                                    b_sc,
                                                    cur_pf.clone(),
                                                )
                                            })
                                    } else {
                                        self.work_ctx
                                            .scoped_term(&a_t)
                                            .map_err(|_| ReconstructError::CoreCheck)
                                            .and_then(|a_sc| {
                                                trial_rec.prove_classical_and_left_in(
                                                    &self.work_ctx,
                                                    a_sc,
                                                    &b_t,
                                                    cur_pf.clone(),
                                                )
                                            })
                                    }
                                } else if go_right {
                                    trial_rec.prove_and_right(cur_pf.clone())
                                } else {
                                    trial_rec.prove_and_left(cur_pf.clone())
                                };
                                match step_res {
                                    Ok(np) => cur_pf = np,
                                    Err(err) => {
                                        ok = false;
                                        if err.reason().is_rejected()
                                            || matches!(
                                                err,
                                                ReconstructError::ProofNodeLimitExceeded
                                            )
                                        {
                                            hit_rej_or_limit = true;
                                        }
                                        break;
                                    }
                                }
                            }
                            if hit_rej_or_limit {
                                break;
                            }
                            if ok && cur_pf.statement().term() == &unsh {
                                built_leaves.push(cur_pf);
                            }
                            continue;
                        }
                        let expected = wrap_prefix(lt);
                        if self.known_hyps.contains(&expected) {
                            continue;
                        }
                        if inner_built.is_none() {
                            let init = (|| -> Option<(ProofContext<G>, Vec<Frame<G>>, BuiltProof<G>)> {
                                let mut cur_ctx = self.work_ctx.clone();
                                let mut frames = Vec::with_capacity(prefix.len());
                                for step in &prefix {
                                    match step {
                                        QStep::Forall(ty) => {
                                            let outer = cur_ctx.clone();
                                            cur_ctx = cur_ctx.extend_binder((*ty).clone());
                                            frames.push(Frame::Forall(outer, (*ty).clone()));
                                        }
                                        QStep::Imp(g) => {
                                            let g_sc = cur_ctx.scoped_term(g).ok()?;
                                            cur_ctx = cur_ctx.extend_hypothesis(g_sc.clone());
                                            frames.push(Frame::Imp(g_sc));
                                        }
                                    }
                                }
                                let mut pf = materialize_fact(
                                    FactRef::Premise(p_ix),
                                    &cur_ctx,
                                    &mut trial_rec,
                                )
                                .ok()?;
                                let mut seen_f = 0usize;
                                let mut seen_i = 0usize;
                                for step in &prefix {
                                    match step {
                                        QStep::Forall(_) => {
                                            let b_sc = cur_ctx
                                                .scoped_term(&CanonicalTerm::Bound(
                                                    num_foralls - 1 - seen_f,
                                                ))
                                                .ok()?;
                                            pf = trial_rec.prove_forall_elim(pf, b_sc).ok()?;
                                            seen_f += 1;
                                        }
                                        QStep::Imp(_) => {
                                            let h_pf = trial_rec
                                                .use_hypothesis_in(&cur_ctx, num_imps - 1 - seen_i)
                                                .ok()?;
                                            pf = trial_rec.prove_imp_elim(pf, h_pf).ok()?;
                                            seen_i += 1;
                                        }
                                    }
                                }
                                Some((cur_ctx, frames, pf))
                            })();
                            inner_built = init;
                        }
                        let Some((ref inner_ctx, ref frames, ref inner_root)) = inner_built else {
                            break;
                        };
                        let mut cur_pf = inner_root.clone();
                        let mut ok = true;
                        for &go_right in path {
                            if !budget.consume_work(1) {
                                ok = false;
                                break;
                            }
                            let Some((is_classical, a_t, b_t)) =
                                extract_conj(cur_pf.statement().term())
                            else {
                                ok = false;
                                break;
                            };
                            let a_t = a_t.clone();
                            let b_t = b_t.clone();
                            let step_res = if is_classical {
                                if go_right {
                                    inner_ctx
                                        .scoped_term(&b_t)
                                        .map_err(|_| ReconstructError::CoreCheck)
                                        .and_then(|b_sc| {
                                            trial_rec.prove_classical_and_right_in(
                                                inner_ctx,
                                                &a_t,
                                                b_sc,
                                                cur_pf.clone(),
                                            )
                                        })
                                } else {
                                    inner_ctx
                                        .scoped_term(&a_t)
                                        .map_err(|_| ReconstructError::CoreCheck)
                                        .and_then(|a_sc| {
                                            trial_rec.prove_classical_and_left_in(
                                                inner_ctx,
                                                a_sc,
                                                &b_t,
                                                cur_pf.clone(),
                                            )
                                        })
                                }
                            } else if go_right {
                                trial_rec.prove_and_right(cur_pf.clone())
                            } else {
                                trial_rec.prove_and_left(cur_pf.clone())
                            };
                            match step_res {
                                Ok(np) => cur_pf = np,
                                Err(err) => {
                                    ok = false;
                                    if err.reason().is_rejected()
                                        || matches!(err, ReconstructError::ProofNodeLimitExceeded)
                                    {
                                        hit_rej_or_limit = true;
                                    }
                                    break;
                                }
                            }
                        }
                        if hit_rej_or_limit {
                            break;
                        }
                        if !ok {
                            continue;
                        }
                        let mut final_pf = Some(cur_pf);
                        for frame in frames.iter().rev() {
                            let Some(pf_in) = final_pf.take() else {
                                ok = false;
                                break;
                            };
                            let step_res = match frame {
                                Frame::Forall(outer, ty) => {
                                    trial_rec.prove_forall_intro_in(outer, ty.clone(), pf_in)
                                }
                                Frame::Imp(g_sc) => trial_rec.prove_imp_intro(g_sc.clone(), pf_in),
                            };
                            match step_res {
                                Ok(np) => final_pf = Some(np),
                                Err(err) => {
                                    ok = false;
                                    if err.reason().is_rejected()
                                        || matches!(err, ReconstructError::ProofNodeLimitExceeded)
                                    {
                                        hit_rej_or_limit = true;
                                    }
                                    break;
                                }
                            }
                        }
                        if hit_rej_or_limit {
                            break;
                        }
                        if ok {
                            if let Some(out_pf) = final_pf {
                                if out_pf.statement().term() == &expected {
                                    built_leaves.push(out_pf);
                                }
                            }
                        }
                    }
                    if trial_rec.rejection().is_some() || built_leaves.is_empty() {
                        continue;
                    }
                    *reconstructor = trial_rec;
                    let mut pushed_here = 0usize;
                    for mut leaf_pf in built_leaves {
                        if unpacked_cnt >= 24
                            || self.work_ctx.hypotheses().len() >= max_unpack_hyps
                        {
                            break;
                        }
                        let lt = leaf_pf.statement().term().clone();
                        if self.known_hyps.insert(lt) {
                            if pushed_here > 0 {
                                leaf_pf = leaf_pf.weaken_hypotheses(pushed_here);
                            }
                            let stmt = leaf_pf.statement().clone();
                            self.work_ctx = self.work_ctx.extend_hypothesis(stmt.clone());
                            self.wrappers.push(HoWrapper::CutLemma { stmt, pf: leaf_pf });
                            unpacked_cnt += 1;
                            pushed_here += 1;
                            added_unpacked_prems = true;
                            self.progress = true;
                        }
                    }
                }
            }
        }
        if added_norm_hyps || added_ho_der || added_set_der || added_unpacked_prems {
            defs.clear();
            for (ix, h) in self.work_ctx.hypotheses().iter().enumerate() {
                if !budget.prepay(1, &mut def_credit) {
                    return Err(IncompleteReason::BudgetExhausted);
                }
                if let Some(d) = try_extract_eq_def(
                    &self.work_ctx,
                    hyp_ref(&self.work_ctx, ix),
                    h.term(),
                    budget,
                    &mut def_credit,
                ) {
                    defs.push(d);
                }
            }
            for (ix, embedded) in embedded_premises.iter().enumerate() {
                if is_connected(FactRef::Premise(ix)) {
                    if !budget.prepay(1, &mut def_credit) {
                        return Err(IncompleteReason::BudgetExhausted);
                    }
                    if let Some(d) = try_extract_eq_def(
                        &self.work_ctx,
                        FactRef::Premise(ix),
                        embedded,
                        budget,
                        &mut def_credit,
                    ) {
                        defs.push(d);
                    }
                }
            }
        } else if has_sine_filter || !shadowed_premises.is_empty() {
            defs.retain(|d| is_connected(d.source));
        }
        definitions::filter_acyclic_defs(
            &self.work_ctx,
            |ix| embedded_premises.get(ix),
            &prem_levels,
            &mut defs,
            budget,
        );
        defs.sort_by_key(|d| {
            (
                d.is_guarded(),
                matches!(d.source, FactRef::Premise(_)),
                fact_sine_level(d.source, &prem_levels),
            )
        });

        Ok(Round {
            embedded_premises,
            defs,
            prem_levels,
            has_sine_filter,
            shadowed_premises,
            pure_macro_sources: BTreeSet::new(),
        })
    }
}
