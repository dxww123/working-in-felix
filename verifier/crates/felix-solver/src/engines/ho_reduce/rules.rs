use super::*;

impl<G: Clone + Ord> Reduction<G> {
    pub(super) fn rules(&mut self, round: &Round<G>) -> Rules<G> {
        // Extract interleaved `Forall`/`Imp` higher-order axioms FIRST so axioms of shape
        // `∀F:HO. guard(F) => ∀G:HO. guard(G) => ...` are handled cleanly as multi-HO-arg
        // interleaved axioms rather than also spawning partial 1-arg `ho_axioms` clones!
        let extract_interleaved =
            |source: FactRef, formula: &CanonicalTerm<G>| -> Option<InterleavedHoAxiom<G>> {
                let mut steps = Vec::new();
                let mut all_tys = Vec::new();
                let mut cur = formula;
                let mut saw_imp = false;
                let mut last_ho_step: Option<(usize, usize, &CanonicalTerm<G>)> = None;
                while steps.len() < 64 {
                    match cur {
                        CanonicalTerm::Forall(ty, b) => {
                            steps.push(InterleavedStep::Forall(ty.clone()));
                            all_tys.push(ty.clone());
                            cur = b.as_ref();
                            if *ty != CoreType::Set && saw_imp {
                                last_ho_step = Some((steps.len(), all_tys.len(), cur));
                            }
                        }
                        CanonicalTerm::Imp(_, b) => {
                            saw_imp = true;
                            steps.push(InterleavedStep::Imp);
                            cur = b.as_ref();
                        }
                        _ => break,
                    }
                }
                let (step_end, k, body) = last_ho_step?;
                if k == 0 || k > 24 {
                    return None;
                }
                if k > 6 && is_guarded_ho_cong_axiom(formula) {
                    return None;
                }
                steps.truncate(step_end);
                let prefix_types = all_tys[..k].to_vec();
                let outer_sets = steps
                    .iter()
                    .take_while(|s| matches!(s, InterleavedStep::Forall(CoreType::Set)))
                    .count();
                let mut trig_set = BTreeSet::new();
                triggers::extract_triggers(body, &prefix_types, 0, &mut trig_set);
                if trig_set.is_empty() {
                    return None;
                }
                Some(InterleavedHoAxiom {
                    source,
                    outer_sets,
                    steps,
                    prefix_types,
                    triggers: trig_set.into_iter().collect(),
                })
            };
        let should_exclude_from_ho_axioms = |ih: &InterleavedHoAxiom<G>| -> bool {
            let k = ih.prefix_types.len();
            if ih.outer_sets != 0 || k < 2 {
                return false;
            }
            // For `k > 6`, `instantiate_interleaved_ho` disables partial-trigger joining and
            // accepts only complete single-trigger matches, so only exclude from `ho_axioms`
            // when a single trigger covers all `k` slots.
            if k > 6 {
                return ih.triggers.iter().any(|trig| {
                    let mut used = vec![false; k];
                    triggers::collect_prefix_slots(trig, k, 0, &mut used)
                        && used.into_iter().all(|u| u)
                });
            }
            let mut covered = vec![false; k];
            for trig in &ih.triggers {
                let mut used = vec![false; k];
                if triggers::collect_prefix_slots(trig, k, 0, &mut used) {
                    for (c, u) in covered.iter_mut().zip(used) {
                        *c |= u;
                    }
                }
            }
            covered.into_iter().all(|c| c)
        };
        let mut interleaved_ho: Vec<InterleavedHoAxiom<G>> = Vec::new();
        let mut interleaved_sources: BTreeSet<FactRef> = BTreeSet::new();
        for (ix, h) in self.work_ctx.hypotheses().iter().enumerate() {
            let h_ref = hyp_ref(&self.work_ctx, ix);
            if self.ho_der_superseded.contains(&h_ref) {
                continue;
            }
            if let Some(ih) = extract_interleaved(h_ref, h.term()) {
                if should_exclude_from_ho_axioms(&ih) {
                    interleaved_sources.insert(h_ref);
                }
                interleaved_ho.push(ih);
            }
        }
        for (ix, emb) in round.embedded_premises.iter().enumerate() {
            let src = FactRef::Premise(ix);
            if round.is_connected(src) {
                if let Some(ih) = extract_interleaved(src, emb) {
                    if should_exclude_from_ho_axioms(&ih) {
                        interleaved_sources.insert(src);
                    }
                    interleaved_ho.push(ih);
                }
            }
        }
        interleaved_ho.sort_by_key(|ih| {
            (
                matches!(ih.source, FactRef::Premise(_)),
                fact_sine_level(ih.source, &round.prem_levels),
            )
        });

        // --- Step 3: Higher-order universal instantiation + β-normalization ---
        let mut ho_axioms: Vec<HoAxiom<G>> = Vec::new();
        for (ix, h) in self.work_ctx.hypotheses().iter().enumerate() {
            let h_ref = hyp_ref(&self.work_ctx, ix);
            if self.ho_der_superseded.contains(&h_ref) || interleaved_sources.contains(&h_ref) {
                continue;
            }
            let has_trigs = if let Some(ax) = try_extract_ho_axiom(h_ref, h.term()) {
                let t = !ax.triggers.is_empty() && !ax.prefix_types.contains(&CoreType::Set);
                ho_axioms.push(ax);
                t
            } else {
                false
            };
            if !has_trigs {
                if let Some(pax) = try_extract_partial_ho_axiom(h_ref, h.term()) {
                    ho_axioms.push(pax);
                }
            }
        }
        for (ix, emb) in round.embedded_premises.iter().enumerate() {
            if round.shadowed_premises.contains(&ix) {
                continue;
            }
            let p_ref = FactRef::Premise(ix);
            if interleaved_sources.contains(&p_ref) {
                continue;
            }
            let has_trigs = if let Some(ax) = try_extract_ho_axiom(p_ref, emb) {
                let t = !ax.triggers.is_empty() && !ax.prefix_types.contains(&CoreType::Set);
                ho_axioms.push(ax);
                t
            } else {
                false
            };
            if !has_trigs {
                if let Some(pax) = try_extract_partial_ho_axiom(p_ref, emb) {
                    ho_axioms.push(pax);
                }
            }
        }
        ho_axioms.sort_by_key(|ax| {
            (
                matches!(ax.source, FactRef::Premise(_)),
                fact_sine_level(ax.source, &round.prem_levels),
            )
        });

        let extract_guarded =
            |source: FactRef, formula: &CanonicalTerm<G>| -> Option<GuardedHoFact<G>> {
                let (has_set_binder, inner) = match formula {
                    CanonicalTerm::Forall(CoreType::Set, b) => (true, b.as_ref()),
                    _ => (false, formula),
                };
                let CanonicalTerm::Imp(cond, concl) = inner else {
                    return None;
                };
                let mut all_tys = Vec::new();
                let mut cur = concl.as_ref();
                while let CanonicalTerm::Forall(ty, b) = cur {
                    all_tys.push(ty.clone());
                    cur = b.as_ref();
                }
                let last_ho = all_tys.iter().rposition(|ty| *ty != CoreType::Set)?;
                let prefix_types = all_tys[..=last_ho].to_vec();
                if prefix_types.len() > 2 {
                    return None;
                }
                Some(GuardedHoFact {
                    source,
                    has_set_binder,
                    cond: cond.as_ref().clone(),
                    prefix_types,
                })
            };
        let mut guarded_facts: Vec<GuardedHoFact<G>> = Vec::new();
        for (ix, h) in self.work_ctx.hypotheses().iter().enumerate() {
            let h_ref = hyp_ref(&self.work_ctx, ix);
            if let Some(gf) = extract_guarded(h_ref, h.term()) {
                guarded_facts.push(gf);
            }
        }
        for (ix, emb) in round.embedded_premises.iter().enumerate() {
            let src = FactRef::Premise(ix);
            if round.is_connected(src) {
                if let Some(gf) = extract_guarded(src, emb) {
                    guarded_facts.push(gf);
                }
            }
        }
        guarded_facts.sort_by_key(|gf| fact_sine_level(gf.source, &round.prem_levels));

        let detect_ho_arg_cong = |level: u8,
                                  src: FactRef,
                                  formula: &CanonicalTerm<G>|
         -> Option<HoArgCongCand<G>> {
            if round.pure_macro_sources.contains(&src) {
                return None;
            }
            let mut outer_set_count = 0usize;
            let mut cur = formula;
            while let CanonicalTerm::Forall(ty, b) = cur {
                if *ty != CoreType::Set || outer_set_count >= 1 {
                    return None;
                }
                outer_set_count += 1;
                cur = b.as_ref();
            }
            let CanonicalTerm::Eq(eq_ty, l, r) = cur else {
                return None;
            };
            if !matches!(eq_ty, CoreType::Arrow(_, _))
                || l == r
                || !matches!(r.as_ref(), CanonicalTerm::Lam(_, _))
            {
                return None;
            }
            // Only project defs where at least one arg is `Set` and at most one arg is `Arrow`
            // to skip Church numerals and two-arrow Quantale combinators.
            let mut arg_tys = Vec::new();
            let mut ret = eq_ty;
            let mut arrow_cnt = 0usize;
            let mut set_cnt = 0usize;
            while let CoreType::Arrow(dom, cod) = ret {
                if matches!(dom.as_ref(), CoreType::Arrow(_, _)) {
                    arrow_cnt += 1;
                } else if **dom == CoreType::Set {
                    set_cnt += 1;
                } else {
                    return None;
                }
                arg_tys.push(dom.as_ref().clone());
                ret = cod.as_ref();
                if arg_tys.len() > 4 {
                    return None;
                }
            }
            if arrow_cnt != 1 || set_cnt == 0 || !matches!(ret, CoreType::Set | CoreType::Prop) {
                return None;
            }
            // Only project defs where LHS is a simple Global head and RHS is not a Church/modal op.
            let (lh, _) = l.application_spine();
            if !matches!(lh, CanonicalTerm::Global(_) | CanonicalTerm::Intrinsic(_)) {
                return None;
            }
            // Skip `c : (Set->Set) -> Set -> Set` (Church numerals!).
            if outer_set_count == 0
                && arg_tys.len() == 2
                && ret == &CoreType::Set
                && arg_tys[0] == CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set))
            {
                return None;
            }
            Some(HoArgCongCand {
                level,
                src,
                outer_set_count,
                arg_tys,
                ret_ty: ret.clone(),
                lhs: l.as_ref().clone(),
                rhs: r.as_ref().clone(),
            })
        };
        let mut ho_arg_cong_cands: Vec<HoArgCongCand<G>> = Vec::new();
        for (ix, h) in self.work_ctx.hypotheses().iter().enumerate() {
            if let Some(c) = detect_ho_arg_cong(0, hyp_ref(&self.work_ctx, ix), h.term()) {
                ho_arg_cong_cands.push(c);
            }
        }
        for (ix, emb) in round.embedded_premises.iter().enumerate() {
            let src = FactRef::Premise(ix);
            if round.is_connected(src) {
                if let Some(c) =
                    detect_ho_arg_cong(fact_sine_level(src, &round.prem_levels), src, emb)
                {
                    ho_arg_cong_cands.push(c);
                }
            }
        }
        ho_arg_cong_cands.sort_by_key(|c| c.level);

        Rules {
            ho_axioms,
            guarded_facts,
            interleaved_ho,
            ho_arg_cong_cands,
        }
    }
}
