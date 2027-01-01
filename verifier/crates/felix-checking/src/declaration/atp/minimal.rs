//! Focused TPTP projections for explicit source citations.
use super::*;

fn characterizes_singleton(term: &CanonicalTerm<GlobalId>) -> bool {
    use CanonicalTerm::{Bound, Eq, Forall};
    let Forall(CoreType::Set, body) = term else {
        return false;
    };
    let Forall(CoreType::Set, body) = body.as_ref() else {
        return false;
    };
    let Eq(CoreType::Prop, left, right) = body.as_ref() else {
        return false;
    };
    let Some((item @ Bound(i), set)) = crate::notion::formula_index::member_parts(left) else {
        return false;
    };
    let Some(value @ Bound(j)) = selection::singleton_element(set) else {
        return false;
    };
    i != j
        && matches!(right.as_ref(), Eq(CoreType::Set, a, b) if a.as_ref() == item && b.as_ref() == value)
}

impl ModuleDriver {
    pub(super) fn has_set_extensionality(
        &self,
        premises: &[(String, FrozenCheckedCore<GlobalId>)],
    ) -> bool {
        let axiom = self
            .foundation
            .axiom_frozen(FoundationAxiomTag::SetExtensionality)
            .eliminate_void::<GlobalId>();
        premises.iter().any(|(_, fact)| fact.term() == axiom.term())
    }

    pub(in crate::declaration) fn collect_minimal_atp_premises<'a>(
        &self,
        markers: &[felix_syntax::Marker],
        seed_terms: impl Iterator<Item = &'a CanonicalTerm<GlobalId>>,
        excluded_premises: &[CanonicalTerm<GlobalId>],
        strip_ho_aux: bool,
    ) -> Vec<(String, FrozenCheckedCore<GlobalId>)> {
        let mut premises = Vec::new();
        let mut included_names = std::collections::BTreeSet::new();
        if let Some((cname, cfact)) = &self.active_construction_eq {
            if included_names.insert(cname.clone()) {
                premises.push((cname.clone(), cfact.clone()));
            }
        }
        for m in markers {
            if let Some(fact) = self.facts.get(&m.0) {
                if included_names.insert(m.0.clone()) {
                    premises.push((m.0.clone(), fact.clone()));
                }
            }
        }
        let mut goal_term_opt: Option<&CanonicalTerm<GlobalId>> = None;
        let mut local_terms: Vec<&CanonicalTerm<GlobalId>> = Vec::new();
        let mut seed_globals: Vec<GlobalId> = Vec::new();
        let mut needed_aux = std::collections::BTreeSet::new();
        let mut select_types = std::collections::BTreeSet::new();
        for (idx, t) in seed_terms.enumerate() {
            if idx == 0 {
                goal_term_opt = Some(t);
            } else {
                local_terms.push(t);
            }
            collect_global_ids(t, &mut seed_globals);
            for tag in felix_core::foundation_axiom_dependencies(t) {
                needed_aux.insert(tag);
            }
            collect_logical_select_types(t, &mut select_types);
        }
        // Transitively auto-include defining equations of non-inlined `Block::Abbreviation`
        // globals occurring in seeds or cited premises.
        let mut seen_abbrs = std::collections::BTreeSet::new();
        let mut abbr_queue: Vec<GlobalId> = seed_globals.clone();
        for (_, fact) in &premises {
            collect_global_ids(fact.term(), &mut abbr_queue);
        }
        while let Some(gid) = abbr_queue.pop() {
            if !seen_abbrs.insert(gid) {
                continue;
            }
            if let Some((abbr_name, abbr_fact)) = self.visible_abbreviation_fact(gid) {
                if included_names.insert(abbr_name.clone()) {
                    collect_global_ids(abbr_fact.term(), &mut abbr_queue);
                    premises.push((abbr_name.clone(), abbr_fact.clone()));
                }
            }
        }
        // Content-addressed transparent alias parity on minimal tier (`R16-G6-P1-3`).
        {
            let mut all_gids = seed_globals.clone();
            for (_, fact) in &premises {
                collect_global_ids(fact.term(), &mut all_gids);
            }
            for (aname, afact) in self.collect_transparent_alias_eq_premises(
                self.collect_transparent_alias_pairs(&all_gids),
                excluded_premises,
            ) {
                if included_names.insert(aname.clone()) {
                    premises.push((aname, afact));
                }
            }
        }
        let has_setext = self.has_set_extensionality(&premises);
        // When `SetExtensionality` is active AND either the goal itself does NOT directly mention
        // `Empty`/`PairSet`/`FamilyUnion`/`PowerSet` OR a cited equivalence already characterizes `{y}`,
        // omit those characteristic axioms from the minimal tier to prevent paramodulation blowup
        // against `setext` (they remain available in `enriched_req` fallback). Preserve set
        // intrinsics that appear directly in an explicitly cited `definition_facts` equation for a
        // global occurring in `goal` (e.g. `suc(x) = unions(pairset(pairset(x, x), x))` in
        // `finite_cons`), so those definitions stay interpreted in `min_req`.
        let has_singleton_iff = premises
            .iter()
            .any(|(_, fact)| characterizes_singleton(fact.term()));
        let goal_direct_set_intrinsics: std::collections::BTreeSet<FoundationAxiomTag> =
            goal_term_opt
                .map(|g| {
                    felix_core::foundation_axiom_dependencies(g)
                        .into_iter()
                        .collect()
                })
                .unwrap_or_default();
        let mut goal_set_intrinsics = goal_direct_set_intrinsics.clone();
        if !has_singleton_iff {
            if let Some(g) = goal_term_opt {
                let mut goal_gids = Vec::new();
                collect_global_ids(g, &mut goal_gids);
                for gid in goal_gids {
                    if let Some((dname, dfact)) = self.visible_definition_fact(gid) {
                        if included_names.contains(dname) {
                            for tag in felix_core::foundation_axiom_dependencies(dfact.term()) {
                                if matches!(
                                    tag,
                                    FoundationAxiomTag::EmptyCharacteristic
                                        | FoundationAxiomTag::PairSetCharacteristic
                                        | FoundationAxiomTag::FamilyUnionCharacteristic
                                        | FoundationAxiomTag::PowerSetCharacteristic
                                ) {
                                    goal_set_intrinsics.insert(tag);
                                    needed_aux.insert(tag);
                                }
                            }
                        }
                    }
                }
            }
        }
        let setext_active =
            has_setext || needed_aux.contains(&FoundationAxiomTag::SetExtensionality);
        if setext_active {
            needed_aux.retain(|tag| {
                (goal_set_intrinsics.contains(tag) && !has_singleton_iff)
                    || !matches!(
                        tag,
                        FoundationAxiomTag::EmptyCharacteristic
                            | FoundationAxiomTag::PairSetCharacteristic
                            | FoundationAxiomTag::FamilyUnionCharacteristic
                            | FoundationAxiomTag::PowerSetCharacteristic
                    )
            });
        }
        // When the goal is a named non-intrinsic predicate application `G(t_1, ..., t_k)`
        // whose defining iff is explicitly cited and the goal itself mentions none of the
        // set-comprehension intrinsics, omit unrelated local-hyp-triggered `Empty`/`PairSet`/
        // `FamilyUnion`/`PowerSet` characteristic axioms from the minimal tier so structural
        // predicate introduction closes cleanly without set-axiom blowup — while keeping any
        // set intrinsic used directly in a local `LetEq` defining a binder of `goal` (e.g.
        // `A' = A \ {x}` in `powerset_cons_image`). Full foundation axioms remain in `enriched_req`.
        let goal_is_cited_pred_without_set_intrinsics = goal_term_opt.is_some_and(|g| {
            goal_direct_set_intrinsics.is_empty()
                && matches!(
                    g.application_spine().0,
                    CanonicalTerm::Global(gid)
                        if self
                            .visible_definition_fact(*gid)
                            .is_some_and(|(dname, _)| included_names.contains(dname))
                )
        });
        let is_set_comp_aux = |tag: &FoundationAxiomTag| {
            matches!(
                tag,
                FoundationAxiomTag::EmptyCharacteristic
                    | FoundationAxiomTag::PairSetCharacteristic
                    | FoundationAxiomTag::FamilyUnionCharacteristic
                    | FoundationAxiomTag::PowerSetCharacteristic
            )
        };
        let mut goal_binders = std::collections::BTreeSet::new();
        if let Some(g) = goal_term_opt {
            collect_free_ambient_binders(g, 0, &mut goal_binders);
        }
        let mut goal_let_eq_intrinsics = std::collections::BTreeSet::new();
        for h in &local_terms {
            if let CanonicalTerm::Eq(CoreType::Set, l, r) = h {
                let rhs_opt = match (l.as_ref(), r.as_ref()) {
                    (CanonicalTerm::Bound(b), rhs) if goal_binders.contains(b) => Some(rhs),
                    (lhs, CanonicalTerm::Bound(b)) if goal_binders.contains(b) => Some(lhs),
                    _ => None,
                };
                if let Some(rhs) = rhs_opt {
                    for tag in felix_core::foundation_axiom_dependencies(rhs) {
                        goal_let_eq_intrinsics.insert(tag);
                    }
                }
            }
        }
        if goal_is_cited_pred_without_set_intrinsics {
            needed_aux.retain(|tag| goal_let_eq_intrinsics.contains(tag) || !is_set_comp_aux(tag));
        } else {
            // More generally, omit set-characteristic axioms (`Empty`/`PairSet`/`FamilyUnion`/
            // `PowerSet`) from the speculative minimal tier when they appear solely in ambient
            // local hypotheses — i.e., absent from `goal`, from any `LetEq` defining a binder of
            // `goal`, and from every explicitly cited premise. Full foundation axioms always stay
            // available in the `enriched_req` fallback tier (matching Haskell `Declaration.hs:5229`).
            let mut cited_set_intrinsics = std::collections::BTreeSet::new();
            for (_, fact) in &premises {
                for tag in felix_core::foundation_axiom_dependencies(fact.term()) {
                    if is_set_comp_aux(&tag) {
                        cited_set_intrinsics.insert(tag);
                    }
                }
            }
            needed_aux.retain(|tag| {
                !is_set_comp_aux(tag)
                    || goal_direct_set_intrinsics.contains(tag)
                    || goal_let_eq_intrinsics.contains(tag)
                    || cited_set_intrinsics.contains(tag)
            });
        }
        // In minimal tier, omit unrequested premise-triggered foundation axioms
        // (`empty`, `pairset`, `unions`, `pow`, `sep`, `repl`), keeping only pair
        // projections and, without `SetExtensionality`, pair injectivity. When
        // `setext` is active, adding injectivity without a relevant pair or a
        // citation of `pair_eq_iff` can cause excessive superposition. The full
        // foundation axioms remain available in the `enriched_req` fallback tier.
        for (_, fact) in &premises {
            for tag in felix_core::foundation_axiom_dependencies(fact.term()) {
                if matches!(
                    tag,
                    FoundationAxiomTag::OrderedPairFirst | FoundationAxiomTag::OrderedPairSecond
                ) || (tag == FoundationAxiomTag::OrderedPairInjective && !setext_active)
                {
                    needed_aux.insert(tag);
                }
            }
            collect_logical_select_types(fact.term(), &mut select_types);
        }
        for tag in needed_aux {
            let ax = self
                .foundation
                .axiom_frozen(tag)
                .eliminate_void::<GlobalId>();
            premises.push((crate::tptp::aux_foundation_name(tag), ax));
        }
        for (idx, ty) in select_types.into_iter().enumerate() {
            let witness = felix_core::logical_selection_witness(ty).eliminate_void::<GlobalId>();
            premises.push((crate::tptp::aux_selection_name(idx), witness));
        }
        if !excluded_premises.is_empty() {
            premises.retain(|(_, f)| !excluded_premises.iter().any(|ex| ex == f.term()));
        }
        if strip_ho_aux {
            premises.retain(|(name, f)| {
                !matches!(
                    crate::tptp::parse_aux_foundation_tag(name),
                    Some(
                        FoundationAxiomTag::SeparationCharacteristic
                            | FoundationAxiomTag::ReplacementCharacteristic
                    )
                ) && !crate::tptp::is_aux_selection_name(name)
                    && crate::tptp::term_is_fof_compatible(&self.closure, f.term())
            });
        }
        let mut seen_terms: std::collections::HashSet<CanonicalTerm<GlobalId>> =
            std::collections::HashSet::with_capacity(premises.len());
        let mut deduped: Vec<(String, FrozenCheckedCore<GlobalId>)> =
            Vec::with_capacity(premises.len());
        for (name, fact) in premises {
            if seen_terms.insert(fact.term().clone()) {
                deduped.push((name, fact));
            }
        }
        deduped
    }

    /// Speculative minimal primary tier for pure-FOF `Set` equality goals in large
    /// proof contexts (12+ local hypotheses): restrict local hypotheses to those whose
    /// globals lie in `goal ∪ cited_premises` and whose ambient binders are reachable
    /// from `goal` via rewrite equations (`lhs = rhs` whose LHS ambient binders are
    /// already live), then soundly inline any quantifier-free local alias `b = rhs`
    /// occurring in `goal`. Always paired with full `enriched_req` as fallback.
    pub(in crate::declaration) fn try_build_focused_eq_minimal_request(
        &self,
        ctx: &ProofContext<GlobalId>,
        binder_types_outer_first: &[CoreType],
        hyps: &[&ScopedCheckedCore<GlobalId>],
        min_prems: &[(String, FrozenCheckedCore<GlobalId>)],
        goal: &ScopedCheckedCore<GlobalId>,
        task_mode: VampireTaskMode,
    ) -> Option<PreparedVerificationRequest> {
        if hyps.len() < 12
            || !matches!(goal.term(), CanonicalTerm::Eq(CoreType::Set, _, _))
            || !crate::tptp::term_is_fof_compatible(&self.closure, goal.term())
        {
            return None;
        }
        if !min_prems
            .iter()
            .all(|(_, f)| crate::tptp::term_is_fof_compatible(&self.closure, f.term()))
        {
            return None;
        }
        let mut allowed_globals: std::collections::BTreeSet<GlobalId> =
            std::collections::BTreeSet::new();
        {
            let mut tmp = Vec::new();
            collect_global_ids(goal.term(), &mut tmp);
            for (pname, pfact) in min_prems {
                if !crate::tptp::is_aux_foundation_name(pname) {
                    collect_global_ids(pfact.term(), &mut tmp);
                }
            }
            allowed_globals.extend(tmp);
        }
        let mut hyp_info: Vec<(bool, std::collections::BTreeSet<usize>)> =
            Vec::with_capacity(hyps.len());
        for hyp in hyps {
            let fof_ok = crate::tptp::term_is_fof_compatible(&self.closure, hyp.term());
            let mut gs = Vec::new();
            collect_global_ids(hyp.term(), &mut gs);
            let globals_ok = fof_ok && gs.iter().all(|g| allowed_globals.contains(g));
            let mut bs = std::collections::BTreeSet::new();
            collect_free_ambient_binders(hyp.term(), 0, &mut bs);
            hyp_info.push((globals_ok, bs));
        }

        let mut live_binders = std::collections::BTreeSet::new();
        collect_free_ambient_binders(goal.term(), 0, &mut live_binders);
        let mut changed = true;
        while changed {
            changed = false;
            for (hyp, (globals_ok, hyp_binders)) in hyps.iter().zip(hyp_info.iter()) {
                if !*globals_ok {
                    continue;
                }
                if let Some((depth, lhs, rhs)) = peel_rewrite_equation(hyp.term()) {
                    let mut lhs_bs = std::collections::BTreeSet::new();
                    collect_free_ambient_binders(lhs, depth, &mut lhs_bs);
                    let lhs_fires = !lhs_bs.is_empty() && lhs_bs.is_subset(&live_binders);
                    let rhs_fires = depth == 0
                        && matches!(rhs, CanonicalTerm::Bound(u) if live_binders.contains(u));
                    if lhs_fires || rhs_fires {
                        for &b in hyp_binders {
                            if live_binders.insert(b) {
                                changed = true;
                            }
                        }
                    }
                }
            }
        }

        let mut focused_owned: Vec<ScopedCheckedCore<GlobalId>> = Vec::new();
        for (hyp, (globals_ok, hyp_binders)) in hyps.iter().zip(hyp_info.iter()) {
            if *globals_ok && hyp_binders.is_subset(&live_binders) {
                focused_owned.push((*hyp).clone());
            }
        }
        if focused_owned.is_empty() || focused_owned.len() * 2 > hyps.len() {
            return None;
        }

        // Soundly inline quantifier-free local aliases `Bound(u) = rhs` whose LHS
        // binder `u` occurs in `goal` (reducing AC equality paramodulation noise).
        let mut focused_goal = goal.clone();
        for _ in 0..4 {
            let mut cur_goal_bs = std::collections::BTreeSet::new();
            collect_free_ambient_binders(focused_goal.term(), 0, &mut cur_goal_bs);
            let mut found_alias: Option<(usize, usize, CanonicalTerm<GlobalId>)> = None;
            for (idx, h) in focused_owned.iter().enumerate() {
                if let CanonicalTerm::Eq(CoreType::Set, l, r) = h.term() {
                    let cand = match (l.as_ref(), r.as_ref()) {
                        (CanonicalTerm::Bound(u), rhs)
                            if !matches!(rhs, CanonicalTerm::Bound(_)) =>
                        {
                            Some((*u, rhs))
                        }
                        (lhs, CanonicalTerm::Bound(u))
                            if !matches!(lhs, CanonicalTerm::Bound(_)) =>
                        {
                            Some((*u, lhs))
                        }
                        _ => None,
                    };
                    if let Some((u, rhs)) = cand {
                        if !cur_goal_bs.contains(&u)
                            || term_has_quantifier(rhs)
                            || term_node_count(rhs) > 64
                        {
                            continue;
                        }
                        let mut rhs_bs = std::collections::BTreeSet::new();
                        collect_free_ambient_binders(rhs, 0, &mut rhs_bs);
                        if !rhs_bs.contains(&u) {
                            found_alias = Some((idx, u, rhs.clone()));
                            break;
                        }
                    }
                }
            }
            let Some((alias_idx, u, rhs)) = found_alias else {
                break;
            };
            let next_goal_term = subst_ambient_binder(focused_goal.term(), 0, u, &rhs);
            let Ok(next_goal_sc) = ctx.scoped_term(&next_goal_term) else {
                break;
            };
            let mut next_hyps = Vec::with_capacity(focused_owned.len().saturating_sub(1));
            let mut all_ok = true;
            for (idx, h) in focused_owned.iter().enumerate() {
                if idx == alias_idx {
                    continue;
                }
                let nt = subst_ambient_binder(h.term(), 0, u, &rhs);
                match ctx.scoped_term(&nt) {
                    Ok(sc) => {
                        if !next_hyps
                            .iter()
                            .any(|prev: &ScopedCheckedCore<GlobalId>| prev.term() == sc.term())
                        {
                            next_hyps.push(sc);
                        }
                    }
                    Err(_) => {
                        all_ok = false;
                        break;
                    }
                }
            }
            if !all_ok {
                break;
            }
            focused_goal = next_goal_sc;
            focused_owned = next_hyps;
        }

        let focused_refs: Vec<&ScopedCheckedCore<GlobalId>> = focused_owned.iter().collect();
        let focused_prems =
            filter_aux_premises_for_terms(min_prems, focused_goal.term(), &focused_refs);
        let req = crate::tptp::try_emit_scoped_tptp_problem_with_options(
            &self.closure,
            binder_types_outer_first,
            &focused_refs,
            &focused_prems,
            &focused_goal,
            task_mode,
            false,
        )
        .ok()?;
        if req.dialect == felix_provers::VerificationDialect::Fof {
            Some(req)
        } else {
            None
        }
    }

    /// Sound speculative signature-filtered FOF tier for large local contexts (`>= 20` hyps):
    /// keeps only FOF-compatible local hypotheses whose global symbols and intrinsic foundation
    /// tags are all present in `goal` or the explicitly cited (non-auxiliary) `min_prems`,
    /// with the full `enriched_req` request available as a fallback.
    pub(super) fn try_build_focused_global_minimal_request(
        &self,
        binder_types_outer_first: &[CoreType],
        hyps: &[&ScopedCheckedCore<GlobalId>],
        min_prems: &[(String, FrozenCheckedCore<GlobalId>)],
        goal: &ScopedCheckedCore<GlobalId>,
        task_mode: VampireTaskMode,
    ) -> Option<PreparedVerificationRequest> {
        if hyps.len() < 20
            || !crate::tptp::term_is_fof_compatible(&self.closure, goal.term())
            || !min_prems
                .iter()
                .all(|(_, f)| crate::tptp::term_is_fof_compatible(&self.closure, f.term()))
        {
            return None;
        }
        let mut allowed_globals = std::collections::BTreeSet::new();
        let mut allowed_aux = std::collections::BTreeSet::new();
        let mut tmp = Vec::new();
        collect_global_ids(goal.term(), &mut tmp);
        for tag in felix_core::foundation_axiom_dependencies(goal.term()) {
            allowed_aux.insert(tag);
        }
        for (pname, pfact) in min_prems {
            if !crate::tptp::is_aux_foundation_name(pname) {
                collect_global_ids(pfact.term(), &mut tmp);
                for tag in felix_core::foundation_axiom_dependencies(pfact.term()) {
                    allowed_aux.insert(tag);
                }
            }
        }
        allowed_globals.extend(tmp);

        let mut kept: Vec<&ScopedCheckedCore<GlobalId>> = Vec::new();
        let mut gs = Vec::new();
        for &hyp in hyps {
            if !crate::tptp::term_is_fof_compatible(&self.closure, hyp.term()) {
                continue;
            }
            gs.clear();
            collect_global_ids(hyp.term(), &mut gs);
            if gs.iter().all(|g| allowed_globals.contains(g))
                && felix_core::foundation_axiom_dependencies(hyp.term())
                    .iter()
                    .all(|tag| allowed_aux.contains(tag))
            {
                kept.push(hyp);
            }
        }
        if kept.is_empty() || kept.len() * 2 > hyps.len() {
            return None;
        }
        let focused_prems = filter_aux_premises_for_terms(min_prems, goal.term(), &kept);
        let req = crate::tptp::try_emit_scoped_tptp_problem_with_options(
            &self.closure,
            binder_types_outer_first,
            &kept,
            &focused_prems,
            goal,
            task_mode,
            false,
        )
        .ok()?;
        (req.dialect == felix_provers::VerificationDialect::Fof).then_some(req)
    }
}

fn filter_aux_premises_for_terms(
    prems: &[(String, FrozenCheckedCore<GlobalId>)],
    goal: &CanonicalTerm<GlobalId>,
    hyps: &[&ScopedCheckedCore<GlobalId>],
) -> Vec<(String, FrozenCheckedCore<GlobalId>)> {
    let mut active_aux = std::collections::BTreeSet::new();
    for t in std::iter::once(goal)
        .chain(hyps.iter().map(|h| h.term()))
        .chain(
            prems
                .iter()
                .filter(|(n, _)| !crate::tptp::is_aux_foundation_name(n))
                .map(|(_, f)| f.term()),
        )
    {
        for tag in felix_core::foundation_axiom_dependencies(t) {
            active_aux.insert(crate::tptp::aux_foundation_name(tag));
        }
    }
    prems
        .iter()
        .filter(|(n, _)| !crate::tptp::is_aux_foundation_name(n) || active_aux.contains(n))
        .cloned()
        .collect()
}
