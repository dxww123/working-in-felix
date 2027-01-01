//! Collect authorized citations, classifications and logical witnesses.
use super::*;
use crate::notion::formula_index::member_parts;

type Term = CanonicalTerm<GlobalId>;
type Fact = FrozenCheckedCore<GlobalId>;

fn binary(term: &Term) -> Option<(&Term, &Term, &Term)> {
    let Term::App(left, y) = term else {
        return None;
    };
    let Term::App(head, x) = left.as_ref() else {
        return None;
    };
    Some((head, x, y))
}

mod definitions;
pub(super) use definitions::singleton_element;
mod typing;
pub(in crate::declaration) use typing::TypingIndex;
#[cfg(test)]
mod tests;

impl ModuleDriver {
    pub(super) fn prepare_auto_premises<'ctx>(
        &self,
        ctx: &'ctx ProofContext<GlobalId>,
        goal: &ScopedCheckedCore<GlobalId>,
        opts: AutoDischargeOptions<'_>,
        mode: PremiseMode,
    ) -> Result<(Vec<Premise>, Projection<'ctx>), CheckingError> {
        let AutoDischargeOptions {
            refs,
            include_classifications,
            expand_hyp_defs,
            excluded_premises,
            ..
        } = opts;
        // 1. First collect premises to know whether any cited premise contains `Sep`/`Repl`.
        // Also drop any local `∃x:Set. B(x)` hypothesis whose witness instance `B(c_i)` is
        // already present as another local hypothesis (e.g. intermediate `Take` existential
        // prefixes, which are tautologically subsumed by the opened witness body).
        let mut raw_unique_hyps: Vec<&ScopedCheckedCore<GlobalId>> =
            Vec::with_capacity(ctx.hypotheses().len());
        for hyp in ctx.hypotheses() {
            if !raw_unique_hyps.iter().any(|h| h.term() == hyp.term()) {
                raw_unique_hyps.push(hyp);
            }
        }
        let num_binders = ctx.types().len();
        if num_binders > 0 && raw_unique_hyps.len() > 1 {
            let all_terms: Vec<&CanonicalTerm<GlobalId>> =
                raw_unique_hyps.iter().map(|h| h.term()).collect();
            raw_unique_hyps.retain(|h| {
                match h.term() {
                    CanonicalTerm::Exists(CoreType::Set, body) => {
                        for b_idx in 0..num_binders {
                            let inst = felix_core::instantiate_canonical(
                                &CanonicalTerm::Bound(b_idx),
                                body,
                            );
                            if all_terms.iter().any(|other| **other == inst) {
                                return false;
                            }
                        }
                    }
                    CanonicalTerm::And(lhs, rhs) => {
                        if let CanonicalTerm::Exists(CoreType::Set, body) = rhs.as_ref() {
                            if all_terms.iter().any(|other| **other == **lhs) {
                                for b_idx in 0..num_binders {
                                    let inst = felix_core::instantiate_canonical(
                                        &CanonicalTerm::Bound(b_idx),
                                        body,
                                    );
                                    if all_terms.iter().any(|other| **other == inst) {
                                        return false;
                                    }
                                }
                            }
                        }
                    }
                    _ => {}
                }
                true
            });
        }
        let mut binder_types_outer_first = ctx.types().to_vec();
        binder_types_outer_first.reverse();
        let explicit_auto_route_sensitive = refs.is_some();
        let mut raw_fof_hyps: Vec<&ScopedCheckedCore<GlobalId>> = Vec::new();
        let mut premises = if explicit_auto_route_sensitive {
            // Haskell `VampireRouteSensitiveLocalProjection` (`Declaration.hs:4749-4755,
            // 5216-5246`, `Problem.hs:160-203`, `R15-G6-P1-2`): for explicit `by \auto{refs}`,
            // test FOF routing against raw FOF-compatible local hypotheses first (without
            // `lower_sep_repl_hyp_to_fof`), so dropped non-FOF locals never inject extraneous
            // `aux_foundation_*` / `aux_select_*` / `abbreviation_facts` into FOF queries.
            for hyp in &raw_unique_hyps {
                if crate::tptp::term_is_fof_compatible(&self.closure, hyp.term())
                    && crate::tptp::active_ambient_binders_are_fof(
                        &binder_types_outer_first,
                        std::iter::once(hyp.term()),
                    )
                {
                    raw_fof_hyps.push(*hyp);
                }
            }
            self.collect_atp_premises(
                mode,
                refs,
                include_classifications,
                expand_hyp_defs,
                std::iter::once(goal.term()).chain(raw_fof_hyps.iter().map(|h| h.term())),
            )?
        } else {
            self.collect_atp_premises(
                mode,
                refs,
                include_classifications,
                expand_hyp_defs,
                std::iter::once(goal.term()).chain(raw_unique_hyps.iter().map(|h| h.term())),
            )?
        };
        if !excluded_premises.is_empty() {
            premises.retain(|p| !excluded_premises.iter().any(|ex| ex == p.fact.term()));
        }
        let route_binders_fof = if explicit_auto_route_sensitive {
            crate::tptp::active_ambient_binders_are_fof(
                &binder_types_outer_first,
                std::iter::once(goal.term()).chain(raw_fof_hyps.iter().map(|h| h.term())),
            )
        } else {
            crate::tptp::active_ambient_binders_are_fof(
                &binder_types_outer_first,
                std::iter::once(goal.term()).chain(raw_unique_hyps.iter().map(|h| h.term())),
            )
        };
        let goal_and_prems_fof = route_binders_fof
            && crate::tptp::term_is_fof_compatible(&self.closure, goal.term())
            && premises.iter().all(|p| {
                !matches!(p.origin, Origin::Imported)
                    || crate::tptp::term_is_fof_compatible(&self.closure, p.fact.term())
            });
        let problem_has_ho = !goal_and_prems_fof
            || term_has_sep_or_repl(goal.term())
            || premises.iter().any(|p| {
                !matches!(p.origin, Origin::Foundation(_)) && term_has_sep_or_repl(p.fact.term())
            });
        if explicit_auto_route_sensitive
            && problem_has_ho
            && raw_fof_hyps.len() < raw_unique_hyps.len()
        {
            // TH0-routed `by \auto{refs}` retains the complete local context; re-collect
            // premises/aux axioms across all `raw_unique_hyps`.
            premises = self.collect_atp_premises(
                mode,
                refs,
                include_classifications,
                expand_hyp_defs,
                std::iter::once(goal.term()).chain(raw_unique_hyps.iter().map(|h| h.term())),
            )?;
            if !excluded_premises.is_empty() {
                premises.retain(|p| !excluded_premises.iter().any(|ex| ex == p.fact.term()));
            }
        }
        Ok((
            premises,
            Projection {
                raw_unique_hyps,
                raw_fof_hyps,
                binder_types_outer_first,
                explicit_auto_route_sensitive,
                route_binders_fof,
                problem_has_ho,
            },
        ))
    }

    fn collect_atp_premises<'a>(
        &self,
        mode: PremiseMode,
        refs: Option<&[felix_syntax::Marker]>,
        include_classifications: bool,
        expand_hyp_defs: bool,
        seed_terms: impl Iterator<Item = &'a CanonicalTerm<GlobalId>>,
    ) -> Result<Vec<Premise>, CheckingError> {
        // Keep this lower-level collector strictly citation-scoped even if
        // used independently of discharge_scoped_auto_opts.
        let include_classifications = refs.is_none() && include_classifications;
        let order = &self.search_order;
        let classification_key = |&i: &usize| (order.owner(self.classifications[i].0), i);
        let mut premises = Vec::new();
        let mut included_names = std::collections::BTreeSet::new();
        if let Some((cname, cfact)) = &self.active_construction_eq {
            if included_names.insert(cname.clone()) {
                premises.push((cname.clone(), cfact.clone()));
            }
        }
        if let Some(markers) = refs {
            // Haskell `Proof.hs:7483-7484`, `Declaration.hs:3058-3090`
            // (`citedStructureVampirePremisePolicy`): explicit source citations
            // (`by \auto{refs}` and `by \obv{refs}`) expose direct-parent inheritance
            // views of explicitly cited structure predicate definitions (capped at 64),
            // without unlocking uncited classifications or transitive ancestors.
            let (resolved_refs, cited_struct_views) = self.resolve_cited_struct_views(markers)?;
            for (name, fact) in resolved_refs.into_iter().chain(cited_struct_views) {
                if included_names.insert(name.clone()) {
                    premises.push((name, fact));
                }
            }
        }
        let mut goal_term_opt: Option<&CanonicalTerm<GlobalId>> = None;
        let mut goal_globals: std::collections::BTreeSet<GlobalId> =
            std::collections::BTreeSet::new();
        let mut seed_globals: Vec<GlobalId> = Vec::new();
        let mut let_def_heads: Vec<GlobalId> = Vec::new();
        let mut needed_aux = std::collections::BTreeSet::new();
        let mut select_types = std::collections::BTreeSet::new();
        for (idx, t) in seed_terms.enumerate() {
            let start = seed_globals.len();
            collect_global_ids(t, &mut seed_globals);
            if idx == 0 {
                goal_term_opt = Some(t);
                goal_globals.extend(seed_globals[start..].iter().copied());
            } else if let CanonicalTerm::Eq(CoreType::Set, l, r) = t {
                let rhs_opt = match (l.as_ref(), r.as_ref()) {
                    (CanonicalTerm::Bound(_), rhs) => Some(rhs),
                    (lhs, CanonicalTerm::Bound(_)) => Some(lhs),
                    _ => None,
                };
                if let Some(rhs) = rhs_opt {
                    if let CanonicalTerm::Global(gid) = rhs.application_spine().0 {
                        if !let_def_heads.contains(gid) {
                            let_def_heads.push(*gid);
                        }
                    }
                }
            }
            for tag in felix_core::foundation_axiom_dependencies(t) {
                needed_aux.insert(tag);
            }
            if include_classifications && term_has_univ_of(t) {
                needed_aux.insert(FoundationAxiomTag::UnivOfContains);
                needed_aux.insert(FoundationAxiomTag::UnivOfTransitive);
                needed_aux.insert(FoundationAxiomTag::UnivOfFamilyUnionClosed);
                needed_aux.insert(FoundationAxiomTag::UnivOfPowerSetClosed);
            }
            collect_logical_select_types(t, &mut select_types);
        }
        // Only compiler obligations get implicit structure laws and classifications.
        if include_classifications {
            let mut struct_seed_globals = seed_globals.clone();
            for (_, fact) in &premises {
                struct_seed_globals.extend(order.globals(&fact.term().globals()));
            }
            for &g in &seed_globals {
                if let Some(views) = self.pred_forward_views.get(&g) {
                    for (owner, vname, target_gid, vfact) in order.rows(views, |row| row.0) {
                        if self.is_module_visible(*owner)
                            && self.struct_ext_laws.contains_key(target_gid)
                        {
                            if included_names.insert(vname.clone()) {
                                premises.push((vname.clone(), vfact.clone()));
                            }
                            struct_seed_globals.push(*target_gid);
                        }
                    }
                }
            }
            for (law_name, law_fact) in self.collect_transitive_struct_parents(&struct_seed_globals)
            {
                if included_names.insert(law_name.clone()) {
                    premises.push((law_name, law_fact));
                }
            }
            let seed_set: std::collections::BTreeSet<GlobalId> =
                struct_seed_globals.iter().copied().collect();
            let ordered_seeds = order.globals(&seed_set);
            for &gid in &ordered_seeds {
                if let Some((cname, cfact)) = self.struct_construction_laws.get(&gid) {
                    if included_names.insert(cname.clone()) {
                        premises.push((cname.clone(), cfact.clone()));
                    }
                }
            }
            let mut matching_ground: Vec<_> = self
                .ground_classifications
                .iter()
                .copied()
                .filter(|&cls_idx| {
                    let (owner, _, _, concl_globals, _) = &self.classifications[cls_idx];
                    self.is_module_visible(*owner) && concl_globals.is_subset(&seed_set)
                })
                .collect();
            matching_ground.sort_unstable_by_key(classification_key);
            for cls_idx in matching_ground {
                let (_, cls_marker, _, _, cls_fact) = &self.classifications[cls_idx];
                if included_names.insert(cls_marker.clone()) {
                    premises.push((cls_marker.clone(), cls_fact.clone()));
                }
            }
            for head_gid in ordered_seeds {
                for laws in order.fields(&self.struct_construction_proj_laws, head_gid, &seed_set) {
                    if let Some((_, pname, pfact)) = laws
                        .iter()
                        .filter(|(o, _, _)| self.is_module_visible(*o))
                        .max_by_key(|(owner, _, _)| order.owner(*owner))
                    {
                        if included_names.insert(pname.clone()) {
                            premises.push((pname.clone(), pfact.clone()));
                        }
                    }
                }
            }
            for (vname, vfact) in
                self.collect_relevant_pred_forward_views(&seed_globals, &struct_seed_globals)
            {
                if included_names.insert(vname.clone()) {
                    premises.push((vname, vfact));
                }
            }
            let mut expanded_preds: std::collections::BTreeSet<GlobalId> = seed_set.clone();
            let mut pqueue: Vec<GlobalId> = struct_seed_globals.clone();
            while let Some(gid) = pqueue.pop() {
                if let Some(parents) = self.struct_parent_laws.get(&gid) {
                    for (owner, _, parent_gid, _) in parents {
                        if self.is_module_visible(*owner) && expanded_preds.insert(*parent_gid) {
                            pqueue.push(*parent_gid);
                        }
                    }
                }
                if let Some(adms) = self.struct_admissibility_laws.get(&gid) {
                    for (owner, _, param_pred_gid, _) in adms {
                        if self.is_module_visible(*owner) && expanded_preds.insert(*param_pred_gid)
                        {
                            pqueue.push(*param_pred_gid);
                        }
                    }
                }
            }
            for pred_gid in order.globals(&expanded_preds) {
                for laws in order.fields(&self.struct_field_spec_laws, pred_gid, &seed_set) {
                    for (owner, fname, ffact) in order.rows(laws, |row| row.0) {
                        if self.is_module_visible(*owner) && included_names.insert(fname.clone()) {
                            premises.push((fname.clone(), ffact.clone()));
                        }
                    }
                }
            }
        }

        // Transitively auto-include defining equations/extensionalities of any
        // non-inlined `Block::Abbreviation` global occurring in seeds or premises.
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
            if include_classifications {
                if let Some((cname, cfact)) = self.struct_construction_laws.get(&gid) {
                    if included_names.insert(cname.clone()) {
                        collect_global_ids(cfact.term(), &mut abbr_queue);
                        premises.push((cname.clone(), cfact.clone()));
                    }
                }
            }
        }

        // Take one hop of visible classifications whose conclusions overlap the goal.
        if include_classifications && !self.classifications.is_empty() {
            if let Some((_, set)) = goal_term_opt.and_then(member_parts) {
                if let CanonicalTerm::Global(op) = set.application_spine().0 {
                    if let Some((name, fact)) = self.visible_set_ext_fact(*op) {
                        if included_names.insert(name.clone()) {
                            premises.push((name.clone(), fact.clone()));
                        }
                    }
                }
            }
            let mut active_globals: std::collections::BTreeSet<GlobalId> =
                seed_globals.iter().copied().collect();
            for (_, fact) in &premises {
                let mut tmp = Vec::new();
                collect_global_ids(fact.term(), &mut tmp);
                active_globals.extend(tmp);
            }
            let mut cand_indices: Vec<usize> = Vec::new();
            for &g in &goal_globals {
                if let Some(idxs) = self.classifications_by_concl.get(&g) {
                    cand_indices.extend_from_slice(idxs);
                }
            }
            cand_indices.sort_unstable_by_key(classification_key);
            cand_indices.dedup();
            for cls_idx in cand_indices {
                let (owner, cls_marker, prem_globals, concl_globals, cls_fact) =
                    &self.classifications[cls_idx];
                if !self.is_module_visible(*owner) {
                    continue;
                }
                // The conclusion index already guarantees overlap with goal_globals.
                let eligible = prem_globals.is_subset(&active_globals)
                    && (!prem_globals.is_empty() || concl_globals.is_subset(&active_globals));
                if eligible && included_names.insert(cls_marker.clone()) {
                    let mut new_ids = Vec::new();
                    collect_global_ids(cls_fact.term(), &mut new_ids);
                    for gid in &new_ids {
                        abbr_queue.push(*gid);
                    }
                    premises.push((cls_marker.clone(), cls_fact.clone()));
                }
            }
            while let Some(gid) = abbr_queue.pop() {
                if !seen_abbrs.insert(gid) {
                    continue;
                }
                if let Some((abbr_name, abbr_fact)) = self.visible_abbreviation_fact(gid) {
                    if included_names.insert(abbr_name.clone()) {
                        let mut new_ids = Vec::new();
                        collect_global_ids(abbr_fact.term(), &mut new_ids);
                        for g2 in &new_ids {
                            abbr_queue.push(*g2);
                        }
                        premises.push((abbr_name.clone(), abbr_fact.clone()));
                    }
                }
            }
        }

        // Recursive laws, definitions and supplemental typing rules are
        // reserved for implicit compiler obligations.
        if include_classifications {
            let ordered_goals = order.globals(&goal_globals);
            let mut rec_queue = ordered_goals.clone();
            if expand_hyp_defs {
                rec_queue.extend(seed_globals.iter().copied());
            }
            let mut rec_seen = std::collections::BTreeSet::new();
            while let Some(gid) = rec_queue.pop() {
                if !rec_seen.insert(gid) {
                    continue;
                }
                if let Some(laws) = self.visible_recursive_laws(gid) {
                    for (eq_name, eq_fact) in laws {
                        collect_global_ids(eq_fact.term(), &mut rec_queue);
                        if included_names.insert(eq_name.clone()) {
                            premises.push((eq_name.clone(), eq_fact.clone()));
                        }
                    }
                    if let Some(carrier_gid) = self.recursive_datatype_carriers.get(&gid) {
                        if let Some(desc) = self.datatypes.get(carrier_gid) {
                            for intro_name in &desc.intro_law_names {
                                if let Some(intro_fact) = self.facts.get(intro_name) {
                                    if included_names.insert(intro_name.clone()) {
                                        premises.push((intro_name.clone(), intro_fact.clone()));
                                    }
                                }
                            }
                        }
                    }
                }
            }
            for gid in ordered_goals {
                if let Some((def_name, def_fact)) = self.visible_definition_fact(gid) {
                    if included_names.insert(def_name.clone()) {
                        let mut def_gids = Vec::new();
                        collect_global_ids(def_fact.term(), &mut def_gids);
                        for dgid in &def_gids {
                            if let Some((cname, cfact)) = self.struct_construction_laws.get(dgid) {
                                if included_names.insert(cname.clone()) {
                                    premises.push((cname.clone(), cfact.clone()));
                                }
                            }
                        }
                        premises.push((def_name.clone(), def_fact.clone()));
                    }
                }
            }
            if expand_hyp_defs {
                for gid in &seed_globals {
                    if let Some((def_name, def_fact)) = self.visible_definition_fact(*gid) {
                        if included_names.insert(def_name.clone()) {
                            premises.push((def_name.clone(), def_fact.clone()));
                        }
                    }
                }
            } else {
                for (name, fact) in self.primitive_set_definitions(&seed_globals) {
                    if included_names.insert(name.clone()) {
                        premises.push((name.clone(), fact.clone()));
                    }
                }
                // Unfold small FOF-compatible `Eq(Set, ...)` defining equations for heads of local
                // `Let x = Op(...)` definitions on bare `Follows.` ONLY when `Op` is not a
                // structure constructor/record aggregate and all globals on `Op`'s RHS already
                // appear in `goal_globals` (e.g. `determinantValueOp(R, n, A) = apply(determinantMap(R, n), A)`).
                for gid in &let_def_heads {
                    if self.struct_globals.contains_key(gid)
                        || self.struct_construction_laws.contains_key(gid)
                    {
                        continue;
                    }
                    if let Some((def_name, def_fact)) = self.visible_definition_fact(*gid) {
                        let mut cur = def_fact.term();
                        while let CanonicalTerm::Forall(CoreType::Set, b) = cur {
                            cur = b;
                        }
                        if let CanonicalTerm::Eq(CoreType::Set, _, rhs) = cur {
                            let mut rhs_gids = Vec::new();
                            collect_global_ids(rhs, &mut rhs_gids);
                            let rhs_deps = felix_core::foundation_axiom_dependencies(rhs);
                            let has_record_intrinsics = rhs_deps.iter().any(|tag| {
                                matches!(
                                    tag,
                                    FoundationAxiomTag::PairSetCharacteristic
                                        | FoundationAxiomTag::FamilyUnionCharacteristic
                                        | FoundationAxiomTag::PowerSetCharacteristic
                                )
                            });
                            if !has_record_intrinsics
                                && !rhs_gids.is_empty()
                                && rhs_gids.iter().all(|g| goal_globals.contains(g))
                                && crate::tptp::term_is_fof_compatible(
                                    &self.closure,
                                    def_fact.term(),
                                )
                                && included_names.insert(def_name.clone())
                            {
                                premises.push((def_name.clone(), def_fact.clone()));
                            }
                        }
                    }
                }
                let mut all_gids: std::collections::BTreeSet<GlobalId> =
                    seed_globals.iter().copied().collect();
                for (_, fact) in &premises {
                    let mut tmp = Vec::new();
                    collect_global_ids(fact.term(), &mut tmp);
                    all_gids.extend(tmp);
                }
                for (name, fact) in self.implicit_typing_rules(&all_gids) {
                    if included_names.insert(name.clone()) {
                        premises.push((name.clone(), fact.clone()));
                    }
                }
            }
        }

        // Content-addressed transparent alias parity (`R16-G6-P1-3`, Haskell `Identity.hs:417-443`):
        // when distinct visible unguarded transparent definitions occurring in seeds or cited
        // premises share identical binder signature and canonical body, emit their kernel-certified
        // identity `∀x.. g1(x..) = g2(x..)` (without exposing their body) so `by \auto` and
        // `by \auto{th}` treat them identically as in Haskell.
        {
            let mut all_gids = seed_globals.clone();
            for (_, fact) in &premises {
                collect_global_ids(fact.term(), &mut all_gids);
            }
            // A solver marker may belong to a later step. Preparing an alias
            // equality replays and records a generated proof *before* the marker.
            // Let the ordinary path do that work, never a speculative lookup.
            let pairs = self.collect_transparent_alias_pairs(&all_gids);
            if mode == PremiseMode::SolverProbe && !pairs.is_empty() {
                return Err(crate::proof_archive::local::missing_candidate());
            }
            for (aname, afact) in self.collect_transparent_alias_eq_premises(pairs, &[]) {
                if included_names.insert(aname.clone()) {
                    premises.push((aname, afact));
                }
            }
        }

        // Transitive intrinsic-triggered foundation auxiliary axioms.
        let mut worklist: Vec<FoundationAxiomTag> = needed_aux.iter().copied().collect();
        for (_, fact) in &premises {
            for tag in felix_core::foundation_axiom_dependencies(fact.term()) {
                if needed_aux.insert(tag) {
                    worklist.push(tag);
                }
            }
            collect_logical_select_types(fact.term(), &mut select_types);
        }
        while let Some(tag) = worklist.pop() {
            let ax = self.foundation.axiom_frozen(tag);
            for dep in felix_core::foundation_axiom_dependencies(ax.term()) {
                if needed_aux.insert(dep) {
                    worklist.push(dep);
                }
            }
        }
        let mut seen_terms = std::collections::HashSet::with_capacity(premises.len());
        let ordinary = premises.into_iter().map(Premise::imported);
        let foundation = needed_aux
            .into_iter()
            .map(|tag| Premise::foundation(&self.foundation, tag));
        let selection = select_types
            .into_iter()
            .enumerate()
            .map(|(index, ty)| Premise::selection(index, ty));
        Ok(ordinary
            .chain(foundation)
            .chain(selection)
            .filter(|p| seen_terms.insert(p.fact.term().clone()))
            .collect())
    }
}
