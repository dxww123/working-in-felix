//! Prove direct and transitive inheritance before publishing any named aliases.
use super::*;

impl ModuleDriver {
    pub(super) fn publish_inheritance_laws(
        &mut self,
        marker: &felix_syntax::Marker,
        root: &ProofContext<GlobalId>,
        param_count: usize,
        pred_id: GlobalId,
        pred_def: &FrozenCheckedCore<GlobalId>,
        parent_entries: Vec<ParentSchemaEntry>,
    ) -> Result<(), CheckingError> {
        // 6. Kernel-replayed parent inheritance laws (`Structure/Schema.hs:879-912`,
        // `R14-G6-P2-9`): compute direct laws, compose transitive ancestor applications
        // in kernel, honor explicit parent `\label`s, reject ambiguous unlabeled direct
        // parents (`StructureParentLabelRequired`), reject alias conflicts, and publish
        // `{M}inherit_{Ancestor}` aliases for unique ancestor applications.
        type AncAppKey = (GlobalId, Vec<CanonicalTerm<GlobalId>>);
        let mut ancestor_laws: std::collections::BTreeMap<
            AncAppKey,
            (String, FrozenCheckedCore<GlobalId>),
        > = std::collections::BTreeMap::new();
        let mut direct_apps: Vec<(AncAppKey, String, Option<String>)> = Vec::new();
        let mut seen_direct_apps: std::collections::BTreeSet<AncAppKey> =
            std::collections::BTreeSet::new();
        let mut explicit_labels: std::collections::BTreeMap<
            AncAppKey,
            std::collections::BTreeSet<String>,
        > = std::collections::BTreeMap::new();
        let mut anc_queue: std::collections::VecDeque<(
            GlobalId,
            Vec<CanonicalTerm<GlobalId>>,
            FrozenCheckedCore<GlobalId>,
        )> = std::collections::VecDeque::new();
        for (p_idx, (parent_gid, parent_marker, parent_def, p_args, opt_lbl)) in
            parent_entries.into_iter().enumerate()
        {
            let app_key = (parent_gid, p_args.clone());
            if !seen_direct_apps.insert(app_key.clone()) {
                return Err(CheckingError::RecordProof(format!(
                    "structure `{}` lists duplicate parent application `{}`",
                    marker.0, parent_marker
                )));
            }
            let parent_p = prove_parent_inheritance(
                root,
                param_count,
                pred_id,
                (felix_kernel::ImportIx(0), pred_def),
                parent_gid,
                (felix_kernel::ImportIx(1), &parent_def),
                &p_args,
            )
            .map_err(CheckingError::RecordProof)?;
            let law_name = format!("{}parent_{p_idx}", marker.0);
            let frozen = self.commit_replayed_kernel_fact(
                law_name.clone(),
                &[pred_def.clone(), parent_def],
                &parent_p,
                KernelConstructionDescriptor::CheckedStructureLaw(11),
            )?;
            if let Some(ref lbl) = opt_lbl {
                explicit_labels
                    .entry(app_key.clone())
                    .or_default()
                    .insert(lbl.clone());
            }
            direct_apps.push((app_key.clone(), parent_marker.clone(), opt_lbl));
            ancestor_laws
                .entry(app_key)
                .or_insert_with(|| (parent_marker.clone(), frozen.clone()));
            // Haskell `Structure/Generated.hs:196-206` & `Laws.hs:476-488`
            // (`inheritanceViewVariables`, `R18-G6-P1-1`): register ONLY eligible
            // direct-parent inheritance laws whose parent arguments are all direct
            // schema parameter variables `Bound(i)` (`i < param_count`) into `Notion`.
            let eligible_notion_parent = p_args
                .iter()
                .all(|a| matches!(a, CanonicalTerm::Bound(i) if *i < param_count));
            anc_queue.push_back((parent_gid, p_args, frozen.clone()));
            let (pg, cg) = split_premise_and_conclusion_globals(frozen.term());
            if eligible_notion_parent {
                self.notions
                    .classify_and_register_definition(law_name.clone(), frozen.clone());
            }
            self.push_classification(law_name.clone(), pg, cg, frozen.clone());
            self.struct_parent_laws.entry(pred_id).or_default().push((
                self.current_module,
                law_name,
                parent_gid,
                frozen,
            ));
        }
        // BFS transitive ancestors: compose `M(S, p) → A(S, a_args)` with each visible
        // direct parent law `A(S, q) → G(S, g_args)` inside `felix-kernel`.
        while let Some((a_gid, a_args, m_to_a)) = anc_queue.pop_front() {
            let Some(next_parents) = self.struct_parent_laws.get(&a_gid).cloned() else {
                continue;
            };
            for (owner, _, g_gid, a_to_g) in next_parents {
                if !self.is_module_visible(owner) {
                    continue;
                }
                let g_marker = match self.closure.lookup_id(g_gid) {
                    Some(info) => info.name.clone(),
                    None => continue,
                };
                let composed =
                    compose_ancestor(root, param_count, pred_id, &m_to_a, &a_to_g, &a_args);
                if let Some((g_args, comp_pf)) = composed {
                    let g_key = (g_gid, g_args.clone());
                    if let std::collections::btree_map::Entry::Vacant(e) =
                        ancestor_laws.entry(g_key)
                    {
                        let imps = [m_to_a.clone(), a_to_g];
                        let g_frozen = record_proofs::replay_checked_proof(root, &imps, &comp_pf)
                            .map_err(CheckingError::KernelReplayFailed)?;
                        self.record_replayed_fact_dependencies(&g_frozen, &imps);
                        e.insert((g_marker, g_frozen.clone()));
                        anc_queue.push_back((g_gid, g_args, g_frozen));
                    }
                }
            }
        }
        let mut by_marker: std::collections::BTreeMap<
            String,
            std::collections::BTreeSet<AncAppKey>,
        > = std::collections::BTreeMap::new();
        for (app_key, (anc_marker, _)) in &ancestor_laws {
            by_marker
                .entry(anc_marker.clone())
                .or_default()
                .insert(app_key.clone());
        }
        let names_for = |app_key: &AncAppKey, anc_marker: &str| -> Vec<String> {
            if let Some(explicit_set) = explicit_labels.get(app_key) {
                explicit_set.iter().cloned().collect()
            } else if by_marker.get(anc_marker).is_some_and(|set| set.len() == 1) {
                vec![format!("{}inherit_{anc_marker}", marker.0)]
            } else {
                Vec::new()
            }
        };
        // `StructureParentLabelRequired` (`Schema.hs:892-893`): every direct parent
        // application MUST resolve to at least one alias (explicit label if duplicated).
        for (app_key, p_marker, opt_lbl) in &direct_apps {
            if opt_lbl.is_none() && names_for(app_key, p_marker).is_empty() {
                return Err(CheckingError::Elaboration(
                    ElaborationError::StructureSoundness(format!(
                        "parent structure `{p_marker}` of `{}` requires an explicit label because multiple inherited applications share marker `{p_marker}`",
                        marker.0
                    )),
                ));
            }
        }
        // Also detect duplicate unlabeled identical direct parent clauses.
        let mut seen_alias_to_app: std::collections::BTreeMap<String, AncAppKey> =
            std::collections::BTreeMap::new();
        for (app_key, (anc_marker, anc_frozen)) in &ancestor_laws {
            for alias_name in names_for(app_key, anc_marker) {
                if let Some(prev_key) = seen_alias_to_app.get(&alias_name) {
                    if prev_key != app_key {
                        return Err(CheckingError::Elaboration(
                            ElaborationError::StructureSoundness(format!(
                                "conflicting parent inheritance alias `{alias_name}` in structure `{}`",
                                marker.0
                            )),
                        ));
                    }
                    continue;
                }
                seen_alias_to_app.insert(alias_name.clone(), app_key.clone());
                self.insert_fact_alias(alias_name.clone(), anc_frozen.clone())?;
                let mut inherit_auth = FactAuthority::kernel(
                    alias_name.clone(),
                    KernelConstructionDescriptor::CheckedStructureLaw(11),
                );
                self.apply_recorded_provenance_to_authority(anc_frozen, &mut inherit_auth);
                self.publish_authority(alias_name, inherit_auth);
            }
        }
        Ok(())
    }
}

fn compose_ancestor(
    root: &ProofContext<GlobalId>,
    param_count: usize,
    pred_id: GlobalId,
    m_to_a: &FrozenCheckedCore<GlobalId>,
    a_to_g: &FrozenCheckedCore<GlobalId>,
    a_args: &[CanonicalTerm<GlobalId>],
) -> Option<(Vec<CanonicalTerm<GlobalId>>, BuiltProof<GlobalId>)> {
    let mut ctx_sp = root.clone();
    let mut parent_ctxs = Vec::with_capacity(param_count + 1);
    for _ in 0..=param_count {
        parent_ctxs.push(ctx_sp.clone());
        ctx_sp = ctx_sp.extend_binder(CoreType::Set);
    }
    let mut m_atom = CanonicalTerm::Global(pred_id);
    for i in (0..=param_count).rev() {
        m_atom = CanonicalTerm::app(m_atom, CanonicalTerm::Bound(i));
    }
    let m_sc = ctx_sp.scoped_term(&m_atom).ok()?;
    let ctx_h = ctx_sp.extend_hypothesis(m_sc.clone());
    let mut p1 = felix_kernel::imported_proof(&ctx_h, felix_kernel::ImportIx(0), m_to_a);
    for i in (0..=param_count).rev() {
        let b_sc = ctx_h.scoped_term(&CanonicalTerm::Bound(i)).ok()?;
        p1 = forall_elimination_proof(p1, b_sc).ok()?;
    }
    let hm = hypothesis_proof(&ctx_h, HypothesisIx(0)).ok()?;
    let a_pf = implication_elimination_proof(p1, hm).ok()?;
    let mut p2 = felix_kernel::imported_proof(&ctx_h, felix_kernel::ImportIx(1), a_to_g);
    let s_sc = ctx_h.scoped_term(&CanonicalTerm::Bound(param_count)).ok()?;
    p2 = forall_elimination_proof(p2, s_sc).ok()?;
    for a_arg in a_args {
        let a_sc = ctx_h.scoped_term(a_arg).ok()?;
        p2 = forall_elimination_proof(p2, a_sc).ok()?;
    }
    let g_pf = implication_elimination_proof(p2, a_pf).ok()?;
    let (_, g_spine_args) = g_pf.statement().term().application_spine();
    if g_spine_args.is_empty() {
        return None;
    }
    let g_args: Vec<CanonicalTerm<GlobalId>> =
        g_spine_args[1..].iter().map(|t| (*t).clone()).collect();
    let mut acc = implication_introduction_proof(m_sc, g_pf).ok()?;
    for pctx in parent_ctxs.into_iter().rev() {
        acc = forall_introduction_proof(&pctx, CoreType::Set, acc).ok()?;
    }
    Some((g_args, acc))
}
