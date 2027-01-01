//! Structure field resources, record schema laws, realization laws, and structure extensionality.

use super::*;
use crate::authority::REDUCT_EXACT_OR_SELECTOR_DISTINCT;

impl ModuleDriver {
    pub(super) fn cached_builtin_structures() -> &'static super::artifact::ExportedModuleState {
        static BUILTIN_STRUCTS: std::sync::OnceLock<super::artifact::ExportedModuleState> =
            std::sync::OnceLock::new();
        BUILTIN_STRUCTS.get_or_init(|| {
            let mut drv = ModuleDriver::new();
            drv.set_current_module_owner(BUILTIN_MODULE_ID);
            drv.install_builtin_structures()
                .expect("canonical builtin structures must build");
            drv.builtin_structures_installed = true;
            drv.into_exported()
        })
    }

    pub(super) fn ensure_builtin_structures(&mut self) -> Result<(), CheckingError> {
        if !self.builtin_structures_installed {
            self.merge_exported_state(Self::cached_builtin_structures(), false)?;
            self.builtin_structures_installed = true;
            self.refresh_visible_inline_abbreviations();
            self.rebuild_classification_indices();
        }
        Ok(())
    }

    /// Ensure a nominal structure field `(owner_module, origin_struct, name)` has its
    /// transparent 256-bit selector, transparent totalized lookup projection, and
    /// kernel-replayed projection laws.
    pub(super) fn ensure_field_resources(
        &mut self,
        key: &FieldKey,
    ) -> Result<FieldResources, CheckingError> {
        if let Some(existing) = self.structures.field_resources_by_key(key).cloned() {
            self.structures
                .mark_field_declared_in(key, self.current_module);
            return Ok(existing);
        }
        // Stable field identity follows the origin module, independent of its
        // dense slot or the order in which an unrelated branch was scheduled.
        let path = self.certificates.module_path(key.owner_module);
        let digest = if let Some(path) = path {
            let mut h = felix_store::Sha256::new();
            h.update(b"felix-field-v3\0");
            h.update(path);
            for text in [&key.origin_struct, &key.name] {
                h.update(&(text.len() as u64).to_be_bytes());
                h.update(text.as_bytes());
            }
            h.finalize().0
        } else {
            field_selector_digest(key.owner_module, &key.origin_struct, &key.name)
        };
        let namespace = path
            .map(|hash| felix_store::ContentHash(*hash).to_hex())
            .unwrap_or_else(|| key.owner_module.to_string());
        let sel_body = field_selector_body(&digest);
        let gt0 = self.closure.global_typing();
        let sel_frozen = check_canonical_core(&gt0, &sel_body)
            .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
        let sel_name = if key.owner_module == BUILTIN_MODULE_ID {
            format!("__sel_builtin_{}_{}", key.origin_struct, key.name)
        } else {
            format!("__sel_{}_{}_{}", namespace, key.origin_struct, key.name)
        };
        let sel_id = if key.owner_module == BUILTIN_MODULE_ID {
            self.closure
                .try_register_builtin_id_only(sel_name, CoreType::Set, Some(sel_frozen))
        } else {
            self.closure
                .try_register_id_only(sel_name, CoreType::Set, Some(sel_frozen))
        }
        .map_err(|error| CheckingError::IdentityMerge(error.to_string()))?;
        let gt1 = self.closure.global_typing();
        let sel_def = check_canonical_core(
            &gt1,
            &CanonicalTerm::definition_equation_target(sel_id, &CoreType::Set, &sel_body),
        )
        .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;

        let proj_ty = CoreType::arrow(CoreType::Set, CoreType::Set);
        let proj_body = field_projection_body(sel_id);
        let proj_frozen = check_canonical_core(&gt1, &proj_body)
            .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
        let proj_name = if key.owner_module == BUILTIN_MODULE_ID {
            format!("__proj_builtin_{}_{}", key.origin_struct, key.name)
        } else {
            format!("__proj_{}_{}_{}", namespace, key.origin_struct, key.name)
        };
        let proj_id = if key.owner_module == BUILTIN_MODULE_ID {
            self.closure
                .try_register_builtin_id_only(proj_name, proj_ty.clone(), Some(proj_frozen))
        } else {
            self.closure
                .try_register_id_only(proj_name, proj_ty.clone(), Some(proj_frozen))
        }
        .map_err(|error| CheckingError::IdentityMerge(error.to_string()))?;
        let gt2 = self.closure.global_typing();
        let proj_def = check_canonical_core(
            &gt2,
            &CanonicalTerm::definition_equation_target(proj_id, &proj_ty, &proj_body),
        )
        .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;

        let root = ProofContext::root(self.foundation.clone(), gt2);
        let pm_p = prove_projection_membership(
            &root,
            sel_id,
            proj_id,
            (felix_kernel::ImportIx(0), &proj_def),
        )
        .map_err(CheckingError::RecordProof)?;
        let projection_mem = replay_checked_proof(&root, std::slice::from_ref(&proj_def), &pm_p)
            .map_err(CheckingError::KernelReplayFailed)?;

        let pe_p = prove_projection_entry(
            &root,
            sel_id,
            proj_id,
            (felix_kernel::ImportIx(0), &projection_mem),
        )
        .map_err(CheckingError::RecordProof)?;
        let projection_entry =
            replay_checked_proof(&root, std::slice::from_ref(&projection_mem), &pe_p)
                .map_err(CheckingError::KernelReplayFailed)?;

        let pa_p = prove_projection_agreement(
            &root,
            sel_id,
            proj_id,
            (felix_kernel::ImportIx(0), &projection_entry),
        )
        .map_err(CheckingError::RecordProof)?;
        let projection_agree =
            replay_checked_proof(&root, std::slice::from_ref(&projection_entry), &pa_p)
                .map_err(CheckingError::KernelReplayFailed)?;

        let res = FieldResources {
            key: key.clone(),
            digest,
            selector_id: sel_id,
            selector_def: sel_def,
            projection_id: proj_id,
            projection_def: proj_def,
            projection_mem,
            projection_entry,
            projection_agree,
        };
        self.structures.register_field_resources(res.clone());
        Ok(res)
    }

    /// Generate the pair law in the order of its public field names. The
    /// selectors themselves are nominal IDs, whose numeric order can change
    /// when another entry discovers the same origin modules in reverse.
    fn ensure_selector_distinct(
        &mut self,
        a: &FieldResources,
        b: &FieldResources,
    ) -> Result<FrozenCheckedCore<GlobalId>, CheckingError> {
        debug_assert!(a.key.name < b.key.name);
        if let Some(fact) = self
            .structures
            .selector_distinct
            .get(&(a.selector_id, b.selector_id))
        {
            return Ok(fact.clone());
        }
        let gt = self.closure.global_typing();
        let root = ProofContext::root(self.foundation.clone(), gt);
        let p = prove_selector_pair_distinct(
            &root,
            a.selector_id,
            &a.digest,
            b.selector_id,
            &b.digest,
            (felix_kernel::ImportIx(0), &a.selector_def),
            (felix_kernel::ImportIx(1), &b.selector_def),
        )
        .map_err(CheckingError::RecordProof)?;
        let fact =
            replay_checked_proof(&root, &[a.selector_def.clone(), b.selector_def.clone()], &p)
                .map_err(CheckingError::KernelReplayFailed)?;
        self.structures
            .insert_selector_distinct(a.selector_id, b.selector_id, fact.clone());
        Ok(fact)
    }

    /// Prove, independently replay in `felix-kernel`, and commit all record schema laws
    /// for a structure `marker` with ordered `fields`.
    pub(super) fn install_structure_record_laws(
        &mut self,
        marker: &str,
        fields: &[String],
        field_owners: &BTreeMap<String, (u32, String)>,
        pred_id: GlobalId,
    ) -> Result<InstalledStructureRecordLaws, CheckingError> {
        let mut field_res = Vec::with_capacity(fields.len());
        for f in fields {
            let (owner_mod, origin_struct) = field_owners
                .get(f)
                .cloned()
                .unwrap_or_else(|| (self.current_module, marker.to_string()));
            let key = FieldKey::new(owner_mod, origin_struct, f.clone());
            field_res.push(self.ensure_field_resources(&key)?);
        }
        let k = field_res.len();
        let sels: Vec<GlobalId> = field_res.iter().map(|r| r.selector_id).collect();
        let projs: Vec<GlobalId> = field_res.iter().map(|r| r.projection_id).collect();

        // Pre-populate pairwise selector distinctness proofs and commit Haskell-compatible
        // `{marker}selectordistinctpair_{r1}_and_{r2}` kernel-replayed laws (`Structure/Laws.hs:201`).
        for i in 0..k {
            for j in (i + 1)..k {
                let (r_lo, r_hi, f_lo, f_hi) = if fields[i] <= fields[j] {
                    (&field_res[i], &field_res[j], &fields[i], &fields[j])
                } else {
                    (&field_res[j], &field_res[i], &fields[j], &fields[i])
                };
                let fact = self.ensure_selector_distinct(r_lo, r_hi)?;
                let pair_name = format!("{marker}selectordistinctpair_{f_lo}_and_{f_hi}");
                self.insert_fact_alias(pair_name.clone(), fact)?;
                self.publish_authority(
                    pair_name.clone(),
                    FactAuthority::kernel(
                        pair_name,
                        KernelConstructionDescriptor::CheckedStructureLaw(
                            REDUCT_EXACT_OR_SELECTOR_DISTINCT,
                        ),
                    ),
                );
            }
        }

        // Fast path for law-only child structures (`R13-G7-P2-13`): record schema laws depend
        // purely on the ordered `(sels, projs)` tuple, never on `pred_id`. When an already
        // visible schema shares the exact same ordered `(sels, projs)` and field names with
        // clean kernel-replayed `CheckedStructureLaw` authorities, reuse those exact
        // `FrozenCheckedCore` propositions without redundant `O(k^2)` proof synthesis/replay.
        if let Some((parent_marker, parent_ext_name, parent_projs)) =
            self.structures.ext_by_selectors.get(&sels).cloned()
        {
            if parent_projs == projs
                && self
                    .structures
                    .get(&parent_marker)
                    .is_some_and(|ps| ps.fields.as_slice() == fields)
            {
                let lookup_clean_law =
                    |name: &str, code: u8| -> Option<FrozenCheckedCore<GlobalId>> {
                        let fact = self.facts.get(name)?;
                        let auth = self.authorities.get(name)?;
                        (auth.safety.is_clean()
                            && auth.authorization
                                == crate::authority::DirectAuthorization::CheckedKernelConstruction(
                                    KernelConstructionDescriptor::CheckedStructureLaw(code),
                                ))
                        .then(|| fact.clone())
                    };
                if let (Some(agg_exact_f), Some(rm_f), Some(re_f), Some(ri_f), Some(ext_f)) = (
                    lookup_clean_law(&format!("{parent_marker}aggregateexact"), 1),
                    lookup_clean_law(&format!("{parent_marker}reductmembership"), 10),
                    lookup_clean_law(
                        &format!("{parent_marker}reductexact"),
                        REDUCT_EXACT_OR_SELECTOR_DISTINCT,
                    ),
                    lookup_clean_law(&format!("{parent_marker}reductidentity"), 9),
                    lookup_clean_law(&parent_ext_name, 5),
                ) {
                    let agg_projs_opt: Option<Vec<_>> = fields
                        .iter()
                        .map(|f| {
                            lookup_clean_law(&format!("{parent_marker}aggregateprojection_{f}"), 0)
                        })
                        .collect();
                    let reduct_projs_opt: Option<Vec<_>> = fields
                        .iter()
                        .map(|f| {
                            lookup_clean_law(&format!("{parent_marker}reductprojection_{f}"), 6)
                        })
                        .collect();
                    if let (Some(agg_projs), Some(reduct_projs)) = (agg_projs_opt, reduct_projs_opt)
                    {
                        let mut publish_reused =
                            |name: String,
                             fact: FrozenCheckedCore<GlobalId>,
                             code: u8|
                             -> Result<(), CheckingError> {
                                self.insert_fact_alias(name.clone(), fact)?;
                                self.publish_authority(
                                    name.clone(),
                                    FactAuthority::kernel(
                                        name,
                                        KernelConstructionDescriptor::CheckedStructureLaw(code),
                                    ),
                                );
                                Ok(())
                            };
                        publish_reused(format!("{marker}aggregateexact"), agg_exact_f.clone(), 1)?;
                        for (f, ap_f) in fields.iter().zip(agg_projs.iter()) {
                            publish_reused(
                                format!("{marker}aggregateprojection_{f}"),
                                ap_f.clone(),
                                0,
                            )?;
                        }
                        publish_reused(format!("{marker}reductmembership"), rm_f, 10)?;
                        publish_reused(
                            format!("{marker}reductexact"),
                            re_f,
                            REDUCT_EXACT_OR_SELECTOR_DISTINCT,
                        )?;
                        publish_reused(format!("{marker}reductidentity"), ri_f, 9)?;
                        for (f, rp_f) in fields.iter().zip(reduct_projs.iter()) {
                            publish_reused(
                                format!("{marker}reductprojection_{f}"),
                                rp_f.clone(),
                                6,
                            )?;
                        }
                        let ext_name = format!("{marker}projectionextensionality");
                        publish_reused(ext_name.clone(), ext_f, 5)?;
                        self.struct_ext_laws.insert(pred_id, ext_name.clone());
                        return Ok((agg_exact_f, agg_projs, reduct_projs, ext_name));
                    }
                }
            }
        }

        let gt = self.closure.global_typing();
        let root = ProofContext::root(self.foundation.clone(), gt);

        let pc_p = prove_aggregate_pair_coded(&root, &sels).map_err(CheckingError::RecordProof)?;
        let pc_f =
            replay_checked_proof(&root, &[], &pc_p).map_err(CheckingError::KernelReplayFailed)?;

        let sc_p =
            prove_aggregate_selector_closed(&root, &sels).map_err(CheckingError::RecordProof)?;
        let sc_f =
            replay_checked_proof(&root, &[], &sc_p).map_err(CheckingError::KernelReplayFailed)?;

        let mut entry_fs = Vec::with_capacity(k);
        let mut vu_fs = Vec::with_capacity(k);
        for i in 0..k {
            let ep = prove_aggregate_entry(&root, &sels, i).map_err(CheckingError::RecordProof)?;
            entry_fs.push(
                replay_checked_proof(&root, &[], &ep).map_err(CheckingError::KernelReplayFailed)?,
            );

            let mut dimp_facts = Vec::with_capacity(k.saturating_sub(1));
            let mut dimp_meta = Vec::with_capacity(k.saturating_sub(1));
            for j in 0..k {
                if i == j {
                    continue;
                }
                let (fact, rev) = self
                    .structures
                    .get_selector_distinct(field_res[i].selector_id, field_res[j].selector_id)
                    .expect("selector distinctness precomputed");
                let ix = felix_kernel::ImportIx(dimp_facts.len());
                dimp_facts.push(fact.clone());
                dimp_meta.push((j, rev, ix));
            }
            let dimps: Vec<(usize, bool, crate::kernel_helpers::ProofImport<'_>)> = dimp_meta
                .iter()
                .map(|(j, rev, ix)| (*j, *rev, (*ix, &dimp_facts[ix.0])))
                .collect();
            let vup = prove_aggregate_value_unique(&root, &sels, i, &dimps)
                .map_err(CheckingError::RecordProof)?;
            vu_fs.push(
                replay_checked_proof(&root, &dimp_facts, &vup)
                    .map_err(CheckingError::KernelReplayFailed)?,
            );
        }

        let mut func_imports = vec![pc_f, sc_f.clone()];
        func_imports.extend(vu_fs);
        let vu_refs: Vec<crate::kernel_helpers::ProofImport<'_>> = (0..k)
            .map(|i| (felix_kernel::ImportIx(2 + i), &func_imports[2 + i]))
            .collect();
        let af_p = prove_aggregate_functional(
            &root,
            &sels,
            (felix_kernel::ImportIx(0), &func_imports[0]),
            (felix_kernel::ImportIx(1), &func_imports[1]),
            &vu_refs,
        )
        .map_err(CheckingError::RecordProof)?;
        let af_f = replay_checked_proof(&root, &func_imports, &af_p)
            .map_err(CheckingError::KernelReplayFailed)?;

        let mut exact_imports = vec![af_f.clone(), sc_f];
        exact_imports.extend(entry_fs.iter().cloned());
        let entry_refs: Vec<crate::kernel_helpers::ProofImport<'_>> = (0..k)
            .map(|i| (felix_kernel::ImportIx(2 + i), &exact_imports[2 + i]))
            .collect();
        let ae_p = prove_aggregate_exact(
            &root,
            &sels,
            (felix_kernel::ImportIx(0), &exact_imports[0]),
            &entry_refs,
            (felix_kernel::ImportIx(1), &exact_imports[1]),
        )
        .map_err(CheckingError::RecordProof)?;
        let agg_exact_f = self.commit_replayed_kernel_fact(
            format!("{marker}aggregateexact"),
            &exact_imports,
            &ae_p,
            KernelConstructionDescriptor::CheckedStructureLaw(1),
        )?;

        let mut agg_projs = Vec::with_capacity(k);
        for i in 0..k {
            let ap_imports = vec![
                field_res[i].projection_entry.clone(),
                af_f.clone(),
                entry_fs[i].clone(),
            ];
            let ap_p = prove_aggregate_projection(
                &root,
                &sels,
                i,
                (felix_kernel::ImportIx(0), &ap_imports[0]),
                (felix_kernel::ImportIx(1), &ap_imports[1]),
                (felix_kernel::ImportIx(2), &ap_imports[2]),
            )
            .map_err(CheckingError::RecordProof)?;
            let ap_f = self.commit_replayed_kernel_fact(
                format!("{marker}aggregateprojection_{}", fields[i]),
                &ap_imports,
                &ap_p,
                KernelConstructionDescriptor::CheckedStructureLaw(0),
            )?;
            agg_projs.push(ap_f);
        }

        let rm_p = prove_reduct_membership(&root, &sels).map_err(CheckingError::RecordProof)?;
        let rm_f = self.commit_replayed_kernel_fact(
            format!("{marker}reductmembership"),
            &[],
            &rm_p,
            KernelConstructionDescriptor::CheckedStructureLaw(10),
        )?;

        let re_p = prove_reduct_exact(&root, &sels, (felix_kernel::ImportIx(0), &rm_f))
            .map_err(CheckingError::RecordProof)?;
        self.commit_replayed_kernel_fact(
            format!("{marker}reductexact"),
            std::slice::from_ref(&rm_f),
            &re_p,
            KernelConstructionDescriptor::CheckedStructureLaw(REDUCT_EXACT_OR_SELECTOR_DISTINCT),
        )?;

        let ri_p = prove_reduct_identity(&root, &sels, (felix_kernel::ImportIx(0), &rm_f))
            .map_err(CheckingError::RecordProof)?;
        self.commit_replayed_kernel_fact(
            format!("{marker}reductidentity"),
            std::slice::from_ref(&rm_f),
            &ri_p,
            KernelConstructionDescriptor::CheckedStructureLaw(9),
        )?;

        let mut reduct_projs = Vec::with_capacity(k);
        for i in 0..k {
            let rp_imports = vec![field_res[i].projection_mem.clone(), rm_f.clone()];
            let rp_p = prove_reduct_projection(
                &root,
                &sels,
                i,
                projs[i],
                (felix_kernel::ImportIx(0), &rp_imports[0]),
                (felix_kernel::ImportIx(1), &rp_imports[1]),
            )
            .map_err(CheckingError::RecordProof)?;
            let rp_f = self.commit_replayed_kernel_fact(
                format!("{marker}reductprojection_{}", fields[i]),
                &rp_imports,
                &rp_p,
                KernelConstructionDescriptor::CheckedStructureLaw(6),
            )?;
            reduct_projs.push(rp_f);
        }

        let ext_imports: Vec<FrozenCheckedCore<GlobalId>> = field_res
            .iter()
            .map(|r| r.projection_agree.clone())
            .collect();
        let pa_refs: Vec<crate::kernel_helpers::ProofImport<'_>> = (0..k)
            .map(|i| (felix_kernel::ImportIx(i), &ext_imports[i]))
            .collect();
        let ext_p = prove_projection_extensionality(&root, &sels, &projs, &pa_refs)
            .map_err(CheckingError::RecordProof)?;
        let ext_name = format!("{marker}projectionextensionality");
        self.commit_replayed_kernel_fact(
            ext_name.clone(),
            &ext_imports,
            &ext_p,
            KernelConstructionDescriptor::CheckedStructureLaw(5),
        )?;
        self.struct_ext_laws.insert(pred_id, ext_name.clone());
        self.structures.register_ext_for_selectors(
            sels,
            marker.to_string(),
            ext_name.clone(),
            projs,
        );

        Ok((agg_exact_f, agg_projs, reduct_projs, ext_name))
    }

    /// Install the two builtin structures (`record` and `onesorted_structure`)
    /// with kernel-replayed record laws (`Felix.Checking.Structure.Builtin`).
    pub(super) fn install_builtin_structures(&mut self) -> Result<(), CheckingError> {
        let carrier_key = FieldKey::new(BUILTIN_MODULE_ID, "onesorted_structure", "carrier");
        let carrier_res = self.ensure_field_resources(&carrier_key)?;

        // 1. `record` (0 fields): `record(S) := recordOpenShape([], S)`
        let rec_body = record_open_shape(&[], CanonicalTerm::Bound(0));
        let rec_lam = CanonicalTerm::lam(CoreType::Set, rec_body.clone());
        let rec_ty = CoreType::arrow(CoreType::Set, CoreType::Prop);
        let gt0 = self.closure.global_typing();
        let rec_frozen = check_canonical_core(&gt0, &rec_lam)
            .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
        let rec_id =
            self.register_global("record".to_string(), rec_ty.clone(), Some(rec_frozen))?;
        let gt1 = self.closure.global_typing();
        let rec_def = check_canonical_core(
            &gt1,
            &CanonicalTerm::definition_equation_target(rec_id, &rec_ty, &rec_lam),
        )
        .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
        self.definition_facts
            .insert(rec_id, ("record".to_string(), rec_def.clone()));
        self.insert_fact_alias("record".to_string(), rec_def.clone())?;
        self.publish_authority(
            "record".to_string(),
            FactAuthority::kernel(
                "record",
                KernelConstructionDescriptor::CheckedDefinitionEquation,
            ),
        );
        let (rec_agg_exact, rec_agg_projs, rec_red_projs, rec_ext) =
            self.install_structure_record_laws("record", &[], &BTreeMap::new(), rec_id)?;
        let root1 = ProofContext::root(self.foundation.clone(), self.closure.global_typing());
        let rec_shape_p = prove_predicate_component(
            &root1,
            0,
            rec_id,
            (felix_kernel::ImportIx(0), &rec_def),
            &rec_body,
        )
        .map_err(CheckingError::RecordProof)?;
        self.commit_replayed_kernel_fact(
            "recordshape".to_string(),
            std::slice::from_ref(&rec_def),
            &rec_shape_p,
            KernelConstructionDescriptor::CheckedStructureLaw(7),
        )?;
        self.structures.register_schema(StructureSchema {
            marker: "record".to_string(),
            fields: Vec::new(),
            positional_fields: Vec::new(),
            field_owners: BTreeMap::new(),
            parents: Vec::new(),
            param_count: 0,
            pred_id: Some(rec_id),
            pred_def: Some(rec_def.clone()),
            requirements: Vec::new(),
            admissibility_count: 0,
            agg_exact: Some(rec_agg_exact),
            agg_projs: rec_agg_projs,
            reduct_projs: rec_red_projs,
            ext_law_name: Some(rec_ext),
        });

        // 2. `onesorted_structure` (1 field: `carrier`): `onesorted_structure(S) := recordOpenShape([sel_carrier], S)`
        let os_sels = [CanonicalTerm::Global(carrier_res.selector_id)];
        let os_body = record_open_shape(&os_sels, CanonicalTerm::Bound(0));
        let os_lam = CanonicalTerm::lam(CoreType::Set, os_body.clone());
        let os_ty = CoreType::arrow(CoreType::Set, CoreType::Prop);
        let gt2 = self.closure.global_typing();
        let os_frozen = check_canonical_core(&gt2, &os_lam)
            .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
        let os_id = self.register_global(
            "onesorted_structure".to_string(),
            os_ty.clone(),
            Some(os_frozen),
        )?;
        let gt3 = self.closure.global_typing();
        let os_def = check_canonical_core(
            &gt3,
            &CanonicalTerm::definition_equation_target(os_id, &os_ty, &os_lam),
        )
        .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
        self.definition_facts
            .insert(os_id, ("onesorted_structure".to_string(), os_def.clone()));
        self.insert_fact_alias("onesorted_structure".to_string(), os_def.clone())?;
        self.publish_authority(
            "onesorted_structure".to_string(),
            FactAuthority::kernel(
                "onesorted_structure",
                KernelConstructionDescriptor::CheckedDefinitionEquation,
            ),
        );
        let os_fields = vec!["carrier".to_string()];
        let mut os_owners = BTreeMap::new();
        os_owners.insert(
            "carrier".to_string(),
            (BUILTIN_MODULE_ID, "onesorted_structure".to_string()),
        );
        let (os_agg_exact, os_agg_projs, os_red_projs, os_ext) = self
            .install_structure_record_laws("onesorted_structure", &os_fields, &os_owners, os_id)?;
        let root3 = ProofContext::root(self.foundation.clone(), self.closure.global_typing());
        let os_shape_p = prove_predicate_component(
            &root3,
            0,
            os_id,
            (felix_kernel::ImportIx(0), &os_def),
            &os_body,
        )
        .map_err(CheckingError::RecordProof)?;
        self.commit_replayed_kernel_fact(
            "onesorted_structureshape".to_string(),
            std::slice::from_ref(&os_def),
            &os_shape_p,
            KernelConstructionDescriptor::CheckedStructureLaw(7),
        )?;
        let os_parent_p = prove_parent_inheritance(
            &root3,
            0,
            os_id,
            (felix_kernel::ImportIx(0), &os_def),
            rec_id,
            (felix_kernel::ImportIx(1), &rec_def),
            &[],
        )
        .map_err(CheckingError::RecordProof)?;
        let os_parent_f = self.commit_replayed_kernel_fact(
            "onesorted_structureparent_0".to_string(),
            &[os_def.clone(), rec_def],
            &os_parent_p,
            KernelConstructionDescriptor::CheckedStructureLaw(11),
        )?;
        let (os_pg, os_cg) = split_premise_and_conclusion_globals(os_parent_f.term());
        self.notions.classify_and_register_definition(
            "onesorted_structureparent_0".to_string(),
            os_parent_f.clone(),
        );
        self.push_classification(
            "onesorted_structureparent_0".to_string(),
            os_pg,
            os_cg,
            os_parent_f.clone(),
        );
        self.struct_parent_laws.entry(os_id).or_default().push((
            self.current_module,
            "onesorted_structureparent_0".to_string(),
            rec_id,
            os_parent_f,
        ));
        self.structures.register_schema(StructureSchema {
            marker: "onesorted_structure".to_string(),
            positional_fields: os_fields.clone(),
            fields: os_fields,
            field_owners: os_owners,
            parents: vec!["record".to_string()],
            param_count: 0,
            pred_id: Some(os_id),
            pred_def: Some(os_def),
            requirements: Vec::new(),
            admissibility_count: 0,
            agg_exact: Some(os_agg_exact),
            agg_projs: os_agg_projs,
            reduct_projs: os_red_projs,
            ext_law_name: Some(os_ext),
        });
        Ok(())
    }

    /// Attempt a direct kernel-replayed structure extensionality proof for `X = Y`
    /// using `{M}projectionextensionality`, requiring checked exact-record shapes
    /// and stored field projection equalities in `ctx.hypotheses()` (normalizing
    /// ONLY via active `Proof::Define` local aliases, never ordinary `Assume` equalities).
    pub(super) fn try_prove_structure_ext_in_kernel(
        &self,
        ctx: &ProofContext<GlobalId>,
        goal: &ScopedCheckedCore<GlobalId>,
        auto_imports: &mut ProofImports,
    ) -> Option<BuiltProof<GlobalId>> {
        let CanonicalTerm::Eq(CoreType::Set, lhs, rhs) = goal.term() else {
            return None;
        };
        let aliases = self.active_local_aliases(ctx);
        let norm_lhs = Self::normalize_term_via_aliases_budgeted(lhs, &aliases)?;
        let norm_rhs = Self::normalize_term_via_aliases_budgeted(rhs, &aliases)?;

        let conj_proofs = Self::collect_conjunct_proofs(ctx);
        let mut x_shapes: Vec<(CanonicalTerm<GlobalId>, Vec<GlobalId>, BuiltProof<GlobalId>)> =
            Vec::new();
        let mut y_shapes: Vec<(CanonicalTerm<GlobalId>, Vec<GlobalId>, BuiltProof<GlobalId>)> =
            Vec::new();
        for p in &conj_proofs {
            if let Some((subj, sels)) =
                record_proofs::recognize_record_exact_global_shape(p.statement().term())
            {
                let Some(norm_subj) = Self::normalize_term_via_aliases_budgeted(&subj, &aliases)
                else {
                    continue;
                };
                if norm_subj == norm_lhs {
                    x_shapes.push((subj.clone(), sels.clone(), p.clone()));
                }
                if norm_subj == norm_rhs {
                    y_shapes.push((subj, sels, p.clone()));
                }
            }
        }
        let (x_subj, matching_sels, x_raw_p, y_subj, y_raw_p) =
            x_shapes.into_iter().find_map(|(xs, sels, xp)| {
                y_shapes
                    .iter()
                    .find(|(_, ysels, _)| ysels == &sels)
                    .map(|(ys, _, yp)| (xs, sels, xp, ys.clone(), yp.clone()))
            })?;
        let (_, ext_name, projs) = self.structures.lookup_ext_by_selectors(&matching_sels)?;
        let ext_fact = self.facts.get(ext_name)?;
        let sel_terms: Vec<CanonicalTerm<GlobalId>> = matching_sels
            .iter()
            .copied()
            .map(CanonicalTerm::Global)
            .collect();
        let exact_x = if x_subj == **lhs {
            x_raw_p
        } else {
            let eq_x = Self::prove_alias_eq(ctx, &x_subj, lhs, &aliases)?;
            let pred_body = record_proofs::record_exact_shape(&sel_terms, CanonicalTerm::Bound(0));
            Self::rewrite_unary_set_pred(ctx, pred_body, x_raw_p, eq_x)?
        };
        let exact_y = if y_subj == **rhs {
            y_raw_p
        } else {
            let eq_y = Self::prove_alias_eq(ctx, &y_subj, rhs, &aliases)?;
            let pred_body = record_proofs::record_exact_shape(&sel_terms, CanonicalTerm::Bound(0));
            Self::rewrite_unary_set_pred(ctx, pred_body, y_raw_p, eq_y)?
        };
        let mut field_eq_proofs = Vec::with_capacity(projs.len());
        // Haskell `Proof.hs:6676-6723, 6965-6972` (`R17-G6-P2-5`): require an explicit
        // directional field equality hypothesis `proj(lhs) = proj(rhs)` (modulo local
        // `Define` aliases); never synthesize reflexive field equalities or flip reversed
        // equalities via `eq_sym`.
        for pid in projs {
            let want_l = CanonicalTerm::app(CanonicalTerm::Global(*pid), (**lhs).clone());
            let want_r = CanonicalTerm::app(CanonicalTerm::Global(*pid), (**rhs).clone());
            let norm_wl = Self::normalize_term_via_aliases_budgeted(&want_l, &aliases)?;
            let norm_wr = Self::normalize_term_via_aliases_budgeted(&want_r, &aliases)?;
            let mut found_p: Option<BuiltProof<GlobalId>> = None;
            for p in &conj_proofs {
                let CanonicalTerm::Eq(CoreType::Set, a, b) = p.statement().term() else {
                    continue;
                };
                let Some(norm_a) = Self::normalize_term_via_aliases_budgeted(a, &aliases) else {
                    continue;
                };
                let Some(norm_b) = Self::normalize_term_via_aliases_budgeted(b, &aliases) else {
                    continue;
                };
                if norm_a == norm_wl && norm_b == norm_wr {
                    let p_la = Self::prove_alias_eq(ctx, &want_l, a, &aliases)?;
                    let p_br = Self::prove_alias_eq(ctx, b, &want_r, &aliases)?;
                    let p1 = Self::compose_equality_pair(ctx, p_la, p.clone()).ok()?;
                    found_p = Self::compose_equality_pair(ctx, p1, p_br).ok();
                    break;
                }
            }
            field_eq_proofs.push(found_p?);
        }
        let field_conj = crate::kernel_helpers::build_left_conj(ctx, field_eq_proofs).ok()?;
        let ix = auto_imports.intern(self.selected_fact(ext_name, ext_fact));
        let ext_inst = crate::kernel_helpers::use_import(
            ctx,
            (ix, ext_fact),
            &[(**lhs).clone(), (**rhs).clone()],
        )
        .ok()?;
        crate::kernel_helpers::apply_premises(ext_inst, vec![exact_x, exact_y, field_conj]).ok()
    }

    /// Wrap an unconditional kernel-proved realization law `∀head_vars. Body` with
    /// the construction's outer `public_vars` and curried `header_guard_count` header
    /// implications (`Instance.hs:887-905`), replaying the wrapped proof in `felix-kernel`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn commit_realization_scoped_law(
        &mut self,
        root: &ProofContext<GlobalId>,
        real: &PendingRealization,
        name: String,
        uncond_imports: &[FrozenCheckedCore<GlobalId>],
        uncond_proof: &BuiltProof<GlobalId>,
        descriptor: KernelConstructionDescriptor,
    ) -> Result<FrozenCheckedCore<GlobalId>, CheckingError> {
        if real.header_guard_count == 0 && real.public_vars == real.head_vars {
            return self.commit_replayed_kernel_fact(
                name,
                uncond_imports,
                uncond_proof,
                descriptor,
            );
        }
        let uncond_frozen = replay_checked_proof(root, uncond_imports, uncond_proof)
            .map_err(CheckingError::KernelReplayFailed)?;
        let n_pub = real.public_vars.len();
        let mut head_indices = Vec::with_capacity(real.head_vars.len());
        for hv in &real.head_vars {
            let Some(pos) = real.public_vars.iter().position(|v| v == hv) else {
                return self.commit_replayed_kernel_fact(
                    name,
                    uncond_imports,
                    uncond_proof,
                    descriptor,
                );
            };
            head_indices.push(n_pub - 1 - pos);
        }
        let mut cur = real.public_goal.term();
        for _ in 0..n_pub {
            let CanonicalTerm::Forall(CoreType::Set, body) = cur else {
                return self.commit_replayed_kernel_fact(
                    name,
                    uncond_imports,
                    uncond_proof,
                    descriptor,
                );
            };
            cur = body.as_ref();
        }
        let mut guards: Vec<CanonicalTerm<GlobalId>> = Vec::with_capacity(real.header_guard_count);
        for _ in 0..real.header_guard_count {
            let CanonicalTerm::Imp(g, rest) = cur else {
                return self.commit_replayed_kernel_fact(
                    name,
                    uncond_imports,
                    uncond_proof,
                    descriptor,
                );
            };
            guards.push(g.as_ref().clone());
            cur = rest.as_ref();
        }
        fn wrap_guards(
            ctx: &ProofContext<GlobalId>,
            guards: &[CanonicalTerm<GlobalId>],
            uncond_frozen: &FrozenCheckedCore<GlobalId>,
            head_indices: &[usize],
        ) -> Result<BuiltProof<GlobalId>, String> {
            if let Some((first, rest)) = guards.split_first() {
                let g_sc = ctx
                    .scoped_term(first)
                    .map_err(|e| format!("guard scope error: {e:?}"))?;
                let ext = ctx.extend_hypothesis(g_sc.clone());
                let body = wrap_guards(&ext, rest, uncond_frozen, head_indices)?;
                implication_introduction_proof(g_sc, body)
                    .map_err(|e| format!("imp_intro error: {e:?}"))
            } else {
                let mut pf =
                    felix_kernel::imported_proof(ctx, felix_kernel::ImportIx(0), uncond_frozen);
                for &idx in head_indices {
                    let arg = ctx
                        .scoped_term(&CanonicalTerm::Bound(idx))
                        .map_err(|e| format!("arg scope error: {e:?}"))?;
                    pf = forall_elimination_proof(pf, arg)
                        .map_err(|e| format!("forall_elim error: {e:?}"))?;
                }
                Ok(pf)
            }
        }
        let wrapped_p = crate::kernel_helpers::introduce_set_foralls(root, n_pub, |pctx| {
            wrap_guards(pctx, &guards, &uncond_frozen, &head_indices)
        })
        .map_err(CheckingError::RecordProof)?;
        self.commit_replayed_kernel_fact_with_provenance(
            name,
            std::slice::from_ref(&uncond_frozen),
            uncond_imports,
            &wrapped_p,
            descriptor,
        )
    }

    /// Commit kernel-derived `{marker}shape`, `{marker}projection_*`, and public
    /// structure theorem `{marker}` after the source proof of a `Block::Construction`
    /// or `Block::Instance` has succeeded.
    pub(super) fn commit_verified_realization(
        &mut self,
        real: PendingRealization,
        proved_math_goal: &FrozenCheckedCore<GlobalId>,
        is_omitted: bool,
        proof_safety: crate::authority::AuthoritySafety,
    ) -> Result<(), CheckingError> {
        let Some(schema) = self.structures.get(&real.struct_marker).cloned() else {
            return Err(CheckingError::UnknownReference(real.struct_marker));
        };
        let Some(pred_id) = schema.pred_id else {
            return Err(CheckingError::RecordProof(format!(
                "structure `{}` has no predicate ID",
                real.struct_marker
            )));
        };
        let Some(pred_def) = schema.pred_def.clone() else {
            return Err(CheckingError::RecordProof(format!(
                "structure `{}` has no defining equation",
                real.struct_marker
            )));
        };
        let sels = self
            .structures
            .schema_selectors(&real.struct_marker)
            .ok_or_else(|| CheckingError::UnknownReference(real.struct_marker.clone()))?;
        let projs = self
            .structures
            .schema_projections(&real.struct_marker)
            .ok_or_else(|| CheckingError::UnknownReference(real.struct_marker.clone()))?;

        let gt = self.closure.global_typing();
        let root = ProofContext::root(self.foundation.clone(), gt);

        // Facts are journaled by the enclosing source-proof transaction. Keep
        // inference indices private until every generated law has succeeded too.
        let mut projection_laws = Vec::new();

        // 1. Kernel-replayed `{marker}shape` and `{marker}projection_{field}` when body is an aggregate
        //    (using `agg_struct_marker` so an instance of a parent structure built from a richer
        //    child aggregate still exports all child field projections, e.g. `exact-structure-instance.tex:82`).
        if let Some(ref agg_marker) = real.agg_struct_marker {
            if let (Some(agg_schema), Some(agg_sels), Some(agg_projs_ids)) = (
                self.structures.get(agg_marker).cloned(),
                self.structures.schema_selectors(agg_marker),
                self.structures.schema_projections(agg_marker),
            ) {
                if let (Some(entries), Some(agg_exact)) = (
                    recognize_record_aggregate(&real.body_term),
                    agg_schema.agg_exact.as_ref(),
                ) {
                    if entries.len() == agg_sels.len()
                        && entries
                            .iter()
                            .zip(agg_sels.iter())
                            .all(|((s, _), exp)| s == exp)
                    {
                        let field_vals: Vec<CanonicalTerm<GlobalId>> =
                            entries.into_iter().map(|(_, v)| v).collect();
                        if !real.marker.is_empty() {
                            let shape_p = prove_named_exact_shape(
                                &root,
                                real.arity,
                                &agg_sels,
                                (felix_kernel::ImportIx(0), &real.head_def),
                                (felix_kernel::ImportIx(1), agg_exact),
                                &field_vals,
                            )
                            .map_err(CheckingError::RecordProof)?;
                            self.commit_realization_scoped_law(
                                &root,
                                &real,
                                format!("{}shape", real.marker),
                                &[real.head_def.clone(), agg_exact.clone()],
                                &shape_p,
                                KernelConstructionDescriptor::CheckedStructureLaw(7),
                            )?;
                            for (idx, field_name) in agg_schema.fields.iter().enumerate() {
                                if let Some(agg_proj) = agg_schema.agg_projs.get(idx) {
                                    let proj_p = prove_named_aggregate_projection(
                                        &root,
                                        real.arity,
                                        agg_projs_ids[idx],
                                        (felix_kernel::ImportIx(0), &real.head_def),
                                        (felix_kernel::ImportIx(1), agg_proj),
                                        &field_vals,
                                    )
                                    .map_err(CheckingError::RecordProof)?;
                                    let proj_name =
                                        format!("{}projection_{}", real.marker, field_name);
                                    let proj_frozen = self.commit_realization_scoped_law(
                                        &root,
                                        &real,
                                        proj_name.clone(),
                                        &[real.head_def.clone(), agg_proj.clone()],
                                        &proj_p,
                                        KernelConstructionDescriptor::CheckedStructureLaw(4),
                                    )?;
                                    projection_laws.push((
                                        agg_projs_ids[idx],
                                        proj_name,
                                        proj_frozen,
                                    ));
                                }
                            }
                        }
                    }
                }
            }
        } else if let Some(ref base_term) = real.was_reduct_base {
            if !real.marker.is_empty() {
                for (idx, field_name) in schema.fields.iter().enumerate() {
                    if let Some(red_proj) = schema.reduct_projs.get(idx) {
                        let proj_p = prove_named_reduct_projection(
                            &root,
                            real.arity,
                            projs[idx],
                            (felix_kernel::ImportIx(0), &real.head_def),
                            (felix_kernel::ImportIx(1), red_proj),
                            base_term,
                        )
                        .map_err(CheckingError::RecordProof)?;
                        let proj_name = format!("{}projection_{}", real.marker, field_name);
                        let proj_frozen = self.commit_realization_scoped_law(
                            &root,
                            &real,
                            proj_name.clone(),
                            &[real.head_def.clone(), red_proj.clone()],
                            &proj_p,
                            KernelConstructionDescriptor::CheckedStructureLaw(4),
                        )?;
                        projection_laws.push((projs[idx], proj_name, proj_frozen));
                    }
                }
            }
        }

        // 2. Kernel-replayed public structure theorem `{marker}`: `∀vars. hyps → M(head(p), args)`
        let mut pub_imports = vec![
            proved_math_goal.clone(),
            real.head_def.clone(),
            pred_def.clone(),
        ];
        let agg_exact_arg = if real.was_aggregate {
            schema.agg_exact.as_ref().map(|ae| {
                let ix = felix_kernel::ImportIx(pub_imports.len());
                pub_imports.push(ae.clone());
                (ix, ae)
            })
        } else {
            None
        };
        let pub_proof = prove_realization_public_theorem(
            &root,
            real.public_goal.term(),
            pred_id,
            real.head_id,
            (felix_kernel::ImportIx(0), &pub_imports[0]),
            (felix_kernel::ImportIx(1), &pub_imports[1]),
            (felix_kernel::ImportIx(2), &pub_imports[2]),
            agg_exact_arg.map(|(ix, _)| ((ix, &pub_imports[ix.0]), sels.as_slice())),
        )
        .map_err(CheckingError::RecordProof)?;
        let replayed_pub = replay_checked_proof(&root, &pub_imports, &pub_proof)
            .map_err(CheckingError::KernelReplayFailed)?;
        self.note_imports_safety(&pub_imports);
        let proof_safety = proof_safety.combine(self.imports_safety(&pub_imports));
        self.record_replayed_fact_dependencies(&replayed_pub, &pub_imports);

        let pub_name = if real.marker.is_empty() {
            let base = self.anonymous_global_name("construction_struct", real.head_id);
            if self.facts.contains_key(&base) {
                self.allocate_anonymous_authority_key(&base)
            } else {
                base
            }
        } else {
            real.marker.clone()
        };
        self.insert_fact_alias(pub_name.clone(), replayed_pub.clone())?;
        let auth = if is_omitted {
            FactAuthority::omitted(pub_name.clone(), proof_safety)
        } else {
            FactAuthority::source_proof(
                pub_name.clone(),
                proof_safety,
                self.source_proof_request_ids(),
            )
        };
        self.publish_authority(pub_name.clone(), auth);
        // No fallible work remains after publication to these inference indices.
        if let Some(audit) = &mut self.current_proof_requests {
            audit.published_facts.insert(replayed_pub.clone());
        }
        let (pg, cg) = split_premise_and_conclusion_globals(replayed_pub.term());
        self.notions
            .classify_and_register(pub_name.clone(), replayed_pub.clone());
        self.push_classification(pub_name.clone(), pg, cg, replayed_pub.clone());
        self.struct_construction_laws
            .insert(real.head_id, (pub_name, replayed_pub));
        for (projection, name, fact) in projection_laws {
            self.struct_construction_proj_laws
                .entry((real.head_id, projection))
                .or_default()
                .push((self.current_module, name, fact));
        }
        Ok(())
    }

    pub(super) fn unfold_realization_goal(
        &self,
        term: &CanonicalTerm<GlobalId>,
        pred_id: GlobalId,
        strip_open_shape: bool,
        schema_sels: Option<&[GlobalId]>,
    ) -> CanonicalTerm<GlobalId> {
        match term {
            CanonicalTerm::Forall(ty, body) => CanonicalTerm::forall(
                ty.clone(),
                self.unfold_realization_goal(body, pred_id, strip_open_shape, schema_sels),
            ),
            CanonicalTerm::Imp(prem, concl) => CanonicalTerm::imp(
                (**prem).clone(),
                self.unfold_realization_goal(concl, pred_id, strip_open_shape, schema_sels),
            ),
            _ => {
                let Some(info) = self.closure.lookup_id(pred_id) else {
                    return term.clone();
                };
                let Some(def) = &info.definition else {
                    return term.clone();
                };
                // Extract the subject term from `M(subj, args...)` to identify its `recordOpenShape`.
                let (head, args) = term.application_spine();
                let subj_opt = if *head == CanonicalTerm::Global(pred_id) {
                    args.first().map(|t| (*t).clone())
                } else {
                    None
                };
                let unfolded = unfold_global_in_term(term, pred_id, def.term());
                if strip_open_shape {
                    if let (Some(subj), Some(sels)) = (subj_opt, schema_sels) {
                        let sel_terms: Vec<CanonicalTerm<GlobalId>> =
                            sels.iter().copied().map(CanonicalTerm::Global).collect();
                        let open_shape = record_open_shape(&sel_terms, subj);
                        let mut shape_parts = Vec::new();
                        flatten_conjunction(&open_shape, &mut shape_parts);
                        let mut parts = Vec::new();
                        flatten_conjunction(&unfolded, &mut parts);
                        let filtered: Vec<CanonicalTerm<GlobalId>> = parts
                            .into_iter()
                            .filter(|p| !shape_parts.contains(p))
                            .collect();
                        return CanonicalTerm::conjunction(filtered);
                    }
                }
                unfolded
            }
        }
    }

    pub(super) fn collect_transitive_struct_parents(
        &self,
        seed_gids: &[GlobalId],
    ) -> Vec<(String, FrozenCheckedCore<GlobalId>)> {
        let mut out = Vec::new();
        let mut visited = std::collections::BTreeSet::new();
        let mut queue: Vec<GlobalId> = seed_gids.to_vec();
        while let Some(gid) = queue.pop() {
            if !visited.insert(gid) {
                continue;
            }
            if let Some(parents) = self.struct_parent_laws.get(&gid) {
                for (owner, name, parent_gid, fact) in self.search_order.rows(parents, |row| row.0)
                {
                    if !self.is_module_visible(*owner) {
                        continue;
                    }
                    out.push((name.clone(), fact.clone()));
                    queue.push(*parent_gid);
                }
            }
            if let Some(adms) = self.struct_admissibility_laws.get(&gid) {
                for (owner, name, param_pred_gid, fact) in self.search_order.rows(adms, |row| row.0)
                {
                    if !self.is_module_visible(*owner) {
                        continue;
                    }
                    out.push((name.clone(), fact.clone()));
                    queue.push(*param_pred_gid);
                }
            }
        }
        out
    }

    /// Collect transitive forward predicate definition views (`P → Q₁ → ... → T`)
    /// starting from `start_gids` whose endpoint `T` lies in `target_gids` (up to 4 hops).
    pub(super) fn collect_relevant_pred_forward_views(
        &self,
        start_gids: &[GlobalId],
        target_gids: &[GlobalId],
    ) -> Vec<(String, FrozenCheckedCore<GlobalId>)> {
        if self.pred_forward_views.is_empty() {
            return Vec::new();
        }
        let target_set: std::collections::BTreeSet<GlobalId> =
            target_gids.iter().copied().collect();
        let mut depth_map: BTreeMap<GlobalId, usize> = BTreeMap::new();
        let mut pred_edge: BTreeMap<GlobalId, GlobalId> = BTreeMap::new();
        let mut bfs: std::collections::VecDeque<(GlobalId, usize)> =
            std::collections::VecDeque::new();
        for &g in start_gids {
            if depth_map.insert(g, 0).is_none() {
                bfs.push_back((g, 0));
            }
        }
        let mut hit_edges: std::collections::BTreeSet<(GlobalId, GlobalId)> =
            std::collections::BTreeSet::new();
        while let Some((cur, d)) = bfs.pop_front() {
            if d >= 4 {
                continue;
            }
            let Some(views) = self.pred_forward_views.get(&cur) else {
                continue;
            };
            for (owner, _, next_gid, _) in self.search_order.rows(views, |row| row.0) {
                if !self.is_module_visible(*owner) {
                    continue;
                }
                if target_set.contains(next_gid) {
                    hit_edges.insert((cur, *next_gid));
                    let mut back = cur;
                    while let Some(&prev) = pred_edge.get(&back) {
                        hit_edges.insert((prev, back));
                        back = prev;
                    }
                }
                if !depth_map.contains_key(next_gid) {
                    depth_map.insert(*next_gid, d + 1);
                    pred_edge.insert(*next_gid, cur);
                    bfs.push_back((*next_gid, d + 1));
                }
            }
        }
        let mut out = Vec::new();
        let mut edges: Vec<_> = hit_edges.into_iter().collect();
        edges.sort_unstable_by_key(|&(src, dst)| {
            (self.search_order.global(src), self.search_order.global(dst))
        });
        for (src, dst) in edges {
            if let Some(views) = self.pred_forward_views.get(&src) {
                for (owner, vname, vdst, vfact) in self.search_order.rows(views, |row| row.0) {
                    if self.is_module_visible(*owner) && *vdst == dst {
                        out.push((vname.clone(), vfact.clone()));
                    }
                }
            }
        }
        out
    }

    /// Resolve a subject term `subj` through local equalities in `ctx` and
    /// defining equations in `premises` (`∀x_1..x_k. Op(x_1..x_k) = record_aggregate(...)`)
    /// to `(entries, Some(proof_of_subj_eq_agg))` (or `(entries, None)` if `subj` is already
    /// syntactically a `record_aggregate`).
    pub(super) fn resolve_subject_to_aggregate(
        &self,
        ctx: &ProofContext<GlobalId>,
        subj: &CanonicalTerm<GlobalId>,
        premises: &[super::solver::Premise],
        auto_imports: &mut ProofImports,
    ) -> Option<(AggregateFieldList, Option<BuiltProof<GlobalId>>)> {
        let match_premise_def_eq = |term: &CanonicalTerm<GlobalId>,
                                    imports: &mut ProofImports|
         -> Option<(AggregateFieldList, BuiltProof<GlobalId>)> {
            let (head, args) = term.application_spine();
            let CanonicalTerm::Global(op_gid) = head else {
                return None;
            };
            let args_owned: Vec<CanonicalTerm<GlobalId>> = args.into_iter().cloned().collect();
            for premise in premises {
                let fact = &premise.fact;
                let mut f_arity = 0usize;
                let mut cur = fact.term();
                while let CanonicalTerm::Forall(CoreType::Set, body) = cur {
                    f_arity += 1;
                    cur = body;
                }
                if f_arity != args_owned.len() {
                    continue;
                }
                let CanonicalTerm::Eq(CoreType::Set, lhs, rhs) = cur else {
                    continue;
                };
                let (lhs_h, lhs_a) = lhs.application_spine();
                if *lhs_h != CanonicalTerm::Global(*op_gid) || lhs_a.len() != f_arity {
                    continue;
                }
                if record_proofs::recognize_record_aggregate(rhs).is_none() {
                    continue;
                }
                let ix = imports.intern(self.selected_fact(&premise.name, fact));
                let Ok(eq_pf) = crate::kernel_helpers::use_import(ctx, (ix, fact), &args_owned)
                else {
                    continue;
                };
                if let CanonicalTerm::Eq(CoreType::Set, eq_l, eq_r) = eq_pf.statement().term() {
                    if eq_l.as_ref() == term {
                        if let Some(entries) = record_proofs::recognize_record_aggregate(eq_r) {
                            return Some((entries, eq_pf));
                        }
                    }
                }
            }
            None
        };

        // 1. Direct syntactic `record_aggregate(...)`
        if let Some(entries) = record_proofs::recognize_record_aggregate(subj) {
            return Some((entries, None));
        }
        // 2. Direct premise defining equation `Op(args) = record_aggregate(...)`
        if let Some((entries, eq_pf)) = match_premise_def_eq(subj, auto_imports) {
            return Some((entries, Some(eq_pf)));
        }
        // 3. One-step local equality `subj = mid` (or `mid = subj`) in `ctx`
        for i in 0..ctx.hypotheses().len() {
            let Ok(hp) = hypothesis_proof(ctx, HypothesisIx(i)) else {
                continue;
            };
            let eq1_opt = match hp.statement().term() {
                CanonicalTerm::Eq(CoreType::Set, l, r) if l.as_ref() == subj => {
                    let mid = (**r).clone();
                    Some((mid, hp))
                }
                CanonicalTerm::Eq(CoreType::Set, l, r) if r.as_ref() == subj => {
                    let mid = (**l).clone();
                    crate::kernel_helpers::eq_sym(ctx, hp)
                        .ok()
                        .map(|sp| (mid, sp))
                }
                _ => None,
            };
            let Some((mid, eq1)) = eq1_opt else {
                continue;
            };
            if let Some(entries) = record_proofs::recognize_record_aggregate(&mid) {
                return Some((entries, Some(eq1)));
            }
            if let Some((entries, eq2)) = match_premise_def_eq(&mid, auto_imports) {
                if let Ok(eq_full) = crate::kernel_helpers::eq_trans(ctx, eq1, eq2) {
                    return Some((entries, Some(eq_full)));
                }
            }
        }
        None
    }

    /// Derive `recordExactShape(entry_sels, subj)` (and optional ground projection equations
    /// `proj_i(subj) = val_i`) in `felix_kernel` when `subj` resolves to a `record_aggregate`
    /// whose `{S}aggregateexact` is authorized in `premises` (or `include_classifications`).
    #[allow(clippy::type_complexity)]
    pub(super) fn try_derive_aggregate_exact_in_kernel(
        &self,
        ctx: &ProofContext<GlobalId>,
        subj: &CanonicalTerm<GlobalId>,
        include_classifications: bool,
        premises: &[super::solver::Premise],
        auto_imports: &mut ProofImports,
    ) -> Option<(
        BuiltProof<GlobalId>,
        Vec<BuiltProof<GlobalId>>,
        Vec<CanonicalTerm<GlobalId>>,
    )> {
        let saved_auto = auto_imports.len();
        let res = (|| {
            let (entries, eq_opt) =
                self.resolve_subject_to_aggregate(ctx, subj, premises, auto_imports)?;
            let entry_sels: Vec<GlobalId> = entries.iter().map(|(s, _)| *s).collect();
            let field_vals: Vec<CanonicalTerm<GlobalId>> =
                entries.into_iter().map(|(_, v)| v).collect();
            let (schema_marker, _, proj_ids) = self
                .structures
                .lookup_ext_by_selectors(&entry_sels)?
                .clone();
            let schema = self.structures.get(&schema_marker)?;
            let agg_exact = schema.agg_exact.as_ref()?;
            let schema_cited = include_classifications
                || premises.iter().any(|p| {
                    let f = &p.fact;
                    f.term() == agg_exact.term()
                        || schema
                            .pred_def
                            .as_ref()
                            .is_some_and(|pd| f.term() == pd.term())
                });
            if !schema_cited {
                return None;
            }
            let ae_ix = auto_imports.intern_anonymous(agg_exact);
            let pf_exact_agg =
                crate::kernel_helpers::use_import(ctx, (ae_ix, agg_exact), &field_vals).ok()?;
            let sym_eq_opt = match eq_opt {
                Some(eq_pf) => Some(crate::kernel_helpers::eq_sym(ctx, eq_pf).ok()?),
                None => None,
            };
            let pf_exact_subj = if let Some(ref sym_eq) = sym_eq_opt {
                let sel_terms: Vec<CanonicalTerm<GlobalId>> = entry_sels
                    .iter()
                    .copied()
                    .map(CanonicalTerm::Global)
                    .collect();
                let pred = CanonicalTerm::lam(
                    CoreType::Set,
                    record_proofs::record_exact_shape(&sel_terms, CanonicalTerm::Bound(0)),
                );
                crate::kernel_helpers::rewrite(ctx, sym_eq.clone(), &pred, pf_exact_agg).ok()?
            } else {
                pf_exact_agg
            };
            let mut excluded_terms = vec![agg_exact.term().clone()];
            let mut proj_eqs = Vec::new();
            for (idx, agg_proj) in schema.agg_projs.iter().enumerate() {
                if schema_cited || premises.iter().any(|p| p.fact.term() == agg_proj.term()) {
                    let Some(&proj_gid) = proj_ids.get(idx) else {
                        continue;
                    };
                    let Some(val_i) = field_vals.get(idx) else {
                        continue;
                    };
                    let ap_saved = auto_imports.len();
                    let ap_ix = auto_imports.intern_anonymous(agg_proj);
                    if let Ok(pf_proj_agg) =
                        crate::kernel_helpers::use_import(ctx, (ap_ix, agg_proj), &field_vals)
                    {
                        let pf_proj_subj = if let Some(ref sym_eq) = sym_eq_opt {
                            let pred = CanonicalTerm::lam(
                                CoreType::Set,
                                CanonicalTerm::eq_term(
                                    CoreType::Set,
                                    CanonicalTerm::app(
                                        CanonicalTerm::Global(proj_gid),
                                        CanonicalTerm::Bound(0),
                                    ),
                                    felix_core::shift_canonical(1, 0, val_i),
                                ),
                            );
                            crate::kernel_helpers::rewrite(ctx, sym_eq.clone(), &pred, pf_proj_agg)
                                .ok()
                        } else {
                            Some(pf_proj_agg)
                        };
                        if let Some(pf_peq) = pf_proj_subj {
                            proj_eqs.push(pf_peq);
                            excluded_terms.push(agg_proj.term().clone());
                        } else {
                            auto_imports.truncate(ap_saved);
                        }
                    } else {
                        auto_imports.truncate(ap_saved);
                    }
                }
            }
            Some((pf_exact_subj, proj_eqs, excluded_terms))
        })();
        if res.is_none() {
            auto_imports.truncate(saved_auto);
        }
        res
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn try_prove_struct_intro_decomposed(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        goal: &ScopedCheckedCore<GlobalId>,
        refs: Option<&[felix_syntax::Marker]>,
        include_classifications: bool,
        expand_hyp_defs: bool,
        premises: &[super::solver::Premise],
        auto_imports: &mut ProofImports,
    ) -> Result<Option<BuiltProof<GlobalId>>, CheckingError> {
        // Case 0: Double-negated structure goal `¬¬G` (e.g. from classical negation intro):
        // prove `G` if `G` decomposes in the kernel, then wrap as `¬¬G`.
        if let CanonicalTerm::Not(inner_not) = goal.term() {
            if let CanonicalTerm::Not(inner) = inner_not.as_ref() {
                if let Ok(inner_scoped) = ctx.scoped_term(inner) {
                    if let Some(p_inner) = self.try_prove_struct_intro_decomposed(
                        marker,
                        ctx,
                        &inner_scoped,
                        refs,
                        include_classifications,
                        expand_hyp_defs,
                        premises,
                        auto_imports,
                    )? {
                        let neg = ctx.scoped_term(inner_not).map_err(|e| {
                            CheckingError::Elaboration(ElaborationError::CoreCheck(e))
                        })?;
                        let ctx_neg = ctx.extend_hypothesis(neg.clone());
                        let h_neg = hypothesis_proof(&ctx_neg, HypothesisIx(0))
                            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                        let bot = felix_kernel::negation_elimination_proof(
                            &ctx_neg,
                            p_inner.weaken_hypotheses(1),
                            h_neg,
                        )
                        .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                        let proof = felix_kernel::negation_introduction_proof(ctx, neg, bot)
                            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                        return Ok(Some(proof));
                    }
                }
            }
        }

        // Case A: Exact structure pair `And(M(args...), recordExactShape(sels, subj))`
        // (matching Haskell `recognizeExactStructurePair`).
        if let Some((left_goal, right_goal)) = felix_core::split_scoped_conjunction(goal) {
            if let Some((shape_subj, shape_sels)) =
                record_proofs::recognize_record_exact_global_shape(right_goal.term())
            {
                let (lh, largs) = left_goal.term().application_spine();
                if let CanonicalTerm::Global(m_gid) = lh {
                    if self.struct_ext_laws.contains_key(m_gid)
                        && largs.first().is_some_and(|s| **s == shape_subj)
                    {
                        if let Some(m_info) = self.closure.lookup_id(*m_gid) {
                            if self.structures.schema_selectors(&m_info.name).as_deref()
                                == Some(shape_sels.as_slice())
                            {
                                let p_left = self.discharge_scoped_auto_full(
                                    marker,
                                    ctx,
                                    &left_goal,
                                    refs,
                                    include_classifications,
                                    expand_hyp_defs,
                                    auto_imports,
                                )?;
                                let p_right = self.discharge_scoped_auto_full(
                                    marker,
                                    ctx,
                                    &right_goal,
                                    refs,
                                    include_classifications,
                                    expand_hyp_defs,
                                    auto_imports,
                                )?;
                                let combined =
                                    felix_kernel::conjunction_introduction_proof(p_left, p_right)
                                        .map_err(|e| {
                                        CheckingError::ProofStepMismatch(format!(
                                            "exact struct pair and_intro: {e:?}"
                                        ))
                                    })?;
                                return Ok(Some(combined));
                            }
                        }
                    }
                }
            }
            // Case A2: Conjunctive realization goal inside `Block::Construction` / `Block::Instance`
            // (after `unfold_realization_goal` unfolded `M(agg)` into `req_1 ∧ ... ∧ req_k`):
            // split conjunctions in `felix_kernel` and check each leaf independently.
            if self.active_construction_eq.is_some()
                && !ctx.hypotheses().iter().any(|h| h.term() == goal.term())
                && record_proofs::recognize_record_exact_global_shape(goal.term()).is_none()
            {
                let p_left = self.discharge_scoped_auto_full(
                    marker,
                    ctx,
                    &left_goal,
                    refs,
                    include_classifications,
                    expand_hyp_defs,
                    auto_imports,
                )?;
                let p_right = self.discharge_scoped_auto_full(
                    marker,
                    ctx,
                    &right_goal,
                    refs,
                    include_classifications,
                    expand_hyp_defs,
                    auto_imports,
                )?;
                let combined = felix_kernel::conjunction_introduction_proof(p_left, p_right)
                    .map_err(|e| {
                        CheckingError::ProofStepMismatch(format!(
                            "realization conj and_intro: {e:?}"
                        ))
                    })?;
                return Ok(Some(combined));
            }
        }

        // Case B: Pure `recordExactShape(sels, subj)` goal proved in `felix_kernel`
        // from `{S}aggregateexact` + subject equality chain.
        if let Some((shape_subj, _shape_sels)) =
            record_proofs::recognize_record_exact_global_shape(goal.term())
        {
            let saved_b = auto_imports.len();
            if let Some((pf_exact, _, _)) = self.try_derive_aggregate_exact_in_kernel(
                ctx,
                &shape_subj,
                include_classifications,
                premises,
                auto_imports,
            ) {
                if pf_exact.statement().term() == goal.term() {
                    return Ok(Some(pf_exact));
                }
            }
            auto_imports.truncate(saved_b);
            return Ok(None);
        }

        // Case C: Visible structure predicate application `M(args...)` (including `record`,
        // `onesorted_structure`, and all `Block::Struct` predicates — matching Haskell
        // `analyseStructureResidualization`).
        let (head, m_args) = goal.term().application_spine();
        let CanonicalTerm::Global(m_gid) = head else {
            return Ok(None);
        };
        if m_args.is_empty() || !self.struct_ext_laws.contains_key(m_gid) {
            return Ok(None);
        }
        // If `goal` is already directly a local hypothesis, or follows by one local equality
        // rewrite from `M(other, rest...)` and `other = subj` (e.g. `commutative_group(Q)` +
        // `Q = quotientGroup(G, N)`), close it immediately in `felix_kernel` without unfolding!
        if ctx.hypotheses().iter().any(|h| h.term() == goal.term()) {
            return Ok(None);
        }
        let m_args_owned: Vec<CanonicalTerm<GlobalId>> =
            m_args.iter().map(|a| (*a).clone()).collect();
        for i in 0..ctx.hypotheses().len() {
            let Ok(hp) = hypothesis_proof(ctx, HypothesisIx(i)) else {
                continue;
            };
            let (hh, hargs) = hp.statement().term().application_spine();
            if *hh == CanonicalTerm::Global(*m_gid)
                && hargs.len() == m_args_owned.len()
                && hargs[1..]
                    .iter()
                    .zip(m_args_owned[1..].iter())
                    .all(|(a, b)| **a == *b)
                && *hargs[0] != m_args_owned[0]
            {
                let other_subj = hargs[0].clone();
                for j in 0..ctx.hypotheses().len() {
                    let Ok(heq) = hypothesis_proof(ctx, HypothesisIx(j)) else {
                        continue;
                    };
                    let eq_pf_opt = match heq.statement().term() {
                        CanonicalTerm::Eq(CoreType::Set, l, r)
                            if **l == other_subj && **r == m_args_owned[0] =>
                        {
                            Some(heq)
                        }
                        CanonicalTerm::Eq(CoreType::Set, l, r)
                            if **r == other_subj && **l == m_args_owned[0] =>
                        {
                            crate::kernel_helpers::eq_sym(ctx, heq).ok()
                        }
                        _ => None,
                    };
                    if let Some(eq_pf) = eq_pf_opt {
                        let mut pred_app = CanonicalTerm::app(
                            CanonicalTerm::Global(*m_gid),
                            CanonicalTerm::Bound(0),
                        );
                        for extra in &m_args_owned[1..] {
                            pred_app = CanonicalTerm::app(
                                pred_app,
                                felix_core::shift_canonical(1, 0, extra),
                            );
                        }
                        let pred = CanonicalTerm::lam(CoreType::Set, pred_app);
                        if let Ok(rewritten) =
                            crate::kernel_helpers::rewrite(ctx, eq_pf, &pred, hp.clone())
                        {
                            if rewritten.statement().term() == goal.term() {
                                return Ok(Some(rewritten));
                            }
                        }
                    }
                }
            }
        }
        let Some((m_name, m_def_fact)) = self.visible_definition_fact(*m_gid).cloned() else {
            return Ok(None);
        };
        // Explicit-citation boundary (`R18-G3-P1-2`, `R19-G3-P1-3`): when `!include_classifications`
        // (both bare `by \auto` without ambient classifications and explicit `by \auto{refs}`),
        // never unfold `M` unless `M`'s defining equation is authorized in `premises`.
        if !include_classifications && !premises.iter().any(|p| p.fact.term() == m_def_fact.term())
        {
            return Ok(None);
        }
        let saved_auto = auto_imports.len();
        let case_c_res: Result<Option<BuiltProof<GlobalId>>, CheckingError> = (|| {
            let m_def_ix = auto_imports.intern(self.selected_fact(&m_name, &m_def_fact));
            let Ok(eq_inst) =
                crate::kernel_helpers::use_import(ctx, (m_def_ix, &m_def_fact), &m_args_owned)
            else {
                return Ok(None);
            };
            let rhs_term = match eq_inst.statement().term() {
                CanonicalTerm::Eq(CoreType::Prop, lhs, rhs)
                    if lhs.as_ref() == goal.term()
                        && matches!(rhs.as_ref(), CanonicalTerm::And(_, _)) =>
                {
                    (**rhs).clone()
                }
                _ => {
                    return Ok(None);
                }
            };

            // Iterative, DAG-deduplicated conjunct recorder and assembler (`R12-G4-6`).
            fn record_conjuncts(
                pf: BuiltProof<GlobalId>,
                known: &mut BTreeMap<CanonicalTerm<GlobalId>, BuiltProof<GlobalId>>,
            ) {
                let mut stack = vec![pf];
                while let Some(cur) = stack.pop() {
                    let term = cur.statement().term();
                    if known.contains_key(term) {
                        continue;
                    }
                    let is_and = matches!(term, CanonicalTerm::And(_, _));
                    known.insert(term.clone(), cur.clone());
                    if is_and {
                        if let Ok(r) = felix_kernel::conjunction_right_proof(cur.clone()) {
                            stack.push(r);
                        }
                        if let Ok(l) = felix_kernel::conjunction_left_proof(cur) {
                            stack.push(l);
                        }
                    }
                }
            }
            fn try_assemble_from_known(
                term: &CanonicalTerm<GlobalId>,
                known: &BTreeMap<CanonicalTerm<GlobalId>, BuiltProof<GlobalId>>,
            ) -> Option<BuiltProof<GlobalId>> {
                enum Step<'a> {
                    Visit(&'a CanonicalTerm<GlobalId>),
                    Join(usize),
                }
                let mut memo: std::collections::HashMap<usize, BuiltProof<GlobalId>> =
                    std::collections::HashMap::new();
                let mut vals: Vec<BuiltProof<GlobalId>> = Vec::new();
                let mut stack = vec![Step::Visit(term)];
                while let Some(step) = stack.pop() {
                    match step {
                        Step::Visit(cur) => {
                            let ptr = cur as *const CanonicalTerm<GlobalId> as usize;
                            if let Some(pf) = memo.get(&ptr) {
                                vals.push(pf.clone());
                                continue;
                            }
                            if let Some(pf) = known.get(cur) {
                                memo.insert(ptr, pf.clone());
                                vals.push(pf.clone());
                                continue;
                            }
                            if let CanonicalTerm::And(l, r) = cur {
                                stack.push(Step::Join(ptr));
                                stack.push(Step::Visit(r.as_ref()));
                                stack.push(Step::Visit(l.as_ref()));
                            } else {
                                return None;
                            }
                        }
                        Step::Join(ptr) => {
                            let pr = vals.pop()?;
                            let pl = vals.pop()?;
                            let pf = felix_kernel::conjunction_introduction_proof(pl, pr).ok()?;
                            memo.insert(ptr, pf.clone());
                            vals.push(pf);
                        }
                    }
                }
                vals.pop()
            }

            let mut known: BTreeMap<CanonicalTerm<GlobalId>, BuiltProof<GlobalId>> =
                BTreeMap::new();
            for i in 0..ctx.hypotheses().len() {
                if let Ok(hp) = hypothesis_proof(ctx, HypothesisIx(i)) {
                    record_conjuncts(hp, &mut known);
                }
            }
            // Collect authorized parent structure schemas of `m_gid` (`R19-G3-P1-3`):
            // when `!include_classifications`, only direct parents of cited `M` are authorized
            // (matching Haskell `citedStructureVampirePremisePolicy`), whereas ambient
            // classification mode may walk transitive ancestors.
            let mut authorized_parent_gids: std::collections::BTreeSet<GlobalId> =
                std::collections::BTreeSet::new();
            if let Some(parents) = self.struct_parent_laws.get(m_gid) {
                let mut q: Vec<GlobalId> = parents
                    .iter()
                    .filter(|(owner, _, _, _)| self.is_module_visible(*owner))
                    .map(|(_, _, p, _)| *p)
                    .collect();
                if include_classifications {
                    while let Some(pg) = q.pop() {
                        if !authorized_parent_gids.insert(pg) {
                            continue;
                        }
                        if let Some(pp) = self.struct_parent_laws.get(&pg) {
                            for (owner, _, ppg, _) in pp {
                                if self.is_module_visible(*owner) {
                                    q.push(*ppg);
                                }
                            }
                        }
                    }
                } else {
                    authorized_parent_gids.extend(q);
                }
            }

            // Unfold structure-predicate facts currently in `known` (single pass suffices because
            // each structure defining iff is already flattened over all ancestor fields & axioms).
            let initial_struct_hyps: Vec<(
                GlobalId,
                Vec<CanonicalTerm<GlobalId>>,
                BuiltProof<GlobalId>,
            )> = known
                .iter()
                .filter_map(|(t, pf)| {
                    let (h, args) = t.application_spine();
                    if let CanonicalTerm::Global(gid) = h {
                        if !args.is_empty() && self.struct_ext_laws.contains_key(gid) {
                            return Some((*gid, args.into_iter().cloned().collect(), pf.clone()));
                        }
                    }
                    None
                })
                .collect();
            for (p_gid, p_args, pf_p) in initial_struct_hyps {
                if let Some((p_name, p_def_fact)) = self.visible_definition_fact(p_gid).cloned() {
                    let p_allowed = (include_classifications && expand_hyp_defs)
                        || authorized_parent_gids.contains(&p_gid)
                        || premises.iter().any(|p| p.fact.term() == p_def_fact.term());
                    if !p_allowed {
                        continue;
                    }
                    let p_saved = auto_imports.len();
                    let p_ix = auto_imports.intern(self.selected_fact(&p_name, &p_def_fact));
                    let mut used_p = false;
                    if let Ok(p_eq) =
                        crate::kernel_helpers::use_import(ctx, (p_ix, &p_def_fact), &p_args)
                    {
                        if let Ok(pf_rhs) = felix_kernel::equality_modus_ponens_proof(p_eq, pf_p) {
                            record_conjuncts(pf_rhs, &mut known);
                            used_p = true;
                        }
                    }
                    if !used_p {
                        auto_imports.truncate(p_saved);
                    }
                }
            }

            // Aggregate exactness & projection transport in `felix_kernel` when `subj` resolves
            // to a `record_aggregate(...)` whose `{S}aggregateexact` is authorized in `premises`.
            let mut extra_proj_eqs: Vec<BuiltProof<GlobalId>> = Vec::new();
            let mut hyp_globals = Vec::new();
            for h in ctx.hypotheses() {
                collect_global_ids(h.term(), &mut hyp_globals);
            }
            let mut excluded_terms: Vec<CanonicalTerm<GlobalId>> = Vec::new();
            if !hyp_globals.contains(m_gid) {
                excluded_terms.push(m_def_fact.term().clone());
            }
            for &pg in &authorized_parent_gids {
                if !hyp_globals.contains(&pg) {
                    if let Some((_, pdef)) = self.visible_definition_fact(pg) {
                        excluded_terms.push(pdef.term().clone());
                    }
                }
            }
            let mut has_agg_exact = false;
            if let Some((pf_exact, proj_eqs, agg_excl)) = self.try_derive_aggregate_exact_in_kernel(
                ctx,
                &m_args_owned[0],
                include_classifications,
                premises,
                auto_imports,
            ) {
                has_agg_exact = true;
                record_conjuncts(pf_exact, &mut known);
                extra_proj_eqs.extend(proj_eqs);
                excluded_terms.extend(agg_excl);
            }

            // Reduct shape transport: if any argument of `M` is `Sep(base, _)` and `{M}reductexact`
            // (`∀X. recordOpenShape(sels, X) → recordExactShape(sels, reduct[M](X))`) is in `self.facts`
            // and `recordOpenShape(sels, base)` is provable from `known`, derive `recordExactShape`
            // for the reduct purely in `felix_kernel`.
            if let Some(m_info) = self.closure.lookup_id(*m_gid) {
                let re_name = format!("{}reductexact", m_info.name);
                if let Some(re_fact) = self.facts.get(&re_name).cloned() {
                    let re_allowed = include_classifications
                        || premises.iter().any(|p| {
                            let f = &p.fact;
                            f.term() == re_fact.term() || f.term() == m_def_fact.term()
                        });
                    if re_allowed {
                        for arg in &m_args_owned {
                            if let CanonicalTerm::App(sep_base, _) = arg {
                                if let CanonicalTerm::App(intr, base_rec) = sep_base.as_ref() {
                                    if matches!(
                                        intr.as_ref(),
                                        CanonicalTerm::Intrinsic(felix_core::CoreIntrinsicTag::Sep)
                                    ) {
                                        let re_saved = auto_imports.len();
                                        let re_ix = auto_imports
                                            .intern(self.selected_fact(&re_name, &re_fact));
                                        let mut used_re = false;
                                        if let Ok(imp_pf) = crate::kernel_helpers::use_import(
                                            ctx,
                                            (re_ix, &re_fact),
                                            std::slice::from_ref(base_rec.as_ref()),
                                        ) {
                                            if let CanonicalTerm::Imp(open_base, _exact_red) =
                                                imp_pf.statement().term()
                                            {
                                                if let Some(pf_open) =
                                                    try_assemble_from_known(open_base, &known)
                                                {
                                                    if let Ok(pf_exact) =
                                                        implication_elimination_proof(
                                                            imp_pf, pf_open,
                                                        )
                                                    {
                                                        record_conjuncts(pf_exact, &mut known);
                                                        used_re = true;
                                                    }
                                                }
                                            }
                                        }
                                        if !used_re {
                                            auto_imports.truncate(re_saved);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }

            // Iterative DAG-deduplicated leaf counter (`R12-G4-6`).
            fn count_leaves(
                t: &CanonicalTerm<GlobalId>,
                known: &BTreeMap<CanonicalTerm<GlobalId>, BuiltProof<GlobalId>>,
            ) -> (usize, usize) {
                let mut total = 0usize;
                let mut hit = 0usize;
                let mut stack = vec![t];
                let mut seen: std::collections::HashSet<usize> = std::collections::HashSet::new();
                while let Some(cur) = stack.pop() {
                    if !seen.insert(cur as *const CanonicalTerm<GlobalId> as usize) {
                        continue;
                    }
                    if known.contains_key(cur) {
                        total = total.saturating_add(1);
                        hit = hit.saturating_add(1);
                    } else if let CanonicalTerm::And(l, r) = cur {
                        stack.push(r.as_ref());
                        stack.push(l.as_ref());
                    } else {
                        total = total.saturating_add(1);
                    }
                }
                (total, hit)
            }
            let (total_leaves, hit_leaves) = count_leaves(&rhs_term, &known);
            if hit_leaves == 0 {
                return Ok(None);
            }

            // Use the kernel directly when it can prove every conjunct.
            let max_missing_leaves = if has_agg_exact || !extra_proj_eqs.is_empty() {
                32
            } else if hit_leaves * 2 >= total_leaves {
                12
            } else {
                4
            };
            let rhs_proof = if hit_leaves == total_leaves {
                let Some(pf) = try_assemble_from_known(&rhs_term, &known) else {
                    return Ok(None);
                };
                pf
            } else if total_leaves - hit_leaves <= max_missing_leaves
                && (include_classifications
                    || premises.iter().any(|p| p.fact.term() == m_def_fact.term()))
            {
                // Only 1..=32 atomic conjuncts remain and `M` is authorized: try closing each
                // leaf via local equality rewrites in `felix_kernel` first (using `extra_proj_eqs`
                // + local hypotheses), falling back to ATP only for leaves that genuinely need it.
                fn collect_missing(
                    t: &CanonicalTerm<GlobalId>,
                    known: &BTreeMap<CanonicalTerm<GlobalId>, BuiltProof<GlobalId>>,
                    out: &mut Vec<CanonicalTerm<GlobalId>>,
                ) {
                    let mut stack = vec![t];
                    let mut seen: std::collections::HashSet<usize> =
                        std::collections::HashSet::new();
                    while let Some(cur) = stack.pop() {
                        if !seen.insert(cur as *const CanonicalTerm<GlobalId> as usize) {
                            continue;
                        }
                        if known.contains_key(cur) {
                            continue;
                        }
                        if let CanonicalTerm::And(l, r) = cur {
                            stack.push(r.as_ref());
                            stack.push(l.as_ref());
                        } else if !out.contains(cur) {
                            out.push(cur.clone());
                        }
                    }
                }
                let mut missing = Vec::new();
                collect_missing(&rhs_term, &known, &mut missing);
                // Build `ctx_sub` enriched with any kernel-proved ground projection equalities
                // `proj_i(subj) = val_i` so rewriting and search work on compact terms.
                let mut ctx_sub = ctx.clone();
                for peq in &extra_proj_eqs {
                    ctx_sub = ctx_sub.extend_hypothesis(peq.statement().clone());
                }
                let mut sub_local_conjuncts: Vec<(usize, Vec<bool>, &CanonicalTerm<GlobalId>)> =
                    Vec::new();
                for (hi, h) in ctx_sub.hypotheses().iter().enumerate() {
                    let mut path = Vec::new();
                    collect_selected_conjuncts(hi, h.term(), &mut path, &mut sub_local_conjuncts);
                }
                let sub_local_set_eqs = extract_local_set_eqs(&sub_local_conjuncts);
                for sub in missing {
                    let sub_scoped = ctx_sub
                        .scoped_term(&sub)
                        .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
                    let mut sub_pf = if let Some(kp) = prove_prop_by_local_eqs(
                        &ctx_sub,
                        &sub_scoped,
                        &sub_local_conjuncts,
                        &sub_local_set_eqs,
                    ) {
                        kp
                    } else {
                        let mut sub_gids = Vec::new();
                        collect_global_ids(&sub, &mut sub_gids);
                        let sub_excl: Vec<CanonicalTerm<GlobalId>> = if sub_gids.contains(m_gid) {
                            Vec::new()
                        } else {
                            excluded_terms.clone()
                        };
                        self.discharge_scoped_auto_core(
                            marker,
                            &ctx_sub,
                            &sub_scoped,
                            refs,
                            include_classifications,
                            expand_hyp_defs,
                            &sub_excl,
                            auto_imports,
                        )?
                    };
                    for (i, peq) in extra_proj_eqs.iter().enumerate().rev() {
                        let imp_p = implication_introduction_proof(peq.statement().clone(), sub_pf)
                            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                        sub_pf = implication_elimination_proof(imp_p, peq.weaken_hypotheses(i))
                            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                    }
                    known.insert(sub, sub_pf);
                }
                try_assemble_from_known(&rhs_term, &known).ok_or_else(|| {
                    CheckingError::ProofStepMismatch(
                        "could not assemble discharged structure conjuncts".into(),
                    )
                })?
            } else {
                return Ok(None);
            };

            let sym_eq = crate::kernel_helpers::eq_sym(ctx, eq_inst).map_err(|e| {
                CheckingError::ProofStepMismatch(format!("struct intro eq_sym: {e}"))
            })?;
            let final_pf =
                felix_kernel::equality_modus_ponens_proof(sym_eq, rhs_proof).map_err(|e| {
                    CheckingError::ProofStepMismatch(format!("struct intro eq_mp: {e:?}"))
                })?;
            Ok(Some(final_pf))
        })();
        if !matches!(case_c_res, Ok(Some(_))) {
            auto_imports.truncate(saved_auto);
        }
        case_c_res
    }
}
