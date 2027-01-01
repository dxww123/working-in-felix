//! Datatype and inductive predicate elaboration, kernel-replayed laws, and registration.

use super::*;

/// Matches the reserved built-in function-application pattern `\Apply{_}{_}` / `_(_)`
/// (`Datatype.hs:426, 454`, `R15-G6-P1-4`).
fn is_reserved_apply_pattern(pat: &felix_syntax::Pattern) -> bool {
    use felix_syntax::Token;
    matches!(
        pat.0.as_slice(),
        [
            Some(Token::Command(c)),
            Some(Token::InvisibleBraceL),
            None,
            Some(Token::InvisibleBraceR),
            Some(Token::InvisibleBraceL),
            None,
            Some(Token::InvisibleBraceR)
        ] if c == "Apply"
    ) || matches!(
        pat.0.as_slice(),
        [None, Some(Token::ParenL), None, Some(Token::ParenR)]
    )
}

impl ModuleDriver {
    /// Ensure the Kuratowski pair & universe closure basis used by all datatypes
    /// is registered and independently kernel-replayed.
    pub(super) fn ensure_datatype_basis(
        &mut self,
    ) -> Result<DatatypeBasisResources, CheckingError> {
        if let Some(existing) = &self.datatype_basis {
            return Ok(existing.clone());
        }
        let (basis, cached) = Self::cached_datatype_basis();
        self.merge_exported_state_opts(cached, false, false)?;
        self.datatype_basis = Some(basis.clone());
        Ok(basis.clone())
    }

    pub(super) fn cached_datatype_basis(
    ) -> &'static (DatatypeBasisResources, super::artifact::ExportedModuleState) {
        static DATATYPE_BASIS: std::sync::OnceLock<(
            DatatypeBasisResources,
            super::artifact::ExportedModuleState,
        )> = std::sync::OnceLock::new();
        DATATYPE_BASIS.get_or_init(|| {
            let mut drv = ModuleDriver::new();
            let k_ty =
                CoreType::arrow(CoreType::Set, CoreType::arrow(CoreType::Set, CoreType::Set));
            let k_body = kuratowski_body();
            let gt0 = drv.closure.global_typing();
            let k_frozen =
                check_canonical_core(&gt0, &k_body).expect("canonical kuratowski body must check");
            let k_id = drv
                .closure
                .try_register_builtin("__dt_kpair", k_ty.clone(), Some(k_frozen))
                .expect("canonical __dt_kpair must register");
            let gt1 = drv.closure.global_typing();
            let k_def = check_canonical_core(
                &gt1,
                &CanonicalTerm::definition_equation_target(k_id, &k_ty, &k_body),
            )
            .expect("canonical __dt_kpair def eq must check");

            let root = ProofContext::root(drv.foundation.clone(), gt1);
            let k_inj_p =
                prove_kuratowski_injective(&root, k_id, (felix_kernel::ImportIx(0), &k_def))
                    .expect("canonical kuratowski injectivity must prove");
            let k_inj = replay_checked_proof(&root, std::slice::from_ref(&k_def), &k_inj_p)
                .expect("canonical kuratowski injectivity must replay");

            let bit_p = crate::kernel_helpers::prove_bit_inequality(&root)
                .expect("canonical bit inequality must prove");
            let bit_ineq = replay_checked_proof(&root, &[], &bit_p)
                .expect("canonical bit inequality must replay");

            let ue_p = prove_universe_empty(&root).expect("canonical universe empty must prove");
            let univ_empty = replay_checked_proof(&root, &[], &ue_p)
                .expect("canonical universe empty must replay");

            let up_imports = [univ_empty.clone(), bit_ineq.clone()];
            let up_p = prove_universe_pair(
                &root,
                (felix_kernel::ImportIx(0), &up_imports[0]),
                (felix_kernel::ImportIx(1), &up_imports[1]),
            )
            .expect("canonical universe pair must prove");
            let univ_pair = replay_checked_proof(&root, &up_imports, &up_p)
                .expect("canonical universe pair must replay");

            let uk_imports = [k_def.clone(), univ_pair.clone()];
            let uk_p = prove_universe_kuratowski(
                &root,
                (felix_kernel::ImportIx(0), &uk_imports[0]),
                (felix_kernel::ImportIx(1), &uk_imports[1]),
            )
            .expect("canonical universe kuratowski must prove");
            let univ_kuratowski = replay_checked_proof(&root, &uk_imports, &uk_p)
                .expect("canonical universe kuratowski must replay");

            let res = DatatypeBasisResources {
                kuratowski_id: k_id,
                kuratowski_def: k_def,
                kuratowski_inj: k_inj,
                bit_ineq,
                univ_empty,
                univ_pair,
                univ_kuratowski,
            };
            drv.datatype_basis = Some(res.clone());
            (res, drv.into_exported())
        })
    }

    /// Check and kernel-replay a `Block::Datatype` declaration (`Felix.Checking.Datatype`).
    pub(super) fn check_datatype_block(
        &mut self,
        marker: &felix_syntax::Marker,
        datatype: &felix_syntax::abstract_ast::DatatypeDecl,
    ) -> Result<(), CheckingError> {
        let basis = self.ensure_datatype_basis()?;

        // 1. Validate datatype head: symbolic op applied to distinct bare variables.
        let (head_item_marker, param_vars): (String, Vec<felix_syntax::VarSymbol>) = match &datatype
            .head
        {
            felix_syntax::Expr::Op(_, item, args) => {
                if crate::set_construction::fixed_semantic_mixfix_pattern(&item.pattern).is_some()
                    || is_reserved_apply_pattern(&item.pattern)
                {
                    return Err(CheckingError::DatatypeInvalid(format!(
                        "cannot redefine fixed semantic vocabulary `{}`",
                        item.marker.0
                    )));
                }
                let mut pvars = Vec::with_capacity(args.len());
                let mut seen = std::collections::BTreeSet::new();
                for a in args {
                    let felix_syntax::Expr::Var(vs) = a else {
                        return Err(CheckingError::DatatypeInvalid(
                            "datatype head requires bare variable arguments".into(),
                        ));
                    };
                    let key = vs.name_key();
                    if !seen.insert(key) {
                        return Err(CheckingError::DatatypeInvalid(
                            "datatype parameters must be distinct".into(),
                        ));
                    }
                    pvars.push(vs.clone());
                }
                let name = if item.marker.0.is_empty() {
                    marker.0.clone()
                } else {
                    item.marker.0.clone()
                };
                (name, pvars)
            }
            _ => {
                return Err(CheckingError::DatatypeInvalid(
                    "datatype head must be a symbolic term".into(),
                ));
            }
        };
        if datatype.clauses.is_empty() {
            return Err(CheckingError::DatatypeInvalid(
                "datatype must have at least one clause".into(),
            ));
        }
        // Haskell `Datatype.hs:335, 943-944, 1048` (`R13-G6-B42`): generated datatype
        // laws use the carrier head symbol marker rather than the block `\label{...}`.
        let carrier_name = head_item_marker;
        let base_label = carrier_name.clone();
        if self.closure.lookup_name(&carrier_name).is_some() {
            return Err(CheckingError::DatatypeInvalid(format!(
                "datatype carrier `{carrier_name}` is already visible"
            )));
        }

        let param_count = param_vars.len();
        let param_keys: std::collections::BTreeSet<String> =
            param_vars.iter().map(|v| v.name_key()).collect();
        let mut param_scope = ElaborationScope::new();
        for pv in &param_vars {
            param_scope.push(pv.name_key(), CoreType::Set);
        }

        let direct_carrier = |expr: &felix_syntax::Expr| -> bool {
            if expr == &datatype.head {
                return true;
            }
            if let (
                felix_syntax::Expr::Op(_, h_item, h_args),
                felix_syntax::Expr::Op(_, e_item, e_args),
            ) = (&datatype.head, expr)
            {
                if h_item.marker.0 == e_item.marker.0 && h_args.len() == e_args.len() {
                    return h_args.iter().zip(e_args.iter()).all(|(a, b)| match (a, b) {
                        (felix_syntax::Expr::Var(va), felix_syntax::Expr::Var(vb)) => {
                            va.name_key() == vb.name_key()
                        }
                        _ => a == b,
                    });
                }
            }
            false
        };

        // 2. Validate every clause syntactically BEFORE registering constructors or carrier.
        struct RawValidatedClause<'a> {
            ctor_name: String,
            case_name: String,
            arg_slots: Vec<usize>,
            raw_premises: Vec<(String, Option<&'a felix_syntax::Expr>)>,
        }
        let mut validated = Vec::with_capacity(datatype.clauses.len());
        let mut seen_ctors = std::collections::BTreeSet::new();
        let mut seen_case_keys = std::collections::BTreeSet::new();

        for clause in &datatype.clauses {
            if !direct_carrier(&clause.target) {
                return Err(CheckingError::DatatypeInvalid(
                    "every datatype clause must target the head with its parameters unchanged"
                        .into(),
                ));
            }
            let (ctor_name, ctor_args) = match &clause.element {
                felix_syntax::Expr::Op(_, item, args) => {
                    if crate::set_construction::fixed_semantic_mixfix_pattern(&item.pattern)
                        .is_some()
                        || is_reserved_apply_pattern(&item.pattern)
                    {
                        return Err(CheckingError::DatatypeInvalid(format!(
                            "cannot redefine fixed semantic vocabulary `{}` in datatype constructor",
                            item.marker.0
                        )));
                    }
                    let cname = item.marker.0.clone();
                    if cname.is_empty() {
                        return Err(CheckingError::DatatypeInvalid(
                            "datatype constructor must have a marker".into(),
                        ));
                    }
                    if cname == carrier_name {
                        return Err(CheckingError::DatatypeInvalid(
                            "datatype constructor cannot reuse the datatype symbol".into(),
                        ));
                    }
                    if !seen_ctors.insert(cname.clone()) {
                        return Err(CheckingError::DatatypeInvalid(format!(
                            "datatype constructor patterns must be distinct: {cname}"
                        )));
                    }
                    if self.closure.lookup_name(&cname).is_some() {
                        return Err(CheckingError::DatatypeInvalid(format!(
                            "datatype constructor `{cname}` is already visible"
                        )));
                    }
                    let mut avars = Vec::with_capacity(args.len());
                    let mut seen_args = std::collections::BTreeSet::new();
                    for a in args {
                        let felix_syntax::Expr::Var(vs) = a else {
                            return Err(CheckingError::DatatypeInvalid(
                                "datatype constructor requires bare variable arguments".into(),
                            ));
                        };
                        let key = vs.name_key();
                        if !seen_args.insert(key.clone()) {
                            return Err(CheckingError::DatatypeInvalid(
                                "datatype constructor arguments must be linear".into(),
                            ));
                        }
                        avars.push(key);
                    }
                    (cname, avars)
                }
                _ => {
                    return Err(CheckingError::DatatypeInvalid(
                        "datatype constructor must be a symbolic term".into(),
                    ));
                }
            };

            let mut premise_index: BTreeMap<String, usize> = BTreeMap::new();
            let mut raw_premises = Vec::with_capacity(clause.bounds.len());
            for (idx, (pvar, dom_expr)) in clause.bounds.iter().enumerate() {
                let pkey = pvar.name_key();
                if premise_index.insert(pkey.clone(), idx).is_some() {
                    return Err(CheckingError::DatatypeInvalid(
                        "datatype premise variables must be linear".into(),
                    ));
                }
                if param_keys.contains(&pkey) {
                    return Err(CheckingError::DatatypeInvalid(
                        "datatype premise binders cannot shadow parameters".into(),
                    ));
                }
                if direct_carrier(dom_expr) {
                    raw_premises.push((pkey, None));
                } else {
                    validate_datatype_domain_syntax(dom_expr)
                        .map_err(CheckingError::DatatypeInvalid)?;
                    raw_premises.push((pkey, Some(dom_expr)));
                }
            }

            let mut arg_slots = Vec::with_capacity(ctor_args.len());
            for akey in &ctor_args {
                let Some(&slot) = premise_index.get(akey) else {
                    return Err(CheckingError::DatatypeInvalid(
                        "every datatype constructor argument requires a premise".into(),
                    ));
                };
                arg_slots.push(slot);
            }

            let case_name = match &clause.name {
                Some(spelling) => datatype_case_key(spelling).ok_or_else(|| {
                    CheckingError::DatatypeInvalid(
                        "datatype case names must start with an ASCII letter and contain only ASCII letters, digits, underscores, or whitespace".into(),
                    )
                })?,
                None => ctor_name.clone(),
            };
            let case_key = case_name.to_ascii_lowercase();
            if !seen_case_keys.insert(case_key) {
                return Err(CheckingError::DatatypeInvalid(format!(
                    "datatype case names must be distinct: {case_name}"
                )));
            }

            validated.push(RawValidatedClause {
                ctor_name,
                case_name,
                arg_slots,
                raw_premises,
            });
        }

        // 3. Stage Kuratowski-encoded constructors in a temporary closure BEFORE elaborating
        // premise domains (matching Haskell `Datatype.hs:311-316`): earlier constructors like
        // `\premiseleaf` are visible inside premise domains (`datatype-premises.tex`), while
        // the carrier itself remains unregistered (so nested carrier occurrences are rejected)
        // and no partial symbols leak into `self.closure` on error.
        let clause_count = validated.len();
        let mut ctor_closure = self.closure.clone();
        let mut ctor_ids = Vec::with_capacity(clause_count);
        let mut ctor_defs = Vec::with_capacity(clause_count);
        for (idx, vc) in validated.iter().enumerate() {
            let arity = vc.arg_slots.len();
            let mut ctor_ty = CoreType::Set;
            for _ in 0..arity {
                ctor_ty = CoreType::arrow(CoreType::Set, ctor_ty);
            }
            let body = constructor_body(basis.kuratowski_id, clause_count, idx, arity);
            let gt_b = ctor_closure.global_typing();
            let frozen = check_canonical_core(&gt_b, &body)
                .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
            let cid = ctor_closure
                .try_register(vc.ctor_name.clone(), ctor_ty.clone(), Some(frozen))
                .map_err(|error| CheckingError::IdentityMerge(error.to_string()))?;
            let gt_a = ctor_closure.global_typing();
            let cdef = check_canonical_core(
                &gt_a,
                &CanonicalTerm::definition_equation_target(cid, &ctor_ty, &body),
            )
            .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
            ctor_ids.push(cid);
            ctor_defs.push(cdef);
        }

        // 4. Elaborate every non-recursive premise domain in `param_scope` against `ctor_closure`.
        let gt_dom = ctor_closure.global_typing();
        let env_dom = self.elab_env();
        let mut elaborated_premises: Vec<Vec<DatatypePremise>> = Vec::with_capacity(clause_count);
        for vc in &validated {
            let mut premises = Vec::with_capacity(vc.raw_premises.len());
            for (_, dom_opt) in &vc.raw_premises {
                match dom_opt {
                    None => premises.push(DatatypePremise::Recursive),
                    Some(dom_expr) => {
                        let mut tmp_scope = param_scope.clone();
                        let checked = elaborate_expr_checked_with_env(
                            &ctor_closure,
                            &gt_dom,
                            &mut tmp_scope,
                            dom_expr,
                            env_dom,
                        )
                        .map_err(|e| match e {
                            ElaborationError::UnknownSymbol(ref s) if s == &carrier_name => {
                                CheckingError::DatatypeInvalid(
                                    "datatype recursive premise must be direct".into(),
                                )
                            }
                            ElaborationError::UnboundVariable(_) => CheckingError::DatatypeInvalid(
                                "datatype premise domains may contain only family parameters"
                                    .into(),
                            ),
                            other => CheckingError::Elaboration(other),
                        })?;
                        if *checked.core_type() != CoreType::Set {
                            return Err(CheckingError::DatatypeInvalid(format!(
                                "datatype premise domain has type {:?} instead of Set",
                                checked.core_type()
                            )));
                        }
                        let mut mem_scope = param_scope.clone();
                        mem_scope.push("__dt_dom_elem".to_string(), CoreType::Set);
                        let mem_term = CanonicalTerm::app(
                            CanonicalTerm::app(
                                CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                                CanonicalTerm::Bound(0),
                            ),
                            felix_core::shift_canonical(1, 0, checked.term()),
                        );
                        crate::structure_soundness::check_canonical_structure_soundness(
                            &ctor_closure,
                            &mem_scope,
                            &mem_term,
                            env_dom,
                        )
                        .map_err(CheckingError::Elaboration)?;
                        premises.push(DatatypePremise::FixedDomain(checked));
                    }
                }
            }
            elaborated_premises.push(premises);
        }

        // Commit the staged constructors into `self.closure` now that all premise domains succeeded.
        self.closure = ctor_closure;

        let mut checked_clauses = Vec::with_capacity(clause_count);
        for ((idx, vc), premises) in validated
            .iter()
            .enumerate()
            .zip(elaborated_premises.into_iter())
        {
            checked_clauses.push(DatatypeClause {
                case_name: vc.case_name.clone(),
                ctor_name: vc.ctor_name.clone(),
                constructor: ctor_ids[idx],
                argument_slots: vc.arg_slots.clone(),
                premises,
            });
        }

        self.verify_pending_recursion_preconditions_closed()?;

        // 5. Build and register the `SetLfp` carrier transparently.
        let (_bound_inner, _op_inner, carrier_inner) =
            carrier_terms(param_count, &checked_clauses).map_err(CheckingError::DatatypeInvalid)?;
        let mut carrier_lam = carrier_inner;
        let mut carrier_ty = CoreType::Set;
        for _ in 0..param_count {
            carrier_lam = CanonicalTerm::lam(CoreType::Set, carrier_lam);
            carrier_ty = CoreType::arrow(CoreType::Set, carrier_ty);
        }
        crate::structure_soundness::check_canonical_structure_soundness(
            &self.closure,
            &ElaborationScope::new(),
            &carrier_lam,
            self.elab_env(),
        )
        .map_err(CheckingError::Elaboration)?;
        let gt_before = self.closure.global_typing();
        let carrier_frozen = check_canonical_core(&gt_before, &carrier_lam)
            .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
        let carrier_id = self.register_global(
            carrier_name.clone(),
            carrier_ty.clone(),
            Some(carrier_frozen),
        )?;
        let gt_after = self.closure.global_typing();
        let carrier_def = check_canonical_core(
            &gt_after,
            &CanonicalTerm::definition_equation_target(carrier_id, &carrier_ty, &carrier_lam),
        )
        .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
        self.attach_pending_header_provenance(&carrier_def);
        self.definition_facts
            .insert(carrier_id, (carrier_name, carrier_def.clone()));

        // 6. Prove & independently kernel-replay every internal support lemma and public law.
        let root = ProofContext::root(self.foundation.clone(), gt_after);
        let carrier_term = {
            let mut acc = CanonicalTerm::Global(carrier_id);
            for i in (0..param_count).rev() {
                acc = CanonicalTerm::app(acc, CanonicalTerm::Bound(i));
            }
            acc
        };

        // 6a. Fixed-domain universe bounds
        let mut domain_bounds: Vec<(CanonicalTerm<GlobalId>, FrozenCheckedCore<GlobalId>)> =
            Vec::new();
        for cl in &checked_clauses {
            for p in &cl.premises {
                if let DatatypePremise::FixedDomain(dom) = p {
                    let dom_t = dom.term().clone();
                    if !domain_bounds.iter().any(|(d, _)| d == &dom_t) {
                        let db_p = crate::kernel_helpers::introduce_set_foralls(
                            &root,
                            param_count,
                            |pctx| prove_domain_bound(pctx, &checked_clauses, &dom_t),
                        )
                        .map_err(CheckingError::DatatypeInvalid)?;
                        let db_f = replay_checked_proof(&root, &[], &db_p)
                            .map_err(CheckingError::KernelReplayFailed)?;
                        domain_bounds.push((dom_t, db_f));
                    }
                }
            }
        }

        // 6b. Per-clause universe guards
        let mut guard_facts = Vec::with_capacity(clause_count);
        for (idx, cl) in checked_clauses.iter().enumerate() {
            let mut g_imports: Vec<FrozenCheckedCore<GlobalId>> = vec![
                ctor_defs[idx].clone(),
                basis.univ_empty.clone(),
                basis.univ_pair.clone(),
                basis.univ_kuratowski.clone(),
            ];
            let mut needed_doms: Vec<(CanonicalTerm<GlobalId>, usize)> = Vec::new();
            for p in &cl.premises {
                if let DatatypePremise::FixedDomain(dom) = p {
                    let dom_t = dom.term().clone();
                    let db_f = domain_bounds
                        .iter()
                        .find(|(d, _)| d == &dom_t)
                        .map(|(_, f)| f.clone())
                        .ok_or_else(|| {
                            CheckingError::DatatypeInvalid(
                                "fixed domain lost its universe bound".into(),
                            )
                        })?;
                    let slot = g_imports.len();
                    g_imports.push(db_f);
                    needed_doms.push((dom_t, slot));
                }
            }
            let gp = crate::kernel_helpers::introduce_set_foralls(&root, param_count, |pctx| {
                let dom_imps: Vec<(
                    CanonicalTerm<GlobalId>,
                    crate::kernel_helpers::ProofImport<'_>,
                )> = needed_doms
                    .iter()
                    .map(|(dt, slot)| {
                        (
                            dt.clone(),
                            (felix_kernel::ImportIx(*slot), &g_imports[*slot]),
                        )
                    })
                    .collect();
                prove_guard(
                    pctx,
                    basis.kuratowski_id,
                    &checked_clauses,
                    idx,
                    (felix_kernel::ImportIx(0), &g_imports[0]),
                    UniverseImports {
                        univ_empty: (felix_kernel::ImportIx(1), &g_imports[1]),
                        univ_pair: (felix_kernel::ImportIx(2), &g_imports[2]),
                        univ_kuratowski: (felix_kernel::ImportIx(3), &g_imports[3]),
                    },
                    &dom_imps,
                )
            })
            .map_err(CheckingError::DatatypeInvalid)?;
            let gf = replay_checked_proof(&root, &g_imports, &gp)
                .map_err(CheckingError::KernelReplayFailed)?;
            guard_facts.push(gf);
        }

        // 6c. Bounded monotonicity, carrier bound, carrier fixedness
        let mono_p = crate::kernel_helpers::introduce_set_foralls(&root, param_count, |pctx| {
            prove_bounded_mono(pctx, &checked_clauses)
        })
        .map_err(CheckingError::DatatypeInvalid)?;
        let mono_f =
            replay_checked_proof(&root, &[], &mono_p).map_err(CheckingError::KernelReplayFailed)?;

        let bound_p = crate::kernel_helpers::introduce_set_foralls(&root, param_count, |pctx| {
            prove_carrier_bound(
                pctx,
                &carrier_term,
                &checked_clauses,
                (felix_kernel::ImportIx(0), &carrier_def),
            )
        })
        .map_err(CheckingError::DatatypeInvalid)?;
        let bound_f = replay_checked_proof(&root, std::slice::from_ref(&carrier_def), &bound_p)
            .map_err(CheckingError::KernelReplayFailed)?;

        let fixed_imports = [carrier_def.clone(), mono_f.clone()];
        let fixed_p = crate::kernel_helpers::introduce_set_foralls(&root, param_count, |pctx| {
            prove_carrier_fixed(
                pctx,
                &carrier_term,
                &checked_clauses,
                (felix_kernel::ImportIx(0), &fixed_imports[0]),
                (felix_kernel::ImportIx(1), &fixed_imports[1]),
            )
        })
        .map_err(CheckingError::DatatypeInvalid)?;
        let fixed_f = replay_checked_proof(&root, &fixed_imports, &fixed_p)
            .map_err(CheckingError::KernelReplayFailed)?;
        self.record_replayed_fact_dependencies(&fixed_f, &fixed_imports);

        // 6d. Public introduction laws: `{base}_{case}_intro`
        let mut intro_law_names = Vec::with_capacity(clause_count);
        let mut intro_facts = Vec::with_capacity(clause_count);
        for (idx, cl) in checked_clauses.iter().enumerate() {
            let intro_imports = [bound_f.clone(), fixed_f.clone(), guard_facts[idx].clone()];
            let ip = crate::kernel_helpers::introduce_set_foralls(&root, param_count, |pctx| {
                prove_introduction(
                    pctx,
                    &carrier_term,
                    &checked_clauses,
                    idx,
                    (felix_kernel::ImportIx(0), &intro_imports[0]),
                    (felix_kernel::ImportIx(1), &intro_imports[1]),
                    (felix_kernel::ImportIx(2), &intro_imports[2]),
                )
            })
            .map_err(CheckingError::DatatypeInvalid)?;
            let intro_name = format!("{base_label}_{}_intro", cl.case_name);
            let intro_f = self.commit_replayed_kernel_fact(
                intro_name.clone(),
                &intro_imports,
                &ip,
                KernelConstructionDescriptor::CheckedDerivedConstruction,
            )?;
            // Register admissible constructor formation rules in `self.notions` (`Datatype.hs:360`).
            let all_stored = cl.argument_slots.len() == cl.premises.len();
            let simple_domains = cl.premises.iter().all(|p| match p {
                DatatypePremise::Recursive => true,
                DatatypePremise::FixedDomain(d) => matches!(d.term(), CanonicalTerm::Bound(_)),
            });
            if all_stored && simple_domains {
                self.notions
                    .classify_and_register(intro_name.clone(), intro_f.clone());
            }
            intro_law_names.push(intro_name);
            intro_facts.push(intro_f);
        }

        // 6e. Public pairwise distinctness laws: `{base}_{left}_{right}_distinct`
        let mut disjoint_law_names = vec![Vec::new(); clause_count];
        for i in 0..clause_count {
            for j in (i + 1)..clause_count {
                let d_imports = [
                    ctor_defs[i].clone(),
                    ctor_defs[j].clone(),
                    basis.kuratowski_inj.clone(),
                    basis.bit_ineq.clone(),
                ];
                let dp = prove_distinct(
                    &root,
                    basis.kuratowski_id,
                    clause_count,
                    i,
                    &checked_clauses[i],
                    (felix_kernel::ImportIx(0), &d_imports[0]),
                    j,
                    &checked_clauses[j],
                    (felix_kernel::ImportIx(1), &d_imports[1]),
                    (felix_kernel::ImportIx(2), &d_imports[2]),
                    (felix_kernel::ImportIx(3), &d_imports[3]),
                )
                .map_err(CheckingError::DatatypeInvalid)?;
                let d_name = format!(
                    "{base_label}_{}_{}_distinct",
                    checked_clauses[i].case_name, checked_clauses[j].case_name
                );
                self.commit_replayed_kernel_fact(
                    d_name.clone(),
                    &d_imports,
                    &dp,
                    KernelConstructionDescriptor::CheckedDerivedConstruction,
                )?;
                disjoint_law_names[i].push((j, d_name));
            }
        }

        // 6f. Public injectivity laws: `{base}_{case}_injective`
        let mut inj_law_names = Vec::with_capacity(clause_count);
        for (idx, cl) in checked_clauses.iter().enumerate() {
            if cl.argument_slots.is_empty() {
                inj_law_names.push(None);
                continue;
            }
            let inj_imports = [ctor_defs[idx].clone(), basis.kuratowski_inj.clone()];
            let injp = prove_injective(
                &root,
                basis.kuratowski_id,
                clause_count,
                idx,
                cl,
                (felix_kernel::ImportIx(0), &inj_imports[0]),
                (felix_kernel::ImportIx(1), &inj_imports[1]),
            )
            .map_err(CheckingError::DatatypeInvalid)?;
            let inj_name = format!("{base_label}_{}_injective", cl.case_name);
            self.commit_replayed_kernel_fact(
                inj_name.clone(),
                &inj_imports,
                &injp,
                KernelConstructionDescriptor::CheckedDerivedConstruction,
            )?;
            inj_law_names.push(Some(inj_name));
        }

        // 6g. Public cases law: `{base}_cases`
        let cases_imports = [fixed_f.clone()];
        let cases_p = crate::kernel_helpers::introduce_set_foralls(&root, param_count, |pctx| {
            prove_cases(
                pctx,
                &carrier_term,
                &checked_clauses,
                (felix_kernel::ImportIx(0), &cases_imports[0]),
            )
        })
        .map_err(CheckingError::DatatypeInvalid)?;
        let cases_law_name = format!("{base_label}_cases");
        self.commit_replayed_kernel_fact(
            cases_law_name.clone(),
            &cases_imports,
            &cases_p,
            KernelConstructionDescriptor::CheckedDerivedConstruction,
        )?;

        // 6h. Public set induction law: `{base}_induct`
        let ind_imports = [carrier_def.clone(), mono_f.clone()];
        let ind_p = crate::kernel_helpers::introduce_set_foralls(&root, param_count, |pctx| {
            prove_induction(
                pctx,
                &carrier_term,
                &checked_clauses,
                (felix_kernel::ImportIx(0), &ind_imports[0]),
                (felix_kernel::ImportIx(1), &ind_imports[1]),
            )
        })
        .map_err(CheckingError::DatatypeInvalid)?;
        let induct_law_name = format!("{base_label}_induct");
        let induct_f = self.commit_replayed_kernel_fact(
            induct_law_name.clone(),
            &ind_imports,
            &ind_p,
            KernelConstructionDescriptor::CheckedDerivedConstruction,
        )?;

        // 6i. Public predicate induction law: `{base}_predicate_induct`
        let mut pred_imports = Vec::with_capacity(1 + clause_count);
        pred_imports.push(induct_f);
        pred_imports.extend(intro_facts);
        let pred_p = crate::kernel_helpers::introduce_set_foralls(&root, param_count, |pctx| {
            let intro_imps: Vec<crate::kernel_helpers::ProofImport<'_>> = (0..clause_count)
                .map(|i| (felix_kernel::ImportIx(1 + i), &pred_imports[1 + i]))
                .collect();
            prove_predicate_induction(
                pctx,
                &carrier_term,
                &checked_clauses,
                (felix_kernel::ImportIx(0), &pred_imports[0]),
                &intro_imps,
            )
        })
        .map_err(CheckingError::DatatypeInvalid)?;
        let pred_induct_law_name = format!("{base_label}_predicate_induct");
        self.commit_replayed_kernel_fact(
            pred_induct_law_name.clone(),
            &pred_imports,
            &pred_p,
            KernelConstructionDescriptor::CheckedDerivedConstruction,
        )?;

        self.datatypes.insert(
            carrier_id,
            DatatypeDescriptor {
                marker: base_label,
                carrier_id,
                param_count,
                clauses: checked_clauses,
                intro_law_names,
                inj_law_names,
                disjoint_law_names,
                cases_law_name,
                induct_law_name,
                pred_induct_law_name,
            },
        );
        Ok(())
    }

    /// Check and kernel-replay a `Block::Inductive` declaration (`Felix.Checking.Inductive`).
    pub(super) fn check_inductive_block(
        &mut self,
        marker: &felix_syntax::Marker,
        inductive: &felix_syntax::abstract_ast::InductiveDecl,
    ) -> Result<(), CheckingError> {
        if crate::set_construction::fixed_semantic_mixfix_pattern(&inductive.head.symbol.pattern)
            .is_some()
        {
            return Err(CheckingError::InductiveInvalid(format!(
                "cannot redefine fixed semantic vocabulary `{}`",
                inductive.head.symbol.marker.0
            )));
        }
        let validated = validate_direct_inductive(inductive, &marker.0)
            .map_err(CheckingError::InductiveInvalid)?;
        if self
            .closure
            .lookup_name(&validated.carrier_marker)
            .is_some()
        {
            return Err(CheckingError::InductiveInvalid(format!(
                "the inductive carrier `{}` is already visible",
                validated.carrier_marker
            )));
        }

        let param_count = validated.params.len();
        let mut param_scope = ElaborationScope::new();
        for p in &validated.params {
            param_scope.push(p.name_key(), CoreType::Set);
        }

        // 1. Elaborate domain `D(params)` BEFORE registering carrier.
        let gt_before = self.closure.global_typing();
        let env_before = self.elab_env();
        let domain_checked = elaborate_expr_checked_with_env(
            &self.closure,
            &gt_before,
            &mut param_scope.clone(),
            &validated.domain,
            env_before,
        )
        .map_err(CheckingError::Elaboration)?;
        if *domain_checked.core_type() != CoreType::Set {
            return Err(CheckingError::InductiveInvalid(format!(
                "inductive domain has type {:?} instead of Set",
                domain_checked.core_type()
            )));
        }
        {
            let mut mem_scope = param_scope.clone();
            mem_scope.push("__ind_dom_elem".to_string(), CoreType::Set);
            let mem_term = CanonicalTerm::app(
                CanonicalTerm::app(
                    CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                    CanonicalTerm::Bound(0),
                ),
                felix_core::shift_canonical(1, 0, domain_checked.term()),
            );
            crate::structure_soundness::check_canonical_structure_soundness(
                &self.closure,
                &mem_scope,
                &mem_term,
                env_before,
            )
            .map_err(CheckingError::Elaboration)?;
        }

        // 2. Elaborate all clauses and collect deduplicated nested-context monotonicity targets.
        let mut checked_clauses = Vec::with_capacity(validated.clauses.len());
        let mut mono_targets: Vec<(
            usize,
            usize,
            ScopedCheckedCore<GlobalId>,
            FrozenCheckedCore<GlobalId>,
        )> = Vec::new();

        for vc in &validated.clauses {
            let mut cl_scope = param_scope.clone();
            for lv in &vc.local_vars {
                cl_scope.push(lv.name_key(), CoreType::Set);
            }
            let var_count = vc.local_vars.len();
            let mut conds = Vec::with_capacity(vc.conditions.len());
            for c in &vc.conditions {
                match c {
                    ValidatedInductiveCondition::Side(formula) => {
                        let stmt = felix_syntax::Stmt::Formula(formula.clone());
                        let checked = elaborate_stmt_checked_with_env(
                            &self.closure,
                            &gt_before,
                            &mut cl_scope.clone(),
                            &stmt,
                            env_before,
                        )
                        .map_err(CheckingError::Elaboration)?;
                        if *checked.core_type() != CoreType::Prop {
                            return Err(CheckingError::InductiveInvalid(
                                "inductive side condition must be Prop".into(),
                            ));
                        }
                        conds.push(CheckedInductiveCondition::Side(checked));
                    }
                    ValidatedInductiveCondition::Recursive {
                        element,
                        direct,
                        hole_key,
                        context_expr,
                    } => {
                        let elem_checked = elaborate_expr_checked_with_env(
                            &self.closure,
                            &gt_before,
                            &mut cl_scope.clone(),
                            element,
                            env_before,
                        )
                        .map_err(CheckingError::Elaboration)?;
                        if *elem_checked.core_type() != CoreType::Set {
                            return Err(CheckingError::InductiveInvalid(
                                "inductive recursive element must be Set".into(),
                            ));
                        }
                        if *direct {
                            conds.push(CheckedInductiveCondition::DirectRecursive {
                                element: elem_checked,
                            });
                        } else {
                            let mut ctx_scope = cl_scope.clone();
                            ctx_scope.push(hole_key.clone(), CoreType::Set);
                            let ctx_checked = elaborate_expr_checked_with_env(
                                &self.closure,
                                &gt_before,
                                &mut ctx_scope,
                                context_expr,
                                env_before,
                            )
                            .map_err(CheckingError::Elaboration)?;
                            if *ctx_checked.core_type() != CoreType::Set {
                                return Err(CheckingError::InductiveInvalid(
                                    "inductive recursive carrier context must be Set".into(),
                                ));
                            }
                            let m_target = nested_monotonicity_target(
                                &gt_before,
                                param_count,
                                var_count,
                                &ctx_checked,
                            )
                            .map_err(CheckingError::InductiveInvalid)?;
                            let mono_slot = if let Some(pos) =
                                mono_targets.iter().position(|(_, _, _, t)| t == &m_target)
                            {
                                pos
                            } else {
                                let pos = mono_targets.len();
                                mono_targets.push((
                                    param_count,
                                    var_count,
                                    ctx_checked.clone(),
                                    m_target,
                                ));
                                pos
                            };
                            conds.push(CheckedInductiveCondition::NestedRecursive {
                                element: elem_checked,
                                context_body: ctx_checked,
                                mono_slot,
                            });
                        }
                    }
                }
            }
            let res_checked = elaborate_expr_checked_with_env(
                &self.closure,
                &gt_before,
                &mut cl_scope.clone(),
                &vc.result,
                env_before,
            )
            .map_err(CheckingError::Elaboration)?;
            if *res_checked.core_type() != CoreType::Set {
                return Err(CheckingError::InductiveInvalid(
                    "inductive result term must be Set".into(),
                ));
            }
            checked_clauses.push(CheckedInductiveClause {
                local_var_count: var_count,
                conditions: conds,
                result: res_checked,
            });
        }

        let spec = CheckedInductiveSpec {
            param_count,
            domain: domain_checked,
            clauses: checked_clauses,
            mono_targets,
        };

        // 3. Resolve & verify EVERY clause domain guard BEFORE registering the carrier.
        enum ResolvedGuard {
            Foundation(FoundationAxiomTag),
            Fact {
                fact: FrozenCheckedCore<GlobalId>,
                safety: crate::authority::AuthoritySafety,
            },
        }
        let mut resolved_guards = Vec::with_capacity(spec.clauses.len());
        for ci in 0..spec.clauses.len() {
            let g_target = clause_guard_target(&gt_before, &spec, ci)
                .map_err(CheckingError::InductiveInvalid)?;
            if let Some(tag) = match_foundation_guard(&self.foundation, &g_target) {
                resolved_guards.push(ResolvedGuard::Foundation(tag));
                continue;
            }
            let mut matches: Vec<(&String, &FrozenCheckedCore<GlobalId>)> = self
                .facts
                .iter()
                .filter(|(_, f)| f.term() == g_target.term())
                .collect();
            // Deduplicate if an alias points to the exact same marker (BTreeMap keys are unique).
            if matches.is_empty() {
                return Err(CheckingError::InductiveInvalid(
                    "an inductive domain guard has no visible authorized fact".into(),
                ));
            }
            if matches.len() > 1 {
                return Err(CheckingError::InductiveInvalid(
                    "an inductive domain guard matches more than one visible fact".into(),
                ));
            }
            let (g_name, g_fact) = matches.pop().unwrap();
            let safety = self
                .authorities
                .get(g_name)
                .map(|a| a.safety)
                .unwrap_or(crate::authority::AuthoritySafety::Clean);
            resolved_guards.push(ResolvedGuard::Fact {
                fact: g_fact.clone(),
                safety,
            });
        }

        // 4. Verify EVERY nested recursive carrier context monotonicity obligation BEFORE registering!
        let root_before = ProofContext::root(self.foundation.clone(), gt_before.clone());
        let mut mono_facts: Vec<FrozenCheckedCore<GlobalId>> =
            Vec::with_capacity(spec.mono_targets.len());
        let mut mono_safety = crate::authority::AuthoritySafety::Clean;
        for (mi, (pc, vc, ctx_body, m_target)) in spec.mono_targets.iter().enumerate() {
            // 4a. Structural kernel monotonicity (PowerSet, FamilyUnion, Hole, constant)
            if let Some(mp) =
                try_prove_structural_monotonicity(&root_before, *pc, *vc, ctx_body.term())
            {
                let mf = replay::closed(&root_before, &[], &mp, m_target)?;
                mono_facts.push(mf);
                continue;
            }
            // Preserve the local proof's priority over an exact visible fact,
            // including its dependency provenance, on both cold and warm runs.
            use crate::proof_archive::local::{self, Kind};
            let m_scoped = m_target.embed_in_context(CoreContext::empty());
            if let Some((fname, ffact)) = self.facts.iter().find(|(_, f)| *f == m_target) {
                let authorized = local::try_alternative(Kind::Inductive, || Ok(ffact.clone()))?;
                if authorized.is_none() {
                    if let Ok(op) =
                        local::plain(Kind::Inductive, &root_before, &m_scoped, &[])?.result
                    {
                        let mf = op.statement().close().ok_or_else(|| {
                            CheckingError::KernelReplayFailed("open monotonicity proof".into())
                        })?;
                        mono_facts.push(mf);
                        continue;
                    }
                    local::record_alternative(Kind::Inductive);
                }
                if let Some(a) = self.authorities.get(fname) {
                    mono_safety = mono_safety.combine(a.safety);
                }
                mono_safety = mono_safety.combine(self.imports_safety(std::slice::from_ref(ffact)));
                mono_facts.push(ffact.clone());
                continue;
            }
            // 4d. Always try internal proof search, independent of TPTP diagnostics.
            let mf = self.audit_closed_fact(m_target, |driver| {
                let mut auto_imps = ProofImports::default();
                let m_label = format!("{}_mono_{mi}", marker.0);
                let pending = driver.emitted_requests.len();
                let built = driver.discharge_auxiliary(
                    &m_label,
                    &root_before,
                    &m_scoped,
                    &mut auto_imps,
                    Kind::Inductive,
                )?;
                if !driver.pipelined_atp && driver.emitted_requests.len() != pending {
                    return Err(CheckingError::InductiveInvalid(
                        "nested recursive carrier context monotonicity could not be proved".into(),
                    ));
                }
                let fact = built.statement().close().ok_or_else(|| {
                    CheckingError::KernelReplayFailed("open monotonicity proof".into())
                })?;
                driver.note_used_imports_safety(&auto_imps, built.derivation());
                Ok(fact)
            })?;
            mono_safety = mono_safety.combine(self.imports_safety(std::slice::from_ref(&mf)));
            mono_facts.push(mf);
        }

        self.verify_pending_recursion_preconditions_closed()?;

        // 5. All guards and monotonicities verified! Register the real `SetLfp` carrier transparently.
        let carrier_lam = inductive_carrier_lambda(&spec);
        crate::structure_soundness::check_canonical_structure_soundness(
            &self.closure,
            &ElaborationScope::new(),
            &carrier_lam,
            self.elab_env(),
        )
        .map_err(CheckingError::Elaboration)?;
        let mut carrier_ty = CoreType::Set;
        for _ in 0..param_count {
            carrier_ty = CoreType::arrow(CoreType::Set, carrier_ty);
        }
        let carrier_frozen = check_canonical_core(&gt_before, &carrier_lam)
            .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
        let carrier_id = self.register_global(
            validated.carrier_marker.clone(),
            carrier_ty.clone(),
            Some(carrier_frozen),
        )?;
        let gt_after = self.closure.global_typing();
        let carrier_def = check_canonical_core(
            &gt_after,
            &CanonicalTerm::definition_equation_target(carrier_id, &carrier_ty, &carrier_lam),
        )
        .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
        self.attach_pending_header_provenance(&carrier_def);
        self.definition_facts.insert(
            carrier_id,
            (validated.carrier_marker.clone(), carrier_def.clone()),
        );

        let base_label = if !marker.0.is_empty() {
            marker.0.clone()
        } else {
            validated.carrier_marker.clone()
        };
        self.insert_fact_alias(base_label.clone(), carrier_def.clone())?;
        self.publish_authority(
            base_label.clone(),
            FactAuthority::kernel(
                base_label.clone(),
                KernelConstructionDescriptor::CheckedDefinitionEquation,
            ),
        );

        // 6. Prove & independently kernel-replay ALL inductive laws!
        let root = ProofContext::root(self.foundation.clone(), gt_after);
        let carrier_term = {
            let mut acc = CanonicalTerm::Global(carrier_id);
            for i in (0..param_count).rev() {
                acc = CanonicalTerm::app(acc, CanonicalTerm::Bound(i));
            }
            acc
        };

        // 6a. `{base}_dom_subset`: `∀params. F(params) ⊆ D(params)`
        let dom_sub_p = crate::kernel_helpers::introduce_set_foralls(&root, param_count, |pctx| {
            prove_inductive_dom_subset(
                pctx,
                &carrier_term,
                &spec,
                (felix_kernel::ImportIx(0), &carrier_def),
            )
        })
        .map_err(CheckingError::InductiveInvalid)?;
        let dom_sub_name = format!("{base_label}_dom_subset");
        let dom_sub_f = self.commit_replayed_kernel_fact(
            dom_sub_name,
            std::slice::from_ref(&carrier_def),
            &dom_sub_p,
            KernelConstructionDescriptor::GuardedFoundationRules,
        )?;

        // 6b. Internal fixed-point equation `∀params. F(params) = Op(F(params))`
        let mut fixed_imports = Vec::with_capacity(1 + mono_facts.len());
        fixed_imports.push(carrier_def.clone());
        fixed_imports.extend(mono_facts.iter().cloned());
        let fixed_p = crate::kernel_helpers::introduce_set_foralls(&root, param_count, |pctx| {
            let m_imps: Vec<crate::kernel_helpers::ProofImport<'_>> = (0..mono_facts.len())
                .map(|i| (felix_kernel::ImportIx(1 + i), &fixed_imports[1 + i]))
                .collect();
            let bmono = prove_inductive_bounded_mono(pctx, &spec, &m_imps)?;
            prove_inductive_fixed(
                pctx,
                &carrier_term,
                &spec,
                (felix_kernel::ImportIx(0), &fixed_imports[0]),
                bmono,
            )
        })
        .map_err(CheckingError::InductiveInvalid)?;
        let fixed_f = replay_checked_proof(&root, &fixed_imports, &fixed_p)
            .map_err(CheckingError::KernelReplayFailed)?;
        self.record_replayed_fact_dependencies(&fixed_f, &fixed_imports);

        // 6c. `{base}_intro_1 .. {base}_intro_c` (1-based, matching Haskell `Inductive.Construction`)
        for (ci, rg) in resolved_guards.iter().enumerate() {
            let mut intro_imports = Vec::with_capacity(3 + mono_facts.len());
            intro_imports.push(dom_sub_f.clone());
            intro_imports.push(fixed_f.clone());
            let mut intro_safety = mono_safety;
            let guard_slot = match rg {
                ResolvedGuard::Foundation(tag) => Err(*tag),
                ResolvedGuard::Fact { fact, safety } => {
                    intro_safety = intro_safety.combine(*safety);
                    let slot = intro_imports.len();
                    intro_imports.push(fact.clone());
                    Ok(slot)
                }
            };
            let mono_base = intro_imports.len();
            intro_imports.extend(mono_facts.iter().cloned());
            let intro_p =
                crate::kernel_helpers::introduce_set_foralls(&root, param_count, |pctx| {
                    let g_src = match guard_slot {
                        Err(tag) => GuardSource::Foundation(tag),
                        Ok(slot) => GuardSource::Imported((
                            felix_kernel::ImportIx(slot),
                            &intro_imports[slot],
                        )),
                    };
                    let m_imps: Vec<crate::kernel_helpers::ProofImport<'_>> = (0..mono_facts.len())
                        .map(|i| {
                            (
                                felix_kernel::ImportIx(mono_base + i),
                                &intro_imports[mono_base + i],
                            )
                        })
                        .collect();
                    prove_inductive_intro(
                        pctx,
                        &carrier_term,
                        &spec,
                        ci,
                        (felix_kernel::ImportIx(0), &intro_imports[0]),
                        (felix_kernel::ImportIx(1), &intro_imports[1]),
                        g_src,
                        &m_imps,
                    )
                })
                .map_err(CheckingError::InductiveInvalid)?;
            let intro_name = format!("{base_label}_intro_{}", ci + 1);
            let replayed = replay_checked_proof(&root, &intro_imports, &intro_p)
                .map_err(CheckingError::KernelReplayFailed)?;
            self.insert_fact_alias(intro_name.clone(), replayed.clone())?;
            let provenance = self.record_replayed_fact_dependencies(&replayed, &intro_imports);
            self.publish_replayed_authority(
                intro_name,
                KernelConstructionDescriptor::GuardedFoundationRules,
                intro_safety,
                provenance,
            );
        }

        // 6d. `{base}_cases`
        let cases_imports = [fixed_f];
        let cases_p = crate::kernel_helpers::introduce_set_foralls(&root, param_count, |pctx| {
            prove_inductive_cases(
                pctx,
                &carrier_term,
                &spec,
                (felix_kernel::ImportIx(0), &cases_imports[0]),
            )
        })
        .map_err(CheckingError::InductiveInvalid)?;
        let cases_name = format!("{base_label}_cases");
        let cases_replayed = replay_checked_proof(&root, &cases_imports, &cases_p)
            .map_err(CheckingError::KernelReplayFailed)?;
        self.insert_fact_alias(cases_name.clone(), cases_replayed.clone())?;
        let provenance = self.record_replayed_fact_dependencies(&cases_replayed, &cases_imports);
        self.publish_replayed_authority(
            cases_name,
            KernelConstructionDescriptor::GuardedFoundationRules,
            mono_safety,
            provenance,
        );

        // 6e. `{base}_induct`
        let mut ind_imports = Vec::with_capacity(1 + mono_facts.len());
        ind_imports.push(carrier_def);
        ind_imports.extend(mono_facts.iter().cloned());
        let ind_p = crate::kernel_helpers::introduce_set_foralls(&root, param_count, |pctx| {
            let m_imps: Vec<crate::kernel_helpers::ProofImport<'_>> = (0..mono_facts.len())
                .map(|i| (felix_kernel::ImportIx(1 + i), &ind_imports[1 + i]))
                .collect();
            let bmono = prove_inductive_bounded_mono(pctx, &spec, &m_imps)?;
            prove_inductive_induct(
                pctx,
                &carrier_term,
                &spec,
                (felix_kernel::ImportIx(0), &ind_imports[0]),
                bmono,
                &m_imps,
            )
        })
        .map_err(CheckingError::InductiveInvalid)?;
        let ind_name = format!("{base_label}_induct");
        let ind_replayed = replay_checked_proof(&root, &ind_imports, &ind_p)
            .map_err(CheckingError::KernelReplayFailed)?;
        self.insert_fact_alias(ind_name.clone(), ind_replayed.clone())?;
        let provenance = self.record_replayed_fact_dependencies(&ind_replayed, &ind_imports);
        self.publish_replayed_authority(
            ind_name,
            KernelConstructionDescriptor::GuardedFoundationRules,
            mono_safety,
            provenance,
        );

        Ok(())
    }
}
