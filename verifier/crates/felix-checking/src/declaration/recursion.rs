//! Recursive definitions, single-entry recursion precondition verification, unfolding, and relational obligations.

use super::*;

impl ModuleDriver {
    /// Check and kernel-replay a `Block::RecursiveDefinition` declaration
    /// (`Felix.Checking.Recursion`).
    pub(super) fn check_recursive_definition_block(
        &mut self,
        marker: &felix_syntax::Marker,
        recursive: &felix_syntax::abstract_ast::RecursiveDecl,
    ) -> Result<(), CheckingError> {
        let invalid = |msg: String| CheckingError::RecursionInvalid(msg);

        // 1. Load & verify the library interface (`recursion/well-founded-relation.tex`).
        let lib = load_recursion_library(&self.closure, &self.facts, &self.definition_facts)
            .map_err(&invalid)?;

        // 2. Validate head symbol, variables, result type, and final structural variable.
        let (head_marker, head_vars, result_ty) = match &recursive.head {
            felix_syntax::abstract_ast::RecursiveHead::Function(sp) => {
                if crate::set_construction::fixed_semantic_mixfix_pattern(&sp.symbol.pattern)
                    .is_some()
                {
                    return Err(invalid(format!(
                        "cannot redefine fixed semantic vocabulary `{}`",
                        sp.symbol.marker.0
                    )));
                }
                let m = if sp.symbol.marker.0.is_empty() {
                    marker.0.clone()
                } else {
                    sp.symbol.marker.0.clone()
                };
                (m, sp.vars.clone(), CoreType::Set)
            }
            felix_syntax::abstract_ast::RecursiveHead::Predicate(pred, m, vars) => {
                if !pred.command.is_empty() {
                    let pred_pat = felix_syntax::Pattern::from_holey(vec![Some(
                        felix_syntax::Token::Command(pred.command.clone()),
                    )]);
                    if crate::set_construction::fixed_semantic_mixfix_pattern(&pred_pat).is_some() {
                        return Err(invalid(format!(
                            "cannot redefine fixed semantic vocabulary `{}`",
                            pred.command
                        )));
                    }
                }
                let nm = if !m.0.is_empty() {
                    m.0.clone()
                } else {
                    marker.0.clone()
                };
                (nm, vars.clone(), CoreType::Prop)
            }
        };
        if head_vars.is_empty() {
            return Err(invalid(
                "recursive head requires a final structural Set argument".into(),
            ));
        }
        if head_vars.last().map(|v| v.name_key()) != Some(recursive.domain_var.name_key()) {
            return Err(invalid(
                "the structural variable must be the final head argument".into(),
            ));
        }
        {
            let mut seen = std::collections::BTreeSet::new();
            for v in &head_vars {
                if !seen.insert(v.name_key()) {
                    return Err(invalid("head variables must be distinct".into()));
                }
            }
        }
        if self.closure.lookup_name(&head_marker).is_some() {
            return Err(invalid(format!(
                "recursive head `{head_marker}` is already visible"
            )));
        }

        let param_vars = &head_vars[..head_vars.len() - 1];
        let param_count = param_vars.len();
        let param_keys: Vec<String> = param_vars.iter().map(|v| v.name_key()).collect();
        let mut param_scope = ElaborationScope::new();
        for pk in &param_keys {
            param_scope.push(pk.clone(), CoreType::Set);
        }

        // 3. Elaborate structural domain in `param_scope` and verify it names a checked datatype.
        let gt_before = self.closure.global_typing();
        let env_before = self.elab_env();
        let dom_checked = elaborate_expr_checked_with_env(
            &self.closure,
            &gt_before,
            &mut param_scope.clone(),
            &recursive.domain,
            env_before,
        )
        .map_err(CheckingError::Elaboration)?;
        if *dom_checked.core_type() != CoreType::Set {
            return Err(invalid("the structural domain must be a Set".into()));
        }
        let (carrier_id, dt_param_terms) = {
            let mut cur = dom_checked.term();
            let mut rev_args = Vec::new();
            while let CanonicalTerm::App(f, a) = cur {
                rev_args.push((**a).clone());
                cur = f.as_ref();
            }
            let CanonicalTerm::Global(gid) = cur else {
                return Err(invalid(
                    "the structural domain must name a checked datatype".into(),
                ));
            };
            rev_args.reverse();
            (*gid, rev_args)
        };
        let desc = self
            .datatypes
            .get(&carrier_id)
            .cloned()
            .ok_or_else(|| invalid("the structural domain is not a checked datatype".into()))?;
        if dt_param_terms.len() != desc.param_count {
            return Err(invalid(
                "datatype family arguments do not match the datatype arity".into(),
            ));
        }
        for arg in &dt_param_terms {
            match arg {
                CanonicalTerm::Bound(idx) if *idx < param_count => {}
                _ => {
                    return Err(invalid(
                        "datatype family arguments must be fixed head variables".into(),
                    ));
                }
            }
        }
        let carrier_in_params = dom_checked.term().clone();

        // Instantiate datatype clauses' fixed domains into `param_scope` (`types = Set^param_count`).
        let mut param_types = CoreContext::empty();
        for _ in 0..param_count {
            param_types = param_types.push(CoreType::Set);
        }
        let mut inst_clauses = Vec::with_capacity(desc.clauses.len());
        for cl in &desc.clauses {
            let mut inst_prems = Vec::with_capacity(cl.premises.len());
            for p in &cl.premises {
                match p {
                    DatatypePremise::Recursive => inst_prems.push(DatatypePremise::Recursive),
                    DatatypePremise::FixedDomain(dom_in_dt) => {
                        let inst = instantiate_param_template(dom_in_dt.term(), &dt_param_terms);
                        let checked = felix_core::check_scoped_canonical_core(
                            &gt_before,
                            &param_types,
                            &inst,
                        )
                        .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
                        inst_prems.push(DatatypePremise::FixedDomain(checked));
                    }
                }
            }
            inst_clauses.push(DatatypeClause {
                case_name: cl.case_name.clone(),
                ctor_name: cl.ctor_name.clone(),
                constructor: cl.constructor,
                argument_slots: cl.argument_slots.clone(),
                premises: inst_prems,
            });
        }

        // 4. Elaborate optional header assumptions using Haskell `DefinitionHeaders`
        // (`Elaboration.hs:4472, 5743-5752`, `R13-G6-B40`): accepts `LetNoun`, `LetIn`,
        // `LetRelation`, and `LetStruct` on fixed head parameters, and rejects `Suppose`,
        // `LetEq`, and `LetThe` (`ElaborationGuardedTransparentDefinition`).
        validate_header_assumptions_with_mode(
            &self.closure,
            &gt_before,
            &mut param_scope,
            &recursive.assumptions,
            HeaderAssumptionMode::Definition,
            env_before,
        )
        .map_err(CheckingError::Elaboration)?;
        if param_scope.len() != param_count {
            return Err(invalid(
                "recursive header variable is not a fixed head parameter".into(),
            ));
        }
        let headers: Vec<CanonicalTerm<GlobalId>> = param_scope.current_guards_shifted();
        self.verify_pending_recursion_preconditions_closed()?;
        let env_before = self.elab_env();

        // Re-check `headers`, `carrier_in_params`, and EVERY clause's fixed domains
        // (including unstored premises not listed in `argument_slots`) under the
        // completed `param_scope` after Step 4 so `Suppose $G$ is a <struct>` taints
        // `G` before accepting `\NonEmptyFlag{G}` or earlier `LetIn` headers.
        if !headers.is_empty() {
            let combined_headers = CanonicalTerm::conjunction(headers.clone());
            crate::structure_soundness::check_canonical_structure_soundness(
                &self.closure,
                &param_scope,
                &combined_headers,
                env_before,
            )
            .map_err(CheckingError::Elaboration)?;
        }
        crate::structure_soundness::check_canonical_structure_soundness(
            &self.closure,
            &param_scope,
            &carrier_in_params,
            env_before,
        )
        .map_err(CheckingError::Elaboration)?;
        for cl in &inst_clauses {
            for prem in &cl.premises {
                if let DatatypePremise::FixedDomain(dom_checked) = prem {
                    let probe_mem = CanonicalTerm::app(
                        CanonicalTerm::app(
                            CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                            CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty),
                        ),
                        dom_checked.term().clone(),
                    );
                    crate::structure_soundness::check_canonical_structure_soundness(
                        &self.closure,
                        &param_scope,
                        &probe_mem,
                        env_before,
                    )
                    .map_err(CheckingError::Elaboration)?;
                }
            }
        }

        // 5. Validate every clause, rewrite structural self-calls, and elaborate branch lambdas
        // BEFORE registering `head_marker` in `self.closure`!
        let mut branch_by_clause: BTreeMap<usize, CanonicalTerm<GlobalId>> = BTreeMap::new();
        for clause in &recursive.clauses {
            let (opt_heading, lhs_args, rhs_is_expr) = match clause {
                felix_syntax::abstract_ast::RecursiveClause::Equation { name, lhs, rhs } => {
                    if result_ty != CoreType::Set {
                        return Err(invalid(
                            "each clause must match the declared head and result type".into(),
                        ));
                    }
                    let felix_syntax::Expr::Op(_, item, args) = lhs else {
                        return Err(invalid(
                            "each clause must be an equation for the declared head".into(),
                        ));
                    };
                    if item.marker.0 != head_marker {
                        return Err(invalid(
                            "clause head does not match the declared recursive symbol".into(),
                        ));
                    }
                    (name.as_deref(), args.as_slice(), Ok(rhs))
                }
                felix_syntax::abstract_ast::RecursiveClause::Equivalence { name, lhs, rhs } => {
                    if result_ty != CoreType::Prop {
                        return Err(invalid(
                            "each clause must match the declared head and result type".into(),
                        ));
                    }
                    let felix_syntax::Formula::Predicate(_, _, m, args) = lhs else {
                        return Err(invalid(
                            "each clause must be an equivalence for the declared head".into(),
                        ));
                    };
                    if m.0 != head_marker {
                        return Err(invalid(
                            "clause head does not match the declared recursive predicate".into(),
                        ));
                    }
                    (name.as_deref(), args.as_slice(), Err(rhs))
                }
            };
            if lhs_args.len() != head_vars.len() {
                return Err(invalid(
                    "clause head arity disagrees with declared recursive head".into(),
                ));
            }
            for (arg, pkey) in lhs_args[..param_count].iter().zip(param_keys.iter()) {
                match arg {
                    felix_syntax::Expr::Var(v) if v.name_key() == *pkey => {}
                    _ => {
                        return Err(invalid(
                            "clause heads must preserve all fixed parameters".into(),
                        ));
                    }
                }
            }
            let ctor_pat = lhs_args.last().unwrap();
            let felix_syntax::Expr::Op(_, ctor_item, ctor_fields) = ctor_pat else {
                return Err(invalid(
                    "the structural pattern must be a constructor applied to distinct variables"
                        .into(),
                ));
            };
            let ctor_marker = &ctor_item.marker.0;
            let Some(clause_idx) = inst_clauses
                .iter()
                .position(|c| &c.ctor_name == ctor_marker)
            else {
                return Err(invalid(format!(
                    "constructor `{ctor_marker}` does not belong to datatype `{}`",
                    desc.marker
                )));
            };
            let dt_cl = &inst_clauses[clause_idx];
            if let Some(heading) = opt_heading {
                if datatype_case_key(heading) != Some(dt_cl.case_name.to_ascii_lowercase()) {
                    return Err(invalid(
                        "the clause heading does not name its constructor case".into(),
                    ));
                }
            }
            if branch_by_clause.contains_key(&clause_idx) {
                return Err(invalid(
                    "exactly one clause is required for every constructor (duplicate found)".into(),
                ));
            }
            if ctor_fields.len() != dt_cl.argument_slots.len() {
                return Err(invalid(
                    "constructor fields must be distinct variables of the correct arity".into(),
                ));
            }
            let mut field_keys = Vec::with_capacity(ctor_fields.len());
            let mut seen_fields = std::collections::BTreeSet::new();
            for f in ctor_fields {
                let felix_syntax::Expr::Var(v) = f else {
                    return Err(invalid(
                        "constructor fields must be distinct variables".into(),
                    ));
                };
                let fk = v.name_key();
                if param_keys.contains(&fk) {
                    return Err(invalid(format!(
                        "constructor field `{fk}` cannot shadow fixed head parameter"
                    )));
                }
                if !seen_fields.insert(fk.clone()) {
                    return Err(invalid(
                        "constructor fields must be distinct variables".into(),
                    ));
                }
                field_keys.push(fk);
            }

            // Build recursive result variable mapping for stored recursive fields.
            let rec_slots = recursive_slots(dt_cl);
            let mut rec_var_map: BTreeMap<String, felix_syntax::VarSymbol> = BTreeMap::new();
            let mut rec_keys: Vec<String> = Vec::with_capacity(rec_slots.len());
            for (r_i, &slot) in rec_slots.iter().enumerate() {
                let pos = dt_cl
                    .argument_slots
                    .iter()
                    .position(|&s| s == slot)
                    .ok_or_else(|| invalid("invalid stored-field slot in datatype".into()))?;
                let field_key = &field_keys[pos];
                let r_name = format!("\0__rec_{r_i}");
                let r_sym = felix_syntax::VarSymbol::named(
                    felix_syntax::Location::anonymous(0, 0),
                    r_name.clone(),
                );
                rec_var_map.insert(field_key.clone(), r_sym);
                rec_keys.push(r_name);
            }

            // Rewrite structural self-calls in RHS and elaborate in `[params, field_vars, rec_vars]`.
            let mut br_scope = param_scope.clone();
            for fk in &field_keys {
                br_scope.push(fk.clone(), CoreType::Set);
            }
            for rk in &rec_keys {
                br_scope.push(rk.clone(), result_ty.clone());
            }
            let br_shift = field_keys.len() + rec_keys.len();
            for (pos, &slot) in dt_cl.argument_slots.iter().enumerate() {
                if let Some(prem) = dt_cl.premises.get(slot) {
                    let field_idx = rec_keys.len() + field_keys.len() - 1 - pos;
                    let dom_shifted = match prem {
                        DatatypePremise::Recursive => {
                            felix_core::shift_canonical(br_shift, 0, &carrier_in_params)
                        }
                        DatatypePremise::FixedDomain(dom) => {
                            felix_core::shift_canonical(br_shift, 0, dom.term())
                        }
                    };
                    br_scope.push_guard(CanonicalTerm::app(
                        CanonicalTerm::app(
                            CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                            CanonicalTerm::Bound(field_idx),
                        ),
                        dom_shifted,
                    ));
                }
            }
            // Haskell `Elaboration.hs:4499-4500` (`R13-G6-B41`): also conjoin existential
            // witness guards `∃w. w ∈ D` for unstored datatype premises into `br_scope`.
            for (slot, prem) in dt_cl.premises.iter().enumerate() {
                if dt_cl.argument_slots.contains(&slot) {
                    continue;
                }
                let dom_under_ex = match prem {
                    DatatypePremise::Recursive => {
                        felix_core::shift_canonical(br_shift + 1, 0, &carrier_in_params)
                    }
                    DatatypePremise::FixedDomain(dom) => {
                        felix_core::shift_canonical(br_shift + 1, 0, dom.term())
                    }
                };
                br_scope.push_guard(CanonicalTerm::exists(
                    CoreType::Set,
                    CanonicalTerm::app(
                        CanonicalTerm::app(
                            CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                            CanonicalTerm::Bound(0),
                        ),
                        dom_under_ex,
                    ),
                ));
            }
            // `field_keys` are guaranteed disjoint from `param_keys` (checked above),
            // so `shadowed_init` starts empty; inner binders inside the branch body
            // add their names to `shadowed` during rewriting.
            let shadowed_init = std::collections::BTreeSet::new();
            let body_term = match rhs_is_expr {
                Ok(rhs_expr) => {
                    let rw = rewrite_set_branch_expr(
                        &head_marker,
                        &param_keys,
                        &rec_var_map,
                        &shadowed_init,
                        rhs_expr,
                    )
                    .map_err(&invalid)?;
                    let checked = elaborate_expr_checked_with_env(
                        &self.closure,
                        &gt_before,
                        &mut br_scope,
                        &rw,
                        env_before,
                    )
                    .map_err(|e| match e {
                        ElaborationError::UnknownSymbol(ref s) if s == &head_marker => {
                            invalid("non-structural recursive call in branch body".into())
                        }
                        other => CheckingError::Elaboration(other),
                    })?;
                    if *checked.core_type() != CoreType::Set {
                        return Err(invalid(
                            "set recursive branch body must have type Set".into(),
                        ));
                    }
                    checked.term().clone()
                }
                Err(rhs_stmt) => {
                    let rw = rewrite_branch_stmt(
                        &head_marker,
                        &param_keys,
                        &rec_var_map,
                        &shadowed_init,
                        rhs_stmt,
                    )
                    .map_err(&invalid)?;
                    let checked = elaborate_stmt_checked_with_env(
                        &self.closure,
                        &gt_before,
                        &mut br_scope,
                        &rw,
                        env_before,
                    )
                    .map_err(|e| match e {
                        ElaborationError::UnknownSymbol(ref s) if s == &head_marker => {
                            invalid("non-structural recursive call in predicate branch body".into())
                        }
                        other => CheckingError::Elaboration(other),
                    })?;
                    if *checked.core_type() != CoreType::Prop {
                        return Err(invalid(
                            "predicate recursive branch body must have type Prop".into(),
                        ));
                    }
                    checked.term().clone()
                }
            };

            // Wrap in `λfield_1..field_m, rec_1..rec_r. body`!
            let mut branch_lam = body_term;
            for _ in 0..rec_keys.len() {
                branch_lam = CanonicalTerm::lam(result_ty.clone(), branch_lam);
            }
            for _ in 0..field_keys.len() {
                branch_lam = CanonicalTerm::lam(CoreType::Set, branch_lam);
            }
            let expected_bty = branch_type_for(&result_ty, dt_cl);
            let checked_branch =
                felix_core::check_scoped_canonical_core(&gt_before, &param_types, &branch_lam)
                    .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
            if *checked_branch.core_type() != expected_bty {
                return Err(invalid(format!(
                    "recursive branch has type {:?}, expected {expected_bty:?}",
                    checked_branch.core_type()
                )));
            }
            branch_by_clause.insert(clause_idx, branch_lam);
        }

        if branch_by_clause.len() != inst_clauses.len() {
            self.pending_recursion_preconditions.borrow_mut().clear();
            return Err(invalid(
                "exactly one clause is required for every constructor".into(),
            ));
        }
        self.verify_pending_recursion_preconditions_closed()?;
        let raw_branches: Vec<CanonicalTerm<GlobalId>> = (0..inst_clauses.len())
            .map(|i| branch_by_clause.remove(&i).unwrap())
            .collect();
        let set_branches: Vec<CanonicalTerm<GlobalId>> = if result_ty == CoreType::Prop {
            inst_clauses
                .iter()
                .zip(raw_branches.iter())
                .map(|(cl, br)| encode_branch(cl, br))
                .collect()
        } else {
            raw_branches.clone()
        };

        // 6. Build the transparent recursor definition `F = λparams, x. ...` and register it.
        let graph_in_params = recursion_graph(
            param_count,
            &lib.ops,
            &carrier_in_params,
            &inst_clauses,
            &set_branches,
        )
        .map_err(&invalid)?;
        let set_eval_in_params = CanonicalTerm::lam(
            CoreType::Set,
            CanonicalTerm::app(
                CanonicalTerm::app(
                    CanonicalTerm::Global(lib.ops.graph_apply),
                    felix_core::shift_canonical(1, 0, &graph_in_params),
                ),
                CanonicalTerm::Bound(0),
            ),
        );
        let base_eval_in_params = if result_ty == CoreType::Prop {
            decoded_evaluator(&set_eval_in_params)
        } else {
            set_eval_in_params.clone()
        };
        let guarded_eval_in_params = if result_ty == CoreType::Prop && !headers.is_empty() {
            CanonicalTerm::lam(
                CoreType::Set,
                CanonicalTerm::and(
                    felix_core::shift_canonical(
                        1,
                        0,
                        &crate::kernel_helpers::conjunctions(headers.clone()),
                    ),
                    CanonicalTerm::app(
                        felix_core::shift_canonical(1, 0, &base_eval_in_params),
                        CanonicalTerm::Bound(0),
                    ),
                ),
            )
        } else {
            base_eval_in_params
        };
        let mut named_lam = guarded_eval_in_params;
        let mut named_ty = CoreType::arrow(CoreType::Set, result_ty.clone());
        for _ in 0..param_count {
            named_lam = CanonicalTerm::lam(CoreType::Set, named_lam);
            named_ty = CoreType::arrow(CoreType::Set, named_ty);
        }
        let named_frozen = check_canonical_core(&gt_before, &named_lam)
            .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
        let named_id =
            self.register_global(head_marker.clone(), named_ty.clone(), Some(named_frozen))?;
        let gt_after = self.closure.global_typing();
        let named_def = check_canonical_core(
            &gt_after,
            &CanonicalTerm::definition_equation_target(named_id, &named_ty, &named_lam),
        )
        .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;

        // Collect combined authority safety from all imported library + datatype theorems.
        let mut combined_safety = crate::authority::AuthoritySafety::Clean;
        for lname in &lib.law_names {
            if let Some(a) = self.authorities.get(lname) {
                combined_safety = combined_safety.combine(a.safety);
            }
        }

        // Gather datatype checked laws.
        let pred_induct_fact = self
            .facts
            .get(&desc.pred_induct_law_name)
            .cloned()
            .ok_or_else(|| invalid("datatype predicate induction law is unavailable".into()))?;
        let cases_fact = self
            .facts
            .get(&desc.cases_law_name)
            .cloned()
            .ok_or_else(|| invalid("datatype cases law is unavailable".into()))?;
        let mut intro_facts = Vec::with_capacity(inst_clauses.len());
        let mut inj_facts = Vec::with_capacity(inst_clauses.len());
        let mut disj_facts: Vec<Vec<(usize, FrozenCheckedCore<GlobalId>)>> =
            Vec::with_capacity(inst_clauses.len());
        for i in 0..inst_clauses.len() {
            intro_facts.push(
                self.facts
                    .get(&desc.intro_law_names[i])
                    .cloned()
                    .ok_or_else(|| invalid("datatype intro law is unavailable".into()))?,
            );
            inj_facts.push(match &desc.inj_law_names[i] {
                Some(n) => Some(
                    self.facts
                        .get(n)
                        .cloned()
                        .ok_or_else(|| invalid("datatype injectivity law is unavailable".into()))?,
                ),
                None => None,
            });
            let mut row = Vec::new();
            for (j, dn) in &desc.disjoint_law_names[i] {
                row.push((
                    *j,
                    self.facts.get(dn).cloned().ok_or_else(|| {
                        invalid("datatype distinctness law is unavailable".into())
                    })?,
                ));
            }
            disj_facts.push(row);
        }

        // 7. Prove & independently kernel-replay the full well-founded recursion derivation chain!
        let root = ProofContext::root(self.foundation.clone(), gt_after);

        // 7a. `subterm_induction`: `∀params. subterm_induction(carrier, inst_clauses)`
        let mut si_imports: Vec<FrozenCheckedCore<GlobalId>> = vec![pred_induct_fact];
        let mut ctor_import_slots: Vec<CtorImportSlot> = Vec::with_capacity(inst_clauses.len());
        for i in 0..inst_clauses.len() {
            let intro_s = si_imports.len();
            si_imports.push(intro_facts[i].clone());
            let inj_s = inj_facts[i].as_ref().map(|f| {
                let s = si_imports.len();
                si_imports.push(f.clone());
                s
            });
            let mut ds = Vec::new();
            for (j, df) in &disj_facts[i] {
                let s = si_imports.len();
                si_imports.push(df.clone());
                ds.push((*j, s));
            }
            ctor_import_slots.push((intro_s, inj_s, ds));
        }
        let subterm_ind_p =
            crate::kernel_helpers::introduce_set_foralls(&root, param_count, |pctx| {
                let mut disj_storage: Vec<Vec<(usize, crate::kernel_helpers::ProofImport<'_>)>> =
                    Vec::with_capacity(inst_clauses.len());
                for (_, _, ds) in &ctor_import_slots {
                    disj_storage.push(
                        ds.iter()
                            .map(|(j, s)| (*j, (felix_kernel::ImportIx(*s), &si_imports[*s])))
                            .collect(),
                    );
                }
                let cl_laws: Vec<ConstructorLaws<'_>> = (0..inst_clauses.len())
                    .map(|i| {
                        let (intro_s, inj_s, _) = &ctor_import_slots[i];
                        ConstructorLaws {
                            intro: (felix_kernel::ImportIx(*intro_s), &si_imports[*intro_s]),
                            injective: inj_s.map(|s| (felix_kernel::ImportIx(s), &si_imports[s])),
                            distinct: &disj_storage[i],
                        }
                    })
                    .collect();
                prove_subterm_induction(
                    pctx,
                    &dt_param_terms,
                    &carrier_in_params,
                    &inst_clauses,
                    (felix_kernel::ImportIx(0), &si_imports[0]),
                    &cl_laws,
                )
            })
            .map_err(&invalid)?;
        let subterm_ind_f = replay_checked_proof(&root, &si_imports, &subterm_ind_p)
            .map_err(CheckingError::KernelReplayFailed)?;

        // 7b. `subterm_well_founded`: `∀params. well_founded_on(carrier, subterm_relation)`
        let wf_imports = [
            lib.relation_laws.relation_membership.clone(),
            lib.relation_laws.relation_bound.clone(),
            lib.relation_laws.binary_relation.clone(),
            lib.relation_laws.induction_converse.clone(),
            subterm_ind_f,
        ];
        let wf_p = crate::kernel_helpers::introduce_set_foralls(&root, param_count, |pctx| {
            let p_vars = crate::kernel_helpers::variables(param_count);
            prove_subterm_well_founded(
                pctx,
                &lib.ops.relations,
                &RelationLaws {
                    relation_membership: (felix_kernel::ImportIx(0), &wf_imports[0]),
                    relation_bound: (felix_kernel::ImportIx(1), &wf_imports[1]),
                    binary_relation: (felix_kernel::ImportIx(2), &wf_imports[2]),
                    induction_converse: (felix_kernel::ImportIx(3), &wf_imports[3]),
                },
                &carrier_in_params,
                &inst_clauses,
                (felix_kernel::ImportIx(4), &wf_imports[4]),
                &p_vars,
            )
        })
        .map_err(&invalid)?;
        let wf_f = replay_checked_proof(&root, &wf_imports, &wf_p)
            .map_err(CheckingError::KernelReplayFailed)?;

        // 7c. `branch_functionality`: `∀params. branch_functionality(...)`
        let mut bf_imports: Vec<FrozenCheckedCore<GlobalId>> = vec![cases_fact];
        let mut bf_slots: Vec<CtorImportSlot> = Vec::with_capacity(inst_clauses.len());
        for i in 0..inst_clauses.len() {
            let intro_s = bf_imports.len();
            bf_imports.push(intro_facts[i].clone());
            let inj_s = inj_facts[i].as_ref().map(|f| {
                let s = bf_imports.len();
                bf_imports.push(f.clone());
                s
            });
            let mut ds = Vec::new();
            for (j, df) in &disj_facts[i] {
                let s = bf_imports.len();
                bf_imports.push(df.clone());
                ds.push((*j, s));
            }
            bf_slots.push((intro_s, inj_s, ds));
        }
        let bf_p = crate::kernel_helpers::introduce_set_foralls(&root, param_count, |pctx| {
            let mut disj_storage: Vec<Vec<(usize, crate::kernel_helpers::ProofImport<'_>)>> =
                Vec::with_capacity(inst_clauses.len());
            for (_, _, ds) in &bf_slots {
                disj_storage.push(
                    ds.iter()
                        .map(|(j, s)| (*j, (felix_kernel::ImportIx(*s), &bf_imports[*s])))
                        .collect(),
                );
            }
            let cl_laws: Vec<ConstructorLaws<'_>> = (0..inst_clauses.len())
                .map(|i| {
                    let (intro_s, inj_s, _) = &bf_slots[i];
                    ConstructorLaws {
                        intro: (felix_kernel::ImportIx(*intro_s), &bf_imports[*intro_s]),
                        injective: inj_s.map(|s| (felix_kernel::ImportIx(s), &bf_imports[s])),
                        distinct: &disj_storage[i],
                    }
                })
                .collect();
            prove_branch_functionality(
                pctx,
                &dt_param_terms,
                &carrier_in_params,
                &inst_clauses,
                &set_branches,
                (felix_kernel::ImportIx(0), &bf_imports[0]),
                &cl_laws,
            )
        })
        .map_err(&invalid)?;
        let bf_f = replay_checked_proof(&root, &bf_imports, &bf_p)
            .map_err(CheckingError::KernelReplayFailed)?;

        // 7d. `relation_step`
        let rs_imports = [
            lib.graph_laws.step_characterization.clone(),
            lib.graph_laws.recursion_function.clone(),
            lib.graph_laws.recursion_domain.clone(),
            lib.graph_laws.recursion_specification.clone(),
            lib.graph_laws.restriction_apply.clone(),
            lib.graph_laws.predecessor_membership.clone(),
            lib.graph_laws.graph_default.clone(),
            bf_f.clone(),
        ];
        let rs_p = crate::kernel_helpers::introduce_set_foralls(&root, param_count, |pctx| {
            let p_vars = crate::kernel_helpers::variables(param_count);
            prove_relation_step(
                pctx,
                &lib.ops,
                &GraphLaws {
                    step_characterization: (felix_kernel::ImportIx(0), &rs_imports[0]),
                    recursion_function: (felix_kernel::ImportIx(1), &rs_imports[1]),
                    recursion_domain: (felix_kernel::ImportIx(2), &rs_imports[2]),
                    recursion_specification: (felix_kernel::ImportIx(3), &rs_imports[3]),
                    restriction_apply: (felix_kernel::ImportIx(4), &rs_imports[4]),
                    predecessor_membership: (felix_kernel::ImportIx(5), &rs_imports[5]),
                    graph_default: (felix_kernel::ImportIx(6), &rs_imports[6]),
                },
                &carrier_in_params,
                &inst_clauses,
                &set_branches,
                (felix_kernel::ImportIx(7), &rs_imports[7]),
                &p_vars,
            )
        })
        .map_err(&invalid)?;
        let rs_f = replay_checked_proof(&root, &rs_imports, &rs_p)
            .map_err(CheckingError::KernelReplayFailed)?;

        // 7e. `graph_specification`: `∀params, x. x ∈ carrier → branch_rel(x, restrl(graph, ...), apply(graph, x))`
        let gs_imports = [
            lib.relation_laws.relation_membership.clone(),
            lib.relation_laws.relation_bound.clone(),
            lib.relation_laws.binary_relation.clone(),
            lib.relation_laws.induction_converse.clone(),
            wf_f,
            lib.graph_laws.recursion_specification.clone(),
            rs_f,
        ];
        let gs_p = crate::kernel_helpers::introduce_set_foralls(&root, param_count, |pctx| {
            let p_vars = crate::kernel_helpers::variables(param_count);
            let guarded = prove_graph_property(
                pctx,
                &lib.ops,
                &RelationLaws {
                    relation_membership: (felix_kernel::ImportIx(0), &gs_imports[0]),
                    relation_bound: (felix_kernel::ImportIx(1), &gs_imports[1]),
                    binary_relation: (felix_kernel::ImportIx(2), &gs_imports[2]),
                    induction_converse: (felix_kernel::ImportIx(3), &gs_imports[3]),
                },
                &carrier_in_params,
                &inst_clauses,
                &set_branches,
                (felix_kernel::ImportIx(4), &gs_imports[4]),
                &p_vars,
                (felix_kernel::ImportIx(5), &gs_imports[5]),
            )?;
            let step_p = crate::kernel_helpers::use_import(
                pctx,
                (felix_kernel::ImportIx(6), &gs_imports[6]),
                &p_vars,
            )?;
            crate::kernel_helpers::mp(guarded, step_p)
        })
        .map_err(&invalid)?;
        let gs_f = replay_checked_proof(&root, &gs_imports, &gs_p)
            .map_err(CheckingError::KernelReplayFailed)?;

        // 7f. Per-constructor equations: raw set equation -> public `{base}_{case}` equation/equivalence!
        let base_label = if !marker.0.is_empty() {
            marker.0.clone()
        } else {
            head_marker
        };
        let mut eq_laws = Vec::with_capacity(inst_clauses.len());
        for (ci, cl) in inst_clauses.iter().enumerate() {
            let ce_imports = [
                lib.relation_laws.relation_membership.clone(),
                lib.relation_laws.relation_bound.clone(),
                lib.relation_laws.binary_relation.clone(),
                lib.relation_laws.induction_converse.clone(),
                lib.graph_laws.step_characterization.clone(),
                lib.graph_laws.recursion_function.clone(),
                lib.graph_laws.recursion_domain.clone(),
                lib.graph_laws.recursion_specification.clone(),
                lib.graph_laws.restriction_apply.clone(),
                lib.graph_laws.predecessor_membership.clone(),
                lib.graph_laws.graph_default.clone(),
                intro_facts[ci].clone(),
                gs_f.clone(),
                bf_f.clone(),
            ];
            let raw_eq_p =
                crate::kernel_helpers::introduce_set_foralls(&root, param_count, |pctx| {
                    let p_vars = crate::kernel_helpers::variables(param_count);
                    prove_constructor_equation(
                        pctx,
                        &lib.ops,
                        &RelationLaws {
                            relation_membership: (felix_kernel::ImportIx(0), &ce_imports[0]),
                            relation_bound: (felix_kernel::ImportIx(1), &ce_imports[1]),
                            binary_relation: (felix_kernel::ImportIx(2), &ce_imports[2]),
                            induction_converse: (felix_kernel::ImportIx(3), &ce_imports[3]),
                        },
                        &GraphLaws {
                            step_characterization: (felix_kernel::ImportIx(4), &ce_imports[4]),
                            recursion_function: (felix_kernel::ImportIx(5), &ce_imports[5]),
                            recursion_domain: (felix_kernel::ImportIx(6), &ce_imports[6]),
                            recursion_specification: (felix_kernel::ImportIx(7), &ce_imports[7]),
                            restriction_apply: (felix_kernel::ImportIx(8), &ce_imports[8]),
                            predecessor_membership: (felix_kernel::ImportIx(9), &ce_imports[9]),
                            graph_default: (felix_kernel::ImportIx(10), &ce_imports[10]),
                        },
                        &carrier_in_params,
                        &inst_clauses,
                        &set_branches,
                        ci,
                        (felix_kernel::ImportIx(11), &ce_imports[11]),
                        &dt_param_terms,
                        (felix_kernel::ImportIx(12), &ce_imports[12]),
                        (felix_kernel::ImportIx(13), &ce_imports[13]),
                        &p_vars,
                    )
                })
                .map_err(&invalid)?;
            let raw_eq_f = replay_checked_proof(&root, &ce_imports, &raw_eq_p)
                .map_err(CheckingError::KernelReplayFailed)?;

            let named_imports = [raw_eq_f, named_def.clone()];
            let named_eq_p = prove_named_constructor_equation(
                &root,
                param_count,
                &result_ty,
                named_id,
                (felix_kernel::ImportIx(1), &named_imports[1]),
                &carrier_in_params,
                &inst_clauses,
                ci,
                &raw_branches[ci],
                &headers,
                &set_eval_in_params,
                (felix_kernel::ImportIx(0), &named_imports[0]),
            )
            .map_err(&invalid)?;
            let eq_name = format!("{base_label}_{}", cl.case_name);
            let eq_replayed = replay_checked_proof(&root, &named_imports, &named_eq_p)
                .map_err(CheckingError::KernelReplayFailed)?;
            let mut dep_imports =
                Vec::with_capacity(ce_imports.len() + si_imports.len() + bf_imports.len() + 1);
            dep_imports.extend(ce_imports.iter().cloned());
            dep_imports.extend(si_imports.iter().cloned());
            dep_imports.extend(bf_imports.iter().cloned());
            dep_imports.push(named_def.clone());
            let provenance = self.record_replayed_fact_dependencies(&eq_replayed, &dep_imports);
            self.insert_fact_alias(eq_name.clone(), eq_replayed.clone())?;
            self.publish_replayed_authority(
                eq_name.clone(),
                KernelConstructionDescriptor::CheckedDerivedConstruction,
                combined_safety,
                provenance,
            );
            eq_laws.push((eq_name, eq_replayed));
        }

        self.recursive_equation_laws.insert(named_id, eq_laws);
        if let CanonicalTerm::Global(carrier_gid) = carrier_in_params.application_spine().0 {
            self.recursive_datatype_carriers
                .insert(named_id, *carrier_gid);
        }
        let mut prec_reqs = Vec::with_capacity(1 + headers.len());
        prec_reqs.push(CanonicalTerm::app(
            CanonicalTerm::app(
                CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                CanonicalTerm::Bound(0),
            ),
            felix_core::shift_canonical(1, 0, &carrier_in_params),
        ));
        for h in &headers {
            prec_reqs.push(felix_core::shift_canonical(1, 0, h));
        }
        self.recursive_preconditions.insert(
            named_id,
            RecursivePrecondition {
                arity: param_count + 1,
                requirements: prec_reqs,
            },
        );
        Ok(())
    }

    /// Discharge a single non-recursive hosted `Defn` call-site formation contract
    /// strictly via kernel-replayed `Notion` search (`G6-B24`, Haskell
    /// `Elaboration.hs:10062-10120`), with ZERO `Obvious` and ZERO ATP fallback.
    fn verify_single_formation_contract_via_notion(
        &mut self,
        base_ctx: &ProofContext<GlobalId>,
        extra_binders: &[CoreType],
        guards: &[CanonicalTerm<GlobalId>],
        requirement: &CanonicalTerm<GlobalId>,
        symbol: &str,
    ) -> Result<(), CheckingError> {
        let mut sub_ctx = base_ctx.clone();
        for ty in extra_binders {
            sub_ctx = sub_ctx.extend_binder(ty.clone());
        }
        for g in guards {
            let g_sc = sub_ctx
                .scoped_term(g)
                .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
            sub_ctx = sub_ctx.extend_hypothesis(g_sc);
        }
        let goal_sc = sub_ctx
            .scoped_term(requirement)
            .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
        let mut tmp_imports = ProofImports::default();
        let proved = self
            .prove_notion(&self.notions, &sub_ctx, &goal_sc, &mut tmp_imports)
            .ok_or_else(|| {
                let loc_hint = self
                    .last_block_location
                    .as_ref()
                    .map(|l| format!(" at line {}", l.line))
                    .unwrap_or_default();
                let req_hint = match requirement.application_spine().0 {
                    CanonicalTerm::Global(gid) => self
                        .closure
                        .lookup_id(*gid)
                        .map(|info| format!(" (requiring `{}`)", info.name))
                        .unwrap_or_default(),
                    _ => String::new(),
                };
                CheckingError::RecursionInvalid(format!(
                    "formation requirement missing for `\\{symbol}`{req_hint}{loc_hint}"
                ))
            })?;
        replay::scoped(&sub_ctx, &tmp_imports, &proved, &goal_sc)?;
        self.note_used_imports_safety(&tmp_imports, proved.derivation());
        Ok(())
    }

    /// Verify all pending `Block::RecursiveDefinition` and non-recursive hosted `Defn`
    /// (`G6-B24`, `R17-G6-P1-2`) call-site formation contracts in the closed ambient context
    /// strictly via pure `Notion` search under `FormationSearchLimits::default()`
    /// (matching Haskell `recursiveFormationContract` -> `dischargeFormationContract`).
    pub(super) fn verify_pending_recursion_preconditions_closed(
        &mut self,
    ) -> Result<(), CheckingError> {
        let precs = std::mem::take(&mut *self.pending_recursion_preconditions.borrow_mut());
        if precs.is_empty() {
            return Ok(());
        }
        let gt = self.closure.global_typing();
        let root_ctx = ProofContext::root(self.foundation.clone(), gt);
        for prec in precs {
            self.verify_single_formation_contract_via_notion(
                &root_ctx,
                &prec.binder_types,
                &prec.guards,
                &prec.requirement,
                &prec.symbol,
            )?;
        }
        Ok(())
    }

    /// Verify all pending `Block::RecursiveDefinition` and hosted `Defn` call-site formation
    /// contracts in an active proof context `ctx` strictly via pure `Notion` search
    /// (`R17-G6-P1-2`, zero `Obvious` tableau refutation, zero ATP calls).
    pub(super) fn verify_pending_recursion_preconditions_in_ctx(
        &mut self,
        ctx: &ProofContext<GlobalId>,
    ) -> Result<(), CheckingError> {
        let precs = std::mem::take(&mut *self.pending_recursion_preconditions.borrow_mut());
        if precs.is_empty() {
            return Ok(());
        }
        let ctx_len = ctx.types().len();
        for prec in precs {
            if prec.binder_types.len() < ctx_len {
                let gt = ctx.global_typing().clone();
                let root_ctx = ProofContext::root(self.foundation.clone(), gt);
                self.verify_single_formation_contract_via_notion(
                    &root_ctx,
                    &prec.binder_types,
                    &prec.guards,
                    &prec.requirement,
                    &prec.symbol,
                )?;
                continue;
            }
            self.verify_single_formation_contract_via_notion(
                ctx,
                &prec.binder_types[ctx_len..],
                &prec.guards,
                &prec.requirement,
                &prec.symbol,
            )?;
        }
        Ok(())
    }

    /// Multi-step pure-kernel ground unfolding of `Block::RecursiveDefinition` constructor
    /// equations for `Justification::Definition` (zero ATP calls, zero TCB expansion).
    pub(super) fn prove_by_recursive_unfolding(
        &self,
        ctx: &ProofContext<GlobalId>,
        rec_imports: &[(felix_kernel::ImportIx, FrozenCheckedCore<GlobalId>)],
        definition_map: Option<&crate::obvious::DefinitionViewMap>,
        goal: &ScopedCheckedCore<GlobalId>,
        auto_imports: &mut ProofImports,
    ) -> Option<BuiltProof<GlobalId>> {
        fn collect_ambient_subterms(
            term: &CanonicalTerm<GlobalId>,
            depth: usize,
            out: &mut Vec<CanonicalTerm<GlobalId>>,
        ) {
            if depth == 0 {
                if !out.contains(term) {
                    out.push(term.clone());
                }
            } else {
                let mut cur = term.clone();
                let mut ok = true;
                for _ in 0..depth {
                    if let Some(u) = unshift_unused_binder(&cur, 0) {
                        cur = u;
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok && !out.contains(&cur) {
                    out.push(cur);
                }
            }
            match term {
                CanonicalTerm::App(f, a) => {
                    collect_ambient_subterms(f, depth, out);
                    collect_ambient_subterms(a, depth, out);
                }
                CanonicalTerm::Not(p) => collect_ambient_subterms(p, depth, out),
                CanonicalTerm::And(l, r)
                | CanonicalTerm::Or(l, r)
                | CanonicalTerm::Imp(l, r)
                | CanonicalTerm::Eq(_, l, r) => {
                    collect_ambient_subterms(l, depth, out);
                    collect_ambient_subterms(r, depth, out);
                }
                CanonicalTerm::Lam(_, b)
                | CanonicalTerm::Forall(_, b)
                | CanonicalTerm::Exists(_, b) => {
                    collect_ambient_subterms(b, depth + 1, out);
                }
                _ => {}
            }
        }

        fn match_lhs_pattern(
            pat: &CanonicalTerm<GlobalId>,
            term: &CanonicalTerm<GlobalId>,
            pat_vars: usize,
            bindings: &mut [Option<CanonicalTerm<GlobalId>>],
        ) -> bool {
            match pat {
                CanonicalTerm::Bound(idx) if *idx < pat_vars => {
                    let slot = pat_vars - 1 - *idx;
                    match &bindings[slot] {
                        None => {
                            bindings[slot] = Some(term.clone());
                            true
                        }
                        Some(existing) => existing == term,
                    }
                }
                CanonicalTerm::App(pf, pa) => match term {
                    CanonicalTerm::App(tf, ta) => {
                        match_lhs_pattern(pf, tf, pat_vars, bindings)
                            && match_lhs_pattern(pa, ta, pat_vars, bindings)
                    }
                    _ => false,
                },
                CanonicalTerm::Global(g1) => matches!(term, CanonicalTerm::Global(g2) if g1 == g2),
                CanonicalTerm::Intrinsic(i1) => {
                    matches!(term, CanonicalTerm::Intrinsic(i2) if i1 == i2)
                }
                _ => pat == term,
            }
        }

        fn subst_partial(
            pat: &CanonicalTerm<GlobalId>,
            pat_vars: usize,
            bindings: &[Option<CanonicalTerm<GlobalId>>],
        ) -> Option<CanonicalTerm<GlobalId>> {
            match pat {
                CanonicalTerm::Bound(idx) if *idx < pat_vars => {
                    bindings[pat_vars - 1 - *idx].clone()
                }
                CanonicalTerm::App(f, a) => Some(CanonicalTerm::app(
                    subst_partial(f, pat_vars, bindings)?,
                    subst_partial(a, pat_vars, bindings)?,
                )),
                CanonicalTerm::Global(_)
                | CanonicalTerm::Intrinsic(_)
                | CanonicalTerm::LogicalSelect(_)
                | CanonicalTerm::OpaqueInteger(_)
                | CanonicalTerm::Falsum
                | CanonicalTerm::Truth => Some(pat.clone()),
                _ => None,
            }
        }

        struct RecRule<'a> {
            imp_ix: felix_kernel::ImportIx,
            fact: &'a FrozenCheckedCore<GlobalId>,
            pat_vars: usize,
            guards: Vec<&'a CanonicalTerm<GlobalId>>,
            lhs_pat: &'a CanonicalTerm<GlobalId>,
        }
        // Separate non-equation formation imports (datatype intros & classifications)
        // from equation rules so guard discharging never unfolds recursive equations.
        let mut guard_imports: Vec<(felix_kernel::ImportIx, FrozenCheckedCore<GlobalId>)> =
            Vec::new();
        let mut rules: Vec<RecRule<'_>> = Vec::new();
        for (ix, fact) in rec_imports {
            let mut cur = fact.term();
            let mut pat_vars = 0usize;
            while let CanonicalTerm::Forall(CoreType::Set, body) = cur {
                pat_vars += 1;
                cur = body;
            }
            fn flatten_conjuncts<'a>(
                term: &'a CanonicalTerm<GlobalId>,
                out: &mut Vec<&'a CanonicalTerm<GlobalId>>,
            ) {
                if let CanonicalTerm::And(l, r) = term {
                    flatten_conjuncts(l.as_ref(), out);
                    flatten_conjuncts(r.as_ref(), out);
                } else {
                    out.push(term);
                }
            }
            let mut guards = Vec::new();
            while let CanonicalTerm::Imp(g, rest) = cur {
                flatten_conjuncts(g.as_ref(), &mut guards);
                cur = rest;
            }
            if let CanonicalTerm::Eq(_, lhs, _) = cur {
                if matches!(lhs.application_spine().0, CanonicalTerm::Global(_)) {
                    rules.push(RecRule {
                        imp_ix: *ix,
                        fact,
                        pat_vars,
                        guards,
                        lhs_pat: lhs.as_ref(),
                    });
                    continue;
                }
            }
            guard_imports.push((*ix, fact.clone()));
        }
        if rules.is_empty() {
            return None;
        }
        let fast_budget = crate::obvious::ObviousBudget {
            focused_work_limit: 50_000,
            refutation_work_limit: 50_000,
            conversion_pool: felix_kernel::ConversionPool::new(200_000),
            ground_term_limit: 4_096,
            branch_node_limit: 64,
            rule_instance_limit: 256,
            fact_domain_limit: 2,
        };

        let saved_auto_len = auto_imports.len();
        let mut cur_ctx = ctx.clone();
        struct CutEntry<'a> {
            prop: ScopedCheckedCore<GlobalId>,
            pf: BuiltProof<GlobalId>,
            imp_ix: felix_kernel::ImportIx,
            fact: &'a FrozenCheckedCore<GlobalId>,
            args: Vec<CanonicalTerm<GlobalId>>,
            dep_cuts: Vec<usize>,
        }
        let mut cuts: Vec<CutEntry<'_>> = Vec::new();
        let mut seen_terms: Vec<CanonicalTerm<GlobalId>> = Vec::new();
        collect_ambient_subterms(goal.term(), 0, &mut seen_terms);
        for h in cur_ctx.hypotheses() {
            collect_ambient_subterms(h.term(), 0, &mut seen_terms);
        }
        let mut frontier = seen_terms.clone();

        for _round in 0..4 {
            let mut next_frontier: Vec<CanonicalTerm<GlobalId>> = Vec::new();
            let mut derived_any = false;
            for sub in &frontier {
                if !matches!(sub.application_spine().0, CanonicalTerm::Global(_)) {
                    continue;
                }
                for rule in &rules {
                    let RecRule {
                        imp_ix,
                        fact,
                        pat_vars,
                        ref guards,
                        lhs_pat,
                    } = *rule;
                    let mut bindings = vec![None; pat_vars];
                    if !match_lhs_pattern(lhs_pat, sub, pat_vars, &mut bindings) {
                        continue;
                    }
                    // Fill any unstored witness variable `w ∈ D` from hypotheses in `cur_ctx`.
                    for slot in 0..bindings.len() {
                        if bindings[slot].is_some() {
                            continue;
                        }
                        let target_idx = pat_vars - 1 - slot;
                        let mut found = None;
                        for g in guards {
                            if let CanonicalTerm::App(mf, dom_pat) = g {
                                if let CanonicalTerm::App(m_op, m_elem) = mf.as_ref() {
                                    if matches!(
                                        m_op.as_ref(),
                                        CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member)
                                    ) && matches!(m_elem.as_ref(), CanonicalTerm::Bound(bidx) if *bidx == target_idx)
                                    {
                                        if let Some(dom_inst) =
                                            subst_partial(dom_pat, pat_vars, &bindings)
                                        {
                                            for hyp in cur_ctx.hypotheses() {
                                                if let CanonicalTerm::App(hmf, hdom) = hyp.term() {
                                                    if let CanonicalTerm::App(hm_op, witness) =
                                                        hmf.as_ref()
                                                    {
                                                        if matches!(
                                                            hm_op.as_ref(),
                                                            CanonicalTerm::Intrinsic(
                                                                CoreIntrinsicTag::Member,
                                                            )
                                                        ) && hdom.as_ref() == &dom_inst
                                                        {
                                                            found = Some(witness.as_ref().clone());
                                                            break;
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            if found.is_some() {
                                break;
                            }
                        }
                        bindings[slot] = found;
                    }
                    if bindings.iter().any(Option::is_none) {
                        continue;
                    }
                    let bound_args: Vec<CanonicalTerm<GlobalId>> =
                        bindings.into_iter().flatten().collect();
                    let derived_pf = (|| -> Option<BuiltProof<GlobalId>> {
                        let mut pf = felix_kernel::imported_proof(&cur_ctx, imp_ix, fact);
                        for b in &bound_args {
                            let arg_sc = cur_ctx.scoped_term(b).ok()?;
                            pf = forall_elimination_proof(pf, arg_sc).ok()?;
                        }
                        while let Some((guard_sc, _)) = open_scoped_implication(pf.statement()) {
                            let guard_pf = crate::obvious::prove_with_origins(
                                crate::obvious::ObviousRequest {
                                    ctx: &cur_ctx,
                                    imports: &guard_imports,
                                    definition_map: None,
                                    definition_views: &[],
                                    local_def_outer_positions: &[],
                                    notions: Some(&self.notions),
                                    auto_imports: Some(auto_imports),
                                    goal: &guard_sc,
                                    requirement: crate::obvious::ProofRequirement::AnyObviousProof,
                                    budget: fast_budget,
                                    policy: crate::obvious::SearchPolicy::production(),
                                    max_depth: 4,
                                },
                            )
                            .result
                            .ok()?;
                            pf = implication_elimination_proof(pf, guard_pf).ok()?;
                        }
                        Some(pf)
                    })();
                    let Some(pf) = derived_pf else {
                        continue;
                    };
                    let eq_prop = pf.statement().clone();
                    if cur_ctx.hypotheses().iter().any(|h| h == &eq_prop) {
                        continue;
                    }
                    if let CanonicalTerm::Eq(_, _, rhs) = eq_prop.term() {
                        let mut new_subs = Vec::new();
                        collect_ambient_subterms(rhs.as_ref(), 0, &mut new_subs);
                        for s in new_subs {
                            if !seen_terms.contains(&s) {
                                seen_terms.push(s.clone());
                                next_frontier.push(s);
                            }
                        }
                    }
                    let prior_len = cuts.len();
                    let (_, pf_hyps) = pf.derivation().used_imports_and_external_hypotheses();
                    let dep_cuts: Vec<usize> = (0..prior_len)
                        .filter(|&i| pf_hyps.contains(&HypothesisIx(prior_len - 1 - i)))
                        .collect();
                    cur_ctx = cur_ctx.extend_hypothesis(eq_prop.clone());
                    cuts.push(CutEntry {
                        prop: eq_prop,
                        pf,
                        imp_ix,
                        fact,
                        args: bound_args,
                        dep_cuts,
                    });
                    derived_any = true;
                }
            }
            if derived_any {
                // Reject vacuous proofs that touch zero unfolded recursive equation cuts
                // (`R14-G6-P1-3`) AND strip unused cuts before wrapping (`R19-G3-P2-5`) so
                // dead beta-redexes can never leak uncited classification provenance or
                // escape taint into the final kernel derivation.
                if let Ok(mut final_pf) =
                    crate::obvious::prove_with_origins(crate::obvious::ObviousRequest {
                        ctx: &cur_ctx,
                        imports: &[],
                        definition_map,
                        definition_views: &[],
                        local_def_outer_positions: &self.local_def_hyp_positions,
                        notions: None,
                        auto_imports: Some(auto_imports),
                        goal,
                        requirement: crate::obvious::ProofRequirement::AnyObviousProof,
                        budget: fast_budget,
                        policy: crate::obvious::SearchPolicy::production(),
                        max_depth: 4,
                    })
                    .result
                {
                    let cut_len = cuts.len();
                    let (_, used_hyps) =
                        final_pf.derivation().used_imports_and_external_hypotheses();
                    let mut needed = vec![false; cut_len];
                    let mut dep_stack: Vec<usize> = (0..cut_len)
                        .filter(|&idx| used_hyps.contains(&HypothesisIx(cut_len - 1 - idx)))
                        .collect();
                    while let Some(idx) = dep_stack.pop() {
                        if needed[idx] {
                            continue;
                        }
                        needed[idx] = true;
                        for &d in &cuts[idx].dep_cuts {
                            if !needed[d] {
                                dep_stack.push(d);
                            }
                        }
                    }
                    if needed.iter().any(|&b| b) {
                        if needed.iter().all(|&b| b) {
                            for entry in cuts.into_iter().rev() {
                                let imp =
                                    implication_introduction_proof(entry.prop, final_pf).ok()?;
                                final_pf = implication_elimination_proof(imp, entry.pf).ok()?;
                            }
                            return Some(final_pf);
                        }
                        // Replay strictly the needed cut closure in a clean context with clean
                        // `auto_imports` so zero unused cuts or guard imports survive!
                        auto_imports.truncate(saved_auto_len);
                        let mut compact_ctx = ctx.clone();
                        let mut compact_cuts: Vec<(
                            ScopedCheckedCore<GlobalId>,
                            BuiltProof<GlobalId>,
                        )> = Vec::new();
                        let mut replay_ok = true;
                        for (idx, entry) in cuts.iter().enumerate() {
                            if !needed[idx] {
                                continue;
                            }
                            let Some(pf) = (|| -> Option<BuiltProof<GlobalId>> {
                                let mut pf = felix_kernel::imported_proof(
                                    &compact_ctx,
                                    entry.imp_ix,
                                    entry.fact,
                                );
                                for b in &entry.args {
                                    let arg_sc = compact_ctx.scoped_term(b).ok()?;
                                    pf = forall_elimination_proof(pf, arg_sc).ok()?;
                                }
                                while let Some((guard_sc, _)) =
                                    open_scoped_implication(pf.statement())
                                {
                                    let guard_pf = crate::obvious::prove_with_origins(
                                        crate::obvious::ObviousRequest {
                                            ctx: &compact_ctx,
                                            imports: &guard_imports,
                                            definition_map: None,
                                            definition_views: &[],
                                            local_def_outer_positions: &[],
                                            notions: Some(&self.notions),
                                            auto_imports: Some(auto_imports),
                                            goal: &guard_sc,
                                            requirement:
                                                crate::obvious::ProofRequirement::AnyObviousProof,
                                            budget: fast_budget,
                                            policy: crate::obvious::SearchPolicy::production(),
                                            max_depth: 4,
                                        },
                                    )
                                    .result
                                    .ok()?;
                                    pf = implication_elimination_proof(pf, guard_pf).ok()?;
                                }
                                Some(pf)
                            })() else {
                                replay_ok = false;
                                break;
                            };
                            let prop = pf.statement().clone();
                            compact_ctx = compact_ctx.extend_hypothesis(prop.clone());
                            compact_cuts.push((prop, pf));
                        }
                        if replay_ok {
                            if let Ok(mut compact_pf) =
                                crate::obvious::prove_with_origins(crate::obvious::ObviousRequest {
                                    ctx: &compact_ctx,
                                    imports: &[],
                                    definition_map,
                                    definition_views: &[],
                                    local_def_outer_positions: &self.local_def_hyp_positions,
                                    notions: None,
                                    auto_imports: Some(auto_imports),
                                    goal,
                                    requirement: crate::obvious::ProofRequirement::AnyObviousProof,
                                    budget: fast_budget,
                                    policy: crate::obvious::SearchPolicy::production(),
                                    max_depth: 4,
                                })
                                .result
                            {
                                for (prop, pf) in compact_cuts.into_iter().rev() {
                                    let imp =
                                        implication_introduction_proof(prop, compact_pf).ok()?;
                                    compact_pf = implication_elimination_proof(imp, pf).ok()?;
                                }
                                return Some(compact_pf);
                            }
                        }
                        auto_imports.truncate(saved_auto_len);
                        return None;
                    }
                }
            }
            if next_frontier.is_empty() {
                break;
            }
            frontier = next_frontier;
        }
        None
    }

    /// Discharge all queued relational-replacement functionality obligations
    /// (`∀x ∈ A. ∀y1, y2. (R(x, y1) ∧ R(x, y2)) → y1 = y2`) closed over their ambient
    /// binders, returning the proved closed functionality propositions in order.
    pub(super) fn discharge_pending_relational_obligations_closed(
        &mut self,
        marker: &str,
    ) -> Result<Vec<FrozenCheckedCore<GlobalId>>, CheckingError> {
        self.verify_pending_recursion_preconditions_closed()?;
        let obls = std::mem::take(&mut *self.pending_relational_obligations.borrow_mut());
        if obls.is_empty() {
            return Ok(Vec::new());
        }
        let gt = self.closure.global_typing();
        let root_ctx = ProofContext::root(self.foundation.clone(), gt.clone());
        let label = if marker.is_empty() {
            "relational_replacement_functionality".to_string()
        } else {
            format!("{marker}_relational_replacement")
        };
        let mut proved = Vec::with_capacity(obls.len());
        for (binder_tys, func) in obls {
            let mut closed = func;
            for ty in binder_tys.into_iter().rev() {
                closed = CanonicalTerm::forall(ty, closed);
            }
            let frozen = check_canonical_core(&gt, &closed)
                .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
            let scoped = frozen.embed_in_context(CoreContext::empty());
            let fact = self.audit_closed_fact(&frozen, |driver| {
                let mut auto_imps = ProofImports::default();
                let built = driver.discharge_auxiliary(
                    &label,
                    &root_ctx,
                    &scoped,
                    &mut auto_imps,
                    crate::proof_archive::local::Kind::ReplacePred,
                )?;
                let fact = built.statement().close().ok_or_else(|| {
                    CheckingError::KernelReplayFailed("open relational replacement proof".into())
                })?;
                driver.note_used_imports_safety(&auto_imps, built.derivation());
                Ok(fact)
            })?;
            proved.push(fact);
        }
        Ok(proved)
    }

    /// Discharge all queued relational-replacement functionality obligations in an active
    /// proof `ctx` (preserving all local hypotheses in scope), returning the checked
    /// `BuiltProof`s of obligations residing in `ctx`.
    pub(super) fn discharge_pending_relational_obligations_in_ctx(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        auto_imports: &mut ProofImports,
    ) -> Result<Vec<BuiltProof<GlobalId>>, CheckingError> {
        self.verify_pending_recursion_preconditions_in_ctx(ctx)?;
        let obls = std::mem::take(&mut *self.pending_relational_obligations.borrow_mut());
        if obls.is_empty() {
            return Ok(Vec::new());
        }
        let ctx_len = ctx.types().len();
        let label = if marker.is_empty() {
            "relational_replacement_functionality".to_string()
        } else {
            format!("{marker}_relational_replacement")
        };
        let mut proved = Vec::with_capacity(obls.len());
        for (binder_tys, func) in obls {
            if binder_tys.len() < ctx_len {
                let mut closed = func;
                for ty in binder_tys.into_iter().rev() {
                    closed = CanonicalTerm::forall(ty, closed);
                }
                let frozen = check_canonical_core(ctx.global_typing(), &closed)
                    .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
                let prev = self.active_auto_origin.replace("ReplacePred".to_string());
                let r = self.discharge_auto_with_mode(&label, &frozen, None, true);
                self.active_auto_origin = prev;
                r?;
                continue;
            }
            let mut term_in_ctx = func;
            for ty in binder_tys[ctx_len..].iter().rev() {
                term_in_ctx = CanonicalTerm::forall(ty.clone(), term_in_ctx);
            }
            let obl_scoped = ctx
                .scoped_term(&term_in_ctx)
                .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
            let pf = self.discharge_auxiliary(
                &label,
                ctx,
                &obl_scoped,
                auto_imports,
                crate::proof_archive::local::Kind::ReplacePred,
            )?;
            self.note_used_imports_safety(auto_imports, pf.derivation());
            proved.push(pf);
        }
        Ok(proved)
    }
}
