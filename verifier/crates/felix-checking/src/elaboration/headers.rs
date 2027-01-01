//! Elaborate and validate assumptions and declaration headers.
use super::*;

/// Elaborate one declaration/claim header `Asm` against an existing `scope`,
/// returning its compiled guard propositions (omitting neutral `Truth`, and
/// emitting any `such_that` / `residual` as a separate trailing guard row) and
/// updating `scope.struct_owners` with any newly introduced structure annotations.
///
/// Matches Haskell `compileHeaderAssumptionCompiled` (`Elaboration.hs:6229-6465`).
pub fn elaborate_header_assumption_guards(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    asm: &Asm,
    mode: HeaderAssumptionMode,
    env: ElaborationEnv<'_>,
) -> Result<Vec<CanonicalTerm<GlobalId>>, ElaborationError> {
    if mode == HeaderAssumptionMode::Definition
        && matches!(asm, Asm::Suppose(_) | Asm::LetEq(_, _) | Asm::LetThe(_, _))
    {
        return Err(ElaborationError::UnsupportedSyntax(
            "guarded transparent definitions are not supported".into(),
        ));
    }
    match asm {
        Asm::Suppose(s) => {
            let hyp = elaborate_stmt_raw(closure, scope, s, env)?;
            register_asserted_structs_from_guard(scope, Some(s), &hyp, env)?;
            Ok(vec![hyp])
        }
        Asm::LetIn(vars, bound_expr) => {
            let mut idxs = Vec::with_capacity(vars.len());
            for v in vars {
                let k = v.name_key();
                let Some((idx, _)) = scope.lookup_debruijn(&k) else {
                    env.record_error_location(v.location());
                    return Err(ElaborationError::UnboundVariable(k));
                };
                idxs.push(idx);
            }
            let target = elaborate_expr_raw(closure, scope, bound_expr, env)?;
            let target = membership_domain(scope, target, env)?;
            let mut guards = Vec::with_capacity(idxs.len());
            for idx in idxs {
                guards.push(CanonicalTerm::app(
                    CanonicalTerm::app(
                        CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                        CanonicalTerm::Bound(idx),
                    ),
                    target.clone(),
                ));
            }
            Ok(guards)
        }
        Asm::LetRelation(vars, rel, bound_expr) => {
            // Haskell `Elaboration.hs:6271-6308` (`R12-G3-10`): reject fixed semantic
            // relations (`=`, `\neq`, `\in`, `\notin`) and `Relation::Expr` in `LetRelation`.
            match rel {
                Relation::Expr(_, _) => {
                    return Err(ElaborationError::UnsupportedSyntax(
                        "expression-valued relation is not permitted in `Let` relation binder"
                            .into(),
                    ));
                }
                Relation::Symbol(_, sym, _) if fixed_semantic_relation(sym).is_some() => {
                    return Err(ElaborationError::UnsupportedSyntax(format!(
                        "fixed semantic relation `{}` is not permitted in `Let` relation binder",
                        sym.token.to_display_text()
                    )));
                }
                Relation::Symbol(_, _, _) => {}
            }
            let mut idxs = Vec::with_capacity(vars.len());
            let mut var_keys = Vec::with_capacity(vars.len());
            for v in vars {
                let k = v.name_key();
                let Some((idx, _)) = scope.lookup_debruijn(&k) else {
                    env.record_error_location(v.location());
                    return Err(ElaborationError::UnboundVariable(k));
                };
                idxs.push(idx);
                var_keys.push(k);
            }
            let rhs_struct = expr_struct_marker(bound_expr, closure, scope, env);
            for k in &var_keys {
                let lhs_struct = scope.struct_marker_of(k).map(str::to_string);
                check_relation_struct_soundness(
                    rel,
                    lhs_struct,
                    rhs_struct.clone(),
                    closure,
                    scope,
                    env,
                )?;
            }
            let target = elaborate_expr_raw(closure, scope, bound_expr, env)?;
            let mut guards = Vec::with_capacity(idxs.len());
            for idx in idxs {
                let g = apply_relation_raw(
                    closure,
                    scope,
                    Sign::Positive,
                    rel,
                    CanonicalTerm::Bound(idx),
                    target.clone(),
                    env,
                )?;
                guards.push(g);
            }
            Ok(guards)
        }
        Asm::LetEq(var, rhs_expr) => {
            let key = var.name_key();
            let Some((idx, _)) = scope.lookup_debruijn(&key) else {
                env.record_error_location(var.location());
                return Err(ElaborationError::UnboundVariable(key));
            };
            let rhs_struct = expr_struct_marker(rhs_expr, closure, scope, env);
            let rhs = elaborate_expr_raw(closure, scope, rhs_expr, env)?;
            let rhs_struct =
                rhs_struct.or_else(|| asserted_struct_marker_for_core(closure, scope, &rhs, env));
            let eq_guard = CanonicalTerm::eq_term(CoreType::Set, CanonicalTerm::Bound(idx), rhs);
            if let Some(sm) = rhs_struct {
                if scope.struct_marker_of(&key).is_none() {
                    scope.mark_record_only(idx, sm);
                }
            }
            Ok(vec![eq_guard])
        }
        Asm::LetNoun(vars, np) => {
            if !vars.is_empty() && !np.names.is_empty() {
                if vars.len() > 1 {
                    return Err(ElaborationError::UnsupportedSyntax(
                        "grouped subjects cannot share a named noun phrase alias".into(),
                    ));
                }
                let v_key = vars[0].name_key();
                if scope.lookup_debruijn(&v_key).is_none() {
                    env.record_error_location(vars[0].location());
                    return Err(ElaborationError::UnboundVariable(v_key));
                }
                let st = Stmt::Noun {
                    polarity: Sign::Positive,
                    args: vec![Term::Expr(Expr::Var(vars[0].clone()))],
                    noun: Box::new(np.clone()),
                };
                let guard = elaborate_stmt_raw(closure, scope, &st, env)?;
                register_asserted_structs_from_guard(scope, Some(&st), &guard, env)?;
                return Ok(if guard == CanonicalTerm::Truth {
                    Vec::new()
                } else {
                    vec![guard]
                });
            }
            let var_syms: &[VarSymbol] = if !vars.is_empty() { vars } else { &np.names };
            let mut idxs = Vec::with_capacity(var_syms.len());
            for v in var_syms {
                let k = v.name_key();
                let Some((idx, _)) = scope.lookup_debruijn(&k) else {
                    env.record_error_location(v.location());
                    return Err(ElaborationError::UnboundVariable(k));
                };
                idxs.push(idx);
            }
            let is_plain_set = is_builtin_set_noun(&np.noun.item)
                && np.left_adjs.is_empty()
                && np.right_adjs.is_empty()
                && matches!(np.bound, Bound::Unbounded)
                && np.such_that.is_none();
            if is_plain_set {
                return Ok(Vec::new());
            }
            let is_struct_noun = phrases::is_structure_noun(np, env);
            let saved_owners = scope.struct_owners_len();
            let res = (|| -> Result<Vec<CanonicalTerm<GlobalId>>, ElaborationError> {
                let mut guards = Vec::new();
                for idx in idxs {
                    let head = elaborate_noun_subject_components(
                        closure,
                        scope,
                        CanonicalTerm::Bound(idx),
                        None,
                        np,
                        None,
                        env,
                    )?;
                    let g = CanonicalTerm::conjunction(head.parts());
                    if is_struct_noun {
                        scope.mark_record_only(idx, np.noun.item.marker.0.clone());
                    }
                    if g != CanonicalTerm::Truth {
                        register_asserted_structs_from_guard(scope, None, &g, env)?;
                        guards.push(g);
                    }
                }
                if let Some(st) = &np.such_that {
                    let st_term = elaborate_residual(closure, scope, &guards, st, env)?;
                    if st_term != CanonicalTerm::Truth {
                        register_asserted_structs_from_guard(scope, Some(st), &st_term, env)?;
                        guards.push(st_term);
                    }
                }
                Ok(guards)
            })();
            if res.is_err() {
                scope.truncate_struct_owners(saved_owners);
            }
            res
        }
        Asm::LetStruct(vars, snp) => {
            // Matching Haskell `Elaboration.hs:6340-6347`: resolve the structure
            // annotation's parameter expressions BEFORE looking up `vars` so
            // parameterized structures like `Let $V$ be a vector space over $K$`
            // discover `$K$` before `$V$`.
            let core_info = closure
                .lookup_name(&snp.core.phrase.marker.0)
                .ok_or_else(|| ElaborationError::UnknownSymbol(snp.core.phrase.marker.0.clone()))?;
            let expected_arity = core_type_arity(&core_info.core_type);
            let extra_slots = expected_arity.saturating_sub(1);
            if snp.core.arguments.len() != extra_slots {
                return Err(ElaborationError::StructureSoundness(format!(
                    "structure `{}` expects {extra_slots} parameter(s), found {}",
                    snp.core.phrase.marker.0,
                    snp.core.arguments.len()
                )));
            }
            let mut core_args = Vec::with_capacity(extra_slots);
            for arg in &snp.core.arguments {
                core_args.push(elaborate_term_expr(closure, scope, arg, env)?);
            }
            let mut resolved_vars = Vec::with_capacity(vars.len());
            for v in vars {
                let k = v.name_key();
                let Some((idx, _)) = scope.lookup_debruijn(&k) else {
                    env.record_error_location(v.location());
                    return Err(ElaborationError::UnboundVariable(k));
                };
                resolved_vars.push((k, idx));
            }
            let mut seen_in_group = std::collections::BTreeSet::new();
            for (k, _) in &resolved_vars {
                if !seen_in_group.insert(k.clone())
                    || scope.designated_struct_marker_of(k).is_some()
                {
                    return Err(ElaborationError::StructureSoundness(format!(
                        "structure binder `{k}` is annotated more than once"
                    )));
                }
            }
            let struct_marker = snp.core.phrase.marker.0.clone();
            let mut guards = Vec::new();
            for (k, idx) in &resolved_vars {
                let subj_term = CanonicalTerm::Bound(*idx);
                let mut acc =
                    CanonicalTerm::app(CanonicalTerm::Global(core_info.id), subj_term.clone());
                for a in &core_args {
                    acc = CanonicalTerm::app(acc, a.clone());
                }
                let parts = structure_head(closure, scope, subj_term, acc, Some(k), snp, env)?;
                guards.push(CanonicalTerm::conjunction(parts));
            }
            let saved_before_publish = scope.struct_owners_len();
            for (k, _) in &resolved_vars {
                scope.mark_var_as_struct(k.clone(), struct_marker.clone());
            }
            if let Some(res) = &snp.residual {
                let res_term = match elaborate_residual(closure, scope, &guards, res, env) {
                    Ok(t) => t,
                    Err(e) => {
                        scope.truncate_struct_owners(saved_before_publish);
                        return Err(e);
                    }
                };
                if res_term != CanonicalTerm::Truth {
                    if let Err(e) =
                        register_asserted_structs_from_guard(scope, Some(res), &res_term, env)
                    {
                        scope.truncate_struct_owners(saved_before_publish);
                        return Err(e);
                    }
                    guards.push(res_term);
                }
            }
            Ok(guards)
        }
        Asm::LetThe(_var, _fun) => {
            // Matching Haskell `Elaboration.hs:6335-6337` (`ElaborationUnsupportedHeaderAssumption`):
            // never silently drop the function constraint of `Let $y$ be the <fun> of ...`.
            Err(ElaborationError::UnsupportedSyntax(
                "header assumption `Let ... be the ...` is not supported".into(),
            ))
        }
    }
}

/// Tuple `(binder_position, struct_marker, evidence)` tracked by `ElaborationScope`.
pub type StructOwnerEntry = (usize, String, StructVarEvidence);

/// Elaborate a sequence of claim `Asm` headers and a conclusion `Stmt` in an
/// already-populated prenex `scope`, returning `(implication_term, header_guard_count,
/// header_struct_owners)`.
pub(super) fn collect_referenced_inline_abbrs(
    root: &CanonicalTerm<GlobalId>,
    abbrs: Option<&std::collections::BTreeMap<GlobalId, FrozenCheckedCore<GlobalId>>>,
) -> Vec<GlobalId> {
    let Some(abbrs) = abbrs else {
        return Vec::new();
    };
    if abbrs.is_empty() {
        return Vec::new();
    }
    let mut found = std::collections::BTreeSet::new();
    let mut seen = std::collections::HashSet::new();
    let mut stack = vec![root];
    while let Some(cur) = stack.pop() {
        if !seen.insert(cur as *const CanonicalTerm<GlobalId> as usize) {
            continue;
        }
        match cur {
            CanonicalTerm::Global(gid) => {
                if abbrs.contains_key(gid) {
                    found.insert(*gid);
                }
            }
            CanonicalTerm::Not(a)
            | CanonicalTerm::Lam(_, a)
            | CanonicalTerm::Forall(_, a)
            | CanonicalTerm::Exists(_, a) => stack.push(a.as_ref()),
            CanonicalTerm::And(l, r)
            | CanonicalTerm::Or(l, r)
            | CanonicalTerm::Imp(l, r)
            | CanonicalTerm::Eq(_, l, r)
            | CanonicalTerm::App(l, r) => {
                stack.push(r.as_ref());
                stack.push(l.as_ref());
            }
            CanonicalTerm::Bound(_)
            | CanonicalTerm::Intrinsic(_)
            | CanonicalTerm::LogicalSelect(_)
            | CanonicalTerm::OpaqueInteger(_)
            | CanonicalTerm::Falsum
            | CanonicalTerm::Truth => {}
        }
    }
    found.into_iter().collect()
}

type PrenexElaborationResult = (
    CanonicalTerm<GlobalId>,
    usize,
    Vec<StructOwnerEntry>,
    Vec<(usize, Vec<GlobalId>)>,
    Vec<GlobalId>,
    Vec<usize>,
);

pub(super) fn elaborate_assumptions_and_body_prenex(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    assumptions: &[Asm],
    body: &Stmt,
    env: ElaborationEnv<'_>,
) -> Result<PrenexElaborationResult, ElaborationError> {
    let saved_guards = scope.active_guards_len();
    let res = (|| -> Result<PrenexElaborationResult, ElaborationError> {
        let mut guards = Vec::new();
        let mut expanded_abbr_guards = Vec::new();
        let mut header_let_eq_positions = Vec::new();
        let mut header_env = env;
        header_env.expected_struct_schema = None;
        for asm in assumptions {
            let is_let_eq = matches!(asm, Asm::LetEq(_, _));
            let batch = elaborate_header_assumption_guards(
                closure,
                scope,
                asm,
                HeaderAssumptionMode::Claim,
                header_env,
            )?;
            for g in &batch {
                if is_let_eq {
                    header_let_eq_positions.push(guards.len());
                }
                let ids = collect_referenced_inline_abbrs(g, env.abbreviations);
                if !ids.is_empty() {
                    expanded_abbr_guards.push((guards.len(), ids));
                }
                scope.push_guard(g.clone());
                guards.push(g.clone());
            }
        }
        let header_guard_count = guards.len();
        let header_struct_owners = scope.struct_owners_snapshot();
        let mut acc = elaborate_stmt_raw(closure, scope, body, env)?;
        let body_expanded_abbrs = collect_referenced_inline_abbrs(&acc, env.abbreviations);
        for g in guards.into_iter().rev() {
            acc = CanonicalTerm::imp(g, acc);
        }
        Ok((
            acc,
            header_guard_count,
            header_struct_owners,
            expanded_abbr_guards,
            body_expanded_abbrs,
            header_let_eq_positions,
        ))
    })();
    scope.truncate_guards(saved_guards);
    res
}

/// Elaborate a hosted predicate definition's header assumptions and body statement
/// into a single checked Core proposition `conjoinCompiled (headers <> [body])`
/// (matching Haskell `compilePredicateDefinition`, `Elaboration.hs:5536-5556`).
pub fn elaborate_predicate_defn_checked_with_env(
    closure: &ObjectClosure,
    gt: &GlobalTyping<GlobalId>,
    scope: &mut ElaborationScope,
    assumptions: &[Asm],
    body: &Stmt,
    body_struct_vars: &[(String, String)],
    env: ElaborationEnv<'_>,
) -> Result<(ScopedCheckedCore<GlobalId>, Vec<CanonicalTerm<GlobalId>>), ElaborationError> {
    let saved_guards = scope.active_guards_len();
    let saved_owners = scope.struct_owners_len();
    let mut parts = Vec::new();
    for asm in assumptions {
        let batch = match elaborate_header_assumption_guards(
            closure,
            scope,
            asm,
            HeaderAssumptionMode::Definition,
            env,
        ) {
            Ok(b) => b,
            Err(e) => {
                scope.truncate_struct_owners(saved_owners);
                scope.truncate_guards(saved_guards);
                return Err(e);
            }
        };
        for g in &batch {
            scope.push_guard(g.clone());
        }
        parts.extend(batch);
    }
    for (v, sm) in body_struct_vars {
        if scope.struct_marker_of(v).is_none() {
            if let Some((idx, _)) = scope.lookup_debruijn(v) {
                scope.mark_record_only(idx, sm.clone());
            }
        }
    }
    let body_res = elaborate_hosted_predicate_stmt_raw(closure, scope, body, env);
    let header_guards: Vec<CanonicalTerm<GlobalId>> = parts
        .iter()
        .filter(|g| **g != CanonicalTerm::Truth)
        .cloned()
        .collect();
    let final_res = (|| -> Result<ScopedCheckedCore<GlobalId>, ElaborationError> {
        let bt = body_res?;
        check_guarded_body_struct_soundness_if_compound(closure, scope, &parts, &bt, env)?;
        parts.push(bt);
        let raw = CanonicalTerm::conjunction(parts);
        finalize_and_check_elaborated_term(closure, gt, scope, raw, env)
    })();
    scope.truncate_struct_owners(saved_owners);
    scope.truncate_guards(saved_guards);
    Ok((final_res?, header_guards))
}

/// Compile the outer positive conjunction spine of a hosted predicate body left-to-right
/// so earlier conjuncts serve as formation guards for later conjuncts (matching Haskell
/// `compileHostedPredicateStatement`, `Elaboration.hs:5643-5657`, `R12-G3-7`).
fn elaborate_hosted_predicate_stmt_raw(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    stmt: &Stmt,
    env: ElaborationEnv<'_>,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    let mut leaves: Vec<&Stmt> = Vec::new();
    let mut work = vec![stmt];
    while let Some(cur) = work.pop() {
        if let Stmt::Connected {
            connective: Connective::Conjunction,
            left,
            right,
            ..
        } = cur
        {
            work.push(right.as_ref());
            work.push(left.as_ref());
        } else {
            leaves.push(cur);
        }
    }
    if leaves.len() <= 1 {
        return elaborate_stmt_raw(closure, scope, stmt, env);
    }
    scope.with_local_evidence(|scope| {
        let mut compiled = Vec::with_capacity(leaves.len());
        for leaf in leaves {
            let t = elaborate_stmt_raw(closure, scope, leaf, env)?;
            if !compiled.is_empty() {
                check_guarded_body_struct_soundness_if_compound(
                    closure, scope, &compiled, &t, env,
                )?;
            }
            scope.push_guard(t.clone());
            register_asserted_structs_from_guard(scope, Some(leaf), &t, env)?;
            compiled.push(t);
        }
        Ok(CanonicalTerm::conjunction(compiled))
    })
}

/// Validate declaration header assumptions in `scope` under `mode`, updating
/// `scope` with any `LetStruct` designations, aliases, and active header guards
/// while checking all header variables, core typing (`CoreType::Prop`),
/// `StructureSoundness`, and recursive global saturation.
pub fn validate_header_assumptions_with_mode(
    closure: &ObjectClosure,
    gt: &GlobalTyping<GlobalId>,
    scope: &mut ElaborationScope,
    assumptions: &[Asm],
    mode: HeaderAssumptionMode,
    env: ElaborationEnv<'_>,
) -> Result<(), ElaborationError> {
    let saved_guards = scope.active_guards_len();
    let saved_owners = scope.struct_owners_len();
    for asm in assumptions {
        let batch = match elaborate_header_assumption_guards(closure, scope, asm, mode, env) {
            Ok(b) => b,
            Err(e) => {
                scope.truncate_struct_owners(saved_owners);
                scope.truncate_guards(saved_guards);
                return Err(e);
            }
        };
        for g in batch {
            let checked = match finalize_and_check_elaborated_term(closure, gt, scope, g, env) {
                Ok(c) => c,
                Err(e) => {
                    scope.truncate_struct_owners(saved_owners);
                    scope.truncate_guards(saved_guards);
                    return Err(e);
                }
            };
            if *checked.core_type() != CoreType::Prop {
                scope.truncate_struct_owners(saved_owners);
                scope.truncate_guards(saved_guards);
                return Err(ElaborationError::CoreCheck(
                    CoreCheckError::ExpectedCoreType {
                        expected: CoreType::Prop,
                        actual: checked.core_type().clone(),
                    },
                ));
            }
            scope.push_guard(checked.term().clone());
        }
    }
    Ok(())
}

/// Validate a hosted set-term definition's header assumptions (`Defn::Op` / `Defn::Fun`),
/// updating `scope` with any `LetStruct` designations and active header guards while
/// checking all header variables, core typing (`CoreType::Prop`), `StructureSoundness`,
/// and recursive global saturation (matching Haskell `compileHostedSetTermDefinition`).
pub fn validate_set_term_defn_headers(
    closure: &ObjectClosure,
    gt: &GlobalTyping<GlobalId>,
    scope: &mut ElaborationScope,
    assumptions: &[Asm],
    env: ElaborationEnv<'_>,
) -> Result<(), ElaborationError> {
    validate_header_assumptions_with_mode(
        closure,
        gt,
        scope,
        assumptions,
        HeaderAssumptionMode::Definition,
        env,
    )
}
