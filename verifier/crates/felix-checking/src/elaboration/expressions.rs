//! Typed expression dispatch, set builders and structure operations.
use super::*;

fn elaborate_typed_expr_raw(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    te: &TypedExpression,
    env: ElaborationEnv<'_>,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    match te {
        TypedExpression::Expr(e) => elaborate_expr_raw(closure, scope, e, env),
        TypedExpression::Formula(f) => elaborate_formula_raw(closure, scope, f, env),
    }
}

#[inline(never)]
fn validate_struct_application_args(
    app: &felix_syntax::StructApplication<Expr>,
    reg: &StructureRegistry,
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    env: ElaborationEnv<'_>,
) -> Result<(), ElaborationError> {
    let schema = reg.get(&app.phrase.marker.0).ok_or_else(|| {
        ElaborationError::StructureSoundness(format!(
            "unknown structure schema `{}`",
            app.phrase.marker.0
        ))
    })?;
    if app.arguments.len() != schema.param_count {
        return Err(ElaborationError::StructureSoundness(format!(
            "structure `{}` expects {} parameter(s), got {}",
            app.phrase.marker.0,
            schema.param_count,
            app.arguments.len()
        )));
    }
    if app.arguments.is_empty() {
        return Ok(());
    }
    for arg in &app.arguments {
        let raw = elaborate_expr_raw(closure, scope, arg, env)?;
        check_set_argument(closure, scope, &raw, env)?;
    }
    Ok(())
}

/// Check a real argument before a template, alias or tautological set noun
/// can erase it. This uses its original binders and never elaborates it again.
pub(super) fn check_set_argument(
    closure: &ObjectClosure,
    scope: &ElaborationScope,
    raw: &CanonicalTerm<GlobalId>,
    env: ElaborationEnv<'_>,
) -> Result<(), ElaborationError> {
    let checked = finalize_and_check_elaborated_term(
        closure,
        &closure.global_typing(),
        scope,
        raw.clone(),
        env,
    )?;
    if *checked.core_type() != CoreType::Set {
        return Err(ElaborationError::CoreCheck(
            CoreCheckError::ExpectedCoreType {
                expected: CoreType::Set,
                actual: checked.core_type().clone(),
            },
        ));
    }
    Ok(())
}

pub(super) fn elaborate_expr_raw(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    expr: &Expr,
    mut env: ElaborationEnv<'_>,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    let allow_replace_pred = env.allow_outer_replace_pred;
    let expected_struct_schema = env.expected_struct_schema;
    let ast_depth = env.ast_depth;
    env.allow_outer_replace_pred = false;
    env.expected_struct_schema = None;
    elaborate_expr_raw_ref(
        closure,
        scope,
        expr,
        &env,
        ast_depth,
        allow_replace_pred,
        expected_struct_schema,
    )
}

fn elaborate_expr_raw_ref(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    expr: &Expr,
    env: &ElaborationEnv<'_>,
    ast_depth: usize,
    allow_replace_pred: bool,
    expected_struct_schema: Option<&str>,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    elaborate_expr_raw_ref_inner(
        closure,
        scope,
        expr,
        env,
        ast_depth,
        allow_replace_pred,
        expected_struct_schema,
    )
    .inspect_err(|_| env.record_error_location(expr.location()))
}

fn elaborate_expr_raw_ref_inner(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    expr: &Expr,
    env: &ElaborationEnv<'_>,
    ast_depth: usize,
    allow_replace_pred: bool,
    expected_struct_schema: Option<&str>,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    if ast_depth >= MAX_ELAB_AST_DEPTH {
        return Err(ElaborationError::UnsupportedSyntax(format!(
            "AST nesting depth limit ({MAX_ELAB_AST_DEPTH}) exceeded during elaboration"
        )));
    }
    let next_depth = ast_depth + 1;
    match expr {
        Expr::Var(vs) => {
            let name = vs.name_key();
            if let Some((idx, _)) = scope.lookup_debruijn(&name) {
                Ok(CanonicalTerm::Bound(idx))
            } else {
                Err(ElaborationError::UnboundVariable(name))
            }
        }
        Expr::NaturalNumeral(_, n) => {
            natural_numeral_term(*n, env.numeral_basis).map_err(ElaborationError::UnsupportedSyntax)
        }
        Expr::OpaqueInteger(_, n) => Ok(CanonicalTerm::OpaqueInteger(n.clone())),
        Expr::TypedConstant(_, tok, _) => {
            let name = tok.to_display_text();
            let info = closure
                .lookup_name(&name)
                .ok_or(ElaborationError::UnknownSymbol(name.clone()))?;
            apply_global_with_contracts(
                info.id,
                &info.core_type,
                &name,
                Vec::new(),
                scope,
                env.with_ast_depth(next_depth),
            )
        }
        Expr::HigherApply(_, f, a, _) => {
            elaborate_expr_higher_apply_raw(closure, scope, f, a, env, next_depth)
        }
        Expr::Lambda(_, vars, ty, body) => {
            elaborate_expr_lambda_raw(closure, scope, vars, ty, body, env, next_depth)
        }
        Expr::Select(_, opt_ty, body) => {
            elaborate_expr_select_raw(closure, scope, opt_ty.as_ref(), body, env, next_depth)
        }
        Expr::FiniteSet(_, elems) => {
            elaborate_expr_finite_set_raw(closure, scope, elems, env, next_depth)
        }
        Expr::Sep(_, var, bound_set, pred_stmt) => {
            elaborate_expr_sep_raw(closure, scope, var, bound_set, pred_stmt, env, next_depth)
        }
        Expr::Replace(_, val_expr, bounds, cond) => elaborate_expr_replace_raw(
            closure,
            scope,
            val_expr,
            bounds,
            cond.as_deref(),
            env,
            next_depth,
        ),
        Expr::ReplacePred(_, y_var, x_var, dom_expr, pred_stmt) => elaborate_expr_replace_pred_raw(
            closure,
            scope,
            allow_replace_pred,
            y_var,
            x_var,
            dom_expr,
            pred_stmt,
            env,
            next_depth,
        ),
        Expr::StructOp(_, sym, owner) => {
            elaborate_expr_struct_op_raw(closure, scope, sym, owner.as_deref(), env, next_depth)
        }
        Expr::StructAggregate(_, schema, entries) => elaborate_expr_struct_aggregate_raw(
            closure,
            scope,
            schema.as_ref(),
            expected_struct_schema,
            entries,
            env,
            next_depth,
        ),
        Expr::StructReduct(_, app, target) => {
            elaborate_expr_struct_reduct_raw(closure, scope, app, target, env, next_depth)
        }
        Expr::StructReconstruction(_, app, base, entries) => {
            elaborate_expr_struct_reconstruction_raw(
                closure, scope, app, base, entries, env, next_depth,
            )
        }
        Expr::Op(_, item, args) => {
            if item.marker.0.is_empty()
                && matches!(
                    item.pattern.0.as_slice(),
                    [None, Some(Token::ParenL), None, Some(Token::ParenR)]
                )
            {
                return Err(ElaborationError::UnknownSymbol("apply".into()));
            }
            if let Some(FixedSemanticMeaning::Intrinsic(tag)) =
                fixed_semantic_mixfix_item(item, args.len())
            {
                elaborate_expr_intrinsic_op_raw(
                    closure,
                    scope,
                    tag,
                    &item.marker.0,
                    args,
                    env,
                    next_depth,
                )
            } else {
                elaborate_expr_global_op_raw(closure, scope, item, args, env, next_depth)
            }
        }
    }
}

#[inline(never)]
fn elaborate_expr_higher_apply_raw(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    f: &TypedExpression,
    a: &TypedExpression,
    env: &ElaborationEnv<'_>,
    ast_depth: usize,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    let sub_env = env.with_ast_depth(ast_depth);
    let ft = elaborate_typed_expr_raw(closure, scope, f, sub_env)?;
    let arg_struct =
        unwrap_typed_expr(a).and_then(|ae| expr_struct_marker(ae, closure, scope, sub_env));
    let at = elaborate_typed_expr_raw(closure, scope, a, sub_env)?;
    if let Some(sm) =
        arg_struct.or_else(|| asserted_struct_marker_for_core(closure, scope, &at, sub_env))
    {
        if crate::structure_soundness::lambda_parameter_used_as_membership_domain(
            closure, sub_env, 0, 1, &ft,
        ) {
            return Err(ElaborationError::StructureSoundness(format!(
                "higher-order application cannot inspect raw structure `{sm}` as a membership domain; use \\carrier[...]"
            )));
        }
    }
    let app_term = CanonicalTerm::app(ft, at);
    if sub_env.recursive_preconditions.is_some() || sub_env.formation_contracts.is_some() {
        let (head, spine_args) = app_term.application_spine();
        if let CanonicalTerm::Global(gid) = head {
            let prec_arity = sub_env
                .recursive_preconditions
                .and_then(|m| m.get(gid))
                .or_else(|| sub_env.formation_contracts.and_then(|m| m.get(gid)))
                .map(|p| p.arity);
            if prec_arity == Some(spine_args.len()) {
                let owned_args: Vec<CanonicalTerm<GlobalId>> =
                    spine_args.into_iter().cloned().collect();
                let sym_name = closure
                    .lookup_id(*gid)
                    .map(|i| i.name.as_str())
                    .unwrap_or("");
                record_recursive_preconditions(*gid, sym_name, &owned_args, scope, sub_env)?;
            }
        }
    }
    Ok(app_term)
}

#[inline(never)]
fn elaborate_expr_lambda_raw(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    vars: &[VarSymbol],
    ty: &felix_syntax::ConcreteType,
    body: &TypedExpression,
    env: &ElaborationEnv<'_>,
    ast_depth: usize,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    ensure_distinct_var_symbols_iter(vars, *env)?;
    for v in vars {
        scope.ensure_fresh_binder_located(&v.name_key(), Some(v.location()), *env)?;
    }
    let core_ty = ty.to_core_type();
    for v in vars {
        scope.push_located(v.name_key(), core_ty.clone(), Some(v.location().clone()));
    }
    let body_res = elaborate_typed_expr_raw(closure, scope, body, env.with_ast_depth(ast_depth));
    for _ in vars {
        scope.pop();
    }
    let mut acc = body_res?;
    for _ in vars {
        acc = CanonicalTerm::lam(core_ty.clone(), acc);
    }
    Ok(acc)
}

#[inline(never)]
fn elaborate_expr_select_raw(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    opt_ty: Option<&felix_syntax::ConcreteType>,
    body: &TypedExpression,
    env: &ElaborationEnv<'_>,
    ast_depth: usize,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    let bt = elaborate_typed_expr_raw(closure, scope, body, env.with_ast_depth(ast_depth))?;
    let ty = match opt_ty {
        Some(t) => t.to_core_type(),
        None => {
            let inferred = infer_term_type(closure, scope, &bt);
            match &inferred {
                CoreType::Arrow(dom, cod) if **cod == CoreType::Prop => (**dom).clone(),
                _ => {
                    return Err(ElaborationError::CoreCheck(
                        CoreCheckError::ExpectedCoreType {
                            expected: CoreType::arrow(CoreType::Set, CoreType::Prop),
                            actual: inferred,
                        },
                    ));
                }
            }
        }
    };
    Ok(CanonicalTerm::app(CanonicalTerm::LogicalSelect(ty), bt))
}

#[inline(never)]
fn elaborate_expr_finite_set_raw(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    elems: &[Expr],
    env: &ElaborationEnv<'_>,
    ast_depth: usize,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    let mut elab_elems = Vec::with_capacity(elems.len());
    for elem in elems {
        elab_elems.push(elaborate_expr_raw_ref(
            closure, scope, elem, env, ast_depth, false, None,
        )?);
    }
    let mut acc = CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty);
    for et in elab_elems.into_iter().rev() {
        acc = CanonicalTerm::set_insert(et, acc);
    }
    Ok(acc)
}

#[inline(never)]
fn check_sep_domain_struct_soundness(
    closure: &ObjectClosure,
    scope: &ElaborationScope,
    domain_term: &CanonicalTerm<GlobalId>,
    env: &ElaborationEnv<'_>,
    ast_depth: usize,
) -> Result<(), ElaborationError> {
    let sub_env = env.with_ast_depth(ast_depth);
    crate::structure_soundness::check_canonical_structure_soundness(
        closure,
        scope,
        &CanonicalTerm::app(
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::PowerSet),
            domain_term.clone(),
        ),
        sub_env,
    )?;
    if let Some(abbrs) = sub_env.abbreviations {
        if !abbrs.is_empty() {
            let inlined = inline_abbreviations(domain_term, abbrs, 0)?;
            if inlined != *domain_term {
                crate::structure_soundness::check_canonical_structure_soundness(
                    closure,
                    scope,
                    &CanonicalTerm::app(
                        CanonicalTerm::Intrinsic(CoreIntrinsicTag::PowerSet),
                        inlined,
                    ),
                    sub_env,
                )?;
            }
        }
    }
    Ok(())
}

#[inline(never)]
fn elaborate_expr_sep_raw(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    var: &VarSymbol,
    bound_set: &Expr,
    pred_stmt: &Stmt,
    env: &ElaborationEnv<'_>,
    ast_depth: usize,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    let set_term = elaborate_expr_raw_ref(closure, scope, bound_set, env, ast_depth, false, None)?;
    let set_term = membership_domain(scope, set_term, env.with_ast_depth(ast_depth))?;
    // Reject surface `{p ∈ S | φ}` on compound asserted structures (even when `φ` is `⊥`
    // or mimics a record-reduct selector disjunction, which `recognize_structure_encoding`
    // permits only for canonical `\reduct[...]{S}`).
    check_sep_domain_struct_soundness(closure, scope, &set_term, env, ast_depth)?;
    scope.try_push_located(var.name_key(), CoreType::Set, Some(var.location()), *env)?;
    scope.push_guard(CanonicalTerm::app(
        CanonicalTerm::app(
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
            CanonicalTerm::Bound(0),
        ),
        felix_core::shift_canonical(1, 0, &set_term),
    ));
    let pred_res = elaborate_stmt_raw_ref(closure, scope, pred_stmt, env, ast_depth);
    scope.pop();
    let pred_body = pred_res?;
    Ok(CanonicalTerm::app(
        CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::Sep), set_term),
        CanonicalTerm::lam(CoreType::Set, pred_body),
    ))
}

#[inline(never)]
fn elaborate_expr_replace_raw(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    val_expr: &Expr,
    bounds: &[(VarSymbol, Expr)],
    cond: Option<&Stmt>,
    env: &ElaborationEnv<'_>,
    ast_depth: usize,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    let sub_env = env.with_ast_depth(ast_depth);
    ensure_distinct_var_symbols_iter(bounds.iter().map(|(v, _)| v), *env)?;
    let mut dom_terms = Vec::with_capacity(bounds.len());
    let mut pushed = 0usize;
    for (v, dom_e) in bounds {
        let dt = match elaborate_expr_raw_ref(closure, scope, dom_e, env, ast_depth, false, None)
            .and_then(|term| membership_domain(scope, term, sub_env))
        {
            Ok(t) => t,
            Err(e) => {
                for _ in 0..pushed {
                    scope.pop();
                }
                return Err(e);
            }
        };
        if let Err(e) = check_sep_domain_struct_soundness(closure, scope, &dt, env, ast_depth) {
            for _ in 0..pushed {
                scope.pop();
            }
            return Err(e);
        }
        if let Err(e) =
            scope.try_push_located(v.name_key(), CoreType::Set, Some(v.location()), *env)
        {
            for _ in 0..pushed {
                scope.pop();
            }
            return Err(e);
        }
        pushed += 1;
        scope.push_guard(CanonicalTerm::app(
            CanonicalTerm::app(
                CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                CanonicalTerm::Bound(0),
            ),
            felix_core::shift_canonical(1, 0, &dt),
        ));
        dom_terms.push(dt);
    }
    let saved_guards = scope.active_guards_len();
    let saved_owners = scope.struct_owners_len();
    let body_res = (|| -> Result<_, ElaborationError> {
        let cond_term = match cond {
            Some(c) => {
                let ct = elaborate_stmt_raw_ref(closure, scope, c, env, ast_depth)?;
                if ct != CanonicalTerm::Truth {
                    scope.push_guard(ct.clone());
                    register_asserted_structs_from_guard(scope, Some(c), &ct, sub_env)?;
                }
                Some(ct)
            }
            None => None,
        };
        let val_term =
            elaborate_expr_raw_ref(closure, scope, val_expr, env, ast_depth, false, None)?;
        if let Some(ref ct) = cond_term {
            if *ct != CanonicalTerm::Truth {
                check_guarded_body_struct_soundness_if_compound(
                    closure,
                    scope,
                    std::slice::from_ref(ct),
                    &val_term,
                    sub_env,
                )?;
            }
        }
        Ok((val_term, cond_term))
    })();
    scope.truncate_struct_owners(saved_owners);
    scope.truncate_guards(saved_guards);
    for _ in 0..pushed {
        scope.pop();
    }
    let (val_term, cond_term) = body_res?;
    functional_replacement_term(&dom_terms, val_term, cond_term)
        .map_err(ElaborationError::UnsupportedSyntax)
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn elaborate_expr_replace_pred_raw(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    allow_replace_pred: bool,
    y_var: &VarSymbol,
    x_var: &VarSymbol,
    dom_expr: &Expr,
    pred_stmt: &Stmt,
    env: &ElaborationEnv<'_>,
    ast_depth: usize,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    if !allow_replace_pred {
        return Err(ElaborationError::UnsupportedSyntax(
            "relational replacement is supported only as the outer body of a named definition or local definition"
                .into(),
        ));
    }
    let obls = env.relational_obligations.ok_or_else(|| {
        ElaborationError::UnsupportedSyntax(
            "relational replacement requires a functionality obligation collector".into(),
        )
    })?;
    ensure_distinct_var_symbols_iter([x_var, y_var], *env)?;
    let dom = elaborate_expr_raw_ref(closure, scope, dom_expr, env, ast_depth, false, None)?;
    let dom = membership_domain(scope, dom, env.with_ast_depth(ast_depth))?;
    check_sep_domain_struct_soundness(closure, scope, &dom, env, ast_depth)?;
    let x_key = x_var.name_key();
    let y_key = y_var.name_key();
    scope.ensure_fresh_binder_located(&x_key, Some(x_var.location()), *env)?;
    scope.ensure_fresh_binder_located(&y_key, Some(y_var.location()), *env)?;
    scope.push_located(x_key, CoreType::Set, Some(x_var.location().clone()));
    scope.push_located(y_key, CoreType::Set, Some(y_var.location().clone()));
    scope.push_guard(CanonicalTerm::app(
        CanonicalTerm::app(
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
            CanonicalTerm::Bound(1),
        ),
        felix_core::shift_canonical(2, 0, &dom),
    ));
    let rel_res = elaborate_stmt_raw_ref(closure, scope, pred_stmt, env, ast_depth);
    scope.pop();
    scope.pop();
    let rel = rel_res?;
    let (repl, func) = crate::set_construction::relational_replacement_terms(dom, rel);
    let func_inlined = if let Some(abbrs) = env.abbreviations {
        inline_abbreviations(&func, abbrs, 0)?
    } else {
        func
    };
    obls.borrow_mut().push((scope.binder_types(), func_inlined));
    Ok(repl)
}

#[inline(never)]
fn elaborate_expr_struct_op_raw(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    sym: &felix_syntax::StructSymbol,
    owner: Option<&Expr>,
    env: &ElaborationEnv<'_>,
    ast_depth: usize,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    let reg = env.structures.ok_or_else(|| {
        ElaborationError::UnsupportedSyntax("structure registry unavailable".into())
    })?;
    let (rec, resolved_key): (CanonicalTerm<GlobalId>, Option<FieldKey>) = match owner {
        Some(o) => {
            let rec_term = elaborate_expr_raw_ref(closure, scope, o, env, ast_depth, false, None)?;
            let mut peeled_o = o;
            while let Expr::HigherApply(_, f_box, a_box, _) = peeled_o {
                if let (Some(fe), Some(ae)) = (unwrap_typed_expr(f_box), unwrap_typed_expr(a_box)) {
                    if is_set_identity_lambda_expr(fe) {
                        peeled_o = ae;
                        continue;
                    }
                }
                break;
            }
            let key_opt = if let Expr::StructAggregate(_, None, entries) = peeled_o {
                let has_field = entries.iter().any(|entry| {
                    matches!(
                        entry,
                        StructAggregateEntry::Named { symbol, .. } if symbol.0 == sym.0
                    )
                });
                if !has_field {
                    return Err(ElaborationError::StructureSoundness(format!(
                        "untagged structure aggregate does not provide field `\\{}`",
                        sym.0
                    )));
                }
                let key = reg
                    .resolve_unique_field_key(&sym.0)
                    .map_err(ElaborationError::StructureSoundness)?;
                Some(key)
            } else {
                let designated_schemas: Vec<&str> = match peeled_o {
                    Expr::StructAggregate(_, Some(app), _)
                    | Expr::StructReduct(_, app, _)
                    | Expr::StructReconstruction(_, app, _, _) => {
                        vec![app.phrase.marker.0.as_str()]
                    }
                    Expr::Var(vs) => scope.designated_struct_markers_of(&vs.name_key()),
                    _ => Vec::new(),
                };
                if !designated_schemas.is_empty() {
                    let mut matching_keys: Vec<FieldKey> = Vec::new();
                    for sm in &designated_schemas {
                        if let Some(k) = reg.field_key_in_schema(sm, &sym.0) {
                            if !matching_keys.contains(&k) {
                                matching_keys.push(k);
                            }
                        }
                    }
                    match matching_keys.len() {
                        0 => {
                            return Err(ElaborationError::StructureSoundness(format!(
                                "structure `{}` does not provide field `\\{}`",
                                designated_schemas.join("/"),
                                sym.0
                            )));
                        }
                        1 => Some(matching_keys.pop().unwrap()),
                        _ => {
                            return Err(ElaborationError::StructureSoundness(format!(
                                "ambiguous field `\\{}` across designated structures `{}`",
                                sym.0,
                                designated_schemas.join("/")
                            )));
                        }
                    }
                } else if reg.has_any_visible_field(&sym.0) {
                    // Undesignated receiver (plain set var, global constant, or expression):
                    // require a unique nominal originating structure field across all visible
                    // schemas (matching Haskell `compileExplicitStructureFieldProjection`).
                    let key = reg
                        .resolve_unique_field_key(&sym.0)
                        .map_err(ElaborationError::StructureSoundness)?;
                    Some(key)
                } else {
                    None
                }
            };
            (rec_term, key_opt)
        }
        None => {
            let candidates = scope.active_structure_receiver_candidates(|sm| {
                reg.field_key_in_schema(sm, &sym.0).is_some()
            });
            match candidates.as_slice() {
                [(idx, _, sm)] => {
                    let key = reg.field_key_in_schema(sm, &sym.0).ok_or_else(|| {
                        ElaborationError::StructureSoundness(format!(
                            "structure `{sm}` does not provide field `\\{}`",
                            sym.0
                        ))
                    })?;
                    (CanonicalTerm::Bound(*idx), Some(key))
                }
                [_, _, ..] => {
                    let names: Vec<&str> = candidates.iter().map(|(_, n, _)| n.as_str()).collect();
                    return Err(ElaborationError::StructureSoundness(format!(
                        "omitted structure field `\\{}` is ambiguous between active receivers {}",
                        sym.0,
                        names.join(", ")
                    )));
                }
                [] => {
                    if let Some(ctx_idx) = scope.contextual_binder_idx() {
                        let field_key = reg
                            .resolve_unique_field_key(&sym.0)
                            .map_err(ElaborationError::StructureSoundness)?;
                        scope.record_contextual_requirement(sym.0.clone(), field_key.clone())?;
                        (CanonicalTerm::Bound(ctx_idx), Some(field_key))
                    } else {
                        return Err(ElaborationError::StructureSoundness(format!(
                            "structure field `\\{}` is not available without an active structure receiver",
                            sym.0
                        )));
                    }
                }
            }
        }
    };
    if let Some(key) = resolved_key {
        if let Some(proj) = reg.project_field_by_key(&key, rec.clone()) {
            return Ok(proj);
        }
        return Err(ElaborationError::StructureSoundness(format!(
            "missing field projection resources for `\\{}` of `{}`",
            key.name, key.origin_struct
        )));
    }
    // Match Haskell `Elaboration.hs:7474-7517`: `Expr::StructOp` never falls back to
    // arbitrary non-field globals, preventing contract/soundness bypasses (`R14-G3-F4`).
    Err(ElaborationError::UnknownSymbol(sym.0.clone()))
}

#[inline(never)]
fn elaborate_expr_struct_aggregate_raw(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    schema: Option<&felix_syntax::StructApplication<Expr>>,
    expected_struct_schema: Option<&str>,
    entries: &[StructAggregateEntry],
    env: &ElaborationEnv<'_>,
    ast_depth: usize,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    let reg = env.structures.ok_or_else(|| {
        ElaborationError::UnsupportedSyntax("structure registry unavailable".into())
    })?;
    if let Some(app) = schema {
        validate_struct_application_args(app, reg, closure, scope, env.with_ast_depth(ast_depth))?;
    }
    let marker = schema
        .map(|s| s.phrase.marker.0.as_str())
        .or(expected_struct_schema);
    reg.resolve_aggregate_values(
        marker,
        entries,
        |e| elaborate_expr_raw_ref(closure, scope, e, env, ast_depth, false, None),
        ElaborationError::UnsupportedSyntax,
    )
}

#[inline(never)]
fn elaborate_expr_struct_reduct_raw(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    app: &felix_syntax::StructApplication<Expr>,
    target: &Expr,
    env: &ElaborationEnv<'_>,
    ast_depth: usize,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    let reg = env.structures.ok_or_else(|| {
        ElaborationError::UnsupportedSyntax("structure registry unavailable".into())
    })?;
    validate_struct_application_args(app, reg, closure, scope, env.with_ast_depth(ast_depth))?;
    let target_term = elaborate_expr_raw_ref(closure, scope, target, env, ast_depth, false, None)?;
    reg.build_reduct_term(&app.phrase.marker.0, target_term)
        .map_err(ElaborationError::UnsupportedSyntax)
}

#[inline(never)]
fn elaborate_expr_struct_reconstruction_raw(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    app: &felix_syntax::StructApplication<Expr>,
    base: &Expr,
    entries: &[StructAggregateEntry],
    env: &ElaborationEnv<'_>,
    ast_depth: usize,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    let sub_env = env.with_ast_depth(ast_depth);
    let reg = sub_env.structures.ok_or_else(|| {
        ElaborationError::UnsupportedSyntax("structure registry unavailable".into())
    })?;
    validate_struct_application_args(app, reg, closure, scope, sub_env)?;
    let base_term = elaborate_expr_raw_ref(closure, scope, base, env, ast_depth, false, None)?;
    let base_schemas = established_record_schemas(reg, base, &base_term, closure, scope, sub_env)?;
    reg.resolve_reconstruction_values(
        &app.phrase.marker.0,
        &base_term,
        &base_schemas,
        entries,
        |e| elaborate_expr_raw_ref(closure, scope, e, env, ast_depth, false, None),
        ElaborationError::UnsupportedSyntax,
        ElaborationError::StructureSoundness,
    )
}

#[inline(never)]
fn check_intrinsic_op_struct_soundness(
    closure: &ObjectClosure,
    scope: &ElaborationScope,
    tag: CoreIntrinsicTag,
    cmd: &str,
    args: &[Expr],
    env: &ElaborationEnv<'_>,
    ast_depth: usize,
) -> Result<(), ElaborationError> {
    let sub_env = env.with_ast_depth(ast_depth);
    if let Some(dom_idx) = crate::structure_soundness::membership_domain_argument(tag) {
        if let Some(dom_expr) = args.get(dom_idx) {
            if let Some(sm) = expr_struct_marker(dom_expr, closure, scope, sub_env) {
                return Err(ElaborationError::StructureSoundness(format!(
                    "set operation `\\{cmd}` cannot be applied directly to raw structure `{sm}`; use \\carrier[...]"
                )));
            }
        }
    }
    if tag == CoreIntrinsicTag::FamilyUnion {
        if let Some(dom_expr) = args.first() {
            if let Some(sm) = expr_family_contains_struct(dom_expr, closure, scope, sub_env) {
                return Err(ElaborationError::StructureSoundness(format!(
                    "family union `\\{cmd}` cannot unpack a family containing raw structure `{sm}`; use \\carrier[...]"
                )));
            }
        }
    }
    Ok(())
}

#[inline(never)]
fn elaborate_expr_intrinsic_op_raw(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    tag: CoreIntrinsicTag,
    cmd: &str,
    args: &[Expr],
    env: &ElaborationEnv<'_>,
    ast_depth: usize,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    if crate::structure_soundness::membership_domain_argument(tag).is_some()
        || tag == CoreIntrinsicTag::FamilyUnion
    {
        check_intrinsic_op_struct_soundness(closure, scope, tag, cmd, args, env, ast_depth)?;
    }
    let mut acc = CanonicalTerm::Intrinsic(tag);
    for (arg_idx, a) in args.iter().enumerate() {
        let et = elaborate_expr_raw_ref(closure, scope, a, env, ast_depth, false, None)?;
        if tag == CoreIntrinsicTag::Sep && arg_idx == 0 {
            check_sep_domain_struct_soundness(closure, scope, &et, env, ast_depth)?;
        }
        acc = CanonicalTerm::app(acc, et);
    }
    Ok(acc)
}

#[inline(never)]
fn elaborate_expr_global_op_raw(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    item: &MixfixItem,
    args: &[Expr],
    env: &ElaborationEnv<'_>,
    ast_depth: usize,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    let sub_env = env.with_ast_depth(ast_depth);
    let arg_structs: Vec<Option<String>> = args
        .iter()
        .map(|a| expr_struct_marker(a, closure, scope, sub_env))
        .collect();
    let info = closure
        .lookup_name(&item.marker.0)
        .ok_or_else(|| ElaborationError::UnknownSymbol(item.marker.0.clone()))?;
    check_global_struct_soundness(closure, sub_env, info.id, &arg_structs, &item.marker.0)?;
    let mut elab_args = Vec::with_capacity(args.len());
    for a in args {
        elab_args.push(elaborate_expr_raw_ref(
            closure, scope, a, env, ast_depth, false, None,
        )?);
    }
    apply_global_with_contracts(
        info.id,
        &info.core_type,
        &item.marker.0,
        elab_args,
        scope,
        sub_env,
    )
}
