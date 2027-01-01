//! Elaborate set terms and quantified term continuations.
use super::*;

/// Unified global application entry point: prepends any implicit contextual
/// structure receiver FIRST, records `Block::RecursiveDefinition` formation
/// preconditions against the COMPLETE argument vector (including contextual
/// receiver), and constructs the canonical application spine.
pub(super) fn apply_global_with_contracts(
    id: GlobalId,
    _core_type: &CoreType,
    sym_desc: &str,
    explicit_args: Vec<CanonicalTerm<GlobalId>>,
    scope: &mut ElaborationScope,
    env: ElaborationEnv<'_>,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    global_application_prefix(id, sym_desc, explicit_args, &[], scope, env)
}

/// Resolve the receiver once. A relation may abstract its final two operands,
/// but formation obligations must always refer to the actual application.
pub(super) fn global_application_prefix(
    id: GlobalId,
    sym_desc: &str,
    explicit_args: Vec<CanonicalTerm<GlobalId>>,
    operands: &[CanonicalTerm<GlobalId>],
    scope: &mut ElaborationScope,
    env: ElaborationEnv<'_>,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    let mut full_args = Vec::with_capacity(explicit_args.len() + operands.len() + 1);
    if let Some(reqs) = env.contextual_abbreviations.and_then(|m| m.get(&id)) {
        let reg = env.structures.ok_or_else(|| {
            ElaborationError::UnsupportedSyntax("structure registry unavailable".into())
        })?;
        let idx = scope.resolve_contextual_receiver(reg, reqs, sym_desc)?;
        full_args.push(CanonicalTerm::Bound(idx));
    }
    full_args.extend(explicit_args);
    let prefix_len = full_args.len();
    full_args.extend_from_slice(operands);
    record_recursive_preconditions(id, sym_desc, &full_args, scope, env)?;
    Ok(full_args
        .into_iter()
        .take(prefix_len)
        .fold(CanonicalTerm::Global(id), CanonicalTerm::app))
}

pub(super) fn term_has_quantifier_iter(root: &Term) -> bool {
    let mut stack = vec![root];
    while let Some(cur) = stack.pop() {
        match cur {
            Term::Quantified(_, _, _) => return true,
            Term::Fun(fun) => stack.extend(fun.args.iter()),
            Term::Expr(_) | Term::Iota(_, _, _) => {}
        }
    }
    false
}

pub(super) fn elaborate_term_as_set_raw(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    term: &Term,
    env: ElaborationEnv<'_>,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    if env.ast_depth >= MAX_ELAB_AST_DEPTH {
        return Err(ElaborationError::UnsupportedSyntax(
            "expression nesting depth exceeds limit".into(),
        ));
    }
    let next_env = env.with_ast_depth(env.ast_depth + 1);
    match term {
        Term::Expr(e) => elaborate_expr_raw(closure, scope, e, next_env),
        Term::Fun(f) => {
            // Strip output-only `expected_struct_schema` and `allow_outer_replace_pred`
            // when elaborating `Term::Fun` arguments (`R12-G3-11`).
            let mut arg_env = next_env;
            arg_env.expected_struct_schema = None;
            arg_env.allow_outer_replace_pred = false;
            let arg_structs: Vec<Option<String>> = f
                .args
                .iter()
                .map(|a| term_struct_marker(a, closure, scope, arg_env))
                .collect();
            let mut args = Vec::with_capacity(f.args.len());
            for a in &f.args {
                args.push(elaborate_term_as_set_raw(closure, scope, a, arg_env)?);
            }
            let info = closure
                .lookup_name(&f.phrase.marker.0)
                .ok_or_else(|| ElaborationError::UnknownSymbol(f.phrase.marker.0.clone()))?;
            check_global_struct_soundness(
                closure,
                next_env,
                info.id,
                &arg_structs,
                &f.phrase.marker.0,
            )?;
            apply_global_with_contracts(
                info.id,
                &info.core_type,
                &f.phrase.marker.0,
                args,
                scope,
                next_env,
            )
        }
        Term::Quantified(_, _, _) => Err(ElaborationError::UnsupportedSyntax(
            "a quantified term requires a containing proposition".into(),
        )),
        Term::Iota(_, _, _) => Err(ElaborationError::UnsupportedSyntax(
            "iota description is not supported in this declaration body".into(),
        )),
    }
}

pub(super) fn elaborate_term_expr(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    term: &Term,
    env: ElaborationEnv<'_>,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    if env.ast_depth >= MAX_ELAB_AST_DEPTH {
        return Err(ElaborationError::UnsupportedSyntax(
            "expression nesting depth exceeds limit".into(),
        ));
    }
    match term {
        Term::Iota(_, _, _) => Err(ElaborationError::UnsupportedSyntax(
            "definite description (the x such that ...) is not supported".into(),
        )),
        other => elaborate_term_as_set_raw(closure, scope, other, env),
    }
}

pub(super) fn elaborate_term_in_prop<F>(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    term: &Term,
    env: ElaborationEnv<'_>,
    cont: F,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError>
where
    F: FnOnce(
        &ObjectClosure,
        &mut ElaborationScope,
        CanonicalTerm<GlobalId>,
    ) -> Result<CanonicalTerm<GlobalId>, ElaborationError>,
{
    let mut cont_opt = Some(cont);
    elaborate_term_in_prop_dyn(closure, scope, term, env, &mut |cl, sc, t| {
        cont_opt.take().expect("continuation called once")(cl, sc, t)
    })
}

pub(super) type TermPropCont<'a> = dyn FnMut(
        &ObjectClosure,
        &mut ElaborationScope,
        CanonicalTerm<GlobalId>,
    ) -> Result<CanonicalTerm<GlobalId>, ElaborationError>
    + 'a;

fn elaborate_term_in_prop_dyn(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    term: &Term,
    env: ElaborationEnv<'_>,
    cont: &mut TermPropCont<'_>,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    if env.ast_depth >= MAX_ELAB_AST_DEPTH {
        return Err(ElaborationError::UnsupportedSyntax(
            "expression nesting depth exceeds limit".into(),
        ));
    }
    let mut sub_env = env.with_ast_depth(env.ast_depth + 1);
    sub_env.expected_struct_schema = None;
    sub_env.allow_outer_replace_pred = false;
    match term {
        Term::Expr(e) => {
            let t = elaborate_expr_raw(closure, scope, e, env.with_ast_depth(env.ast_depth + 1))?;
            cont(closure, scope, t)
        }
        Term::Fun(f) => {
            let arg_structs: Vec<Option<String>> = f
                .args
                .iter()
                .map(|a| term_struct_marker(a, closure, scope, sub_env))
                .collect();
            elaborate_terms_in_prop_dyn(closure, scope, &f.args, sub_env, &mut |cl, sc, args| {
                let info = cl
                    .lookup_name(&f.phrase.marker.0)
                    .ok_or_else(|| ElaborationError::UnknownSymbol(f.phrase.marker.0.clone()))?;
                check_global_struct_soundness(
                    cl,
                    sub_env,
                    info.id,
                    &arg_structs,
                    &f.phrase.marker.0,
                )?;
                let acc = apply_global_with_contracts(
                    info.id,
                    &info.core_type,
                    &f.phrase.marker.0,
                    args,
                    sc,
                    sub_env,
                )?;
                cont(cl, sc, acc)
            })
        }
        Term::Quantified(quant, _, np) => {
            if np.names.len() > 1 {
                return Err(ElaborationError::UnsupportedSyntax(
                    "quantified term cannot bind multiple variables".into(),
                ));
            }
            let var_loc = np.names.first().map(VarSymbol::location);
            let var_name = np
                .names
                .first()
                .map(VarSymbol::name_key)
                .unwrap_or_else(|| format!("\0q{}", scope.len()));
            elaborate_noun_quantified(
                closure,
                scope,
                *quant,
                &[(var_name, var_loc)],
                np,
                Some(cont),
                sub_env,
            )
        }
        Term::Iota(_, _, _) => Err(ElaborationError::UnsupportedSyntax(
            "definite description (the x such that ...) is not supported".into(),
        )),
    }
}

pub(super) fn elaborate_terms_in_prop<F>(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    terms: &[Term],
    env: ElaborationEnv<'_>,
    cont: F,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError>
where
    F: FnOnce(
        &ObjectClosure,
        &mut ElaborationScope,
        Vec<CanonicalTerm<GlobalId>>,
    ) -> Result<CanonicalTerm<GlobalId>, ElaborationError>,
{
    let mut cont_opt = Some(cont);
    elaborate_terms_in_prop_dyn(closure, scope, terms, env, &mut |cl, sc, ts| {
        cont_opt.take().expect("continuation called once")(cl, sc, ts)
    })
}

type TermsPropCont<'a> = dyn FnMut(
        &ObjectClosure,
        &mut ElaborationScope,
        Vec<CanonicalTerm<GlobalId>>,
    ) -> Result<CanonicalTerm<GlobalId>, ElaborationError>
    + 'a;

fn elaborate_terms_in_prop_dyn(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    terms: &[Term],
    env: ElaborationEnv<'_>,
    cont: &mut TermsPropCont<'_>,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    // Elaborate all leading non-quantified terms iteratively without CPS recursion
    // so wide flat term lists (e.g. `$x_1, ..., x_1500$ are sets`) use O(1) Rust stack.
    let mut prefix: Vec<CanonicalTerm<GlobalId>> = Vec::with_capacity(terms.len());
    let mut idx = 0usize;
    while idx < terms.len() && !term_has_quantifier_iter(&terms[idx]) {
        let mut plain_env = env;
        plain_env.expected_struct_schema = None;
        plain_env.allow_outer_replace_pred = false;
        let t = match &terms[idx] {
            Term::Expr(e) => elaborate_expr_raw(closure, scope, e, plain_env)?,
            other => elaborate_term_expr(closure, scope, other, plain_env)?,
        };
        prefix.push(t);
        idx += 1;
    }
    if idx == terms.len() {
        return cont(closure, scope, prefix);
    }
    if env.ast_depth >= MAX_ELAB_AST_DEPTH {
        return Err(ElaborationError::UnsupportedSyntax(
            "expression nesting depth exceeds limit".into(),
        ));
    }
    let next_env = env.with_ast_depth(env.ast_depth + 1);
    let depth_before_q = scope.len();
    let q_term = &terms[idx];
    let rest = &terms[idx + 1..];
    elaborate_term_in_prop_dyn(closure, scope, q_term, next_env, &mut |cl, sc, q_val| {
        let depth_after_q = sc.len();
        elaborate_terms_in_prop_dyn(cl, sc, rest, next_env, &mut |cl2, sc2, mut rest_terms| {
            let prefix_shift = sc2.len().saturating_sub(depth_before_q);
            let q_shift = sc2.len().saturating_sub(depth_after_q);
            let mut all = Vec::with_capacity(prefix.len() + 1 + rest_terms.len());
            for p in &prefix {
                if prefix_shift > 0 {
                    all.push(felix_core::shift_canonical(prefix_shift, 0, p));
                } else {
                    all.push(p.clone());
                }
            }
            if q_shift > 0 {
                all.push(felix_core::shift_canonical(q_shift, 0, &q_val));
            } else {
                all.push(q_val.clone());
            }
            all.append(&mut rest_terms);
            cont(cl2, sc2, all)
        })
    })
}
