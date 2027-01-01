//! Prepare bounds, elaborate quantified subjects and close scopes.
use super::*;

pub(super) enum PreparedRelation {
    Symbol {
        sym: RelationSymbol,
        params: Vec<CanonicalTerm<GlobalId>>,
    },
    Expr(CanonicalTerm<GlobalId>),
}

pub(crate) struct PreparedOuterBound<'a> {
    sign: Sign,
    source: &'a Relation,
    relation: PreparedRelation,
    target_projection: Option<CanonicalTerm<GlobalId>>,
    target: CanonicalTerm<GlobalId>,
}

pub(crate) fn prepare_outer_bound<'a>(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    vars: &[String],
    bound: &'a Bound,
    lhs_struct: Option<String>,
    env: ElaborationEnv<'_>,
) -> Result<Option<PreparedOuterBound<'a>>, ElaborationError> {
    match bound {
        Bound::Unbounded => Ok(None),
        Bound::Bounded {
            sign,
            relation,
            target,
            ..
        } => {
            if let Some(self_var) = relation_mentions_any_var(relation, vars) {
                env.record_error_location(relation.location());
                return Err(ElaborationError::SelfReferentialBound(format!(
                    "quantifier bound relation contains its own bound variable `{self_var}`"
                )));
            }
            if let Some(self_var) = expr_mentions_any_var(target, vars) {
                env.record_error_location(target.location());
                return Err(ElaborationError::SelfReferentialBound(format!(
                    "quantifier bound endpoint contains its own bound variable `{self_var}`"
                )));
            }
            let rhs_struct = expr_struct_marker(target, closure, scope, env);
            check_relation_struct_soundness(relation, lhs_struct, rhs_struct, closure, scope, env)?;
            let prepared_rel = formulas::prepare_chain_relation(closure, scope, relation, env)?;
            let target_term = elaborate_expr_raw(closure, scope, target, env)?;
            Ok(Some(PreparedOuterBound {
                sign: *sign,
                source: relation,
                relation: prepared_rel,
                target_projection: structures::relation_operand_projection(
                    closure,
                    scope,
                    relation,
                    &target_term,
                    true,
                    env,
                )?,
                target: target_term,
            }))
        }
    }
}

pub(crate) fn apply_prepared_bound_checked(
    closure: &ObjectClosure,
    gt: &GlobalTyping<GlobalId>,
    scope: &mut ElaborationScope,
    bound: &PreparedOuterBound,
    shift: usize,
    left: CanonicalTerm<GlobalId>,
    env: ElaborationEnv<'_>,
) -> Result<ScopedCheckedCore<GlobalId>, ElaborationError> {
    let raw = apply_prepared_bound(closure, scope, bound, shift, left, env)?;
    finalize_and_check_elaborated_term(closure, gt, scope, raw, env)
}

fn apply_prepared_bound(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    bound: &PreparedOuterBound,
    shift: usize,
    left: CanonicalTerm<GlobalId>,
    env: ElaborationEnv<'_>,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    let lift = |term: &CanonicalTerm<GlobalId>| {
        if shift == 0 {
            term.clone()
        } else {
            felix_core::shift_canonical(shift, 0, term)
        }
    };
    let shifted;
    let prepared = if shift == 0 {
        &bound.relation
    } else {
        shifted = match &bound.relation {
            PreparedRelation::Symbol { sym, params } => PreparedRelation::Symbol {
                sym: sym.clone(),
                params: params.iter().map(lift).collect(),
            },
            PreparedRelation::Expr(r) => PreparedRelation::Expr(lift(r)),
        };
        &shifted
    };
    let lhs_projection =
        structures::relation_operand_projection(closure, scope, bound.source, &left, false, env)?;
    formulas::apply_projected_relation(
        closure,
        scope,
        bound.sign,
        [lhs_projection, bound.target_projection.as_ref().map(lift)],
        prepared,
        left,
        lift(&bound.target),
        env,
    )
}

fn quantify_noun_phrase_terms(
    quantifier: Quantifier,
    binder_count: usize,
    constraints: CanonicalTerm<GlobalId>,
    body: CanonicalTerm<GlobalId>,
) -> CanonicalTerm<GlobalId> {
    match quantifier {
        Quantifier::Universally => {
            let mut acc = if constraints == CanonicalTerm::Truth {
                body
            } else {
                CanonicalTerm::imp(constraints, body)
            };
            for _ in 0..binder_count {
                acc = CanonicalTerm::forall(CoreType::Set, acc);
            }
            acc
        }
        Quantifier::Existentially => {
            let mut acc = if constraints == CanonicalTerm::Truth {
                body
            } else {
                CanonicalTerm::and(constraints, body)
            };
            for _ in 0..binder_count {
                acc = CanonicalTerm::exists(CoreType::Set, acc);
            }
            acc
        }
        Quantifier::Nonexistentially => {
            let mut acc = if constraints == CanonicalTerm::Truth {
                body
            } else {
                CanonicalTerm::and(constraints, body)
            };
            for _ in 0..binder_count {
                acc = CanonicalTerm::exists(CoreType::Set, acc);
            }
            CanonicalTerm::not(acc)
        }
    }
}

/// Endpoints are interpreted outside the entire binder group. The temporary
/// template binder for grouped subjects contributes one more level of shift.
pub(super) struct CapturedNoun<'a> {
    bound: Option<PreparedOuterBound<'a>>,
    element_domain: Option<CanonicalTerm<GlobalId>>,
    depth: usize,
}

pub(super) fn elaborate_noun_subject_components(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    subject: CanonicalTerm<GlobalId>,
    subj_struct: Option<&str>,
    np: &NounPhrase,
    captured: Option<&CapturedNoun<'_>>,
    env: ElaborationEnv<'_>,
) -> Result<PhraseHead, ElaborationError> {
    let is_set_noun = is_builtin_set_noun(&np.noun.item);
    let is_elem_noun = is_builtin_elem_noun(&np.noun.item);
    let marker = np.noun.item.marker.0.as_str();
    let effective_subj_struct: Option<String> = subj_struct
        .map(str::to_string)
        .or_else(|| asserted_struct_marker_for_core(closure, scope, &subject, env));
    let core = if let Some((domain, depth)) =
        captured.and_then(|c| c.element_domain.as_ref().map(|t| (t, c.depth)))
    {
        Some(CanonicalTerm::app(
            CanonicalTerm::app(
                CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                subject.clone(),
            ),
            felix_core::shift_canonical(scope.len() - depth, 0, domain),
        ))
    } else if is_set_noun {
        None
    } else if is_elem_noun {
        if let Some(arg) = np.noun.args.first() {
            let depth_before = scope.len();
            let mem = elaborate_term_in_prop(closure, scope, arg, env, |_cl, sc, target| {
                let target = membership_domain(sc, target, env)?;
                let shift = sc.len().saturating_sub(depth_before);
                let subj = if shift > 0 {
                    felix_core::shift_canonical(shift, 0, &subject)
                } else {
                    subject.clone()
                };
                Ok(CanonicalTerm::app(
                    CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member), subj),
                    target,
                ))
            })?;
            Some(mem)
        } else {
            None
        }
    } else {
        let key = noun_lookup_key(marker);
        let arg_structs: Vec<Option<String>> = std::iter::once(effective_subj_struct.clone())
            .chain(
                np.noun
                    .args
                    .iter()
                    .map(|a| term_struct_marker(a, closure, scope, env)),
            )
            .collect();
        let depth_before = scope.len();
        let noun_pred =
            elaborate_terms_in_prop(closure, scope, &np.noun.args, env, |cl, sc, elab_args| {
                let shift = sc.len().saturating_sub(depth_before);
                let subj = if shift > 0 {
                    felix_core::shift_canonical(shift, 0, &subject)
                } else {
                    subject.clone()
                };
                let info = cl
                    .lookup_name(&key)
                    .or_else(|| cl.lookup_name(marker))
                    .ok_or_else(|| ElaborationError::UnknownSymbol(key.clone()))?;
                check_global_struct_soundness(cl, env, info.id, &arg_structs, &key)?;
                let mut all_args = Vec::with_capacity(elab_args.len() + 1);
                all_args.push(subj);
                all_args.extend(elab_args);
                apply_global_with_contracts(info.id, &info.core_type, marker, all_args, sc, env)
            })?;
        Some(noun_pred)
    };
    // A noun defined in terms of a structure still has ordinary syntax.
    // Protect raw records without changing the reading of any modifier.
    let mod_subj_struct = effective_subj_struct
        .as_deref()
        .or_else(|| phrases::is_structure_noun(np, env).then_some(marker));
    scope.with_local_evidence(|scope| {
        if let (Some(sm), CanonicalTerm::Bound(idx)) = (mod_subj_struct, &subject) {
            scope.mark_record_only(*idx, sm.to_owned());
        }
        let head = PhraseSubject {
            term: subject.clone(),
            marker: mod_subj_struct,
            context: AdjectiveContext::NounPhrase,
            left: &np.left_adjs,
            right: &np.right_adjs,
        };
        head.check(
            closure,
            scope,
            core,
            |scope| {
                if let Some(inputs) = captured {
                    inputs
                        .bound
                        .as_ref()
                        .map(|bound| {
                            apply_prepared_bound(
                                closure,
                                scope,
                                bound,
                                scope.len() - inputs.depth,
                                subject,
                                env,
                            )
                        })
                        .transpose()
                } else {
                    elaborate_noun_bound_applied(closure, scope, subject, subj_struct, np, env)
                }
            },
            env,
        )
    })
}

pub(super) fn elaborate_noun_quantified(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    quantifier: Quantifier,
    vars: &[(String, Option<&felix_syntax::Location>)],
    np: &NounPhrase,
    body: Option<&mut terms::TermPropCont<'_>>,
    env: ElaborationEnv<'_>,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    if vars.is_empty() {
        return Ok(CanonicalTerm::Truth);
    }
    let mut seen: BTreeMap<&str, Option<&felix_syntax::Location>> = BTreeMap::new();
    for (v, loc) in vars {
        if let Some(&prior_loc) = seen.get(v.as_str()) {
            env.record_duplicate_binder_locations(*loc, prior_loc);
            return Err(ElaborationError::DuplicateParameter(format!(
                "duplicate formal parameter `{v}`"
            )));
        }
        seen.insert(v.as_str(), *loc);
    }
    let var_names: Vec<String> = vars.iter().map(|(v, _)| v.clone()).collect();
    for arg in &np.noun.args {
        if let Some(self_var) = term_mentions_any_var(arg, &var_names) {
            return Err(ElaborationError::SelfReferentialBound(format!(
                "noun argument contains its own bound variable `{self_var}`"
            )));
        }
    }
    let is_struct_noun = phrases::is_structure_noun(np, env);
    let outer_bound = prepare_outer_bound(
        closure,
        scope,
        &var_names,
        &np.bound,
        is_struct_noun.then(|| np.noun.item.marker.0.clone()),
        env,
    )?;
    let element_domain = match np.noun.args.first() {
        Some(Term::Expr(e)) if is_builtin_elem_noun(&np.noun.item) => {
            let domain = elaborate_expr_raw(closure, scope, e, env)?;
            Some(membership_domain(scope, domain, env)?)
        }
        _ => None,
    };
    let base_pos = scope.len();
    let captured = CapturedNoun {
        bound: outer_bound,
        element_domain,
        depth: base_pos,
    };
    let n = vars.len();
    for (v, loc) in vars {
        scope.ensure_fresh_binder_located(v, *loc, env)?;
    }
    for (v, loc) in vars {
        scope.push_located(v.clone(), CoreType::Set, loc.cloned());
    }
    let res = (|| -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
        let check = |scope: &mut ElaborationScope| {
            elaborate_noun_subject_components(
                closure,
                scope,
                CanonicalTerm::Bound(0),
                None,
                np,
                Some(&captured),
                env,
            )
        };
        let mut parts = if n == 1 {
            check(scope)?.parts()
        } else {
            let subjects: Vec<_> = (0..n).rev().map(CanonicalTerm::Bound).collect();
            let template = subject_template(scope, &subjects, None, env, check)?;
            PhraseHead::grouped(subjects.iter().map(|s| template.instantiate(s)).collect())
        };
        if is_struct_noun {
            for i in 0..n {
                scope.mark_record_only(i, np.noun.item.marker.0.clone());
            }
        }
        if let Some(st) = &np.such_that {
            parts.push(elaborate_residual(closure, scope, &parts, st, env)?);
        }
        let constraints = CanonicalTerm::conjunction(parts);
        match body {
            Some(b) => {
                let bt = scope.with_local_evidence(|scope| {
                    scope.push_guard(constraints.clone());
                    register_asserted_structs_from_guard(
                        scope,
                        np.such_that.as_deref(),
                        &constraints,
                        env,
                    )?;
                    let b_term = b(closure, scope, CanonicalTerm::Bound(0))?;
                    if !matches!(quantifier, Quantifier::Universally) {
                        check_guarded_body_struct_soundness_if_compound(
                            closure,
                            scope,
                            std::slice::from_ref(&constraints),
                            &b_term,
                            env,
                        )?;
                    }
                    Ok(b_term)
                });
                Ok(quantify_noun_phrase_terms(quantifier, n, constraints, bt?))
            }
            None => {
                let mut acc = constraints;
                for _ in 0..n {
                    acc = CanonicalTerm::exists(CoreType::Set, acc);
                }
                Ok(acc)
            }
        }
    })();
    for _ in 0..n {
        scope.pop();
    }
    res
}

#[allow(clippy::too_many_arguments)]
pub(super) fn elaborate_quantified_stmt(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    quantifier: Quantifier,
    vars: &[VarSymbol],
    bound: &Bound,
    such_that: Option<&Stmt>,
    body: &Stmt,
    env: ElaborationEnv<'_>,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    ensure_distinct_var_symbols_iter(vars, env)?;
    let var_names: Vec<String> = vars.iter().map(VarSymbol::name_key).collect();
    // Elaborate `bound` ONCE in the outer scope before pushing ANY variable in `vars`,
    // rejecting self-referential bounds like `For all x != x` and `For all x, y != x`
    // and rejecting raw structure targets on membership/set-relation bounds.
    let outer_bound = prepare_outer_bound(closure, scope, &var_names, bound, None, env)?;
    if quantifier == Quantifier::Universally {
        return elaborate_quantified_stmt_universal(
            closure,
            scope,
            vars,
            outer_bound.as_ref(),
            such_that,
            body,
            env,
        );
    }
    // Matching Haskell `compileSymbolicQuantified` (`Elaboration.hs:8653-8678`):
    // for `Existentially` and `Nonexistentially`, push all variables, conjoin all
    // bound guards + `such_that` into `constraints`, combine with `body`, bind all
    // variables with `Exists`, and wrap ONE outer `Not` for `Nonexistentially`.
    let n = vars.len();
    for v in vars {
        scope.ensure_fresh_binder_located(&v.name_key(), Some(v.location()), env)?;
    }
    for v in vars {
        scope.push_located(v.name_key(), CoreType::Set, Some(v.location().clone()));
    }
    let res = (|| -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
        let mut parts = Vec::new();
        if let Some(pb) = &outer_bound {
            for i in 0..n {
                let subj = CanonicalTerm::Bound(n - 1 - i);
                parts.push(apply_prepared_bound(closure, scope, pb, n, subj, env)?);
            }
        }
        if let Some(st) = such_that {
            parts.push(elaborate_residual(closure, scope, &parts, st, env)?);
        }
        let constraints = CanonicalTerm::conjunction(parts);
        let bt = scope.with_local_evidence(|scope| {
            scope.push_guard(constraints.clone());
            register_asserted_structs_from_guard(scope, such_that, &constraints, env)?;
            let b_term = elaborate_stmt_raw(closure, scope, body, env)?;
            check_guarded_body_struct_soundness_if_compound(
                closure,
                scope,
                std::slice::from_ref(&constraints),
                &b_term,
                env,
            )?;
            Ok(b_term)
        });
        Ok(quantify_noun_phrase_terms(quantifier, n, constraints, bt?))
    })();
    for _ in 0..n {
        scope.pop();
    }
    res
}

fn elaborate_quantified_stmt_universal(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    vars: &[VarSymbol],
    outer_bound: Option<&PreparedOuterBound>,
    such_that: Option<&Stmt>,
    body: &Stmt,
    env: ElaborationEnv<'_>,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    if vars.is_empty() {
        return elaborate_stmt_raw(closure, scope, body, env);
    }
    let saved_owners_base = scope.struct_owners_len();
    type QuantFrame = (
        Option<CanonicalTerm<GlobalId>>,
        Option<CanonicalTerm<GlobalId>>,
    );
    let mut frames: Vec<QuantFrame> = Vec::with_capacity(vars.len());
    let mut pushed = 0usize;
    let res = (|| -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
        for (i, var) in vars.iter().enumerate() {
            scope.try_push_located(var.name_key(), CoreType::Set, Some(var.location()), env)?;
            pushed += 1;
            let bound_guard = if let Some(pb) = outer_bound {
                let g =
                    apply_prepared_bound(closure, scope, pb, i + 1, CanonicalTerm::Bound(0), env)?;
                if g != CanonicalTerm::Truth {
                    scope.push_guard(g.clone());
                    register_asserted_structs_from_guard(scope, None, &g, env)?;
                    Some(g)
                } else {
                    None
                }
            } else {
                None
            };
            let st_guard = if i + 1 == vars.len() {
                if let Some(st) = such_that {
                    let st_term = elaborate_stmt_raw(closure, scope, st, env)?;
                    if st_term != CanonicalTerm::Truth {
                        scope.push_guard(st_term.clone());
                        register_asserted_structs_from_guard(scope, Some(st), &st_term, env)?;
                        Some(st_term)
                    } else {
                        None
                    }
                } else {
                    None
                }
            } else {
                None
            };
            frames.push((bound_guard, st_guard));
        }
        let mut inner = elaborate_stmt_raw(closure, scope, body, env)?;
        for (bound_guard, st_guard) in frames.into_iter().rev() {
            if let Some(st_term) = st_guard {
                inner = CanonicalTerm::imp(st_term, inner);
            }
            if let Some(guard) = bound_guard {
                inner = CanonicalTerm::imp(guard, inner);
            }
            inner = CanonicalTerm::forall(CoreType::Set, inner);
        }
        Ok(inner)
    })();
    for _ in 0..pushed {
        scope.pop();
    }
    scope.truncate_struct_owners(saved_owners_base);
    res
}
