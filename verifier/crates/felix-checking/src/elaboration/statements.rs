//! Statement dispatch and translation of natural language subjects.
use super::*;

/// Only implication introduces a premise. Predicate definitions compile
/// their outer conjunction spine separately in the declaration header path.
pub(super) fn elaborate_connective_rhs(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    connective: Connective,
    left: &CanonicalTerm<GlobalId>,
    env: ElaborationEnv<'_>,
    elaborate: impl FnOnce(&mut ElaborationScope) -> Result<CanonicalTerm<GlobalId>, ElaborationError>,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    if matches!(connective, Connective::Implication) {
        return scope.with_local_evidence(|scope| {
            scope.push_guard(left.clone());
            register_asserted_structs_from_guard(scope, None, left, env)?;
            elaborate(scope)
        });
    }
    let right = elaborate(scope)?;
    if matches!(connective, Connective::Conjunction) {
        check_guarded_body_struct_soundness_if_compound(
            closure,
            scope,
            std::slice::from_ref(left),
            &right,
            env,
        )?;
    }
    Ok(right)
}

pub(super) fn elaborate_stmt_raw(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    stmt: &Stmt,
    env: ElaborationEnv<'_>,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    elaborate_stmt_raw_ref(closure, scope, stmt, &env, env.ast_depth)
}

pub(super) fn elaborate_stmt_raw_ref(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    stmt: &Stmt,
    env: &ElaborationEnv<'_>,
    ast_depth: usize,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    elaborate_stmt_raw_ref_inner(closure, scope, stmt, env, ast_depth).inspect_err(|_| {
        if let Some(loc) = stmt.location() {
            env.record_error_location(loc);
        }
    })
}

fn elaborate_stmt_raw_ref_inner(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    stmt: &Stmt,
    env: &ElaborationEnv<'_>,
    ast_depth: usize,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    if ast_depth >= MAX_ELAB_AST_DEPTH {
        return Err(ElaborationError::UnsupportedSyntax(format!(
            "AST nesting depth limit ({MAX_ELAB_AST_DEPTH}) exceeded during elaboration"
        )));
    }
    let next_depth = ast_depth + 1;
    match stmt {
        Stmt::Formula(f) => elaborate_formula_raw_ref(closure, scope, f, env, next_depth),
        Stmt::Neg(_, inner) => Ok(CanonicalTerm::not(elaborate_stmt_raw_ref(
            closure, scope, inner, env, next_depth,
        )?)),
        Stmt::Connected {
            connective,
            left,
            right,
            ..
        } => {
            let l = elaborate_stmt_raw_ref(closure, scope, left, env, next_depth)?;
            let sub_env = env.with_ast_depth(next_depth);
            let r = elaborate_connective_rhs(closure, scope, *connective, &l, sub_env, |scope| {
                elaborate_stmt_raw_ref(closure, scope, right, env, next_depth)
            })?;
            Ok(connect_terms(*connective, l, r))
        }
        Stmt::SymbolicQuantified {
            quantifier,
            vars,
            bound,
            such_that,
            body,
            ..
        } => elaborate_stmt_symbolic_quantified_raw(
            closure,
            scope,
            *quantifier,
            vars,
            bound,
            such_that.as_deref(),
            body,
            env,
            next_depth,
        ),
        Stmt::Exists(_, np) => elaborate_stmt_exists_raw(closure, scope, np, env, next_depth),
        Stmt::QuantPhrase { phrase, body, .. } => {
            elaborate_stmt_quant_phrase_raw(closure, scope, phrase, body, env, next_depth)
        }
        Stmt::VerbPhrase { args, verb } => elaborate_stmt_verb_phrase_raw(
            closure,
            scope,
            args,
            verb,
            env.with_ast_depth(next_depth),
        ),
        Stmt::Noun {
            polarity,
            args,
            noun,
        } => elaborate_stmt_noun_raw(
            closure,
            scope,
            *polarity,
            args,
            noun,
            env.with_ast_depth(next_depth),
        ),
        Stmt::Struct(subj, snp) => {
            elaborate_stmt_struct_raw(closure, scope, subj, snp, env.with_ast_depth(next_depth))
        }
        Stmt::ExactStruct(subj, app) => elaborate_stmt_exact_struct_raw(
            closure,
            scope,
            subj,
            app,
            env.with_ast_depth(next_depth),
        ),
    }
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn elaborate_stmt_symbolic_quantified_raw(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    quantifier: Quantifier,
    vars: &[VarSymbol],
    bound: &Bound,
    such_that: Option<&Stmt>,
    body: &Stmt,
    env: &ElaborationEnv<'_>,
    ast_depth: usize,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    elaborate_quantified_stmt(
        closure,
        scope,
        quantifier,
        vars,
        bound,
        such_that,
        body,
        env.with_ast_depth(ast_depth),
    )
}

#[inline(never)]
fn elaborate_stmt_exists_raw(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    np: &NounPhrase,
    env: &ElaborationEnv<'_>,
    ast_depth: usize,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    let vars: Vec<(String, Option<&felix_syntax::Location>)> = if np.names.is_empty() {
        vec![("\0exists".to_string(), None)]
    } else {
        np.names
            .iter()
            .map(|v| (v.name_key(), Some(v.location())))
            .collect()
    };
    elaborate_noun_quantified(
        closure,
        scope,
        Quantifier::Existentially,
        &vars,
        np,
        None,
        env.with_ast_depth(ast_depth),
    )
}

#[inline(never)]
fn elaborate_stmt_quant_phrase_raw(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    phrase: &felix_syntax::QuantPhrase,
    body: &Stmt,
    env: &ElaborationEnv<'_>,
    ast_depth: usize,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    let vars: Vec<(String, Option<&felix_syntax::Location>)> =
        if phrase.noun_phrase.names.is_empty() {
            vec![("\0quant".to_string(), None)]
        } else {
            phrase
                .noun_phrase
                .names
                .iter()
                .map(|v| (v.name_key(), Some(v.location())))
                .collect()
        };
    elaborate_noun_quantified(
        closure,
        scope,
        phrase.quantifier,
        &vars,
        &phrase.noun_phrase,
        Some(&mut |closure, scope, _| {
            elaborate_stmt_raw(closure, scope, body, env.with_ast_depth(ast_depth))
        }),
        env.with_ast_depth(ast_depth),
    )
}

#[inline(never)]
fn elaborate_stmt_verb_phrase_raw(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    args: &[Term],
    verb: &VerbPhrase,
    env: ElaborationEnv<'_>,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    let arg_structs: Vec<Option<String>> = args
        .iter()
        .map(|arg| structures::subject_source_marker(arg, closure, scope, env))
        .collect();
    let any_quantified = args.iter().any(term_has_quantifier_iter);
    if args.len() > 1 && !any_quantified {
        // Elaborate each grouped subject ONCE and elaborate the verb phrase ONCE
        // per distinct effective struct marker via an anonymous placeholder binder,
        // eliminating O(m^k) exponential re-elaboration of nested verb arguments.
        return elaborate_terms_in_prop(closure, scope, args, env, |cl, sc, subjects| {
            let eff_markers = arg_structs;
            let mut tmpl_by_marker: BTreeMap<Option<String>, CanonicalTerm<GlobalId>> =
                BTreeMap::new();
            let mut subjects_by_marker: BTreeMap<Option<String>, Vec<CanonicalTerm<GlobalId>>> =
                BTreeMap::new();
            for (subj, em) in subjects.iter().zip(eff_markers.iter()) {
                subjects_by_marker
                    .entry(em.clone())
                    .or_default()
                    .push(subj.clone());
            }
            for (em, group) in &subjects_by_marker {
                let tmpl = subject_template(sc, group, em.as_deref(), env, |sc| {
                    elaborate_verb_phrase_applied(
                        cl,
                        sc,
                        CanonicalTerm::Bound(0),
                        em.as_deref(),
                        verb,
                        AdjectiveContext::Predicate,
                        env,
                    )
                })?;
                tmpl_by_marker.insert(em.clone(), tmpl);
            }
            let mut conjuncts = Vec::with_capacity(subjects.len());
            for (subj, em) in subjects.into_iter().zip(eff_markers.into_iter()) {
                let tmpl = &tmpl_by_marker[&em];
                conjuncts.push(felix_core::instantiate_canonical(&subj, tmpl));
            }
            Ok(CanonicalTerm::conjunction(conjuncts))
        });
    }
    let mut conjuncts = Vec::with_capacity(args.len());
    for (arg, subj_struct) in args.iter().zip(arg_structs.into_iter()) {
        conjuncts.push(elaborate_term_in_prop(
            closure,
            scope,
            arg,
            env,
            |cl, sc, subj| {
                elaborate_verb_phrase_applied(
                    cl,
                    sc,
                    subj,
                    subj_struct.as_deref(),
                    verb,
                    AdjectiveContext::Predicate,
                    env,
                )
            },
        )?);
    }
    Ok(CanonicalTerm::conjunction(conjuncts))
}

#[inline(never)]
fn elaborate_stmt_noun_raw(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    polarity: Sign,
    args: &[Term],
    noun: &NounPhrase,
    env: ElaborationEnv<'_>,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    if args.len() > 1 && !noun.names.is_empty() {
        return Err(ElaborationError::UnsupportedSyntax(
            "grouped subjects cannot share a named noun phrase alias".into(),
        ));
    }
    let arg_structs: Vec<Option<String>> = args
        .iter()
        .map(|arg| term_struct_marker(arg, closure, scope, env))
        .collect();
    let any_quantified = args.iter().any(term_has_quantifier_iter);
    if any_quantified || args.len() <= 1 {
        let mut conjuncts = Vec::with_capacity(args.len());
        for (arg, subj_struct) in args.iter().zip(arg_structs.into_iter()) {
            conjuncts.push(elaborate_term_in_prop(
                closure,
                scope,
                arg,
                env,
                |cl, sc, subj| {
                    if is_builtin_set_noun(&noun.noun.item) {
                        super::expressions::check_set_argument(cl, sc, &subj, env)?;
                    }
                    if let Some(alias) = noun.names.first() {
                        // Named noun phrase predicate (e.g. `$G$ is a set $x$ such that ...`):
                        // matching Haskell `compileNounPhraseMaybe` (`Elaboration.hs:9316-9338`),
                        // preserve the EXACT structure evidence of a bound subject (never
                        // escalating `Alias`/`Asserted` to `Designated`), and attach only
                        // `Alias` evidence for compound/non-bound structure expressions.
                        let saved = sc.struct_owners_len();
                        let outer_len = sc.len();
                        let rec_before = env
                            .pending_recursion_preconditions
                            .map(|r| r.borrow().len())
                            .unwrap_or(0);
                        let inherited = match &subj {
                            CanonicalTerm::Bound(idx) => {
                                sc.struct_evidence_entries_at_debruijn(*idx)
                            }
                            _ => Vec::new(),
                        };
                        let eff_subj_struct = subj_struct
                            .clone()
                            .or_else(|| asserted_struct_marker_for_core(cl, sc, &subj, env));
                        if !inherited.is_empty() {
                            sc.try_push_with_struct_evidence_located(
                                alias.name_key(),
                                CoreType::Set,
                                &inherited,
                                Some(alias.location()),
                                env,
                            )?;
                        } else if let Some(ref sm) = subj_struct {
                            sc.try_push_struct_alias_located(
                                alias.name_key(),
                                sm.clone(),
                                Some(alias.location()),
                                env,
                            )?;
                        } else if let Some(ref am) = eff_subj_struct {
                            // Never escalate conditional/unproved provider markers to
                            // `StructVarEvidence::Asserted` (`R15-G3-P1-1`, `Elaboration.hs:9316-9323`).
                            sc.try_push_struct_alias_located(
                                alias.name_key(),
                                am.clone(),
                                Some(alias.location()),
                                env,
                            )?;
                        } else {
                            sc.try_push_located(
                                alias.name_key(),
                                CoreType::Set,
                                Some(alias.location()),
                                env,
                            )?;
                        }
                        let inner_body = elaborate_noun_phrase_applied(
                            cl,
                            sc,
                            CanonicalTerm::Bound(0),
                            eff_subj_struct.as_deref(),
                            noun,
                            polarity,
                            env,
                        );
                        sc.pop();
                        sc.truncate_struct_owners(saved);
                        let body_term = match inner_body {
                            Ok(t) => t,
                            Err(e) => {
                                if let Some(precs) = env.pending_recursion_preconditions {
                                    precs.borrow_mut().truncate(rec_before);
                                }
                                return Err(e);
                            }
                        };
                        phrases::fixup_template_recursion_preconditions(
                            env,
                            rec_before,
                            outer_len,
                            std::slice::from_ref(&subj),
                        );
                        Ok(felix_core::instantiate_canonical_at(0, &subj, &body_term))
                    } else {
                        elaborate_noun_phrase_applied(
                            cl,
                            sc,
                            subj,
                            subj_struct.as_deref(),
                            noun,
                            polarity,
                            env,
                        )
                    }
                },
            )?);
        }
        Ok(CanonicalTerm::conjunction(conjuncts))
    } else {
        // Matching Haskell `Elaboration.hs:8499` + `compileNounPhraseStatement`:
        // elaborate all non-quantified subjects left-to-right BEFORE the noun phrase
        // (preserving exact free-variable discovery order), then apply grouped
        // positive or per-subject negated noun phrase constraints.
        elaborate_terms_in_prop(closure, scope, args, env, |cl, sc, subjects| {
            if is_builtin_set_noun(&noun.noun.item) {
                for subject in &subjects {
                    super::expressions::check_set_argument(cl, sc, subject, env)?;
                }
            }
            let eff_markers: Vec<Option<String>> = subjects
                .iter()
                .zip(arg_structs.iter())
                .map(|(subj, sm)| {
                    sm.clone()
                        .or_else(|| asserted_struct_marker_for_core(cl, sc, subj, env))
                })
                .collect();
            let mut subjects_by_marker: BTreeMap<Option<String>, Vec<CanonicalTerm<GlobalId>>> =
                BTreeMap::new();
            for (subj, em) in subjects.iter().zip(eff_markers.iter()) {
                subjects_by_marker
                    .entry(em.clone())
                    .or_default()
                    .push(subj.clone());
            }
            match polarity {
                Sign::Positive => {
                    let is_struct_noun = phrases::is_structure_noun(noun, env);
                    let mut templates = BTreeMap::new();
                    for (em, group) in &subjects_by_marker {
                        templates.insert(
                            em.clone(),
                            subject_template(sc, group, em.as_deref(), env, |sc| {
                                elaborate_noun_subject_components(
                                    cl,
                                    sc,
                                    CanonicalTerm::Bound(0),
                                    em.as_deref(),
                                    noun,
                                    None,
                                    env,
                                )
                            })?,
                        );
                    }
                    let mut parts = PhraseHead::grouped(
                        subjects
                            .iter()
                            .zip(&eff_markers)
                            .map(|(subject, em)| templates[em].instantiate(subject))
                            .collect(),
                    );
                    if let Some(st) = &noun.such_that {
                        let residual = sc.with_local_evidence(|sc| {
                            if is_struct_noun {
                                for subject in &subjects {
                                    if let CanonicalTerm::Bound(idx) = subject {
                                        sc.mark_record_only(*idx, noun.noun.item.marker.0.clone());
                                    }
                                }
                            }
                            elaborate_residual(cl, sc, &parts, st, env)
                        })?;
                        parts.push(residual);
                    }
                    Ok(CanonicalTerm::conjunction(parts))
                }
                Sign::Negative => {
                    let mut tmpl_by_marker: BTreeMap<Option<String>, CanonicalTerm<GlobalId>> =
                        BTreeMap::new();
                    for (em, group_subjs) in &subjects_by_marker {
                        let tmpl = subject_template(sc, group_subjs, em.as_deref(), env, |sc| {
                            elaborate_noun_phrase_applied(
                                cl,
                                sc,
                                CanonicalTerm::Bound(0),
                                em.as_deref(),
                                noun,
                                Sign::Negative,
                                env,
                            )
                        })?;
                        tmpl_by_marker.insert(em.clone(), tmpl);
                    }
                    let mut conjuncts = Vec::with_capacity(subjects.len());
                    for (subj, em) in subjects.into_iter().zip(eff_markers.into_iter()) {
                        conjuncts.push(felix_core::instantiate_canonical(
                            &subj,
                            &tmpl_by_marker[&em],
                        ));
                    }
                    Ok(CanonicalTerm::conjunction(conjuncts))
                }
            }
        })
    }
}

#[inline(never)]
fn elaborate_stmt_struct_raw(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    subj: &Term,
    snp: &StructNounPhrase,
    env: ElaborationEnv<'_>,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    let struct_var = match subj {
        Term::Expr(Expr::Var(vs)) => Some((vs.name_key(), snp.core.phrase.marker.0.clone())),
        _ => None,
    };
    let mut plain_env = env;
    plain_env.expected_struct_schema = None;
    let mut subj_env = env;
    subj_env.expected_struct_schema = Some(&snp.core.phrase.marker.0);
    elaborate_term_in_prop(closure, scope, subj, subj_env, |cl, sc, subj_term| {
        elaborate_struct_noun_phrase_applied(cl, sc, subj_term, struct_var, snp, plain_env)
    })
}

#[inline(never)]
fn elaborate_stmt_exact_struct_raw(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    subj: &Term,
    app: &felix_syntax::StructApplication<Term>,
    env: ElaborationEnv<'_>,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    let mut subj_env = env;
    subj_env.expected_struct_schema = Some(&app.phrase.marker.0);
    elaborate_term_in_prop(closure, scope, subj, subj_env, |cl, sc, subj_term| {
        let mut pred_part = if let Some(info) = cl.lookup_name(&app.phrase.marker.0) {
            let expected_arity = core_type_arity(&info.core_type);
            let extra_slots = expected_arity.saturating_sub(1);
            if app.arguments.len() != extra_slots {
                return Err(ElaborationError::StructureSoundness(format!(
                    "structure `{}` expects {extra_slots} parameter(s), found {}",
                    app.phrase.marker.0,
                    app.arguments.len()
                )));
            }
            let mut arg_env = env;
            arg_env.expected_struct_schema = None;
            let mut acc = CanonicalTerm::app(CanonicalTerm::Global(info.id), subj_term.clone());
            for arg in &app.arguments {
                acc = CanonicalTerm::app(acc, elaborate_term_expr(cl, sc, arg, arg_env)?);
            }
            acc
        } else {
            return Err(ElaborationError::UnknownSymbol(app.phrase.marker.0.clone()));
        };
        if let Some(reg) = env.structures {
            let sels = reg.schema_selectors(&app.phrase.marker.0).ok_or_else(|| {
                ElaborationError::StructureSoundness(format!(
                    "unknown structure schema `{}` for exact structure predicate",
                    app.phrase.marker.0
                ))
            })?;
            let sel_terms: Vec<CanonicalTerm<GlobalId>> =
                sels.into_iter().map(CanonicalTerm::Global).collect();
            let exact = crate::record_proofs::record_exact_shape(&sel_terms, subj_term);
            pred_part = CanonicalTerm::and(pred_part, exact);
        }
        Ok(pred_part)
    })
}
