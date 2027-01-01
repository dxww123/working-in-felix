//! Apply adjective, verb and noun phrases to checked subjects.
use super::*;

pub(super) fn core_type_arity(ty: &CoreType) -> usize {
    let mut n = 0usize;
    let mut cur = ty;
    while let CoreType::Arrow(_, cod) = cur {
        n += 1;
        cur = cod;
    }
    n
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum AdjectiveContext {
    /// A bare predicate resolves by subject evidence and visible readings.
    Predicate,
    /// Explicit noun and structure phrases fix the reading even on a record.
    NounPhrase,
    StructurePhrase,
}

#[allow(clippy::too_many_arguments)]
pub(super) fn elaborate_adj_applied(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    subject: CanonicalTerm<GlobalId>,
    subj_struct: Option<&str>,
    identity: &AdjectiveLexicalIdentity,
    args: &[Term],
    context: AdjectiveContext,
    env: ElaborationEnv<'_>,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    let effective_subj_struct: Option<String> = subj_struct
        .map(str::to_string)
        .or_else(|| asserted_struct_marker_for_core(closure, scope, &subject, env))
        .or_else(|| (context == AdjectiveContext::StructurePhrase).then(|| "structure".into()));
    let arg_structs: Vec<Option<String>> = std::iter::once(effective_subj_struct)
        .chain(
            args.iter()
                .map(|a| term_struct_marker(a, closure, scope, env)),
        )
        .collect();
    let depth_before = scope.len();
    elaborate_terms_in_prop(closure, scope, args, env, |cl, sc, elab_args| {
        let shift = sc.len().saturating_sub(depth_before);
        let subj = if shift > 0 {
            felix_core::shift_canonical(shift, 0, &subject)
        } else {
            subject
        };
        if is_builtin_eq_adj_identity(identity) && elab_args.len() == 1 {
            return Ok(CanonicalTerm::eq_term(
                CoreType::Set,
                subj,
                elab_args.into_iter().next().unwrap(),
            ));
        }
        let key = adj_lookup_key(identity);
        // Resolve visibility once, before checking the chosen formation contract.
        // A failed premise never authorizes trying the other predicate.
        let ordinary = || cl.lookup_name(&key);
        let structural = || cl.lookup_name(&format!("struct:{key}"));
        let info = match context {
            AdjectiveContext::NounPhrase => ordinary(),
            AdjectiveContext::StructurePhrase => structural(),
            AdjectiveContext::Predicate if subj_struct.is_some() => structural().or_else(ordinary),
            AdjectiveContext::Predicate => ordinary().or_else(structural),
        }
        .ok_or_else(|| ElaborationError::UnknownSymbol(key.clone()))?;
        check_global_struct_soundness(cl, env, info.id, &arg_structs, &key)?;
        let mut all_args = Vec::with_capacity(elab_args.len() + 1);
        all_args.push(subj);
        all_args.extend(elab_args);
        apply_global_with_contracts(info.id, &info.core_type, &key, all_args, sc, env)
    })
}

pub(super) fn elaborate_verb_phrase_applied(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    subject: CanonicalTerm<GlobalId>,
    subj_struct: Option<&str>,
    vp: &VerbPhrase,
    context: AdjectiveContext,
    env: ElaborationEnv<'_>,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    match vp {
        VerbPhrase::Adj(adjs) | VerbPhrase::AdjNot(adjs) => {
            let mut conjuncts = Vec::with_capacity(adjs.len());
            for adj in adjs {
                conjuncts.push(elaborate_adj_applied(
                    closure,
                    scope,
                    subject.clone(),
                    subj_struct,
                    &adj.item.identity,
                    &adj.args,
                    context,
                    env,
                )?);
            }
            let positive = CanonicalTerm::conjunction(conjuncts);
            Ok(if matches!(vp, VerbPhrase::AdjNot(_)) {
                CanonicalTerm::not(positive)
            } else {
                positive
            })
        }
        VerbPhrase::Verb(v) | VerbPhrase::VerbNot(v) => {
            let negated = matches!(vp, VerbPhrase::VerbNot(_));
            let effective_subj_struct = subj_struct
                .map(str::to_string)
                .or_else(|| asserted_struct_marker_for_core(closure, scope, &subject, env))
                .or_else(|| {
                    (context == AdjectiveContext::StructurePhrase).then(|| "structure".into())
                });
            let arg_structs: Vec<Option<String>> = std::iter::once(effective_subj_struct)
                .chain(
                    v.args
                        .iter()
                        .map(|a| term_struct_marker(a, closure, scope, env)),
                )
                .collect();
            let depth_before = scope.len();
            let pos_prop =
                elaborate_terms_in_prop(closure, scope, &v.args, env, |cl, sc, elab_args| {
                    let shift = sc.len().saturating_sub(depth_before);
                    let subj = if shift > 0 {
                        felix_core::shift_canonical(shift, 0, &subject)
                    } else {
                        subject
                    };
                    if is_builtin_eq_verb(&v.item) && elab_args.len() == 1 {
                        Ok(CanonicalTerm::eq_term(
                            CoreType::Set,
                            subj,
                            elab_args.into_iter().next().unwrap(),
                        ))
                    } else {
                        let key = verb_lookup_key(&v.item.marker.0);
                        let info = cl
                            .lookup_name(&key)
                            .or_else(|| cl.lookup_name(&v.item.marker.0))
                            .ok_or_else(|| ElaborationError::UnknownSymbol(key.clone()))?;
                        check_global_struct_soundness(cl, env, info.id, &arg_structs, &key)?;
                        let mut all_args = Vec::with_capacity(elab_args.len() + 1);
                        all_args.push(subj);
                        all_args.extend(elab_args);
                        apply_global_with_contracts(
                            info.id,
                            &info.core_type,
                            &v.item.marker.0,
                            all_args,
                            sc,
                            env,
                        )
                    }
                })?;
            Ok(if negated {
                CanonicalTerm::not(pos_prop)
            } else {
                pos_prop
            })
        }
    }
}

/// Elaborate one placeholder per source type and instantiate its pending
/// obligations at the very same subjects as the resulting phrase.
pub(super) fn subject_template<T>(
    scope: &mut ElaborationScope,
    subjects: &[CanonicalTerm<GlobalId>],
    marker: Option<&str>,
    env: ElaborationEnv<'_>,
    elaborate: impl FnOnce(&mut ElaborationScope) -> Result<T, ElaborationError>,
) -> Result<T, ElaborationError> {
    let outer_len = scope.len();
    let rec_before = env
        .pending_recursion_preconditions
        .map_or(0, |r| r.borrow().len());
    let result = scope.with_local_evidence(|scope| {
        if let Some(m) = marker {
            scope.push_struct_alias(String::new(), m.to_string());
        } else {
            scope.push(String::new(), CoreType::Set);
        }
        let result = elaborate(scope);
        scope.pop();
        result
    });
    if result.is_ok() {
        fixup_template_recursion_preconditions(env, rec_before, outer_len, subjects);
    } else if let Some(precs) = env.pending_recursion_preconditions {
        precs.borrow_mut().truncate(rec_before);
    }
    result
}

pub(super) fn fixup_template_recursion_preconditions(
    env: ElaborationEnv<'_>,
    rec_before: usize,
    outer_len: usize,
    subjects: &[CanonicalTerm<GlobalId>],
) {
    let Some(precs) = env.pending_recursion_preconditions else {
        return;
    };
    let mut list = precs.borrow_mut();
    let tail: Vec<_> = list.drain(rec_before..).collect();
    for p in tail {
        if p.binder_types.len() > outer_len {
            let alias_depth = p.binder_types.len() - 1 - outer_len;
            let unshifted_req = unshift_unused_binder(&p.requirement, alias_depth);
            let unshifted_guards: Option<Vec<_>> = p
                .guards
                .iter()
                .map(|g| unshift_unused_binder(g, alias_depth))
                .collect();
            if let (Some(req), Some(guards)) = (unshifted_req, unshifted_guards) {
                let mut next = p;
                next.requirement = req;
                next.guards = guards;
                next.binder_types.remove(outer_len);
                list.push(next);
            } else {
                for subj in subjects {
                    let mut next = p.clone();
                    next.requirement =
                        felix_core::instantiate_canonical_at(alias_depth, subj, &p.requirement);
                    next.guards = p
                        .guards
                        .iter()
                        .map(|g| felix_core::instantiate_canonical_at(alias_depth, subj, g))
                        .collect();
                    next.binder_types.remove(outer_len);
                    list.push(next);
                }
            }
        } else {
            list.push(p);
        }
    }
}

/// A checked head for one subject. Keep the components separate until all
/// subjects have been instantiated: bounded groups are assembled row-wise,
/// unbounded groups by column. Neither order controls formation evidence.
pub(super) struct PhraseHead {
    core: Option<CanonicalTerm<GlobalId>>,
    bound: Option<CanonicalTerm<GlobalId>>,
    left: Vec<CanonicalTerm<GlobalId>>,
    right: Vec<CanonicalTerm<GlobalId>>,
}

impl PhraseHead {
    pub(super) fn instantiate(&self, subject: &CanonicalTerm<GlobalId>) -> Self {
        let subst =
            |term: &CanonicalTerm<GlobalId>| felix_core::instantiate_canonical(subject, term);
        Self {
            core: self.core.as_ref().map(subst),
            bound: self.bound.as_ref().map(subst),
            left: self.left.iter().map(subst).collect(),
            right: self.right.iter().map(subst).collect(),
        }
    }

    pub(super) fn parts(self) -> Vec<CanonicalTerm<GlobalId>> {
        self.core
            .into_iter()
            .chain(self.bound)
            .chain(self.left)
            .chain(self.right)
            .collect()
    }

    pub(super) fn grouped(mut heads: Vec<Self>) -> Vec<CanonicalTerm<GlobalId>> {
        if heads.len() == 1 || heads.iter().any(|h| h.bound.is_some()) {
            return heads.into_iter().flat_map(Self::parts).collect();
        }
        let mut parts: Vec<_> = heads.iter_mut().filter_map(|h| h.core.take()).collect();
        for h in &mut heads {
            parts.append(&mut h.left);
        }
        for h in heads {
            parts.extend(h.right);
        }
        parts
    }
}

/// Per-subject staging shared by noun phrases, structure phrases and headers.
/// The core can justify the bound. Together these two can justify each
/// modifier, but modifiers cannot see one another.
pub(super) struct PhraseSubject<'a> {
    pub term: CanonicalTerm<GlobalId>,
    pub marker: Option<&'a str>,
    pub context: AdjectiveContext,
    pub left: &'a [felix_syntax::AdjL],
    pub right: &'a [AdjR],
}

impl PhraseSubject<'_> {
    pub(super) fn check(
        self,
        closure: &ObjectClosure,
        scope: &mut ElaborationScope,
        core: Option<CanonicalTerm<GlobalId>>,
        bound: impl FnOnce(
            &mut ElaborationScope,
        ) -> Result<Option<CanonicalTerm<GlobalId>>, ElaborationError>,
        env: ElaborationEnv<'_>,
    ) -> Result<PhraseHead, ElaborationError> {
        scope.with_local_evidence(|scope| {
            if let Some(c) = &core {
                scope.push_guard(c.clone());
            }
            let bound = bound(scope)?;
            if let Some(b) = &bound {
                scope.push_guard(b.clone());
            }
            let guards: Vec<_> = core.iter().chain(&bound).cloned().collect();
            let adjective = |scope: &mut ElaborationScope,
                             item: &felix_syntax::AdjectiveLexicalItem,
                             args: &[Term]| {
                elaborate_adj_applied(
                    closure,
                    scope,
                    self.term.clone(),
                    self.marker,
                    &item.identity,
                    args,
                    self.context,
                    env,
                )
            };
            let mut left = Vec::with_capacity(self.left.len());
            for adj in self.left {
                let p = adjective(scope, &adj.item, &adj.args)?;
                check_guarded_body_struct_soundness_if_compound(closure, scope, &guards, &p, env)?;
                left.push(p);
            }
            let mut right = Vec::with_capacity(self.right.len());
            for adj in self.right {
                let p = match adj {
                    AdjR::Adj { item, args, .. } => adjective(scope, item, args)?,
                    AdjR::AttrThat(vp) => elaborate_verb_phrase_applied(
                        closure,
                        scope,
                        self.term.clone(),
                        self.marker,
                        vp,
                        self.context,
                        env,
                    )?,
                };
                check_guarded_body_struct_soundness_if_compound(closure, scope, &guards, &p, env)?;
                right.push(p);
            }
            Ok(PhraseHead {
                core,
                bound,
                left,
                right,
            })
        })
    }
}

/// Only the explicit residual sees the entire completed group.
pub(super) fn elaborate_residual(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    parts: &[CanonicalTerm<GlobalId>],
    stmt: &Stmt,
    env: ElaborationEnv<'_>,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    scope.with_local_evidence(|scope| {
        for p in parts {
            scope.push_guard(p.clone());
            register_asserted_structs_from_guard(scope, None, p, env)?;
        }
        let residual = elaborate_stmt_raw(closure, scope, stmt, env)?;
        check_guarded_body_struct_soundness_if_compound(closure, scope, parts, &residual, env)?;
        Ok(residual)
    })
}

pub(super) fn structure_head(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    subject: CanonicalTerm<GlobalId>,
    core: CanonicalTerm<GlobalId>,
    variable: Option<&str>,
    snp: &StructNounPhrase,
    env: ElaborationEnv<'_>,
) -> Result<Vec<CanonicalTerm<GlobalId>>, ElaborationError> {
    let marker = snp.core.phrase.marker.0.as_str();
    scope.with_local_evidence(|scope| {
        if let Some(name) = variable {
            scope.mark_var_as_struct(name.to_owned(), marker.to_owned());
        }
        let head = PhraseSubject {
            term: subject,
            marker: Some(marker),
            context: AdjectiveContext::StructurePhrase,
            left: &snp.left_modifiers,
            right: &snp.right_modifiers,
        }
        .check(closure, scope, Some(core), |_| Ok(None), env)?;
        Ok(head.parts())
    })
}

pub(super) fn is_structure_noun(np: &NounPhrase, env: ElaborationEnv<'_>) -> bool {
    !is_builtin_set_noun(&np.noun.item)
        && !is_builtin_elem_noun(&np.noun.item)
        && env
            .struct_nouns
            .is_some_and(|sn| sn.contains(&noun_lookup_key(&np.noun.item.marker.0)))
}

pub(super) fn elaborate_noun_bound_applied(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    subject: CanonicalTerm<GlobalId>,
    subj_struct: Option<&str>,
    np: &NounPhrase,
    env: ElaborationEnv<'_>,
) -> Result<Option<CanonicalTerm<GlobalId>>, ElaborationError> {
    let Bound::Bounded {
        sign,
        relation,
        target,
        ..
    } = &np.bound
    else {
        return Ok(None);
    };
    let np_var_names: Vec<String> = np.names.iter().map(VarSymbol::name_key).collect();
    if let Some(self_var) = expr_mentions_any_var(target, &np_var_names) {
        return Err(ElaborationError::SelfReferentialBound(format!(
            "noun bound endpoint contains its own bound variable `{self_var}`"
        )));
    }
    if let Some(self_var) = relation_mentions_any_var(relation, &np_var_names) {
        return Err(ElaborationError::SelfReferentialBound(format!(
            "noun bound relation contains its own bound variable `{self_var}`"
        )));
    }
    let is_struct_noun = is_structure_noun(np, env);
    let lhs_struct = subj_struct
        .map(str::to_string)
        .or_else(|| is_struct_noun.then(|| np.noun.item.marker.0.clone()))
        .or_else(|| asserted_struct_marker_for_core(closure, scope, &subject, env));
    let rhs_struct = expr_struct_marker(target, closure, scope, env);
    check_relation_struct_soundness(relation, lhs_struct, rhs_struct, closure, scope, env)?;
    let target_term = elaborate_expr_raw(closure, scope, target, env)?;
    let bound_prop =
        apply_relation_raw(closure, scope, *sign, relation, subject, target_term, env)?;
    Ok(Some(bound_prop))
}

pub(super) fn elaborate_noun_phrase_applied(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    subject: CanonicalTerm<GlobalId>,
    subj_struct: Option<&str>,
    np: &NounPhrase,
    polarity: Sign,
    env: ElaborationEnv<'_>,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    let is_struct_noun = is_structure_noun(np, env);
    let mut parts = elaborate_noun_subject_components(
        closure,
        scope,
        subject.clone(),
        subj_struct,
        np,
        None,
        env,
    )?
    .parts();
    if let Some(st) = &np.such_that {
        let residual = scope.with_local_evidence(|scope| {
            if is_struct_noun {
                if let CanonicalTerm::Bound(idx) = &subject {
                    scope.mark_record_only(*idx, np.noun.item.marker.0.clone());
                }
            }
            elaborate_residual(closure, scope, &parts, st, env)
        })?;
        parts.push(residual);
    }
    let body = if parts.is_empty() {
        CanonicalTerm::Truth
    } else {
        CanonicalTerm::conjunction(parts)
    };
    Ok(match polarity {
        Sign::Positive => body,
        Sign::Negative => CanonicalTerm::not(body),
    })
}

/// Elaborate a statement in an existing `scope`, iteratively discovering any
/// remaining unbound variables in left-to-right order and quantifying them as
/// `∀v : Set.` inside the current scope.
pub fn elaborate_stmt_closing_free_vars_in_scope(
    closure: &ObjectClosure,
    base_scope: &ElaborationScope,
    stmt: &Stmt,
    env: ElaborationEnv<'_>,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    let mut free_vars: Vec<(String, Option<felix_syntax::Location>)> = Vec::new();
    loop {
        let rel_obls_len = env
            .relational_obligations
            .map(|r| r.borrow().len())
            .unwrap_or(0);
        let rec_precs_len = env
            .pending_recursion_preconditions
            .map(|r| r.borrow().len())
            .unwrap_or(0);
        let mut scope = base_scope.clone();
        for (v, loc) in &free_vars {
            scope.try_push_located(v.clone(), CoreType::Set, loc.as_ref(), env)?;
        }
        match elaborate_stmt_raw(closure, &mut scope, stmt, env) {
            Ok(raw) => {
                let gt = closure.global_typing();
                match finalize_and_check_elaborated_term(closure, &gt, &scope, raw, env) {
                    Ok(checked) => {
                        let mut raw = checked.term().clone();
                        for _ in &free_vars {
                            raw = CanonicalTerm::forall(CoreType::Set, raw);
                        }
                        return Ok(raw);
                    }
                    Err(e) => {
                        if let Some(obls) = env.relational_obligations {
                            obls.borrow_mut().truncate(rel_obls_len);
                        }
                        if let Some(precs) = env.pending_recursion_preconditions {
                            precs.borrow_mut().truncate(rec_precs_len);
                        }
                        return Err(e);
                    }
                }
            }
            Err(ElaborationError::UnboundVariable(v)) => {
                if let Some(obls) = env.relational_obligations {
                    obls.borrow_mut().truncate(rel_obls_len);
                }
                if let Some(precs) = env.pending_recursion_preconditions {
                    precs.borrow_mut().truncate(rec_precs_len);
                }
                if free_vars.iter().any(|(existing, _)| existing == &v) {
                    return Err(ElaborationError::UnboundVariable(v));
                }
                let loc = env.take_error_location();
                env.clear_error_location();
                free_vars.push((v, loc));
            }
            Err(other) => {
                if let Some(obls) = env.relational_obligations {
                    obls.borrow_mut().truncate(rel_obls_len);
                }
                if let Some(precs) = env.pending_recursion_preconditions {
                    precs.borrow_mut().truncate(rec_precs_len);
                }
                return Err(other);
            }
        }
    }
}

/// Elaborate a `StructNounPhrase` applied to `subj_term`.
///
/// Matching Haskell `Elaboration.hs:8549-8555, 6867-6879`, `snp.core.arguments` are
/// elaborated BEFORE designating `struct_var` (so the subject never gains premature
/// structure/receiver/reconstruction evidence inside its own parameter expressions),
/// and elaborated `core`/`left`/`right` guards are pushed into `active_guards` while
/// elaborating `snp.residual`.
pub(super) fn elaborate_struct_noun_phrase_applied(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    subj_term: CanonicalTerm<GlobalId>,
    struct_var: Option<(String, String)>,
    snp: &felix_syntax::StructNounPhrase,
    env: ElaborationEnv<'_>,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    let info = closure
        .lookup_name(&snp.core.phrase.marker.0)
        .ok_or_else(|| ElaborationError::UnknownSymbol(snp.core.phrase.marker.0.clone()))?;
    let expected_arity = core_type_arity(&info.core_type);
    let extra_slots = expected_arity.saturating_sub(1);
    if snp.core.arguments.len() != extra_slots {
        return Err(ElaborationError::StructureSoundness(format!(
            "structure `{}` expects {extra_slots} parameter(s), found {}",
            snp.core.phrase.marker.0,
            snp.core.arguments.len()
        )));
    }
    let mut arg_env = env;
    arg_env.expected_struct_schema = None;
    let mut acc = CanonicalTerm::app(CanonicalTerm::Global(info.id), subj_term.clone());
    for arg in &snp.core.arguments {
        acc = CanonicalTerm::app(acc, elaborate_term_expr(closure, scope, arg, arg_env)?);
    }
    let mut parts = structure_head(
        closure,
        scope,
        subj_term,
        acc,
        struct_var.as_ref().map(|(name, _)| name.as_str()),
        snp,
        env,
    )?;
    if let Some(res) = &snp.residual {
        let residual = scope.with_local_evidence(|scope| {
            if let Some((name, marker)) = struct_var {
                scope.mark_var_as_struct(name, marker);
            }
            elaborate_residual(closure, scope, &parts, res, env)
        })?;
        parts.push(residual);
    }
    Ok(CanonicalTerm::conjunction(parts))
}
