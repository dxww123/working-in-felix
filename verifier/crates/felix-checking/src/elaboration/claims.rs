//! Checked entry points and claim envelopes.
use super::*;

/// True iff `guard` positively asserts a structure schema predicate on any
/// non-variable (compound) subject term (so guarded conjunction bodies need an
/// immediate `check_canonical_structure_soundness` pass while `scope.active_guards`
/// holds `guard`, matching Haskell `knownStructureInScope`, `R12-G3-7`).
fn guards_have_compound_schema_subject(
    guards: &[CanonicalTerm<GlobalId>],
    structures: Option<&StructureRegistry>,
    abbreviations: Option<&BTreeMap<GlobalId, FrozenCheckedCore<GlobalId>>>,
) -> bool {
    let Some(reg) = structures else {
        return false;
    };
    let abbrs = abbreviations.filter(|m| !m.is_empty());
    let mut subjs = Vec::new();
    for g in guards {
        crate::structure_soundness::collect_positive_schema_subjects(g, Some(reg), &mut subjs);
        if let Some(ab) = abbrs {
            if let Ok(inlined) = inline_abbreviations(g, ab, 0) {
                if inlined != *g {
                    crate::structure_soundness::collect_positive_schema_subjects(
                        &inlined,
                        Some(reg),
                        &mut subjs,
                    );
                }
            }
        }
        if subjs.iter().any(|s| !matches!(s, CanonicalTerm::Bound(_))) {
            return true;
        }
        subjs.clear();
    }
    false
}

pub(super) fn check_guarded_body_struct_soundness_if_compound(
    closure: &ObjectClosure,
    scope: &ElaborationScope,
    pushed_guards: &[CanonicalTerm<GlobalId>],
    body_term: &CanonicalTerm<GlobalId>,
    env: ElaborationEnv<'_>,
) -> Result<(), ElaborationError> {
    if !guards_have_compound_schema_subject(pushed_guards, env.structures, env.abbreviations) {
        return Ok(());
    }
    crate::structure_soundness::check_canonical_structure_soundness(
        closure, scope, body_term, env,
    )?;
    if let Some(abbrs) = env.abbreviations {
        if !abbrs.is_empty() {
            let inlined = inline_abbreviations(body_term, abbrs, 0)?;
            if inlined != *body_term {
                crate::structure_soundness::check_canonical_structure_soundness(
                    closure, scope, &inlined, env,
                )?;
            }
        }
    }
    Ok(())
}

/// Single post-elaboration verification gate shared by every elaboration entry point (`R12-G3-6`):
/// validates core typing, recursive-global saturation, and canonical structure opacity **BEFORE**
/// inlining FOF-safe abbreviations (so constant abbreviations like `\drop{x} := \emptyset` cannot
/// erase ill-typed, unapplied-recursive, or raw-structure arguments), then inlines and re-checks
/// whenever expansion modified the term.
pub(super) fn finalize_and_check_elaborated_term(
    closure: &ObjectClosure,
    gt: &GlobalTyping<GlobalId>,
    scope: &ElaborationScope,
    raw: CanonicalTerm<GlobalId>,
    env: ElaborationEnv<'_>,
) -> Result<ScopedCheckedCore<GlobalId>, ElaborationError> {
    let ctx = scope.core_context();
    let pre_checked =
        check_scoped_canonical_core(gt, &ctx, &raw).map_err(ElaborationError::CoreCheck)?;
    crate::structure_soundness::verify_recursive_global_applications(closure, &raw, env)?;
    crate::structure_soundness::check_canonical_structure_soundness(closure, scope, &raw, env)?;
    if let Some(abbrs) = env.abbreviations {
        if !abbrs.is_empty() {
            let inlined = inline_abbreviations(&raw, abbrs, 0)?;
            if inlined != raw {
                crate::structure_soundness::verify_recursive_global_applications(
                    closure, &inlined, env,
                )?;
                crate::structure_soundness::check_canonical_structure_soundness(
                    closure, scope, &inlined, env,
                )?;
                return check_scoped_canonical_core(gt, &ctx, &inlined)
                    .map_err(ElaborationError::CoreCheck);
            }
        }
    }
    Ok(pre_checked)
}

pub fn elaborate_stmt_checked(
    closure: &ObjectClosure,
    gt: &GlobalTyping<GlobalId>,
    scope: &mut ElaborationScope,
    stmt: &Stmt,
) -> Result<ScopedCheckedCore<GlobalId>, ElaborationError> {
    elaborate_stmt_checked_with_env(closure, gt, scope, stmt, ElaborationEnv::default())
}

pub fn elaborate_stmt_checked_with_env(
    closure: &ObjectClosure,
    gt: &GlobalTyping<GlobalId>,
    scope: &mut ElaborationScope,
    stmt: &Stmt,
    env: ElaborationEnv<'_>,
) -> Result<ScopedCheckedCore<GlobalId>, ElaborationError> {
    let raw = elaborate_stmt_raw(closure, scope, stmt, env)?;
    finalize_and_check_elaborated_term(closure, gt, scope, raw, env)
}

/// Like `elaborate_stmt_checked_with_env`, also returning sorted IDs of any
/// transparent inline abbreviations referenced in the raw statement prior to
/// inlining (`R13-G6-B38`).
pub fn elaborate_stmt_checked_with_abbrs(
    closure: &ObjectClosure,
    gt: &GlobalTyping<GlobalId>,
    scope: &mut ElaborationScope,
    stmt: &Stmt,
    env: ElaborationEnv<'_>,
) -> Result<(ScopedCheckedCore<GlobalId>, Vec<GlobalId>), ElaborationError> {
    let raw = elaborate_stmt_raw(closure, scope, stmt, env)?;
    let abbrs = collect_referenced_inline_abbrs(&raw, env.abbreviations);
    let checked = finalize_and_check_elaborated_term(closure, gt, scope, raw, env)?;
    Ok((checked, abbrs))
}

pub fn elaborate_expr_checked(
    closure: &ObjectClosure,
    gt: &GlobalTyping<GlobalId>,
    scope: &mut ElaborationScope,
    expr: &Expr,
) -> Result<ScopedCheckedCore<GlobalId>, ElaborationError> {
    elaborate_expr_checked_with_env(closure, gt, scope, expr, ElaborationEnv::default())
}

pub fn elaborate_expr_checked_with_env(
    closure: &ObjectClosure,
    gt: &GlobalTyping<GlobalId>,
    scope: &mut ElaborationScope,
    expr: &Expr,
    env: ElaborationEnv<'_>,
) -> Result<ScopedCheckedCore<GlobalId>, ElaborationError> {
    let raw = elaborate_expr_raw(closure, scope, expr, env)?;
    finalize_and_check_elaborated_term(closure, gt, scope, raw, env)
}

/// Apply a quantifier bound relation (`Bound(0) <sign><rel> shifted_target`) in the
/// current `scope` using an already-elaborated, appropriately shifted bound target term.
#[allow(clippy::too_many_arguments)]
pub fn elaborate_bound_guard_checked_with_env(
    closure: &ObjectClosure,
    gt: &GlobalTyping<GlobalId>,
    scope: &mut ElaborationScope,
    sign: Sign,
    rel: &Relation,
    lhs: CanonicalTerm<GlobalId>,
    rhs: CanonicalTerm<GlobalId>,
    env: ElaborationEnv<'_>,
) -> Result<ScopedCheckedCore<GlobalId>, ElaborationError> {
    let raw = apply_relation_raw(closure, scope, sign, rel, lhs, rhs, env)?;
    finalize_and_check_elaborated_term(closure, gt, scope, raw, env)
}

/// Elaborate a term in a term-valued context (such as `Defn::Fun` RHS), rejecting
/// proposition-only `Term::Quantified` (matching Haskell `compileSourceTermAsSet`).
pub fn elaborate_term_as_set_checked_with_env(
    closure: &ObjectClosure,
    gt: &GlobalTyping<GlobalId>,
    scope: &mut ElaborationScope,
    term: &Term,
    env: ElaborationEnv<'_>,
) -> Result<ScopedCheckedCore<GlobalId>, ElaborationError> {
    let raw = elaborate_term_as_set_raw(closure, scope, term, env)?;
    let checked = finalize_and_check_elaborated_term(closure, gt, scope, raw, env)?;
    if *checked.core_type() != CoreType::Set {
        return Err(ElaborationError::UnsupportedSyntax(format!(
            "term-valued body must have type Set, got {:?}",
            checked.core_type()
        )));
    }
    Ok(checked)
}

/// Metadata returned by `elaborate_claim_envelope_with_meta` describing the exact
/// prenex outer binders, header implication guard count, and active structure
/// annotations accumulated across claim header assumptions.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ClaimEnvelopeMeta {
    pub vars: Vec<String>,
    /// Display-only declaration locations parallel to `vars`.
    pub var_locations: Vec<Option<felix_syntax::Location>>,
    pub header_guard_count: usize,
    pub header_struct_owners: Vec<(usize, String, StructVarEvidence)>,
    /// `(guard_index, sorted_inline_abbr_ids)` for each header assumption whose raw
    /// elaboration referenced at least one transparent inline abbreviation (`R13-G6-B38`).
    pub expanded_abbr_guards: Vec<(usize, Vec<GlobalId>)>,
    /// Sorted inline abbreviation IDs referenced by the raw claim conclusion (`R13-G6-B38`).
    pub body_expanded_abbrs: Vec<GlobalId>,
    /// Outermost guard positions introduced by claim-header `Let x = e` (`Asm::LetEq`, `R20-G6-P2-3`).
    pub header_let_eq_positions: Vec<usize>,
}

/// Controls which `Asm` forms are permitted in a header assumption list.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum HeaderAssumptionMode {
    /// Claim headers (`Suppose`, `LetIn`, `LetRelation`, `LetEq`, `LetNoun`, `LetStruct`, `LetThe`).
    Claim,
    /// Transparent definition headers (`LetIn`, `LetRelation`, `LetNoun`, `LetStruct` only).
    Definition,
}

/// Exact port of `elaborateClaimEnvelopeObservedFromContext`:
/// Iteratively discovers all claim variables (both `Let`-introduced and implicitly
/// free) in left-to-right elaboration order across `assumptions` and `statement`,
/// binds them prenex as `∀v_1 ... ∀v_k : Set.` around the right-nested header
/// implications `H_1 → ... → H_m → Conclusion`, and returns a closed
/// `FrozenCheckedCore<GlobalId>`.
pub fn elaborate_claim_envelope(
    closure: &ObjectClosure,
    gt: &GlobalTyping<GlobalId>,
    assumptions: &[Asm],
    statement: &Stmt,
    env: ElaborationEnv<'_>,
) -> Result<FrozenCheckedCore<GlobalId>, ElaborationError> {
    elaborate_claim_envelope_with_meta(closure, gt, &[], assumptions, statement, env)
        .map(|(f, _)| f)
}

/// Same as `elaborate_claim_envelope`, also returning the ordered list of
/// all prenex outer universal variables in left-to-right discovery order.
pub fn elaborate_claim_envelope_with_vars(
    closure: &ObjectClosure,
    gt: &GlobalTyping<GlobalId>,
    assumptions: &[Asm],
    statement: &Stmt,
    env: ElaborationEnv<'_>,
) -> Result<(FrozenCheckedCore<GlobalId>, Vec<String>), ElaborationError> {
    elaborate_claim_envelope_with_meta(closure, gt, &[], assumptions, statement, env)
        .map(|(f, m)| (f, m.vars))
}

/// Elaborate a claim envelope with optional `seed_vars` fixed at the front of the
/// prenex binder list, returning full `ClaimEnvelopeMeta` for proof-step entry.
pub fn elaborate_claim_envelope_with_meta(
    closure: &ObjectClosure,
    gt: &GlobalTyping<GlobalId>,
    seed_vars: &[String],
    assumptions: &[Asm],
    statement: &Stmt,
    env: ElaborationEnv<'_>,
) -> Result<(FrozenCheckedCore<GlobalId>, ClaimEnvelopeMeta), ElaborationError> {
    let mut all_vars: Vec<(String, Option<felix_syntax::Location>)> =
        seed_vars.iter().map(|v| (v.clone(), None)).collect();

    loop {
        let rel_obls_len = env
            .relational_obligations
            .map(|r| r.borrow().len())
            .unwrap_or(0);
        let rec_precs_len = env
            .pending_recursion_preconditions
            .map(|r| r.borrow().len())
            .unwrap_or(0);
        let mut scope = ElaborationScope::new();
        for (v, loc) in &all_vars {
            scope.try_push_located(v.clone(), CoreType::Set, loc.as_ref(), env)?;
        }
        match elaborate_assumptions_and_body_prenex(
            closure,
            &mut scope,
            assumptions,
            statement,
            env,
        ) {
            Ok((
                raw,
                header_guard_count,
                header_struct_owners,
                expanded_abbr_guards,
                body_expanded_abbrs,
                header_let_eq_positions,
            )) => {
                let checked_res = (|| -> Result<FrozenCheckedCore<GlobalId>, ElaborationError> {
                    // Each asserted structure is introduced by a specific antecedent.
                    // The canonical checker visits that antecedent before activating
                    // its evidence for the consequent. Seeding it with all assertions
                    // here would retroactively reinterpret earlier assumptions.
                    scope.truncate_struct_owners(0);
                    for entry in &header_struct_owners {
                        if entry.2 != StructVarEvidence::Asserted {
                            scope.apply_struct_owners(std::slice::from_ref(entry));
                        }
                    }
                    let mut raw =
                        finalize_and_check_elaborated_term(closure, gt, &scope, raw, env)?
                            .term()
                            .clone();
                    for _ in &all_vars {
                        raw = CanonicalTerm::forall(CoreType::Set, raw);
                    }
                    let scoped = check_scoped_canonical_core(gt, &CoreContext::empty(), &raw)
                        .map_err(ElaborationError::CoreCheck)?;
                    scoped.close().ok_or_else(|| {
                        ElaborationError::UnsupportedSyntax("claim envelope not closed".into())
                    })
                })();
                match checked_res {
                    Ok(frozen) => {
                        let (vars, var_locations): (Vec<_>, Vec<_>) = all_vars.into_iter().unzip();
                        return Ok((
                            frozen,
                            ClaimEnvelopeMeta {
                                vars,
                                var_locations,
                                header_guard_count,
                                header_struct_owners,
                                expanded_abbr_guards,
                                body_expanded_abbrs,
                                header_let_eq_positions,
                            },
                        ));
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
                if all_vars.iter().any(|(existing, _)| existing == &v) {
                    return Err(ElaborationError::UnboundVariable(v));
                }
                let loc = env.take_error_location();
                env.clear_error_location();
                all_vars.push((v, loc));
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
