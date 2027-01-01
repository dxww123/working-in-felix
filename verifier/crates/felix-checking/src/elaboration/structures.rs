//! Recognize structure heads and validate their use in expressions.
use super::*;

fn flatten_selector_disjunction(term: &CanonicalTerm<GlobalId>, out: &mut Vec<GlobalId>) -> bool {
    let mut stack: Vec<&CanonicalTerm<GlobalId>> = vec![term];
    let mut seen_or: std::collections::HashSet<usize> = std::collections::HashSet::new();
    while let Some(cur) = stack.pop() {
        match cur {
            CanonicalTerm::Falsum => {}
            CanonicalTerm::Or(l, r) => {
                let ptr = cur as *const CanonicalTerm<GlobalId> as usize;
                if !seen_or.insert(ptr) {
                    return false;
                }
                stack.push(r.as_ref());
                stack.push(l.as_ref());
            }
            CanonicalTerm::Eq(CoreType::Set, lhs, rhs) => {
                if let (CanonicalTerm::App(f, a), CanonicalTerm::Global(sel)) =
                    (lhs.as_ref(), rhs.as_ref())
                {
                    if matches!(
                        f.as_ref(),
                        CanonicalTerm::Intrinsic(CoreIntrinsicTag::FirstProjection)
                    ) && matches!(a.as_ref(), CanonicalTerm::Bound(0))
                    {
                        out.push(*sel);
                        continue;
                    }
                }
                return false;
            }
            _ => return false,
        }
    }
    true
}

pub(crate) fn recognize_canonical_record_reduct(
    term: &CanonicalTerm<GlobalId>,
) -> Option<(CanonicalTerm<GlobalId>, Vec<GlobalId>)> {
    let CanonicalTerm::App(sep_app, pred_lam) = term else {
        return None;
    };
    let CanonicalTerm::App(sep_head, subject) = sep_app.as_ref() else {
        return None;
    };
    if !matches!(
        sep_head.as_ref(),
        CanonicalTerm::Intrinsic(CoreIntrinsicTag::Sep)
    ) {
        return None;
    }
    let CanonicalTerm::Lam(CoreType::Set, pred_body) = pred_lam.as_ref() else {
        return None;
    };
    let mut sels = Vec::new();
    if !flatten_selector_disjunction(pred_body, &mut sels) {
        return None;
    }
    let sel_terms: Vec<CanonicalTerm<GlobalId>> =
        sels.iter().copied().map(CanonicalTerm::Global).collect();
    if record_reduct(&sel_terms, (**subject).clone()) == *term {
        Some(((**subject).clone(), sels))
    } else {
        None
    }
}

pub(crate) fn recognize_canonical_record_exact_shape(
    term: &CanonicalTerm<GlobalId>,
) -> Option<(CanonicalTerm<GlobalId>, Vec<GlobalId>)> {
    let CanonicalTerm::And(_, closure_part) = term else {
        return None;
    };
    let CanonicalTerm::Forall(CoreType::Set, imp) = closure_part.as_ref() else {
        return None;
    };
    let CanonicalTerm::Imp(mem, tests) = imp.as_ref() else {
        return None;
    };
    let CanonicalTerm::App(mem_l, shifted_subject) = mem.as_ref() else {
        return None;
    };
    let CanonicalTerm::App(mem_head, bound0) = mem_l.as_ref() else {
        return None;
    };
    if !matches!(
        mem_head.as_ref(),
        CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member)
    ) || !matches!(bound0.as_ref(), CanonicalTerm::Bound(0))
    {
        return None;
    }
    let subject = unshift_unused_binder(shifted_subject, 0)?;
    let mut sels = Vec::new();
    if !flatten_selector_disjunction(tests, &mut sels) {
        return None;
    }
    let sel_terms: Vec<CanonicalTerm<GlobalId>> =
        sels.iter().copied().map(CanonicalTerm::Global).collect();
    if record_exact_shape(&sel_terms, subject.clone()) == *term {
        Some((subject, sels))
    } else {
        None
    }
}

pub(super) fn unwrap_typed_expr(te: &TypedExpression) -> Option<&Expr> {
    match te {
        TypedExpression::Expr(e) => Some(e.as_ref()),
        TypedExpression::Formula(f) => match f.as_ref() {
            Formula::Expression(e) => Some(e.as_ref()),
            _ => None,
        },
    }
}

/// Unroll a curried `HigherApply` spine `(f a_0 a_1 ... a_{n-1})` into `(f, [a_0, ..., a_{n-1}])`.
fn higher_apply_spine(expr: &Expr) -> (&Expr, Vec<&Expr>) {
    let mut args = Vec::new();
    let mut cur = expr;
    while let Expr::HigherApply(_, f_box, a_box, _) = cur {
        let Some(f_e) = unwrap_typed_expr(f_box) else {
            break;
        };
        let Some(a_e) = unwrap_typed_expr(a_box) else {
            break;
        };
        args.push(a_e);
        cur = f_e;
    }
    args.reverse();
    (cur, args)
}

/// Check whether `expr` is an immediate literal family (`\{e_1, ..., e_n\}` or
/// `\upair{a}{b}`) containing a known structure record, matching Haskell's
/// `compileExpressionWithUnionDomain` (`Elaboration.hs:6988-7078`).
pub(super) fn expr_family_contains_struct(
    expr: &Expr,
    closure: &ObjectClosure,
    scope: &ElaborationScope,
    env: ElaborationEnv<'_>,
) -> Option<String> {
    match expr {
        Expr::FiniteSet(_, elems) => elems
            .iter()
            .find_map(|e| expr_struct_marker(e, closure, scope, env)),
        Expr::Op(_, item, args)
            if args.len() == 2
                && fixed_semantic_mixfix_item(item, 2)
                    == Some(FixedSemanticMeaning::Intrinsic(CoreIntrinsicTag::PairSet)) =>
        {
            expr_struct_marker(&args[0], closure, scope, env)
                .or_else(|| expr_struct_marker(&args[1], closure, scope, env))
        }
        _ => None,
    }
}

/// Check that no known structure argument in `arg_structs` is passed into a
/// membership-domain position of transparent global `id` (matching Haskell
/// `rejectStructureMembershipDomainArguments`, `Elaboration.hs:8082-8146`).
pub(super) fn check_global_struct_soundness(
    closure: &ObjectClosure,
    env: ElaborationEnv<'_>,
    id: GlobalId,
    arg_structs: &[Option<String>],
    sym_desc: &str,
) -> Result<(), ElaborationError> {
    if !arg_structs.iter().any(Option::is_some) {
        return Ok(());
    }
    if crate::structure_soundness::is_structure_boundary_global(env, id) {
        return Ok(());
    }
    let Some(info) = closure.lookup_id(id) else {
        return Ok(());
    };
    let Some(def) = &info.definition else {
        return Ok(());
    };
    let implicit_offset = usize::from(
        env.contextual_abbreviations
            .is_some_and(|m| m.contains_key(&id)),
    );
    let arity = implicit_offset + arg_structs.len();
    for (idx, sm_opt) in arg_structs.iter().enumerate() {
        if let Some(sm) = sm_opt {
            if crate::structure_soundness::lambda_parameter_used_as_membership_domain(
                closure,
                env,
                implicit_offset + idx,
                arity,
                def.term(),
            ) {
                return Err(ElaborationError::StructureSoundness(format!(
                    "operation `{sym_desc}` cannot inspect raw structure `{sm}` as a membership domain; use \\carrier[...]"
                )));
            }
        }
    }
    Ok(())
}

/// True iff `expr` is the set-typed identity lambda `\fun{x:\Set}{x}`
/// (matching Haskell `Elaboration.hs:7116`).
pub(super) fn is_set_identity_lambda_expr(expr: &Expr) -> bool {
    let Expr::Lambda(_, vars, ty, body) = expr else {
        return false;
    };
    if vars.len() != 1 || ty.to_core_type() != CoreType::Set {
        return false;
    }
    matches!(unwrap_typed_expr(body), Some(Expr::Var(bv)) if bv.name_key() == vars[0].name_key())
}

pub(super) fn peel_id_lam_core(mut term: &CanonicalTerm<GlobalId>) -> &CanonicalTerm<GlobalId> {
    while let CanonicalTerm::App(f, a) = term {
        if matches!(f.as_ref(), CanonicalTerm::Lam(_, b) if matches!(b.as_ref(), CanonicalTerm::Bound(0)))
        {
            term = a.as_ref();
        } else {
            break;
        }
    }
    term
}

/// If `id` is an inline abbreviation that (after expanding chained abbreviations and
/// peeling outer identity lambdas) reduces to a pure projection `λx_0..x_{k-1}. x_i`
/// with `k == applied`, return `Some(i)` (0-based argument position, `R13-G3-F2`).
fn projection_abbr_arg_index(
    id: GlobalId,
    applied: usize,
    env: ElaborationEnv<'_>,
) -> Option<usize> {
    if applied == 0 {
        return None;
    }
    let abbrs = env.abbreviations?;
    let def = abbrs.get(&id)?;
    let expanded = inline_abbreviations(def.term(), abbrs, 0).ok()?;
    let mut cur = &expanded;
    let mut k = 0usize;
    while k < applied {
        let CanonicalTerm::Lam(_, body) = peel_id_lam_core(cur) else {
            return None;
        };
        k += 1;
        cur = body.as_ref();
    }
    if let CanonicalTerm::Bound(j) = peel_id_lam_core(cur) {
        if *j < k {
            return Some(k - 1 - *j);
        }
    }
    None
}

/// Determine whether an `Expr` denotes a known `Set`-typed structure record in the
/// current scope/env (iterative, zero arbitrary depth cap, matching Haskell
/// `knownStructureSourceTerm`, `Elaboration.hs:8021-8068`).
pub fn expr_struct_marker(
    expr: &Expr,
    closure: &ObjectClosure,
    scope: &ElaborationScope,
    env: ElaborationEnv<'_>,
) -> Option<String> {
    expr_marker_with(
        expr,
        closure,
        scope,
        env,
        ElaborationScope::struct_marker_of,
    )
}

fn expr_marker_with(
    mut expr: &Expr,
    closure: &ObjectClosure,
    scope: &ElaborationScope,
    env: ElaborationEnv<'_>,
    variable: for<'a> fn(&'a ElaborationScope, &str) -> Option<&'a str>,
) -> Option<String> {
    loop {
        match expr {
            Expr::Var(vs) => return variable(scope, &vs.name_key()).map(str::to_owned),
            Expr::TypedConstant(_, tok, _) => {
                let sg = env.struct_globals?;
                let info = closure.lookup_name(&tok.to_display_text())?;
                if info.core_type != CoreType::Set {
                    return None;
                }
                return sg.get(&info.id).cloned();
            }
            Expr::Op(_, item, args) => {
                let info = closure.lookup_name(&item.marker.0)?;
                let is_ctx = env
                    .contextual_abbreviations
                    .is_some_and(|m| m.contains_key(&info.id));
                let applied = usize::from(is_ctx) + args.len();
                if crate::structure_soundness::core_type_after_args(&info.core_type, applied)
                    != Some(&CoreType::Set)
                {
                    return None;
                }
                if let Some(m) = env.struct_globals.and_then(|sg| sg.get(&info.id)) {
                    return Some(m.clone());
                }
                if let Some(proj_idx) = projection_abbr_arg_index(info.id, applied, env) {
                    if is_ctx && proj_idx == 0 {
                        return Some("structure".to_string());
                    }
                    if let Some(arg) = proj_idx
                        .checked_sub(usize::from(is_ctx))
                        .and_then(|i| args.get(i))
                    {
                        expr = arg;
                        continue;
                    }
                }
                return None;
            }
            Expr::HigherApply(_, f_box, a_box, _) => {
                if let (Some(fe), Some(ae)) = (unwrap_typed_expr(f_box), unwrap_typed_expr(a_box)) {
                    if is_set_identity_lambda_expr(fe) {
                        expr = ae;
                        continue;
                    }
                }
                let (head, args) = higher_apply_spine(expr);
                if args.is_empty() {
                    return None;
                }
                let info = match head {
                    Expr::TypedConstant(_, tok, _) => closure.lookup_name(&tok.to_display_text()),
                    Expr::Op(_, item, op_args) if op_args.is_empty() => {
                        closure.lookup_name(&item.marker.0)
                    }
                    _ => None,
                }?;
                if crate::structure_soundness::core_type_after_args(&info.core_type, args.len())
                    != Some(&CoreType::Set)
                {
                    return None;
                }
                if let Some(m) = env.struct_globals.and_then(|sg| sg.get(&info.id)) {
                    return Some(m.clone());
                }
                if let Some(proj_idx) = projection_abbr_arg_index(info.id, args.len(), env) {
                    if let Some(&arg) = args.get(proj_idx) {
                        expr = arg;
                        continue;
                    }
                }
                return None;
            }
            Expr::StructAggregate(_, opt_app, _) => {
                return Some(
                    opt_app
                        .as_ref()
                        .map(|app| app.phrase.marker.0.clone())
                        .or_else(|| env.expected_struct_schema.map(str::to_string))
                        .unwrap_or_else(|| "record".to_string()),
                );
            }
            Expr::StructReduct(_, app, _) => return Some(app.phrase.marker.0.clone()),
            Expr::StructReconstruction(_, app, _, _) => return Some(app.phrase.marker.0.clone()),
            _ => return None,
        }
    }
}

/// Look up whether `core` denotes a known structure record for opacity/alias/dispatch
/// checking via local scope evidence, `struct_globals`, visible `Classification`
/// structure-provider rules, or active local guards (peeling identity lambdas and
/// expanding inline abbreviations, `R13-G3-F4`, `R13-G3-F8`).
pub(crate) fn asserted_struct_marker_for_core(
    closure: &ObjectClosure,
    scope: &ElaborationScope,
    core: &CanonicalTerm<GlobalId>,
    env: ElaborationEnv<'_>,
) -> Option<String> {
    let abbrs = env.abbreviations.filter(|m| !m.is_empty());
    let peeled = peel_id_lam_core(core);
    let inlined_owned = abbrs.and_then(|ab| {
        inline_abbreviations(peeled, ab, 0)
            .ok()
            .filter(|t| t != peeled)
    });
    let mut candidates = vec![peeled];
    if let Some(ref inl) = inlined_owned {
        candidates.push(peel_id_lam_core(inl));
    }
    for &cand in &candidates {
        if let CanonicalTerm::Bound(idx) = cand {
            if let Some((m, _)) = scope
                .struct_evidence_entries_at_debruijn(*idx)
                .into_iter()
                .last()
            {
                return Some(m);
            }
        }
        if let Some(sg) = env.struct_globals {
            if !sg.is_empty() {
                let (head, args) = cand.application_spine();
                if let CanonicalTerm::Global(gid) = head {
                    if let Some(m) = sg.get(gid) {
                        if closure.lookup_id(*gid).is_some_and(|info| {
                            crate::structure_soundness::core_type_after_args(
                                &info.core_type,
                                args.len(),
                            ) == Some(&CoreType::Set)
                        }) {
                            return Some(m.clone());
                        }
                    }
                }
            }
        }
        if let Some(m) =
            crate::structure_soundness::provider_struct_marker_for_core(cand, closure, env)
        {
            return Some(m);
        }
    }
    let reg = env.structures?;
    let mut found = Vec::new();
    for g in scope.current_guards_shifted() {
        for &cand in &candidates {
            collect_guard_record_schemas(reg, &g, cand, &mut found);
            if let Some(first) = found.into_iter().next() {
                return Some(first);
            }
            found = Vec::new();
        }
        if let Some(ab) = abbrs {
            if let Ok(g_inl) = inline_abbreviations(&g, ab, 0) {
                if g_inl != g {
                    for &cand in &candidates {
                        collect_guard_record_schemas(reg, &g_inl, cand, &mut found);
                        if let Some(first) = found.into_iter().next() {
                            return Some(first);
                        }
                        found = Vec::new();
                    }
                }
            }
        }
    }
    None
}

/// Bare adjectives use the written subject type. In particular, equal Core
/// terms may have distinct readings, and a provider proof is not a type annotation.
pub(super) fn subject_source_marker(
    term: &Term,
    closure: &ObjectClosure,
    scope: &ElaborationScope,
    env: ElaborationEnv<'_>,
) -> Option<String> {
    match term {
        Term::Expr(e) => {
            expr_marker_with(e, closure, scope, env, ElaborationScope::source_marker_of)
        }
        _ => term_struct_marker(term, closure, scope, env),
    }
}

pub(super) fn term_struct_marker(
    term: &Term,
    closure: &ObjectClosure,
    scope: &ElaborationScope,
    env: ElaborationEnv<'_>,
) -> Option<String> {
    match term {
        Term::Expr(e) => expr_struct_marker(e, closure, scope, env),
        Term::Fun(fun) => {
            let sg = env.struct_globals?;
            let info = closure.lookup_name(&fun.phrase.marker.0)?;
            let is_ctx = env
                .contextual_abbreviations
                .is_some_and(|m| m.contains_key(&info.id));
            let applied = usize::from(is_ctx) + fun.args.len();
            if crate::structure_soundness::core_type_after_args(&info.core_type, applied)
                != Some(&CoreType::Set)
            {
                return None;
            }
            sg.get(&info.id).cloned()
        }
        Term::Quantified(_, _, np) => {
            let marker = np.noun.item.marker.0.as_str();
            if env.structures.is_some_and(|reg| reg.get(marker).is_some())
                || env
                    .struct_nouns
                    .is_some_and(|sn| sn.contains(&noun_lookup_key(marker)))
            {
                Some(marker.to_string())
            } else {
                None
            }
        }
        Term::Iota(..) => None,
    }
}

pub(super) fn check_membership_domain_expr(
    domain_expr: &Expr,
    closure: &ObjectClosure,
    scope: &ElaborationScope,
    env: ElaborationEnv<'_>,
) -> Result<(), ElaborationError> {
    if let Some(sm) = expr_struct_marker(domain_expr, closure, scope, env) {
        return Err(ElaborationError::StructureSoundness(format!(
            "structure `{sm}` cannot be used directly as a membership domain; use \\carrier[...]"
        )));
    }
    Ok(())
}

pub fn collect_supposed_struct_vars(stmt: &Stmt, out: &mut Vec<(String, String)>) {
    let mut stack = vec![stmt];
    while let Some(cur) = stack.pop() {
        match cur {
            Stmt::Struct(subj, snp) => {
                if let Term::Expr(Expr::Var(vs)) = subj.as_ref() {
                    out.push((vs.name_key(), snp.core.phrase.marker.0.clone()));
                }
            }
            Stmt::ExactStruct(subj, app) => {
                if let Term::Expr(Expr::Var(vs)) = subj.as_ref() {
                    out.push((vs.name_key(), app.phrase.marker.0.clone()));
                }
            }
            Stmt::Connected {
                connective: Connective::Conjunction,
                left,
                right,
                ..
            } => {
                stack.push(right);
                stack.push(left);
            }
            _ => {}
        }
    }
}

/// Also collect exact `(binder_position, struct_marker)` evidence from an elaborated
/// (and abbreviation-inlined) proposition term so predicate/adjective abbreviations
/// expanding to a structure predicate (`P(G) := group(G) ∧ ...`) participate in
/// both `StructureSoundness` and non-receiver reconstruction evidence without
/// allowing shadowing plain-set variables of the same name to hijack evidence.
pub fn collect_supposed_struct_vars_from_term(
    reg: &StructureRegistry,
    term: &CanonicalTerm<GlobalId>,
    scope: &ElaborationScope,
    out: &mut Vec<(usize, String)>,
) {
    let mut conjuncts = Vec::new();
    push_split_conjuncts(term, &mut conjuncts);
    for c in conjuncts {
        let mut args = Vec::new();
        let mut head = &c;
        while let CanonicalTerm::App(f, a) = head {
            args.push(a.as_ref());
            head = f.as_ref();
        }
        if let CanonicalTerm::Global(pred_id) = head {
            if let Some(sm) = reg.schema_marker_for_pred_id(*pred_id, args.len()) {
                if let Some(CanonicalTerm::Bound(idx)) = args.last() {
                    if let Some(pos) = scope.len().checked_sub(1 + *idx) {
                        out.push((pos, sm.to_string()));
                    }
                }
            }
        }
    }
}

/// Register non-receiver `Asserted` structure evidence in `scope` from an
/// resolved (and abbreviation-inlined)
/// proposition term, keyed by exact binder position.
#[inline(never)]
pub fn register_asserted_structs_from_guard(
    scope: &mut ElaborationScope,
    _stmt_opt: Option<&Stmt>,
    term: &CanonicalTerm<GlobalId>,
    env: ElaborationEnv<'_>,
) -> Result<(), ElaborationError> {
    // Only the resolved, positive predicate and the actual binder position
    // authorize later projections. A coincidentally matching name cannot.
    if let Some(reg) = env.structures {
        let inlined = if let Some(abbrs) = env.abbreviations {
            inline_abbreviations(term, abbrs, 0)?
        } else {
            term.clone()
        };
        let mut pos_structs = Vec::new();
        collect_supposed_struct_vars_from_term(reg, &inlined, scope, &mut pos_structs);
        for (pos, sm) in pos_structs {
            scope.mark_pos_as_non_receiver_struct(pos, sm);
        }
    }
    Ok(())
}

pub(super) fn check_relation_struct_soundness(
    relation: &Relation,
    lhs_struct: Option<String>,
    rhs_struct: Option<String>,
    closure: &ObjectClosure,
    scope: &ElaborationScope,
    env: ElaborationEnv<'_>,
) -> Result<(), ElaborationError> {
    match relation {
        Relation::Symbol(_, sym, rel_params) => {
            // A member-domain argument is checked after selecting its projection.
            // All other positions retain the original opaque-record check.
            let domain = membership_slot(closure, relation, env);
            if fixed_semantic_relation(sym).is_some() {
                return Ok(());
            }
            if let Some(info) = closure.lookup_name(&sym.marker.0) {
                let mut arg_structs = Vec::with_capacity(rel_params.len() + 2);
                for p in rel_params {
                    arg_structs.push(expr_struct_marker(p, closure, scope, env));
                }
                arg_structs.push(lhs_struct.filter(|_| domain != Some(false)));
                arg_structs.push(rhs_struct.filter(|_| domain != Some(true)));
                check_global_struct_soundness(closure, env, info.id, &arg_structs, &sym.marker.0)?;
            }
        }
        Relation::Expr(_, rel_expr) => {
            check_membership_domain_expr(rel_expr, closure, scope, env)?;
        }
    }
    Ok(())
}

/// The sole implicit coercion is a membership domain. A visible abbreviation
/// may permute the two parameters but cannot add guards, fields or operations.
fn membership_slot(
    closure: &ObjectClosure,
    relation: &Relation,
    env: ElaborationEnv<'_>,
) -> Option<bool> {
    let Relation::Symbol(_, sym, params) = relation else {
        return None;
    };
    if !params.is_empty() {
        return None;
    }
    if let Some(fixed) = fixed_semantic_relation(sym) {
        return matches!(
            fixed,
            FixedSemanticMeaning::Intrinsic(CoreIntrinsicTag::Member)
                | FixedSemanticMeaning::NegatedIntrinsic(CoreIntrinsicTag::Member)
        )
        .then_some(true);
    }
    let id = closure.lookup_name(&sym.marker.0)?.id;
    if env
        .contextual_abbreviations
        .is_some_and(|m| m.contains_key(&id))
        || env.formation_contracts.is_some_and(|m| m.contains_key(&id))
    {
        return None;
    }
    use CanonicalTerm::*;
    let Lam(CoreType::Set, inner) = env.abbreviations?.get(&id)?.term() else {
        return None;
    };
    let Lam(CoreType::Set, body) = inner.as_ref() else {
        return None;
    };
    let App(pred, domain) = body.as_ref() else {
        return None;
    };
    let App(head, element) = pred.as_ref() else {
        return None;
    };
    match (head.as_ref(), element.as_ref(), domain.as_ref()) {
        (Intrinsic(CoreIntrinsicTag::Member), Bound(1), Bound(0)) => Some(true),
        (Intrinsic(CoreIntrinsicTag::Member), Bound(0), Bound(1)) => Some(false),
        _ => None,
    }
}

/// Evidence belongs to an active binder, never to a spelling, equality alias,
/// or an arbitrary term convertible to that binder.
fn carrier_projection(
    scope: &ElaborationScope,
    domain: &CanonicalTerm<GlobalId>,
    env: ElaborationEnv<'_>,
) -> Result<Option<CanonicalTerm<GlobalId>>, ElaborationError> {
    let CanonicalTerm::Bound(index) = domain else {
        return Ok(None);
    };
    let evidence = scope.struct_evidence_entries_at_debruijn(*index);
    if evidence.is_empty() {
        return Ok(None);
    }
    let invalid = || {
        ElaborationError::StructureSoundness(
        "membership requires a unique carrier of a declared or established structure; use \\carrier[...] explicitly".into()
    )
    };
    let registry = env.structures.ok_or_else(invalid)?;
    let mut carrier = None;
    for (schema, kind) in evidence {
        if matches!(
            kind,
            StructVarEvidence::Alias | StructVarEvidence::RecordOnly
        ) {
            continue;
        }
        if let Some(key) = registry.field_key_in_schema(&schema, "carrier") {
            if carrier.as_ref().is_some_and(|prev| prev != &key) {
                return Err(invalid());
            }
            carrier = Some(key);
        }
    }
    let resources = registry
        .visible_field_resources_by_key(&carrier.ok_or_else(invalid)?)
        .ok_or_else(invalid)?;
    Ok(Some(CanonicalTerm::Global(resources.projection_id)))
}

pub(crate) fn membership_domain(
    scope: &ElaborationScope,
    domain: CanonicalTerm<GlobalId>,
    env: ElaborationEnv<'_>,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    Ok(match carrier_projection(scope, &domain, env)? {
        Some(projection) => CanonicalTerm::app(projection, domain),
        None => domain,
    })
}

pub(super) fn relation_operand_projection(
    closure: &ObjectClosure,
    scope: &ElaborationScope,
    relation: &Relation,
    operand: &CanonicalTerm<GlobalId>,
    right: bool,
    env: ElaborationEnv<'_>,
) -> Result<Option<CanonicalTerm<GlobalId>>, ElaborationError> {
    if membership_slot(closure, relation, env) == Some(right) {
        carrier_projection(scope, operand, env)
    } else {
        Ok(None)
    }
}
