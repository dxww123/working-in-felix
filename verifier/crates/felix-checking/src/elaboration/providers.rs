//! Match provider rules to derive structure evidence from guards.
use super::*;

/// Collect structure schema markers asserted directly on `base_term` inside an
/// active local guard (or conjunction thereof): `pred_id(base_term, p_1, ..., p_k)`.
/// Equalities (`Eq`) are never matched (`An equality alone supplies no interface`).
pub(super) fn collect_guard_record_schemas(
    reg: &StructureRegistry,
    guard: &CanonicalTerm<GlobalId>,
    base_term: &CanonicalTerm<GlobalId>,
    out: &mut Vec<String>,
) {
    let base_peeled = peel_id_lam_core(base_term);
    let mut stack = vec![guard];
    let mut seen: std::collections::HashSet<usize> = std::collections::HashSet::new();
    while let Some(cur) = stack.pop() {
        if !seen.insert(cur as *const CanonicalTerm<GlobalId> as usize) {
            continue;
        }
        if let CanonicalTerm::And(l, r) = cur {
            stack.push(r);
            stack.push(l);
            continue;
        }
        let mut args = Vec::new();
        let mut head = cur;
        while let CanonicalTerm::App(f, a) = head {
            args.push(a.as_ref());
            head = f.as_ref();
        }
        if let CanonicalTerm::Global(pred_id) = head {
            if let Some(&subj) = args.last() {
                if peel_id_lam_core(subj) == base_peeled {
                    if let Some(marker) = reg.schema_marker_for_pred_id(*pred_id, args.len()) {
                        if !out.iter().any(|m| m == marker) {
                            out.push(marker.to_string());
                        }
                    }
                }
            }
        }
    }
}

/// Collect all structure schemas actively established for `expr` in the current
/// scope as valid reconstruction record interfaces (matching Haskell
/// `checkedRecordBase`). Plain equality aliases (`Let $N = R$`) and unasserted
/// plain definitions (`Defn::Op`) are excluded.
pub(super) fn established_record_schemas(
    reg: &StructureRegistry,
    expr: &Expr,
    base_term: &CanonicalTerm<GlobalId>,
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    env: ElaborationEnv<'_>,
) -> Result<Vec<String>, ElaborationError> {
    match expr {
        Expr::StructAggregate(_, Some(app), _) | Expr::StructReconstruction(_, app, _, _) => {
            Ok(vec![app.phrase.marker.0.clone()])
        }
        Expr::StructReduct(_, app, inner) => {
            let reduct_marker = &app.phrase.marker.0;
            // Extract `inner_term` directly from the already-elaborated `base_term`
            // (eliminating O(2^k) re-elaboration on alternating reconstruction/reduct chains).
            let inner_term = if let Some((subj, _)) = recognize_canonical_record_reduct(base_term) {
                subj
            } else {
                let rel_len = env
                    .relational_obligations
                    .map(|r| r.borrow().len())
                    .unwrap_or(0);
                let rec_len = env
                    .pending_recursion_preconditions
                    .map(|r| r.borrow().len())
                    .unwrap_or(0);
                let inner_res = elaborate_expr_raw(closure, scope, inner, env);
                if let Some(obls) = env.relational_obligations {
                    obls.borrow_mut().truncate(rel_len);
                }
                if let Some(precs) = env.pending_recursion_preconditions {
                    precs.borrow_mut().truncate(rec_len);
                }
                inner_res?
            };
            let inner_schemas =
                established_record_schemas(reg, inner, &inner_term, closure, scope, env)?;
            if inner_schemas.is_empty() {
                return Err(ElaborationError::StructureSoundness(format!(
                    "reduct base for `{reduct_marker}` has no active structure evidence"
                )));
            }
            if let Some(reduct_schema) = reg.get(reduct_marker) {
                let supplies = inner_schemas.iter().any(|src| {
                    reduct_schema.fields.iter().all(|f| {
                        let target_key = reg.field_key_in_schema(reduct_marker, f);
                        target_key.is_some() && reg.field_key_in_schema(src, f) == target_key
                    })
                });
                if !supplies {
                    return Err(ElaborationError::StructureSoundness(format!(
                        "reduct base structure(s) [{}] do not supply all retained fields of `{reduct_marker}`",
                        inner_schemas.join(", ")
                    )));
                }
            }
            Ok(vec![reduct_marker.clone()])
        }
        _ => {
            let mut schemas = Vec::new();
            match expr {
                Expr::Var(vs) => {
                    let name = vs.name_key();
                    if scope.lookup_debruijn(&name).is_some() {
                        schemas.extend(scope.reconstruction_struct_markers_of(&name));
                    }
                }
                Expr::TypedConstant(_, tok, _) => {
                    // Only proved closed-value `Block::Instance` constants carry an
                    // already-verified structure predicate law; plain `Defn::TypedConstant`
                    // definitions or in-flight instances do not.
                    if let (Some(sg), Some(verified)) = (env.struct_globals, env.verified_instances)
                    {
                        if let Some(info) = closure.lookup_name(&tok.to_display_text()) {
                            if verified.contains_key(&info.id) {
                                if let Some(m) = sg.get(&info.id) {
                                    schemas.push(m.clone());
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
            let inlined_base = if let Some(abbrs) = env.abbreviations {
                inline_abbreviations(base_term, abbrs, 0)?
            } else {
                base_term.clone()
            };
            for guard in scope.current_guards_shifted() {
                let inlined_guard = if let Some(abbrs) = env.abbreviations {
                    inline_abbreviations(&guard, abbrs, 0)?
                } else {
                    guard
                };
                collect_guard_record_schemas(reg, &inlined_guard, &inlined_base, &mut schemas);
            }
            if let Some(prov_env) = env.provider_evidence {
                discover_provider_record_schemas(
                    reg,
                    prov_env,
                    scope,
                    &inlined_base,
                    env.abbreviations,
                    &mut schemas,
                )?;
            }
            Ok(schemas)
        }
    }
}

pub(super) fn push_split_conjuncts(
    term: &CanonicalTerm<GlobalId>,
    out: &mut Vec<CanonicalTerm<GlobalId>>,
) {
    let mut stack = vec![term];
    let mut seen: std::collections::HashSet<usize> = std::collections::HashSet::new();
    while let Some(cur) = stack.pop() {
        if !seen.insert(cur as *const CanonicalTerm<GlobalId> as usize) {
            continue;
        }
        if let CanonicalTerm::And(l, r) = cur {
            stack.push(r);
            stack.push(l);
        } else if *cur != CanonicalTerm::Truth && !out.contains(cur) {
            out.push(cur.clone());
        }
    }
}

struct PeeledProviderRule<'a> {
    binders: usize,
    premises: Vec<CanonicalTerm<GlobalId>>,
    concls: Vec<&'a CanonicalTerm<GlobalId>>,
}

fn peel_set_forall_imp(term: &CanonicalTerm<GlobalId>) -> Option<PeeledProviderRule<'_>> {
    let mut cur = term;
    let mut binders = 0usize;
    let mut raw_premises: Vec<(usize, &CanonicalTerm<GlobalId>)> = Vec::new();
    let mut p_seen: std::collections::HashSet<(usize, usize)> = std::collections::HashSet::new();
    loop {
        match cur {
            CanonicalTerm::Forall(ty, body) => {
                if *ty != CoreType::Set {
                    return None;
                }
                binders += 1;
                cur = body;
            }
            CanonicalTerm::Imp(p, rest) => {
                let mut p_stack = vec![p.as_ref()];
                while let Some(pc) = p_stack.pop() {
                    if !p_seen.insert((binders, pc as *const CanonicalTerm<GlobalId> as usize)) {
                        continue;
                    }
                    if let CanonicalTerm::And(l, r) = pc {
                        p_stack.push(r);
                        p_stack.push(l);
                    } else {
                        raw_premises.push((binders, pc));
                    }
                }
                cur = rest;
            }
            _ => break,
        }
    }
    let premises = raw_premises
        .into_iter()
        .map(|(depth, p)| {
            let shift = binders - depth;
            if shift > 0 {
                felix_core::shift_canonical(shift, 0, p)
            } else {
                p.clone()
            }
        })
        .collect();
    let mut concls = Vec::new();
    let mut c_seen: std::collections::HashSet<usize> = std::collections::HashSet::new();
    let mut c_stack = vec![cur];
    while let Some(cc) = c_stack.pop() {
        if !c_seen.insert(cc as *const CanonicalTerm<GlobalId> as usize) {
            continue;
        }
        if let CanonicalTerm::And(l, r) = cc {
            c_stack.push(r);
            c_stack.push(l);
        } else {
            concls.push(cc);
        }
    }
    Some(PeeledProviderRule {
        binders,
        premises,
        concls,
    })
}

/// Provider-result premises must lie inside the atomic provider-result fragment:
/// no quantifiers/lambdas and no structure field projection applications
/// (matching Haskell `ProviderResultPremises` and rejecting `manifolds-0-open-membership-rejected`).
fn is_valid_provider_premise(
    term: &CanonicalTerm<GlobalId>,
    field_projs: &std::collections::BTreeSet<GlobalId>,
) -> bool {
    let mut stack = vec![term];
    let mut seen: std::collections::HashSet<usize> = std::collections::HashSet::new();
    while let Some(cur) = stack.pop() {
        let ptr = cur as *const CanonicalTerm<GlobalId> as usize;
        if !seen.insert(ptr) {
            continue;
        }
        match cur {
            CanonicalTerm::Global(g) => {
                if field_projs.contains(g) {
                    return false;
                }
            }
            CanonicalTerm::Bound(_)
            | CanonicalTerm::Intrinsic(_)
            | CanonicalTerm::LogicalSelect(_)
            | CanonicalTerm::OpaqueInteger(_)
            | CanonicalTerm::Truth
            | CanonicalTerm::Falsum => {}
            CanonicalTerm::App(l, r) | CanonicalTerm::And(l, r) | CanonicalTerm::Eq(_, l, r) => {
                stack.push(l);
                stack.push(r);
            }
            CanonicalTerm::Not(p) => stack.push(p),
            CanonicalTerm::Or(..)
            | CanonicalTerm::Imp(..)
            | CanonicalTerm::Lam(..)
            | CanonicalTerm::Forall(..)
            | CanonicalTerm::Exists(..) => return false,
        }
    }
    true
}

fn match_provider_pattern(
    pat: &CanonicalTerm<GlobalId>,
    target: &CanonicalTerm<GlobalId>,
    binder_count: usize,
    bindings: &mut [Option<CanonicalTerm<GlobalId>>],
) -> bool {
    let mut stack = vec![(pat, target)];
    let mut seen: std::collections::HashSet<(usize, usize)> = std::collections::HashSet::new();
    while let Some((p, t)) = stack.pop() {
        let key = (
            p as *const CanonicalTerm<GlobalId> as usize,
            t as *const CanonicalTerm<GlobalId> as usize,
        );
        if !seen.insert(key) {
            continue;
        }
        match p {
            CanonicalTerm::Bound(i) => {
                if *i >= binder_count {
                    return false;
                }
                match &bindings[*i] {
                    Some(prev) => {
                        if prev != t {
                            return false;
                        }
                    }
                    None => {
                        bindings[*i] = Some(t.clone());
                    }
                }
            }
            CanonicalTerm::Global(g1) => {
                if !matches!(t, CanonicalTerm::Global(g2) if g1 == g2) {
                    return false;
                }
            }
            CanonicalTerm::Intrinsic(t1) => {
                if !matches!(t, CanonicalTerm::Intrinsic(t2) if t1 == t2) {
                    return false;
                }
            }
            CanonicalTerm::OpaqueInteger(n1) => {
                if !matches!(t, CanonicalTerm::OpaqueInteger(n2) if n1 == n2) {
                    return false;
                }
            }
            CanonicalTerm::Truth => {
                if !matches!(t, CanonicalTerm::Truth) {
                    return false;
                }
            }
            CanonicalTerm::Falsum => {
                if !matches!(t, CanonicalTerm::Falsum) {
                    return false;
                }
            }
            CanonicalTerm::App(pf, pa) => match t {
                CanonicalTerm::App(tf, ta) => {
                    stack.push((pa, ta));
                    stack.push((pf, tf));
                }
                _ => return false,
            },
            CanonicalTerm::Eq(ty1, pl, pr) => match t {
                CanonicalTerm::Eq(ty2, tl, tr) if ty1 == ty2 => {
                    stack.push((pr, tr));
                    stack.push((pl, tl));
                }
                _ => return false,
            },
            CanonicalTerm::Not(inner_p) => match t {
                CanonicalTerm::Not(inner_t) => stack.push((inner_p, inner_t)),
                _ => return false,
            },
            _ => return false,
        }
    }
    true
}

/// Check that every free pattern variable `Bound(i)` in `term` is bound in `bindings`
/// (rejecting undetermined result-only or premise-only variables) and instantiate it
/// into the current scope. Iterative on an explicit heap stack with DAG memoization
/// preserving `Arc` sharing.
fn instantiate_determined_pattern(
    term: &CanonicalTerm<GlobalId>,
    bindings: &[Option<CanonicalTerm<GlobalId>>],
) -> Option<CanonicalTerm<GlobalId>> {
    use std::sync::Arc;
    enum Work<'a> {
        Visit(&'a CanonicalTerm<GlobalId>),
        BuildApp(usize),
        BuildAnd(usize),
        BuildEq(usize, CoreType),
        BuildNot(usize),
    }
    let binding_arcs: Vec<Option<Arc<CanonicalTerm<GlobalId>>>> = bindings
        .iter()
        .map(|opt| opt.as_ref().map(|t| Arc::new(t.clone())))
        .collect();
    let mut stack = vec![Work::Visit(term)];
    let mut out: Vec<Arc<CanonicalTerm<GlobalId>>> = Vec::new();
    let mut memo: std::collections::HashMap<usize, Arc<CanonicalTerm<GlobalId>>> =
        std::collections::HashMap::new();
    while let Some(item) = stack.pop() {
        match item {
            Work::Visit(cur) => {
                let ptr = cur as *const CanonicalTerm<GlobalId> as usize;
                if let Some(cached) = memo.get(&ptr) {
                    out.push(Arc::clone(cached));
                    continue;
                }
                match cur {
                    CanonicalTerm::Bound(i) => {
                        let res = Arc::clone(binding_arcs.get(*i)?.as_ref()?);
                        memo.insert(ptr, Arc::clone(&res));
                        out.push(res);
                    }
                    CanonicalTerm::Global(_)
                    | CanonicalTerm::Intrinsic(_)
                    | CanonicalTerm::LogicalSelect(_)
                    | CanonicalTerm::OpaqueInteger(_)
                    | CanonicalTerm::Truth
                    | CanonicalTerm::Falsum => {
                        let res = Arc::new(cur.clone());
                        memo.insert(ptr, Arc::clone(&res));
                        out.push(res);
                    }
                    CanonicalTerm::App(l, r) => {
                        stack.push(Work::BuildApp(ptr));
                        stack.push(Work::Visit(r));
                        stack.push(Work::Visit(l));
                    }
                    CanonicalTerm::And(l, r) => {
                        stack.push(Work::BuildAnd(ptr));
                        stack.push(Work::Visit(r));
                        stack.push(Work::Visit(l));
                    }
                    CanonicalTerm::Eq(ty, l, r) => {
                        stack.push(Work::BuildEq(ptr, ty.clone()));
                        stack.push(Work::Visit(r));
                        stack.push(Work::Visit(l));
                    }
                    CanonicalTerm::Not(p) => {
                        stack.push(Work::BuildNot(ptr));
                        stack.push(Work::Visit(p));
                    }
                    CanonicalTerm::Or(..)
                    | CanonicalTerm::Imp(..)
                    | CanonicalTerm::Lam(..)
                    | CanonicalTerm::Forall(..)
                    | CanonicalTerm::Exists(..) => return None,
                }
            }
            Work::BuildApp(ptr) => {
                let r = out.pop().unwrap();
                let l = out.pop().unwrap();
                let res = Arc::new(CanonicalTerm::App(l, r));
                memo.insert(ptr, Arc::clone(&res));
                out.push(res);
            }
            Work::BuildAnd(ptr) => {
                let r = out.pop().unwrap();
                let l = out.pop().unwrap();
                let res = Arc::new(CanonicalTerm::And(l, r));
                memo.insert(ptr, Arc::clone(&res));
                out.push(res);
            }
            Work::BuildEq(ptr, ty) => {
                let r = out.pop().unwrap();
                let l = out.pop().unwrap();
                let res = Arc::new(CanonicalTerm::Eq(ty, l, r));
                memo.insert(ptr, Arc::clone(&res));
                out.push(res);
            }
            Work::BuildNot(ptr) => {
                let p = out.pop().unwrap();
                let res = Arc::new(CanonicalTerm::Not(p));
                memo.insert(ptr, Arc::clone(&res));
                out.push(res);
            }
        }
    }
    let root = out.pop()?;
    drop(memo);
    Some(Arc::try_unwrap(root).unwrap_or_else(|arc| (*arc).clone()))
}

#[allow(clippy::too_many_arguments)]
fn can_discharge_provider_premise(
    prov_env: ProviderEvidenceEnv<'_>,
    field_projs: &std::collections::BTreeSet<GlobalId>,
    active_guards: &[CanonicalTerm<GlobalId>],
    goal: &CanonicalTerm<GlobalId>,
    depth: usize,
    budget: &mut usize,
    visiting: &mut Vec<CanonicalTerm<GlobalId>>,
) -> bool {
    if *budget == 0 || depth > 8 {
        return false;
    }
    *budget -= 1;
    if *goal == CanonicalTerm::Truth || active_guards.iter().any(|g| g == goal) {
        return true;
    }
    if let CanonicalTerm::And(l, r) = goal {
        return can_discharge_provider_premise(
            prov_env,
            field_projs,
            active_guards,
            l,
            depth + 1,
            budget,
            visiting,
        ) && can_discharge_provider_premise(
            prov_env,
            field_projs,
            active_guards,
            r,
            depth + 1,
            budget,
            visiting,
        );
    }
    if visiting.iter().any(|v| v == goal) {
        return false;
    }
    let (goal_head, _) = goal.application_spine();
    let CanonicalTerm::Global(goal_pred_id) = goal_head else {
        return false;
    };
    let Some(indices) = prov_env.classifications_by_concl.get(goal_pred_id) else {
        return false;
    };
    visiting.push(goal.clone());
    let mut proved = false;
    'rules: for &idx in indices {
        let Some((owner, _, _, _, fact)) = prov_env.classifications.get(idx) else {
            continue;
        };
        if !is_owner_visible(prov_env.visible_modules, *owner) {
            continue;
        }
        let Some(PeeledProviderRule {
            binders,
            premises,
            concls,
        }) = peel_set_forall_imp(fact.term())
        else {
            continue;
        };
        if premises
            .iter()
            .any(|p| !is_valid_provider_premise(p, field_projs))
        {
            continue;
        }
        for concl in concls {
            let mut bindings = vec![None; binders];
            if !match_provider_pattern(concl, goal, binders, &mut bindings) {
                continue;
            }
            let mut inst_prems = Vec::with_capacity(premises.len());
            let mut all_determined = true;
            for p in &premises {
                match instantiate_determined_pattern(p, &bindings) {
                    Some(ip) => inst_prems.push(ip),
                    None => {
                        all_determined = false;
                        break;
                    }
                }
            }
            if !all_determined {
                continue;
            }
            if inst_prems.iter().all(|ip| {
                can_discharge_provider_premise(
                    prov_env,
                    field_projs,
                    active_guards,
                    ip,
                    depth + 1,
                    budget,
                    visiting,
                )
            }) {
                proved = true;
                break 'rules;
            }
        }
    }
    visiting.pop();
    proved
}

/// Discover checked record interfaces for a provider application term (e.g.
/// `\Equip{X}{A}`, `\OpenRestriction{M}{U}`, `\EmptyCoordinateOver{X}`, or a
/// closed `Block::Instance`) via visible proved provider/classification rules
/// whose result parameters are fully determined by the subject term and whose
/// atomic non-projection premises discharge from active scope guards.
fn discover_provider_record_schemas(
    reg: &StructureRegistry,
    prov_env: ProviderEvidenceEnv<'_>,
    scope: &ElaborationScope,
    base_term: &CanonicalTerm<GlobalId>,
    abbreviations: Option<&std::collections::BTreeMap<GlobalId, FrozenCheckedCore<GlobalId>>>,
    out: &mut Vec<String>,
) -> Result<(), ElaborationError> {
    let (base_head, _) = base_term.application_spine();
    let CanonicalTerm::Global(head_id) = base_head else {
        return Ok(());
    };
    let field_projs = reg.visible_field_projection_ids();
    if field_projs.contains(head_id) {
        return Ok(());
    }
    let Some(indices) = prov_env.classifications_by_concl.get(head_id) else {
        return Ok(());
    };

    let mut active_guards = Vec::new();
    for g in scope.current_guards_shifted() {
        let inlined_g = if let Some(abbrs) = abbreviations {
            inline_abbreviations(&g, abbrs, 0)?
        } else {
            g
        };
        push_split_conjuncts(&inlined_g, &mut active_guards);
    }
    // Also synthesize 0-param structure predicates for designated/asserted bound vars
    // in case a scope (such as a `Block::Struct` header) designated a binder without
    // pushing a duplicate guard.
    let total_binders = scope.len();
    for &(pos, ref marker, ev) in scope.owners() {
        if matches!(
            ev,
            StructVarEvidence::Designated | StructVarEvidence::Asserted
        ) && pos < total_binders
        {
            if let Some(schema) = reg.get(marker) {
                if schema.param_count == 0 {
                    if let Some(pred_id) = schema.pred_id {
                        let idx = total_binders - 1 - pos;
                        let atom = CanonicalTerm::app(
                            CanonicalTerm::Global(pred_id),
                            CanonicalTerm::Bound(idx),
                        );
                        if !active_guards.contains(&atom) {
                            active_guards.push(atom);
                        }
                    }
                }
            }
        }
    }

    let mut budget = 256usize;
    let mut visiting = Vec::new();
    for &idx in indices {
        if budget == 0 {
            break;
        }
        let Some((owner, _, _, _, fact)) = prov_env.classifications.get(idx) else {
            continue;
        };
        if !is_owner_visible(prov_env.visible_modules, *owner) {
            continue;
        }
        let Some(PeeledProviderRule {
            binders,
            premises,
            concls,
        }) = peel_set_forall_imp(fact.term())
        else {
            continue;
        };
        if premises
            .iter()
            .any(|p| !is_valid_provider_premise(p, &field_projs))
        {
            continue;
        }
        for concl in concls {
            let (pred_head, args) = concl.application_spine();
            let CanonicalTerm::Global(pred_id) = pred_head else {
                continue;
            };
            let Some(schema_marker) = reg.schema_marker_for_pred_id(*pred_id, args.len()) else {
                continue;
            };
            let Some(subject_pat) = args.first() else {
                continue;
            };
            let (subj_head, _) = subject_pat.application_spine();
            if !matches!(subj_head, CanonicalTerm::Global(g) if g == head_id) {
                continue;
            }
            let mut bindings = vec![None; binders];
            if !match_provider_pattern(subject_pat, base_term, binders, &mut bindings) {
                continue;
            }
            // Result-only parameter variables are never guessed
            // (`reconstruction-undetermined-rejected.tex`).
            if args[1..]
                .iter()
                .any(|param| instantiate_determined_pattern(param, &bindings).is_none())
            {
                continue;
            }
            let mut inst_prems = Vec::with_capacity(premises.len());
            let mut all_determined = true;
            for p in &premises {
                match instantiate_determined_pattern(p, &bindings) {
                    Some(ip) => inst_prems.push(ip),
                    None => {
                        all_determined = false;
                        break;
                    }
                }
            }
            if !all_determined {
                continue;
            }
            if inst_prems.iter().all(|ip| {
                can_discharge_provider_premise(
                    prov_env,
                    &field_projs,
                    &active_guards,
                    ip,
                    0,
                    &mut budget,
                    &mut visiting,
                )
            }) && !out.iter().any(|existing| existing == schema_marker)
            {
                out.push(schema_marker.to_string());
            }
        }
    }
    Ok(())
}
