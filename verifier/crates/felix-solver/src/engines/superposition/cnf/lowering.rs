//! Lower set terms, atoms and higher-order templates into the first-order signature.
use super::*;
/// Collect the sorted distinct `binder_env` slot indices (`0..q_depth`) that occur free
/// in `term` under `extra_inner` additional inner binders (`extra_inner = 1` for a quantifier body).
pub(super) fn collect_free_slots<G>(
    term: &CanonicalTerm<G>,
    q_depth: usize,
    extra_inner: usize,
) -> Vec<usize> {
    let mut used = vec![false; q_depth];
    let mut stack = vec![(term, extra_inner)];
    while let Some((cur, inner)) = stack.pop() {
        match cur {
            CanonicalTerm::Bound(idx) => {
                if *idx >= inner && *idx < inner + q_depth {
                    let slot = q_depth - 1 - (*idx - inner);
                    used[slot] = true;
                }
            }
            CanonicalTerm::App(a, b)
            | CanonicalTerm::And(a, b)
            | CanonicalTerm::Or(a, b)
            | CanonicalTerm::Imp(a, b)
            | CanonicalTerm::Eq(_, a, b) => {
                stack.push((a, inner));
                stack.push((b, inner));
            }
            CanonicalTerm::Not(a) => stack.push((a, inner)),
            CanonicalTerm::Lam(_, b)
            | CanonicalTerm::Forall(_, b)
            | CanonicalTerm::Exists(_, b) => stack.push((b, inner + 1)),
            _ => {}
        }
    }
    used.into_iter()
        .enumerate()
        .filter_map(|(i, ok)| ok.then_some(i))
        .collect()
}

fn unshift_from_inner<G: Clone>(
    term: &CanonicalTerm<G>,
    amount: usize,
    cutoff: usize,
) -> Option<CanonicalTerm<G>> {
    if amount == 0 {
        return Some(term.clone());
    }
    match term {
        CanonicalTerm::Bound(i) => {
            if *i < cutoff {
                Some(CanonicalTerm::Bound(*i))
            } else if *i < cutoff + amount {
                None
            } else {
                Some(CanonicalTerm::Bound(*i - amount))
            }
        }
        CanonicalTerm::Global(_)
        | CanonicalTerm::Intrinsic(_)
        | CanonicalTerm::LogicalSelect(_)
        | CanonicalTerm::OpaqueInteger(_)
        | CanonicalTerm::Truth
        | CanonicalTerm::Falsum => Some(term.clone()),
        CanonicalTerm::App(a, b) => Some(CanonicalTerm::App(
            Arc::new(unshift_from_inner(a, amount, cutoff)?),
            Arc::new(unshift_from_inner(b, amount, cutoff)?),
        )),
        CanonicalTerm::Lam(ty, b) => Some(CanonicalTerm::Lam(
            ty.clone(),
            Arc::new(unshift_from_inner(b, amount, cutoff + 1)?),
        )),
        CanonicalTerm::Not(a) => Some(CanonicalTerm::Not(Arc::new(unshift_from_inner(
            a, amount, cutoff,
        )?))),
        CanonicalTerm::And(a, b) => Some(CanonicalTerm::And(
            Arc::new(unshift_from_inner(a, amount, cutoff)?),
            Arc::new(unshift_from_inner(b, amount, cutoff)?),
        )),
        CanonicalTerm::Or(a, b) => Some(CanonicalTerm::Or(
            Arc::new(unshift_from_inner(a, amount, cutoff)?),
            Arc::new(unshift_from_inner(b, amount, cutoff)?),
        )),
        CanonicalTerm::Imp(a, b) => Some(CanonicalTerm::Imp(
            Arc::new(unshift_from_inner(a, amount, cutoff)?),
            Arc::new(unshift_from_inner(b, amount, cutoff)?),
        )),
        CanonicalTerm::Eq(ty, a, b) => Some(CanonicalTerm::Eq(
            ty.clone(),
            Arc::new(unshift_from_inner(a, amount, cutoff)?),
            Arc::new(unshift_from_inner(b, amount, cutoff)?),
        )),
        CanonicalTerm::Forall(ty, b) => Some(CanonicalTerm::Forall(
            ty.clone(),
            Arc::new(unshift_from_inner(b, amount, cutoff + 1)?),
        )),
        CanonicalTerm::Exists(ty, b) => Some(CanonicalTerm::Exists(
            ty.clone(),
            Arc::new(unshift_from_inner(b, amount, cutoff + 1)?),
        )),
    }
}

// Deduplicating repeated arguments can give a ground occurrence a different
// template from its universally quantified counterpart. Keep one consistent
// convention throughout each pass, including nested applications.
fn template_modes(positional_only: bool) -> &'static [(bool, usize)] {
    if positional_only {
        &[(false, 12)]
    } else {
        &[(false, 12), (true, 24)]
    }
}

#[inline]
fn push_proto_param<G: Ord>(
    fo_args: &mut Vec<FoTerm>,
    ft: FoTerm,
    dedup: bool,
    param_cap: usize,
) -> Option<ProtoTerm<G>> {
    if dedup {
        if let Some(pidx) = fo_args.iter().position(|x| x == &ft) {
            return Some(ProtoTerm::Param(pidx));
        }
    }
    if fo_args.len() >= param_cap {
        return None;
    }
    let pidx = fo_args.len();
    fo_args.push(ft);
    Some(ProtoTerm::Param(pidx))
}

/// Convert a non-`Set` argument (e.g., `λx:Set. g @ c2 @ x`) into a `ProtoTerm<G>`,
/// lifting EVERY maximal inner-binder-free `CoreType::Set` subterm (both `Forall`-bound
/// variables and ground `Set` expressions like `c2` or `f @ c2`) into `Param(i)` slots!
///
/// Uses linear slots when `!dedup` (`param_cap = 12`, preserving exact `SymId` unification
/// between distinct vars and repeated constants) and falls back to deduplicated slots
/// (`dedup = true, param_cap = 24`) when raw occurrences exceed 12 (unlocking large
/// higher-order terms with 13–60 repeated occurrences of `<= 24` unique params!).
#[allow(clippy::too_many_arguments)]
fn build_proto_lifting_sets<G: Clone + Ord>(
    ref_ctx: &ProofContext<G>,
    term: &CanonicalTerm<G>,
    q_depth: usize,
    extra_inner: usize,
    binder_env: &[Option<FoTerm>],
    fo_args: &mut Vec<FoTerm>,
    sym_table: &mut SymTable<G>,
    type_cache: &mut TypeCache<G>,
    allow_non_set_args: bool,
    dedup: bool,
    param_cap: usize,
) -> Option<ProtoTerm<G>> {
    // Try lifting `term` as a maximal inner-binder-free lowerable subterm.
    // On pure FOF (`!allow_non_set_args`) lift `CoreType::Set` only; on many-sorted/TH0 problems
    // lift any lowerable `Set`/`Prop`/`Arrow` subterm so ground and universally quantified terms
    // (`Q(¬p)` vs `∀x:$o. Q(¬x)`) produce the exact same template `SymId` and unify seamlessly!
    // At the positional cap, keep the remaining rigid structure in the
    // template. Quantified variables still need a slot and may force failure.
    if (!sym_table.positional_only || fo_args.len() < param_cap)
        && matches!(
            term,
            CanonicalTerm::Bound(_)
                | CanonicalTerm::Global(_)
                | CanonicalTerm::Intrinsic(_)
                | CanonicalTerm::OpaqueInteger(_)
                | CanonicalTerm::App(_, _)
        )
    {
        if let Some(unshifted) = unshift_from_inner(term, extra_inner, 0) {
            if allow_non_set_args {
                if let Some(sub_ty) =
                    infer_term_type(ref_ctx, &unshifted, binder_env, sym_table, type_cache)
                {
                    if let Some(ft) = lower_typed_term(
                        ref_ctx,
                        &unshifted,
                        &sub_ty,
                        binder_env,
                        sym_table,
                        type_cache,
                        true,
                    ) {
                        return push_proto_param(fo_args, ft, dedup, param_cap);
                    }
                }
            } else if let Some(ft) =
                lower_set_term(ref_ctx, &unshifted, binder_env, sym_table, type_cache)
            {
                return push_proto_param(fo_args, ft, dedup, param_cap);
            }
        }
    }
    match term {
        CanonicalTerm::Bound(idx) => {
            if *idx < extra_inner {
                Some(ProtoTerm::LocalBound(*idx))
            } else if *idx < extra_inner + q_depth {
                // Lift any quantified outer binder (Set, Prop, or Arrow) into a template param!
                let slot = q_depth - 1 - (*idx - extra_inner);
                let ft = binder_env[slot].as_ref()?;
                push_proto_param(fo_args, ft.clone(), dedup, param_cap)
            } else {
                Some(ProtoTerm::AmbientBound(*idx - extra_inner - q_depth))
            }
        }
        CanonicalTerm::Global(_)
        | CanonicalTerm::Intrinsic(_)
        | CanonicalTerm::LogicalSelect(_)
        | CanonicalTerm::OpaqueInteger(_)
        | CanonicalTerm::Truth
        | CanonicalTerm::Falsum => Some(ProtoTerm::Closed(term.clone())),
        CanonicalTerm::App(a, b) => Some(ProtoTerm::App(
            Arc::new(build_proto_lifting_sets(
                ref_ctx,
                a,
                q_depth,
                extra_inner,
                binder_env,
                fo_args,
                sym_table,
                type_cache,
                allow_non_set_args,
                dedup,
                param_cap,
            )?),
            Arc::new(build_proto_lifting_sets(
                ref_ctx,
                b,
                q_depth,
                extra_inner,
                binder_env,
                fo_args,
                sym_table,
                type_cache,
                allow_non_set_args,
                dedup,
                param_cap,
            )?),
        )),
        CanonicalTerm::Lam(ty, b) => Some(ProtoTerm::Lam(
            ty.clone(),
            Arc::new(build_proto_lifting_sets(
                ref_ctx,
                b,
                q_depth,
                extra_inner + 1,
                binder_env,
                fo_args,
                sym_table,
                type_cache,
                allow_non_set_args,
                dedup,
                param_cap,
            )?),
        )),
        CanonicalTerm::Not(a) => Some(ProtoTerm::Not(Arc::new(build_proto_lifting_sets(
            ref_ctx,
            a,
            q_depth,
            extra_inner,
            binder_env,
            fo_args,
            sym_table,
            type_cache,
            allow_non_set_args,
            dedup,
            param_cap,
        )?))),
        CanonicalTerm::And(a, b) => Some(ProtoTerm::And(
            Arc::new(build_proto_lifting_sets(
                ref_ctx,
                a,
                q_depth,
                extra_inner,
                binder_env,
                fo_args,
                sym_table,
                type_cache,
                allow_non_set_args,
                dedup,
                param_cap,
            )?),
            Arc::new(build_proto_lifting_sets(
                ref_ctx,
                b,
                q_depth,
                extra_inner,
                binder_env,
                fo_args,
                sym_table,
                type_cache,
                allow_non_set_args,
                dedup,
                param_cap,
            )?),
        )),
        CanonicalTerm::Or(a, b) => Some(ProtoTerm::Or(
            Arc::new(build_proto_lifting_sets(
                ref_ctx,
                a,
                q_depth,
                extra_inner,
                binder_env,
                fo_args,
                sym_table,
                type_cache,
                allow_non_set_args,
                dedup,
                param_cap,
            )?),
            Arc::new(build_proto_lifting_sets(
                ref_ctx,
                b,
                q_depth,
                extra_inner,
                binder_env,
                fo_args,
                sym_table,
                type_cache,
                allow_non_set_args,
                dedup,
                param_cap,
            )?),
        )),
        CanonicalTerm::Imp(a, b) => Some(ProtoTerm::Imp(
            Arc::new(build_proto_lifting_sets(
                ref_ctx,
                a,
                q_depth,
                extra_inner,
                binder_env,
                fo_args,
                sym_table,
                type_cache,
                allow_non_set_args,
                dedup,
                param_cap,
            )?),
            Arc::new(build_proto_lifting_sets(
                ref_ctx,
                b,
                q_depth,
                extra_inner,
                binder_env,
                fo_args,
                sym_table,
                type_cache,
                allow_non_set_args,
                dedup,
                param_cap,
            )?),
        )),
        CanonicalTerm::Eq(ty, a, b) => Some(ProtoTerm::Eq(
            ty.clone(),
            Arc::new(build_proto_lifting_sets(
                ref_ctx,
                a,
                q_depth,
                extra_inner,
                binder_env,
                fo_args,
                sym_table,
                type_cache,
                allow_non_set_args,
                dedup,
                param_cap,
            )?),
            Arc::new(build_proto_lifting_sets(
                ref_ctx,
                b,
                q_depth,
                extra_inner,
                binder_env,
                fo_args,
                sym_table,
                type_cache,
                allow_non_set_args,
                dedup,
                param_cap,
            )?),
        )),
        CanonicalTerm::Forall(ty, b) => Some(ProtoTerm::Forall(
            ty.clone(),
            Arc::new(build_proto_lifting_sets(
                ref_ctx,
                b,
                q_depth,
                extra_inner + 1,
                binder_env,
                fo_args,
                sym_table,
                type_cache,
                allow_non_set_args,
                dedup,
                param_cap,
            )?),
        )),
        CanonicalTerm::Exists(ty, b) => Some(ProtoTerm::Exists(
            ty.clone(),
            Arc::new(build_proto_lifting_sets(
                ref_ctx,
                b,
                q_depth,
                extra_inner + 1,
                binder_env,
                fo_args,
                sym_table,
                type_cache,
                allow_non_set_args,
                dedup,
                param_cap,
            )?),
        )),
    }
}

/// Convert `term` (living under `extra_inner` local binders + `q_depth` enclosing formula binders)
/// into a `ProtoTerm<G>` where each slot in `used_slots` becomes `Param(pos)`.
pub(super) fn build_proto_term<G: Clone + Ord>(
    term: &CanonicalTerm<G>,
    q_depth: usize,
    extra_inner: usize,
    slot_to_param: &[Option<usize>],
) -> Option<ProtoTerm<G>> {
    match term {
        CanonicalTerm::Bound(idx) => {
            if *idx < extra_inner {
                Some(ProtoTerm::LocalBound(*idx))
            } else if *idx < extra_inner + q_depth {
                let slot = q_depth - 1 - (*idx - extra_inner);
                let param = slot_to_param[slot]?;
                Some(ProtoTerm::Param(param))
            } else {
                Some(ProtoTerm::AmbientBound(*idx - extra_inner - q_depth))
            }
        }
        CanonicalTerm::Global(_)
        | CanonicalTerm::Intrinsic(_)
        | CanonicalTerm::LogicalSelect(_)
        | CanonicalTerm::OpaqueInteger(_)
        | CanonicalTerm::Truth
        | CanonicalTerm::Falsum => Some(ProtoTerm::Closed(term.clone())),
        CanonicalTerm::App(a, b) => Some(ProtoTerm::App(
            Arc::new(build_proto_term(a, q_depth, extra_inner, slot_to_param)?),
            Arc::new(build_proto_term(b, q_depth, extra_inner, slot_to_param)?),
        )),
        CanonicalTerm::Lam(ty, b) => Some(ProtoTerm::Lam(
            ty.clone(),
            Arc::new(build_proto_term(
                b,
                q_depth,
                extra_inner + 1,
                slot_to_param,
            )?),
        )),
        CanonicalTerm::Not(a) => Some(ProtoTerm::Not(Arc::new(build_proto_term(
            a,
            q_depth,
            extra_inner,
            slot_to_param,
        )?))),
        CanonicalTerm::And(a, b) => Some(ProtoTerm::And(
            Arc::new(build_proto_term(a, q_depth, extra_inner, slot_to_param)?),
            Arc::new(build_proto_term(b, q_depth, extra_inner, slot_to_param)?),
        )),
        CanonicalTerm::Or(a, b) => Some(ProtoTerm::Or(
            Arc::new(build_proto_term(a, q_depth, extra_inner, slot_to_param)?),
            Arc::new(build_proto_term(b, q_depth, extra_inner, slot_to_param)?),
        )),
        CanonicalTerm::Imp(a, b) => Some(ProtoTerm::Imp(
            Arc::new(build_proto_term(a, q_depth, extra_inner, slot_to_param)?),
            Arc::new(build_proto_term(b, q_depth, extra_inner, slot_to_param)?),
        )),
        CanonicalTerm::Eq(ty, a, b) => Some(ProtoTerm::Eq(
            ty.clone(),
            Arc::new(build_proto_term(a, q_depth, extra_inner, slot_to_param)?),
            Arc::new(build_proto_term(b, q_depth, extra_inner, slot_to_param)?),
        )),
        CanonicalTerm::Forall(ty, b) => Some(ProtoTerm::Forall(
            ty.clone(),
            Arc::new(build_proto_term(
                b,
                q_depth,
                extra_inner + 1,
                slot_to_param,
            )?),
        )),
        CanonicalTerm::Exists(ty, b) => Some(ProtoTerm::Exists(
            ty.clone(),
            Arc::new(build_proto_term(
                b,
                q_depth,
                extra_inner + 1,
                slot_to_param,
            )?),
        )),
    }
}

/// Infer the `CoreType` of a term under `binder_env` without allocating a `ScopedCheckedCore`.
fn infer_term_type<G: Clone + Ord>(
    ref_ctx: &ProofContext<G>,
    term: &CanonicalTerm<G>,
    binder_env: &[Option<FoTerm>],
    sym_table: &SymTable<G>,
    type_cache: &mut TypeCache<G>,
) -> Option<CoreType> {
    let q_depth = binder_env.len();
    match term {
        CanonicalTerm::Bound(idx) => {
            if *idx < q_depth {
                let slot = q_depth - 1 - *idx;
                let ft = binder_env[slot].as_ref()?;
                Some(sym_table.term_type(ft).clone())
            } else {
                let amb = CanonicalTerm::Bound(*idx - q_depth);
                cached_core_type(ref_ctx, &amb, type_cache)
            }
        }
        CanonicalTerm::Global(_)
        | CanonicalTerm::Intrinsic(_)
        | CanonicalTerm::OpaqueInteger(_)
        | CanonicalTerm::LogicalSelect(_) => cached_core_type(ref_ctx, term, type_cache),
        CanonicalTerm::Truth
        | CanonicalTerm::Falsum
        | CanonicalTerm::Not(_)
        | CanonicalTerm::And(_, _)
        | CanonicalTerm::Or(_, _)
        | CanonicalTerm::Imp(_, _)
        | CanonicalTerm::Eq(_, _, _)
        | CanonicalTerm::Forall(_, _)
        | CanonicalTerm::Exists(_, _) => Some(CoreType::Prop),
        CanonicalTerm::App(f, _) => match infer_term_type(ref_ctx, f, binder_env, sym_table, type_cache)? {
            CoreType::Arrow(_, ref cod) => Some(cod.as_ref().clone()),
            _ => None,
        },
        CanonicalTerm::Lam(_, _) => None,
    }
}

/// Lower a higher-order or compound expression of `expected_ty` into `(SymId, Vec<FoTerm>)`
/// via `TypedTemplate` / `PropTemplate`, exposing lowerable spine arguments (and captured
/// outer quantified variables) to first-order unification & equality rewriting.
#[allow(clippy::too_many_arguments)]
fn lower_template_expr<G: Clone + Ord>(
    ref_ctx: &ProofContext<G>,
    term: &CanonicalTerm<G>,
    expected_ty: &CoreType,
    as_prop_atom: bool,
    binder_env: &[Option<FoTerm>],
    sym_table: &mut SymTable<G>,
    type_cache: &mut TypeCache<G>,
    allow_non_set_args: bool,
) -> Option<(SymId, Vec<FoTerm>)> {
    let q_depth = binder_env.len();

    // 1. Spine-aware lowering: for `head @ a_0 @ ... @ a_{k-1}` where `head` lives in
    //    `ref_ctx` and yields `expected_ty`, expose EVERY lowerable spine argument as
    //    a dedicated `Param`, so `flx_repl @ c0 @ (λx. ...)` and `flx_repl @ X0 @ (λx. ...)`
    //    share the EXACT SAME `SymId` and unify seamlessly!
    if let CanonicalTerm::App(_, _) = term {
        let (head, args) = term.application_spine();
        let head_proto = match head {
            CanonicalTerm::Bound(idx) if *idx >= q_depth => Some((
                CanonicalTerm::Bound(*idx - q_depth),
                ProtoTerm::AmbientBound(*idx - q_depth),
            )),
            CanonicalTerm::Global(_)
            | CanonicalTerm::Intrinsic(_)
            | CanonicalTerm::OpaqueInteger(_)
            | CanonicalTerm::LogicalSelect(_) => {
                Some((head.clone(), ProtoTerm::Closed(head.clone())))
            }
            _ => None,
        };
        if let Some((head_in_ctx, head_p)) = head_proto {
            if let Some(head_ty) = cached_core_type(ref_ctx, &head_in_ctx, type_cache) {
                let mut cur_ty = &head_ty;
                let mut arg_tys = Vec::with_capacity(args.len());
                let mut ok = true;
                for _ in 0..args.len() {
                    if let CoreType::Arrow(dom, cod) = cur_ty {
                        arg_tys.push(dom.as_ref());
                        cur_ty = cod.as_ref();
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok && cur_ty == expected_ty {
                    for &(dedup, param_cap) in template_modes(sym_table.positional_only) {
                        let mut fo_args: Vec<FoTerm> = Vec::new();
                        let mut acc = head_p.clone();
                        let mut all_ok = true;

                        for (i, &arg_ty) in arg_tys.iter().enumerate() {
                            let arg_p = if *arg_ty == CoreType::Set {
                                if let Some(ft) = lower_typed_term(
                                    ref_ctx,
                                    args[i],
                                    arg_ty,
                                    binder_env,
                                    sym_table,
                                    type_cache,
                                    allow_non_set_args,
                                ) {
                                    match push_proto_param(&mut fo_args, ft, dedup, param_cap) {
                                        Some(p) => p,
                                        None => {
                                            all_ok = false;
                                            break;
                                        }
                                    }
                                } else {
                                    all_ok = false;
                                    break;
                                }
                            } else {
                                match build_proto_lifting_sets(
                                    ref_ctx,
                                    args[i],
                                    q_depth,
                                    0,
                                    binder_env,
                                    &mut fo_args,
                                    sym_table,
                                    type_cache,
                                    allow_non_set_args,
                                    dedup,
                                    param_cap,
                                ) {
                                    Some(p) => p,
                                    None => {
                                        all_ok = false;
                                        break;
                                    }
                                }
                            };
                            acc = ProtoTerm::App(Arc::new(acc), Arc::new(arg_p));
                        }

                        if all_ok {
                            let dummies: Vec<CanonicalTerm<G>> = fo_args
                                .iter()
                                .map(|a| default_inhabitant(sym_table.term_type(a)))
                                .collect();
                            let probe = acc.instantiate(&dummies, 0, 0);
                            if ref_ctx
                                .scoped_term(&probe)
                                .ok()
                                .is_some_and(|sc| sc.core_type() == expected_ty)
                            {
                                let param_sorts: Vec<u16> =
                                    fo_args.iter().map(|a| sym_table.term_sort(a)).collect();
                                let sym = if as_prop_atom {
                                    sym_table.intern_prop_template(param_sorts, acc)
                                } else {
                                    sym_table.intern_typed_template(
                                        expected_ty.clone(),
                                        param_sorts,
                                        acc,
                                    )
                                };
                                return Some((sym, fo_args));
                            }
                        }
                    }
                }
            }
        }
    }

    capture_template(ref_ctx, term, expected_ty, as_prop_atom, binder_env, sym_table)
}

/// Capture the free binder slots of the whole expression. The first-order
/// path also lands here when an argument fails. Retrying the same arguments
/// in the spine-aware path would double the work at each enclosing call.
fn capture_template<G: Clone + Ord>(
    ref_ctx: &ProofContext<G>,
    term: &CanonicalTerm<G>,
    expected_ty: &CoreType,
    as_prop_atom: bool,
    binder_env: &[Option<FoTerm>],
    sym_table: &mut SymTable<G>,
) -> Option<(SymId, Vec<FoTerm>)> {
    let q_depth = binder_env.len();
    let used_slots = collect_free_slots(term, q_depth, 0);
    let mut slot_to_param = vec![None; q_depth];
    let mut fo_args = Vec::with_capacity(used_slots.len());
    for (pidx, &slot) in used_slots.iter().enumerate() {
        fo_args.push(binder_env[slot].clone()?);
        slot_to_param[slot] = Some(pidx);
    }
    let proto = build_proto_term(term, q_depth, 0, &slot_to_param)?;
    let dummies: Vec<CanonicalTerm<G>> = fo_args
        .iter()
        .map(|a| default_inhabitant(sym_table.term_type(a)))
        .collect();
    let probe = proto.instantiate(&dummies, 0, 0);
    let probe_sc = ref_ctx.scoped_term(&probe).ok()?;
    if probe_sc.core_type() != expected_ty {
        return None;
    }
    let param_sorts: Vec<u16> = fo_args.iter().map(|a| sym_table.term_sort(a)).collect();
    let sym = if as_prop_atom {
        sym_table.intern_prop_template(param_sorts, proto)
    } else {
        sym_table.intern_typed_template(expected_ty.clone(), param_sorts, proto)
    };
    Some((sym, fo_args))
}

/// Share the fast monomorphic application path across all sorts (`Set`, `Prop`, `Arrow`),
/// falling back to `HoApp` for variable/complex heads and to templates for lambda arguments.
#[allow(clippy::too_many_arguments)]
fn lower_application<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    term: &CanonicalTerm<G>,
    expected: &CoreType,
    as_prop_atom: bool,
    env: &[Option<FoTerm>],
    symbols: &mut SymTable<G>,
    types: &mut TypeCache<G>,
    allow_non_set_args: bool,
) -> Option<(SymId, Vec<FoTerm>)> {
    let (head, args) = term.application_spine();
    let ambient = match head {
        CanonicalTerm::Bound(i) if *i >= env.len() => Some(CanonicalTerm::Bound(*i - env.len())),
        CanonicalTerm::Global(_) | CanonicalTerm::Intrinsic(_) => Some(head.clone()),
        CanonicalTerm::OpaqueInteger(_) if *expected == CoreType::Set => Some(head.clone()),
        _ => None,
    };
    let mut mono_arg_tys: Vec<CoreType> = Vec::new();
    let mut all_set_args = true;
    let static_head = ambient.filter(|symbol| {
        let Some(ty) = cached_core_type(ctx, symbol, types) else {
            return false;
        };
        let mut curr = &ty;
        mono_arg_tys.clear();
        all_set_args = true;
        for _ in &args {
            let CoreType::Arrow(dom, cod) = curr else {
                return false;
            };
            if **dom != CoreType::Set {
                all_set_args = false;
            }
            mono_arg_tys.push(dom.as_ref().clone());
            curr = cod;
        }
        curr == expected
    });
    if let Some(function) = static_head {
        // Pure FOF problems (`!allow_non_set_args`, e.g. `flx_repl @ S @ (λx. ...)`):
        // keep non-Set lambda arguments on the single-sorted spine-aware template path with zero
        // sort-table allocation or `is_many_sorted()` overhead.
        if !all_set_args && !allow_non_set_args {
            return lower_template_expr(
                ctx,
                term,
                expected,
                as_prop_atom,
                env,
                symbols,
                types,
                false,
            );
        }
        let mut lowered = Vec::with_capacity(args.len());
        let mut ok = true;
        for (arg, arg_ty) in args.iter().zip(mono_arg_tys.iter()) {
            if *arg_ty == CoreType::Prop {
                symbols.mark_has_prop_arg_fun();
            }
            let Some(value) =
                lower_typed_term(ctx, arg, arg_ty, env, symbols, types, allow_non_set_args)
            else {
                ok = false;
                break;
            };
            lowered.push(value);
        }
        if ok {
            let ret_sort = if as_prop_atom {
                SORT_SET
            } else {
                symbols.intern_sort(expected)?
            };
            return Some((
                symbols.intern_sorted(function, lowered.len(), ret_sort),
                lowered,
            ));
        }
        // Pure first-order argument failure: go straight to whole-expression capture so
        // failed subterms are never retried in the spine-aware template path.
        if all_set_args {
            return capture_template(ctx, term, expected, as_prop_atom, env, symbols);
        }
        return lower_template_expr(
            ctx,
            term,
            expected,
            as_prop_atom,
            env,
            symbols,
            types,
            allow_non_set_args,
        );
    }

    // Higher-order variable / complex head application `f @ a`: lower via typed `HoApp`.
    if allow_non_set_args {
        if let CanonicalTerm::App(fun, arg) = term {
            if let Some(CoreType::Arrow(ref dom, ref cod)) =
                infer_term_type(ctx, fun, env, symbols, types)
            {
                if cod.as_ref() == expected {
                    let fun_ty = CoreType::Arrow(dom.clone(), cod.clone());
                    if let (Some(ff), Some(fa)) = (
                        lower_typed_term(ctx, fun, &fun_ty, env, symbols, types, true),
                        lower_typed_term(ctx, arg, dom, env, symbols, types, true),
                    ) {
                        let dom_s = symbols.intern_sort(dom)?;
                        let cod_s = symbols.intern_sort(cod)?;
                        let ho_sym = symbols.intern_ho_app(dom_s, cod_s);
                        return Some((ho_sym, vec![ff, fa]));
                    }
                }
            }
        }
    }

    lower_template_expr(
        ctx,
        term,
        expected,
        as_prop_atom,
        env,
        symbols,
        types,
        allow_non_set_args,
    )
}

/// Translate a term of arbitrary `expected_ty` (`Set`, `Prop`, or `Arrow`) under `binder_env`
/// into a sorted `FoTerm`. Interns `expected_ty` lazily only once lowering succeeds.
pub(super) fn lower_typed_term<G: Clone + Ord>(
    ref_ctx: &ProofContext<G>,
    term: &CanonicalTerm<G>,
    expected_ty: &CoreType,
    binder_env: &[Option<FoTerm>],
    sym_table: &mut SymTable<G>,
    type_cache: &mut TypeCache<G>,
    allow_non_set_args: bool,
) -> Option<FoTerm> {
    #[cfg(test)]
    if *expected_ty == CoreType::Set {
        super::tests::SET_VISITS.with(|visits| visits.set(visits.get() + 1));
    }
    let q_depth = binder_env.len();
    match term {
        CanonicalTerm::Bound(idx) => {
            if *idx < q_depth {
                let slot = q_depth - 1 - *idx;
                let ft = binder_env[slot].clone()?;
                if sym_table.term_type(&ft) != expected_ty {
                    return None;
                }
                Some(ft)
            } else {
                let amb = CanonicalTerm::Bound(*idx - q_depth);
                if cached_core_type(ref_ctx, &amb, type_cache).as_ref() != Some(expected_ty) {
                    return None;
                }
                let expected_sort = sym_table.intern_sort(expected_ty)?;
                let sym = sym_table.intern_sorted(amb, 0, expected_sort);
                Some(FoTerm::constant(sym))
            }
        }
        CanonicalTerm::Global(_)
        | CanonicalTerm::Intrinsic(_)
        | CanonicalTerm::OpaqueInteger(_) => {
            if cached_core_type(ref_ctx, term, type_cache).as_ref() != Some(expected_ty) {
                return None;
            }
            let expected_sort = sym_table.intern_sort(expected_ty)?;
            let sym = sym_table.intern_sorted(term.clone(), 0, expected_sort);
            Some(FoTerm::constant(sym))
        }
        CanonicalTerm::Truth | CanonicalTerm::Falsum if *expected_ty == CoreType::Prop => {
            let expected_sort = sym_table.intern_sort(expected_ty)?;
            let sym = sym_table.intern_sorted(term.clone(), 0, expected_sort);
            Some(FoTerm::constant(sym))
        }
        CanonicalTerm::App(_, _) => {
            let (sym, args) = lower_application(
                ref_ctx,
                term,
                expected_ty,
                false,
                binder_env,
                sym_table,
                type_cache,
                allow_non_set_args,
            )?;
            Some(FoTerm::app(sym, args))
        }
        _ if *expected_ty != CoreType::Set => {
            for &(dedup, param_cap) in template_modes(sym_table.positional_only) {
                let mut fo_args = Vec::new();
                if let Some(proto) = build_proto_lifting_sets(
                    ref_ctx,
                    term,
                    q_depth,
                    0,
                    binder_env,
                    &mut fo_args,
                    sym_table,
                    type_cache,
                    allow_non_set_args,
                    dedup,
                    param_cap,
                ) {
                    let dummies: Vec<CanonicalTerm<G>> = fo_args
                        .iter()
                        .map(|a| default_inhabitant(sym_table.term_type(a)))
                        .collect();
                    let probe = proto.instantiate(&dummies, 0, 0);
                    if ref_ctx
                        .scoped_term(&probe)
                        .ok()
                        .is_some_and(|sc| sc.core_type() == expected_ty)
                    {
                        let param_sorts: Vec<u16> =
                            fo_args.iter().map(|a| sym_table.term_sort(a)).collect();
                        let sym = sym_table.intern_typed_template(
                            expected_ty.clone(),
                            param_sorts,
                            proto,
                        );
                        return Some(FoTerm::app(sym, fo_args));
                    }
                }
            }
            let (sym, args) = capture_template(
                ref_ctx,
                term,
                expected_ty,
                false,
                binder_env,
                sym_table,
            )?;
            Some(FoTerm::app(sym, args))
        }
        _ => None,
    }
}

/// Translate a term of type `Set` under `binder_env` into `FoTerm`.
pub(super) fn lower_set_term<G: Clone + Ord>(
    ref_ctx: &ProofContext<G>,
    term: &CanonicalTerm<G>,
    binder_env: &[Option<FoTerm>],
    sym_table: &mut SymTable<G>,
    type_cache: &mut TypeCache<G>,
) -> Option<FoTerm> {
    lower_typed_term(
        ref_ctx,
        term,
        &CoreType::Set,
        binder_env,
        sym_table,
        type_cache,
        false,
    )
}

/// Translate an atomic proposition under `binder_env` into `FoAtom`.
///
/// - Any non-`Prop` equality `Eq(ty, l, r)` lowers natively to `FoAtom::Eq(fl, fr)` (enabling
///   full many-sorted superposition & demodulation over `Set` and `Arrow` types!).
/// - When `has_prop_quant` is true (FOOL `$o` quantifiers present), non-`Eq` atomic propositions
///   lower uniformly as `Pred(PropTrue, [ft])` so `$o` variables unify directly with ground
///   propositions and predicates (zero overhead when `!has_prop_quant` on pure FOF).
#[allow(clippy::too_many_arguments)]
pub(super) fn lower_atom<G: Clone + Ord>(
    ref_ctx: &ProofContext<G>,
    term: &CanonicalTerm<G>,
    binder_env: &[Option<FoTerm>],
    sym_table: &mut SymTable<G>,
    type_cache: &mut TypeCache<G>,
    has_prop_quant: bool,
    has_non_set_ho: bool,
) -> Option<FoAtom> {
    let q_depth = binder_env.len();
    if let CanonicalTerm::Eq(ty, l, r) = term {
        if *ty != CoreType::Prop {
            if let (Some(fl), Some(fr)) = (
                lower_typed_term(
                    ref_ctx,
                    l,
                    ty,
                    binder_env,
                    sym_table,
                    type_cache,
                    has_non_set_ho,
                ),
                lower_typed_term(
                    ref_ctx,
                    r,
                    ty,
                    binder_env,
                    sym_table,
                    type_cache,
                    has_non_set_ho,
                ),
            ) {
                return Some(FoAtom::Eq(fl, fr));
            }
            let (sym, fo_args) = lower_template_expr(
                ref_ctx,
                term,
                &CoreType::Prop,
                true,
                binder_env,
                sym_table,
                type_cache,
                has_non_set_ho,
            )?;
            return Some(FoAtom::pred(sym, fo_args));
        }
    }
    if has_prop_quant {
        if let Some(ft) = lower_typed_term(
            ref_ctx,
            term,
            &CoreType::Prop,
            binder_env,
            sym_table,
            type_cache,
            true,
        ) {
            let pred = sym_table.intern_prop_true_pred();
            return Some(FoAtom::pred(pred, [ft]));
        }
    }
    match term {
        CanonicalTerm::Bound(idx) => {
            if *idx < q_depth {
                let slot = q_depth - 1 - *idx;
                let ft = binder_env[slot].clone()?;
                if sym_table.term_sort(&ft) == SORT_PROP {
                    let pred = sym_table.intern_prop_true_pred();
                    return Some(FoAtom::pred(pred, [ft]));
                }
                return None;
            }
            let amb = CanonicalTerm::Bound(*idx - q_depth);
            if cached_core_type(ref_ctx, &amb, type_cache)? != CoreType::Prop {
                return None;
            }
            let sym = sym_table.intern(amb, 0);
            Some(FoAtom::pred(sym, []))
        }
        CanonicalTerm::Global(_) | CanonicalTerm::Intrinsic(_) => {
            if cached_core_type(ref_ctx, term, type_cache)? != CoreType::Prop {
                return None;
            }
            let sym = sym_table.intern(term.clone(), 0);
            Some(FoAtom::pred(sym, []))
        }
        CanonicalTerm::App(_, _) => {
            let (sym, args) = lower_application(
                ref_ctx,
                term,
                &CoreType::Prop,
                true,
                binder_env,
                sym_table,
                type_cache,
                has_non_set_ho,
            )?;
            Some(FoAtom::pred(sym, args))
        }
        _ => None,
    }
}
