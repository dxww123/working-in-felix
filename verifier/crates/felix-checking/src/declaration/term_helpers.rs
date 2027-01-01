//! Pure term, formula, FOF lowering, equality-chain, and proof-tree helper routines.

use super::*;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum HeredityShape {
    AlphaBetaGuardIn,
}

pub(super) fn forward_view_target_global(conj: &CanonicalTerm<GlobalId>) -> Option<GlobalId> {
    let mut cur = conj;
    loop {
        match cur {
            CanonicalTerm::Forall(_, body) => cur = body,
            CanonicalTerm::Imp(inner, rhs) if **rhs == CanonicalTerm::Falsum => {
                cur = inner;
                break;
            }
            CanonicalTerm::Imp(_, body) => cur = body,
            CanonicalTerm::Not(inner) => {
                cur = inner;
                break;
            }
            _ => break,
        }
    }
    if let CanonicalTerm::App(lhs, rhs) = cur {
        if let CanonicalTerm::App(intr, _) = lhs.as_ref() {
            if **intr == CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member) {
                if let CanonicalTerm::Global(gid) = rhs.application_spine().0 {
                    return Some(*gid);
                }
                return None;
            }
        }
    }
    if let CanonicalTerm::Global(gid) = cur.application_spine().0 {
        return Some(*gid);
    }
    None
}

pub(super) fn unfold_global_in_term(
    term: &CanonicalTerm<GlobalId>,
    target: GlobalId,
    def: &CanonicalTerm<GlobalId>,
) -> CanonicalTerm<GlobalId> {
    // Iterative, DAG-memoized global unfolding (`R13-G4-F7`, `R13-G7-P2-17`).
    use std::sync::Arc;
    enum Work<'a> {
        Visit(&'a CanonicalTerm<GlobalId>),
        BuildNot(usize),
        BuildAnd(usize),
        BuildOr(usize),
        BuildImp(usize),
        BuildEq(usize, CoreType),
        BuildLam(usize, CoreType),
        BuildForall(usize, CoreType),
        BuildExists(usize, CoreType),
        BuildSpine {
            ptr: usize,
            is_target: bool,
            arg_count: usize,
        },
    }
    let mut memo: std::collections::HashMap<usize, Arc<CanonicalTerm<GlobalId>>> =
        std::collections::HashMap::new();
    let mut stack = vec![Work::Visit(term)];
    let mut out: Vec<Arc<CanonicalTerm<GlobalId>>> = Vec::new();
    while let Some(item) = stack.pop() {
        match item {
            Work::Visit(cur) => {
                let ptr = cur as *const CanonicalTerm<GlobalId> as usize;
                if let Some(cached) = memo.get(&ptr) {
                    out.push(Arc::clone(cached));
                    continue;
                }
                match cur {
                    CanonicalTerm::Bound(_)
                    | CanonicalTerm::Intrinsic(_)
                    | CanonicalTerm::LogicalSelect(_)
                    | CanonicalTerm::OpaqueInteger(_)
                    | CanonicalTerm::Falsum
                    | CanonicalTerm::Truth => {
                        let res = Arc::new(cur.clone());
                        memo.insert(ptr, Arc::clone(&res));
                        out.push(res);
                    }
                    CanonicalTerm::Global(gid) => {
                        let res = Arc::new(if *gid == target {
                            def.clone()
                        } else {
                            CanonicalTerm::Global(*gid)
                        });
                        memo.insert(ptr, Arc::clone(&res));
                        out.push(res);
                    }
                    CanonicalTerm::Not(p) => {
                        stack.push(Work::BuildNot(ptr));
                        stack.push(Work::Visit(p));
                    }
                    CanonicalTerm::And(l, r) => {
                        stack.push(Work::BuildAnd(ptr));
                        stack.push(Work::Visit(r));
                        stack.push(Work::Visit(l));
                    }
                    CanonicalTerm::Or(l, r) => {
                        stack.push(Work::BuildOr(ptr));
                        stack.push(Work::Visit(r));
                        stack.push(Work::Visit(l));
                    }
                    CanonicalTerm::Imp(l, r) => {
                        stack.push(Work::BuildImp(ptr));
                        stack.push(Work::Visit(r));
                        stack.push(Work::Visit(l));
                    }
                    CanonicalTerm::Eq(ty, l, r) => {
                        stack.push(Work::BuildEq(ptr, ty.clone()));
                        stack.push(Work::Visit(r));
                        stack.push(Work::Visit(l));
                    }
                    CanonicalTerm::Lam(ty, b) => {
                        stack.push(Work::BuildLam(ptr, ty.clone()));
                        stack.push(Work::Visit(b));
                    }
                    CanonicalTerm::Forall(ty, b) => {
                        stack.push(Work::BuildForall(ptr, ty.clone()));
                        stack.push(Work::Visit(b));
                    }
                    CanonicalTerm::Exists(ty, b) => {
                        stack.push(Work::BuildExists(ptr, ty.clone()));
                        stack.push(Work::Visit(b));
                    }
                    CanonicalTerm::App(_, _) => {
                        let (head, args) = cur.application_spine();
                        let is_target =
                            matches!(head, CanonicalTerm::Global(gid) if *gid == target);
                        stack.push(Work::BuildSpine {
                            ptr,
                            is_target,
                            arg_count: args.len(),
                        });
                        for arg in args.into_iter().rev() {
                            stack.push(Work::Visit(arg));
                        }
                        if !is_target {
                            stack.push(Work::Visit(head));
                        }
                    }
                }
            }
            Work::BuildNot(ptr) => {
                let p = out.pop().unwrap();
                let res = Arc::new(CanonicalTerm::Not(p));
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
            Work::BuildOr(ptr) => {
                let r = out.pop().unwrap();
                let l = out.pop().unwrap();
                let res = Arc::new(CanonicalTerm::Or(l, r));
                memo.insert(ptr, Arc::clone(&res));
                out.push(res);
            }
            Work::BuildImp(ptr) => {
                let r = out.pop().unwrap();
                let l = out.pop().unwrap();
                let res = Arc::new(CanonicalTerm::Imp(l, r));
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
            Work::BuildLam(ptr, ty) => {
                let b = out.pop().unwrap();
                let res = Arc::new(CanonicalTerm::Lam(ty, b));
                memo.insert(ptr, Arc::clone(&res));
                out.push(res);
            }
            Work::BuildForall(ptr, ty) => {
                let b = out.pop().unwrap();
                let res = Arc::new(CanonicalTerm::Forall(ty, b));
                memo.insert(ptr, Arc::clone(&res));
                out.push(res);
            }
            Work::BuildExists(ptr, ty) => {
                let b = out.pop().unwrap();
                let res = Arc::new(CanonicalTerm::Exists(ty, b));
                memo.insert(ptr, Arc::clone(&res));
                out.push(res);
            }
            Work::BuildSpine {
                ptr,
                is_target,
                arg_count,
            } => {
                let start = out.len() - arg_count;
                let args = out.split_off(start);
                let res = if is_target {
                    let mut expanded = def.clone();
                    let mut idx = 0usize;
                    while idx < args.len() {
                        if let CanonicalTerm::Lam(_, body) = &expanded {
                            expanded = felix_core::instantiate_canonical(args[idx].as_ref(), body);
                            idx += 1;
                        } else {
                            break;
                        }
                    }
                    let mut acc = Arc::new(expanded);
                    for leftover in &args[idx..] {
                        acc = Arc::new(CanonicalTerm::App(acc, Arc::clone(leftover)));
                    }
                    acc
                } else {
                    let mut acc = out.pop().unwrap();
                    for arg in args {
                        acc = Arc::new(CanonicalTerm::App(acc, arg));
                    }
                    acc
                };
                memo.insert(ptr, Arc::clone(&res));
                out.push(res);
            }
        }
    }
    let root = out.pop().unwrap();
    drop(memo);
    Arc::try_unwrap(root).unwrap_or_else(|a| (*a).clone())
}

pub(super) fn materialize_field_spec(
    field: &felix_syntax::abstract_ast::StructField,
    spec: &felix_syntax::Formula,
) -> felix_syntax::Formula {
    let field_expr = felix_syntax::Expr::StructOp(
        field.location.clone(),
        field.symbol.clone(),
        field.owner.clone().map(Box::new),
    );
    match spec {
        felix_syntax::Formula::Chain(felix_syntax::Chain::Base {
            lhs,
            sign,
            relation,
            rhs,
        }) if lhs.is_empty() => felix_syntax::Formula::Chain(felix_syntax::Chain::Base {
            lhs: vec![field_expr],
            sign: *sign,
            relation: relation.clone(),
            rhs: rhs.clone(),
        }),
        felix_syntax::Formula::Chain(felix_syntax::Chain::Cons {
            lhs,
            sign,
            relation,
            rest,
        }) if lhs.is_empty() => felix_syntax::Formula::Chain(felix_syntax::Chain::Cons {
            lhs: vec![field_expr],
            sign: *sign,
            relation: relation.clone(),
            rest: rest.clone(),
        }),
        felix_syntax::Formula::SetMap(loc, symbol, f_expr, dom, cod)
            if matches!(
                f_expr.as_ref(),
                felix_syntax::Expr::Var(felix_syntax::VarSymbol::Named { name, .. }) if name == "_"
            ) =>
        {
            felix_syntax::Formula::SetMap(
                loc.clone(),
                symbol.clone(),
                Box::new(field_expr),
                dom.clone(),
                cod.clone(),
            )
        }
        other => other.clone(),
    }
}

pub(super) fn flatten_conjunction<G>(term: &CanonicalTerm<G>, out: &mut Vec<CanonicalTerm<G>>)
where
    G: Clone,
{
    let mut stack = vec![term];
    let mut seen: std::collections::HashSet<usize> = std::collections::HashSet::new();
    while let Some(cur) = stack.pop() {
        if !seen.insert(cur as *const CanonicalTerm<G> as usize) {
            continue;
        }
        match cur {
            CanonicalTerm::And(l, r) => {
                stack.push(r.as_ref());
                stack.push(l.as_ref());
            }
            other => out.push(other.clone()),
        }
    }
}

pub(super) fn flatten_conjunction_with_paths<'a, G>(
    term: &'a CanonicalTerm<G>,
    path: &mut Vec<bool>,
    out: &mut Vec<(&'a CanonicalTerm<G>, Vec<bool>)>,
) {
    enum Step<'a, G> {
        Visit(&'a CanonicalTerm<G>),
        Push(bool),
        Pop,
    }
    let mut stack = vec![Step::Visit(term)];
    let mut seen: std::collections::HashSet<usize> = std::collections::HashSet::new();
    while let Some(step) = stack.pop() {
        match step {
            Step::Push(bit) => path.push(bit),
            Step::Pop => {
                path.pop();
            }
            Step::Visit(cur) => {
                if !seen.insert(cur as *const CanonicalTerm<G> as usize) {
                    continue;
                }
                match cur {
                    CanonicalTerm::And(l, r) => {
                        stack.push(Step::Pop);
                        stack.push(Step::Visit(r.as_ref()));
                        stack.push(Step::Push(true));
                        stack.push(Step::Pop);
                        stack.push(Step::Visit(l.as_ref()));
                        stack.push(Step::Push(false));
                    }
                    other => out.push((other, path.clone())),
                }
            }
        }
    }
}

/// Collect all `record_exact_shape(sels, subject)` conjuncts from a possibly
/// conjoined hypothesis WITHOUT tearing apart `record_exact_shape`'s own top-level `And`.
/// True iff a mixfix pattern is the canonical two-argument `\apply{_}{_}` command
/// pattern (`Felix.Syntax.Concrete` / `Felix.Checking.Elaboration`).
pub(super) fn is_apply_command_pattern(pat: &felix_syntax::Pattern) -> bool {
    matches!(
        pat.0.as_slice(),
        [
            Some(felix_syntax::Token::Command(c)),
            Some(felix_syntax::Token::InvisibleBraceL),
            None,
            Some(felix_syntax::Token::InvisibleBraceR),
            Some(felix_syntax::Token::InvisibleBraceL),
            None,
            Some(felix_syntax::Token::InvisibleBraceR),
        ] if c == "apply"
    )
}

pub(super) fn split_premise_and_conclusion_globals(
    term: &CanonicalTerm<GlobalId>,
) -> (
    std::collections::BTreeSet<GlobalId>,
    std::collections::BTreeSet<GlobalId>,
) {
    let mut prem_ids = Vec::new();
    let mut cur = term;
    loop {
        match cur {
            CanonicalTerm::Forall(_, body) => cur = body,
            CanonicalTerm::Imp(prem, concl) => {
                collect_global_ids(prem, &mut prem_ids);
                cur = concl;
            }
            _ => break,
        }
    }
    let mut concl_ids = Vec::new();
    collect_global_ids(cur, &mut concl_ids);
    (
        prem_ids.into_iter().collect(),
        concl_ids.into_iter().collect(),
    )
}

pub(super) fn conclusion_global_ids(
    term: &CanonicalTerm<GlobalId>,
) -> std::collections::BTreeSet<GlobalId> {
    let mut cur = term;
    loop {
        match cur {
            CanonicalTerm::Forall(_, body) => cur = body,
            CanonicalTerm::Imp(inner, concl) if **concl == CanonicalTerm::Falsum => {
                cur = inner;
                break;
            }
            CanonicalTerm::Imp(_, concl) => cur = concl,
            CanonicalTerm::Not(inner) => {
                cur = inner;
                break;
            }
            _ => break,
        }
    }
    let mut ids = Vec::new();
    collect_global_ids(cur, &mut ids);
    ids.into_iter().collect()
}

pub(super) fn term_mentions_bound<G>(term: &CanonicalTerm<G>, target: usize) -> bool {
    let mut stack = vec![(term, target)];
    let mut seen: std::collections::HashSet<(usize, usize)> = std::collections::HashSet::new();
    while let Some((cur, tgt)) = stack.pop() {
        let key = (cur as *const CanonicalTerm<G> as usize, tgt);
        if !seen.insert(key) {
            continue;
        }
        match cur {
            CanonicalTerm::Bound(i) => {
                if *i == tgt {
                    return true;
                }
            }
            CanonicalTerm::Global(_)
            | CanonicalTerm::Intrinsic(_)
            | CanonicalTerm::LogicalSelect(_)
            | CanonicalTerm::OpaqueInteger(_)
            | CanonicalTerm::Falsum
            | CanonicalTerm::Truth => {}
            CanonicalTerm::Not(p) => stack.push((p, tgt)),
            CanonicalTerm::Lam(_, p)
            | CanonicalTerm::Forall(_, p)
            | CanonicalTerm::Exists(_, p) => {
                stack.push((p, tgt.saturating_add(1)));
            }
            CanonicalTerm::And(l, r)
            | CanonicalTerm::Or(l, r)
            | CanonicalTerm::Imp(l, r)
            | CanonicalTerm::App(l, r)
            | CanonicalTerm::Eq(_, l, r) => {
                stack.push((r, tgt));
                stack.push((l, tgt));
            }
        }
    }
    false
}

pub(super) fn subst_bound_var<G: Clone>(
    term: &CanonicalTerm<G>,
    target: usize,
    replacement: usize,
) -> CanonicalTerm<G> {
    use std::sync::Arc;
    enum Step<'a, G> {
        Visit(&'a CanonicalTerm<G>, usize),
        BuildNot(usize, usize),
        BuildLam(usize, usize, CoreType),
        BuildForall(usize, usize, CoreType),
        BuildExists(usize, usize, CoreType),
        BuildAnd(usize, usize),
        BuildOr(usize, usize),
        BuildImp(usize, usize),
        BuildApp(usize, usize),
        BuildEq(usize, usize, CoreType),
    }
    let mut stack = vec![Step::Visit(term, 0)];
    let mut out: Vec<Arc<CanonicalTerm<G>>> = Vec::new();
    let mut memo: std::collections::HashMap<(usize, usize), Arc<CanonicalTerm<G>>> =
        std::collections::HashMap::new();
    while let Some(step) = stack.pop() {
        match step {
            Step::Visit(cur, depth) => {
                let ptr = cur as *const CanonicalTerm<G> as usize;
                if let Some(cached) = memo.get(&(ptr, depth)) {
                    out.push(Arc::clone(cached));
                    continue;
                }
                match cur {
                    CanonicalTerm::Bound(i) => {
                        let res = if *i == target.saturating_add(depth) {
                            CanonicalTerm::Bound(replacement.saturating_add(depth))
                        } else {
                            CanonicalTerm::Bound(*i)
                        };
                        let arc = Arc::new(res);
                        memo.insert((ptr, depth), Arc::clone(&arc));
                        out.push(arc);
                    }
                    CanonicalTerm::Global(_)
                    | CanonicalTerm::Intrinsic(_)
                    | CanonicalTerm::LogicalSelect(_)
                    | CanonicalTerm::OpaqueInteger(_)
                    | CanonicalTerm::Falsum
                    | CanonicalTerm::Truth => {
                        let arc = Arc::new(cur.clone());
                        memo.insert((ptr, depth), Arc::clone(&arc));
                        out.push(arc);
                    }
                    CanonicalTerm::Not(p) => {
                        stack.push(Step::BuildNot(ptr, depth));
                        stack.push(Step::Visit(p, depth));
                    }
                    CanonicalTerm::Lam(ty, p) => {
                        stack.push(Step::BuildLam(ptr, depth, ty.clone()));
                        stack.push(Step::Visit(p, depth + 1));
                    }
                    CanonicalTerm::Forall(ty, p) => {
                        stack.push(Step::BuildForall(ptr, depth, ty.clone()));
                        stack.push(Step::Visit(p, depth + 1));
                    }
                    CanonicalTerm::Exists(ty, p) => {
                        stack.push(Step::BuildExists(ptr, depth, ty.clone()));
                        stack.push(Step::Visit(p, depth + 1));
                    }
                    CanonicalTerm::And(l, r) => {
                        stack.push(Step::BuildAnd(ptr, depth));
                        stack.push(Step::Visit(r, depth));
                        stack.push(Step::Visit(l, depth));
                    }
                    CanonicalTerm::Or(l, r) => {
                        stack.push(Step::BuildOr(ptr, depth));
                        stack.push(Step::Visit(r, depth));
                        stack.push(Step::Visit(l, depth));
                    }
                    CanonicalTerm::Imp(l, r) => {
                        stack.push(Step::BuildImp(ptr, depth));
                        stack.push(Step::Visit(r, depth));
                        stack.push(Step::Visit(l, depth));
                    }
                    CanonicalTerm::App(l, r) => {
                        stack.push(Step::BuildApp(ptr, depth));
                        stack.push(Step::Visit(r, depth));
                        stack.push(Step::Visit(l, depth));
                    }
                    CanonicalTerm::Eq(ty, l, r) => {
                        stack.push(Step::BuildEq(ptr, depth, ty.clone()));
                        stack.push(Step::Visit(r, depth));
                        stack.push(Step::Visit(l, depth));
                    }
                }
            }
            Step::BuildNot(ptr, depth) => {
                let p = out.pop().unwrap();
                let arc = Arc::new(CanonicalTerm::Not(p));
                memo.insert((ptr, depth), Arc::clone(&arc));
                out.push(arc);
            }
            Step::BuildLam(ptr, depth, ty) => {
                let p = out.pop().unwrap();
                let arc = Arc::new(CanonicalTerm::Lam(ty, p));
                memo.insert((ptr, depth), Arc::clone(&arc));
                out.push(arc);
            }
            Step::BuildForall(ptr, depth, ty) => {
                let p = out.pop().unwrap();
                let arc = Arc::new(CanonicalTerm::Forall(ty, p));
                memo.insert((ptr, depth), Arc::clone(&arc));
                out.push(arc);
            }
            Step::BuildExists(ptr, depth, ty) => {
                let p = out.pop().unwrap();
                let arc = Arc::new(CanonicalTerm::Exists(ty, p));
                memo.insert((ptr, depth), Arc::clone(&arc));
                out.push(arc);
            }
            Step::BuildAnd(ptr, depth) => {
                let r = out.pop().unwrap();
                let l = out.pop().unwrap();
                let arc = Arc::new(CanonicalTerm::And(l, r));
                memo.insert((ptr, depth), Arc::clone(&arc));
                out.push(arc);
            }
            Step::BuildOr(ptr, depth) => {
                let r = out.pop().unwrap();
                let l = out.pop().unwrap();
                let arc = Arc::new(CanonicalTerm::Or(l, r));
                memo.insert((ptr, depth), Arc::clone(&arc));
                out.push(arc);
            }
            Step::BuildImp(ptr, depth) => {
                let r = out.pop().unwrap();
                let l = out.pop().unwrap();
                let arc = Arc::new(CanonicalTerm::Imp(l, r));
                memo.insert((ptr, depth), Arc::clone(&arc));
                out.push(arc);
            }
            Step::BuildApp(ptr, depth) => {
                let r = out.pop().unwrap();
                let l = out.pop().unwrap();
                let arc = Arc::new(CanonicalTerm::App(l, r));
                memo.insert((ptr, depth), Arc::clone(&arc));
                out.push(arc);
            }
            Step::BuildEq(ptr, depth, ty) => {
                let r = out.pop().unwrap();
                let l = out.pop().unwrap();
                let arc = Arc::new(CanonicalTerm::Eq(ty, l, r));
                memo.insert((ptr, depth), Arc::clone(&arc));
                out.push(arc);
            }
        }
    }
    let root = out.pop().unwrap();
    (*root).clone()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum CalcRelHead {
    Global(GlobalId),
    Member,
    OrderedPairMember,
    Eq,
}

/// Collect all free de Bruijn indices `< binder_count` occurring in `term` (iterative, DAG-memoized).
pub(super) fn collect_free_indices_under(
    root: &CanonicalTerm<GlobalId>,
    binder_count: usize,
    out: &mut std::collections::BTreeSet<usize>,
) {
    let mut stack = vec![(root, 0usize)];
    let mut seen = std::collections::HashSet::new();
    while let Some((cur, depth)) = stack.pop() {
        if !seen.insert((cur as *const CanonicalTerm<GlobalId> as usize, depth)) {
            continue;
        }
        match cur {
            CanonicalTerm::Bound(i) => {
                if let Some(rel) = i.checked_sub(depth) {
                    if rel < binder_count {
                        out.insert(rel);
                    }
                }
            }
            CanonicalTerm::Not(a) => stack.push((a.as_ref(), depth)),
            CanonicalTerm::Lam(_, b)
            | CanonicalTerm::Forall(_, b)
            | CanonicalTerm::Exists(_, b) => stack.push((b.as_ref(), depth + 1)),
            CanonicalTerm::And(l, r)
            | CanonicalTerm::Or(l, r)
            | CanonicalTerm::Imp(l, r)
            | CanonicalTerm::Eq(_, l, r)
            | CanonicalTerm::App(l, r) => {
                stack.push((r.as_ref(), depth));
                stack.push((l.as_ref(), depth));
            }
            CanonicalTerm::Global(_)
            | CanonicalTerm::Intrinsic(_)
            | CanonicalTerm::LogicalSelect(_)
            | CanonicalTerm::OpaqueInteger(_)
            | CanonicalTerm::Falsum
            | CanonicalTerm::Truth => {}
        }
    }
}

pub(super) type CalcPropRelParts<'a> = (
    (bool, CalcRelHead),
    Vec<&'a CanonicalTerm<GlobalId>>,
    &'a CanonicalTerm<GlobalId>,
    &'a CanonicalTerm<GlobalId>,
);

/// Extract `(rel_head, param_args, left_endpoint, right_endpoint)` from a binary calculation link.
pub(super) fn calc_prop_rel_parts(term: &CanonicalTerm<GlobalId>) -> Option<CalcPropRelParts<'_>> {
    let (neg, inner) = match term {
        CanonicalTerm::Not(a) => (true, a.as_ref()),
        other => (false, other),
    };
    if let CanonicalTerm::Eq(CoreType::Set, l, r) = inner {
        return Some(((neg, CalcRelHead::Eq), Vec::new(), l.as_ref(), r.as_ref()));
    }
    let (head, args) = inner.application_spine();
    match head {
        CanonicalTerm::Global(gid) if args.len() >= 2 => {
            let params = args[..args.len() - 2].to_vec();
            Some((
                (neg, CalcRelHead::Global(*gid)),
                params,
                args[args.len() - 2],
                args[args.len() - 1],
            ))
        }
        CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member) if args.len() == 2 => {
            let (ph, pargs) = args[0].application_spine();
            if *ph == CanonicalTerm::Intrinsic(CoreIntrinsicTag::OrderedPair) && pargs.len() == 2 {
                Some((
                    (neg, CalcRelHead::OrderedPairMember),
                    vec![args[1]],
                    pargs[0],
                    pargs[1],
                ))
            } else {
                Some(((neg, CalcRelHead::Member), Vec::new(), args[0], args[1]))
            }
        }
        _ => None,
    }
}

/// Validate the raw surface AST of a `\begin{composition}` claim against Haskell
/// `Proof.hs:2869-2886` (`extractRawCompositionSchema`, `R15-G6-P2-4`):
/// - final assumption must be `Suppose` of a single two-link chain `x R1 y R2 z`
/// - conclusion must be a single relation link `x R3 z`
/// - all three endpoints `x, y, z` must be distinct bare named variables.
pub(super) fn validate_raw_composition_schema(
    assumptions: &[felix_syntax::Asm],
    conclusion: &felix_syntax::Stmt,
) -> Result<(String, String, String), &'static str> {
    let bare_named = |exprs: &[felix_syntax::Expr]| -> Result<String, &'static str> {
        match exprs {
            [felix_syntax::Expr::Var(vs @ felix_syntax::VarSymbol::Named { .. })] => {
                Ok(vs.name_key())
            }
            _ => Err("composition endpoints must be bare named variables"),
        }
    };
    let (x, y, z) = match assumptions.last() {
        Some(felix_syntax::Asm::Suppose(felix_syntax::Stmt::Formula(
            felix_syntax::Formula::Chain(felix_syntax::Chain::Cons {
                lhs: first, rest, ..
            }),
        ))) => match rest.as_ref() {
            felix_syntax::Chain::Base {
                lhs: middle,
                rhs: final_e,
                ..
            } => (
                bare_named(first)?,
                bare_named(middle)?,
                bare_named(final_e)?,
            ),
            felix_syntax::Chain::Cons { .. } => {
                return Err("the final assumption of a composition must be one two-link chain");
            }
        },
        _ => return Err("the final assumption of a composition must be one two-link chain"),
    };
    let (first, final_v) =
        match conclusion {
            felix_syntax::Stmt::Formula(felix_syntax::Formula::Chain(
                felix_syntax::Chain::Base { lhs, rhs, .. },
            )) => (bare_named(lhs)?, bare_named(rhs)?),
            _ => return Err("a composition conclusion must be one relation link"),
        };
    if first != x || final_v != z {
        return Err("the conclusion must reuse the first and third premise variables");
    }
    if x == y || y == z || x == z {
        return Err("the three composition variables must be distinct");
    }
    Ok((x, y, z))
}

/// Abstract a binary relation body over `(left_db, right_db)` into an explicit relator
/// `λx:Set. λy:Set. body[left_db ↦ Bound(1), right_db ↦ Bound(0), other_outer ↦ +2]`
/// (`Calculation.hs:123-131`, `R15-G6-P1-5`).
pub(super) fn abstract_binary_relator(
    root: &CanonicalTerm<GlobalId>,
    left_db: usize,
    right_db: usize,
) -> CanonicalTerm<GlobalId> {
    fn go(
        t: &CanonicalTerm<GlobalId>,
        left_db: usize,
        right_db: usize,
        depth: usize,
    ) -> CanonicalTerm<GlobalId> {
        match t {
            CanonicalTerm::Bound(ix) => {
                if *ix < depth {
                    CanonicalTerm::Bound(*ix)
                } else {
                    let outer = *ix - depth;
                    if outer == left_db {
                        CanonicalTerm::Bound(depth + 1)
                    } else if outer == right_db {
                        CanonicalTerm::Bound(depth)
                    } else {
                        CanonicalTerm::Bound(*ix + 2)
                    }
                }
            }
            CanonicalTerm::Not(a) => CanonicalTerm::not(go(a, left_db, right_db, depth)),
            CanonicalTerm::And(l, r) => CanonicalTerm::and(
                go(l, left_db, right_db, depth),
                go(r, left_db, right_db, depth),
            ),
            CanonicalTerm::Or(l, r) => CanonicalTerm::or(
                go(l, left_db, right_db, depth),
                go(r, left_db, right_db, depth),
            ),
            CanonicalTerm::Imp(l, r) => CanonicalTerm::imp(
                go(l, left_db, right_db, depth),
                go(r, left_db, right_db, depth),
            ),
            CanonicalTerm::Eq(ty, l, r) => CanonicalTerm::eq_term(
                ty.clone(),
                go(l, left_db, right_db, depth),
                go(r, left_db, right_db, depth),
            ),
            CanonicalTerm::App(l, r) => CanonicalTerm::app(
                go(l, left_db, right_db, depth),
                go(r, left_db, right_db, depth),
            ),
            CanonicalTerm::Lam(ty, b) => {
                CanonicalTerm::lam(ty.clone(), go(b, left_db, right_db, depth + 1))
            }
            CanonicalTerm::Forall(ty, b) => {
                CanonicalTerm::forall(ty.clone(), go(b, left_db, right_db, depth + 1))
            }
            CanonicalTerm::Exists(ty, b) => {
                CanonicalTerm::exists(ty.clone(), go(b, left_db, right_db, depth + 1))
            }
            other => other.clone(),
        }
    }
    CanonicalTerm::lam(
        CoreType::Set,
        CanonicalTerm::lam(CoreType::Set, go(root, left_db, right_db, 0)),
    )
}

/// Instantiate a typed binary relator under its two binders. Composition
/// laws require sets, while equality transport is polymorphic.
pub(super) fn apply_binary_relator(
    relator: &CanonicalTerm<GlobalId>,
    left: &CanonicalTerm<GlobalId>,
    right: &CanonicalTerm<GlobalId>,
) -> Option<CanonicalTerm<GlobalId>> {
    let CanonicalTerm::Lam(_, inner) = relator else {
        return None;
    };
    let CanonicalTerm::Lam(_, body) = inner.as_ref() else {
        return None;
    };
    let r_shifted = felix_core::shift_canonical(1, 0, right);
    let step1 = felix_core::instantiate_canonical_at(0, &r_shifted, body.as_ref());
    Some(felix_core::instantiate_canonical_at(0, left, &step1))
}

fn relator_is_positive_equality(relator: &CanonicalTerm<GlobalId>) -> bool {
    let CanonicalTerm::Lam(CoreType::Set, inner) = relator else {
        return false;
    };
    let CanonicalTerm::Lam(CoreType::Set, body) = inner.as_ref() else {
        return false;
    };
    matches!(
        body.as_ref(),
        CanonicalTerm::Eq(CoreType::Set, l, r)
            if (**l == CanonicalTerm::Bound(1) && **r == CanonicalTerm::Bound(0))
                || (**l == CanonicalTerm::Bound(0) && **r == CanonicalTerm::Bound(1))
    )
}

/// Reject any outer composition parameter applied in function head position (`Calculation.hs:178-181`).
fn relator_applies_outer_parameter(root: &CanonicalTerm<GlobalId>) -> bool {
    let mut stack = vec![(root, 0usize)];
    while let Some((cur, depth)) = stack.pop() {
        match cur {
            CanonicalTerm::App(fun, arg) => {
                if let CanonicalTerm::Bound(ix) = fun.as_ref() {
                    if *ix >= depth {
                        return true;
                    }
                }
                stack.push((arg.as_ref(), depth));
                stack.push((fun.as_ref(), depth));
            }
            CanonicalTerm::Not(a) => stack.push((a.as_ref(), depth)),
            CanonicalTerm::Lam(_, b)
            | CanonicalTerm::Forall(_, b)
            | CanonicalTerm::Exists(_, b) => stack.push((b.as_ref(), depth + 1)),
            CanonicalTerm::And(l, r)
            | CanonicalTerm::Or(l, r)
            | CanonicalTerm::Imp(l, r)
            | CanonicalTerm::Eq(_, l, r) => {
                stack.push((r.as_ref(), depth));
                stack.push((l.as_ref(), depth));
            }
            _ => {}
        }
    }
    false
}

fn subst_outer_relator_params(
    root: &CanonicalTerm<GlobalId>,
    bindings: &[Option<CanonicalTerm<GlobalId>>],
    depth: usize,
) -> Option<CanonicalTerm<GlobalId>> {
    match root {
        CanonicalTerm::Bound(ix) => {
            if *ix < depth {
                Some(CanonicalTerm::Bound(*ix))
            } else {
                let db = *ix - depth;
                let bound_val = bindings.get(db)?.as_ref()?;
                Some(if depth == 0 {
                    bound_val.clone()
                } else {
                    felix_core::shift_canonical(depth, 0, bound_val)
                })
            }
        }
        CanonicalTerm::Not(a) => Some(CanonicalTerm::not(subst_outer_relator_params(
            a, bindings, depth,
        )?)),
        CanonicalTerm::And(l, r) => Some(CanonicalTerm::and(
            subst_outer_relator_params(l, bindings, depth)?,
            subst_outer_relator_params(r, bindings, depth)?,
        )),
        CanonicalTerm::Or(l, r) => Some(CanonicalTerm::or(
            subst_outer_relator_params(l, bindings, depth)?,
            subst_outer_relator_params(r, bindings, depth)?,
        )),
        CanonicalTerm::Imp(l, r) => Some(CanonicalTerm::imp(
            subst_outer_relator_params(l, bindings, depth)?,
            subst_outer_relator_params(r, bindings, depth)?,
        )),
        CanonicalTerm::Eq(ty, l, r) => Some(CanonicalTerm::eq_term(
            ty.clone(),
            subst_outer_relator_params(l, bindings, depth)?,
            subst_outer_relator_params(r, bindings, depth)?,
        )),
        CanonicalTerm::App(l, r) => Some(CanonicalTerm::app(
            subst_outer_relator_params(l, bindings, depth)?,
            subst_outer_relator_params(r, bindings, depth)?,
        )),
        CanonicalTerm::Lam(ty, b) => Some(CanonicalTerm::lam(
            ty.clone(),
            subst_outer_relator_params(b, bindings, depth + 1)?,
        )),
        CanonicalTerm::Forall(ty, b) => Some(CanonicalTerm::forall(
            ty.clone(),
            subst_outer_relator_params(b, bindings, depth + 1)?,
        )),
        CanonicalTerm::Exists(ty, b) => Some(CanonicalTerm::exists(
            ty.clone(),
            subst_outer_relator_params(b, bindings, depth + 1)?,
        )),
        other => Some(other.clone()),
    }
}

#[derive(Clone, Debug)]
pub(super) struct CompiledCompositionLaw {
    pub(super) binder_count: usize,
    pub(super) endpoints: (usize, usize, usize),
    pub(super) left_pat: CanonicalTerm<GlobalId>,
    pub(super) right_pat: CanonicalTerm<GlobalId>,
    pub(super) result_pat: CanonicalTerm<GlobalId>,
}

/// Strictly validate and compile a `ClaimKind::Composition` theorem matching Haskell
/// `Calculation.hs:118-189, 338-459` (`R13-G6-B35`, `R14-G6-P2-6`, `R15-G6-P1-5`, `R15-G6-P2-4`):
/// represents left, right, and result relations as explicit binary relators
/// `λx:Set. λy:Set. body`, handling `(x, y) ∈ S`, reversed abbreviations (`supseteq`),
/// and compound abbreviations (`strictsub`), while rejecting positive equality inputs,
/// endpoint capture, applied HO parameters, and unused quantified parameters.
pub(super) fn compile_composition_law(
    term: &CanonicalTerm<GlobalId>,
) -> Option<CompiledCompositionLaw> {
    let mut cur = term;
    let mut binder_types: Vec<CoreType> = Vec::new();
    let mut imps: Vec<&CanonicalTerm<GlobalId>> = Vec::new();
    while let CanonicalTerm::Forall(ty, body) = cur {
        binder_types.push(ty.clone());
        cur = body.as_ref();
    }
    let binders = binder_types.len();
    while let CanonicalTerm::Imp(prem, body) = cur {
        imps.push(prem.as_ref());
        cur = body.as_ref();
    }
    let last_prem = *imps.last()?;
    let CanonicalTerm::And(p1, p2) = last_prem else {
        return None;
    };
    let mut f1 = std::collections::BTreeSet::new();
    let mut f2 = std::collections::BTreeSet::new();
    let mut f3 = std::collections::BTreeSet::new();
    collect_free_indices_under(p1.as_ref(), binders, &mut f1);
    collect_free_indices_under(p2.as_ref(), binders, &mut f2);
    collect_free_indices_under(cur, binders, &mut f3);
    let is_set = |ix: usize| ix < binders && binder_types[binders - 1 - ix] == CoreType::Set;

    // 1. Structural endpoint recovery (works for reversed/compound abbreviations such as
    //    `supseteq` (`y ⊆ x`) and `strictsub` (`x ⊆ y ∧ x ≠ y`) as well as `(x, y) ∈ R`!).
    let cand_a: Vec<usize> = f1
        .iter()
        .copied()
        .filter(|i| f3.contains(i) && !f2.contains(i) && is_set(*i))
        .collect();
    let cand_b: Vec<usize> = f1
        .iter()
        .copied()
        .filter(|i| f2.contains(i) && !f3.contains(i) && is_set(*i))
        .collect();
    let cand_c: Vec<usize> = f2
        .iter()
        .copied()
        .filter(|i| f3.contains(i) && !f1.contains(i) && is_set(*i))
        .collect();
    let (ia, ib, ic) = if cand_a.len() == 1 && cand_b.len() == 1 && cand_c.len() == 1 {
        (cand_a[0], cand_b[0], cand_c[0])
    } else if let (
        Some((_, params1, a1, b1)),
        Some((_, params2, b2, c2)),
        Some((_, params3, a3, c3)),
    ) = (
        calc_prop_rel_parts(p1.as_ref()),
        calc_prop_rel_parts(p2.as_ref()),
        calc_prop_rel_parts(cur),
    ) {
        // Parameterized link fallback (`x ≤_A y ∧ y ≤_B z → x ≤_{f(A,B)} z`, plus reversed `⊇_A`).
        let direct = match (a1, b1, b2, c2, a3, c3) {
            (
                CanonicalTerm::Bound(ia),
                CanonicalTerm::Bound(ib),
                CanonicalTerm::Bound(ib2),
                CanonicalTerm::Bound(ic),
                CanonicalTerm::Bound(ia3),
                CanonicalTerm::Bound(ic3),
            ) if ib == ib2 && ia == ia3 && ic == ic3 => Some((*ia, *ib, *ic)),
            (
                CanonicalTerm::Bound(ib),
                CanonicalTerm::Bound(ia),
                CanonicalTerm::Bound(ic),
                CanonicalTerm::Bound(ib2),
                CanonicalTerm::Bound(ic3),
                CanonicalTerm::Bound(ia3),
            ) if ib == ib2 && ia == ia3 && ic == ic3 => Some((*ia, *ib, *ic)),
            _ => None,
        }?;
        let mut param_vars = std::collections::BTreeSet::new();
        for pt in params1.into_iter().chain(params2).chain(params3) {
            collect_free_indices_under(pt, binders, &mut param_vars);
        }
        if param_vars.contains(&direct.0)
            || param_vars.contains(&direct.1)
            || param_vars.contains(&direct.2)
        {
            return None;
        }
        direct
    } else {
        return None;
    };
    if !is_set(ia) || !is_set(ib) || !is_set(ic) || ia == ib || ib == ic || ia == ic {
        return None;
    }
    // Reject cross-link endpoint capture (`Calculation.hs:174, 404-415`).
    if f1.contains(&ic) || f2.contains(&ia) || f3.contains(&ib) {
        return None;
    }
    let left_rel = abstract_binary_relator(p1.as_ref(), ia, ib);
    let right_rel = abstract_binary_relator(p2.as_ref(), ib, ic);
    let result_rel = abstract_binary_relator(cur, ia, ic);
    if relator_is_positive_equality(&left_rel) || relator_is_positive_equality(&right_rel) {
        return None;
    }
    if relator_applies_outer_parameter(&left_rel) || relator_applies_outer_parameter(&right_rel) {
        return None;
    }
    // Every non-endpoint parameter must occur in at least one input relator (`Calculation.hs:165-166`).
    for v in 0..binders {
        if v != ia && v != ib && v != ic && !f1.contains(&v) && !f2.contains(&v) {
            return None;
        }
    }
    Some(CompiledCompositionLaw {
        binder_count: binders,
        endpoints: (ia, ib, ic),
        left_pat: left_rel,
        right_pat: right_rel,
        result_pat: result_rel,
    })
}

/// First-order unification overlap check between two compiled composition laws
/// (`Calculation.hs:191-273, 455`, `R14-G6-P2-6`, `R15-G6-P1-5`): unifies explicit
/// binary relators `λx, y. ...` so `(u, v) ∈ S` vs `x ∈ y`, reversed abbreviations,
/// and disjoint rigid parameter patterns are handled with exact structural precision.
pub(super) fn composition_laws_overlap(
    a: &CompiledCompositionLaw,
    b: &CompiledCompositionLaw,
) -> bool {
    let na = a.binder_count;
    let total = na + b.binder_count;
    // Tag `a`'s free indices `0..na` as meta `0..na`, and `b`'s free indices `0..nb` as `na..total`.
    #[derive(Clone, Debug, Eq, PartialEq)]
    enum UTerm {
        Meta(usize),
        Rigid(CanonicalTerm<GlobalId>, usize, usize), // (term, base_offset, local_depth)
    }
    fn norm(t: UTerm, na: usize, subst: &[Option<UTerm>]) -> UTerm {
        let mut cur = t;
        let mut hops = 0usize;
        while hops <= subst.len() {
            match cur {
                UTerm::Meta(m) => {
                    if let Some(ref s) = subst[m] {
                        cur = s.clone();
                        hops += 1;
                    } else {
                        return UTerm::Meta(m);
                    }
                }
                UTerm::Rigid(ref term, base, depth) => {
                    if let CanonicalTerm::Bound(i) = term {
                        if let Some(rel) = i.checked_sub(depth) {
                            let limit = if base == 0 { na } else { subst.len() - na };
                            if rel < limit {
                                cur = UTerm::Meta(base + rel);
                                hops += 1;
                                continue;
                            }
                        }
                    }
                    return cur;
                }
            }
        }
        cur
    }
    fn occurs(target: usize, root: &UTerm, na: usize, subst: &[Option<UTerm>]) -> Option<bool> {
        let mut stk = vec![root.clone()];
        let mut steps = 0usize;
        while let Some(item) = stk.pop() {
            if steps >= 4_096 {
                return None; // fail-closed: caller reports potential overlap
            }
            steps += 1;
            match norm(item, na, subst) {
                UTerm::Meta(m) => {
                    if m == target {
                        return Some(true);
                    }
                }
                UTerm::Rigid(ref t, base, depth) => match t {
                    CanonicalTerm::Not(x) => {
                        stk.push(UTerm::Rigid(x.as_ref().clone(), base, depth))
                    }
                    CanonicalTerm::Lam(_, x)
                    | CanonicalTerm::Forall(_, x)
                    | CanonicalTerm::Exists(_, x) => {
                        stk.push(UTerm::Rigid(x.as_ref().clone(), base, depth + 1));
                    }
                    CanonicalTerm::And(l, r)
                    | CanonicalTerm::Or(l, r)
                    | CanonicalTerm::Imp(l, r)
                    | CanonicalTerm::Eq(_, l, r)
                    | CanonicalTerm::App(l, r) => {
                        stk.push(UTerm::Rigid(r.as_ref().clone(), base, depth));
                        stk.push(UTerm::Rigid(l.as_ref().clone(), base, depth));
                    }
                    _ => {}
                },
            }
        }
        Some(false)
    }
    let mut subst: Vec<Option<UTerm>> = vec![None; total];
    let mut work = vec![
        (
            UTerm::Rigid(a.right_pat.clone(), 0, 0),
            UTerm::Rigid(b.right_pat.clone(), na, 0),
        ),
        (
            UTerm::Rigid(a.left_pat.clone(), 0, 0),
            UTerm::Rigid(b.left_pat.clone(), na, 0),
        ),
    ];
    let mut steps = 0usize;
    while let Some((raw_l, raw_r)) = work.pop() {
        if steps >= 16_384 {
            return true; // conservative: treat budget overflow as potential overlap
        }
        steps += 1;
        let l = norm(raw_l, na, &subst);
        let r = norm(raw_r, na, &subst);
        if l == r {
            continue;
        }
        match (l, r) {
            (UTerm::Meta(m), other) | (other, UTerm::Meta(m)) => {
                // Local bound variable escaping a lambda/quantifier cannot instantiate an outer meta.
                if let UTerm::Rigid(ref t, _, depth) = other {
                    if depth > 0 {
                        let mut local_free = std::collections::BTreeSet::new();
                        collect_free_indices_under(t, depth, &mut local_free);
                        if !local_free.is_empty() {
                            return false;
                        }
                    }
                }
                match occurs(m, &other, na, &subst) {
                    Some(true) => return false,
                    None => return true,
                    Some(false) => {}
                }
                subst[m] = Some(other);
            }
            (UTerm::Rigid(lt, lb, ld), UTerm::Rigid(rt, rb, rd)) => match (&lt, &rt) {
                (CanonicalTerm::Bound(li), CanonicalTerm::Bound(ri)) => {
                    if *li < ld && *ri < rd && li == ri {
                        continue;
                    }
                    return false;
                }
                (CanonicalTerm::Global(lg), CanonicalTerm::Global(rg)) if lg == rg => {}
                (CanonicalTerm::Intrinsic(li), CanonicalTerm::Intrinsic(ri)) if li == ri => {}
                (CanonicalTerm::LogicalSelect(lt), CanonicalTerm::LogicalSelect(rt))
                    if lt == rt => {}
                (CanonicalTerm::OpaqueInteger(li), CanonicalTerm::OpaqueInteger(ri))
                    if li == ri => {}
                (CanonicalTerm::Truth, CanonicalTerm::Truth)
                | (CanonicalTerm::Falsum, CanonicalTerm::Falsum) => {}
                (CanonicalTerm::Not(la), CanonicalTerm::Not(ra)) => {
                    work.push((
                        UTerm::Rigid(la.as_ref().clone(), lb, ld),
                        UTerm::Rigid(ra.as_ref().clone(), rb, rd),
                    ));
                }
                (CanonicalTerm::And(l1, l2), CanonicalTerm::And(r1, r2))
                | (CanonicalTerm::Or(l1, l2), CanonicalTerm::Or(r1, r2))
                | (CanonicalTerm::Imp(l1, l2), CanonicalTerm::Imp(r1, r2))
                | (CanonicalTerm::App(l1, l2), CanonicalTerm::App(r1, r2)) => {
                    work.push((
                        UTerm::Rigid(l2.as_ref().clone(), lb, ld),
                        UTerm::Rigid(r2.as_ref().clone(), rb, rd),
                    ));
                    work.push((
                        UTerm::Rigid(l1.as_ref().clone(), lb, ld),
                        UTerm::Rigid(r1.as_ref().clone(), rb, rd),
                    ));
                }
                (CanonicalTerm::Eq(lty, l1, l2), CanonicalTerm::Eq(rty, r1, r2)) if lty == rty => {
                    work.push((
                        UTerm::Rigid(l2.as_ref().clone(), lb, ld),
                        UTerm::Rigid(r2.as_ref().clone(), rb, rd),
                    ));
                    work.push((
                        UTerm::Rigid(l1.as_ref().clone(), lb, ld),
                        UTerm::Rigid(r1.as_ref().clone(), rb, rd),
                    ));
                }
                (CanonicalTerm::Lam(lty, l1), CanonicalTerm::Lam(rty, r1))
                | (CanonicalTerm::Forall(lty, l1), CanonicalTerm::Forall(rty, r1))
                | (CanonicalTerm::Exists(lty, l1), CanonicalTerm::Exists(rty, r1))
                    if lty == rty =>
                {
                    work.push((
                        UTerm::Rigid(l1.as_ref().clone(), lb, ld + 1),
                        UTerm::Rigid(r1.as_ref().clone(), rb, rd + 1),
                    ));
                }
                _ => return false,
            },
        }
    }
    true
}

/// First-order match a compiled composition law's explicit binary relators
/// `(left_pat, right_pat)` against concrete link relators `(left_rel, right_rel)` and
/// endpoints `(a, b, c)`, returning `(outer_to_inner_args, instantiated_result_relator)`.
pub(super) fn instantiate_composition_law_relators(
    law: &CompiledCompositionLaw,
    left_rel: &CanonicalTerm<GlobalId>,
    right_rel: &CanonicalTerm<GlobalId>,
    a: &CanonicalTerm<GlobalId>,
    b: &CanonicalTerm<GlobalId>,
    c: &CanonicalTerm<GlobalId>,
) -> Option<(Vec<CanonicalTerm<GlobalId>>, CanonicalTerm<GlobalId>)> {
    let n = law.binder_count;
    // `bindings[db]` stores the term for de Bruijn index `db` (`0..n`).
    let mut bindings: Vec<Option<CanonicalTerm<GlobalId>>> = vec![None; n];
    let (ia, ib, ic) = law.endpoints;
    bindings[ia] = Some(a.clone());
    bindings[ib] = Some(b.clone());
    bindings[ic] = Some(c.clone());
    let mut work: Vec<(&CanonicalTerm<GlobalId>, &CanonicalTerm<GlobalId>, usize)> =
        vec![(&law.right_pat, right_rel, 0), (&law.left_pat, left_rel, 0)];
    let mut steps = 0usize;
    while let Some((pat, tgt, depth)) = work.pop() {
        if steps >= 16_384 {
            return None;
        }
        steps += 1;
        match pat {
            CanonicalTerm::Bound(i) => {
                if *i < depth {
                    if *tgt != CanonicalTerm::Bound(*i) {
                        return None;
                    }
                } else {
                    let db = i - depth;
                    if db >= n {
                        return None;
                    }
                    let unshifted = if depth == 0 {
                        tgt.clone()
                    } else {
                        crate::obvious::template::unshift_if_closed_under(depth, tgt)?
                    };
                    if let Some(ref existing) = bindings[db] {
                        if *existing != unshifted {
                            return None;
                        }
                    } else {
                        bindings[db] = Some(unshifted);
                    }
                }
            }
            CanonicalTerm::Global(pg) => {
                if *tgt != CanonicalTerm::Global(*pg) {
                    return None;
                }
            }
            CanonicalTerm::Intrinsic(pi) => {
                if *tgt != CanonicalTerm::Intrinsic(*pi) {
                    return None;
                }
            }
            CanonicalTerm::LogicalSelect(pt) => {
                if *tgt != CanonicalTerm::LogicalSelect(pt.clone()) {
                    return None;
                }
            }
            CanonicalTerm::OpaqueInteger(pv) => {
                if *tgt != CanonicalTerm::OpaqueInteger(pv.clone()) {
                    return None;
                }
            }
            CanonicalTerm::Truth => {
                if *tgt != CanonicalTerm::Truth {
                    return None;
                }
            }
            CanonicalTerm::Falsum => {
                if *tgt != CanonicalTerm::Falsum {
                    return None;
                }
            }
            CanonicalTerm::Not(pa) => {
                let CanonicalTerm::Not(ta) = tgt else {
                    return None;
                };
                work.push((pa.as_ref(), ta.as_ref(), depth));
            }
            CanonicalTerm::And(p1, p2) => {
                let CanonicalTerm::And(t1, t2) = tgt else {
                    return None;
                };
                work.push((p2.as_ref(), t2.as_ref(), depth));
                work.push((p1.as_ref(), t1.as_ref(), depth));
            }
            CanonicalTerm::Or(p1, p2) => {
                let CanonicalTerm::Or(t1, t2) = tgt else {
                    return None;
                };
                work.push((p2.as_ref(), t2.as_ref(), depth));
                work.push((p1.as_ref(), t1.as_ref(), depth));
            }
            CanonicalTerm::Imp(p1, p2) => {
                let CanonicalTerm::Imp(t1, t2) = tgt else {
                    return None;
                };
                work.push((p2.as_ref(), t2.as_ref(), depth));
                work.push((p1.as_ref(), t1.as_ref(), depth));
            }
            CanonicalTerm::App(p1, p2) => {
                let CanonicalTerm::App(t1, t2) = tgt else {
                    return None;
                };
                work.push((p2.as_ref(), t2.as_ref(), depth));
                work.push((p1.as_ref(), t1.as_ref(), depth));
            }
            CanonicalTerm::Eq(pty, p1, p2) => {
                let CanonicalTerm::Eq(tty, t1, t2) = tgt else {
                    return None;
                };
                if pty != tty {
                    return None;
                }
                work.push((p2.as_ref(), t2.as_ref(), depth));
                work.push((p1.as_ref(), t1.as_ref(), depth));
            }
            CanonicalTerm::Lam(pty, pb) => {
                let CanonicalTerm::Lam(tty, tb) = tgt else {
                    return None;
                };
                if pty != tty {
                    return None;
                }
                work.push((pb.as_ref(), tb.as_ref(), depth + 1));
            }
            CanonicalTerm::Forall(pty, pb) => {
                let CanonicalTerm::Forall(tty, tb) = tgt else {
                    return None;
                };
                if pty != tty {
                    return None;
                }
                work.push((pb.as_ref(), tb.as_ref(), depth + 1));
            }
            CanonicalTerm::Exists(pty, pb) => {
                let CanonicalTerm::Exists(tty, tb) = tgt else {
                    return None;
                };
                if pty != tty {
                    return None;
                }
                work.push((pb.as_ref(), tb.as_ref(), depth + 1));
            }
        }
    }
    let result_rel = subst_outer_relator_params(&law.result_pat, &bindings, 0)?;
    let mut outer_first = Vec::with_capacity(n);
    for db in (0..n).rev() {
        outer_first.push(bindings[db].take()?);
    }
    Some((outer_first, result_rel))
}

// (Dead dummy `prove_goal_using_canonical_definition` removed per Haskell `Proof.hs:420, 671`,
// `R13-G6-B38`.)

pub(super) fn collect_global_ids(term: &CanonicalTerm<GlobalId>, out: &mut Vec<GlobalId>) {
    let mut stack = vec![term];
    let mut seen_nodes: std::collections::HashSet<usize> = std::collections::HashSet::new();
    let mut seen_gids: std::collections::HashSet<GlobalId> = std::collections::HashSet::new();
    while let Some(cur) = stack.pop() {
        let ptr = cur as *const CanonicalTerm<GlobalId> as usize;
        if !seen_nodes.insert(ptr) {
            continue;
        }
        match cur {
            CanonicalTerm::Global(gid) => {
                if seen_gids.insert(*gid) {
                    out.push(*gid);
                }
            }
            CanonicalTerm::Bound(_)
            | CanonicalTerm::Intrinsic(_)
            | CanonicalTerm::LogicalSelect(_)
            | CanonicalTerm::OpaqueInteger(_)
            | CanonicalTerm::Falsum
            | CanonicalTerm::Truth => {}
            CanonicalTerm::Not(p)
            | CanonicalTerm::Lam(_, p)
            | CanonicalTerm::Forall(_, p)
            | CanonicalTerm::Exists(_, p) => stack.push(p),
            CanonicalTerm::And(l, r)
            | CanonicalTerm::Or(l, r)
            | CanonicalTerm::Imp(l, r)
            | CanonicalTerm::App(l, r)
            | CanonicalTerm::Eq(_, l, r) => {
                stack.push(r);
                stack.push(l);
            }
        }
    }
}

pub(super) fn collect_logical_select_types<G>(
    term: &CanonicalTerm<G>,
    out: &mut std::collections::BTreeSet<CoreType>,
) {
    let mut stack = vec![term];
    let mut seen: std::collections::HashSet<usize> = std::collections::HashSet::new();
    while let Some(cur) = stack.pop() {
        let ptr = cur as *const CanonicalTerm<G> as usize;
        if !seen.insert(ptr) {
            continue;
        }
        match cur {
            CanonicalTerm::LogicalSelect(ty) => {
                out.insert(ty.clone());
            }
            CanonicalTerm::Bound(_)
            | CanonicalTerm::Global(_)
            | CanonicalTerm::Intrinsic(_)
            | CanonicalTerm::OpaqueInteger(_)
            | CanonicalTerm::Falsum
            | CanonicalTerm::Truth => {}
            CanonicalTerm::Not(p)
            | CanonicalTerm::Lam(_, p)
            | CanonicalTerm::Forall(_, p)
            | CanonicalTerm::Exists(_, p) => stack.push(p),
            CanonicalTerm::And(l, r)
            | CanonicalTerm::Or(l, r)
            | CanonicalTerm::Imp(l, r)
            | CanonicalTerm::App(l, r)
            | CanonicalTerm::Eq(_, l, r) => {
                stack.push(r);
                stack.push(l);
            }
        }
    }
}

pub(super) fn collect_body_positive_struct_vars(
    stmt: &felix_syntax::Stmt,
    out: &mut Vec<(String, String)>,
) {
    match stmt {
        felix_syntax::Stmt::Struct(subj, snp) => {
            if let felix_syntax::Term::Expr(felix_syntax::Expr::Var(vs)) = subj.as_ref() {
                let k = vs.name_key();
                if !out.iter().any(|(n, _)| n == &k) {
                    out.push((k, snp.core.phrase.marker.0.clone()));
                }
            }
        }
        felix_syntax::Stmt::ExactStruct(subj, app) => {
            if let felix_syntax::Term::Expr(felix_syntax::Expr::Var(vs)) = subj.as_ref() {
                let k = vs.name_key();
                if !out.iter().any(|(n, _)| n == &k) {
                    out.push((k, app.phrase.marker.0.clone()));
                }
            }
        }
        felix_syntax::Stmt::Connected {
            connective: felix_syntax::Connective::Conjunction,
            left,
            right,
            ..
        } => {
            collect_body_positive_struct_vars(left, out);
            collect_body_positive_struct_vars(right, out);
        }
        _ => {}
    }
}

pub(super) fn stmt_treats_var_as_struct(
    stmt: &felix_syntax::Stmt,
    var_key: &str,
    closure: &ObjectClosure,
    struct_adjectives: &ScopedSet<String>,
    struct_nouns: &ScopedSet<String>,
) -> bool {
    match stmt {
        felix_syntax::Stmt::Struct(subj, _) | felix_syntax::Stmt::ExactStruct(subj, _) => {
            matches!(
                subj.as_ref(),
                felix_syntax::Term::Expr(felix_syntax::Expr::Var(vs)) if vs.name_key() == var_key
            )
        }
        felix_syntax::Stmt::Noun { args, noun, .. } => {
            let is_var = args.iter().any(|a| {
                matches!(
                    a,
                    felix_syntax::Term::Expr(felix_syntax::Expr::Var(vs)) if vs.name_key() == var_key
                )
            });
            is_var && struct_nouns.contains(&noun_lookup_key(&noun.noun.item.marker.0))
        }
        felix_syntax::Stmt::VerbPhrase { args, verb } => {
            let is_var = args.iter().any(|a| {
                matches!(
                    a,
                    felix_syntax::Term::Expr(felix_syntax::Expr::Var(vs)) if vs.name_key() == var_key
                )
            });
            if !is_var {
                return false;
            }
            match verb {
                felix_syntax::VerbPhrase::Adj(adjs) | felix_syntax::VerbPhrase::AdjNot(adjs) => {
                    adjs.iter().any(|a| {
                        let key = adj_lookup_key(&a.item.identity);
                        struct_adjectives.contains(&key) && closure.lookup_name(&key).is_none()
                    })
                }
                _ => false,
            }
        }
        felix_syntax::Stmt::Connected {
            connective: felix_syntax::Connective::Conjunction,
            left,
            right,
            ..
        } => {
            stmt_treats_var_as_struct(left, var_key, closure, struct_adjectives, struct_nouns)
                || stmt_treats_var_as_struct(
                    right,
                    var_key,
                    closure,
                    struct_adjectives,
                    struct_nouns,
                )
        }
        felix_syntax::Stmt::Neg(_, inner)
            if matches!(inner.as_ref(), felix_syntax::Stmt::VerbPhrase { .. }) =>
        {
            stmt_treats_var_as_struct(inner, var_key, closure, struct_adjectives, struct_nouns)
        }
        _ => false,
    }
}

pub(super) fn term_has_univ_of(term: &CanonicalTerm<GlobalId>) -> bool {
    match term {
        CanonicalTerm::Intrinsic(CoreIntrinsicTag::UnivOf) => true,
        CanonicalTerm::App(f, a)
        | CanonicalTerm::Imp(f, a)
        | CanonicalTerm::And(f, a)
        | CanonicalTerm::Or(f, a)
        | CanonicalTerm::Eq(_, f, a) => term_has_univ_of(f) || term_has_univ_of(a),
        CanonicalTerm::Lam(_, b)
        | CanonicalTerm::Forall(_, b)
        | CanonicalTerm::Exists(_, b)
        | CanonicalTerm::Not(b) => term_has_univ_of(b),
        _ => false,
    }
}

pub(super) fn term_has_sep_or_repl(term: &CanonicalTerm<GlobalId>) -> bool {
    match term {
        CanonicalTerm::Intrinsic(CoreIntrinsicTag::Sep | CoreIntrinsicTag::Repl) => true,
        CanonicalTerm::App(f, a)
        | CanonicalTerm::Imp(f, a)
        | CanonicalTerm::And(f, a)
        | CanonicalTerm::Or(f, a)
        | CanonicalTerm::Eq(_, f, a) => term_has_sep_or_repl(f) || term_has_sep_or_repl(a),
        CanonicalTerm::Lam(_, b)
        | CanonicalTerm::Forall(_, b)
        | CanonicalTerm::Exists(_, b)
        | CanonicalTerm::Not(b) => term_has_sep_or_repl(b),
        _ => false,
    }
}

pub(super) fn goal_set_eq_sides(
    term: &CanonicalTerm<GlobalId>,
) -> Option<(usize, &CanonicalTerm<GlobalId>, &CanonicalTerm<GlobalId>)> {
    let mut depth = 0usize;
    let mut cur = term;
    loop {
        match cur {
            CanonicalTerm::Forall(_, body) => {
                depth += 1;
                cur = body;
            }
            CanonicalTerm::Imp(_, body) => {
                cur = body;
            }
            CanonicalTerm::Eq(CoreType::Set, l, r) => return Some((depth, l, r)),
            _ => return None,
        }
    }
}

pub(super) fn membership_iff_target_matches(
    term: &CanonicalTerm<GlobalId>,
    goal_depth: usize,
    goal_l: &CanonicalTerm<GlobalId>,
    goal_r: &CanonicalTerm<GlobalId>,
) -> bool {
    let mut binder_count = 0usize;
    let mut cur = term;
    while let CanonicalTerm::Forall(CoreType::Set, body) = cur {
        binder_count += 1;
        cur = body;
    }
    let CanonicalTerm::Eq(CoreType::Prop, lhs, _) = cur else {
        return false;
    };
    let CanonicalTerm::App(h, set_term) = lhs.as_ref() else {
        return false;
    };
    let CanonicalTerm::App(intr, elem) = h.as_ref() else {
        return false;
    };
    if **intr != CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member)
        || **elem != CanonicalTerm::Bound(0)
    {
        return false;
    }
    // Local hypothesis `∀x. x ∈ S <=> ...` (`binder_count == 1`): `S` is `shift(1, goal_l)` or `shift(1, goal_r)`.
    if goal_depth == 0
        && binder_count == 1
        && (**set_term == felix_core::shift_canonical(1, 0, goal_l)
            || **set_term == felix_core::shift_canonical(1, 0, goal_r))
    {
        return true;
    }
    // Closed definition `∀a_1..a_k, x. x ∈ Op(a_1..a_k) <=> ...`: match head `GlobalId` against `goal_l` or `goal_r`.
    let (sh, _) = set_term.application_spine();
    if let CanonicalTerm::Global(sgid) = sh {
        let (lh, _) = goal_l.application_spine();
        let (rh, _) = goal_r.application_spine();
        return *lh == CanonicalTerm::Global(*sgid) || *rh == CanonicalTerm::Global(*sgid);
    }
    false
}

pub(super) type LocalSetEq<'a> = (
    &'a CanonicalTerm<GlobalId>,
    &'a CanonicalTerm<GlobalId>,
    usize,
    &'a [bool],
);

pub(super) fn extract_local_set_eqs<'a>(
    local_conjuncts: &'a [(usize, Vec<bool>, &'a CanonicalTerm<GlobalId>)],
) -> Vec<LocalSetEq<'a>> {
    let mut out = Vec::new();
    for (hi, path, t) in local_conjuncts {
        if let CanonicalTerm::Eq(CoreType::Set, l, r) = t {
            out.push((l.as_ref(), r.as_ref(), *hi, path.as_slice()));
        }
    }
    out
}

/// Fast O(1) top-level shape compatibility check before deep diffing/rewriting.
pub(super) fn same_prop_head(a: &CanonicalTerm<GlobalId>, b: &CanonicalTerm<GlobalId>) -> bool {
    use CanonicalTerm::*;
    match (a, b) {
        (App(_, _), App(_, _)) => {
            let (ha, aa) = a.application_spine();
            let (hb, ab) = b.application_spine();
            ha == hb && aa.len() == ab.len()
        }
        (Eq(t1, _, _), Eq(t2, _, _)) => t1 == t2,
        (Forall(t1, _), Forall(t2, _)) | (Exists(t1, _), Exists(t2, _)) => t1 == t2,
        (And(_, _), And(_, _))
        | (Or(_, _), Or(_, _))
        | (Imp(_, _), Imp(_, _))
        | (Not(_), Not(_))
        | (Truth, Truth)
        | (Falsum, Falsum) => true,
        (Global(x), Global(y)) => x == y,
        (Bound(_), _) => true,
        _ => false,
    }
}

/// Fast syntactic check whether `a` and `b` are equal modulo bounded local `Set` equalities.
pub(super) fn terms_equal_mod_local_eqs(
    a: &CanonicalTerm<GlobalId>,
    b: &CanonicalTerm<GlobalId>,
    local_set_eqs: &[LocalSetEq<'_>],
    max_steps: usize,
    budget: &mut usize,
) -> bool {
    if a == b {
        return true;
    }
    if *budget == 0 || local_set_eqs.is_empty() {
        return false;
    }
    *budget -= 1;
    for (l, r, _, _) in local_set_eqs {
        if (*l == a && *r == b) || (*l == b && *r == a) {
            return true;
        }
    }
    if max_steps == 0 {
        return false;
    }
    if matches!((a, b), (CanonicalTerm::App(_, _), CanonicalTerm::App(_, _))) {
        let (ha, aa) = a.application_spine();
        let (hb, ab) = b.application_spine();
        if ha == hb && aa.len() == ab.len() {
            let mut all_ok = true;
            for (x, y) in aa.iter().zip(ab.iter()) {
                if !terms_equal_mod_local_eqs(x, y, local_set_eqs, max_steps - 1, budget) {
                    all_ok = false;
                    break;
                }
            }
            if all_ok {
                return true;
            }
        }
    }
    if matches!(a, CanonicalTerm::Bound(_)) {
        for (l, r, _, _) in local_set_eqs {
            if *l == a
                && *r != a
                && terms_equal_mod_local_eqs(r, b, local_set_eqs, max_steps - 1, budget)
            {
                return true;
            }
            if *r == a
                && *l != a
                && terms_equal_mod_local_eqs(l, b, local_set_eqs, max_steps - 1, budget)
            {
                return true;
            }
        }
    }
    if matches!(b, CanonicalTerm::Bound(_)) {
        for (l, r, _, _) in local_set_eqs {
            if *l == b
                && *r != b
                && terms_equal_mod_local_eqs(a, r, local_set_eqs, max_steps - 1, budget)
            {
                return true;
            }
            if *r == b
                && *l != b
                && terms_equal_mod_local_eqs(a, l, local_set_eqs, max_steps - 1, budget)
            {
                return true;
            }
        }
    }
    false
}

/// Build a kernel proof of `a = b` (at `CoreType::Set`) using reflexivity, symmetry,
/// transitivity, and congruence over `local_set_eqs`.
pub(super) fn prove_set_eq_chain(
    ctx: &ProofContext<GlobalId>,
    a: &CanonicalTerm<GlobalId>,
    b: &CanonicalTerm<GlobalId>,
    local_set_eqs: &[LocalSetEq<'_>],
    max_steps: usize,
    budget: &mut usize,
) -> Option<BuiltProof<GlobalId>> {
    if a == b {
        return crate::kernel_helpers::reflexive(ctx, a).ok();
    }
    if *budget == 0 {
        return None;
    }
    *budget -= 1;
    // 1. Direct 1-step local equality (or its symmetry).
    for (l, r, hi, path) in local_set_eqs {
        if *l == a && *r == b {
            return project_local_conjunct(ctx, *hi, path);
        }
        if *l == b && *r == a {
            let hp = project_local_conjunct(ctx, *hi, path)?;
            return crate::kernel_helpers::eq_sym(ctx, hp).ok();
        }
    }
    if max_steps == 0 {
        return None;
    }
    // 2. Congruence across matching `App` spines (e.g. `g66(pow(c3), c9) = g66(pow(c3), g66(c8, c8))`).
    if matches!((a, b), (CanonicalTerm::App(_, _), CanonicalTerm::App(_, _))) {
        let (ha, aa) = a.application_spine();
        let (hb, ab) = b.application_spine();
        if ha == hb
            && aa.len() == ab.len()
            && matches!(ha, CanonicalTerm::Global(_) | CanonicalTerm::Intrinsic(_))
        {
            let mut arg_pfs: Vec<(usize, BuiltProof<GlobalId>)> = Vec::new();
            let mut ok = true;
            for (i, (xa, xb)) in aa.iter().zip(ab.iter()).enumerate() {
                if xa != xb {
                    if let Some(ep) =
                        prove_set_eq_chain(ctx, xa, xb, local_set_eqs, max_steps - 1, budget)
                    {
                        arg_pfs.push((i, ep));
                    } else {
                        ok = false;
                        break;
                    }
                }
            }
            if ok && !arg_pfs.is_empty() {
                let mut cur_args: Vec<CanonicalTerm<GlobalId>> =
                    aa.iter().map(|x| (*x).clone()).collect();
                let mut pf = crate::kernel_helpers::reflexive(ctx, a).ok()?;
                let a_shifted = felix_core::shift_canonical(1, 0, a);
                let mut rewrite_ok = true;
                for (i, ep) in arg_pfs {
                    let mut rhs_spine = ha.clone();
                    for (j, arg_j) in cur_args.iter().enumerate() {
                        let slot = if j == i {
                            CanonicalTerm::Bound(0)
                        } else {
                            felix_core::shift_canonical(1, 0, arg_j)
                        };
                        rhs_spine = CanonicalTerm::app(rhs_spine, slot);
                    }
                    let pred = CanonicalTerm::lam(
                        CoreType::Set,
                        CanonicalTerm::eq_term(CoreType::Set, a_shifted.clone(), rhs_spine),
                    );
                    if let Ok(next_pf) = crate::kernel_helpers::rewrite(ctx, ep, &pred, pf.clone())
                    {
                        pf = next_pf;
                        cur_args[i] = ab[i].clone();
                    } else {
                        rewrite_ok = false;
                        break;
                    }
                }
                if rewrite_ok {
                    return Some(pf);
                }
            }
        }
    }
    // 3. One-step expansion from `a` or `b` through `local_set_eqs`.
    for (l, r, hi, path) in local_set_eqs {
        if *l == a && *r != a {
            if let Some(p_mid_b) =
                prove_set_eq_chain(ctx, r, b, local_set_eqs, max_steps - 1, budget)
            {
                if let Some(p_a_mid) = project_local_conjunct(ctx, *hi, path) {
                    if let Ok(comb) = crate::kernel_helpers::eq_trans(ctx, p_a_mid, p_mid_b) {
                        return Some(comb);
                    }
                }
            }
        } else if *r == a && *l != a {
            if let Some(p_mid_b) =
                prove_set_eq_chain(ctx, l, b, local_set_eqs, max_steps - 1, budget)
            {
                if let Some(hp) = project_local_conjunct(ctx, *hi, path) {
                    if let Ok(p_a_mid) = crate::kernel_helpers::eq_sym(ctx, hp) {
                        if let Ok(comb) = crate::kernel_helpers::eq_trans(ctx, p_a_mid, p_mid_b) {
                            return Some(comb);
                        }
                    }
                }
            }
        }
    }
    for (l, r, hi, path) in local_set_eqs {
        if *l == b && *r != b {
            if let Some(p_a_mid) =
                prove_set_eq_chain(ctx, a, r, local_set_eqs, max_steps - 1, budget)
            {
                if let Some(hp) = project_local_conjunct(ctx, *hi, path) {
                    if let Ok(p_mid_b) = crate::kernel_helpers::eq_sym(ctx, hp) {
                        if let Ok(comb) = crate::kernel_helpers::eq_trans(ctx, p_a_mid, p_mid_b) {
                            return Some(comb);
                        }
                    }
                }
            }
        } else if *r == b && *l != b {
            if let Some(p_a_mid) =
                prove_set_eq_chain(ctx, a, l, local_set_eqs, max_steps - 1, budget)
            {
                if let Some(p_mid_b) = project_local_conjunct(ctx, *hi, path) {
                    if let Ok(comb) = crate::kernel_helpers::eq_trans(ctx, p_a_mid, p_mid_b) {
                        return Some(comb);
                    }
                }
            }
        }
    }
    None
}

mod rewrite;
use rewrite::Rewrite;

/// Given ∀x. f(x) = t and ∀x. H → P(t), derive ∀x. H → P(f(x)).
/// Match the two checked statements in parallel: a phrase argument that
/// happens to equal t must not be replaced along with the result position.
/// Only open the provider parameters. All guards and binders inside the
/// phrase remain part of the predicate, in their original scope.
pub(super) fn transport_definition_result(
    root: &ProofContext<GlobalId>,
    definition: &FrozenCheckedCore<GlobalId>,
    body: &FrozenCheckedCore<GlobalId>,
    target: &FrozenCheckedCore<GlobalId>,
) -> Result<BuiltProof<GlobalId>, String> {
    use crate::kernel_helpers as kernel;
    use felix_kernel::ImportIx;

    let mut arity = 0;
    let mut equation = definition.term();
    let mut conclusion = target.term();
    while let CanonicalTerm::Forall(CoreType::Set, next) = equation {
        let CanonicalTerm::Forall(CoreType::Set, inner) = conclusion else {
            return Err("result parameters do not match the definition".into());
        };
        arity += 1;
        equation = next;
        conclusion = inner;
    }
    let CanonicalTerm::Eq(CoreType::Set, head, rhs) = equation else {
        return Err("expected a set-valued definition".into());
    };
    kernel::introduce_set_foralls(root, arity, |ctx| {
        let args = kernel::variables(arity);
        let premise = kernel::use_import(ctx, (ImportIx(1), body), &args)?;
        let (predicate, rewritten) = Rewrite::new()
            .predicate(premise.statement().term(), conclusion, rhs, head)
            .ok_or("definition result transport exceeded its work limit")?;
        if &rewritten != conclusion {
            return Err("definition result changes more than the result position".into());
        }
        let eq = kernel::use_import(ctx, (ImportIx(0), definition), &args)?;
        let predicate = CanonicalTerm::lam(CoreType::Set, predicate);
        kernel::rewrite(ctx, kernel::eq_sym(ctx, eq)?, &predicate, premise)
    })
}

/// Rewrite a proven proposition `base_pf` to `target` using bounded `local_set_eqs`
/// purely inside `felix_kernel`.
pub(super) fn rewrite_proof_to_target(
    ctx: &ProofContext<GlobalId>,
    base_pf: BuiltProof<GlobalId>,
    target: &CanonicalTerm<GlobalId>,
    local_set_eqs: &[LocalSetEq<'_>],
) -> Option<BuiltProof<GlobalId>> {
    rewrite_proof_to_target_at_depth(ctx, base_pf, target, local_set_eqs, 3)
}

fn rewrite_proof_to_target_at_depth(
    ctx: &ProofContext<GlobalId>,
    base_pf: BuiltProof<GlobalId>,
    target: &CanonicalTerm<GlobalId>,
    local_set_eqs: &[LocalSetEq<'_>],
    max_steps: usize,
) -> Option<BuiltProof<GlobalId>> {
    if base_pf.statement().term() == target {
        return Some(base_pf);
    }
    if local_set_eqs.is_empty() || !same_prop_head(base_pf.statement().term(), target) {
        return None;
    }
    let mut rewrite = Rewrite::new();
    let pairs = rewrite.differences(base_pf.statement().term(), target)?;
    if pairs.is_empty() {
        return None;
    }
    let mut eq_proofs = Vec::with_capacity(pairs.len());
    for (a_i, b_i) in &pairs {
        let mut budget = 24usize;
        eq_proofs.push(prove_set_eq_chain(
            ctx,
            a_i,
            b_i,
            local_set_eqs,
            max_steps,
            &mut budget,
        )?);
    }
    let mut pf = base_pf;
    let mut cur_term = pf.statement().term().clone();
    for ((a_i, b_i), eq_i) in pairs.into_iter().zip(eq_proofs) {
        let (pred_body, next_term) = rewrite.predicate(&cur_term, target, &a_i, &b_i)?;
        if next_term != cur_term {
            let pred = CanonicalTerm::lam(CoreType::Set, pred_body);
            pf = crate::kernel_helpers::rewrite(ctx, eq_i, &pred, pf).ok()?;
            cur_term = next_term;
        }
    }
    if pf.statement().term() == target {
        Some(pf)
    } else {
        None
    }
}

/// Prove `target` from `local_conjuncts` modulo bounded chains of `local_set_eqs`,
/// purely inside `felix_kernel`.
pub(super) fn prove_prop_by_local_eqs(
    ctx: &ProofContext<GlobalId>,
    target: &ScopedCheckedCore<GlobalId>,
    local_conjuncts: &[(usize, Vec<bool>, &CanonicalTerm<GlobalId>)],
    local_set_eqs: &[LocalSetEq<'_>],
) -> Option<BuiltProof<GlobalId>> {
    if let CanonicalTerm::Eq(CoreType::Set, l, r) = target.term() {
        let mut budget = 24usize;
        if let Some(p) = prove_set_eq_chain(ctx, l, r, local_set_eqs, 3, &mut budget) {
            return Some(p);
        }
    }
    rewrite_local_hypothesis(ctx, target, local_conjuncts, local_set_eqs, 3)
}

pub(super) fn rewrite_local_hypothesis(
    ctx: &ProofContext<GlobalId>,
    target: &ScopedCheckedCore<GlobalId>,
    local_conjuncts: &[(usize, Vec<bool>, &CanonicalTerm<GlobalId>)],
    local_set_eqs: &[LocalSetEq<'_>],
    max_steps: usize,
) -> Option<BuiltProof<GlobalId>> {
    if local_set_eqs.is_empty() {
        return None;
    }
    for (hi, path, ht) in local_conjuncts {
        if same_prop_head(ht, target.term()) || **ht == *target.term() {
            if let Some(proof) = project_local_conjunct(ctx, *hi, path) {
                if let Some(p) = rewrite_proof_to_target_at_depth(
                    ctx,
                    proof,
                    target.term(),
                    local_set_eqs,
                    max_steps,
                ) {
                    return Some(p);
                }
            }
        }
    }
    None
}

pub(super) fn lower_set_member_to_fof(
    elem: &CanonicalTerm<GlobalId>,
    set_expr: &CanonicalTerm<GlobalId>,
) -> Option<CanonicalTerm<GlobalId>> {
    match set_expr {
        // FamilyUnion(Repl(dom, λx. inner_set))
        CanonicalTerm::App(fu, repl_app)
            if **fu == CanonicalTerm::Intrinsic(CoreIntrinsicTag::FamilyUnion) =>
        {
            let CanonicalTerm::App(head_and_dom, lam_term) = repl_app.as_ref() else {
                return None;
            };
            let CanonicalTerm::App(intr, dom) = head_and_dom.as_ref() else {
                return None;
            };
            if **intr != CanonicalTerm::Intrinsic(CoreIntrinsicTag::Repl) {
                return None;
            }
            let CanonicalTerm::Lam(CoreType::Set, inner_set) = lam_term.as_ref() else {
                return None;
            };
            let x = CanonicalTerm::Bound(0);
            let dom_under_x = felix_core::shift_canonical(1, 0, dom);
            let elem_under_x = felix_core::shift_canonical(1, 0, elem);
            let x_in_dom = lower_set_member_to_fof(&x, &dom_under_x).unwrap_or_else(|| {
                CanonicalTerm::app(
                    CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member), x),
                    dom_under_x,
                )
            });
            let elem_in_inner =
                lower_set_member_to_fof(&elem_under_x, inner_set).unwrap_or_else(|| {
                    CanonicalTerm::app(
                        CanonicalTerm::app(
                            CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                            elem_under_x,
                        ),
                        (**inner_set).clone(),
                    )
                });
            Some(CanonicalTerm::exists(
                CoreType::Set,
                CanonicalTerm::and(x_in_dom, elem_in_inner),
            ))
        }
        // Sep(dom, λx. body) or Repl(dom, λx. body)
        CanonicalTerm::App(head_and_dom, lam_term) => {
            let CanonicalTerm::App(intr, dom) = head_and_dom.as_ref() else {
                return None;
            };
            let CanonicalTerm::Intrinsic(tag) = intr.as_ref() else {
                return None;
            };
            let CanonicalTerm::Lam(CoreType::Set, lam_body) = lam_term.as_ref() else {
                return None;
            };
            match tag {
                CoreIntrinsicTag::Sep => {
                    let elem_in_dom = lower_set_member_to_fof(elem, dom).unwrap_or_else(|| {
                        CanonicalTerm::app(
                            CanonicalTerm::app(
                                CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                                elem.clone(),
                            ),
                            (**dom).clone(),
                        )
                    });
                    let pred_inst = felix_core::instantiate_canonical(elem, lam_body);
                    Some(CanonicalTerm::and(elem_in_dom, pred_inst))
                }
                CoreIntrinsicTag::Repl => {
                    let x = CanonicalTerm::Bound(0);
                    let dom_under_x = felix_core::shift_canonical(1, 0, dom);
                    let elem_under_x = felix_core::shift_canonical(1, 0, elem);
                    let x_in_dom = lower_set_member_to_fof(&x, &dom_under_x).unwrap_or_else(|| {
                        CanonicalTerm::app(
                            CanonicalTerm::app(
                                CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                                x,
                            ),
                            dom_under_x,
                        )
                    });
                    let img_eq =
                        CanonicalTerm::eq_term(CoreType::Set, elem_under_x, (**lam_body).clone());
                    Some(CanonicalTerm::exists(
                        CoreType::Set,
                        CanonicalTerm::and(x_in_dom, img_eq),
                    ))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

pub(super) fn lower_sep_repl_eq_to_fof(
    lhs: &CanonicalTerm<GlobalId>,
    rhs: &CanonicalTerm<GlobalId>,
) -> Option<CanonicalTerm<GlobalId>> {
    let lhs_shifted = felix_core::shift_canonical(1, 0, lhs);
    let rhs_shifted = felix_core::shift_canonical(1, 0, rhs);
    let rhs_mem = lower_set_member_to_fof(&CanonicalTerm::Bound(0), &rhs_shifted)?;
    let lhs_in = CanonicalTerm::app(
        CanonicalTerm::app(
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
            CanonicalTerm::Bound(0),
        ),
        lhs_shifted,
    );
    Some(CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::eq_term(CoreType::Prop, lhs_in, rhs_mem),
    ))
}

pub(super) fn lower_sep_repl_hyp_to_fof(
    ctx: &ProofContext<GlobalId>,
    term: &CanonicalTerm<GlobalId>,
    out: &mut Vec<ScopedCheckedCore<GlobalId>>,
) -> bool {
    // Iterative, DAG-deduplicated conjunction lowering (`R12-G4-6`).
    let mut leaves: Vec<&CanonicalTerm<GlobalId>> = Vec::new();
    let mut stack = vec![term];
    let mut seen: std::collections::HashSet<usize> = std::collections::HashSet::new();
    while let Some(cur) = stack.pop() {
        if !seen.insert(cur as *const CanonicalTerm<GlobalId> as usize) {
            continue;
        }
        if let CanonicalTerm::And(a, b) = cur {
            stack.push(b.as_ref());
            stack.push(a.as_ref());
        } else {
            leaves.push(cur);
        }
    }
    let mut any_lowered = false;
    let mut staged: Vec<ScopedCheckedCore<GlobalId>> = Vec::with_capacity(leaves.len());
    for leaf in leaves {
        if let CanonicalTerm::Eq(CoreType::Set, lhs, rhs) = leaf {
            let lowered =
                lower_sep_repl_eq_to_fof(lhs, rhs).or_else(|| lower_sep_repl_eq_to_fof(rhs, lhs));
            if let Some(fof_term) = lowered {
                if let Ok(sc) = ctx.scoped_term(&fof_term) {
                    staged.push(sc);
                    any_lowered = true;
                    continue;
                }
            }
        }
        if let Ok(sc) = ctx.scoped_term(leaf) {
            staged.push(sc);
        }
    }
    if any_lowered {
        out.extend(staged);
    }
    any_lowered
}

pub(super) fn specialize_schema_term(
    term_in_parent_scope: &CanonicalTerm<GlobalId>,
    subject_in_child: &CanonicalTerm<GlobalId>,
    parent_args_in_child: &[CanonicalTerm<GlobalId>],
) -> CanonicalTerm<GlobalId> {
    let mut closed = term_in_parent_scope.clone();
    for _ in 0..=parent_args_in_child.len() {
        closed = CanonicalTerm::lam(CoreType::Set, closed);
    }
    let mut cur = closed;
    for arg in std::iter::once(subject_in_child).chain(parent_args_in_child.iter()) {
        if let CanonicalTerm::Lam(_, body) = &cur {
            cur = felix_core::instantiate_canonical(arg, body);
        }
    }
    cur
}

pub(super) fn proof_chain_ends_in_contradiction(proof: &Proof) -> bool {
    // Strictly iterative exact match to Haskell `Proof.hs:5904-5955` (`R12-G6-14`):
    // follows `Proof::Since` continuation and returns `false` on `Proof::ByCase`.
    let mut cur = proof;
    loop {
        match cur {
            Proof::Contradiction(..) | Proof::ByContradiction(..) => return true,
            Proof::ByCase(_, _) => return false,
            Proof::Fix(_, _, _, rest)
            | Proof::Assume(_, _, rest)
            | Proof::Define(_, _, _, rest)
            | Proof::DefineTyped(_, _, _, _, rest)
            | Proof::DefineFunction(_, _, _, _, _, _, rest)
            | Proof::DefineFunctionLocal(_, _, _, _, _, _, _, rest)
            | Proof::TakeVar(_, _, _, _, _, rest)
            | Proof::TakeTyped(_, _, _, _, _, rest)
            | Proof::TakeNoun(_, _, _, rest)
            | Proof::Have(_, _, _, rest)
            | Proof::Since(_, _, _, _, _, _, rest)
            | Proof::Subclaim(_, _, _, rest)
            | Proof::Suffices(_, _, _, rest)
            | Proof::ByOrdInduction(_, rest)
            | Proof::BySetInduction(_, _, rest)
            | Proof::Calc(_, _, _, rest) => cur = rest,
            Proof::QedEnd(..) | Proof::Omitted(_) | Proof::ByStructuralInduction(..) => {
                return false;
            }
        }
    }
}

pub(super) fn extract_leading_universal_var(stmt: &felix_syntax::Stmt) -> Option<String> {
    match stmt {
        felix_syntax::Stmt::QuantPhrase { phrase, .. }
            if phrase.quantifier == felix_syntax::Quantifier::Universally =>
        {
            phrase.noun_phrase.names.first().map(|v| v.name_key())
        }
        felix_syntax::Stmt::VerbPhrase { args, .. } | felix_syntax::Stmt::Noun { args, .. } => {
            if let [felix_syntax::Term::Quantified(felix_syntax::Quantifier::Universally, _, np)] =
                args.as_slice()
            {
                np.names.first().map(|v| v.name_key())
            } else {
                None
            }
        }
        felix_syntax::Stmt::SymbolicQuantified {
            quantifier: felix_syntax::Quantifier::Universally,
            vars,
            ..
        } => vars.first().map(|v| v.name_key()),
        felix_syntax::Stmt::Formula(felix_syntax::Formula::Quantified(
            _,
            felix_syntax::Quantifier::Universally,
            vars,
            _,
            _,
        )) => vars.first().map(|v| v.name_key()),
        _ => None,
    }
}

pub(super) fn term_mentions_free_index_at(
    term: &CanonicalTerm<GlobalId>,
    target: usize,
    init_depth: usize,
) -> bool {
    let mut stack = vec![(term, init_depth)];
    let mut seen = std::collections::HashSet::new();
    while let Some((cur, depth)) = stack.pop() {
        if !seen.insert((cur as *const CanonicalTerm<GlobalId> as usize, depth)) {
            continue;
        }
        match cur {
            CanonicalTerm::Bound(i) => {
                if target.checked_add(depth) == Some(*i) {
                    return true;
                }
            }
            CanonicalTerm::Global(_)
            | CanonicalTerm::Intrinsic(_)
            | CanonicalTerm::LogicalSelect(_)
            | CanonicalTerm::OpaqueInteger(_)
            | CanonicalTerm::Falsum
            | CanonicalTerm::Truth => {}
            CanonicalTerm::Not(p) => stack.push((p.as_ref(), depth)),
            CanonicalTerm::And(l, r)
            | CanonicalTerm::Or(l, r)
            | CanonicalTerm::Imp(l, r)
            | CanonicalTerm::Eq(_, l, r)
            | CanonicalTerm::App(l, r) => {
                stack.push((r.as_ref(), depth));
                stack.push((l.as_ref(), depth));
            }
            CanonicalTerm::Lam(_, b)
            | CanonicalTerm::Forall(_, b)
            | CanonicalTerm::Exists(_, b) => {
                if let Some(next_d) = depth.checked_add(1) {
                    stack.push((b.as_ref(), next_d));
                }
            }
        }
    }
    false
}

pub(super) fn term_mentions_free_index(term: &CanonicalTerm<GlobalId>, target: usize) -> bool {
    term_mentions_free_index_at(term, target, 0)
}

pub(super) fn abstract_debruijn_var_at(
    term: &CanonicalTerm<GlobalId>,
    target: usize,
    depth: usize,
) -> CanonicalTerm<GlobalId> {
    match term {
        CanonicalTerm::Bound(i) => {
            if *i < depth {
                CanonicalTerm::Bound(*i)
            } else if *i == depth + target {
                CanonicalTerm::Bound(depth)
            } else {
                CanonicalTerm::Bound(*i + 1)
            }
        }
        CanonicalTerm::Global(_)
        | CanonicalTerm::Intrinsic(_)
        | CanonicalTerm::LogicalSelect(_)
        | CanonicalTerm::OpaqueInteger(_)
        | CanonicalTerm::Falsum
        | CanonicalTerm::Truth => term.clone(),
        CanonicalTerm::Not(p) => CanonicalTerm::not(abstract_debruijn_var_at(p, target, depth)),
        CanonicalTerm::And(l, r) => CanonicalTerm::and(
            abstract_debruijn_var_at(l, target, depth),
            abstract_debruijn_var_at(r, target, depth),
        ),
        CanonicalTerm::Or(l, r) => CanonicalTerm::or(
            abstract_debruijn_var_at(l, target, depth),
            abstract_debruijn_var_at(r, target, depth),
        ),
        CanonicalTerm::Imp(l, r) => CanonicalTerm::imp(
            abstract_debruijn_var_at(l, target, depth),
            abstract_debruijn_var_at(r, target, depth),
        ),
        CanonicalTerm::Eq(ty, l, r) => CanonicalTerm::eq_term(
            ty.clone(),
            abstract_debruijn_var_at(l, target, depth),
            abstract_debruijn_var_at(r, target, depth),
        ),
        CanonicalTerm::App(l, r) => CanonicalTerm::app(
            abstract_debruijn_var_at(l, target, depth),
            abstract_debruijn_var_at(r, target, depth),
        ),
        CanonicalTerm::Lam(ty, b) => {
            CanonicalTerm::lam(ty.clone(), abstract_debruijn_var_at(b, target, depth + 1))
        }
        CanonicalTerm::Forall(ty, b) => {
            CanonicalTerm::forall(ty.clone(), abstract_debruijn_var_at(b, target, depth + 1))
        }
        CanonicalTerm::Exists(ty, b) => {
            CanonicalTerm::exists(ty.clone(), abstract_debruijn_var_at(b, target, depth + 1))
        }
    }
}

pub(super) fn abstract_debruijn_var(
    term: &CanonicalTerm<GlobalId>,
    target: usize,
) -> CanonicalTerm<GlobalId> {
    abstract_debruijn_var_at(term, target, 0)
}

pub(super) fn remove_membership_conjunct(
    term: &CanonicalTerm<GlobalId>,
    membership: &CanonicalTerm<GlobalId>,
) -> CanonicalTerm<GlobalId> {
    if term == membership {
        CanonicalTerm::Truth
    } else if let CanonicalTerm::And(l, r) = term {
        CanonicalTerm::and(
            remove_membership_conjunct(l, membership),
            remove_membership_conjunct(r, membership),
        )
    } else {
        term.clone()
    }
}

pub(super) fn prove_removed_conjunct(
    ctx: &ProofContext<GlobalId>,
    proof: BuiltProof<GlobalId>,
    membership: &CanonicalTerm<GlobalId>,
) -> Result<BuiltProof<GlobalId>, felix_kernel::ProofBuildError> {
    if proof.statement().term() == membership {
        felix_kernel::truth_introduction_proof(ctx)
    } else if matches!(proof.statement().term(), CanonicalTerm::And(_, _)) {
        let lp = prove_removed_conjunct(ctx, conjunction_left_proof(proof.clone())?, membership)?;
        let rp = prove_removed_conjunct(ctx, conjunction_right_proof(proof)?, membership)?;
        felix_kernel::conjunction_introduction_proof(lp, rp)
    } else {
        Ok(proof)
    }
}

pub(super) fn find_conjunct_proof(
    proof: BuiltProof<GlobalId>,
    target: &CanonicalTerm<GlobalId>,
) -> Option<BuiltProof<GlobalId>> {
    if proof.statement().term() == target {
        return Some(proof);
    }
    if matches!(proof.statement().term(), CanonicalTerm::And(_, _)) {
        if let Ok(lp) = conjunction_left_proof(proof.clone()) {
            if let Some(found) = find_conjunct_proof(lp, target) {
                return Some(found);
            }
        }
        if let Ok(rp) = conjunction_right_proof(proof) {
            if let Some(found) = find_conjunct_proof(rp, target) {
                return Some(found);
            }
        }
    }
    None
}

/// Instantiate a fixed-domain template checked in `[p_1, ..., p_k]` (where `p_k` is `Bound(0)`
/// and `p_1` is `Bound(k-1)`) with `params = [a_1, ..., a_k]` living in the current context.
pub(super) fn instantiate_param_template_at(
    term: &CanonicalTerm<GlobalId>,
    params: &[CanonicalTerm<GlobalId>],
    depth: usize,
) -> CanonicalTerm<GlobalId> {
    let k = params.len();
    match term {
        CanonicalTerm::Bound(i) => {
            if *i < depth {
                CanonicalTerm::Bound(*i)
            } else {
                let p_slot = *i - depth;
                if p_slot < k {
                    let arg = &params[k - 1 - p_slot];
                    felix_core::shift_canonical(depth, 0, arg)
                } else {
                    CanonicalTerm::Bound(*i)
                }
            }
        }
        CanonicalTerm::Global(_)
        | CanonicalTerm::Intrinsic(_)
        | CanonicalTerm::LogicalSelect(_)
        | CanonicalTerm::OpaqueInteger(_)
        | CanonicalTerm::Falsum
        | CanonicalTerm::Truth => term.clone(),
        CanonicalTerm::Not(p) => {
            CanonicalTerm::not(instantiate_param_template_at(p, params, depth))
        }
        CanonicalTerm::And(l, r) => CanonicalTerm::and(
            instantiate_param_template_at(l, params, depth),
            instantiate_param_template_at(r, params, depth),
        ),
        CanonicalTerm::Or(l, r) => CanonicalTerm::or(
            instantiate_param_template_at(l, params, depth),
            instantiate_param_template_at(r, params, depth),
        ),
        CanonicalTerm::Imp(l, r) => CanonicalTerm::imp(
            instantiate_param_template_at(l, params, depth),
            instantiate_param_template_at(r, params, depth),
        ),
        CanonicalTerm::Eq(ty, l, r) => CanonicalTerm::eq_term(
            ty.clone(),
            instantiate_param_template_at(l, params, depth),
            instantiate_param_template_at(r, params, depth),
        ),
        CanonicalTerm::App(l, r) => CanonicalTerm::app(
            instantiate_param_template_at(l, params, depth),
            instantiate_param_template_at(r, params, depth),
        ),
        CanonicalTerm::Lam(ty, b) => CanonicalTerm::lam(
            ty.clone(),
            instantiate_param_template_at(b, params, depth + 1),
        ),
        CanonicalTerm::Forall(ty, b) => CanonicalTerm::forall(
            ty.clone(),
            instantiate_param_template_at(b, params, depth + 1),
        ),
        CanonicalTerm::Exists(ty, b) => CanonicalTerm::exists(
            ty.clone(),
            instantiate_param_template_at(b, params, depth + 1),
        ),
    }
}

pub(crate) fn instantiate_param_template(
    term: &CanonicalTerm<GlobalId>,
    params: &[CanonicalTerm<GlobalId>],
) -> CanonicalTerm<GlobalId> {
    instantiate_param_template_at(term, params, 0)
}

pub(super) fn collect_free_ambient_binders(
    term: &CanonicalTerm<GlobalId>,
    depth: usize,
    out: &mut std::collections::BTreeSet<usize>,
) {
    let mut stack = vec![(term, depth)];
    let mut seen: std::collections::HashSet<(usize, usize)> = std::collections::HashSet::new();
    while let Some((cur, d)) = stack.pop() {
        if !seen.insert((cur as *const CanonicalTerm<GlobalId> as usize, d)) {
            continue;
        }
        match cur {
            CanonicalTerm::Bound(i) => {
                if *i >= d {
                    out.insert(*i - d);
                }
            }
            CanonicalTerm::Global(_)
            | CanonicalTerm::Intrinsic(_)
            | CanonicalTerm::LogicalSelect(_)
            | CanonicalTerm::OpaqueInteger(_)
            | CanonicalTerm::Falsum
            | CanonicalTerm::Truth => {}
            CanonicalTerm::App(a, b)
            | CanonicalTerm::And(a, b)
            | CanonicalTerm::Or(a, b)
            | CanonicalTerm::Imp(a, b)
            | CanonicalTerm::Eq(_, a, b) => {
                stack.push((b.as_ref(), d));
                stack.push((a.as_ref(), d));
            }
            CanonicalTerm::Not(a) => stack.push((a.as_ref(), d)),
            CanonicalTerm::Lam(_, body)
            | CanonicalTerm::Forall(_, body)
            | CanonicalTerm::Exists(_, body) => {
                stack.push((body.as_ref(), d.saturating_add(1)));
            }
        }
    }
}

pub(super) fn definitional_binder_of(term: &CanonicalTerm<GlobalId>) -> Option<usize> {
    match term {
        CanonicalTerm::Eq(CoreType::Set, l, r) => {
            let (b, rhs) = match (l.as_ref(), r.as_ref()) {
                (CanonicalTerm::Bound(b), rhs) if !matches!(rhs, CanonicalTerm::Bound(_)) => {
                    (*b, rhs)
                }
                (lhs, CanonicalTerm::Bound(b)) if !matches!(lhs, CanonicalTerm::Bound(_)) => {
                    (*b, lhs)
                }
                _ => return None,
            };
            let mut rhs_bs = std::collections::BTreeSet::new();
            collect_free_ambient_binders(rhs, 0, &mut rhs_bs);
            if rhs_bs.contains(&b) {
                None
            } else {
                Some(b)
            }
        }
        CanonicalTerm::Forall(CoreType::Set, body) => {
            let CanonicalTerm::Eq(CoreType::Prop, l, r) = body.as_ref() else {
                return None;
            };
            let check_mem = |side: &CanonicalTerm<GlobalId>, other: &CanonicalTerm<GlobalId>| {
                let CanonicalTerm::App(mem_x, target) = side else {
                    return None;
                };
                let CanonicalTerm::App(intr, var) = mem_x.as_ref() else {
                    return None;
                };
                if **intr != CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member)
                    || **var != CanonicalTerm::Bound(0)
                {
                    return None;
                }
                let CanonicalTerm::Bound(b_plus_1) = target.as_ref() else {
                    return None;
                };
                let b = b_plus_1.checked_sub(1)?;
                let mut other_bs = std::collections::BTreeSet::new();
                collect_free_ambient_binders(other, 1, &mut other_bs);
                if other_bs.contains(&b) {
                    None
                } else {
                    Some(b)
                }
            };
            check_mem(l, r).or_else(|| check_mem(r, l))
        }
        _ => None,
    }
}

/// Conservatively eliminate dead **non-FOF** definitional local binders (e.g. an
/// outer-scope `Let D = Sep(...)` and its `∀x. x ∈ D ⇔ ...` characterization) that
/// occur neither in `goal` nor in any non-definitional local hypothesis. Restricting
/// elimination to binders with at least one non-FOF defining hypothesis avoids
/// perturbing pure-FOF obligations while preventing unused `Sep`/`Repl` definitions
/// from injecting massive `ax_ho_def_*` axioms into FOF subgoals.
pub(super) fn prune_dead_non_fof_definitional_binders<'a>(
    closure: &ObjectClosure,
    goal: &CanonicalTerm<GlobalId>,
    hyps: &[&'a ScopedCheckedCore<GlobalId>],
) -> Vec<&'a ScopedCheckedCore<GlobalId>> {
    let mut goal_binders = std::collections::BTreeSet::new();
    collect_free_ambient_binders(goal, 0, &mut goal_binders);
    let mut active: Vec<&'a ScopedCheckedCore<GlobalId>> = hyps.to_vec();
    loop {
        let mut mentions: std::collections::BTreeMap<usize, (usize, usize, bool)> =
            std::collections::BTreeMap::new();
        for h in &active {
            let def_b = definitional_binder_of(h.term());
            let non_fof = !crate::tptp::term_is_fof_compatible(closure, h.term());
            let mut bs = std::collections::BTreeSet::new();
            collect_free_ambient_binders(h.term(), 0, &mut bs);
            for b in bs {
                let entry = mentions.entry(b).or_insert((0, 0, false));
                entry.0 += 1;
                if def_b == Some(b) {
                    entry.1 += 1;
                    if non_fof {
                        entry.2 = true;
                    }
                }
            }
        }
        let dead: std::collections::BTreeSet<usize> = mentions
            .into_iter()
            .filter_map(|(b, (total, def_cnt, has_non_fof))| {
                if !goal_binders.contains(&b) && total > 0 && total == def_cnt && has_non_fof {
                    Some(b)
                } else {
                    None
                }
            })
            .collect();
        if dead.is_empty() {
            break;
        }
        active.retain(|h| definitional_binder_of(h.term()).is_none_or(|b| !dead.contains(&b)));
    }
    active
}

pub(super) fn peel_rewrite_equation(
    mut term: &CanonicalTerm<GlobalId>,
) -> Option<(usize, &CanonicalTerm<GlobalId>, &CanonicalTerm<GlobalId>)> {
    let mut depth = 0usize;
    loop {
        match term {
            CanonicalTerm::Forall(_, body) => {
                depth += 1;
                term = body;
            }
            CanonicalTerm::Imp(_, concl) => {
                term = concl;
            }
            CanonicalTerm::Eq(CoreType::Set, lhs, rhs) => {
                return Some((depth, lhs, rhs));
            }
            _ => return None,
        }
    }
}

pub(super) fn term_has_quantifier(term: &CanonicalTerm<GlobalId>) -> bool {
    let mut stack = vec![term];
    let mut seen: std::collections::HashSet<usize> = std::collections::HashSet::new();
    while let Some(cur) = stack.pop() {
        if !seen.insert(cur as *const CanonicalTerm<GlobalId> as usize) {
            continue;
        }
        match cur {
            CanonicalTerm::Lam(_, _)
            | CanonicalTerm::Forall(_, _)
            | CanonicalTerm::Exists(_, _) => {
                return true;
            }
            CanonicalTerm::Bound(_)
            | CanonicalTerm::Global(_)
            | CanonicalTerm::Intrinsic(_)
            | CanonicalTerm::LogicalSelect(_)
            | CanonicalTerm::OpaqueInteger(_)
            | CanonicalTerm::Falsum
            | CanonicalTerm::Truth => {}
            CanonicalTerm::App(a, b)
            | CanonicalTerm::And(a, b)
            | CanonicalTerm::Or(a, b)
            | CanonicalTerm::Imp(a, b)
            | CanonicalTerm::Eq(_, a, b) => {
                stack.push(b.as_ref());
                stack.push(a.as_ref());
            }
            CanonicalTerm::Not(a) => stack.push(a.as_ref()),
        }
    }
    false
}

pub(super) fn term_node_count(term: &CanonicalTerm<GlobalId>) -> usize {
    // Iterative, pointer-memoized DAG count with saturating addition (`R12-G4-6`).
    enum Frame<'a> {
        Visit(&'a CanonicalTerm<GlobalId>),
        Finish1(usize),
        Finish2(usize),
    }
    let mut memo: std::collections::HashMap<usize, usize> = std::collections::HashMap::new();
    let mut vals: Vec<usize> = Vec::new();
    let mut stack = vec![Frame::Visit(term)];
    while let Some(frame) = stack.pop() {
        match frame {
            Frame::Visit(cur) => {
                let ptr = cur as *const CanonicalTerm<GlobalId> as usize;
                if let Some(&c) = memo.get(&ptr) {
                    vals.push(c);
                    continue;
                }
                match cur {
                    CanonicalTerm::Bound(_)
                    | CanonicalTerm::Global(_)
                    | CanonicalTerm::Intrinsic(_)
                    | CanonicalTerm::LogicalSelect(_)
                    | CanonicalTerm::OpaqueInteger(_)
                    | CanonicalTerm::Falsum
                    | CanonicalTerm::Truth => {
                        memo.insert(ptr, 1);
                        vals.push(1);
                    }
                    CanonicalTerm::App(a, b)
                    | CanonicalTerm::And(a, b)
                    | CanonicalTerm::Or(a, b)
                    | CanonicalTerm::Imp(a, b)
                    | CanonicalTerm::Eq(_, a, b) => {
                        stack.push(Frame::Finish2(ptr));
                        stack.push(Frame::Visit(b.as_ref()));
                        stack.push(Frame::Visit(a.as_ref()));
                    }
                    CanonicalTerm::Not(a)
                    | CanonicalTerm::Lam(_, a)
                    | CanonicalTerm::Forall(_, a)
                    | CanonicalTerm::Exists(_, a) => {
                        stack.push(Frame::Finish1(ptr));
                        stack.push(Frame::Visit(a.as_ref()));
                    }
                }
            }
            Frame::Finish1(ptr) => {
                let c = 1usize.saturating_add(vals.pop().unwrap_or(0));
                memo.insert(ptr, c);
                vals.push(c);
            }
            Frame::Finish2(ptr) => {
                let r = vals.pop().unwrap_or(0);
                let l = vals.pop().unwrap_or(0);
                let c = 1usize.saturating_add(l).saturating_add(r);
                memo.insert(ptr, c);
                vals.push(c);
            }
        }
    }
    vals.pop().unwrap_or(0)
}

pub(super) fn subst_ambient_binder(
    term: &CanonicalTerm<GlobalId>,
    depth: usize,
    target_binder: usize,
    replacement: &CanonicalTerm<GlobalId>,
) -> CanonicalTerm<GlobalId> {
    // Iterative, pointer-memoized DAG substitution (`R12-G4-6`).
    enum Work<'a> {
        Visit(&'a CanonicalTerm<GlobalId>, usize),
        BuildNot(usize, usize),
        BuildApp(usize, usize),
        BuildAnd(usize, usize),
        BuildOr(usize, usize),
        BuildImp(usize, usize),
        BuildEq(usize, usize, CoreType),
        BuildLam(usize, usize, CoreType),
        BuildForall(usize, usize, CoreType),
        BuildExists(usize, usize, CoreType),
    }
    let mut memo: std::collections::HashMap<(usize, usize), Arc<CanonicalTerm<GlobalId>>> =
        std::collections::HashMap::new();
    let mut out: Vec<Arc<CanonicalTerm<GlobalId>>> = Vec::new();
    let mut stack = vec![Work::Visit(term, depth)];
    while let Some(w) = stack.pop() {
        match w {
            Work::Visit(cur, d) => {
                let ptr = cur as *const CanonicalTerm<GlobalId> as usize;
                if let Some(cached) = memo.get(&(ptr, d)) {
                    out.push(Arc::clone(cached));
                    continue;
                }
                match cur {
                    CanonicalTerm::Bound(i) => {
                        let built = if *i >= d && *i - d == target_binder {
                            Arc::new(felix_core::shift_canonical(d, 0, replacement))
                        } else {
                            Arc::new(CanonicalTerm::Bound(*i))
                        };
                        memo.insert((ptr, d), Arc::clone(&built));
                        out.push(built);
                    }
                    CanonicalTerm::Global(_)
                    | CanonicalTerm::Intrinsic(_)
                    | CanonicalTerm::LogicalSelect(_)
                    | CanonicalTerm::OpaqueInteger(_)
                    | CanonicalTerm::Falsum
                    | CanonicalTerm::Truth => {
                        let built = Arc::new(cur.clone());
                        memo.insert((ptr, d), Arc::clone(&built));
                        out.push(built);
                    }
                    CanonicalTerm::App(a, b) => {
                        stack.push(Work::BuildApp(ptr, d));
                        stack.push(Work::Visit(b.as_ref(), d));
                        stack.push(Work::Visit(a.as_ref(), d));
                    }
                    CanonicalTerm::Not(a) => {
                        stack.push(Work::BuildNot(ptr, d));
                        stack.push(Work::Visit(a.as_ref(), d));
                    }
                    CanonicalTerm::And(a, b) => {
                        stack.push(Work::BuildAnd(ptr, d));
                        stack.push(Work::Visit(b.as_ref(), d));
                        stack.push(Work::Visit(a.as_ref(), d));
                    }
                    CanonicalTerm::Or(a, b) => {
                        stack.push(Work::BuildOr(ptr, d));
                        stack.push(Work::Visit(b.as_ref(), d));
                        stack.push(Work::Visit(a.as_ref(), d));
                    }
                    CanonicalTerm::Imp(a, b) => {
                        stack.push(Work::BuildImp(ptr, d));
                        stack.push(Work::Visit(b.as_ref(), d));
                        stack.push(Work::Visit(a.as_ref(), d));
                    }
                    CanonicalTerm::Eq(ty, a, b) => {
                        stack.push(Work::BuildEq(ptr, d, ty.clone()));
                        stack.push(Work::Visit(b.as_ref(), d));
                        stack.push(Work::Visit(a.as_ref(), d));
                    }
                    CanonicalTerm::Lam(ty, b) => {
                        stack.push(Work::BuildLam(ptr, d, ty.clone()));
                        stack.push(Work::Visit(b.as_ref(), d.saturating_add(1)));
                    }
                    CanonicalTerm::Forall(ty, b) => {
                        stack.push(Work::BuildForall(ptr, d, ty.clone()));
                        stack.push(Work::Visit(b.as_ref(), d.saturating_add(1)));
                    }
                    CanonicalTerm::Exists(ty, b) => {
                        stack.push(Work::BuildExists(ptr, d, ty.clone()));
                        stack.push(Work::Visit(b.as_ref(), d.saturating_add(1)));
                    }
                }
            }
            Work::BuildNot(ptr, d) => {
                let a = out.pop().unwrap();
                let res = Arc::new(CanonicalTerm::Not(a));
                memo.insert((ptr, d), Arc::clone(&res));
                out.push(res);
            }
            Work::BuildApp(ptr, d) => {
                let b = out.pop().unwrap();
                let a = out.pop().unwrap();
                let res = Arc::new(CanonicalTerm::App(a, b));
                memo.insert((ptr, d), Arc::clone(&res));
                out.push(res);
            }
            Work::BuildAnd(ptr, d) => {
                let b = out.pop().unwrap();
                let a = out.pop().unwrap();
                let res = Arc::new(CanonicalTerm::And(a, b));
                memo.insert((ptr, d), Arc::clone(&res));
                out.push(res);
            }
            Work::BuildOr(ptr, d) => {
                let b = out.pop().unwrap();
                let a = out.pop().unwrap();
                let res = Arc::new(CanonicalTerm::Or(a, b));
                memo.insert((ptr, d), Arc::clone(&res));
                out.push(res);
            }
            Work::BuildImp(ptr, d) => {
                let b = out.pop().unwrap();
                let a = out.pop().unwrap();
                let res = Arc::new(CanonicalTerm::Imp(a, b));
                memo.insert((ptr, d), Arc::clone(&res));
                out.push(res);
            }
            Work::BuildEq(ptr, d, ty) => {
                let b = out.pop().unwrap();
                let a = out.pop().unwrap();
                let res = Arc::new(CanonicalTerm::Eq(ty, a, b));
                memo.insert((ptr, d), Arc::clone(&res));
                out.push(res);
            }
            Work::BuildLam(ptr, d, ty) => {
                let b = out.pop().unwrap();
                let res = Arc::new(CanonicalTerm::Lam(ty, b));
                memo.insert((ptr, d), Arc::clone(&res));
                out.push(res);
            }
            Work::BuildForall(ptr, d, ty) => {
                let b = out.pop().unwrap();
                let res = Arc::new(CanonicalTerm::Forall(ty, b));
                memo.insert((ptr, d), Arc::clone(&res));
                out.push(res);
            }
            Work::BuildExists(ptr, d, ty) => {
                let b = out.pop().unwrap();
                let res = Arc::new(CanonicalTerm::Exists(ty, b));
                memo.insert((ptr, d), Arc::clone(&res));
                out.push(res);
            }
        }
    }
    Arc::try_unwrap(out.pop().unwrap()).unwrap_or_else(|arc| (*arc).clone())
}
