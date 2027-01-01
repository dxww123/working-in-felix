//! DAG-preserving binder shifts and abbreviation expansion.
use super::*;

/// Remove `amount` consecutive unused binders starting at de Bruijn position
/// `cutoff` (shifting indices `>= cutoff + amount` down by `amount`). Returns
/// `None` if any index in `[cutoff, cutoff + amount)` occurs free, if a binder
/// depth addition overflows `usize`, or if `max_steps` visits are exceeded.
/// Iterative and DAG-memoized on `(ptr, c)` for O(V) safety on shared DAGs.
pub(crate) fn unshift_canonical_dag(
    term: &CanonicalTerm<GlobalId>,
    amount: usize,
    cutoff: usize,
    max_steps: Option<usize>,
) -> Option<CanonicalTerm<GlobalId>> {
    unshift_with_budget(
        term,
        amount,
        cutoff,
        &mut (max_steps.unwrap_or(usize::MAX) as u64),
    )
}

pub(crate) fn unshift_with_budget(
    term: &CanonicalTerm<GlobalId>,
    amount: usize,
    cutoff: usize,
    remaining: &mut u64,
) -> Option<CanonicalTerm<GlobalId>> {
    if amount == 0 {
        return Some(term.clone());
    }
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
    let mut memo: HashMap<(usize, usize), std::sync::Arc<CanonicalTerm<GlobalId>>> = HashMap::new();
    let mut stack = vec![Work::Visit(term, cutoff)];
    let mut out: Vec<std::sync::Arc<CanonicalTerm<GlobalId>>> = Vec::new();
    while let Some(item) = stack.pop() {
        match item {
            Work::Visit(t, c) => {
                *remaining = remaining.checked_sub(1)?;
                let ptr = t as *const CanonicalTerm<GlobalId> as usize;
                if let Some(cached) = memo.get(&(ptr, c)) {
                    out.push(std::sync::Arc::clone(cached));
                    continue;
                }
                match t {
                    CanonicalTerm::Bound(i) => {
                        let upper = c.checked_add(amount)?;
                        if *i >= c && *i < upper {
                            return None;
                        }
                        let shifted = if *i >= upper {
                            CanonicalTerm::Bound(*i - amount)
                        } else {
                            CanonicalTerm::Bound(*i)
                        };
                        let arc = std::sync::Arc::new(shifted);
                        memo.insert((ptr, c), std::sync::Arc::clone(&arc));
                        out.push(arc);
                    }
                    CanonicalTerm::Global(_)
                    | CanonicalTerm::Intrinsic(_)
                    | CanonicalTerm::LogicalSelect(_)
                    | CanonicalTerm::OpaqueInteger(_)
                    | CanonicalTerm::Falsum
                    | CanonicalTerm::Truth => {
                        let arc = std::sync::Arc::new(t.clone());
                        memo.insert((ptr, c), std::sync::Arc::clone(&arc));
                        out.push(arc);
                    }
                    CanonicalTerm::App(f, a) => {
                        stack.push(Work::BuildApp(ptr, c));
                        stack.push(Work::Visit(a, c));
                        stack.push(Work::Visit(f, c));
                    }
                    CanonicalTerm::Lam(ty, b) => {
                        let next = c.checked_add(1)?;
                        stack.push(Work::BuildLam(ptr, c, ty.clone()));
                        stack.push(Work::Visit(b, next));
                    }
                    CanonicalTerm::Not(p) => {
                        stack.push(Work::BuildNot(ptr, c));
                        stack.push(Work::Visit(p, c));
                    }
                    CanonicalTerm::And(l, r) => {
                        stack.push(Work::BuildAnd(ptr, c));
                        stack.push(Work::Visit(r, c));
                        stack.push(Work::Visit(l, c));
                    }
                    CanonicalTerm::Or(l, r) => {
                        stack.push(Work::BuildOr(ptr, c));
                        stack.push(Work::Visit(r, c));
                        stack.push(Work::Visit(l, c));
                    }
                    CanonicalTerm::Imp(l, r) => {
                        stack.push(Work::BuildImp(ptr, c));
                        stack.push(Work::Visit(r, c));
                        stack.push(Work::Visit(l, c));
                    }
                    CanonicalTerm::Eq(ty, l, r) => {
                        stack.push(Work::BuildEq(ptr, c, ty.clone()));
                        stack.push(Work::Visit(r, c));
                        stack.push(Work::Visit(l, c));
                    }
                    CanonicalTerm::Forall(ty, b) => {
                        let next = c.checked_add(1)?;
                        stack.push(Work::BuildForall(ptr, c, ty.clone()));
                        stack.push(Work::Visit(b, next));
                    }
                    CanonicalTerm::Exists(ty, b) => {
                        let next = c.checked_add(1)?;
                        stack.push(Work::BuildExists(ptr, c, ty.clone()));
                        stack.push(Work::Visit(b, next));
                    }
                }
            }
            Work::BuildNot(ptr, c) => {
                let p = out.pop().unwrap();
                let arc = std::sync::Arc::new(CanonicalTerm::Not(p));
                memo.insert((ptr, c), std::sync::Arc::clone(&arc));
                out.push(arc);
            }
            Work::BuildApp(ptr, c) => {
                let a = out.pop().unwrap();
                let f = out.pop().unwrap();
                let arc = std::sync::Arc::new(CanonicalTerm::App(f, a));
                memo.insert((ptr, c), std::sync::Arc::clone(&arc));
                out.push(arc);
            }
            Work::BuildAnd(ptr, c) => {
                let r = out.pop().unwrap();
                let l = out.pop().unwrap();
                let arc = std::sync::Arc::new(CanonicalTerm::And(l, r));
                memo.insert((ptr, c), std::sync::Arc::clone(&arc));
                out.push(arc);
            }
            Work::BuildOr(ptr, c) => {
                let r = out.pop().unwrap();
                let l = out.pop().unwrap();
                let arc = std::sync::Arc::new(CanonicalTerm::Or(l, r));
                memo.insert((ptr, c), std::sync::Arc::clone(&arc));
                out.push(arc);
            }
            Work::BuildImp(ptr, c) => {
                let r = out.pop().unwrap();
                let l = out.pop().unwrap();
                let arc = std::sync::Arc::new(CanonicalTerm::Imp(l, r));
                memo.insert((ptr, c), std::sync::Arc::clone(&arc));
                out.push(arc);
            }
            Work::BuildEq(ptr, c, ty) => {
                let r = out.pop().unwrap();
                let l = out.pop().unwrap();
                let arc = std::sync::Arc::new(CanonicalTerm::Eq(ty, l, r));
                memo.insert((ptr, c), std::sync::Arc::clone(&arc));
                out.push(arc);
            }
            Work::BuildLam(ptr, c, ty) => {
                let b = out.pop().unwrap();
                let arc = std::sync::Arc::new(CanonicalTerm::Lam(ty, b));
                memo.insert((ptr, c), std::sync::Arc::clone(&arc));
                out.push(arc);
            }
            Work::BuildForall(ptr, c, ty) => {
                let b = out.pop().unwrap();
                let arc = std::sync::Arc::new(CanonicalTerm::Forall(ty, b));
                memo.insert((ptr, c), std::sync::Arc::clone(&arc));
                out.push(arc);
            }
            Work::BuildExists(ptr, c, ty) => {
                let b = out.pop().unwrap();
                let arc = std::sync::Arc::new(CanonicalTerm::Exists(ty, b));
                memo.insert((ptr, c), std::sync::Arc::clone(&arc));
                out.push(arc);
            }
        }
    }
    let root = out.pop()?;
    drop(memo);
    Some(std::sync::Arc::try_unwrap(root).unwrap_or_else(|arc| (*arc).clone()))
}

/// Remove an unused outermost binder at de Bruijn position `outer_idx` (shifting
/// any higher indices down by 1). Returns `None` if `outer_idx` occurs free.
/// Iterative and DAG-memoized on `(ptr, target)` for O(V) safety on shared DAGs.
pub fn unshift_unused_binder(
    term: &CanonicalTerm<GlobalId>,
    outer_idx: usize,
) -> Option<CanonicalTerm<GlobalId>> {
    unshift_canonical_dag(term, 1, outer_idx, None)
}

/// Inline FOF-safe `Block::Abbreviation` definitions (`TransparentExpansion`)
/// so abbreviations expand directly into their defining bodies during elaboration.
/// 100% iterative on an explicit heap stack with `Arc` DAG memoization and exact
/// cycle detection (no arbitrary depth or node limit, matching Haskell Felix).
fn term_mentions_any_abbr(
    term: &CanonicalTerm<GlobalId>,
    abbrs: &std::collections::BTreeMap<GlobalId, FrozenCheckedCore<GlobalId>>,
) -> bool {
    let mut stack = vec![term];
    let mut seen: std::collections::HashSet<usize> = std::collections::HashSet::new();
    while let Some(cur) = stack.pop() {
        let ptr = cur as *const CanonicalTerm<GlobalId> as usize;
        if !seen.insert(ptr) {
            continue;
        }
        match cur {
            CanonicalTerm::Global(gid) => {
                if abbrs.contains_key(gid) {
                    return true;
                }
            }
            CanonicalTerm::Not(a)
            | CanonicalTerm::Lam(_, a)
            | CanonicalTerm::Forall(_, a)
            | CanonicalTerm::Exists(_, a) => stack.push(a),
            CanonicalTerm::And(l, r)
            | CanonicalTerm::Or(l, r)
            | CanonicalTerm::Imp(l, r)
            | CanonicalTerm::Eq(_, l, r)
            | CanonicalTerm::App(l, r) => {
                stack.push(l);
                stack.push(r);
            }
            CanonicalTerm::Bound(_)
            | CanonicalTerm::Intrinsic(_)
            | CanonicalTerm::LogicalSelect(_)
            | CanonicalTerm::OpaqueInteger(_)
            | CanonicalTerm::Falsum
            | CanonicalTerm::Truth => {}
        }
    }
    false
}

/// failing closed only if an abbreviation expands cyclically.
pub fn inline_abbreviations(
    term: &CanonicalTerm<GlobalId>,
    abbrs: &std::collections::BTreeMap<GlobalId, FrozenCheckedCore<GlobalId>>,
    _depth: usize,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    if abbrs.is_empty() || !term_mentions_any_abbr(term, abbrs) {
        return Ok(term.clone());
    }
    inline_abbreviations_iter(term, abbrs)
}

pub(crate) fn inline_abbreviations_pub(
    term: &CanonicalTerm<GlobalId>,
    abbrs: &std::collections::BTreeMap<GlobalId, FrozenCheckedCore<GlobalId>>,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    inline_abbreviations(term, abbrs, 0)
}

fn inline_abbreviations_iter(
    term: &CanonicalTerm<GlobalId>,
    abbrs: &std::collections::BTreeMap<GlobalId, FrozenCheckedCore<GlobalId>>,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    use std::sync::Arc;
    enum Work {
        Visit(Arc<CanonicalTerm<GlobalId>>),
        RecordMemo(Arc<CanonicalTerm<GlobalId>>),
        RecordGlobalMemo(GlobalId),
        PopActive(GlobalId),
        BuildNot,
        BuildAnd,
        BuildOr,
        BuildImp,
        BuildEq(CoreType),
        BuildLam(CoreType),
        BuildForall(CoreType),
        BuildExists(CoreType),
        ExpandAbbrApp { gid: GlobalId, arg_count: usize },
        BuildAppSpine { arg_count: usize },
    }
    let mut stack = vec![Work::Visit(Arc::new(term.clone()))];
    let mut out: Vec<Arc<CanonicalTerm<GlobalId>>> = Vec::new();
    let mut active_abbrs: Vec<GlobalId> = Vec::new();
    // Pin both original Arc and output Arc in `memo` so pointer addresses remain unique
    // for the entire call (zero ABA risk) while preserving O(V) DAG sharing.
    type AbbrMemoEntry = (Arc<CanonicalTerm<GlobalId>>, Arc<CanonicalTerm<GlobalId>>);
    let mut memo: HashMap<usize, AbbrMemoEntry> = HashMap::new();
    let mut global_memo: HashMap<GlobalId, Arc<CanonicalTerm<GlobalId>>> = HashMap::new();
    while let Some(item) = stack.pop() {
        match item {
            Work::PopActive(gid) => {
                let popped = active_abbrs.pop();
                debug_assert_eq!(popped, Some(gid));
            }
            Work::RecordGlobalMemo(gid) => {
                if let Some(res) = out.last() {
                    global_memo.insert(gid, Arc::clone(res));
                }
            }
            Work::RecordMemo(orig) => {
                if let Some(res) = out.last() {
                    let key = Arc::as_ptr(&orig) as usize;
                    memo.insert(key, (orig, Arc::clone(res)));
                    // The output of abbreviation expansion contains no remaining keys
                    // from `abbrs`, so recording it as a fixed point guarantees already-
                    // expanded argument DAGs are never re-walked after beta substitution.
                    let res_key = Arc::as_ptr(res) as usize;
                    memo.entry(res_key)
                        .or_insert_with(|| (Arc::clone(res), Arc::clone(res)));
                }
            }
            Work::Visit(cur) => {
                let key = Arc::as_ptr(&cur) as usize;
                if let Some((_, cached)) = memo.get(&key) {
                    out.push(Arc::clone(cached));
                    continue;
                }
                match cur.as_ref() {
                    CanonicalTerm::Bound(_)
                    | CanonicalTerm::Intrinsic(_)
                    | CanonicalTerm::LogicalSelect(_)
                    | CanonicalTerm::OpaqueInteger(_)
                    | CanonicalTerm::Falsum
                    | CanonicalTerm::Truth => out.push(cur),
                    CanonicalTerm::Global(gid) => {
                        if let Some(def) = abbrs.get(gid) {
                            if let Some(cached) = global_memo.get(gid) {
                                out.push(Arc::clone(cached));
                            } else {
                                if active_abbrs.contains(gid) {
                                    return Err(ElaborationError::UnsupportedSyntax(
                                        "cyclic abbreviation expansion detected".into(),
                                    ));
                                }
                                active_abbrs.push(*gid);
                                stack.push(Work::RecordMemo(Arc::clone(&cur)));
                                stack.push(Work::RecordGlobalMemo(*gid));
                                stack.push(Work::PopActive(*gid));
                                stack.push(Work::Visit(Arc::new(def.term().clone())));
                            }
                        } else {
                            out.push(cur);
                        }
                    }
                    CanonicalTerm::Not(p) => {
                        stack.push(Work::RecordMemo(Arc::clone(&cur)));
                        stack.push(Work::BuildNot);
                        stack.push(Work::Visit(Arc::clone(p)));
                    }
                    CanonicalTerm::And(l, r) => {
                        stack.push(Work::RecordMemo(Arc::clone(&cur)));
                        stack.push(Work::BuildAnd);
                        stack.push(Work::Visit(Arc::clone(r)));
                        stack.push(Work::Visit(Arc::clone(l)));
                    }
                    CanonicalTerm::Or(l, r) => {
                        stack.push(Work::RecordMemo(Arc::clone(&cur)));
                        stack.push(Work::BuildOr);
                        stack.push(Work::Visit(Arc::clone(r)));
                        stack.push(Work::Visit(Arc::clone(l)));
                    }
                    CanonicalTerm::Imp(l, r) => {
                        stack.push(Work::RecordMemo(Arc::clone(&cur)));
                        stack.push(Work::BuildImp);
                        stack.push(Work::Visit(Arc::clone(r)));
                        stack.push(Work::Visit(Arc::clone(l)));
                    }
                    CanonicalTerm::Eq(ty, l, r) => {
                        stack.push(Work::RecordMemo(Arc::clone(&cur)));
                        stack.push(Work::BuildEq(ty.clone()));
                        stack.push(Work::Visit(Arc::clone(r)));
                        stack.push(Work::Visit(Arc::clone(l)));
                    }
                    CanonicalTerm::Lam(ty, b) => {
                        stack.push(Work::RecordMemo(Arc::clone(&cur)));
                        stack.push(Work::BuildLam(ty.clone()));
                        stack.push(Work::Visit(Arc::clone(b)));
                    }
                    CanonicalTerm::Forall(ty, b) => {
                        stack.push(Work::RecordMemo(Arc::clone(&cur)));
                        stack.push(Work::BuildForall(ty.clone()));
                        stack.push(Work::Visit(Arc::clone(b)));
                    }
                    CanonicalTerm::Exists(ty, b) => {
                        stack.push(Work::RecordMemo(Arc::clone(&cur)));
                        stack.push(Work::BuildExists(ty.clone()));
                        stack.push(Work::Visit(Arc::clone(b)));
                    }
                    CanonicalTerm::App(f, a) => {
                        let mut raw_args = vec![Arc::clone(a)];
                        let mut head = Arc::clone(f);
                        while let CanonicalTerm::App(inner_f, inner_a) = head.as_ref() {
                            raw_args.push(Arc::clone(inner_a));
                            head = Arc::clone(inner_f);
                        }
                        let arg_count = raw_args.len();
                        stack.push(Work::RecordMemo(Arc::clone(&cur)));
                        if let CanonicalTerm::Global(gid) = head.as_ref() {
                            if abbrs.contains_key(gid) {
                                stack.push(Work::ExpandAbbrApp {
                                    gid: *gid,
                                    arg_count,
                                });
                                // `raw_args` is currently right-to-left; pushing in that order
                                // evaluates left-to-right so `out` holds `[a_0, ..., a_{k-1}]`.
                                for a_term in raw_args {
                                    stack.push(Work::Visit(a_term));
                                }
                                continue;
                            }
                        }
                        stack.push(Work::BuildAppSpine { arg_count });
                        for a_term in raw_args {
                            stack.push(Work::Visit(a_term));
                        }
                        stack.push(Work::Visit(head));
                    }
                }
            }
            Work::ExpandAbbrApp { gid, arg_count } => {
                if active_abbrs.contains(&gid) {
                    return Err(ElaborationError::UnsupportedSyntax(
                        "cyclic abbreviation expansion detected".into(),
                    ));
                }
                let start = out.len().saturating_sub(arg_count);
                let args: Vec<Arc<CanonicalTerm<GlobalId>>> = out.drain(start..).collect();
                let def = abbrs.get(&gid).expect("abbreviation key checked");
                // Bound beta reduction strictly to `def`'s own outer lambda arity (`R12-G3-6`)
                // so lambdas originating from `args` are never over-reduced before type checking.
                let mut def_lam_arity = 0usize;
                let mut probe = def.term();
                while let CanonicalTerm::Lam(_, body) = probe {
                    def_lam_arity += 1;
                    probe = body.as_ref();
                }
                let reduce_limit = args.len().min(def_lam_arity);
                let mut expanded = def.term().clone();
                let mut idx = 0usize;
                while idx < reduce_limit {
                    if let CanonicalTerm::Lam(_, body) = &expanded {
                        expanded = felix_core::instantiate_canonical_at(0, &args[idx], body);
                        idx += 1;
                    } else {
                        break;
                    }
                }
                for leftover in &args[idx..] {
                    expanded = CanonicalTerm::App(Arc::new(expanded), Arc::clone(leftover));
                }
                active_abbrs.push(gid);
                stack.push(Work::PopActive(gid));
                stack.push(Work::Visit(Arc::new(expanded)));
            }
            Work::BuildAppSpine { arg_count } => {
                let start = out.len().saturating_sub(arg_count);
                let args: Vec<Arc<CanonicalTerm<GlobalId>>> = out.drain(start..).collect();
                let mut acc = out.pop().unwrap();
                for arg in args {
                    acc = Arc::new(CanonicalTerm::App(acc, arg));
                }
                out.push(acc);
            }
            Work::BuildNot => {
                let p = out.pop().unwrap();
                out.push(Arc::new(CanonicalTerm::Not(p)));
            }
            Work::BuildAnd => {
                let r = out.pop().unwrap();
                let l = out.pop().unwrap();
                out.push(Arc::new(CanonicalTerm::And(l, r)));
            }
            Work::BuildOr => {
                let r = out.pop().unwrap();
                let l = out.pop().unwrap();
                out.push(Arc::new(CanonicalTerm::Or(l, r)));
            }
            Work::BuildImp => {
                let r = out.pop().unwrap();
                let l = out.pop().unwrap();
                out.push(Arc::new(CanonicalTerm::Imp(l, r)));
            }
            Work::BuildEq(ty) => {
                let r = out.pop().unwrap();
                let l = out.pop().unwrap();
                out.push(Arc::new(CanonicalTerm::Eq(ty, l, r)));
            }
            Work::BuildLam(ty) => {
                let b = out.pop().unwrap();
                out.push(Arc::new(CanonicalTerm::Lam(ty, b)));
            }
            Work::BuildForall(ty) => {
                let b = out.pop().unwrap();
                out.push(Arc::new(CanonicalTerm::Forall(ty, b)));
            }
            Work::BuildExists(ty) => {
                let b = out.pop().unwrap();
                out.push(Arc::new(CanonicalTerm::Exists(ty, b)));
            }
        }
    }
    let root = out.pop().unwrap();
    Ok((*root).clone())
}
