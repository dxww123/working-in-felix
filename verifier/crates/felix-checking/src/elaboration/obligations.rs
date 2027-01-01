//! Recursive formation and relational replacement obligations.
use super::*;

/// Collected relational-replacement functionality obligations `(scope_binder_tys, func_prop)`.
pub type RelationalObligation = (Vec<CoreType>, CanonicalTerm<GlobalId>);

/// Contextual structure-field requirements (`field_symbol -> nominal FieldKey`)
/// recorded for contextual `Block::Abbreviation` declarations (`Felix.Checking.Elaboration`).
pub type ContextualRequirements = std::collections::BTreeMap<String, FieldKey>;

/// Formation contract for a checked `Block::RecursiveDefinition` head `F(p_1, ..., p_k, x)`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RecursivePrecondition {
    /// Total arity (`param_count + 1`).
    pub arity: usize,
    /// Required propositions closed over `[p_0, ..., p_{k-1}, x]` (`x` is `Bound(0)`,
    /// `p_0` is `Bound(arity - 1)`), starting with `x ∈ carrier(p_0, ..., p_{k-1})`
    /// followed by any recursive header assumptions.
    pub requirements: Vec<CanonicalTerm<GlobalId>>,
}

/// A deferred recursion formation requirement collected at a call site during elaboration.
#[derive(Clone, Debug)]
pub struct PendingRecursionPrecondition {
    /// Ambient binder types (outer-first) in scope at the call site.
    pub binder_types: Vec<CoreType>,
    /// Active local guards shifted to `binder_types.len()` depth.
    pub guards: Vec<CanonicalTerm<GlobalId>>,
    /// Instantiated formation requirement at `binder_types.len()` depth.
    pub requirement: CanonicalTerm<GlobalId>,
    /// Display name of the called recursive or contracted symbol.
    pub symbol: String,
    /// `true` for non-recursive hosted `Defn` call-site formation contracts (`G6-B24`,
    /// Haskell `Elaboration.hs:10062`), discharged strictly via `Notion` (zero `Obvious`,
    /// zero ATP); `false` for `Block::RecursiveDefinition` soundness contracts.
    pub is_formation_contract: bool,
}

/// Simultaneously substitute `args` (outer-first, each at ambient scope depth) into a
/// closed template `term` with `args.len()` binders (`Bound(args.len() - 1 - i) -> args[i]`).
/// Iterative and DAG-memoized on `(ptr, depth)` so shared DAGs (e.g. `ExclusiveOr`)
/// stay O(V) and never overflow the call stack.
fn subst_closed_template(
    term: &CanonicalTerm<GlobalId>,
    args: &[CanonicalTerm<GlobalId>],
    init_depth: usize,
) -> CanonicalTerm<GlobalId> {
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
    let mut stack = vec![Work::Visit(term, init_depth)];
    let mut out: Vec<std::sync::Arc<CanonicalTerm<GlobalId>>> = Vec::new();
    while let Some(item) = stack.pop() {
        match item {
            Work::Visit(cur, depth) => {
                let ptr = cur as *const CanonicalTerm<GlobalId> as usize;
                if let Some(cached) = memo.get(&(ptr, depth)) {
                    out.push(std::sync::Arc::clone(cached));
                    continue;
                }
                match cur {
                    CanonicalTerm::Bound(idx) => {
                        let res = if *idx < depth {
                            CanonicalTerm::Bound(*idx)
                        } else {
                            let outer = *idx - depth;
                            if outer < args.len() {
                                let arg = &args[args.len() - 1 - outer];
                                if depth == 0 {
                                    arg.clone()
                                } else {
                                    felix_core::shift_canonical(depth, 0, arg)
                                }
                            } else {
                                CanonicalTerm::Bound(*idx)
                            }
                        };
                        let arc = std::sync::Arc::new(res);
                        memo.insert((ptr, depth), std::sync::Arc::clone(&arc));
                        out.push(arc);
                    }
                    CanonicalTerm::Global(_)
                    | CanonicalTerm::Intrinsic(_)
                    | CanonicalTerm::LogicalSelect(_)
                    | CanonicalTerm::OpaqueInteger(_)
                    | CanonicalTerm::Falsum
                    | CanonicalTerm::Truth => {
                        let arc = std::sync::Arc::new(cur.clone());
                        memo.insert((ptr, depth), std::sync::Arc::clone(&arc));
                        out.push(arc);
                    }
                    CanonicalTerm::App(f, a) => {
                        stack.push(Work::BuildApp(ptr, depth));
                        stack.push(Work::Visit(a, depth));
                        stack.push(Work::Visit(f, depth));
                    }
                    CanonicalTerm::Lam(ty, b) => {
                        stack.push(Work::BuildLam(ptr, depth, ty.clone()));
                        stack.push(Work::Visit(b, depth + 1));
                    }
                    CanonicalTerm::Not(p) => {
                        stack.push(Work::BuildNot(ptr, depth));
                        stack.push(Work::Visit(p, depth));
                    }
                    CanonicalTerm::And(l, r) => {
                        stack.push(Work::BuildAnd(ptr, depth));
                        stack.push(Work::Visit(r, depth));
                        stack.push(Work::Visit(l, depth));
                    }
                    CanonicalTerm::Or(l, r) => {
                        stack.push(Work::BuildOr(ptr, depth));
                        stack.push(Work::Visit(r, depth));
                        stack.push(Work::Visit(l, depth));
                    }
                    CanonicalTerm::Imp(l, r) => {
                        stack.push(Work::BuildImp(ptr, depth));
                        stack.push(Work::Visit(r, depth));
                        stack.push(Work::Visit(l, depth));
                    }
                    CanonicalTerm::Eq(ty, l, r) => {
                        stack.push(Work::BuildEq(ptr, depth, ty.clone()));
                        stack.push(Work::Visit(r, depth));
                        stack.push(Work::Visit(l, depth));
                    }
                    CanonicalTerm::Forall(ty, b) => {
                        stack.push(Work::BuildForall(ptr, depth, ty.clone()));
                        stack.push(Work::Visit(b, depth + 1));
                    }
                    CanonicalTerm::Exists(ty, b) => {
                        stack.push(Work::BuildExists(ptr, depth, ty.clone()));
                        stack.push(Work::Visit(b, depth + 1));
                    }
                }
            }
            Work::BuildNot(ptr, depth) => {
                let p = out.pop().unwrap();
                let arc = std::sync::Arc::new(CanonicalTerm::Not(p));
                memo.insert((ptr, depth), std::sync::Arc::clone(&arc));
                out.push(arc);
            }
            Work::BuildApp(ptr, depth) => {
                let a = out.pop().unwrap();
                let f = out.pop().unwrap();
                let arc = std::sync::Arc::new(CanonicalTerm::App(f, a));
                memo.insert((ptr, depth), std::sync::Arc::clone(&arc));
                out.push(arc);
            }
            Work::BuildAnd(ptr, depth) => {
                let r = out.pop().unwrap();
                let l = out.pop().unwrap();
                let arc = std::sync::Arc::new(CanonicalTerm::And(l, r));
                memo.insert((ptr, depth), std::sync::Arc::clone(&arc));
                out.push(arc);
            }
            Work::BuildOr(ptr, depth) => {
                let r = out.pop().unwrap();
                let l = out.pop().unwrap();
                let arc = std::sync::Arc::new(CanonicalTerm::Or(l, r));
                memo.insert((ptr, depth), std::sync::Arc::clone(&arc));
                out.push(arc);
            }
            Work::BuildImp(ptr, depth) => {
                let r = out.pop().unwrap();
                let l = out.pop().unwrap();
                let arc = std::sync::Arc::new(CanonicalTerm::Imp(l, r));
                memo.insert((ptr, depth), std::sync::Arc::clone(&arc));
                out.push(arc);
            }
            Work::BuildEq(ptr, depth, ty) => {
                let r = out.pop().unwrap();
                let l = out.pop().unwrap();
                let arc = std::sync::Arc::new(CanonicalTerm::Eq(ty, l, r));
                memo.insert((ptr, depth), std::sync::Arc::clone(&arc));
                out.push(arc);
            }
            Work::BuildLam(ptr, depth, ty) => {
                let b = out.pop().unwrap();
                let arc = std::sync::Arc::new(CanonicalTerm::Lam(ty, b));
                memo.insert((ptr, depth), std::sync::Arc::clone(&arc));
                out.push(arc);
            }
            Work::BuildForall(ptr, depth, ty) => {
                let b = out.pop().unwrap();
                let arc = std::sync::Arc::new(CanonicalTerm::Forall(ty, b));
                memo.insert((ptr, depth), std::sync::Arc::clone(&arc));
                out.push(arc);
            }
            Work::BuildExists(ptr, depth, ty) => {
                let b = out.pop().unwrap();
                let arc = std::sync::Arc::new(CanonicalTerm::Exists(ty, b));
                memo.insert((ptr, depth), std::sync::Arc::clone(&arc));
                out.push(arc);
            }
        }
    }
    let root = out.pop().unwrap();
    (*root).clone()
}

pub(crate) fn flatten_conjunction_leaves_iter(
    root: CanonicalTerm<GlobalId>,
    out: &mut Vec<CanonicalTerm<GlobalId>>,
) {
    let mut stack = vec![root];
    let mut seen: Option<std::collections::HashSet<CanonicalTerm<GlobalId>>> = None;
    let mut steps = 0usize;
    while let Some(cur) = stack.pop() {
        steps += 1;
        if steps > 32
            && !seen
                .get_or_insert_with(std::collections::HashSet::new)
                .insert(cur.clone())
        {
            continue;
        }
        match cur {
            CanonicalTerm::Truth => {}
            CanonicalTerm::And(ref l, ref r) => {
                let rc = (**r).clone();
                let lc = (**l).clone();
                stack.push(rc);
                stack.push(lc);
            }
            leaf => out.push(leaf),
        }
    }
}

pub(super) fn record_recursive_preconditions(
    gid: GlobalId,
    symbol: &str,
    elab_args: &[CanonicalTerm<GlobalId>],
    scope: &ElaborationScope,
    env: ElaborationEnv<'_>,
) -> Result<(), ElaborationError> {
    let Some(pending) = env.pending_recursion_preconditions else {
        return Ok(());
    };
    let (prec, is_formation_contract) =
        if let Some(p) = env.recursive_preconditions.and_then(|m| m.get(&gid)) {
            (p, false)
        } else if let Some(p) = env.formation_contracts.and_then(|m| m.get(&gid)) {
            (p, true)
        } else {
            return Ok(());
        };
    if elab_args.len() < prec.arity {
        return Ok(());
    }
    let prefix_args = &elab_args[..prec.arity];
    let binder_types = scope.binder_types();
    let mut guards = Vec::new();
    for g in scope.current_guards_shifted() {
        let inlined = if let Some(abbrs) = env.abbreviations {
            inline_abbreviations(&g, abbrs, 0)?
        } else {
            g
        };
        guards.push(inlined);
    }
    let mut out = pending.borrow_mut();
    for req in &prec.requirements {
        let mut inst = subst_closed_template(req, prefix_args, 0);
        if let Some(abbrs) = env.abbreviations {
            inst = inline_abbreviations(&inst, abbrs, 0)?;
        }
        if is_formation_contract {
            let mut leaves = Vec::new();
            flatten_conjunction_leaves_iter(inst, &mut leaves);
            for leaf in leaves {
                out.push(PendingRecursionPrecondition {
                    binder_types: binder_types.clone(),
                    guards: guards.clone(),
                    requirement: leaf,
                    symbol: symbol.to_string(),
                    is_formation_contract: true,
                });
            }
        } else {
            out.push(PendingRecursionPrecondition {
                binder_types: binder_types.clone(),
                guards: guards.clone(),
                requirement: inst,
                symbol: symbol.to_string(),
                is_formation_contract: false,
            });
        }
    }
    Ok(())
}
