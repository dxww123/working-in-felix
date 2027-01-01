//! Canonical formula discrimination keys, iterative DAG-safe term helpers,
//! and `GoalPlan` / `GoalOperation` (`Felix.Checking.Notion.Goal`, `FormulaIndex`).

use std::collections::{BTreeSet, HashSet};

use felix_core::{CanonicalTerm, CoreIntrinsicTag, CoreType};

use crate::identity::GlobalId;

/// Head global symbol key of a positive global predicate atom (public API compatibility).
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct NotionHeadKey(pub GlobalId);

/// Branch selector inside a conjunctive conclusion (`Felix.Checking.Elimination.ConjunctionPath`).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum ConjunctionSide {
    Left,
    Right,
}

pub type ConjunctionPath = Vec<ConjunctionSide>;

/// 8-variant polarity-aware atomic head discriminator mirroring Haskell `AtomSignature`.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum RichHeadKey {
    PosGlobal(GlobalId),
    NegGlobal(GlobalId),
    PosExactStruct(GlobalId),
    NegExactStruct(GlobalId),
    PosMember(GlobalId),
    PosMemberWildcard,
    NegMember(GlobalId),
    NegMemberWildcard,
}

/// Coarse outer-shape discriminator for `WholeConclusion` rules and scoped hypotheses.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum ResidualShape {
    Truth,
    Falsum,
    EqSet,
    EqProp,
    EqOther,
    And,
    Or,
    Imp,
    ForallSet,
    ForallOther,
    ExistsSet,
    ExistsOther,
    NotEqSet,
    NotMember,
    NotGlobal(GlobalId),
    NotOther,
    MemberTarget(GlobalId),
    MemberWildcard,
    Global(GlobalId),
    Other,
}

/// Structural proof operation for a `by notion` goal (`Felix.Checking.Notion.Goal.GoalOperation`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum GoalOperation<'a> {
    Exact,
    Atomic(RichHeadKey),
    Truth,
    Equality(&'a CanonicalTerm<GlobalId>, &'a CanonicalTerm<GlobalId>),
    Conjunction(&'a CanonicalTerm<GlobalId>, &'a CanonicalTerm<GlobalId>),
    Disjunction(&'a CanonicalTerm<GlobalId>, &'a CanonicalTerm<GlobalId>),
    Implication(&'a CanonicalTerm<GlobalId>, &'a CanonicalTerm<GlobalId>),
    Biconditional(&'a CanonicalTerm<GlobalId>, &'a CanonicalTerm<GlobalId>),
    Universal(&'a CoreType, &'a CanonicalTerm<GlobalId>),
    Existential(&'a CoreType, &'a CanonicalTerm<GlobalId>),
}

/// Classify the top-level structural operation of `formula` (`Notion/Goal.hs:53-78`).
pub fn classify_goal_operation(formula: &CanonicalTerm<GlobalId>) -> GoalOperation<'_> {
    if let Some(key) = rich_head_of(formula) {
        return GoalOperation::Atomic(key);
    }
    match formula {
        CanonicalTerm::Truth => GoalOperation::Truth,
        CanonicalTerm::Eq(CoreType::Set, l, r) => GoalOperation::Equality(l.as_ref(), r.as_ref()),
        CanonicalTerm::Eq(CoreType::Prop, l, r) => {
            GoalOperation::Biconditional(l.as_ref(), r.as_ref())
        }
        CanonicalTerm::And(l, r) => GoalOperation::Conjunction(l.as_ref(), r.as_ref()),
        CanonicalTerm::Or(l, r) => GoalOperation::Disjunction(l.as_ref(), r.as_ref()),
        CanonicalTerm::Imp(l, r) => GoalOperation::Implication(l.as_ref(), r.as_ref()),
        CanonicalTerm::Forall(ty @ CoreType::Set, body) => {
            GoalOperation::Universal(ty, body.as_ref())
        }
        CanonicalTerm::Exists(ty @ CoreType::Set, body) => {
            GoalOperation::Existential(ty, body.as_ref())
        }
        _ => GoalOperation::Exact,
    }
}

/// Exact Haskell `goalPositive` (`Felix/Checking/Notion/Goal.hs:81-91`, `R14-G6-P2-5`):
/// iterative and DAG-memoized by pointer.
pub fn is_goal_positive(root: &CanonicalTerm<GlobalId>) -> bool {
    let mut stack = vec![root];
    let mut seen: Option<HashSet<usize>> = None;
    let mut steps = 0usize;
    while let Some(cur) = stack.pop() {
        steps += 1;
        if steps > 32
            && !seen
                .get_or_insert_with(HashSet::new)
                .insert(cur as *const CanonicalTerm<GlobalId> as usize)
        {
            continue;
        }
        match classify_goal_operation(cur) {
            GoalOperation::Atomic(_) | GoalOperation::Truth | GoalOperation::Equality(_, _) => {}
            GoalOperation::Conjunction(l, r) | GoalOperation::Disjunction(l, r) => {
                stack.push(r);
                stack.push(l);
            }
            GoalOperation::Existential(CoreType::Set, body) => stack.push(body),
            GoalOperation::Exact
            | GoalOperation::Implication(_, _)
            | GoalOperation::Biconditional(_, _)
            | GoalOperation::Universal(_, _)
            | GoalOperation::Existential(_, _) => return false,
        }
    }
    true
}

/// Extract the head global symbol of a ground notion formula (e.g. `P(t1, ..., tk)`).
pub fn notion_head_of(term: &CanonicalTerm<GlobalId>) -> Option<NotionHeadKey> {
    let (head, _) = term.application_spine();
    match head {
        CanonicalTerm::Global(id) => Some(NotionHeadKey(*id)),
        _ => None,
    }
}

/// Split `elem ∈ set_term` into `(elem, set_term)`.
#[inline]
pub fn member_parts(
    term: &CanonicalTerm<GlobalId>,
) -> Option<(&CanonicalTerm<GlobalId>, &CanonicalTerm<GlobalId>)> {
    if let CanonicalTerm::App(lhs, set_term) = term {
        if let CanonicalTerm::App(intr, elem) = lhs.as_ref() {
            if **intr == CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member) {
                return Some((elem.as_ref(), set_term.as_ref()));
            }
        }
    }
    None
}

/// If `term` is `elem ∈ set_term`, return `Some(Some(gid))` when `set_term` is headed
/// by global `gid`, or `Some(None)` for variable/intrinsic/compound targets.
pub fn member_target_class(term: &CanonicalTerm<GlobalId>) -> Option<Option<GlobalId>> {
    let (_, set_term) = member_parts(term)?;
    match set_term.application_spine().0 {
        CanonicalTerm::Global(gid) => Some(Some(*gid)),
        _ => Some(None),
    }
}

/// Split ordered pair `(left, right)` (`OrderedPair left right`).
#[inline]
pub fn ordered_pair_parts(
    term: &CanonicalTerm<GlobalId>,
) -> Option<(&CanonicalTerm<GlobalId>, &CanonicalTerm<GlobalId>)> {
    if let CanonicalTerm::App(lhs, right) = term {
        if let CanonicalTerm::App(intr, left) = lhs.as_ref() {
            if **intr == CanonicalTerm::Intrinsic(CoreIntrinsicTag::OrderedPair) {
                return Some((left.as_ref(), right.as_ref()));
            }
        }
    }
    None
}

/// Extract the atomic `RichHeadKey` for global predicate applications, set memberships,
/// exact structure shapes, and direct negations thereof.
/// Returns `None` for non-atomic ("whole") formulas (`Eq`, `And`, `Or`, `Imp`, `Forall`,
/// `Exists`, `Truth`, `Falsum`, `¬(a = b)`, `¬(∃x. ...)`, etc.).
pub fn rich_head_of(term: &CanonicalTerm<GlobalId>) -> Option<RichHeadKey> {
    if let Some((_, selectors)) = crate::record_proofs::recognize_record_exact_global_shape(term) {
        let key_gid = selectors.first().copied().unwrap_or(GlobalId(0));
        return Some(RichHeadKey::PosExactStruct(key_gid));
    }
    if let CanonicalTerm::Not(inner) = term {
        let inner = inner.as_ref();
        if let Some((_, selectors)) =
            crate::record_proofs::recognize_record_exact_global_shape(inner)
        {
            let key_gid = selectors.first().copied().unwrap_or(GlobalId(0));
            return Some(RichHeadKey::NegExactStruct(key_gid));
        }
        if let Some(h) = notion_head_of(inner) {
            return Some(RichHeadKey::NegGlobal(h.0));
        }
        if let Some(mc) = member_target_class(inner) {
            return Some(match mc {
                Some(gid) => RichHeadKey::NegMember(gid),
                None => RichHeadKey::NegMemberWildcard,
            });
        }
        return None;
    }
    if let Some(h) = notion_head_of(term) {
        return Some(RichHeadKey::PosGlobal(h.0));
    }
    if let Some(mc) = member_target_class(term) {
        return Some(match mc {
            Some(gid) => RichHeadKey::PosMember(gid),
            None => RichHeadKey::PosMemberWildcard,
        });
    }
    None
}

/// True iff `term` is an atomic notion formula eligible for supplied-equality transport
/// (non-atomic whole formulas like `∃x. x ∈ A` are strictly excluded, matching Haskell
/// `notion-whole-transport-abbreviation.tex` and `notion-whole-transport-expansion.tex`).
#[inline]
pub fn is_atomic_notion_formula(term: &CanonicalTerm<GlobalId>) -> bool {
    rich_head_of(term).is_some()
}

/// Compute the coarse `ResidualShape` discriminator for `term`.
pub fn residual_shape_of(term: &CanonicalTerm<GlobalId>) -> ResidualShape {
    match term {
        CanonicalTerm::Truth => ResidualShape::Truth,
        CanonicalTerm::Falsum => ResidualShape::Falsum,
        CanonicalTerm::Eq(CoreType::Set, _, _) => ResidualShape::EqSet,
        CanonicalTerm::Eq(CoreType::Prop, _, _) => ResidualShape::EqProp,
        CanonicalTerm::Eq(_, _, _) => ResidualShape::EqOther,
        CanonicalTerm::And(_, _) => ResidualShape::And,
        CanonicalTerm::Or(_, _) => ResidualShape::Or,
        CanonicalTerm::Imp(_, _) => ResidualShape::Imp,
        CanonicalTerm::Forall(CoreType::Set, _) => ResidualShape::ForallSet,
        CanonicalTerm::Forall(_, _) => ResidualShape::ForallOther,
        CanonicalTerm::Exists(CoreType::Set, _) => ResidualShape::ExistsSet,
        CanonicalTerm::Exists(_, _) => ResidualShape::ExistsOther,
        CanonicalTerm::Not(inner) => match inner.as_ref() {
            CanonicalTerm::Eq(CoreType::Set, _, _) => ResidualShape::NotEqSet,
            other => {
                if member_parts(other).is_some() {
                    ResidualShape::NotMember
                } else if let Some(h) = notion_head_of(other) {
                    ResidualShape::NotGlobal(h.0)
                } else {
                    ResidualShape::NotOther
                }
            }
        },
        other => {
            if let Some(mc) = member_target_class(other) {
                match mc {
                    Some(gid) => ResidualShape::MemberTarget(gid),
                    None => ResidualShape::MemberWildcard,
                }
            } else if let Some(h) = notion_head_of(other) {
                ResidualShape::Global(h.0)
            } else {
                ResidualShape::Other
            }
        }
    }
}

/// Most conversion candidates are small. Limit *visits* as well as stack
/// depth so even a shallow, heavily shared DAG cannot make this exponential.
/// Reaching either bound delegates the original query to the memoized walk.
pub(crate) fn contains_lambda(term: &CanonicalTerm<GlobalId>) -> bool {
    use CanonicalTerm::*;
    let mut pending = [term; 16];
    let mut depth = 0;
    let mut cur = term;
    for _ in 0..64 {
        match cur {
            Lam(_, _) => return true,
            App(l, r) | And(l, r) | Or(l, r) | Imp(l, r) | Eq(_, l, r) => {
                let Some(slot) = pending.get_mut(depth) else {
                    break;
                };
                *slot = r;
                depth += 1;
                cur = l;
            }
            Not(p) | Forall(_, p) | Exists(_, p) => cur = p,
            Bound(_) | Global(_) | Intrinsic(_) | LogicalSelect(_) | OpaqueInteger(_) | Falsum
            | Truth => {
                if depth == 0 {
                    return false;
                }
                depth -= 1;
                cur = pending[depth];
            }
        }
    }
    contains_lambda_dag(term)
}

fn contains_lambda_dag(term: &CanonicalTerm<GlobalId>) -> bool {
    let mut stack = vec![term];
    let mut seen: HashSet<usize> = HashSet::new();
    while let Some(cur) = stack.pop() {
        let ptr = cur as *const CanonicalTerm<GlobalId> as usize;
        if !seen.insert(ptr) {
            continue;
        }
        match cur {
            CanonicalTerm::Lam(_, _) => return true,
            CanonicalTerm::App(f, a)
            | CanonicalTerm::And(f, a)
            | CanonicalTerm::Or(f, a)
            | CanonicalTerm::Imp(f, a)
            | CanonicalTerm::Eq(_, f, a) => {
                stack.push(a.as_ref());
                stack.push(f.as_ref());
            }
            CanonicalTerm::Not(p) | CanonicalTerm::Forall(_, p) | CanonicalTerm::Exists(_, p) => {
                stack.push(p.as_ref());
            }
            CanonicalTerm::Bound(_)
            | CanonicalTerm::Global(_)
            | CanonicalTerm::Intrinsic(_)
            | CanonicalTerm::LogicalSelect(_)
            | CanonicalTerm::OpaqueInteger(_)
            | CanonicalTerm::Falsum
            | CanonicalTerm::Truth => {}
        }
    }
    false
}

/// Iterative, DAG-memoized collection of free de Bruijn indices `< arity` (measured at depth 0
/// of `term`), converted to outer-first binder slot numbers `arity - 1 - idx`.
pub fn collect_outer_binder_slots(
    term: &CanonicalTerm<GlobalId>,
    arity: usize,
    out: &mut BTreeSet<usize>,
) {
    if arity == 0 {
        return;
    }
    let mut stack: Vec<(&CanonicalTerm<GlobalId>, usize)> = vec![(term, 0)];
    let mut seen: HashSet<(usize, usize)> = HashSet::new();
    while let Some((cur, depth)) = stack.pop() {
        let key = (cur as *const CanonicalTerm<GlobalId> as usize, depth);
        if !seen.insert(key) {
            continue;
        }
        match cur {
            CanonicalTerm::Bound(ix) => {
                if *ix >= depth {
                    let rel = *ix - depth;
                    if rel < arity {
                        out.insert(arity - 1 - rel);
                    }
                }
            }
            CanonicalTerm::App(f, a)
            | CanonicalTerm::And(f, a)
            | CanonicalTerm::Or(f, a)
            | CanonicalTerm::Imp(f, a)
            | CanonicalTerm::Eq(_, f, a) => {
                stack.push((a.as_ref(), depth));
                stack.push((f.as_ref(), depth));
            }
            CanonicalTerm::Not(p) => stack.push((p.as_ref(), depth)),
            CanonicalTerm::Lam(_, b)
            | CanonicalTerm::Forall(_, b)
            | CanonicalTerm::Exists(_, b) => {
                stack.push((b.as_ref(), depth + 1));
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

/// Iterative flattening of top-level `And` conjuncts with their `ConjunctionPath`,
/// keeping `recognize_record_exact_global_shape` leaves intact BEFORE splitting `And`.
pub fn split_conclusion_branches(
    root: &CanonicalTerm<GlobalId>,
) -> Vec<(ConjunctionPath, CanonicalTerm<GlobalId>)> {
    let mut out = Vec::new();
    let mut stack: Vec<(ConjunctionPath, &CanonicalTerm<GlobalId>)> = vec![(Vec::new(), root)];
    let mut seen: HashSet<usize> = HashSet::new();
    while let Some((path, cur)) = stack.pop() {
        if !seen.insert(cur as *const CanonicalTerm<GlobalId> as usize) {
            continue;
        }
        if crate::record_proofs::recognize_record_exact_global_shape(cur).is_some() {
            out.push((path, cur.clone()));
            continue;
        }
        if let CanonicalTerm::And(l, r) = cur {
            let mut rp = path.clone();
            rp.push(ConjunctionSide::Right);
            stack.push((rp, r.as_ref()));
            let mut lp = path;
            lp.push(ConjunctionSide::Left);
            stack.push((lp, l.as_ref()));
        } else {
            out.push((path, cur.clone()));
        }
    }
    out
}

/// Iterative check that a term does not reference any variable with index `>= ambient_depth`
/// under `inner_depth` — used to confirm a first-order term is closed in the target scope.
pub fn is_simple_first_order_term(term: &CanonicalTerm<GlobalId>) -> bool {
    let mut stack = vec![term];
    let mut seen: HashSet<usize> = HashSet::new();
    while let Some(cur) = stack.pop() {
        if !seen.insert(cur as *const CanonicalTerm<GlobalId> as usize) {
            continue;
        }
        match cur {
            CanonicalTerm::Bound(_)
            | CanonicalTerm::Global(_)
            | CanonicalTerm::Intrinsic(_)
            | CanonicalTerm::OpaqueInteger(_)
            | CanonicalTerm::Falsum
            | CanonicalTerm::Truth => {}
            CanonicalTerm::App(f, a) => {
                stack.push(a.as_ref());
                stack.push(f.as_ref());
            }
            CanonicalTerm::Not(_)
            | CanonicalTerm::And(_, _)
            | CanonicalTerm::Or(_, _)
            | CanonicalTerm::Imp(_, _)
            | CanonicalTerm::Eq(_, _, _)
            | CanonicalTerm::Lam(_, _)
            | CanonicalTerm::Forall(_, _)
            | CanonicalTerm::Exists(_, _)
            | CanonicalTerm::LogicalSelect(_) => return false,
        }
    }
    true
}

/// Iterative simultaneous substitution of outer-first rule slots `[0..slot_count]`
/// (where de Bruijn index `slot_count - 1 - slot` refers to `slot` at `inner_depth == 0`)
/// with target terms `subst[slot]` (already valid at the caller's scope depth).
pub fn substitute_slots(
    root: &CanonicalTerm<GlobalId>,
    subst: &[CanonicalTerm<GlobalId>],
) -> CanonicalTerm<GlobalId> {
    let arity = subst.len();
    if arity == 0 {
        return root.clone();
    }
    enum Work<'a> {
        Visit(&'a CanonicalTerm<GlobalId>, usize),
        BuildNot((usize, usize)),
        BuildApp((usize, usize)),
        BuildAnd((usize, usize)),
        BuildOr((usize, usize)),
        BuildImp((usize, usize)),
        BuildEq(CoreType, (usize, usize)),
        BuildLam(CoreType, (usize, usize)),
        BuildForall(CoreType, (usize, usize)),
        BuildExists(CoreType, (usize, usize)),
    }
    let mut work = vec![Work::Visit(root, 0)];
    let mut vals: Vec<CanonicalTerm<GlobalId>> = Vec::new();
    let mut memo: Option<std::collections::HashMap<(usize, usize), CanonicalTerm<GlobalId>>> = None;
    let mut steps = 0usize;
    while let Some(item) = work.pop() {
        match item {
            Work::Visit(cur, depth) => {
                steps += 1;
                let key = (cur as *const CanonicalTerm<GlobalId> as usize, depth);
                if steps > 32 {
                    if let Some(cached) = memo.as_ref().and_then(|m| m.get(&key)) {
                        vals.push(cached.clone());
                        continue;
                    }
                    memo.get_or_insert_with(std::collections::HashMap::new);
                }
                match cur {
                    CanonicalTerm::Bound(ix) => {
                        if *ix < depth {
                            vals.push(CanonicalTerm::Bound(*ix));
                        } else {
                            let rel = *ix - depth;
                            if rel < arity {
                                let slot = arity - 1 - rel;
                                let t = &subst[slot];
                                if depth == 0 {
                                    vals.push(t.clone());
                                } else {
                                    vals.push(felix_core::shift_canonical(depth, 0, t));
                                }
                            } else {
                                vals.push(CanonicalTerm::Bound(*ix - arity));
                            }
                        }
                    }
                    CanonicalTerm::Global(_)
                    | CanonicalTerm::Intrinsic(_)
                    | CanonicalTerm::LogicalSelect(_)
                    | CanonicalTerm::OpaqueInteger(_)
                    | CanonicalTerm::Falsum
                    | CanonicalTerm::Truth => vals.push(cur.clone()),
                    CanonicalTerm::Not(p) => {
                        work.push(Work::BuildNot(key));
                        work.push(Work::Visit(p.as_ref(), depth));
                    }
                    CanonicalTerm::App(f, a) => {
                        work.push(Work::BuildApp(key));
                        work.push(Work::Visit(a.as_ref(), depth));
                        work.push(Work::Visit(f.as_ref(), depth));
                    }
                    CanonicalTerm::And(l, r) => {
                        work.push(Work::BuildAnd(key));
                        work.push(Work::Visit(r.as_ref(), depth));
                        work.push(Work::Visit(l.as_ref(), depth));
                    }
                    CanonicalTerm::Or(l, r) => {
                        work.push(Work::BuildOr(key));
                        work.push(Work::Visit(r.as_ref(), depth));
                        work.push(Work::Visit(l.as_ref(), depth));
                    }
                    CanonicalTerm::Imp(l, r) => {
                        work.push(Work::BuildImp(key));
                        work.push(Work::Visit(r.as_ref(), depth));
                        work.push(Work::Visit(l.as_ref(), depth));
                    }
                    CanonicalTerm::Eq(ty, l, r) => {
                        work.push(Work::BuildEq(ty.clone(), key));
                        work.push(Work::Visit(r.as_ref(), depth));
                        work.push(Work::Visit(l.as_ref(), depth));
                    }
                    CanonicalTerm::Lam(ty, b) => {
                        work.push(Work::BuildLam(ty.clone(), key));
                        work.push(Work::Visit(b.as_ref(), depth + 1));
                    }
                    CanonicalTerm::Forall(ty, b) => {
                        work.push(Work::BuildForall(ty.clone(), key));
                        work.push(Work::Visit(b.as_ref(), depth + 1));
                    }
                    CanonicalTerm::Exists(ty, b) => {
                        work.push(Work::BuildExists(ty.clone(), key));
                        work.push(Work::Visit(b.as_ref(), depth + 1));
                    }
                }
            }
            Work::BuildNot(key) => {
                let p = vals.pop().expect("not operand");
                let built = CanonicalTerm::not(p);
                if let Some(m) = memo.as_mut() {
                    m.insert(key, built.clone());
                }
                vals.push(built);
            }
            Work::BuildApp(key) => {
                let a = vals.pop().expect("app arg");
                let f = vals.pop().expect("app fn");
                let built = CanonicalTerm::app(f, a);
                if let Some(m) = memo.as_mut() {
                    m.insert(key, built.clone());
                }
                vals.push(built);
            }
            Work::BuildAnd(key) => {
                let r = vals.pop().expect("and rhs");
                let l = vals.pop().expect("and lhs");
                let built = CanonicalTerm::and(l, r);
                if let Some(m) = memo.as_mut() {
                    m.insert(key, built.clone());
                }
                vals.push(built);
            }
            Work::BuildOr(key) => {
                let r = vals.pop().expect("or rhs");
                let l = vals.pop().expect("or lhs");
                let built = CanonicalTerm::or(l, r);
                if let Some(m) = memo.as_mut() {
                    m.insert(key, built.clone());
                }
                vals.push(built);
            }
            Work::BuildImp(key) => {
                let r = vals.pop().expect("imp rhs");
                let l = vals.pop().expect("imp lhs");
                let built = CanonicalTerm::imp(l, r);
                if let Some(m) = memo.as_mut() {
                    m.insert(key, built.clone());
                }
                vals.push(built);
            }
            Work::BuildEq(ty, key) => {
                let r = vals.pop().expect("eq rhs");
                let l = vals.pop().expect("eq lhs");
                let built = CanonicalTerm::eq_term(ty, l, r);
                if let Some(m) = memo.as_mut() {
                    m.insert(key, built.clone());
                }
                vals.push(built);
            }
            Work::BuildLam(ty, key) => {
                let b = vals.pop().expect("lam body");
                let built = CanonicalTerm::lam(ty, b);
                if let Some(m) = memo.as_mut() {
                    m.insert(key, built.clone());
                }
                vals.push(built);
            }
            Work::BuildForall(ty, key) => {
                let b = vals.pop().expect("forall body");
                let built = CanonicalTerm::forall(ty, b);
                if let Some(m) = memo.as_mut() {
                    m.insert(key, built.clone());
                }
                vals.push(built);
            }
            Work::BuildExists(ty, key) => {
                let b = vals.pop().expect("exists body");
                let built = CanonicalTerm::exists(ty, b);
                if let Some(m) = memo.as_mut() {
                    m.insert(key, built.clone());
                }
                vals.push(built);
            }
        }
    }
    vals.pop().expect("substitution result")
}

/// Collect distinct `Set`-like ground argument subterms occurring in `term` (depth-bounded,
/// iterative, skipping under binders) for bounded existential witness lookup.
pub fn collect_ground_subterms(
    root: &CanonicalTerm<GlobalId>,
    out: &mut Vec<CanonicalTerm<GlobalId>>,
    seen: &mut HashSet<CanonicalTerm<GlobalId>>,
    limit: usize,
) {
    let mut stack = vec![root];
    let mut visited_ptrs: Option<HashSet<usize>> = None;
    let mut steps = 0usize;
    while let Some(cur) = stack.pop() {
        if out.len() >= limit {
            break;
        }
        steps += 1;
        if steps > 32
            && !visited_ptrs
                .get_or_insert_with(HashSet::new)
                .insert(cur as *const CanonicalTerm<GlobalId> as usize)
        {
            continue;
        }
        match cur {
            CanonicalTerm::Bound(_) | CanonicalTerm::OpaqueInteger(_) => {
                if seen.insert(cur.clone()) {
                    out.push(cur.clone());
                }
            }
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty) => {
                if seen.insert(cur.clone()) {
                    out.push(cur.clone());
                }
            }
            CanonicalTerm::App(f, a) => {
                if let Some((elem, set_t)) = member_parts(cur) {
                    stack.push(set_t);
                    stack.push(elem);
                } else {
                    if is_simple_first_order_term(cur) && seen.insert(cur.clone()) {
                        out.push(cur.clone());
                    }
                    stack.push(a.as_ref());
                    stack.push(f.as_ref());
                }
            }
            CanonicalTerm::And(l, r)
            | CanonicalTerm::Or(l, r)
            | CanonicalTerm::Imp(l, r)
            | CanonicalTerm::Eq(CoreType::Prop, l, r) => {
                stack.push(r.as_ref());
                stack.push(l.as_ref());
            }
            CanonicalTerm::Eq(CoreType::Set, l, r) => {
                if is_simple_first_order_term(l) && seen.insert(l.as_ref().clone()) {
                    out.push(l.as_ref().clone());
                }
                if is_simple_first_order_term(r) && seen.insert(r.as_ref().clone()) {
                    out.push(r.as_ref().clone());
                }
                stack.push(r.as_ref());
                stack.push(l.as_ref());
            }
            CanonicalTerm::Not(p) => stack.push(p.as_ref()),
            CanonicalTerm::Global(_) => {
                if seen.insert(cur.clone()) {
                    out.push(cur.clone());
                }
            }
            CanonicalTerm::Intrinsic(_)
            | CanonicalTerm::LogicalSelect(_)
            | CanonicalTerm::Falsum
            | CanonicalTerm::Truth
            | CanonicalTerm::Eq(_, _, _)
            | CanonicalTerm::Lam(_, _)
            | CanonicalTerm::Forall(_, _)
            | CanonicalTerm::Exists(_, _) => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Arc;

    #[test]
    fn lambda_scan_preserves_late_hits_and_shared_misses() {
        use CanonicalTerm::*;
        let lam = Arc::new(CanonicalTerm::lam(CoreType::Prop, Bound(0)));
        let mut dag = Arc::new(Truth);
        for _ in 0..80 {
            let late = Eq(CoreType::Prop, dag.clone(), lam.clone());
            assert!(contains_lambda(&late));
            assert_eq!(contains_lambda(&late), contains_lambda_dag(&late));
            assert!(!contains_lambda(&dag));
            dag = Arc::new(App(dag.clone(), dag));
        }
        let mut t = Not(lam);
        for _ in 0..10_000 {
            t = Forall(CoreType::Set, Arc::new(t));
        }
        assert!(contains_lambda(&t));
    }
}
