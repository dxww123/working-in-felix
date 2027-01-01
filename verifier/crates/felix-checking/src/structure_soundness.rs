//! Unified post-elaboration structure carrier-domain and recursive-application verifier.
//!
//! Aligns directly with Haskell Felix (`Felix.Checking.Elaboration`, lines 7986–8234):
//! 1. `verify_recursive_global_applications`: any `Block::RecursiveDefinition` global
//!    carrying formation/domain preconditions must appear only at saturated call sites
//!    (never unapplied, partially applied, or aliased without arguments).
//! 2. `lambda_parameter_used_as_membership_domain`: iterative, memoized translation
//!    of Haskell's `lambdaParameterUsedAsMembershipDomain` — follows a parameter into
//!    transparent definitions and lambdas to see whether it reaches a set-membership
//!    domain intrinsic (`Member` arg 1; `Sep`, `Repl`, `PowerSet`, `FamilyUnion`,
//!    `GlobalChoice`, `ISetLfp` arg 0) or an immediate literal pair/finite-set family
//!    under `FamilyUnion`, stopping at structure predicates, field projections,
//!    `record_exact_shape`, and `record_reduct`.
//! 3. `check_canonical_structure_soundness`: iterative, DAG-deduped canonical
//!    counterpart of Haskell's `knownStructureSourceTerm` + `structureCarrierCastTerm`
//!    + `rejectMembershipDomainUses` + `compileExpressionWithUnionDomain`.
//!
//! Both domain checks follow explicit local lambda returns under the production
//! conversion budget. This only restricts domain use. It never grants a structure
//! receiver, unfolds named definitions, or changes the term sent to the kernel.

use std::borrow::Cow;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::sync::Arc;

use felix_core::{CanonicalTerm, CoreIntrinsicTag, CoreType};

use crate::elaboration::{
    recognize_canonical_record_exact_shape, recognize_canonical_record_reduct, ElaborationEnv,
    ElaborationError, ElaborationScope,
};
use crate::identity::{GlobalId, ObjectClosure};
use crate::record_proofs::recognize_record_aggregate;
use crate::structure::StructureRegistry;

/// Cached structure boundary global sets (`selectors`, `field_projs`, `schema_preds`),
/// invalidated whenever `StructureRegistry::boundary_epoch()` advances.
#[derive(Clone, Debug, Default)]
pub(crate) struct StructureSoundnessCache {
    valid: bool,
    registry_ptr: usize,
    boundary_epoch: u64,
    selectors: BTreeSet<GlobalId>,
    field_projs: BTreeSet<GlobalId>,
    schema_preds: BTreeSet<GlobalId>,
    /// Persistent per-module memo of `lambda_parameter_used_as_membership_domain`
    /// results `(gid, param_idx, arg_len) -> bool`, cleared whenever `boundary_epoch`
    /// or `registry_ptr` changes (global definitions are immutable once registered).
    param_memo: HashMap<(GlobalId, usize, usize), bool>,
}

impl StructureSoundnessCache {
    fn sync(&mut self, structures: Option<&StructureRegistry>) {
        let reg_ptr = structures.map_or(0, |r| r as *const StructureRegistry as usize);
        let epoch = structures
            .map(StructureRegistry::boundary_epoch)
            .unwrap_or(0);
        if self.valid && self.registry_ptr == reg_ptr && self.boundary_epoch == epoch {
            return;
        }
        let (selectors, field_projs, schema_preds) = structures
            .map(StructureRegistry::structure_boundary_sets)
            .unwrap_or_default();
        self.selectors = selectors;
        self.field_projs = field_projs;
        self.schema_preds = schema_preds;
        self.param_memo.clear();
        self.registry_ptr = reg_ptr;
        self.boundary_epoch = epoch;
        self.valid = true;
    }

    #[inline]
    pub(crate) fn is_excluded(&self, gid: GlobalId) -> bool {
        self.field_projs.contains(&gid) || self.schema_preds.contains(&gid)
    }

    #[inline]
    fn all_selectors_registered(&self, sels: &[GlobalId]) -> bool {
        sels.iter().all(|s| self.selectors.contains(s))
    }
}

/// Return the 0-based argument index at which `tag` inspects its argument as a
/// set-membership domain (matching Haskell `membershipDomainArgument`,
/// `Elaboration.hs:8098-8107`).
pub(crate) fn membership_domain_argument(tag: CoreIntrinsicTag) -> Option<usize> {
    match tag {
        CoreIntrinsicTag::Member => Some(1),
        CoreIntrinsicTag::Sep
        | CoreIntrinsicTag::Repl
        | CoreIntrinsicTag::PowerSet
        | CoreIntrinsicTag::FamilyUnion
        | CoreIntrinsicTag::GlobalChoice
        | CoreIntrinsicTag::ISetLfp => Some(0),
        CoreIntrinsicTag::Empty
        | CoreIntrinsicTag::PairSet
        | CoreIntrinsicTag::UnivOf
        | CoreIntrinsicTag::OrderedPair
        | CoreIntrinsicTag::FirstProjection
        | CoreIntrinsicTag::SecondProjection => None,
    }
}

/// Return the resulting `CoreType` after applying a value of type `ty` to `args`
/// arguments, or `None` if over-applied.
pub(crate) fn core_type_after_args(mut ty: &CoreType, args: usize) -> Option<&CoreType> {
    for _ in 0..args {
        match ty {
            CoreType::Arrow(_, ret) => ty = ret.as_ref(),
            CoreType::Prop | CoreType::Set => return None,
        }
    }
    Some(ty)
}

/// Verify that every occurrence of a `Block::RecursiveDefinition` global carrying
/// preconditions appears at a saturated application spine (never unapplied, partially
/// applied, or aliased without arguments).
pub(crate) fn verify_recursive_global_applications(
    closure: &ObjectClosure,
    term: &CanonicalTerm<GlobalId>,
    env: ElaborationEnv<'_>,
) -> Result<(), ElaborationError> {
    let precs = env.recursive_preconditions.filter(|m| !m.is_empty());
    let contracts = env.formation_contracts.filter(|m| !m.is_empty());
    if precs.is_none() && contracts.is_none() {
        return Ok(());
    }
    let lookup_contract = |gid: &GlobalId| -> Option<(usize, &'static str)> {
        if let Some(p) = precs.and_then(|m| m.get(gid)) {
            return Some((p.arity, "recursive definition"));
        }
        if let Some(c) = contracts.and_then(|m| m.get(gid)) {
            return Some((c.arity, "contracted definition"));
        }
        None
    };
    let mut stack: Vec<&CanonicalTerm<GlobalId>> = vec![term];
    let mut visited: HashSet<usize> = HashSet::new();
    while let Some(cur) = stack.pop() {
        let ptr = cur as *const CanonicalTerm<GlobalId> as usize;
        if !visited.insert(ptr) {
            continue;
        }
        match cur {
            CanonicalTerm::App(_, _) => {
                let (head, args) = cur.application_spine();
                if let CanonicalTerm::Global(gid) = head {
                    if let Some((arity, kind)) = lookup_contract(gid) {
                        if args.len() < arity {
                            let sym = closure
                                .lookup_id(*gid)
                                .map(|i| i.name.as_str())
                                .unwrap_or("?");
                            return Err(ElaborationError::StructureSoundness(format!(
                                "{kind} `\\{sym}` requires {arity} argument(s) for domain precondition checking and cannot be partially applied or escaped",
                            )));
                        }
                        for a in args {
                            stack.push(a);
                        }
                        continue;
                    }
                }
                stack.push(head);
                for a in args {
                    stack.push(a);
                }
            }
            CanonicalTerm::Global(gid) => {
                if let Some((arity, kind)) = lookup_contract(gid) {
                    if arity > 0 {
                        let sym = closure
                            .lookup_id(*gid)
                            .map(|i| i.name.as_str())
                            .unwrap_or("?");
                        return Err(ElaborationError::StructureSoundness(format!(
                            "{kind} `\\{sym}` with domain preconditions cannot be used unapplied or aliased without arguments"
                        )));
                    }
                }
            }
            CanonicalTerm::Not(a)
            | CanonicalTerm::Lam(_, a)
            | CanonicalTerm::Forall(_, a)
            | CanonicalTerm::Exists(_, a) => stack.push(a),
            CanonicalTerm::And(l, r)
            | CanonicalTerm::Or(l, r)
            | CanonicalTerm::Imp(l, r)
            | CanonicalTerm::Eq(_, l, r) => {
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
    Ok(())
}

/// Iteratively peel `App(Lam(Set, Bound(0)), arg)` identity applications
/// (matching Haskell `Elaboration.hs:7116, 8231-8233`).
fn peel_identity_lambda(mut term: &CanonicalTerm<GlobalId>) -> &CanonicalTerm<GlobalId> {
    while let CanonicalTerm::App(fun, arg) = term {
        if let CanonicalTerm::Lam(CoreType::Set, body) = fun.as_ref() {
            if matches!(body.as_ref(), CanonicalTerm::Bound(0)) {
                term = arg.as_ref();
                continue;
            }
        }
        break;
    }
    term
}

const DOMAIN_WORK: u64 = felix_kernel::PRODUCTION_CONVERSION_OPERATION_LIMIT.amount();

/// Inspect a local return path without normalizing arguments or descending
/// under unapplied binders. A failed substitution cannot establish a safe
/// domain. Keep checking the original expression separately in the visitor.
fn domain_may_match(
    term: &CanonicalTerm<GlobalId>,
    mut remaining: u64,
    mut matches: impl FnMut(&CanonicalTerm<GlobalId>) -> bool,
) -> bool {
    let mut current = Cow::Borrowed(peel_identity_lambda(term));
    loop {
        if matches(&current) {
            return true;
        }
        if !crate::obvious::conversion::needs_head_reduction(&current) {
            return false;
        }
        let (head, args) = current.application_spine();
        let (count, body) = peel_lambdas(args.len(), head);
        let Some(budget) = remaining.checked_sub(args.len() as u64) else {
            return true;
        };
        // The last applied binder is de Bruijn slot zero. Instantiate the
        // prefix together so captures and arguments shift in the same scope.
        let slots: Vec<_> = args[..count].iter().rev().map(|&arg| arg.clone()).collect();
        let (result, after) =
            felix_core::counted_instantiate_canonical_prefix(budget, &slots, body);
        let Ok(mut result) = result else {
            return true;
        };
        remaining = after;
        for &arg in &args[count..] {
            result = CanonicalTerm::app(result, arg.clone());
        }
        current = Cow::Owned(result);
    }
}

fn is_parameter(target: usize, term: &CanonicalTerm<GlobalId>) -> bool {
    domain_may_match(
        term,
        DOMAIN_WORK,
        |t| matches!(t, CanonicalTerm::Bound(i) if *i == target),
    )
}

/// Iterative, DAG-safe equality check: `shift(a, delta, 0) == b` without cloning.
pub(crate) fn terms_equal_shifted(
    a: &CanonicalTerm<GlobalId>,
    delta: usize,
    b: &CanonicalTerm<GlobalId>,
) -> bool {
    let mut stack: Vec<(&CanonicalTerm<GlobalId>, &CanonicalTerm<GlobalId>, usize)> =
        vec![(a, b, 0)];
    let mut seen: Option<HashSet<(usize, usize, usize)>> = None;
    let mut steps = 0usize;
    while let Some((x, y, cutoff)) = stack.pop() {
        if delta == 0 && std::ptr::eq(x, y) {
            continue;
        }
        steps += 1;
        if steps > 16 {
            let key = (
                x as *const CanonicalTerm<GlobalId> as usize,
                y as *const CanonicalTerm<GlobalId> as usize,
                cutoff,
            );
            if !seen.get_or_insert_with(HashSet::new).insert(key) {
                continue;
            }
        }
        match (x, y) {
            (CanonicalTerm::Bound(i), CanonicalTerm::Bound(j)) => {
                let shifted = if *i >= cutoff {
                    match i.checked_add(delta) {
                        Some(v) => v,
                        None => return false,
                    }
                } else {
                    *i
                };
                if shifted != *j {
                    return false;
                }
            }
            (CanonicalTerm::Global(g1), CanonicalTerm::Global(g2)) => {
                if g1 != g2 {
                    return false;
                }
            }
            (CanonicalTerm::Intrinsic(t1), CanonicalTerm::Intrinsic(t2)) => {
                if t1 != t2 {
                    return false;
                }
            }
            (CanonicalTerm::LogicalSelect(t1), CanonicalTerm::LogicalSelect(t2)) => {
                if t1 != t2 {
                    return false;
                }
            }
            (CanonicalTerm::OpaqueInteger(v1), CanonicalTerm::OpaqueInteger(v2)) => {
                if v1 != v2 {
                    return false;
                }
            }
            (CanonicalTerm::Falsum, CanonicalTerm::Falsum)
            | (CanonicalTerm::Truth, CanonicalTerm::Truth) => {}
            (CanonicalTerm::Not(a1), CanonicalTerm::Not(a2)) => {
                stack.push((a1.as_ref(), a2.as_ref(), cutoff));
            }
            (CanonicalTerm::App(l1, r1), CanonicalTerm::App(l2, r2))
            | (CanonicalTerm::And(l1, r1), CanonicalTerm::And(l2, r2))
            | (CanonicalTerm::Or(l1, r1), CanonicalTerm::Or(l2, r2))
            | (CanonicalTerm::Imp(l1, r1), CanonicalTerm::Imp(l2, r2)) => {
                stack.push((r1.as_ref(), r2.as_ref(), cutoff));
                stack.push((l1.as_ref(), l2.as_ref(), cutoff));
            }
            (CanonicalTerm::Eq(t1, l1, r1), CanonicalTerm::Eq(t2, l2, r2)) => {
                if t1 != t2 {
                    return false;
                }
                stack.push((r1.as_ref(), r2.as_ref(), cutoff));
                stack.push((l1.as_ref(), l2.as_ref(), cutoff));
            }
            (CanonicalTerm::Lam(t1, b1), CanonicalTerm::Lam(t2, b2))
            | (CanonicalTerm::Forall(t1, b1), CanonicalTerm::Forall(t2, b2))
            | (CanonicalTerm::Exists(t1, b1), CanonicalTerm::Exists(t2, b2)) => {
                if t1 != t2 {
                    return false;
                }
                stack.push((b1.as_ref(), b2.as_ref(), cutoff.saturating_add(1)));
            }
            _ => return false,
        }
    }
    true
}

/// If `domain` is a literal pairset `\upair{l}{r}` or finite set cons
/// `\unions{\upair{\upair{l}{l}}{rest}}`, walk its direct elements iteratively
/// and return `true` if `pred` holds for any direct element
/// (matching Haskell `familyContains`, `Elaboration.hs:8221-8229`).
fn literal_family_any<'a>(
    mut domain: &'a CanonicalTerm<GlobalId>,
    mut pred: impl FnMut(&'a CanonicalTerm<GlobalId>) -> bool,
) -> bool {
    loop {
        domain = peel_identity_lambda(domain);
        let (h, args) = domain.application_spine();
        match (h, args.as_slice()) {
            (CanonicalTerm::Intrinsic(CoreIntrinsicTag::PairSet), [left, right]) => {
                return pred(left) || pred(right);
            }
            (CanonicalTerm::Intrinsic(CoreIntrinsicTag::FamilyUnion), [inner]) => {
                let (ih, iargs) = peel_identity_lambda(inner).application_spine();
                let (CanonicalTerm::Intrinsic(CoreIntrinsicTag::PairSet), [first, rest]) =
                    (ih, iargs.as_slice())
                else {
                    return false;
                };
                let (fh, fargs) = peel_identity_lambda(first).application_spine();
                let (CanonicalTerm::Intrinsic(CoreIntrinsicTag::PairSet), [left, right]) =
                    (fh, fargs.as_slice())
                else {
                    return false;
                };
                if !terms_equal_shifted(left, 0, right) {
                    return false;
                }
                if pred(left) {
                    return true;
                }
                domain = rest;
            }
            _ => return false,
        }
    }
}

fn recognize_structure_encoding(
    term: &CanonicalTerm<GlobalId>,
    cache: &StructureSoundnessCache,
) -> Option<CanonicalTerm<GlobalId>> {
    match term {
        CanonicalTerm::And(_, _) => {
            let (subject, sels) = recognize_canonical_record_exact_shape(term)?;
            cache.all_selectors_registered(&sels).then_some(subject)
        }
        CanonicalTerm::App(_, _) => {
            let (subject, sels) = recognize_canonical_record_reduct(term)?;
            cache.all_selectors_registered(&sels).then_some(subject)
        }
        _ => None,
    }
}

enum TermRef<'a> {
    Borrowed(&'a CanonicalTerm<GlobalId>),
    Owned(Arc<CanonicalTerm<GlobalId>>),
}

impl<'a> TermRef<'a> {
    #[inline]
    fn as_ref(&self) -> &CanonicalTerm<GlobalId> {
        match self {
            TermRef::Borrowed(t) => t,
            TermRef::Owned(t) => t.as_ref(),
        }
    }

    #[inline]
    fn ptr(&self) -> usize {
        match self {
            TermRef::Borrowed(t) => *t as *const CanonicalTerm<GlobalId> as usize,
            TermRef::Owned(t) => Arc::as_ptr(t) as usize,
        }
    }

    #[inline]
    fn pin_if_owned(&self, keep_alive: &mut Vec<Arc<CanonicalTerm<GlobalId>>>) {
        if let TermRef::Owned(t) = self {
            keep_alive.push(Arc::clone(t));
        }
    }
}

fn peel_lambdas_arc(
    count: usize,
    mut term: Arc<CanonicalTerm<GlobalId>>,
) -> (usize, Arc<CanonicalTerm<GlobalId>>) {
    let mut opened = 0usize;
    while opened < count {
        if let CanonicalTerm::Lam(_, body) = term.as_ref() {
            opened += 1;
            term = Arc::clone(body);
        } else {
            break;
        }
    }
    (opened, term)
}

fn application_spine_arc(
    term: &Arc<CanonicalTerm<GlobalId>>,
) -> (
    Arc<CanonicalTerm<GlobalId>>,
    Vec<Arc<CanonicalTerm<GlobalId>>>,
) {
    let mut cur = Arc::clone(term);
    let mut rev_args = Vec::new();
    while let CanonicalTerm::App(f, a) = cur.as_ref() {
        rev_args.push(Arc::clone(a));
        cur = Arc::clone(f);
    }
    rev_args.reverse();
    (cur, rev_args)
}

enum ParamWork<'a> {
    Inspect(TermRef<'a>, usize),
    UseAt {
        function: TermRef<'a>,
        index: usize,
        count: usize,
    },
}

struct ParamFrame<'a> {
    memo_key: Option<(GlobalId, usize, usize)>,
    hit_cycle: bool,
    work: Vec<ParamWork<'a>>,
    seen: HashSet<(usize, usize)>,
}

fn peel_lambdas(
    count: usize,
    mut term: &CanonicalTerm<GlobalId>,
) -> (usize, &CanonicalTerm<GlobalId>) {
    let mut opened = 0usize;
    while opened < count {
        if let CanonicalTerm::Lam(_, body) = term {
            opened += 1;
            term = body.as_ref();
        } else {
            break;
        }
    }
    (opened, term)
}

fn run_lambda_param_check<'a>(
    closure: &'a ObjectClosure,
    cache: &StructureSoundnessCache,
    memo: &mut HashMap<(GlobalId, usize, usize), bool>,
    param_index: usize,
    arity: usize,
    root: &'a CanonicalTerm<GlobalId>,
) -> bool {
    let mut frames: Vec<ParamFrame<'a>> = Vec::new();
    let mut in_progress: HashSet<(GlobalId, usize, usize)> = HashSet::new();
    let mut keep_alive: Vec<Arc<CanonicalTerm<GlobalId>>> = Vec::new();

    // Push a `usesParameter(index, count, term)` frame iteratively (handling eta-underapplied
    // tail calls `Global` / `Lam` without Rust call-stack recursion).
    // Returns `Some(true)` if immediately witnessed as a membership domain.
    let enter_uses = |frames: &mut Vec<ParamFrame<'a>>,
                      in_progress: &mut HashSet<(GlobalId, usize, usize)>,
                      memo: &HashMap<(GlobalId, usize, usize), bool>,
                      mut memo_key: Option<(GlobalId, usize, usize)>,
                      mut index: usize,
                      mut count: usize,
                      mut term: TermRef<'a>|
     -> bool {
        loop {
            let (opened, inner_owned_or_borrowed): (usize, TermRef<'a>) = match term {
                TermRef::Borrowed(t) => {
                    let (op, inner) = peel_lambdas(count, t);
                    (op, TermRef::Borrowed(inner))
                }
                TermRef::Owned(t) => {
                    let (op, inner) = peel_lambdas_arc(count, t);
                    (op, TermRef::Owned(inner))
                }
            };
            if index < opened {
                let target = opened - 1 - index;
                frames.push(ParamFrame {
                    memo_key,
                    hit_cycle: false,
                    work: vec![ParamWork::Inspect(inner_owned_or_borrowed, target)],
                    seen: HashSet::new(),
                });
                return false;
            }
            let (next_idx, next_cnt, func_ref): (usize, usize, TermRef<'a>) =
                match inner_owned_or_borrowed {
                    TermRef::Borrowed(inner) => {
                        let (func, existing) = inner.application_spine();
                        (
                            existing.len() + index - opened,
                            existing.len() + count - opened,
                            TermRef::Borrowed(func),
                        )
                    }
                    TermRef::Owned(inner) => {
                        let (func, existing) = application_spine_arc(&inner);
                        (
                            existing.len() + index - opened,
                            existing.len() + count - opened,
                            TermRef::Owned(func),
                        )
                    }
                };
            match func_ref.as_ref() {
                CanonicalTerm::Intrinsic(tag) => {
                    let res = membership_domain_argument(*tag) == Some(next_idx);
                    if let Some(k) = memo_key {
                        frames.push(ParamFrame {
                            memo_key: Some(k),
                            hit_cycle: false,
                            work: Vec::new(),
                            seen: HashSet::new(),
                        });
                    }
                    return res;
                }
                CanonicalTerm::Global(gid) => {
                    let gid = *gid;
                    if cache.is_excluded(gid) {
                        if let Some(k) = memo_key {
                            frames.push(ParamFrame {
                                memo_key: Some(k),
                                hit_cycle: false,
                                work: Vec::new(),
                                seen: HashSet::new(),
                            });
                        }
                        return false;
                    }
                    let key = (gid, next_idx, next_cnt);
                    if let Some(&cached) = memo.get(&key) {
                        if let Some(k) = memo_key {
                            frames.push(ParamFrame {
                                memo_key: Some(k),
                                hit_cycle: false,
                                work: Vec::new(),
                                seen: HashSet::new(),
                            });
                        }
                        return cached;
                    }
                    if in_progress.contains(&key) {
                        if let Some(k) = memo_key {
                            frames.push(ParamFrame {
                                memo_key: Some(k),
                                hit_cycle: true,
                                work: Vec::new(),
                                seen: HashSet::new(),
                            });
                        } else if let Some(top) = frames.last_mut() {
                            top.hit_cycle = true;
                        }
                        return false;
                    }
                    let Some(def) = closure
                        .lookup_id(gid)
                        .and_then(|info| info.definition.as_ref())
                    else {
                        if let Some(k) = memo_key {
                            frames.push(ParamFrame {
                                memo_key: Some(k),
                                hit_cycle: false,
                                work: Vec::new(),
                                seen: HashSet::new(),
                            });
                        }
                        return false;
                    };
                    if let Some(outer_k) = memo_key.take() {
                        frames.push(ParamFrame {
                            memo_key: Some(outer_k),
                            hit_cycle: false,
                            work: Vec::new(),
                            seen: HashSet::new(),
                        });
                    }
                    in_progress.insert(key);
                    memo_key = Some(key);
                    index = next_idx;
                    count = next_cnt;
                    term = TermRef::Borrowed(def.term());
                }
                CanonicalTerm::Lam(_, _) => {
                    index = next_idx;
                    count = next_cnt;
                    term = func_ref;
                }
                CanonicalTerm::Bound(_)
                | CanonicalTerm::LogicalSelect(_)
                | CanonicalTerm::OpaqueInteger(_)
                | CanonicalTerm::Falsum
                | CanonicalTerm::Truth
                | CanonicalTerm::Not(_)
                | CanonicalTerm::And(_, _)
                | CanonicalTerm::Or(_, _)
                | CanonicalTerm::Imp(_, _)
                | CanonicalTerm::Forall(_, _)
                | CanonicalTerm::Exists(_, _)
                | CanonicalTerm::Eq(_, _, _)
                | CanonicalTerm::App(_, _) => {
                    if let Some(k) = memo_key {
                        frames.push(ParamFrame {
                            memo_key: Some(k),
                            hit_cycle: false,
                            work: Vec::new(),
                            seen: HashSet::new(),
                        });
                    }
                    return false;
                }
            }
        }
    };

    let finish_true = |frames: &mut Vec<ParamFrame<'a>>,
                       in_progress: &mut HashSet<(GlobalId, usize, usize)>,
                       memo: &mut HashMap<(GlobalId, usize, usize), bool>| {
        for f in frames.drain(..) {
            if let Some(k) = f.memo_key {
                in_progress.remove(&k);
                memo.insert(k, true);
            }
        }
        in_progress.clear();
    };

    if enter_uses(
        &mut frames,
        &mut in_progress,
        memo,
        None,
        param_index,
        arity,
        TermRef::Borrowed(root),
    ) {
        finish_true(&mut frames, &mut in_progress, memo);
        return true;
    }

    while let Some(top) = frames.last_mut() {
        let Some(item) = top.work.pop() else {
            let finished = frames.pop().unwrap();
            if let Some(k) = finished.memo_key {
                in_progress.remove(&k);
                if !finished.hit_cycle {
                    memo.insert(k, false);
                }
            }
            if finished.hit_cycle {
                if let Some(parent) = frames.last_mut() {
                    parent.hit_cycle = true;
                }
            }
            continue;
        };
        match item {
            ParamWork::UseAt {
                function,
                index,
                count,
            } => match function.as_ref() {
                CanonicalTerm::Intrinsic(tag) => {
                    if membership_domain_argument(*tag) == Some(index) {
                        finish_true(&mut frames, &mut in_progress, memo);
                        return true;
                    }
                }
                CanonicalTerm::Global(gid) => {
                    let gid = *gid;
                    if cache.is_excluded(gid) {
                        continue;
                    }
                    let key = (gid, index, count);
                    if let Some(&cached) = memo.get(&key) {
                        if cached {
                            finish_true(&mut frames, &mut in_progress, memo);
                            return true;
                        }
                        continue;
                    }
                    if in_progress.contains(&key) {
                        top.hit_cycle = true;
                        continue;
                    }
                    if let Some(def) = closure
                        .lookup_id(gid)
                        .and_then(|info| info.definition.as_ref())
                    {
                        in_progress.insert(key);
                        if enter_uses(
                            &mut frames,
                            &mut in_progress,
                            memo,
                            Some(key),
                            index,
                            count,
                            TermRef::Borrowed(def.term()),
                        ) {
                            finish_true(&mut frames, &mut in_progress, memo);
                            return true;
                        }
                    }
                }
                CanonicalTerm::Lam(_, _) => {
                    if enter_uses(
                        &mut frames,
                        &mut in_progress,
                        memo,
                        None,
                        index,
                        count,
                        function,
                    ) {
                        finish_true(&mut frames, &mut in_progress, memo);
                        return true;
                    }
                }
                CanonicalTerm::Bound(_)
                | CanonicalTerm::LogicalSelect(_)
                | CanonicalTerm::OpaqueInteger(_)
                | CanonicalTerm::Falsum
                | CanonicalTerm::Truth
                | CanonicalTerm::Not(_)
                | CanonicalTerm::And(_, _)
                | CanonicalTerm::Or(_, _)
                | CanonicalTerm::Imp(_, _)
                | CanonicalTerm::Forall(_, _)
                | CanonicalTerm::Exists(_, _)
                | CanonicalTerm::Eq(_, _, _)
                | CanonicalTerm::App(_, _) => {}
            },
            ParamWork::Inspect(cur_ref, target) => {
                if !top.seen.insert((cur_ref.ptr(), target)) {
                    continue;
                }
                cur_ref.pin_if_owned(&mut keep_alive);
                if let Some(subject) = recognize_structure_encoding(cur_ref.as_ref(), cache) {
                    top.work.push(ParamWork::Inspect(
                        TermRef::Owned(Arc::new(subject)),
                        target,
                    ));
                    continue;
                }
                match cur_ref {
                    TermRef::Borrowed(cur) => match cur {
                        CanonicalTerm::App(_, _) => {
                            let (function, arguments) = cur.application_spine();
                            if matches!(
                                function,
                                CanonicalTerm::Intrinsic(CoreIntrinsicTag::FamilyUnion)
                            ) && arguments.first().is_some_and(|dom| {
                                literal_family_any(dom, |elem| is_parameter(target, elem))
                            }) {
                                finish_true(&mut frames, &mut in_progress, memo);
                                return true;
                            }
                            let arg_len = arguments.len();
                            for &arg in arguments.iter().rev() {
                                top.work
                                    .push(ParamWork::Inspect(TermRef::Borrowed(arg), target));
                            }
                            top.work
                                .push(ParamWork::Inspect(TermRef::Borrowed(function), target));
                            for (idx, &arg) in arguments.iter().enumerate().rev() {
                                if is_parameter(target, arg) {
                                    top.work.push(ParamWork::UseAt {
                                        function: TermRef::Borrowed(function),
                                        index: idx,
                                        count: arg_len,
                                    });
                                }
                            }
                        }
                        CanonicalTerm::Lam(_, body)
                        | CanonicalTerm::Forall(_, body)
                        | CanonicalTerm::Exists(_, body) => {
                            top.work.push(ParamWork::Inspect(
                                TermRef::Borrowed(body.as_ref()),
                                target.saturating_add(1),
                            ));
                        }
                        CanonicalTerm::And(l, r)
                        | CanonicalTerm::Or(l, r)
                        | CanonicalTerm::Imp(l, r)
                        | CanonicalTerm::Eq(_, l, r) => {
                            top.work
                                .push(ParamWork::Inspect(TermRef::Borrowed(r.as_ref()), target));
                            top.work
                                .push(ParamWork::Inspect(TermRef::Borrowed(l.as_ref()), target));
                        }
                        CanonicalTerm::Not(body) => {
                            top.work
                                .push(ParamWork::Inspect(TermRef::Borrowed(body.as_ref()), target));
                        }
                        CanonicalTerm::Bound(_)
                        | CanonicalTerm::Global(_)
                        | CanonicalTerm::Intrinsic(_)
                        | CanonicalTerm::LogicalSelect(_)
                        | CanonicalTerm::OpaqueInteger(_)
                        | CanonicalTerm::Falsum
                        | CanonicalTerm::Truth => {}
                    },
                    TermRef::Owned(cur) => match cur.as_ref() {
                        CanonicalTerm::App(_, _) => {
                            let (func_arc, arg_arcs) = application_spine_arc(&cur);
                            if matches!(
                                func_arc.as_ref(),
                                CanonicalTerm::Intrinsic(CoreIntrinsicTag::FamilyUnion)
                            ) && arg_arcs.first().is_some_and(|dom| {
                                literal_family_any(dom.as_ref(), |elem| is_parameter(target, elem))
                            }) {
                                finish_true(&mut frames, &mut in_progress, memo);
                                return true;
                            }
                            let arg_len = arg_arcs.len();
                            let positions: Vec<usize> = arg_arcs
                                .iter()
                                .enumerate()
                                .filter_map(|(i, a)| is_parameter(target, a.as_ref()).then_some(i))
                                .collect();
                            for arg in arg_arcs.into_iter().rev() {
                                top.work
                                    .push(ParamWork::Inspect(TermRef::Owned(arg), target));
                            }
                            top.work.push(ParamWork::Inspect(
                                TermRef::Owned(Arc::clone(&func_arc)),
                                target,
                            ));
                            for idx in positions.into_iter().rev() {
                                top.work.push(ParamWork::UseAt {
                                    function: TermRef::Owned(Arc::clone(&func_arc)),
                                    index: idx,
                                    count: arg_len,
                                });
                            }
                        }
                        CanonicalTerm::Lam(_, body)
                        | CanonicalTerm::Forall(_, body)
                        | CanonicalTerm::Exists(_, body) => {
                            top.work.push(ParamWork::Inspect(
                                TermRef::Owned(Arc::clone(body)),
                                target.saturating_add(1),
                            ));
                        }
                        CanonicalTerm::And(l, r)
                        | CanonicalTerm::Or(l, r)
                        | CanonicalTerm::Imp(l, r)
                        | CanonicalTerm::Eq(_, l, r) => {
                            top.work
                                .push(ParamWork::Inspect(TermRef::Owned(Arc::clone(r)), target));
                            top.work
                                .push(ParamWork::Inspect(TermRef::Owned(Arc::clone(l)), target));
                        }
                        CanonicalTerm::Not(body) => {
                            top.work
                                .push(ParamWork::Inspect(TermRef::Owned(Arc::clone(body)), target));
                        }
                        CanonicalTerm::Bound(_)
                        | CanonicalTerm::Global(_)
                        | CanonicalTerm::Intrinsic(_)
                        | CanonicalTerm::LogicalSelect(_)
                        | CanonicalTerm::OpaqueInteger(_)
                        | CanonicalTerm::Falsum
                        | CanonicalTerm::Truth => {}
                    },
                }
            }
        }
    }
    false
}

fn with_synced_cache<R>(
    env: ElaborationEnv<'_>,
    f: impl FnOnce(&mut StructureSoundnessCache) -> R,
) -> R {
    if let Some(cell) = env.soundness_cache {
        if let Ok(mut borrowed) = cell.try_borrow_mut() {
            borrowed.sync(env.structures);
            return f(&mut borrowed);
        }
    }
    let mut local = StructureSoundnessCache::default();
    local.sync(env.structures);
    f(&mut local)
}

/// Follow a written parameter into transparent applications and lambdas to determine
/// whether `param_index` (0-based out of `arity`) is used as a set-membership domain
/// (exact iterative translation of Haskell `lambdaParameterUsedAsMembershipDomain`,
/// `Elaboration.hs:8149-8234`).
pub(crate) fn lambda_parameter_used_as_membership_domain(
    closure: &ObjectClosure,
    env: ElaborationEnv<'_>,
    param_index: usize,
    arity: usize,
    root: &CanonicalTerm<GlobalId>,
) -> bool {
    with_synced_cache(env, |cache| {
        let mut memo = std::mem::take(&mut cache.param_memo);
        let res = run_lambda_param_check(closure, cache, &mut memo, param_index, arity, root);
        cache.param_memo = memo;
        res
    })
}

/// Check whether `gid` itself is an authorized structure boundary (a structure schema
/// predicate or field projection).
pub(crate) fn is_structure_boundary_global(env: ElaborationEnv<'_>, gid: GlobalId) -> bool {
    with_synced_cache(env, |cache| cache.is_excluded(gid))
}

/// Collect positive atomic structure-predicate subjects `schema_pred(subject, ...)`
/// from a guard proposition (flattening `And` iteratively), matching Haskell
/// `knownStructureInScope` (`Elaboration.hs:8000-8019`).
pub(crate) fn collect_positive_schema_subjects(
    term: &CanonicalTerm<GlobalId>,
    structures: Option<&StructureRegistry>,
    out: &mut Vec<CanonicalTerm<GlobalId>>,
) {
    let Some(reg) = structures else {
        return;
    };
    let mut stack = vec![term];
    let mut seen: HashSet<usize> = HashSet::new();
    let mut out_seen_ptrs: HashSet<usize> = HashSet::new();
    while let Some(cur) = stack.pop() {
        if !seen.insert(cur as *const CanonicalTerm<GlobalId> as usize) {
            continue;
        }
        if let CanonicalTerm::And(l, r) = cur {
            stack.push(r.as_ref());
            stack.push(l.as_ref());
            continue;
        }
        let (head, args) = cur.application_spine();
        if let CanonicalTerm::Global(pred_id) = head {
            if let Some(&subject) = args.first() {
                if reg
                    .schema_marker_for_pred_id(*pred_id, args.len())
                    .is_some()
                {
                    let peeled = peel_identity_lambda(subject);
                    if out_seen_ptrs.insert(peeled as *const CanonicalTerm<GlobalId> as usize)
                        && !out.contains(peeled)
                    {
                        out.push(peeled.clone());
                    }
                }
            }
        }
    }
}

/// Collect free de Bruijn indices `< binder_count` in `term` iteratively (DAG-safe).
fn all_binders_free_in_atom(term: &CanonicalTerm<GlobalId>, binder_count: usize) -> bool {
    if binder_count == 0 {
        return true;
    }
    let mut found = vec![false; binder_count];
    let mut remaining = binder_count;
    let mut seen: HashSet<(usize, usize)> = HashSet::new();
    let mut stack: Vec<(&CanonicalTerm<GlobalId>, usize)> = vec![(term, 0)];
    while let Some((cur, depth)) = stack.pop() {
        if !seen.insert((cur as *const _ as usize, depth)) {
            continue;
        }
        match cur {
            CanonicalTerm::Bound(ix) => {
                if let Some(slot) = ix.checked_sub(depth) {
                    if slot < binder_count && !found[slot] {
                        found[slot] = true;
                        remaining -= 1;
                        if remaining == 0 {
                            return true;
                        }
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
            CanonicalTerm::Not(inner) => stack.push((inner.as_ref(), depth)),
            CanonicalTerm::Lam(_, body)
            | CanonicalTerm::Forall(_, body)
            | CanonicalTerm::Exists(_, body) => {
                stack.push((body.as_ref(), depth.saturating_add(1)));
            }
            CanonicalTerm::Global(_)
            | CanonicalTerm::Intrinsic(_)
            | CanonicalTerm::LogicalSelect(_)
            | CanonicalTerm::OpaqueInteger(_)
            | CanonicalTerm::Falsum
            | CanonicalTerm::Truth => {}
        }
    }
    false
}

/// First-order template match `pat_args` (pattern variables `Bound(0..binder_count)`)
/// against `actual_args` iteratively (`Elaboration.hs:7865`).
fn match_provider_args(
    pat_args: &[&CanonicalTerm<GlobalId>],
    actual_args: &[&CanonicalTerm<GlobalId>],
    binder_count: usize,
) -> bool {
    if pat_args.len() != actual_args.len() {
        return false;
    }
    let mut bindings: Vec<Option<&CanonicalTerm<GlobalId>>> = vec![None; binder_count];
    let mut seen: HashSet<(usize, usize, usize)> = HashSet::new();
    let mut stack: Vec<(&CanonicalTerm<GlobalId>, &CanonicalTerm<GlobalId>, usize)> = pat_args
        .iter()
        .zip(actual_args.iter())
        .rev()
        .map(|(&p, &a)| (p, a, 0))
        .collect();
    while let Some((pat, actual, depth)) = stack.pop() {
        if !seen.insert((pat as *const _ as usize, actual as *const _ as usize, depth)) {
            continue;
        }
        let pat = peel_identity_lambda(pat);
        let actual = peel_identity_lambda(actual);
        match pat {
            CanonicalTerm::Bound(ix) => {
                if *ix < depth {
                    if !matches!(actual, CanonicalTerm::Bound(aix) if aix == ix) {
                        return false;
                    }
                } else {
                    let slot = *ix - depth;
                    if slot >= binder_count {
                        return false;
                    }
                    if depth == 0 {
                        match bindings[slot] {
                            Some(prev) => {
                                if prev != actual {
                                    return false;
                                }
                            }
                            None => bindings[slot] = Some(actual),
                        }
                    } else {
                        match bindings[slot] {
                            Some(prev) if terms_equal_shifted(prev, depth, actual) => {}
                            _ => return false,
                        }
                    }
                }
            }
            CanonicalTerm::Global(pg) => {
                if !matches!(actual, CanonicalTerm::Global(ag) if ag == pg) {
                    return false;
                }
            }
            CanonicalTerm::Intrinsic(pt) => {
                if !matches!(actual, CanonicalTerm::Intrinsic(at) if at == pt) {
                    return false;
                }
            }
            CanonicalTerm::OpaqueInteger(pn) => {
                if !matches!(actual, CanonicalTerm::OpaqueInteger(an) if an == pn) {
                    return false;
                }
            }
            CanonicalTerm::LogicalSelect(ps) => {
                if !matches!(actual, CanonicalTerm::LogicalSelect(as_) if as_ == ps) {
                    return false;
                }
            }
            CanonicalTerm::Falsum => {
                if !matches!(actual, CanonicalTerm::Falsum) {
                    return false;
                }
            }
            CanonicalTerm::Truth => {
                if !matches!(actual, CanonicalTerm::Truth) {
                    return false;
                }
            }
            CanonicalTerm::App(pf, pa) => {
                let CanonicalTerm::App(af, aa) = actual else {
                    return false;
                };
                stack.push((pa.as_ref(), aa.as_ref(), depth));
                stack.push((pf.as_ref(), af.as_ref(), depth));
            }
            CanonicalTerm::Not(pi) => {
                let CanonicalTerm::Not(ai) = actual else {
                    return false;
                };
                stack.push((pi.as_ref(), ai.as_ref(), depth));
            }
            CanonicalTerm::And(pl, pr) => {
                let CanonicalTerm::And(al, ar) = actual else {
                    return false;
                };
                stack.push((pr.as_ref(), ar.as_ref(), depth));
                stack.push((pl.as_ref(), al.as_ref(), depth));
            }
            CanonicalTerm::Or(pl, pr) => {
                let CanonicalTerm::Or(al, ar) = actual else {
                    return false;
                };
                stack.push((pr.as_ref(), ar.as_ref(), depth));
                stack.push((pl.as_ref(), al.as_ref(), depth));
            }
            CanonicalTerm::Imp(pl, pr) => {
                let CanonicalTerm::Imp(al, ar) = actual else {
                    return false;
                };
                stack.push((pr.as_ref(), ar.as_ref(), depth));
                stack.push((pl.as_ref(), al.as_ref(), depth));
            }
            CanonicalTerm::Eq(pt, pl, pr) => {
                let CanonicalTerm::Eq(at, al, ar) = actual else {
                    return false;
                };
                if pt != at {
                    return false;
                }
                stack.push((pr.as_ref(), ar.as_ref(), depth));
                stack.push((pl.as_ref(), al.as_ref(), depth));
            }
            CanonicalTerm::Lam(pt, pb) => {
                let CanonicalTerm::Lam(at, ab) = actual else {
                    return false;
                };
                if pt != at {
                    return false;
                }
                stack.push((pb.as_ref(), ab.as_ref(), depth.saturating_add(1)));
            }
            CanonicalTerm::Forall(pt, pb) => {
                let CanonicalTerm::Forall(at, ab) = actual else {
                    return false;
                };
                if pt != at {
                    return false;
                }
                stack.push((pb.as_ref(), ab.as_ref(), depth.saturating_add(1)));
            }
            CanonicalTerm::Exists(pt, pb) => {
                let CanonicalTerm::Exists(at, ab) = actual else {
                    return false;
                };
                if pt != at {
                    return false;
                }
                stack.push((pb.as_ref(), ab.as_ref(), depth.saturating_add(1)));
            }
        }
    }
    true
}

#[allow(clippy::too_many_arguments)]
/// Look up the first visible published `FormationProviderRule` (`Classification`,
/// definition result annotation, or structure construction — excluding internal
/// generated `Block::Defn` forward views per Haskell `Registration.hs:81-82`,
/// `Elaboration.hs:8043`) whose conclusion asserts `schema_pred(head(pat_args...), ...)`
/// covering every `Forall(Set, _)` binder (`ProviderResult.hs:180-182`) and matching
/// `args` (`Elaboration.hs:7865`, `R12-G6-7`, `R13-G3-F4`, `R13-G3-F6`).
pub(crate) fn provider_struct_marker_for_core(
    core: &CanonicalTerm<GlobalId>,
    closure: &ObjectClosure,
    env: ElaborationEnv<'_>,
) -> Option<String> {
    let (prov, reg) = (env.provider_evidence?, env.structures?);
    let peeled = peel_identity_lambda(core);
    let (head, args) = peeled.application_spine();
    let CanonicalTerm::Global(gid) = head else {
        return None;
    };
    let idxs = prov.classifications_by_concl.get(gid)?;
    let info = closure.lookup_id(*gid)?;
    if core_type_after_args(&info.core_type, args.len()) != Some(&CoreType::Set) {
        return None;
    }
    for &idx in idxs {
        let Some((owner, cls_marker, _, _, fact)) = prov.classifications.get(idx) else {
            continue;
        };
        if !crate::identity::is_owner_visible(prov.visible_modules, *owner) {
            continue;
        }
        // Only published provider-result rules (written `classification`, definition
        // result annotations, and `construction` realizations) live in `published_facts`
        // with matching `(owner, fact)`. Generated predicate forward views (`*_view_*`)
        // and `__sep_carrier` are `RegisteredDefinition` rules, never `FormationProviderRule`.
        if !matches!(
            prov.published_facts.get_with_owner(cls_marker.as_str()),
            Some((fact_owner, published)) if fact_owner == *owner && published == fact
        ) {
            continue;
        }
        let mut concl = fact.term();
        let mut binder_count = 0usize;
        let mut non_set_binder = false;
        loop {
            match concl {
                CanonicalTerm::Forall(CoreType::Set, b) => {
                    binder_count += 1;
                    concl = b.as_ref();
                }
                CanonicalTerm::Forall(_, _) => {
                    non_set_binder = true;
                    break;
                }
                CanonicalTerm::Imp(_, r) => concl = r.as_ref(),
                _ => break,
            }
        }
        if non_set_binder {
            continue;
        }
        let mut c_stack = vec![concl];
        let mut c_seen: HashSet<usize> = HashSet::new();
        while let Some(cc) = c_stack.pop() {
            if !c_seen.insert(cc as *const _ as usize) {
                continue;
            }
            if let CanonicalTerm::And(l, r) = cc {
                c_stack.push(r.as_ref());
                c_stack.push(l.as_ref());
                continue;
            }
            let (ch, cargs) = cc.application_spine();
            if let CanonicalTerm::Global(pred_id) = ch {
                if let Some(&subj) = cargs.first() {
                    if let Some(marker) = reg.schema_marker_for_pred_id(*pred_id, cargs.len()) {
                        let (sh, sargs) = peel_identity_lambda(subj).application_spine();
                        if matches!(sh, CanonicalTerm::Global(g) if g == gid)
                            && all_binders_free_in_atom(cc, binder_count)
                            && match_provider_args(&sargs, &args, binder_count)
                        {
                            return Some(marker.to_string());
                        }
                    }
                }
            }
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn is_known_structure_term(
    term: &CanonicalTerm<GlobalId>,
    depth: usize,
    scope_len: usize,
    known_struct_positions: &HashSet<usize>,
    asserted_structs: &[(usize, CanonicalTerm<GlobalId>)],
    closure: &ObjectClosure,
    env: ElaborationEnv<'_>,
    cache: &StructureSoundnessCache,
) -> bool {
    domain_may_match(term, DOMAIN_WORK, |core| {
        if let CanonicalTerm::Bound(idx) = core {
            if *idx >= depth {
                if let Some(pos) = scope_len.checked_sub(1 + (*idx - depth)) {
                    if known_struct_positions.contains(&pos) {
                        return true;
                    }
                }
            }
        }
        if !cache.selectors.is_empty() {
            if let Some(entries) = recognize_record_aggregate(core) {
                if !entries.is_empty()
                    && entries.iter().all(|(sel, _)| cache.selectors.contains(sel))
                {
                    return true;
                }
            }
            if matches!(core, CanonicalTerm::App(_, _)) {
                if let Some((_, sels)) = recognize_canonical_record_reduct(core) {
                    if !sels.is_empty() && cache.all_selectors_registered(&sels) {
                        return true;
                    }
                }
            }
        }
        if let Some(sg) = env.struct_globals {
            if !sg.is_empty() {
                let (head, args) = core.application_spine();
                if let CanonicalTerm::Global(gid) = head {
                    if sg.contains_key(gid) {
                        if let Some(info) = closure.lookup_id(*gid) {
                            if core_type_after_args(&info.core_type, args.len())
                                == Some(&CoreType::Set)
                            {
                                return true;
                            }
                        }
                    }
                }
            }
        }
        // Check visible `Classification` structure-provider rules (matching Haskell
        // `providerStructureResults`, `Elaboration.hs:8033-8047`, `R12-G6-7`, `R13-G3-F6`), covering
        // both opaque `signature`s and cross-module classifications (incl. interleaved `Forall`/`Imp`).
        if provider_struct_marker_for_core(core, closure, env).is_some() {
            return true;
        }
        for (entry_depth, subj) in asserted_structs {
            if depth >= *entry_depth && terms_equal_shifted(subj, depth - *entry_depth, core) {
                return true;
            }
        }
        false
    })
}

enum CheckTask<'a> {
    Visit(TermRef<'a>, usize),
    ActivateAsserted(Vec<CanonicalTerm<GlobalId>>, usize),
    PopAsserted(usize, u64),
}

fn run_canonical_check(
    closure: &ObjectClosure,
    scope: &ElaborationScope,
    term: &CanonicalTerm<GlobalId>,
    env: ElaborationEnv<'_>,
    cache: &StructureSoundnessCache,
    memo: &mut HashMap<(GlobalId, usize, usize), bool>,
) -> Result<(), ElaborationError> {
    let owners = scope.struct_owners_snapshot();
    let has_sg = env.struct_globals.is_some_and(|m| !m.is_empty());
    let has_struct_defs = !cache.selectors.is_empty() || !cache.schema_preds.is_empty();
    if owners.is_empty() && !has_sg && !has_struct_defs {
        return Ok(());
    }

    let scope_len = scope.binder_types().len();
    let known_struct_positions: HashSet<usize> =
        owners.into_iter().map(|(pos, _, _)| pos).collect();
    let abbrs = env.abbreviations.filter(|m| !m.is_empty());
    let collect_guard_subjs =
        |g: &CanonicalTerm<GlobalId>, out: &mut Vec<CanonicalTerm<GlobalId>>| {
            let Some(reg) = env.structures else {
                return;
            };
            collect_positive_schema_subjects(g, Some(reg), out);
            if let Some(ab) = abbrs {
                if let Ok(inlined) = crate::elaboration::inline_abbreviations_pub(g, ab) {
                    if inlined != *g {
                        collect_positive_schema_subjects(&inlined, Some(reg), out);
                    }
                }
            }
        };
    let mut asserted_structs: Vec<(usize, CanonicalTerm<GlobalId>)> = Vec::new();
    if env.structures.is_some() {
        let mut raw_subjs = Vec::new();
        for g in scope.current_guards_shifted() {
            collect_guard_subjs(&g, &mut raw_subjs);
        }
        for s in raw_subjs {
            if !asserted_structs
                .iter()
                .any(|(d, prev)| *d == 0 && prev == &s)
            {
                asserted_structs.push((0, s));
            }
        }
    }

    let mut arg_inline_memo: HashMap<usize, Option<Arc<CanonicalTerm<GlobalId>>>> = HashMap::new();
    let mut seen: HashSet<(usize, usize, u64)> = HashSet::new();
    // Intern active `(depth, subject)` sets by content so duplicate branches (e.g.
    // `Connective::ExclusiveOr`) sharing identical asserted-structure sets hit `seen`
    // in O(V) instead of blowing up `O(2^k)` (`R13-G3-F5`).
    let mut epoch_intern: HashMap<Vec<(usize, CanonicalTerm<GlobalId>)>, u64> = HashMap::new();
    let mut initial_key = asserted_structs.clone();
    initial_key.sort();
    initial_key.dedup();
    epoch_intern.insert(initial_key, 0);
    let mut keep_alive: Vec<Arc<CanonicalTerm<GlobalId>>> = Vec::new();
    let mut asserted_epoch = 0u64;
    let mut next_epoch = 0u64;
    let mut stack: Vec<CheckTask<'_>> = vec![CheckTask::Visit(TermRef::Borrowed(term), 0)];

    while let Some(task) = stack.pop() {
        match task {
            CheckTask::ActivateAsserted(subjs, depth) => {
                let mut added_any = false;
                for s in subjs {
                    let already = asserted_structs.iter().any(|(entry_d, prev)| {
                        depth >= *entry_d && terms_equal_shifted(prev, depth - *entry_d, &s)
                    });
                    if !already {
                        asserted_structs.push((depth, s));
                        added_any = true;
                    }
                }
                if added_any {
                    let mut canon_key = asserted_structs.clone();
                    canon_key.sort();
                    canon_key.dedup();
                    asserted_epoch = *epoch_intern.entry(canon_key).or_insert_with(|| {
                        next_epoch = next_epoch.wrapping_add(1);
                        next_epoch
                    });
                }
            }
            CheckTask::PopAsserted(prev_len, prev_epoch) => {
                asserted_structs.truncate(prev_len);
                asserted_epoch = prev_epoch;
            }
            CheckTask::Visit(cur_ref, depth) => {
                if !seen.insert((cur_ref.ptr(), depth, asserted_epoch)) {
                    continue;
                }
                cur_ref.pin_if_owned(&mut keep_alive);
                if let Some(subject) = recognize_structure_encoding(cur_ref.as_ref(), cache) {
                    stack.push(CheckTask::Visit(TermRef::Owned(Arc::new(subject)), depth));
                    continue;
                }
                if !cache.selectors.is_empty() {
                    if let Some(entries) = recognize_record_aggregate(cur_ref.as_ref()) {
                        if !entries.is_empty()
                            && entries.iter().all(|(sel, _)| cache.selectors.contains(sel))
                        {
                            for (_, val) in entries.into_iter().rev() {
                                stack.push(CheckTask::Visit(TermRef::Owned(Arc::new(val)), depth));
                            }
                            continue;
                        }
                    }
                }
                let mut arg_is_struct = |arg: &CanonicalTerm<GlobalId>,
                                         asserted: &[(usize, CanonicalTerm<GlobalId>)]|
                 -> bool {
                    if is_known_structure_term(
                        arg,
                        depth,
                        scope_len,
                        &known_struct_positions,
                        asserted,
                        closure,
                        env,
                        cache,
                    ) {
                        return true;
                    }
                    // Check abbreviation-expanded argument before an outer constant
                    // abbreviation like `\drop{x}{y} := x` can erase it (`R13-G3-F2`).
                    // Only reached when the parameter position is actually a membership
                    // domain, and memoized by `arg` pointer to stay O(V) on DAGs.
                    if let Some(ab) = abbrs {
                        let arg_ptr = arg as *const CanonicalTerm<GlobalId> as usize;
                        let entry = arg_inline_memo.entry(arg_ptr).or_insert_with(|| {
                            crate::elaboration::inline_abbreviations_pub(arg, ab)
                                .ok()
                                .filter(|inl| inl != arg)
                                .map(Arc::new)
                        });
                        if let Some(inlined) = entry.as_deref() {
                            if is_known_structure_term(
                                inlined,
                                depth,
                                scope_len,
                                &known_struct_positions,
                                asserted,
                                closure,
                                env,
                                cache,
                            ) {
                                return true;
                            }
                        }
                    }
                    false
                };
                let mut check_app = |function: &CanonicalTerm<GlobalId>,
                                     arguments: &[&CanonicalTerm<GlobalId>],
                                     asserted: &[(usize, CanonicalTerm<GlobalId>)],
                                     memo: &mut HashMap<(GlobalId, usize, usize), bool>|
                 -> Result<(), ElaborationError> {
                    if matches!(
                        function,
                        CanonicalTerm::Intrinsic(CoreIntrinsicTag::FamilyUnion)
                    ) {
                        if let Some(&dom) = arguments.first() {
                            if literal_family_any(dom, |elem| arg_is_struct(elem, asserted)) {
                                return Err(ElaborationError::StructureSoundness(
                                        "family union cannot unpack a family containing a raw structure; use \\carrier[...]".into(),
                                    ));
                            }
                            if let Some(ab) = abbrs {
                                // Check whether `dom` itself or any nested tail along its literal
                                // family spine references an abbreviation (`R15-G3-P2-2`), pinning
                                // the inlined term in `arg_inline_memo` to prevent raw-pointer ABA.
                                let has_abbr_on_spine = {
                                    let mut cur = dom;
                                    let mut hit = false;
                                    loop {
                                        cur = peel_identity_lambda(cur);
                                        let (h, args) = cur.application_spine();
                                        if let CanonicalTerm::Global(g) = h {
                                            if ab.contains_key(g) {
                                                hit = true;
                                            }
                                            break;
                                        }
                                        if let (
                                            CanonicalTerm::Intrinsic(CoreIntrinsicTag::FamilyUnion),
                                            [inner],
                                        ) = (h, args.as_slice())
                                        {
                                            let inner_p = peel_identity_lambda(inner);
                                            let (ih, iargs) = inner_p.application_spine();
                                            if let CanonicalTerm::Global(g) = ih {
                                                if ab.contains_key(g) {
                                                    hit = true;
                                                }
                                                break;
                                            }
                                            if let (
                                                CanonicalTerm::Intrinsic(CoreIntrinsicTag::PairSet),
                                                [first, rest],
                                            ) = (ih, iargs.as_slice())
                                            {
                                                if let CanonicalTerm::Global(g) =
                                                    peel_identity_lambda(first)
                                                        .application_spine()
                                                        .0
                                                {
                                                    if ab.contains_key(g) {
                                                        hit = true;
                                                        break;
                                                    }
                                                }
                                                cur = rest;
                                                continue;
                                            }
                                        }
                                        break;
                                    }
                                    hit
                                };
                                if has_abbr_on_spine {
                                    // Call `is_known_structure_term` directly (never inserting
                                    // temporary `dom_inl` pointers into `arg_inline_memo`,
                                    // eliminating raw-pointer ABA, `R15-G3-P2-2`).
                                    if let Ok(dom_inl) =
                                        crate::elaboration::inline_abbreviations_pub(dom, ab)
                                    {
                                        if dom_inl != *dom
                                            && literal_family_any(&dom_inl, |elem| {
                                                is_known_structure_term(
                                                    elem,
                                                    depth,
                                                    scope_len,
                                                    &known_struct_positions,
                                                    asserted,
                                                    closure,
                                                    env,
                                                    cache,
                                                )
                                            })
                                        {
                                            return Err(ElaborationError::StructureSoundness(
                                                "family union cannot unpack a family containing a raw structure; use \\carrier[...]".into(),
                                            ));
                                        }
                                    }
                                }
                            }
                        }
                    }
                    let arg_len = arguments.len();
                    for (idx, &arg) in arguments.iter().enumerate() {
                        // Check cheap parameter-position filter BEFORE `arg_is_struct`
                        // so abbreviation expansion never runs on non-domain slots.
                        let forbidden = match function {
                            CanonicalTerm::Intrinsic(tag) => {
                                membership_domain_argument(*tag) == Some(idx)
                            }
                            CanonicalTerm::Global(gid) => {
                                if cache.is_excluded(*gid) {
                                    false
                                } else if let Some(def) = closure
                                    .lookup_id(*gid)
                                    .and_then(|info| info.definition.as_ref())
                                {
                                    let key = (*gid, idx, arg_len);
                                    if let Some(&cached) = memo.get(&key) {
                                        cached
                                    } else {
                                        let used = run_lambda_param_check(
                                            closure,
                                            cache,
                                            memo,
                                            idx,
                                            arg_len,
                                            def.term(),
                                        );
                                        memo.insert(key, used);
                                        used
                                    }
                                } else {
                                    false
                                }
                            }
                            CanonicalTerm::Lam(_, _) => {
                                run_lambda_param_check(closure, cache, memo, idx, arg_len, function)
                            }
                            CanonicalTerm::Bound(_)
                            | CanonicalTerm::LogicalSelect(_)
                            | CanonicalTerm::OpaqueInteger(_)
                            | CanonicalTerm::Falsum
                            | CanonicalTerm::Truth
                            | CanonicalTerm::Not(_)
                            | CanonicalTerm::And(_, _)
                            | CanonicalTerm::Or(_, _)
                            | CanonicalTerm::Imp(_, _)
                            | CanonicalTerm::Forall(_, _)
                            | CanonicalTerm::Exists(_, _)
                            | CanonicalTerm::Eq(_, _, _)
                            | CanonicalTerm::App(_, _) => false,
                        };
                        if forbidden && arg_is_struct(arg, asserted) {
                            return Err(ElaborationError::StructureSoundness(
                                    "cannot inspect a raw structure as a set-membership domain; use \\carrier[...]".into(),
                                ));
                        }
                    }
                    Ok(())
                };

                match cur_ref {
                    TermRef::Borrowed(cur) => match cur {
                        CanonicalTerm::App(_, _) => {
                            let (function, arguments) = cur.application_spine();
                            check_app(function, &arguments, &asserted_structs, memo)?;
                            for &arg in arguments.iter().rev() {
                                stack.push(CheckTask::Visit(TermRef::Borrowed(arg), depth));
                            }
                            stack.push(CheckTask::Visit(TermRef::Borrowed(function), depth));
                        }
                        CanonicalTerm::Imp(ant, con) | CanonicalTerm::And(ant, con) => {
                            let mut new_subjs = Vec::new();
                            collect_guard_subjs(ant.as_ref(), &mut new_subjs);
                            if new_subjs.is_empty() {
                                stack
                                    .push(CheckTask::Visit(TermRef::Borrowed(con.as_ref()), depth));
                                stack
                                    .push(CheckTask::Visit(TermRef::Borrowed(ant.as_ref()), depth));
                            } else {
                                let prev_len = asserted_structs.len();
                                let prev_epoch = asserted_epoch;
                                stack.push(CheckTask::PopAsserted(prev_len, prev_epoch));
                                stack
                                    .push(CheckTask::Visit(TermRef::Borrowed(con.as_ref()), depth));
                                stack.push(CheckTask::ActivateAsserted(new_subjs, depth));
                                stack
                                    .push(CheckTask::Visit(TermRef::Borrowed(ant.as_ref()), depth));
                            }
                        }
                        CanonicalTerm::Or(l, r) | CanonicalTerm::Eq(_, l, r) => {
                            stack.push(CheckTask::Visit(TermRef::Borrowed(r.as_ref()), depth));
                            stack.push(CheckTask::Visit(TermRef::Borrowed(l.as_ref()), depth));
                        }
                        CanonicalTerm::Not(inner) => {
                            stack.push(CheckTask::Visit(TermRef::Borrowed(inner.as_ref()), depth));
                        }
                        CanonicalTerm::Lam(_, body)
                        | CanonicalTerm::Forall(_, body)
                        | CanonicalTerm::Exists(_, body) => {
                            stack.push(CheckTask::Visit(
                                TermRef::Borrowed(body.as_ref()),
                                depth.saturating_add(1),
                            ));
                        }
                        CanonicalTerm::Bound(_)
                        | CanonicalTerm::Global(_)
                        | CanonicalTerm::Intrinsic(_)
                        | CanonicalTerm::LogicalSelect(_)
                        | CanonicalTerm::OpaqueInteger(_)
                        | CanonicalTerm::Falsum
                        | CanonicalTerm::Truth => {}
                    },
                    TermRef::Owned(cur) => match cur.as_ref() {
                        CanonicalTerm::App(_, _) => {
                            let (func_arc, arg_arcs) = application_spine_arc(&cur);
                            let arg_refs: Vec<&CanonicalTerm<GlobalId>> =
                                arg_arcs.iter().map(Arc::as_ref).collect();
                            check_app(func_arc.as_ref(), &arg_refs, &asserted_structs, memo)?;
                            for arg in arg_arcs.into_iter().rev() {
                                stack.push(CheckTask::Visit(TermRef::Owned(arg), depth));
                            }
                            stack.push(CheckTask::Visit(TermRef::Owned(func_arc), depth));
                        }
                        CanonicalTerm::Imp(ant, con) | CanonicalTerm::And(ant, con) => {
                            let mut new_subjs = Vec::new();
                            collect_guard_subjs(ant.as_ref(), &mut new_subjs);
                            if new_subjs.is_empty() {
                                stack
                                    .push(CheckTask::Visit(TermRef::Owned(Arc::clone(con)), depth));
                                stack
                                    .push(CheckTask::Visit(TermRef::Owned(Arc::clone(ant)), depth));
                            } else {
                                let prev_len = asserted_structs.len();
                                let prev_epoch = asserted_epoch;
                                stack.push(CheckTask::PopAsserted(prev_len, prev_epoch));
                                stack
                                    .push(CheckTask::Visit(TermRef::Owned(Arc::clone(con)), depth));
                                stack.push(CheckTask::ActivateAsserted(new_subjs, depth));
                                stack
                                    .push(CheckTask::Visit(TermRef::Owned(Arc::clone(ant)), depth));
                            }
                        }
                        CanonicalTerm::Or(l, r) | CanonicalTerm::Eq(_, l, r) => {
                            stack.push(CheckTask::Visit(TermRef::Owned(Arc::clone(r)), depth));
                            stack.push(CheckTask::Visit(TermRef::Owned(Arc::clone(l)), depth));
                        }
                        CanonicalTerm::Not(inner) => {
                            stack.push(CheckTask::Visit(TermRef::Owned(Arc::clone(inner)), depth));
                        }
                        CanonicalTerm::Lam(_, body)
                        | CanonicalTerm::Forall(_, body)
                        | CanonicalTerm::Exists(_, body) => {
                            stack.push(CheckTask::Visit(
                                TermRef::Owned(Arc::clone(body)),
                                depth.saturating_add(1),
                            ));
                        }
                        CanonicalTerm::Bound(_)
                        | CanonicalTerm::Global(_)
                        | CanonicalTerm::Intrinsic(_)
                        | CanonicalTerm::LogicalSelect(_)
                        | CanonicalTerm::OpaqueInteger(_)
                        | CanonicalTerm::Falsum
                        | CanonicalTerm::Truth => {}
                    },
                }
            }
        }
    }
    Ok(())
}

/// Unified post-elaboration structure carrier-domain check on a `CanonicalTerm<GlobalId>`
/// in `scope`, matching Haskell Felix `Elaboration.hs:7986-8234`.
pub(crate) fn check_canonical_structure_soundness(
    closure: &ObjectClosure,
    scope: &ElaborationScope,
    term: &CanonicalTerm<GlobalId>,
    env: ElaborationEnv<'_>,
) -> Result<(), ElaborationError> {
    with_synced_cache(env, |cache| {
        let mut memo = std::mem::take(&mut cache.param_memo);
        let res = run_canonical_check(closure, scope, term, env, cache, &mut memo);
        cache.param_memo = memo;
        res
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::declaration::{parse_test_blocks, CheckingError, ModuleDriver};

    fn check(prefix: &str, term: &str) -> Result<(), CheckingError> {
        let source = format!(
            r"{prefix}
            \begin{{theorem}}\label{{check_domain}}
              Let $G$ be a onesorted structure.
              Then $ {term} = {term} $.
            \end{{theorem}}
            \begin{{proof}} Follows. \end{{proof}}"
        );
        ModuleDriver::new().check_blocks(&parse_test_blocks(&source), false)
    }

    #[test]
    fn domain_checks_follow_local_lambda_returns_without_unfolding_named_definitions() {
        for domain in [
            "G",
            r"\Apply{\fun{x:\Set}{x}}{G}",
            r"\Apply{\fun{x:\Set}{G}}{\emptyset}",
            r"\Apply{\Apply{\fun{x:\Set}{\fun{y:\Set}{x}}}{G}}{\emptyset}",
            r"\Apply{\Apply{\fun{x:\Set}{\fun{y:\Set}{y}}}{\emptyset}}{G}",
            r"\Apply{\fun{f:\Set \to \Set}{\Apply{f}{\emptyset}}}{\fun{y:\Set}{G}}",
        ] {
            let result = check("", &format!(r"\pow{{{domain}}}"));
            assert!(
                matches!(
                    result,
                    Err(CheckingError::Elaboration(
                        ElaborationError::StructureSoundness(_)
                    ))
                ),
                "{domain}: {result:?}"
            );
        }
        for domain in [
            r"\carrier[G]",
            r"\Apply{\fun{x:\Set}{\carrier[G]}}{\emptyset}",
            r"\Apply{\Apply{\fun{x:\Set}{\fun{y:\Set}{y}}}{G}}{\emptyset}",
            r"\Apply{\fun{f:\Set \to \Set}{\Apply{f}{\emptyset}}}{\fun{y:\Set}{\carrier[G]}}",
        ] {
            check("", &format!(r"\pow{{{domain}}}")).unwrap();
        }
        check(
            r"\begin{definition}\label{myid} $\myid{x}=x$. \end{definition}",
            r"\pow{\myid{G}}",
        )
        .unwrap();
        assert!(matches!(
            check(
                r"\begin{abbreviation}\label{myid} $\myid{x}=x$. \end{abbreviation}",
                r"\pow{\myid{G}}",
            ),
            Err(CheckingError::Elaboration(
                ElaborationError::StructureSoundness(_)
            ))
        ));
    }

    #[test]
    fn an_asserted_structure_cannot_be_used_as_a_raw_domain_through_a_local_return() {
        let blocks = parse_test_blocks(
            r"\begin{theorem}\label{local_return}
                Let $G$ be a set. Suppose $G$ is a onesorted structure.
                Then $\emptyset\in\Apply{\fun{x:\Set}{G}}{\emptyset}$.
              \end{theorem}",
        );
        assert!(matches!(
            ModuleDriver::new().check_blocks(&blocks, false),
            Err(CheckingError::Elaboration(
                ElaborationError::StructureSoundness(_)
            ))
        ));
    }

    #[test]
    fn incomplete_local_reduction_cannot_certify_a_safe_domain() {
        use crate::kernel_helpers::empty;
        let term = CanonicalTerm::app(CanonicalTerm::lam(CoreType::Set, empty()), empty());
        let never = |_: &CanonicalTerm<GlobalId>| false;
        assert!(domain_may_match(&term, 0, never));
        assert!(domain_may_match(&term, 1, never));
        assert!(!domain_may_match(&term, DOMAIN_WORK, never));
    }

    #[test]
    fn domain_parameter_analysis_keeps_the_free_index_under_local_binders() {
        use crate::kernel_helpers::{empty, member};
        let lam = |body| CanonicalTerm::lam(CoreType::Set, body);
        let capture = CanonicalTerm::app(lam(CanonicalTerm::Bound(2)), empty());
        let body = lam(lam(member(empty(), capture)));
        let closure = ObjectClosure::new();
        for (index, expected) in [(0, true), (1, false)] {
            assert_eq!(
                lambda_parameter_used_as_membership_domain(
                    &closure,
                    ElaborationEnv::default(),
                    index,
                    2,
                    &body,
                ),
                expected,
            );
        }
    }
}
