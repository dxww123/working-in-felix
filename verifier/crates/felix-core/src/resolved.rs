//! Branded lifetime-region Core builder (`Felix.Checking.Core.Resolved`).
//!
//! Uses an invariant lifetime `'id` (`PhantomData<fn(&'id ()) -> &'id ()>`) so
//! `LocalRef<'id>` and `CheckedExpr<'id, G>` cannot escape their
//! `run_closed_builder` region or be mixed across regions, enforced at compile time.

use std::collections::{BTreeMap, HashSet};
use std::convert::Infallible;
use std::fmt;
use std::marker::PhantomData;
use std::sync::Arc;

use crate::checked::{check_canonical_core, FrozenCheckedCore};
use crate::global_typing::{empty_global_typing, GlobalTyping};
use crate::term::CanonicalTerm;
use crate::types::{CoreCheckError, CoreIntrinsicTag, CoreType};

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
struct Brand<'id>(PhantomData<fn(&'id ()) -> &'id ()>);

impl<'id> Brand<'id> {
    #[inline]
    fn new() -> Self {
        Self(PhantomData)
    }
}

/// Stable local binder handle confined to one `'id` region.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LocalRef<'id> {
    _brand: Brand<'id>,
    scope_id: usize,
    local_id: usize,
    core_type: CoreType,
}

impl<'id> LocalRef<'id> {
    #[inline]
    pub fn core_type(&self) -> &CoreType {
        &self.core_type
    }
}

/// Internal resolved syntax before freezing to de Bruijn `CanonicalTerm`.
#[derive(Clone)]
enum ResolvedTerm<G> {
    Local(usize), // local_id
    Global(G),
    Closed(CanonicalTerm<G>),
    Intrinsic(CoreIntrinsicTag),
    App(Arc<ResolvedTerm<G>>, Arc<ResolvedTerm<G>>),
    Lam(usize, CoreType, Arc<ResolvedTerm<G>>),
    Falsum,
    Not(Arc<ResolvedTerm<G>>),
    And(Arc<ResolvedTerm<G>>, Arc<ResolvedTerm<G>>),
    Or(Arc<ResolvedTerm<G>>, Arc<ResolvedTerm<G>>),
    Imp(Arc<ResolvedTerm<G>>, Arc<ResolvedTerm<G>>),
    Eq(CoreType, Arc<ResolvedTerm<G>>, Arc<ResolvedTerm<G>>),
    Forall(usize, CoreType, Arc<ResolvedTerm<G>>),
    Exists(usize, CoreType, Arc<ResolvedTerm<G>>),
}

impl<G> Drop for ResolvedTerm<G> {
    fn drop(&mut self) {
        #[inline]
        fn is_leaf<G>(t: &ResolvedTerm<G>) -> bool {
            matches!(
                t,
                ResolvedTerm::Local(_)
                    | ResolvedTerm::Global(_)
                    | ResolvedTerm::Closed(_)
                    | ResolvedTerm::Intrinsic(_)
                    | ResolvedTerm::Falsum
            )
        }
        if is_leaf(self) {
            return;
        }
        let sentinel: Arc<ResolvedTerm<G>> = Arc::new(ResolvedTerm::Falsum);
        let mut stack: Vec<Arc<ResolvedTerm<G>>> = Vec::new();
        let peel = |term: &mut ResolvedTerm<G>,
                    sentinel: &Arc<ResolvedTerm<G>>,
                    stack: &mut Vec<Arc<ResolvedTerm<G>>>| {
            match term {
                ResolvedTerm::App(l, r)
                | ResolvedTerm::And(l, r)
                | ResolvedTerm::Or(l, r)
                | ResolvedTerm::Imp(l, r)
                | ResolvedTerm::Eq(_, l, r) => {
                    if !is_leaf(r) {
                        stack.push(std::mem::replace(r, Arc::clone(sentinel)));
                    }
                    if !is_leaf(l) {
                        stack.push(std::mem::replace(l, Arc::clone(sentinel)));
                    }
                }
                ResolvedTerm::Lam(_, _, b)
                | ResolvedTerm::Not(b)
                | ResolvedTerm::Forall(_, _, b)
                | ResolvedTerm::Exists(_, _, b) => {
                    if !is_leaf(b) {
                        stack.push(std::mem::replace(b, Arc::clone(sentinel)));
                    }
                }
                ResolvedTerm::Local(_)
                | ResolvedTerm::Global(_)
                | ResolvedTerm::Closed(_)
                | ResolvedTerm::Intrinsic(_)
                | ResolvedTerm::Falsum => {}
            }
        };
        peel(self, &sentinel, &mut stack);
        while let Some(child) = stack.pop() {
            if let Ok(mut inner) = Arc::try_unwrap(child) {
                peel(&mut inner, &sentinel, &mut stack);
            }
        }
    }
}

impl<G: fmt::Debug> fmt::Debug for ResolvedTerm<G> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        enum Piece<'a, G> {
            Term(&'a ResolvedTerm<G>),
            Closed(&'a CanonicalTerm<G>),
            Type(&'a CoreType),
            Lit(&'static str),
        }
        let mut stack = vec![Piece::Term(self)];
        let mut remaining = crate::types::MAX_DEBUG_NODES;
        while let Some(piece) = stack.pop() {
            match piece {
                Piece::Lit(s) => f.write_str(s)?,
                Piece::Type(ty) => ty.fmt_debug_bounded(f, &mut remaining)?,
                Piece::Closed(c) => c.fmt_debug_bounded(f, &mut remaining)?,
                Piece::Term(node) => {
                    if remaining == 0 {
                        f.write_str("<...>")?;
                        continue;
                    }
                    remaining -= 1;
                    match node {
                        ResolvedTerm::Local(id) => write!(f, "Local({id})")?,
                        ResolvedTerm::Global(g) => write!(f, "Global({g:?})")?,
                        ResolvedTerm::Closed(c) => {
                            stack.push(Piece::Lit(")"));
                            stack.push(Piece::Closed(c));
                            stack.push(Piece::Lit("Closed("));
                        }
                        ResolvedTerm::Intrinsic(tag) => write!(f, "Intrinsic({tag:?})")?,
                        ResolvedTerm::Falsum => f.write_str("Falsum")?,
                        ResolvedTerm::App(l, r) => {
                            stack.push(Piece::Lit(")"));
                            stack.push(Piece::Term(r));
                            stack.push(Piece::Lit(", "));
                            stack.push(Piece::Term(l));
                            stack.push(Piece::Lit("App("));
                        }
                        ResolvedTerm::Lam(id, ty, b) => {
                            stack.push(Piece::Lit(")"));
                            stack.push(Piece::Term(b));
                            stack.push(Piece::Lit(", "));
                            stack.push(Piece::Type(ty));
                            write!(f, "Lam({id}, ")?;
                        }
                        ResolvedTerm::Not(p) => {
                            stack.push(Piece::Lit(")"));
                            stack.push(Piece::Term(p));
                            stack.push(Piece::Lit("Not("));
                        }
                        ResolvedTerm::And(l, r) => {
                            stack.push(Piece::Lit(")"));
                            stack.push(Piece::Term(r));
                            stack.push(Piece::Lit(", "));
                            stack.push(Piece::Term(l));
                            stack.push(Piece::Lit("And("));
                        }
                        ResolvedTerm::Or(l, r) => {
                            stack.push(Piece::Lit(")"));
                            stack.push(Piece::Term(r));
                            stack.push(Piece::Lit(", "));
                            stack.push(Piece::Term(l));
                            stack.push(Piece::Lit("Or("));
                        }
                        ResolvedTerm::Imp(l, r) => {
                            stack.push(Piece::Lit(")"));
                            stack.push(Piece::Term(r));
                            stack.push(Piece::Lit(", "));
                            stack.push(Piece::Term(l));
                            stack.push(Piece::Lit("Imp("));
                        }
                        ResolvedTerm::Eq(ty, l, r) => {
                            stack.push(Piece::Lit(")"));
                            stack.push(Piece::Term(r));
                            stack.push(Piece::Lit(", "));
                            stack.push(Piece::Term(l));
                            stack.push(Piece::Lit(", "));
                            stack.push(Piece::Type(ty));
                            stack.push(Piece::Lit("Eq("));
                        }
                        ResolvedTerm::Forall(id, ty, b) => {
                            stack.push(Piece::Lit(")"));
                            stack.push(Piece::Term(b));
                            stack.push(Piece::Lit(", "));
                            stack.push(Piece::Type(ty));
                            write!(f, "Forall({id}, ")?;
                        }
                        ResolvedTerm::Exists(id, ty, b) => {
                            stack.push(Piece::Lit(")"));
                            stack.push(Piece::Term(b));
                            stack.push(Piece::Lit(", "));
                            stack.push(Piece::Type(ty));
                            write!(f, "Exists({id}, ")?;
                        }
                    }
                }
            }
        }
        Ok(())
    }
}

/// Type-checked resolved expression confined to one `'id` region and one scope.
#[derive(Clone, Debug)]
pub struct CheckedExpr<'id, G> {
    _brand: Brand<'id>,
    owner_scope_id: usize,
    core_type: CoreType,
    term: ResolvedTerm<G>,
}

impl<'id, G> CheckedExpr<'id, G> {
    #[inline]
    pub fn core_type(&self) -> &CoreType {
        &self.core_type
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CoreBuilderError<G> {
    CheckError(CoreCheckError),
    InactiveLocal,
    InactiveExpression,
    GlobalNotVisible(G),
    CheckedIngressRejected(CoreCheckError),
    IdentityExhausted,
    ActivePathInvariant,
    ResolvedFreezeInvariant,
}

#[derive(Debug)]
pub struct CoreBuilder<'id, G> {
    _brand: Brand<'id>,
    global_typing: GlobalTyping<G>,
    seen_globals: std::cell::RefCell<BTreeMap<G, CoreType>>,
    root_scope_id: usize,
    /// Stack of active `(scope_id, local_id, core_type)` binders, outermost first.
    active_binders: Vec<(usize, usize, CoreType)>,
    active_scopes: HashSet<usize>,
    next_scope_id: usize,
    next_local_id: usize,
}

impl<'id, G: Clone + Ord> CoreBuilder<'id, G> {
    fn record_global_type(&self, global: &G, ty: &CoreType) -> Result<(), CoreCheckError> {
        let mut seen = self.seen_globals.borrow_mut();
        if let Some(prev) = seen.get(global) {
            if prev != ty {
                return Err(CoreCheckError::InconsistentGlobalTyping {
                    expected: prev.clone(),
                    actual: ty.clone(),
                });
            }
        } else {
            seen.insert(global.clone(), ty.clone());
        }
        Ok(())
    }

    fn current_scope_id(&self) -> usize {
        self.active_binders
            .last()
            .map_or(self.root_scope_id, |(sid, _, _)| *sid)
    }

    fn require_active_expr(&self, expr: &CheckedExpr<'id, G>) -> Result<(), CoreBuilderError<G>> {
        if self.active_scopes.contains(&expr.owner_scope_id) {
            Ok(())
        } else {
            Err(CoreBuilderError::InactiveExpression)
        }
    }

    pub fn use_local(
        &self,
        local: &LocalRef<'id>,
    ) -> Result<CheckedExpr<'id, G>, CoreBuilderError<G>> {
        if !self.active_scopes.contains(&local.scope_id) {
            return Err(CoreBuilderError::InactiveLocal);
        }
        Ok(CheckedExpr {
            _brand: Brand::new(),
            owner_scope_id: self.current_scope_id(),
            core_type: local.core_type.clone(),
            term: ResolvedTerm::Local(local.local_id),
        })
    }

    pub fn use_global(&self, global: G) -> Result<CheckedExpr<'id, G>, CoreBuilderError<G>> {
        let Some(ty) = self.global_typing.lookup(&global) else {
            return Err(CoreBuilderError::GlobalNotVisible(global));
        };
        self.record_global_type(&global, &ty)
            .map_err(CoreBuilderError::CheckError)?;
        Ok(CheckedExpr {
            _brand: Brand::new(),
            owner_scope_id: self.current_scope_id(),
            core_type: ty,
            term: ResolvedTerm::Global(global),
        })
    }

    pub fn embed_closed(
        &self,
        frozen: &FrozenCheckedCore<G>,
    ) -> Result<CheckedExpr<'id, G>, CoreBuilderError<G>> {
        let admitted = frozen
            .admit(&self.global_typing)
            .map_err(CoreBuilderError::CheckedIngressRejected)?;
        for (g, ty) in admitted.global_type_entries() {
            self.record_global_type(g, ty)
                .map_err(CoreBuilderError::CheckedIngressRejected)?;
        }
        Ok(CheckedExpr {
            _brand: Brand::new(),
            owner_scope_id: self.current_scope_id(),
            core_type: admitted.core_type().clone(),
            term: ResolvedTerm::Closed(admitted.term().clone()),
        })
    }

    pub fn intrinsic(
        &self,
        tag: CoreIntrinsicTag,
    ) -> Result<CheckedExpr<'id, G>, CoreBuilderError<G>> {
        Ok(CheckedExpr {
            _brand: Brand::new(),
            owner_scope_id: self.current_scope_id(),
            core_type: tag.core_type(),
            term: ResolvedTerm::Intrinsic(tag),
        })
    }

    pub fn falsum(&self) -> Result<CheckedExpr<'id, G>, CoreBuilderError<G>> {
        Ok(CheckedExpr {
            _brand: Brand::new(),
            owner_scope_id: self.current_scope_id(),
            core_type: CoreType::Prop,
            term: ResolvedTerm::Falsum,
        })
    }

    pub fn apply(
        &self,
        function: CheckedExpr<'id, G>,
        argument: CheckedExpr<'id, G>,
    ) -> Result<CheckedExpr<'id, G>, CoreBuilderError<G>> {
        self.require_active_expr(&function)?;
        self.require_active_expr(&argument)?;
        let res_ty = match &function.core_type {
            CoreType::Arrow(expected, result) => {
                if **expected == argument.core_type {
                    (**result).clone()
                } else {
                    return Err(CoreBuilderError::CheckError(
                        CoreCheckError::ApplicationArgumentTypeMismatch {
                            expected: (**expected).clone(),
                            actual: argument.core_type,
                        },
                    ));
                }
            }
            other => {
                return Err(CoreBuilderError::CheckError(
                    CoreCheckError::AppliedNonFunction(other.clone()),
                ))
            }
        };
        Ok(CheckedExpr {
            _brand: Brand::new(),
            owner_scope_id: self.current_scope_id(),
            core_type: res_ty,
            term: ResolvedTerm::App(Arc::new(function.term), Arc::new(argument.term)),
        })
    }

    pub fn negation(
        &self,
        prop: CheckedExpr<'id, G>,
    ) -> Result<CheckedExpr<'id, G>, CoreBuilderError<G>> {
        self.require_active_expr(&prop)?;
        if prop.core_type != CoreType::Prop {
            return Err(CoreBuilderError::CheckError(
                CoreCheckError::ExpectedCoreType {
                    expected: CoreType::Prop,
                    actual: prop.core_type,
                },
            ));
        }
        Ok(CheckedExpr {
            _brand: Brand::new(),
            owner_scope_id: self.current_scope_id(),
            core_type: CoreType::Prop,
            term: ResolvedTerm::Not(Arc::new(prop.term)),
        })
    }

    pub fn conjunction(
        &self,
        left: CheckedExpr<'id, G>,
        right: CheckedExpr<'id, G>,
    ) -> Result<CheckedExpr<'id, G>, CoreBuilderError<G>> {
        self.require_active_expr(&left)?;
        self.require_active_expr(&right)?;
        if left.core_type != CoreType::Prop {
            return Err(CoreBuilderError::CheckError(
                CoreCheckError::ExpectedCoreType {
                    expected: CoreType::Prop,
                    actual: left.core_type,
                },
            ));
        }
        if right.core_type != CoreType::Prop {
            return Err(CoreBuilderError::CheckError(
                CoreCheckError::ExpectedCoreType {
                    expected: CoreType::Prop,
                    actual: right.core_type,
                },
            ));
        }
        Ok(CheckedExpr {
            _brand: Brand::new(),
            owner_scope_id: self.current_scope_id(),
            core_type: CoreType::Prop,
            term: ResolvedTerm::And(Arc::new(left.term), Arc::new(right.term)),
        })
    }

    pub fn disjunction(
        &self,
        left: CheckedExpr<'id, G>,
        right: CheckedExpr<'id, G>,
    ) -> Result<CheckedExpr<'id, G>, CoreBuilderError<G>> {
        self.require_active_expr(&left)?;
        self.require_active_expr(&right)?;
        if left.core_type != CoreType::Prop {
            return Err(CoreBuilderError::CheckError(
                CoreCheckError::ExpectedCoreType {
                    expected: CoreType::Prop,
                    actual: left.core_type,
                },
            ));
        }
        if right.core_type != CoreType::Prop {
            return Err(CoreBuilderError::CheckError(
                CoreCheckError::ExpectedCoreType {
                    expected: CoreType::Prop,
                    actual: right.core_type,
                },
            ));
        }
        Ok(CheckedExpr {
            _brand: Brand::new(),
            owner_scope_id: self.current_scope_id(),
            core_type: CoreType::Prop,
            term: ResolvedTerm::Or(Arc::new(left.term), Arc::new(right.term)),
        })
    }

    pub fn imply(
        &self,
        premise: CheckedExpr<'id, G>,
        conclusion: CheckedExpr<'id, G>,
    ) -> Result<CheckedExpr<'id, G>, CoreBuilderError<G>> {
        self.require_active_expr(&premise)?;
        self.require_active_expr(&conclusion)?;
        if premise.core_type != CoreType::Prop {
            return Err(CoreBuilderError::CheckError(
                CoreCheckError::ImplicationOperandTypeMismatch(premise.core_type),
            ));
        }
        if conclusion.core_type != CoreType::Prop {
            return Err(CoreBuilderError::CheckError(
                CoreCheckError::ImplicationOperandTypeMismatch(conclusion.core_type),
            ));
        }
        Ok(CheckedExpr {
            _brand: Brand::new(),
            owner_scope_id: self.current_scope_id(),
            core_type: CoreType::Prop,
            term: ResolvedTerm::Imp(Arc::new(premise.term), Arc::new(conclusion.term)),
        })
    }

    pub fn equality(
        &self,
        operand_type: CoreType,
        left: CheckedExpr<'id, G>,
        right: CheckedExpr<'id, G>,
    ) -> Result<CheckedExpr<'id, G>, CoreBuilderError<G>> {
        self.require_active_expr(&left)?;
        self.require_active_expr(&right)?;
        if left.core_type != operand_type {
            return Err(CoreBuilderError::CheckError(
                CoreCheckError::EqualityOperandTypeMismatch {
                    expected: operand_type,
                    actual: left.core_type,
                },
            ));
        }
        if right.core_type != operand_type {
            return Err(CoreBuilderError::CheckError(
                CoreCheckError::EqualityOperandTypeMismatch {
                    expected: operand_type,
                    actual: right.core_type,
                },
            ));
        }
        Ok(CheckedExpr {
            _brand: Brand::new(),
            owner_scope_id: self.current_scope_id(),
            core_type: CoreType::Prop,
            term: ResolvedTerm::Eq(operand_type, Arc::new(left.term), Arc::new(right.term)),
        })
    }

    fn with_binder<F>(
        &mut self,
        binder_type: CoreType,
        build_body: F,
    ) -> Result<(usize, CheckedExpr<'id, G>), CoreBuilderError<G>>
    where
        F: FnOnce(&mut Self, LocalRef<'id>) -> Result<CheckedExpr<'id, G>, CoreBuilderError<G>>,
    {
        let scope_id = self.next_scope_id;
        self.next_scope_id = self
            .next_scope_id
            .checked_add(1)
            .ok_or(CoreBuilderError::IdentityExhausted)?;
        let local_id = self.next_local_id;
        self.next_local_id = self
            .next_local_id
            .checked_add(1)
            .ok_or(CoreBuilderError::IdentityExhausted)?;

        self.active_binders
            .push((scope_id, local_id, binder_type.clone()));
        self.active_scopes.insert(scope_id);

        let local = LocalRef {
            _brand: Brand::new(),
            scope_id,
            local_id,
            core_type: binder_type,
        };
        let result = build_body(self, local);
        let body_valid = result
            .as_ref()
            .is_ok_and(|expr| self.active_scopes.contains(&expr.owner_scope_id));

        self.active_binders.pop();
        self.active_scopes.remove(&scope_id);

        let body = result?;
        if !body_valid {
            return Err(CoreBuilderError::InactiveExpression);
        }
        Ok((local_id, body))
    }

    pub fn lambda<F>(
        &mut self,
        binder_type: CoreType,
        build_body: F,
    ) -> Result<CheckedExpr<'id, G>, CoreBuilderError<G>>
    where
        F: FnOnce(&mut Self, LocalRef<'id>) -> Result<CheckedExpr<'id, G>, CoreBuilderError<G>>,
    {
        let (local_id, body) = self.with_binder(binder_type.clone(), build_body)?;
        Ok(CheckedExpr {
            _brand: Brand::new(),
            owner_scope_id: self.current_scope_id(),
            core_type: CoreType::arrow(binder_type.clone(), body.core_type),
            term: ResolvedTerm::Lam(local_id, binder_type, Arc::new(body.term)),
        })
    }

    pub fn for_all<F>(
        &mut self,
        binder_type: CoreType,
        build_body: F,
    ) -> Result<CheckedExpr<'id, G>, CoreBuilderError<G>>
    where
        F: FnOnce(&mut Self, LocalRef<'id>) -> Result<CheckedExpr<'id, G>, CoreBuilderError<G>>,
    {
        let (local_id, body) = self.with_binder(binder_type.clone(), build_body)?;
        if body.core_type != CoreType::Prop {
            return Err(CoreBuilderError::CheckError(
                CoreCheckError::QuantifierBodyTypeMismatch(body.core_type),
            ));
        }
        Ok(CheckedExpr {
            _brand: Brand::new(),
            owner_scope_id: self.current_scope_id(),
            core_type: CoreType::Prop,
            term: ResolvedTerm::Forall(local_id, binder_type, Arc::new(body.term)),
        })
    }

    pub fn exists<F>(
        &mut self,
        binder_type: CoreType,
        build_body: F,
    ) -> Result<CheckedExpr<'id, G>, CoreBuilderError<G>>
    where
        F: FnOnce(&mut Self, LocalRef<'id>) -> Result<CheckedExpr<'id, G>, CoreBuilderError<G>>,
    {
        let (local_id, body) = self.with_binder(binder_type.clone(), build_body)?;
        if body.core_type != CoreType::Prop {
            return Err(CoreBuilderError::CheckError(
                CoreCheckError::QuantifierBodyTypeMismatch(body.core_type),
            ));
        }
        Ok(CheckedExpr {
            _brand: Brand::new(),
            owner_scope_id: self.current_scope_id(),
            core_type: CoreType::Prop,
            term: ResolvedTerm::Exists(local_id, binder_type, Arc::new(body.term)),
        })
    }
}

fn compute_free_locals_dag<G>(
    root: &ResolvedTerm<G>,
) -> std::collections::HashMap<usize, Arc<std::collections::BTreeSet<usize>>> {
    use std::collections::{BTreeSet, HashMap};

    enum Task<'a, G> {
        Enter(&'a ResolvedTerm<G>),
        FinishUnary(usize, &'a ResolvedTerm<G>),
        FinishBinary(usize, &'a ResolvedTerm<G>, &'a ResolvedTerm<G>),
        FinishBinder(usize, usize, &'a ResolvedTerm<G>),
    }

    let empty = Arc::new(BTreeSet::new());
    let mut free_map: HashMap<usize, Arc<BTreeSet<usize>>> = HashMap::new();
    let mut stack = vec![Task::Enter(root)];

    while let Some(task) = stack.pop() {
        match task {
            Task::Enter(term) => {
                let ptr = term as *const ResolvedTerm<G> as usize;
                if free_map.contains_key(&ptr) {
                    continue;
                }
                match term {
                    ResolvedTerm::Local(id) => {
                        let mut s = BTreeSet::new();
                        s.insert(*id);
                        free_map.insert(ptr, Arc::new(s));
                    }
                    ResolvedTerm::Global(_)
                    | ResolvedTerm::Closed(_)
                    | ResolvedTerm::Intrinsic(_)
                    | ResolvedTerm::Falsum => {
                        free_map.insert(ptr, Arc::clone(&empty));
                    }
                    ResolvedTerm::Not(p) => {
                        stack.push(Task::FinishUnary(ptr, p.as_ref()));
                        stack.push(Task::Enter(p.as_ref()));
                    }
                    ResolvedTerm::App(l, r)
                    | ResolvedTerm::And(l, r)
                    | ResolvedTerm::Or(l, r)
                    | ResolvedTerm::Imp(l, r)
                    | ResolvedTerm::Eq(_, l, r) => {
                        stack.push(Task::FinishBinary(ptr, l.as_ref(), r.as_ref()));
                        stack.push(Task::Enter(r.as_ref()));
                        stack.push(Task::Enter(l.as_ref()));
                    }
                    ResolvedTerm::Lam(id, _, b)
                    | ResolvedTerm::Forall(id, _, b)
                    | ResolvedTerm::Exists(id, _, b) => {
                        stack.push(Task::FinishBinder(ptr, *id, b.as_ref()));
                        stack.push(Task::Enter(b.as_ref()));
                    }
                }
            }
            Task::FinishUnary(ptr, child) => {
                let cp = child as *const ResolvedTerm<G> as usize;
                let set = Arc::clone(&free_map[&cp]);
                free_map.insert(ptr, set);
            }
            Task::FinishBinary(ptr, l, r) => {
                let lp = l as *const ResolvedTerm<G> as usize;
                let rp = r as *const ResolvedTerm<G> as usize;
                let fl = &free_map[&lp];
                let fr = &free_map[&rp];
                let merged = if fl.is_empty() {
                    Arc::clone(fr)
                } else if fr.is_empty() || Arc::ptr_eq(fl, fr) {
                    Arc::clone(fl)
                } else {
                    let (larger, smaller) = if fl.len() >= fr.len() {
                        (fl, fr)
                    } else {
                        (fr, fl)
                    };
                    if smaller.iter().all(|id| larger.contains(id)) {
                        Arc::clone(larger)
                    } else {
                        let mut s = (**larger).clone();
                        s.extend(smaller.iter().copied());
                        Arc::new(s)
                    }
                };
                free_map.insert(ptr, merged);
            }
            Task::FinishBinder(ptr, id, body) => {
                let bp = body as *const ResolvedTerm<G> as usize;
                let fb = &free_map[&bp];
                let bound = if fb.contains(&id) {
                    let mut s = (**fb).clone();
                    s.remove(&id);
                    if s.is_empty() {
                        Arc::clone(&empty)
                    } else {
                        Arc::new(s)
                    }
                } else {
                    Arc::clone(fb)
                };
                free_map.insert(ptr, bound);
            }
        }
    }
    free_map
}

fn freeze_resolved<G: Clone>(
    env: &mut Vec<usize>,
    root: &ResolvedTerm<G>,
) -> Result<CanonicalTerm<G>, CoreBuilderError<G>> {
    use std::collections::HashMap;

    type FreezeMemoKey = (usize, Vec<(usize, usize)>);

    enum Step<'a, G> {
        Visit(&'a ResolvedTerm<G>),
        FinishApp(FreezeMemoKey),
        FinishLam(FreezeMemoKey, CoreType),
        FinishNot(FreezeMemoKey),
        FinishAnd(FreezeMemoKey),
        FinishOr(FreezeMemoKey),
        FinishImp(FreezeMemoKey),
        FinishEq(FreezeMemoKey, CoreType),
        FinishForall(FreezeMemoKey, CoreType),
        FinishExists(FreezeMemoKey, CoreType),
    }

    let free_locals = compute_free_locals_dag(root);
    let mut memo: HashMap<FreezeMemoKey, Arc<CanonicalTerm<G>>> = HashMap::new();
    let mut steps = vec![Step::Visit(root)];
    let mut values: Vec<Arc<CanonicalTerm<G>>> = Vec::new();

    while let Some(step) = steps.pop() {
        match step {
            Step::Visit(term) => {
                let ptr = term as *const ResolvedTerm<G> as usize;
                let free = &free_locals[&ptr];
                let mut binding_key = Vec::with_capacity(free.len());
                for id in free.iter() {
                    let pos = env
                        .iter()
                        .rev()
                        .position(|b| b == id)
                        .ok_or(CoreBuilderError::ResolvedFreezeInvariant)?;
                    binding_key.push((*id, pos));
                }
                let key = (ptr, binding_key);
                if let Some(cached) = memo.get(&key) {
                    values.push(Arc::clone(cached));
                    continue;
                }
                match term {
                    ResolvedTerm::Local(id) => {
                        let pos = env
                            .iter()
                            .rev()
                            .position(|b| b == id)
                            .ok_or(CoreBuilderError::ResolvedFreezeInvariant)?;
                        let res = Arc::new(CanonicalTerm::Bound(pos));
                        memo.insert(key, Arc::clone(&res));
                        values.push(res);
                    }
                    ResolvedTerm::Global(g) => {
                        let res = Arc::new(CanonicalTerm::Global(g.clone()));
                        memo.insert(key, Arc::clone(&res));
                        values.push(res);
                    }
                    ResolvedTerm::Closed(c) => {
                        let res = Arc::new(c.clone());
                        memo.insert(key, Arc::clone(&res));
                        values.push(res);
                    }
                    ResolvedTerm::Intrinsic(tag) => {
                        let res = Arc::new(CanonicalTerm::Intrinsic(*tag));
                        memo.insert(key, Arc::clone(&res));
                        values.push(res);
                    }
                    ResolvedTerm::Falsum => {
                        let res = Arc::new(CanonicalTerm::Falsum);
                        memo.insert(key, Arc::clone(&res));
                        values.push(res);
                    }
                    ResolvedTerm::App(f, a) => {
                        steps.push(Step::FinishApp(key));
                        steps.push(Step::Visit(a.as_ref()));
                        steps.push(Step::Visit(f.as_ref()));
                    }
                    ResolvedTerm::Lam(id, ty, b) => {
                        if env.contains(id) {
                            return Err(CoreBuilderError::ResolvedFreezeInvariant);
                        }
                        env.push(*id);
                        steps.push(Step::FinishLam(key, ty.clone()));
                        steps.push(Step::Visit(b.as_ref()));
                    }
                    ResolvedTerm::Not(p) => {
                        steps.push(Step::FinishNot(key));
                        steps.push(Step::Visit(p.as_ref()));
                    }
                    ResolvedTerm::And(l, r) => {
                        steps.push(Step::FinishAnd(key));
                        steps.push(Step::Visit(r.as_ref()));
                        steps.push(Step::Visit(l.as_ref()));
                    }
                    ResolvedTerm::Or(l, r) => {
                        steps.push(Step::FinishOr(key));
                        steps.push(Step::Visit(r.as_ref()));
                        steps.push(Step::Visit(l.as_ref()));
                    }
                    ResolvedTerm::Imp(l, r) => {
                        steps.push(Step::FinishImp(key));
                        steps.push(Step::Visit(r.as_ref()));
                        steps.push(Step::Visit(l.as_ref()));
                    }
                    ResolvedTerm::Eq(ty, l, r) => {
                        steps.push(Step::FinishEq(key, ty.clone()));
                        steps.push(Step::Visit(r.as_ref()));
                        steps.push(Step::Visit(l.as_ref()));
                    }
                    ResolvedTerm::Forall(id, ty, b) => {
                        if env.contains(id) {
                            return Err(CoreBuilderError::ResolvedFreezeInvariant);
                        }
                        env.push(*id);
                        steps.push(Step::FinishForall(key, ty.clone()));
                        steps.push(Step::Visit(b.as_ref()));
                    }
                    ResolvedTerm::Exists(id, ty, b) => {
                        if env.contains(id) {
                            return Err(CoreBuilderError::ResolvedFreezeInvariant);
                        }
                        env.push(*id);
                        steps.push(Step::FinishExists(key, ty.clone()));
                        steps.push(Step::Visit(b.as_ref()));
                    }
                }
            }
            Step::FinishApp(key) => {
                let a = values.pop().expect("app rhs");
                let f = values.pop().expect("app lhs");
                let res = Arc::new(CanonicalTerm::App(f, a));
                memo.insert(key, Arc::clone(&res));
                values.push(res);
            }
            Step::FinishLam(key, ty) => {
                env.pop();
                let b = values.pop().expect("lam body");
                let res = Arc::new(CanonicalTerm::Lam(ty, b));
                memo.insert(key, Arc::clone(&res));
                values.push(res);
            }
            Step::FinishNot(key) => {
                let p = values.pop().expect("not body");
                let res = Arc::new(CanonicalTerm::Not(p));
                memo.insert(key, Arc::clone(&res));
                values.push(res);
            }
            Step::FinishAnd(key) => {
                let r = values.pop().expect("and rhs");
                let l = values.pop().expect("and lhs");
                let res = Arc::new(CanonicalTerm::And(l, r));
                memo.insert(key, Arc::clone(&res));
                values.push(res);
            }
            Step::FinishOr(key) => {
                let r = values.pop().expect("or rhs");
                let l = values.pop().expect("or lhs");
                let res = Arc::new(CanonicalTerm::Or(l, r));
                memo.insert(key, Arc::clone(&res));
                values.push(res);
            }
            Step::FinishImp(key) => {
                let r = values.pop().expect("imp rhs");
                let l = values.pop().expect("imp lhs");
                let res = Arc::new(CanonicalTerm::Imp(l, r));
                memo.insert(key, Arc::clone(&res));
                values.push(res);
            }
            Step::FinishEq(key, ty) => {
                let r = values.pop().expect("eq rhs");
                let l = values.pop().expect("eq lhs");
                let res = Arc::new(CanonicalTerm::Eq(ty, l, r));
                memo.insert(key, Arc::clone(&res));
                values.push(res);
            }
            Step::FinishForall(key, ty) => {
                env.pop();
                let b = values.pop().expect("forall body");
                let res = Arc::new(CanonicalTerm::Forall(ty, b));
                memo.insert(key, Arc::clone(&res));
                values.push(res);
            }
            Step::FinishExists(key, ty) => {
                env.pop();
                let b = values.pop().expect("exists body");
                let res = Arc::new(CanonicalTerm::Exists(ty, b));
                memo.insert(key, Arc::clone(&res));
                values.push(res);
            }
        }
    }
    let root_arc = values.pop().expect("frozen root");
    Ok((*root_arc).clone())
}

/// Run a region-confined builder and freeze the resulting closed term into
/// `FrozenCheckedCore<G>`.
pub fn run_closed_builder<G, F>(
    global_typing: GlobalTyping<G>,
    build: F,
) -> Result<FrozenCheckedCore<G>, CoreBuilderError<G>>
where
    G: Clone + Ord,
    F: for<'id> FnOnce(
        &mut CoreBuilder<'id, G>,
    ) -> Result<CheckedExpr<'id, G>, CoreBuilderError<G>>,
{
    let mut active_scopes = HashSet::new();
    active_scopes.insert(0);
    let mut builder = CoreBuilder {
        _brand: Brand::new(),
        global_typing: global_typing.clone(),
        seen_globals: std::cell::RefCell::new(BTreeMap::new()),
        root_scope_id: 0,
        active_binders: Vec::new(),
        active_scopes,
        next_scope_id: 1,
        next_local_id: 0,
    };
    let expr = build(&mut builder)?;
    if !builder.active_binders.is_empty() || expr.owner_scope_id != builder.root_scope_id {
        return Err(CoreBuilderError::ActivePathInvariant);
    }
    let mut env = Vec::new();
    let canonical = freeze_resolved(&mut env, &expr.term)?;
    let frozen = check_canonical_core(&global_typing, &canonical)
        .map_err(|_| CoreBuilderError::ResolvedFreezeInvariant)?;
    if *frozen.core_type() != expr.core_type {
        return Err(CoreBuilderError::ResolvedFreezeInvariant);
    }
    let seen = builder.seen_globals.borrow();
    for (g, ty) in frozen.global_type_entries() {
        if let Some(prev) = seen.get(g) {
            if prev != ty {
                return Err(CoreBuilderError::ResolvedFreezeInvariant);
            }
        }
    }
    Ok(frozen)
}

pub fn run_closed_builder_void<F>(
    build: F,
) -> Result<FrozenCheckedCore<Infallible>, CoreBuilderError<Infallible>>
where
    F: for<'id> FnOnce(
        &mut CoreBuilder<'id, Infallible>,
    ) -> Result<CheckedExpr<'id, Infallible>, CoreBuilderError<Infallible>>,
{
    run_closed_builder(empty_global_typing(), build)
}
