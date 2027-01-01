//! Typed ground term and formula catalogue over shallow integer IDs
//! (`Felix.Checking.Obvious.Search`).
//!
//! `Refutation` and `EqualityState` manipulate compact `TermId(u32)` / `FormulaId(u32)` /
//! `TypeId(u32)` handles instead of cloning recursive ASTs or allocating eager `BuiltProof`s.

use std::collections::{HashMap, HashSet};

use felix_core::{CanonicalTerm, CoreType, ScopedCheckedCore};
use felix_kernel::ProofContext;

use crate::identity::GlobalId;

use super::{ObviousError, ObviousLimit};

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct TypeId(pub u32);

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct TermId(pub u32);

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct FormulaId(pub u32);

/// Signed ground proposition handle inside an analytic tableau branch.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct SignedFormula {
    pub positive: bool,
    pub formula: FormulaId,
}

impl SignedFormula {
    #[inline]
    pub fn pos(formula: FormulaId) -> Self {
        Self {
            positive: true,
            formula,
        }
    }

    #[inline]
    pub fn neg(formula: FormulaId) -> Self {
        Self {
            positive: false,
            formula,
        }
    }

    #[inline]
    pub fn flipped(self) -> Self {
        Self {
            positive: !self.positive,
            formula: self.formula,
        }
    }
}

/// One interned ground term in the catalogue.
#[derive(Clone, Debug)]
pub struct CatalogueTerm {
    pub term: CanonicalTerm<GlobalId>,
    pub checked: ScopedCheckedCore<GlobalId>,
    pub type_id: TypeId,
    /// When `term == App(f, a)`, stores `(f_id, a_id)` for O(|apps|) signature congruence closure.
    pub app: Option<(TermId, TermId)>,
    /// True if `term` is a `Set` term available for FO universal instantiation.
    pub is_set: bool,
}

/// Shallow decomposed shape of an interned `Prop` formula.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FormulaShape {
    Truth,
    Falsum,
    Not(FormulaId),
    And(FormulaId, FormulaId),
    Or(FormulaId, FormulaId),
    Imp(FormulaId, FormulaId),
    /// Equality between two interned ground terms (`Eq(ty, l, r)`).
    Eq {
        operand_ty: CoreType,
        left: TermId,
        right: TermId,
        /// When `operand_ty == CoreType::Prop`, the corresponding `FormulaId`s for bidirectional prop-eq splitting!
        prop_pair: Option<(FormulaId, FormulaId)>,
    },
    Forall(CoreType),
    Exists(CoreType),
    /// Atomic/neutral proposition (global pred app, membership, bound prop var, etc.).
    Atom,
}

/// One interned ground proposition (`CoreType::Prop`).
#[derive(Clone, Debug)]
pub struct CatalogueFormula {
    pub term_id: TermId,
    pub shape: FormulaShape,
    /// If `original` was head-beta-reduced to `residual`, retains the checked original
    /// so kernel proof materialization inserts a conversion step seamlessly.
    pub residual_of: Option<ScopedCheckedCore<GlobalId>>,
}

/// Typed ground term/formula universe enforcing `ground_term_limit`.
#[derive(Clone, Debug)]
pub struct Catalogue {
    types: Vec<CoreType>,
    type_index: HashMap<CoreType, TypeId>,
    terms: Vec<CatalogueTerm>,
    term_index: HashMap<CanonicalTerm<GlobalId>, TermId>,
    /// O(1) pointer-keyed index for `Arc<CanonicalTerm>` children pinned alive inside
    /// strictly append-only `self.terms`, avoiding repeated DAG-memoized structural hashing
    /// during E-matching (`R15-G7-P1-7`). Safe against ABA because `self.terms` never removes
    /// or mutates entries during `Catalogue`'s lifetime.
    pinned_arc_index: HashMap<usize, TermId>,
    terms_by_type: Vec<Vec<TermId>>,
    /// All application terms `(app_id, fn_id, arg_id)` in deterministic admission order.
    app_terms: Vec<(TermId, TermId, TermId)>,
    formulas: Vec<CatalogueFormula>,
    formula_by_term: HashMap<TermId, FormulaId>,
    pub set_type_id: TypeId,
    pub prop_type_id: TypeId,
    pub ground_term_limit: usize,
    /// Ordered list of ground `Set` terms sorted in deterministic admission order.
    pub set_terms: Vec<TermId>,
}

impl Catalogue {
    pub fn new(ground_term_limit: usize) -> Self {
        let mut cat = Self {
            types: Vec::new(),
            type_index: HashMap::new(),
            terms: Vec::with_capacity(128),
            term_index: HashMap::with_capacity(128),
            pinned_arc_index: HashMap::with_capacity(128),
            terms_by_type: Vec::new(),
            app_terms: Vec::with_capacity(64),
            formulas: Vec::with_capacity(64),
            formula_by_term: HashMap::with_capacity(64),
            set_type_id: TypeId(0),
            prop_type_id: TypeId(1),
            ground_term_limit,
            set_terms: Vec::with_capacity(64),
        };
        cat.set_type_id = cat.intern_type(&CoreType::Set);
        cat.prop_type_id = cat.intern_type(&CoreType::Prop);
        cat
    }

    pub fn intern_type(&mut self, ty: &CoreType) -> TypeId {
        if let Some(&id) = self.type_index.get(ty) {
            return id;
        }
        let id = TypeId(self.types.len() as u32);
        self.types.push(ty.clone());
        self.type_index.insert(ty.clone(), id);
        self.terms_by_type.push(Vec::new());
        id
    }

    #[inline]
    pub fn term_count(&self) -> usize {
        self.terms.len()
    }

    #[inline]
    pub fn formula_count(&self) -> usize {
        self.formulas.len()
    }

    #[inline]
    pub fn term(&self, id: TermId) -> &CatalogueTerm {
        &self.terms[id.0 as usize]
    }

    #[inline]
    pub fn lookup_term(&self, t: &CanonicalTerm<GlobalId>) -> Option<TermId> {
        if let Some(&id) = self.pinned_arc_index.get(&(t as *const _ as usize)) {
            return Some(id);
        }
        self.term_index.get(t).copied()
    }

    #[inline]
    pub fn formula(&self, id: FormulaId) -> &CatalogueFormula {
        &self.formulas[id.0 as usize]
    }

    #[inline]
    pub fn formula_term(&self, id: FormulaId) -> &CanonicalTerm<GlobalId> {
        &self.terms[self.formulas[id.0 as usize].term_id.0 as usize].term
    }

    #[inline]
    pub fn formula_checked(&self, id: FormulaId) -> &ScopedCheckedCore<GlobalId> {
        &self.terms[self.formulas[id.0 as usize].term_id.0 as usize].checked
    }

    #[inline]
    pub fn lookup_formula_by_term(&self, tid: TermId) -> Option<FormulaId> {
        self.formula_by_term.get(&tid).copied()
    }

    #[inline]
    pub fn app_terms(&self) -> &[(TermId, TermId, TermId)] {
        &self.app_terms
    }

    #[inline]
    pub fn terms_of_type(&self, ty: &CoreType) -> &[TermId] {
        self.type_index
            .get(ty)
            .map(|id| self.terms_by_type[id.0 as usize].as_slice())
            .unwrap_or(&[])
    }

    /// Seed all ambient local binder variables `Bound(0..n)` from `ctx`.
    pub fn seed_context_binders(
        &mut self,
        ctx: &ProofContext<GlobalId>,
        work: &mut usize,
        limit_kind: ObviousLimit,
    ) -> Result<(), ObviousError> {
        for b in 0..ctx.types().len() {
            let t = CanonicalTerm::Bound(b);
            if self.term_index.contains_key(&t) {
                continue;
            }
            if let Ok(sc) = ctx.scoped_term(&t) {
                let _ = self.intern_term_recursive(ctx, &sc, work, limit_kind)?;
            }
        }
        Ok(())
    }

    /// Iteratively intern `root` and all its unquantified `App(f, a)` subterms so congruence
    /// closure sees every function/argument node in admission order.
    pub fn intern_term_recursive(
        &mut self,
        ctx: &ProofContext<GlobalId>,
        root: &ScopedCheckedCore<GlobalId>,
        work: &mut usize,
        limit_kind: ObviousLimit,
    ) -> Result<TermId, ObviousError> {
        if let Some(id) = self.lookup_term(root.term()) {
            return Ok(id);
        }

        // A post-order walk admits both children before their application. A
        // repeated DAG node is therefore already in the catalogue on the next
        // visit: a finite term cannot be its own proper subterm. Carry the two
        // child IDs forward instead of hashing whole subtrees again on ascent.
        // A cached child still costs one visit. Finishing an app is a separate
        // metered step, even if only the ground-term limit remains to check.
        let mut stack = Vec::new();
        let mut term = root.term();
        loop {
            if *work == 0 {
                return Err(ObviousError::ResourceExhausted(limit_kind));
            }
            *work -= 1;
            let cached = if stack.is_empty() {
                None
            } else {
                self.lookup_term(term)
            };
            let mut id = if let Some(id) = cached {
                id
            } else if let CanonicalTerm::App(f, _) = term {
                stack.push((term, None));
                term = f;
                continue;
            } else {
                let checked = ctx
                    .scoped_term(term)
                    .map_err(|_| ObviousError::IntegrityFailure)?;
                self.insert_new_term(term.clone(), checked, None)?
            };

            loop {
                let Some((app, function)) = stack.last_mut() else {
                    return Ok(id);
                };
                let CanonicalTerm::App(f, a) = *app else {
                    return Err(ObviousError::IntegrityFailure);
                };
                let Some(f_id) = *function else {
                    *function = Some(id);
                    term = a;
                    break;
                };
                if *work == 0 {
                    return Err(ObviousError::ResourceExhausted(limit_kind));
                }
                *work -= 1;
                let a_id = id;
                let checked = felix_core::apply_scoped_core(
                    &self.term(f_id).checked,
                    &self.term(a_id).checked,
                )
                .ok_or(ObviousError::IntegrityFailure)?;
                id = self.insert_new_term((*app).clone(), checked, Some((f_id, a_id)))?;
                self.pinned_arc_index
                    .entry(std::sync::Arc::as_ptr(f) as usize)
                    .or_insert(f_id);
                self.pinned_arc_index
                    .entry(std::sync::Arc::as_ptr(a) as usize)
                    .or_insert(a_id);
                self.app_terms.push((id, f_id, a_id));
                stack.pop();
            }
        }
    }

    fn insert_leaf_term(
        &mut self,
        term: CanonicalTerm<GlobalId>,
        checked: ScopedCheckedCore<GlobalId>,
        app: Option<(TermId, TermId)>,
    ) -> Result<TermId, ObviousError> {
        if let Some(id) = self.lookup_term(&term) {
            return Ok(id);
        }
        self.insert_new_term(term, checked, app)
    }

    fn insert_new_term(
        &mut self,
        term: CanonicalTerm<GlobalId>,
        checked: ScopedCheckedCore<GlobalId>,
        app: Option<(TermId, TermId)>,
    ) -> Result<TermId, ObviousError> {
        debug_assert!(!self.term_index.contains_key(&term));
        if self.terms.len() >= self.ground_term_limit {
            return Err(ObviousError::ResourceExhausted(
                ObviousLimit::GroundTermLimit,
            ));
        }
        let type_id = self.intern_type(checked.core_type());
        let is_set = type_id == self.set_type_id;
        let id = TermId(self.terms.len() as u32);
        self.terms.push(CatalogueTerm {
            term: term.clone(),
            checked,
            type_id,
            app,
            is_set,
        });
        self.term_index.insert(term, id);
        self.terms_by_type[type_id.0 as usize].push(id);
        if is_set {
            self.set_terms.push(id);
        }
        Ok(id)
    }

    /// Iteratively intern a ground proposition `root` and all its unquantified propositional
    /// subformulas & ground term arguments (`App` / `Eq` operands).
    /// Also extracts unquantified subterms inside `Forall`/`Exists` bodies that don't mention
    /// the bound variable!
    pub fn intern_formula(
        &mut self,
        ctx: &ProofContext<GlobalId>,
        root: &ScopedCheckedCore<GlobalId>,
        work: &mut usize,
        limit_kind: ObviousLimit,
    ) -> Result<FormulaId, ObviousError> {
        if let Some(&tid) = self.term_index.get(root.term()) {
            if let Some(&fid) = self.formula_by_term.get(&tid) {
                return Ok(fid);
            }
        }
        enum FStep {
            Visit(ScopedCheckedCore<GlobalId>),
            FinishNot(TermId),
            FinishAnd(TermId, CanonicalTerm<GlobalId>, CanonicalTerm<GlobalId>),
            FinishOr(TermId, CanonicalTerm<GlobalId>, CanonicalTerm<GlobalId>),
            FinishImp(TermId, CanonicalTerm<GlobalId>, CanonicalTerm<GlobalId>),
            FinishEqProp(TermId, TermId, TermId),
        }
        let mut stack = vec![FStep::Visit(root.clone())];
        while let Some(step) = stack.pop() {
            if *work == 0 {
                return Err(ObviousError::ResourceExhausted(limit_kind));
            }
            *work -= 1;
            match step {
                FStep::Visit(sc) => {
                    if let Some(&tid) = self.term_index.get(sc.term()) {
                        if self.formula_by_term.contains_key(&tid) {
                            continue;
                        }
                    }
                    let tid = match sc.term() {
                        CanonicalTerm::App(_, _) => {
                            self.intern_term_recursive(ctx, &sc, work, limit_kind)?
                        }
                        _ => self.insert_leaf_term(sc.term().clone(), sc.clone(), None)?,
                    };
                    if self.formula_by_term.contains_key(&tid) {
                        continue;
                    }
                    match sc.term() {
                        CanonicalTerm::Truth => {
                            self.push_formula(tid, FormulaShape::Truth);
                        }
                        CanonicalTerm::Falsum => {
                            self.push_formula(tid, FormulaShape::Falsum);
                        }
                        CanonicalTerm::Not(inner) => {
                            let inner_sc = ctx
                                .scoped_term(inner.as_ref())
                                .map_err(|_| ObviousError::IntegrityFailure)?;
                            stack.push(FStep::FinishNot(tid));
                            stack.push(FStep::Visit(inner_sc));
                        }
                        CanonicalTerm::And(l, r) => {
                            let l_sc = ctx
                                .scoped_term(l.as_ref())
                                .map_err(|_| ObviousError::IntegrityFailure)?;
                            let r_sc = ctx
                                .scoped_term(r.as_ref())
                                .map_err(|_| ObviousError::IntegrityFailure)?;
                            stack.push(FStep::FinishAnd(
                                tid,
                                l.as_ref().clone(),
                                r.as_ref().clone(),
                            ));
                            stack.push(FStep::Visit(r_sc));
                            stack.push(FStep::Visit(l_sc));
                        }
                        CanonicalTerm::Or(l, r) => {
                            let l_sc = ctx
                                .scoped_term(l.as_ref())
                                .map_err(|_| ObviousError::IntegrityFailure)?;
                            let r_sc = ctx
                                .scoped_term(r.as_ref())
                                .map_err(|_| ObviousError::IntegrityFailure)?;
                            stack.push(FStep::FinishOr(
                                tid,
                                l.as_ref().clone(),
                                r.as_ref().clone(),
                            ));
                            stack.push(FStep::Visit(r_sc));
                            stack.push(FStep::Visit(l_sc));
                        }
                        CanonicalTerm::Imp(l, r) => {
                            let l_sc = ctx
                                .scoped_term(l.as_ref())
                                .map_err(|_| ObviousError::IntegrityFailure)?;
                            let r_sc = ctx
                                .scoped_term(r.as_ref())
                                .map_err(|_| ObviousError::IntegrityFailure)?;
                            stack.push(FStep::FinishImp(
                                tid,
                                l.as_ref().clone(),
                                r.as_ref().clone(),
                            ));
                            stack.push(FStep::Visit(r_sc));
                            stack.push(FStep::Visit(l_sc));
                        }
                        CanonicalTerm::Eq(op_ty, l, r) => {
                            let l_sc = ctx
                                .scoped_term(l.as_ref())
                                .map_err(|_| ObviousError::IntegrityFailure)?;
                            let r_sc = ctx
                                .scoped_term(r.as_ref())
                                .map_err(|_| ObviousError::IntegrityFailure)?;
                            if *op_ty == CoreType::Prop {
                                let l_tid = if matches!(l.as_ref(), CanonicalTerm::App(_, _)) {
                                    self.intern_term_recursive(ctx, &l_sc, work, limit_kind)?
                                } else {
                                    self.insert_leaf_term(l.as_ref().clone(), l_sc.clone(), None)?
                                };
                                let r_tid = if matches!(r.as_ref(), CanonicalTerm::App(_, _)) {
                                    self.intern_term_recursive(ctx, &r_sc, work, limit_kind)?
                                } else {
                                    self.insert_leaf_term(r.as_ref().clone(), r_sc.clone(), None)?
                                };
                                stack.push(FStep::FinishEqProp(tid, l_tid, r_tid));
                                stack.push(FStep::Visit(r_sc));
                                stack.push(FStep::Visit(l_sc));
                            } else {
                                let l_tid =
                                    self.intern_term_recursive(ctx, &l_sc, work, limit_kind)?;
                                let r_tid =
                                    self.intern_term_recursive(ctx, &r_sc, work, limit_kind)?;
                                self.push_formula(
                                    tid,
                                    FormulaShape::Eq {
                                        operand_ty: op_ty.clone(),
                                        left: l_tid,
                                        right: r_tid,
                                        prop_pair: None,
                                    },
                                );
                            }
                        }
                        CanonicalTerm::Forall(ty, body) => {
                            self.intern_closed_subterms_under(
                                ctx,
                                body.as_ref(),
                                1,
                                work,
                                limit_kind,
                            )?;
                            self.push_formula(tid, FormulaShape::Forall(ty.clone()));
                        }
                        CanonicalTerm::Exists(ty, body) => {
                            self.intern_closed_subterms_under(
                                ctx,
                                body.as_ref(),
                                1,
                                work,
                                limit_kind,
                            )?;
                            self.push_formula(tid, FormulaShape::Exists(ty.clone()));
                        }
                        _ => {
                            self.push_formula(tid, FormulaShape::Atom);
                        }
                    }
                }
                FStep::FinishNot(tid) => {
                    if self.formula_by_term.contains_key(&tid) {
                        continue;
                    }
                    let CanonicalTerm::Not(ref inner) = self.terms[tid.0 as usize].term else {
                        return Err(ObviousError::IntegrityFailure);
                    };
                    let inner_tid = *self
                        .term_index
                        .get(inner.as_ref())
                        .ok_or(ObviousError::IntegrityFailure)?;
                    let inner_fid = *self
                        .formula_by_term
                        .get(&inner_tid)
                        .ok_or(ObviousError::IntegrityFailure)?;
                    self.push_formula(tid, FormulaShape::Not(inner_fid));
                }
                FStep::FinishAnd(tid, l, r) => {
                    if self.formula_by_term.contains_key(&tid) {
                        continue;
                    }
                    let lf = self.formula_by_term[&self.term_index[&l]];
                    let rf = self.formula_by_term[&self.term_index[&r]];
                    self.push_formula(tid, FormulaShape::And(lf, rf));
                }
                FStep::FinishOr(tid, l, r) => {
                    if self.formula_by_term.contains_key(&tid) {
                        continue;
                    }
                    let lf = self.formula_by_term[&self.term_index[&l]];
                    let rf = self.formula_by_term[&self.term_index[&r]];
                    self.push_formula(tid, FormulaShape::Or(lf, rf));
                }
                FStep::FinishImp(tid, l, r) => {
                    if self.formula_by_term.contains_key(&tid) {
                        continue;
                    }
                    let lf = self.formula_by_term[&self.term_index[&l]];
                    let rf = self.formula_by_term[&self.term_index[&r]];
                    self.push_formula(tid, FormulaShape::Imp(lf, rf));
                }
                FStep::FinishEqProp(tid, l_tid, r_tid) => {
                    if self.formula_by_term.contains_key(&tid) {
                        continue;
                    }
                    let lf = self.formula_by_term[&l_tid];
                    let rf = self.formula_by_term[&r_tid];
                    self.push_formula(
                        tid,
                        FormulaShape::Eq {
                            operand_ty: CoreType::Prop,
                            left: l_tid,
                            right: r_tid,
                            prop_pair: Some((lf, rf)),
                        },
                    );
                }
            }
        }
        let root_tid = self
            .term_index
            .get(root.term())
            .copied()
            .ok_or(ObviousError::IntegrityFailure)?;
        self.formula_by_term
            .get(&root_tid)
            .copied()
            .ok_or(ObviousError::IntegrityFailure)
    }

    fn push_formula(&mut self, tid: TermId, shape: FormulaShape) -> FormulaId {
        if let Some(&fid) = self.formula_by_term.get(&tid) {
            return fid;
        }
        let fid = FormulaId(self.formulas.len() as u32);
        self.formulas.push(CatalogueFormula {
            term_id: tid,
            shape,
            residual_of: None,
        });
        self.formula_by_term.insert(tid, fid);
        fid
    }

    /// Admit ambient-closed `Set` constants/subterms appearing inside quantified bodies
    /// (e.g. `∅` or `a` in `∀x. x ∈ A → x = a`), iteratively and bounded!
    fn intern_closed_subterms_under(
        &mut self,
        ctx: &ProofContext<GlobalId>,
        root: &CanonicalTerm<GlobalId>,
        init_depth: usize,
        work: &mut usize,
        limit_kind: ObviousLimit,
    ) -> Result<(), ObviousError> {
        let mut stack = vec![(root, init_depth)];
        let mut seen: HashSet<(usize, usize)> = HashSet::new();
        let mut admitted = 0usize;
        while let Some((cur, d)) = stack.pop() {
            if admitted >= 64 || self.terms.len() >= self.ground_term_limit {
                break;
            }
            if !seen.insert((cur as *const CanonicalTerm<GlobalId> as usize, d)) {
                continue;
            }
            if *work == 0 {
                return Err(ObviousError::ResourceExhausted(limit_kind));
            }
            *work -= 1;
            match cur {
                CanonicalTerm::Intrinsic(felix_core::CoreIntrinsicTag::Empty)
                | CanonicalTerm::OpaqueInteger(_) => {
                    if !self.term_index.contains_key(cur) {
                        if let Ok(sc) = ctx.scoped_term(cur) {
                            let _ = self.insert_leaf_term(cur.clone(), sc, None)?;
                            admitted += 1;
                        }
                    }
                }
                CanonicalTerm::Global(_) => {
                    if !self.term_index.contains_key(cur) {
                        if let Ok(sc) = ctx.scoped_term(cur) {
                            if *sc.core_type() == CoreType::Set {
                                let _ = self.insert_leaf_term(cur.clone(), sc, None)?;
                                admitted += 1;
                            }
                        }
                    }
                }
                CanonicalTerm::App(f, a) => {
                    if let Some(unshifted) = super::template::unshift_if_closed_under(d, cur) {
                        if !self.term_index.contains_key(&unshifted) {
                            if let Ok(sc) = ctx.scoped_term(&unshifted) {
                                if *sc.core_type() == CoreType::Set {
                                    let _ =
                                        self.intern_term_recursive(ctx, &sc, work, limit_kind)?;
                                    admitted += 1;
                                    continue;
                                }
                            }
                        }
                    }
                    stack.push((a.as_ref(), d));
                    stack.push((f.as_ref(), d));
                }
                CanonicalTerm::And(l, r)
                | CanonicalTerm::Or(l, r)
                | CanonicalTerm::Imp(l, r)
                | CanonicalTerm::Eq(_, l, r) => {
                    stack.push((r.as_ref(), d));
                    stack.push((l.as_ref(), d));
                }
                CanonicalTerm::Not(p) => stack.push((p.as_ref(), d)),
                CanonicalTerm::Forall(_, b) | CanonicalTerm::Exists(_, b) => {
                    stack.push((b.as_ref(), d + 1));
                }
                CanonicalTerm::Lam(_, _)
                | CanonicalTerm::Bound(_)
                | CanonicalTerm::Intrinsic(_)
                | CanonicalTerm::LogicalSelect(_)
                | CanonicalTerm::Falsum
                | CanonicalTerm::Truth => {}
            }
        }
        Ok(())
    }
}
