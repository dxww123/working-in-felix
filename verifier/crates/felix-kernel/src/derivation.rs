//! Sealed kernel derivation tree and independent replay engine
//! (`Felix.Checking.Kernel.Derivation`).

use std::collections::{BTreeSet, HashMap, HashSet};
use std::convert::Infallible;
use std::fmt;
use std::sync::Arc;

use felix_core::{CoreType, FoundationAxiomTag, ScopedCheckedCore};

use crate::conversion::{ConversionCost, SuccessfulConversion};

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct ImportIx(pub usize);

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct HypothesisIx(pub usize);

/// Sealed natural-deduction derivation tree. External crates cannot construct
/// variants directly; they must use `felix_kernel::proof` builders or replay.
pub struct KernelDerivation<G> {
    node: Arc<DerivationNode<G>>,
}

impl<G: fmt::Debug> fmt::Debug for KernelDerivation<G> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt_derivation_node(&self.node, f)
    }
}

impl<G: fmt::Debug> fmt::Debug for DerivationNode<G> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt_derivation_node(self, f)
    }
}

fn fmt_derivation_node<G: fmt::Debug>(
    root: &DerivationNode<G>,
    f: &mut fmt::Formatter<'_>,
) -> fmt::Result {
    enum Piece<'a, G> {
        Node(&'a DerivationNode<G>),
        Lit(&'static str),
        Scoped(&'a ScopedCheckedCore<G>),
        Type(&'a CoreType),
        Cost(ConversionCost),
    }
    let mut stack = vec![Piece::Node(root)];
    let mut remaining = felix_core::MAX_DEBUG_NODES;
    while let Some(piece) = stack.pop() {
        match piece {
            Piece::Lit(s) => f.write_str(s)?,
            Piece::Scoped(s) => s.fmt_debug_bounded(f, &mut remaining)?,
            Piece::Type(ty) => ty.fmt_debug_bounded(f, &mut remaining)?,
            Piece::Cost(c) => fmt::Debug::fmt(&c, f)?,
            Piece::Node(node) => {
                if remaining == 0 {
                    f.write_str("<...>")?;
                    continue;
                }
                remaining -= 1;
                use DerivationNode::*;
                match node {
                    UseImportedFact(ix) => write!(f, "UseImportedFact({ix:?})")?,
                    UseLocalHypothesis(ix) => write!(f, "UseLocalHypothesis({ix:?})")?,
                    UseFoundationFact(tag) => write!(f, "UseFoundationFact({tag:?})")?,
                    TruthIntroduction => f.write_str("TruthIntroduction")?,
                    NegationIntroduction(p, d) => {
                        stack.push(Piece::Lit(")"));
                        stack.push(Piece::Node(&d.node));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Scoped(p));
                        stack.push(Piece::Lit("NegationIntroduction("));
                    }
                    NegationElimination(a, b) => {
                        stack.push(Piece::Lit(")"));
                        stack.push(Piece::Node(&b.node));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Node(&a.node));
                        stack.push(Piece::Lit("NegationElimination("));
                    }
                    ConjunctionIntroduction(a, b) => {
                        stack.push(Piece::Lit(")"));
                        stack.push(Piece::Node(&b.node));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Node(&a.node));
                        stack.push(Piece::Lit("ConjunctionIntroduction("));
                    }
                    ConjunctionLeftElimination(d) => {
                        stack.push(Piece::Lit(")"));
                        stack.push(Piece::Node(&d.node));
                        stack.push(Piece::Lit("ConjunctionLeftElimination("));
                    }
                    ConjunctionRightElimination(d) => {
                        stack.push(Piece::Lit(")"));
                        stack.push(Piece::Node(&d.node));
                        stack.push(Piece::Lit("ConjunctionRightElimination("));
                    }
                    DisjunctionLeftIntroduction(d, r) => {
                        stack.push(Piece::Lit(")"));
                        stack.push(Piece::Scoped(r));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Node(&d.node));
                        stack.push(Piece::Lit("DisjunctionLeftIntroduction("));
                    }
                    DisjunctionRightIntroduction(l, d) => {
                        stack.push(Piece::Lit(")"));
                        stack.push(Piece::Node(&d.node));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Scoped(l));
                        stack.push(Piece::Lit("DisjunctionRightIntroduction("));
                    }
                    DisjunctionElimination(a, b, c) => {
                        stack.push(Piece::Lit(")"));
                        stack.push(Piece::Node(&c.node));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Node(&b.node));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Node(&a.node));
                        stack.push(Piece::Lit("DisjunctionElimination("));
                    }
                    ExistentialIntroduction(w, b, d) => {
                        stack.push(Piece::Lit(")"));
                        stack.push(Piece::Node(&d.node));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Scoped(b));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Scoped(w));
                        stack.push(Piece::Lit("ExistentialIntroduction("));
                    }
                    ExistentialElimination(e, r, b) => {
                        stack.push(Piece::Lit(")"));
                        stack.push(Piece::Node(&b.node));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Scoped(r));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Node(&e.node));
                        stack.push(Piece::Lit("ExistentialElimination("));
                    }
                    ImplicationElimination(a, b) => {
                        stack.push(Piece::Lit(")"));
                        stack.push(Piece::Node(&b.node));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Node(&a.node));
                        stack.push(Piece::Lit("ImplicationElimination("));
                    }
                    ForallElimination(d, a) => {
                        stack.push(Piece::Lit(")"));
                        stack.push(Piece::Scoped(a));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Node(&d.node));
                        stack.push(Piece::Lit("ForallElimination("));
                    }
                    FalsumElimination(d, g) => {
                        stack.push(Piece::Lit(")"));
                        stack.push(Piece::Scoped(g));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Node(&d.node));
                        stack.push(Piece::Lit("FalsumElimination("));
                    }
                    ImplicationIntroduction(p, d) => {
                        stack.push(Piece::Lit(")"));
                        stack.push(Piece::Node(&d.node));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Scoped(p));
                        stack.push(Piece::Lit("ImplicationIntroduction("));
                    }
                    ForallIntroduction(ty, d) => {
                        stack.push(Piece::Lit(")"));
                        stack.push(Piece::Node(&d.node));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Type(ty));
                        stack.push(Piece::Lit("ForallIntroduction("));
                    }
                    ConvertJudgement(d, t, c) => {
                        stack.push(Piece::Lit(")"));
                        stack.push(Piece::Cost(*c));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Scoped(t));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Node(&d.node));
                        stack.push(Piece::Lit("ConvertJudgement("));
                    }
                    EqualityReflexivity(t) => {
                        stack.push(Piece::Lit(")"));
                        stack.push(Piece::Scoped(t));
                        stack.push(Piece::Lit("EqualityReflexivity("));
                    }
                    EqualityCongruenceApplication(a, b) => {
                        stack.push(Piece::Lit(")"));
                        stack.push(Piece::Node(&b.node));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Node(&a.node));
                        stack.push(Piece::Lit("EqualityCongruenceApplication("));
                    }
                    EqualityCongruenceLambda(ty, d) => {
                        stack.push(Piece::Lit(")"));
                        stack.push(Piece::Node(&d.node));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Type(ty));
                        stack.push(Piece::Lit("EqualityCongruenceLambda("));
                    }
                    EqualityModusPonens(e, p) => {
                        stack.push(Piece::Lit(")"));
                        stack.push(Piece::Node(&p.node));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Node(&e.node));
                        stack.push(Piece::Lit("EqualityModusPonens("));
                    }
                    ApplySetLfpBound(d, o) => {
                        stack.push(Piece::Lit(")"));
                        stack.push(Piece::Scoped(o));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Scoped(d));
                        stack.push(Piece::Lit("ApplySetLfpBound("));
                    }
                    ApplySetLfpLeast(d, o, c, p1, p2) => {
                        stack.push(Piece::Lit(")"));
                        stack.push(Piece::Node(&p2.node));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Node(&p1.node));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Scoped(c));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Scoped(o));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Scoped(d));
                        stack.push(Piece::Lit("ApplySetLfpLeast("));
                    }
                    ApplySetLfpFixed(d, o, p) => {
                        stack.push(Piece::Lit(")"));
                        stack.push(Piece::Node(&p.node));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Scoped(o));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Scoped(d));
                        stack.push(Piece::Lit("ApplySetLfpFixed("));
                    }
                    ApplySetLfpInduct(d, o, pr, el, p1, p2, p3) => {
                        stack.push(Piece::Lit(")"));
                        stack.push(Piece::Node(&p3.node));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Node(&p2.node));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Node(&p1.node));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Scoped(el));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Scoped(pr));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Scoped(o));
                        stack.push(Piece::Lit(", "));
                        stack.push(Piece::Scoped(d));
                        stack.push(Piece::Lit("ApplySetLfpInduct("));
                    }
                }
            }
        }
    }
    Ok(())
}

impl<G: Eq> Eq for KernelDerivation<G> {}

impl<G> Clone for KernelDerivation<G> {
    fn clone(&self) -> Self {
        Self {
            node: Arc::clone(&self.node),
        }
    }
}

impl<G> Drop for KernelDerivation<G> {
    fn drop(&mut self) {
        #[inline]
        fn is_leaf<G>(node: &DerivationNode<G>) -> bool {
            matches!(
                node,
                DerivationNode::UseImportedFact(_)
                    | DerivationNode::UseLocalHypothesis(_)
                    | DerivationNode::UseFoundationFact(_)
                    | DerivationNode::TruthIntroduction
                    | DerivationNode::EqualityReflexivity(_)
                    | DerivationNode::ApplySetLfpBound(_, _)
            )
        }

        if is_leaf(&self.node) {
            return;
        }

        let sentinel: Arc<DerivationNode<G>> = Arc::new(DerivationNode::TruthIntroduction);
        let root = std::mem::replace(&mut self.node, Arc::clone(&sentinel));
        let Ok(mut first) = Arc::try_unwrap(root) else {
            return;
        };

        let mut stack: Vec<Arc<DerivationNode<G>>> = Vec::new();
        let peel = |node: &mut DerivationNode<G>,
                    sentinel: &Arc<DerivationNode<G>>,
                    stack: &mut Vec<Arc<DerivationNode<G>>>| {
            let mut take_child = |child: &mut KernelDerivation<G>| {
                if !is_leaf(&child.node) {
                    stack.push(std::mem::replace(&mut child.node, Arc::clone(sentinel)));
                }
            };
            match node {
                DerivationNode::UseImportedFact(_)
                | DerivationNode::UseLocalHypothesis(_)
                | DerivationNode::UseFoundationFact(_)
                | DerivationNode::TruthIntroduction
                | DerivationNode::EqualityReflexivity(_)
                | DerivationNode::ApplySetLfpBound(_, _) => {}
                DerivationNode::NegationIntroduction(_, a)
                | DerivationNode::ConjunctionLeftElimination(a)
                | DerivationNode::ConjunctionRightElimination(a)
                | DerivationNode::DisjunctionLeftIntroduction(a, _)
                | DerivationNode::DisjunctionRightIntroduction(_, a)
                | DerivationNode::ExistentialIntroduction(_, _, a)
                | DerivationNode::ForallElimination(a, _)
                | DerivationNode::FalsumElimination(a, _)
                | DerivationNode::ImplicationIntroduction(_, a)
                | DerivationNode::ForallIntroduction(_, a)
                | DerivationNode::ConvertJudgement(a, _, _)
                | DerivationNode::EqualityCongruenceLambda(_, a)
                | DerivationNode::ApplySetLfpFixed(_, _, a) => {
                    take_child(a);
                }
                DerivationNode::NegationElimination(a, b)
                | DerivationNode::ConjunctionIntroduction(a, b)
                | DerivationNode::ExistentialElimination(a, _, b)
                | DerivationNode::ImplicationElimination(a, b)
                | DerivationNode::EqualityCongruenceApplication(a, b)
                | DerivationNode::EqualityModusPonens(a, b)
                | DerivationNode::ApplySetLfpLeast(_, _, _, a, b) => {
                    take_child(b);
                    take_child(a);
                }
                DerivationNode::DisjunctionElimination(a, b, c)
                | DerivationNode::ApplySetLfpInduct(_, _, _, _, a, b, c) => {
                    take_child(c);
                    take_child(b);
                    take_child(a);
                }
            }
        };

        peel(&mut first, &sentinel, &mut stack);
        drop(first);
        while let Some(arc_node) = stack.pop() {
            if let Ok(mut inner) = Arc::try_unwrap(arc_node) {
                peel(&mut inner, &sentinel, &mut stack);
            }
        }
    }
}

impl<G: PartialEq> PartialEq for KernelDerivation<G> {
    fn eq(&self, other: &Self) -> bool {
        #[inline]
        fn push_pair<'a, G>(
            stack: &mut Vec<(&'a DerivationNode<G>, &'a DerivationNode<G>)>,
            a: &'a KernelDerivation<G>,
            b: &'a KernelDerivation<G>,
        ) {
            if !Arc::ptr_eq(&a.node, &b.node) {
                stack.push((a.node.as_ref(), b.node.as_ref()));
            }
        }

        if Arc::ptr_eq(&self.node, &other.node) {
            return true;
        }
        let mut stack: Vec<(&DerivationNode<G>, &DerivationNode<G>)> =
            vec![(self.node.as_ref(), other.node.as_ref())];
        let mut seen: HashSet<(usize, usize)> = HashSet::new();
        while let Some((lhs, rhs)) = stack.pop() {
            if std::ptr::eq(lhs, rhs) {
                continue;
            }
            let pair = (
                lhs as *const DerivationNode<G> as usize,
                rhs as *const DerivationNode<G> as usize,
            );
            if !seen.insert(pair) {
                continue;
            }
            use DerivationNode::*;
            match (lhs, rhs) {
                (UseImportedFact(a), UseImportedFact(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (UseLocalHypothesis(a), UseLocalHypothesis(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (UseFoundationFact(a), UseFoundationFact(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (TruthIntroduction, TruthIntroduction) => {}
                (NegationIntroduction(p1, d1), NegationIntroduction(p2, d2)) => {
                    if p1 != p2 {
                        return false;
                    }
                    push_pair(&mut stack, d1, d2);
                }
                (NegationElimination(a1, b1), NegationElimination(a2, b2))
                | (ConjunctionIntroduction(a1, b1), ConjunctionIntroduction(a2, b2))
                | (ImplicationElimination(a1, b1), ImplicationElimination(a2, b2))
                | (EqualityCongruenceApplication(a1, b1), EqualityCongruenceApplication(a2, b2))
                | (EqualityModusPonens(a1, b1), EqualityModusPonens(a2, b2)) => {
                    push_pair(&mut stack, b1, b2);
                    push_pair(&mut stack, a1, a2);
                }
                (ConjunctionLeftElimination(d1), ConjunctionLeftElimination(d2))
                | (ConjunctionRightElimination(d1), ConjunctionRightElimination(d2)) => {
                    push_pair(&mut stack, d1, d2);
                }
                (DisjunctionLeftIntroduction(d1, r1), DisjunctionLeftIntroduction(d2, r2)) => {
                    if r1 != r2 {
                        return false;
                    }
                    push_pair(&mut stack, d1, d2);
                }
                (DisjunctionRightIntroduction(l1, d1), DisjunctionRightIntroduction(l2, d2)) => {
                    if l1 != l2 {
                        return false;
                    }
                    push_pair(&mut stack, d1, d2);
                }
                (DisjunctionElimination(a1, b1, c1), DisjunctionElimination(a2, b2, c2)) => {
                    push_pair(&mut stack, c1, c2);
                    push_pair(&mut stack, b1, b2);
                    push_pair(&mut stack, a1, a2);
                }
                (ExistentialIntroduction(w1, b1, d1), ExistentialIntroduction(w2, b2, d2)) => {
                    if w1 != w2 || b1 != b2 {
                        return false;
                    }
                    push_pair(&mut stack, d1, d2);
                }
                (ExistentialElimination(e1, r1, b1), ExistentialElimination(e2, r2, b2)) => {
                    if r1 != r2 {
                        return false;
                    }
                    push_pair(&mut stack, b1, b2);
                    push_pair(&mut stack, e1, e2);
                }
                (ForallElimination(d1, a1), ForallElimination(d2, a2))
                | (FalsumElimination(d1, a1), FalsumElimination(d2, a2)) => {
                    if a1 != a2 {
                        return false;
                    }
                    push_pair(&mut stack, d1, d2);
                }
                (ImplicationIntroduction(p1, d1), ImplicationIntroduction(p2, d2)) => {
                    if p1 != p2 {
                        return false;
                    }
                    push_pair(&mut stack, d1, d2);
                }
                (ForallIntroduction(t1, d1), ForallIntroduction(t2, d2))
                | (EqualityCongruenceLambda(t1, d1), EqualityCongruenceLambda(t2, d2)) => {
                    if t1 != t2 {
                        return false;
                    }
                    push_pair(&mut stack, d1, d2);
                }
                (ConvertJudgement(d1, t1, c1), ConvertJudgement(d2, t2, c2)) => {
                    if c1 != c2 || t1 != t2 {
                        return false;
                    }
                    push_pair(&mut stack, d1, d2);
                }
                (EqualityReflexivity(t1), EqualityReflexivity(t2)) => {
                    if t1 != t2 {
                        return false;
                    }
                }
                (ApplySetLfpBound(d1, o1), ApplySetLfpBound(d2, o2)) => {
                    if d1 != d2 || o1 != o2 {
                        return false;
                    }
                }
                (ApplySetLfpLeast(d1, o1, c1, p1, q1), ApplySetLfpLeast(d2, o2, c2, p2, q2)) => {
                    if d1 != d2 || o1 != o2 || c1 != c2 {
                        return false;
                    }
                    push_pair(&mut stack, q1, q2);
                    push_pair(&mut stack, p1, p2);
                }
                (ApplySetLfpFixed(d1, o1, p1), ApplySetLfpFixed(d2, o2, p2)) => {
                    if d1 != d2 || o1 != o2 {
                        return false;
                    }
                    push_pair(&mut stack, p1, p2);
                }
                (
                    ApplySetLfpInduct(d1, o1, pr1, el1, p1, q1, r1),
                    ApplySetLfpInduct(d2, o2, pr2, el2, p2, q2, r2),
                ) => {
                    if d1 != d2 || o1 != o2 || pr1 != pr2 || el1 != el2 {
                        return false;
                    }
                    push_pair(&mut stack, r1, r2);
                    push_pair(&mut stack, q1, q2);
                    push_pair(&mut stack, p1, p2);
                }
                _ => return false,
            }
        }
        true
    }
}

#[derive(Clone)]
pub(crate) enum DerivationNode<G> {
    UseImportedFact(ImportIx),
    UseLocalHypothesis(HypothesisIx),
    UseFoundationFact(FoundationAxiomTag),
    TruthIntroduction,
    NegationIntroduction(ScopedCheckedCore<G>, KernelDerivation<G>),
    NegationElimination(KernelDerivation<G>, KernelDerivation<G>),
    ConjunctionIntroduction(KernelDerivation<G>, KernelDerivation<G>),
    ConjunctionLeftElimination(KernelDerivation<G>),
    ConjunctionRightElimination(KernelDerivation<G>),
    DisjunctionLeftIntroduction(KernelDerivation<G>, ScopedCheckedCore<G>),
    DisjunctionRightIntroduction(ScopedCheckedCore<G>, KernelDerivation<G>),
    DisjunctionElimination(
        KernelDerivation<G>,
        KernelDerivation<G>,
        KernelDerivation<G>,
    ),
    ExistentialIntroduction(
        ScopedCheckedCore<G>,
        ScopedCheckedCore<G>,
        KernelDerivation<G>,
    ),
    ExistentialElimination(
        KernelDerivation<G>,
        ScopedCheckedCore<G>,
        KernelDerivation<G>,
    ),
    ImplicationElimination(KernelDerivation<G>, KernelDerivation<G>),
    ForallElimination(KernelDerivation<G>, ScopedCheckedCore<G>),
    FalsumElimination(KernelDerivation<G>, ScopedCheckedCore<G>),
    ImplicationIntroduction(ScopedCheckedCore<G>, KernelDerivation<G>),
    ForallIntroduction(CoreType, KernelDerivation<G>),
    ConvertJudgement(KernelDerivation<G>, ScopedCheckedCore<G>, ConversionCost),
    EqualityReflexivity(ScopedCheckedCore<G>),
    EqualityCongruenceApplication(KernelDerivation<G>, KernelDerivation<G>),
    EqualityCongruenceLambda(CoreType, KernelDerivation<G>),
    EqualityModusPonens(KernelDerivation<G>, KernelDerivation<G>),
    ApplySetLfpBound(ScopedCheckedCore<G>, ScopedCheckedCore<G>),
    ApplySetLfpLeast(
        ScopedCheckedCore<G>,
        ScopedCheckedCore<G>,
        ScopedCheckedCore<G>,
        KernelDerivation<G>,
        KernelDerivation<G>,
    ),
    ApplySetLfpFixed(
        ScopedCheckedCore<G>,
        ScopedCheckedCore<G>,
        KernelDerivation<G>,
    ),
    ApplySetLfpInduct(
        ScopedCheckedCore<G>,
        ScopedCheckedCore<G>,
        ScopedCheckedCore<G>,
        ScopedCheckedCore<G>,
        KernelDerivation<G>,
        KernelDerivation<G>,
        KernelDerivation<G>,
    ),
}

impl<G> KernelDerivation<G> {
    pub(crate) fn new(node: DerivationNode<G>) -> Self {
        Self {
            node: Arc::new(node),
        }
    }

    pub(crate) fn node(&self) -> &DerivationNode<G> {
        &self.node
    }

    /// Package-private bridge consuming a sealed `SuccessfulConversion` witness.
    pub(crate) fn convert_with_witness(
        proof: KernelDerivation<G>,
        witness: &SuccessfulConversion<G>,
    ) -> Self
    where
        G: Clone,
    {
        Self::new(DerivationNode::ConvertJudgement(
            proof,
            witness.target().clone(),
            witness.cost(),
        ))
    }

    /// Compute the maximum free local hypothesis index (`None` if closed with
    /// respect to external hypotheses) for every unique node in this derivation
    /// DAG in O(V) visits.
    fn compute_max_hyp_dag(&self) -> HashMap<*const DerivationNode<G>, Option<u128>> {
        use DerivationNode::*;
        let mut max_hyp: HashMap<*const DerivationNode<G>, Option<u128>> = HashMap::new();
        let mut tasks = vec![(self, false)];
        while let Some((proof, finish)) = tasks.pop() {
            let ptr = Arc::as_ptr(&proof.node);
            if max_hyp.contains_key(&ptr) {
                continue;
            }
            if !finish {
                match proof.node.as_ref() {
                    UseLocalHypothesis(HypothesisIx(ix)) => {
                        max_hyp.insert(ptr, Some(*ix as u128));
                    }
                    UseImportedFact(_)
                    | UseFoundationFact(_)
                    | TruthIntroduction
                    | EqualityReflexivity(_)
                    | ApplySetLfpBound(_, _) => {
                        max_hyp.insert(ptr, None);
                    }
                    _ => {
                        tasks.push((proof, true));
                        for (child, _) in proof.children_with_hypothesis_depth(0) {
                            tasks.push((child, false));
                        }
                    }
                }
                continue;
            }
            let merge = |a: Option<u128>, b: Option<u128>| match (a, b) {
                (Some(x), Some(y)) => Some(x.max(y)),
                (Some(x), None) | (None, Some(x)) => Some(x),
                (None, None) => None,
            };
            let val = match proof.node.as_ref() {
                NegationIntroduction(_, d) | ImplicationIntroduction(_, d) => {
                    max_hyp[&Arc::as_ptr(&d.node)].and_then(|m| m.checked_sub(1))
                }
                _ => {
                    let mut acc = None;
                    for (child, _) in proof.children_with_hypothesis_depth(0) {
                        acc = merge(acc, max_hyp[&Arc::as_ptr(&child.node)]);
                    }
                    acc
                }
            };
            max_hyp.insert(ptr, val);
        }
        max_hyp
    }

    /// Shift free local hypothesis indices by `amount` at or above `cutoff`.
    /// Shared nodes are transformed once per cutoff, preserving sharing without
    /// conflating occurrences beneath different numbers of local assumptions,
    /// and short-circuiting closed/below-cutoff subderivations in O(1).
    ///
    /// Hypothesis indices at or above `cutoff` saturate at `usize::MAX` instead
    /// of wrapping or panicking; no addressable hypothesis slice can hold
    /// `usize::MAX` entries, so saturated indices always fail closed at replay.
    pub fn weaken_hypotheses(&self, amount: usize, cutoff: usize) -> Self
    where
        G: Clone,
    {
        if amount == 0 {
            return self.clone();
        }
        let max_hyp = self.compute_max_hyp_dag();
        let initial_cutoff = cutoff as u128;
        if max_hyp[&Arc::as_ptr(&self.node)].is_none_or(|m| m < initial_cutoff) {
            return self.clone();
        }
        use DerivationNode::*;
        let mut memo: HashMap<(*const DerivationNode<G>, u128), Self> = HashMap::new();
        let mut tasks = vec![(self, initial_cutoff, false)];
        while let Some((proof, cutoff, finish)) = tasks.pop() {
            let ptr = Arc::as_ptr(&proof.node);
            let key = (ptr, cutoff);
            if memo.contains_key(&key) {
                continue;
            }
            if max_hyp[&ptr].is_none_or(|m| m < cutoff) {
                memo.insert(key, proof.clone());
                continue;
            }
            if !finish {
                tasks.push((proof, cutoff, true));
                for (child, child_cutoff) in proof.children_with_hypothesis_depth(cutoff) {
                    tasks.push((child, child_cutoff, false));
                }
                continue;
            }
            let shifted = |child: &Self, child_cutoff| {
                memo[&(Arc::as_ptr(&child.node), child_cutoff)].clone()
            };
            let node = match proof.node.as_ref() {
                UseImportedFact(ix) => UseImportedFact(*ix),
                UseLocalHypothesis(HypothesisIx(ix)) => {
                    if (*ix as u128) >= cutoff {
                        UseLocalHypothesis(HypothesisIx(ix.saturating_add(amount)))
                    } else {
                        UseLocalHypothesis(HypothesisIx(*ix))
                    }
                }
                UseFoundationFact(tag) => UseFoundationFact(*tag),
                TruthIntroduction => TruthIntroduction,
                NegationIntroduction(p, d) => {
                    NegationIntroduction(p.clone(), shifted(d, cutoff + 1))
                }
                NegationElimination(a, b) => {
                    NegationElimination(shifted(a, cutoff), shifted(b, cutoff))
                }
                ConjunctionIntroduction(a, b) => {
                    ConjunctionIntroduction(shifted(a, cutoff), shifted(b, cutoff))
                }
                ConjunctionLeftElimination(d) => ConjunctionLeftElimination(shifted(d, cutoff)),
                ConjunctionRightElimination(d) => ConjunctionRightElimination(shifted(d, cutoff)),
                DisjunctionLeftIntroduction(d, r) => {
                    DisjunctionLeftIntroduction(shifted(d, cutoff), r.clone())
                }
                DisjunctionRightIntroduction(l, d) => {
                    DisjunctionRightIntroduction(l.clone(), shifted(d, cutoff))
                }
                DisjunctionElimination(d, l, r) => DisjunctionElimination(
                    shifted(d, cutoff),
                    shifted(l, cutoff),
                    shifted(r, cutoff),
                ),
                ExistentialIntroduction(w, b, d) => {
                    ExistentialIntroduction(w.clone(), b.clone(), shifted(d, cutoff))
                }
                ExistentialElimination(e, r, b) => {
                    ExistentialElimination(shifted(e, cutoff), r.clone(), shifted(b, cutoff))
                }
                ImplicationElimination(a, b) => {
                    ImplicationElimination(shifted(a, cutoff), shifted(b, cutoff))
                }
                ForallElimination(d, a) => ForallElimination(shifted(d, cutoff), a.clone()),
                FalsumElimination(d, g) => FalsumElimination(shifted(d, cutoff), g.clone()),
                ImplicationIntroduction(p, d) => {
                    ImplicationIntroduction(p.clone(), shifted(d, cutoff + 1))
                }
                ForallIntroduction(ty, d) => ForallIntroduction(ty.clone(), shifted(d, cutoff)),
                ConvertJudgement(d, t, c) => ConvertJudgement(shifted(d, cutoff), t.clone(), *c),
                EqualityReflexivity(t) => EqualityReflexivity(t.clone()),
                EqualityCongruenceApplication(f, a) => {
                    EqualityCongruenceApplication(shifted(f, cutoff), shifted(a, cutoff))
                }
                EqualityCongruenceLambda(ty, d) => {
                    EqualityCongruenceLambda(ty.clone(), shifted(d, cutoff))
                }
                EqualityModusPonens(e, p) => {
                    EqualityModusPonens(shifted(e, cutoff), shifted(p, cutoff))
                }
                ApplySetLfpBound(d, o) => ApplySetLfpBound(d.clone(), o.clone()),
                ApplySetLfpLeast(d, o, c, p1, p2) => ApplySetLfpLeast(
                    d.clone(),
                    o.clone(),
                    c.clone(),
                    shifted(p1, cutoff),
                    shifted(p2, cutoff),
                ),
                ApplySetLfpFixed(d, o, p) => {
                    ApplySetLfpFixed(d.clone(), o.clone(), shifted(p, cutoff))
                }
                ApplySetLfpInduct(d, o, pr, el, p1, p2, p3) => ApplySetLfpInduct(
                    d.clone(),
                    o.clone(),
                    pr.clone(),
                    el.clone(),
                    shifted(p1, cutoff),
                    shifted(p2, cutoff),
                    shifted(p3, cutoff),
                ),
            };
            memo.insert(key, Self::new(node));
        }
        memo.remove(&(Arc::as_ptr(&self.node), initial_cutoff))
            .expect("root was transformed")
    }

    /// Read-only inspection of imported facts and external (outer-context)
    /// local hypotheses referenced by this derivation DAG. A shared node must be
    /// revisited at different assumption depths when it references external
    /// hypotheses, while subderivations with no external hypotheses at
    /// `local_hyp_depth` only collect imports once per unique node.
    pub fn used_imports_and_external_hypotheses(
        &self,
    ) -> (BTreeSet<ImportIx>, BTreeSet<HypothesisIx>) {
        let (imports, hypotheses, _) = self.dependencies_and_node_count();
        (imports, hypotheses)
    }

    /// Inspect dependencies and count distinct proof DAG nodes in the same
    /// traversal. The size is independent of any solver or cache metadata.
    pub fn dependencies_and_node_count(
        &self,
    ) -> (BTreeSet<ImportIx>, BTreeSet<HypothesisIx>, usize) {
        let max_hyp = self.compute_max_hyp_dag();
        let mut imports = BTreeSet::new();
        let mut hypotheses = BTreeSet::new();
        let mut seen = HashSet::new();
        let mut imports_seen: HashSet<*const DerivationNode<G>> = HashSet::new();
        let mut pending = vec![(self, 0u128)];
        while let Some((proof, local_hyp_depth)) = pending.pop() {
            let ptr = Arc::as_ptr(&proof.node);
            if max_hyp[&ptr].is_none_or(|m| m < local_hyp_depth) {
                let mut imp_stack = vec![proof];
                while let Some(sub) = imp_stack.pop() {
                    if !imports_seen.insert(Arc::as_ptr(&sub.node)) {
                        continue;
                    }
                    match sub.node.as_ref() {
                        DerivationNode::UseImportedFact(ix) => {
                            imports.insert(*ix);
                        }
                        _ => {
                            for (child, _) in sub.children_with_hypothesis_depth(0) {
                                imp_stack.push(child);
                            }
                        }
                    }
                }
                continue;
            }
            if !seen.insert((ptr, local_hyp_depth)) {
                continue;
            }
            match proof.node.as_ref() {
                DerivationNode::UseImportedFact(ix) => {
                    imports.insert(*ix);
                }
                DerivationNode::UseLocalHypothesis(HypothesisIx(ix)) => {
                    let ix_u128 = *ix as u128;
                    if ix_u128 >= local_hyp_depth {
                        let rel = usize::try_from(ix_u128 - local_hyp_depth)
                            .expect("ix - local_hyp_depth fits in usize");
                        hypotheses.insert(HypothesisIx(rel));
                    }
                }
                _ => pending.extend(proof.children_with_hypothesis_depth(local_hyp_depth)),
            }
        }
        (imports, hypotheses, max_hyp.len())
    }

    pub(crate) fn children_with_hypothesis_depth(&self, depth: u128) -> Vec<(&Self, u128)> {
        use DerivationNode::*;
        match self.node.as_ref() {
            UseImportedFact(_)
            | UseLocalHypothesis(_)
            | UseFoundationFact(_)
            | TruthIntroduction
            | EqualityReflexivity(_)
            | ApplySetLfpBound(_, _) => Vec::new(),
            NegationIntroduction(_, d) | ImplicationIntroduction(_, d) => {
                vec![(d, depth + 1)]
            }
            NegationElimination(a, b)
            | ConjunctionIntroduction(a, b)
            | ImplicationElimination(a, b)
            | EqualityCongruenceApplication(a, b)
            | EqualityModusPonens(a, b)
            | ExistentialElimination(a, _, b)
            | ApplySetLfpLeast(_, _, _, a, b) => vec![(a, depth), (b, depth)],
            ConjunctionLeftElimination(d)
            | ConjunctionRightElimination(d)
            | DisjunctionLeftIntroduction(d, _)
            | DisjunctionRightIntroduction(_, d)
            | ExistentialIntroduction(_, _, d)
            | ForallElimination(d, _)
            | FalsumElimination(d, _)
            | ForallIntroduction(_, d)
            | ConvertJudgement(d, _, _)
            | EqualityCongruenceLambda(_, d)
            | ApplySetLfpFixed(_, _, d) => vec![(d, depth)],
            DisjunctionElimination(a, b, c) | ApplySetLfpInduct(_, _, _, _, a, b, c) => {
                vec![(a, depth), (b, depth), (c, depth)]
            }
        }
    }
}

impl KernelDerivation<Infallible> {
    /// Lift a closed/foundation `KernelDerivation<Infallible>` into any global
    /// identifier space `G`. Iteratively memoizes by original `Arc` pointer so
    /// shared derivation DAGs preserve exact structural sharing and remain
    /// stack-safe.
    pub fn eliminate_void<G>(&self) -> KernelDerivation<G> {
        use DerivationNode::*;
        let mut memo: HashMap<*const DerivationNode<Infallible>, KernelDerivation<G>> =
            HashMap::new();
        let mut tasks = vec![(self, false)];
        while let Some((proof, finish)) = tasks.pop() {
            let key = Arc::as_ptr(&proof.node);
            if memo.contains_key(&key) {
                continue;
            }
            if !finish {
                tasks.push((proof, true));
                for (child, _) in proof.children_with_hypothesis_depth(0) {
                    tasks.push((child, false));
                }
                continue;
            }
            let lift = |child: &Self| memo[&Arc::as_ptr(&child.node)].clone();
            let node = match proof.node.as_ref() {
                UseImportedFact(ix) => UseImportedFact(*ix),
                UseLocalHypothesis(ix) => UseLocalHypothesis(*ix),
                UseFoundationFact(tag) => UseFoundationFact(*tag),
                TruthIntroduction => TruthIntroduction,
                NegationIntroduction(p, d) => NegationIntroduction(p.eliminate_void(), lift(d)),
                NegationElimination(a, b) => NegationElimination(lift(a), lift(b)),
                ConjunctionIntroduction(a, b) => ConjunctionIntroduction(lift(a), lift(b)),
                ConjunctionLeftElimination(d) => ConjunctionLeftElimination(lift(d)),
                ConjunctionRightElimination(d) => ConjunctionRightElimination(lift(d)),
                DisjunctionLeftIntroduction(d, r) => {
                    DisjunctionLeftIntroduction(lift(d), r.eliminate_void())
                }
                DisjunctionRightIntroduction(l, d) => {
                    DisjunctionRightIntroduction(l.eliminate_void(), lift(d))
                }
                DisjunctionElimination(d, l, r) => {
                    DisjunctionElimination(lift(d), lift(l), lift(r))
                }
                ExistentialIntroduction(w, b, d) => {
                    ExistentialIntroduction(w.eliminate_void(), b.eliminate_void(), lift(d))
                }
                ExistentialElimination(e, r, b) => {
                    ExistentialElimination(lift(e), r.eliminate_void(), lift(b))
                }
                ImplicationElimination(a, b) => ImplicationElimination(lift(a), lift(b)),
                ForallElimination(d, a) => ForallElimination(lift(d), a.eliminate_void()),
                FalsumElimination(d, g) => FalsumElimination(lift(d), g.eliminate_void()),
                ImplicationIntroduction(p, d) => {
                    ImplicationIntroduction(p.eliminate_void(), lift(d))
                }
                ForallIntroduction(ty, d) => ForallIntroduction(ty.clone(), lift(d)),
                ConvertJudgement(d, t, c) => ConvertJudgement(lift(d), t.eliminate_void(), *c),
                EqualityReflexivity(t) => EqualityReflexivity(t.eliminate_void()),
                EqualityCongruenceApplication(f, a) => {
                    EqualityCongruenceApplication(lift(f), lift(a))
                }
                EqualityCongruenceLambda(ty, d) => EqualityCongruenceLambda(ty.clone(), lift(d)),
                EqualityModusPonens(e, p) => EqualityModusPonens(lift(e), lift(p)),
                ApplySetLfpBound(d, o) => ApplySetLfpBound(d.eliminate_void(), o.eliminate_void()),
                ApplySetLfpLeast(d, o, c, p1, p2) => ApplySetLfpLeast(
                    d.eliminate_void(),
                    o.eliminate_void(),
                    c.eliminate_void(),
                    lift(p1),
                    lift(p2),
                ),
                ApplySetLfpFixed(d, o, p) => {
                    ApplySetLfpFixed(d.eliminate_void(), o.eliminate_void(), lift(p))
                }
                ApplySetLfpInduct(d, o, pr, el, p1, p2, p3) => ApplySetLfpInduct(
                    d.eliminate_void(),
                    o.eliminate_void(),
                    pr.eliminate_void(),
                    el.eliminate_void(),
                    lift(p1),
                    lift(p2),
                    lift(p3),
                ),
            };
            memo.insert(key, KernelDerivation::new(node));
        }
        memo.remove(&Arc::as_ptr(&self.node))
            .expect("root was transformed")
    }
}

mod replay;
pub use replay::{
    replay_closed_derivation, replay_closed_derivation_with_limits, replay_counters,
    replay_derivation, replay_derivation_with_limits, DerivationReplayError, KernelReplayLimits,
};
