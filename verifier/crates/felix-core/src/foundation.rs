//! The one compiled monomorphic HOL/HOTG foundation (`Felix.Checking.Foundation`).
//!
//! Includes all 20 foundation axioms, 4 guarded SetLfp kernel rules, FOF/TH0
//! structural classification, and manifest audit.

use std::collections::{BTreeMap, BTreeSet};
use std::convert::Infallible;

use crate::checked::FrozenCheckedCore;
use crate::resolved::{
    run_closed_builder_void, CheckedExpr, CoreBuilder, CoreBuilderError, LocalRef,
};
use crate::term::CanonicalTerm;
use crate::types::{CoreIntrinsicTag, CoreType};

/// Complete foundation axiom inventory (`0x00..=0x13`).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum FoundationAxiomTag {
    EmptyCharacteristic,
    PairSetCharacteristic,
    FamilyUnionCharacteristic,
    PowerSetCharacteristic,
    SeparationCharacteristic,
    ReplacementCharacteristic,
    SetExtensionality,
    SetInduction,
    PropositionalExtensionality,
    DoubleNegationElim,
    UnivOfContains,
    UnivOfTransitive,
    UnivOfFamilyUnionClosed,
    UnivOfPowerSetClosed,
    UnivOfReplacementClosed,
    UnivOfMinimal,
    GlobalChoiceMember,
    OrderedPairInjective,
    OrderedPairFirst,
    OrderedPairSecond,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct UnknownFoundationAxiomCode(pub u8);

impl FoundationAxiomTag {
    pub const ALL: [FoundationAxiomTag; 20] = [
        FoundationAxiomTag::EmptyCharacteristic,
        FoundationAxiomTag::PairSetCharacteristic,
        FoundationAxiomTag::FamilyUnionCharacteristic,
        FoundationAxiomTag::PowerSetCharacteristic,
        FoundationAxiomTag::SeparationCharacteristic,
        FoundationAxiomTag::ReplacementCharacteristic,
        FoundationAxiomTag::SetExtensionality,
        FoundationAxiomTag::SetInduction,
        FoundationAxiomTag::PropositionalExtensionality,
        FoundationAxiomTag::DoubleNegationElim,
        FoundationAxiomTag::UnivOfContains,
        FoundationAxiomTag::UnivOfTransitive,
        FoundationAxiomTag::UnivOfFamilyUnionClosed,
        FoundationAxiomTag::UnivOfPowerSetClosed,
        FoundationAxiomTag::UnivOfReplacementClosed,
        FoundationAxiomTag::UnivOfMinimal,
        FoundationAxiomTag::GlobalChoiceMember,
        FoundationAxiomTag::OrderedPairInjective,
        FoundationAxiomTag::OrderedPairFirst,
        FoundationAxiomTag::OrderedPairSecond,
    ];

    pub const fn code(self) -> u8 {
        match self {
            FoundationAxiomTag::EmptyCharacteristic => 0x00,
            FoundationAxiomTag::PairSetCharacteristic => 0x01,
            FoundationAxiomTag::FamilyUnionCharacteristic => 0x02,
            FoundationAxiomTag::PowerSetCharacteristic => 0x03,
            FoundationAxiomTag::SeparationCharacteristic => 0x04,
            FoundationAxiomTag::ReplacementCharacteristic => 0x05,
            FoundationAxiomTag::SetExtensionality => 0x06,
            FoundationAxiomTag::SetInduction => 0x07,
            FoundationAxiomTag::PropositionalExtensionality => 0x08,
            FoundationAxiomTag::DoubleNegationElim => 0x09,
            FoundationAxiomTag::UnivOfContains => 0x0a,
            FoundationAxiomTag::UnivOfTransitive => 0x0b,
            FoundationAxiomTag::UnivOfFamilyUnionClosed => 0x0c,
            FoundationAxiomTag::UnivOfPowerSetClosed => 0x0d,
            FoundationAxiomTag::UnivOfReplacementClosed => 0x0e,
            FoundationAxiomTag::UnivOfMinimal => 0x0f,
            FoundationAxiomTag::GlobalChoiceMember => 0x10,
            FoundationAxiomTag::OrderedPairInjective => 0x11,
            FoundationAxiomTag::OrderedPairFirst => 0x12,
            FoundationAxiomTag::OrderedPairSecond => 0x13,
        }
    }

    pub const fn from_code(code: u8) -> Result<Self, UnknownFoundationAxiomCode> {
        match code {
            0x00 => Ok(FoundationAxiomTag::EmptyCharacteristic),
            0x01 => Ok(FoundationAxiomTag::PairSetCharacteristic),
            0x02 => Ok(FoundationAxiomTag::FamilyUnionCharacteristic),
            0x03 => Ok(FoundationAxiomTag::PowerSetCharacteristic),
            0x04 => Ok(FoundationAxiomTag::SeparationCharacteristic),
            0x05 => Ok(FoundationAxiomTag::ReplacementCharacteristic),
            0x06 => Ok(FoundationAxiomTag::SetExtensionality),
            0x07 => Ok(FoundationAxiomTag::SetInduction),
            0x08 => Ok(FoundationAxiomTag::PropositionalExtensionality),
            0x09 => Ok(FoundationAxiomTag::DoubleNegationElim),
            0x0a => Ok(FoundationAxiomTag::UnivOfContains),
            0x0b => Ok(FoundationAxiomTag::UnivOfTransitive),
            0x0c => Ok(FoundationAxiomTag::UnivOfFamilyUnionClosed),
            0x0d => Ok(FoundationAxiomTag::UnivOfPowerSetClosed),
            0x0e => Ok(FoundationAxiomTag::UnivOfReplacementClosed),
            0x0f => Ok(FoundationAxiomTag::UnivOfMinimal),
            0x10 => Ok(FoundationAxiomTag::GlobalChoiceMember),
            0x11 => Ok(FoundationAxiomTag::OrderedPairInjective),
            0x12 => Ok(FoundationAxiomTag::OrderedPairFirst),
            0x13 => Ok(FoundationAxiomTag::OrderedPairSecond),
            other => Err(UnknownFoundationAxiomCode(other)),
        }
    }
}

/// Complete guarded-rule inventory (`0x00..=0x03`).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum KernelRuleTag {
    SetLfpBound,
    SetLfpLeast,
    SetLfpFixed,
    SetLfpInduct,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct UnknownKernelRuleCode(pub u8);

impl KernelRuleTag {
    pub const ALL: [KernelRuleTag; 4] = [
        KernelRuleTag::SetLfpBound,
        KernelRuleTag::SetLfpLeast,
        KernelRuleTag::SetLfpFixed,
        KernelRuleTag::SetLfpInduct,
    ];

    pub const fn code(self) -> u8 {
        match self {
            KernelRuleTag::SetLfpBound => 0x00,
            KernelRuleTag::SetLfpLeast => 0x01,
            KernelRuleTag::SetLfpFixed => 0x02,
            KernelRuleTag::SetLfpInduct => 0x03,
        }
    }

    pub const fn from_code(code: u8) -> Result<Self, UnknownKernelRuleCode> {
        match code {
            0x00 => Ok(KernelRuleTag::SetLfpBound),
            0x01 => Ok(KernelRuleTag::SetLfpLeast),
            0x02 => Ok(KernelRuleTag::SetLfpFixed),
            0x03 => Ok(KernelRuleTag::SetLfpInduct),
            other => Err(UnknownKernelRuleCode(other)),
        }
    }

    pub fn expected_signature(self) -> KernelRuleSignature {
        let s = CoreType::Set;
        let p = CoreType::Prop;
        match self {
            KernelRuleTag::SetLfpBound => {
                KernelRuleSignature::new(vec![s.clone(), CoreType::arrow(s.clone(), s)], 0)
            }
            KernelRuleTag::SetLfpLeast => KernelRuleSignature::new(
                vec![s.clone(), CoreType::arrow(s.clone(), s.clone()), s],
                2,
            ),
            KernelRuleTag::SetLfpFixed => {
                KernelRuleSignature::new(vec![s.clone(), CoreType::arrow(s.clone(), s)], 1)
            }
            KernelRuleTag::SetLfpInduct => KernelRuleSignature::new(
                vec![
                    s.clone(),
                    CoreType::arrow(s.clone(), s.clone()),
                    CoreType::arrow(s.clone(), p),
                    s,
                ],
                3,
            ),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct KernelRuleSignature {
    pub parameter_types: Vec<CoreType>,
    pub premise_count: usize,
}

impl KernelRuleSignature {
    pub fn new(parameter_types: Vec<CoreType>, premise_count: usize) -> Self {
        Self {
            parameter_types,
            premise_count,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum FofExclusion {
    HigherOrderBinder(CoreType),
    HigherOrderEquality(CoreType),
    HigherOrderLambda,
    HigherOrderIntrinsic(CoreIntrinsicTag),
    HigherOrderLogicalSelection(CoreType),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FoundationBackendClass {
    FofProjectable,
    RequiresTh0(Vec<FofExclusion>),
}

#[derive(Clone, Debug)]
pub struct FoundationAxiomInput {
    pub tag: FoundationAxiomTag,
    pub frozen: FrozenCheckedCore<Infallible>,
    pub backend_class: FoundationBackendClass,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FoundationRuleInput {
    pub tag: KernelRuleTag,
    pub signature: KernelRuleSignature,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FoundationAxiomConstructionError {
    BuilderFailed(FoundationAxiomTag, CoreBuilderError<Infallible>),
    TypeMismatch(FoundationAxiomTag, CoreType),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FoundationManifestError {
    MissingIntrinsic(CoreIntrinsicTag),
    DuplicateIntrinsic(CoreIntrinsicTag),
    IntrinsicTypeMismatch {
        tag: CoreIntrinsicTag,
        expected: CoreType,
        actual: CoreType,
    },
    MissingRule(KernelRuleTag),
    DuplicateRule(KernelRuleTag),
    RuleSignatureMismatch {
        tag: KernelRuleTag,
        expected: KernelRuleSignature,
        actual: KernelRuleSignature,
    },
    MissingAxiom(FoundationAxiomTag),
    DuplicateAxiom(FoundationAxiomTag),
    AxiomTypeMismatch(FoundationAxiomTag, CoreType),
    AxiomStatementMismatch(FoundationAxiomTag),
    AxiomBackendClassMismatch {
        tag: FoundationAxiomTag,
        declared: FoundationBackendClass,
        actual: FoundationBackendClass,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FoundationError {
    ConstructionFailed(Vec<FoundationAxiomConstructionError>),
    ManifestRejected(Vec<FoundationManifestError>),
}

#[derive(Clone, Debug)]
struct CheckedFoundationAxiom {
    frozen: FrozenCheckedCore<Infallible>,
    backend_class: FoundationBackendClass,
}

/// Sealed validated foundation manifest. Private fields ensure only
/// `checked_foundation()` can produce it.
#[derive(Clone, Debug)]
pub struct CheckedFoundation {
    axioms: BTreeMap<FoundationAxiomTag, CheckedFoundationAxiom>,
    rules: BTreeMap<KernelRuleTag, KernelRuleSignature>,
}

impl CheckedFoundation {
    pub fn axiom_frozen(&self, tag: FoundationAxiomTag) -> &FrozenCheckedCore<Infallible> {
        &self
            .axioms
            .get(&tag)
            .expect("checked foundation covers all axiom tags")
            .frozen
    }

    pub fn axiom_backend_class(&self, tag: FoundationAxiomTag) -> &FoundationBackendClass {
        &self
            .axioms
            .get(&tag)
            .expect("checked foundation covers all axiom tags")
            .backend_class
    }

    pub fn rule_signature(&self, tag: KernelRuleTag) -> &KernelRuleSignature {
        self.rules
            .get(&tag)
            .expect("checked foundation covers all rule tags")
    }
}

pub fn classify_frozen_core<G>(frozen: &FrozenCheckedCore<G>) -> FoundationBackendClass {
    classify_canonical_fof_structure(frozen.term())
}

pub fn classify_canonical_fof_structure<G>(term: &CanonicalTerm<G>) -> FoundationBackendClass {
    let mut exclusions = BTreeSet::new();
    collect_fof_exclusions(term, &mut exclusions);
    if exclusions.is_empty() {
        FoundationBackendClass::FofProjectable
    } else {
        FoundationBackendClass::RequiresTh0(exclusions.into_iter().collect())
    }
}

fn collect_fof_exclusions<G>(term: &CanonicalTerm<G>, out: &mut BTreeSet<FofExclusion>) {
    let mut visited = std::collections::HashSet::new();
    let mut stack = vec![term];
    while let Some(cur) = stack.pop() {
        if !visited.insert(cur as *const CanonicalTerm<G> as usize) {
            continue;
        }
        match cur {
            CanonicalTerm::Bound(_)
            | CanonicalTerm::Global(_)
            | CanonicalTerm::OpaqueInteger(_)
            | CanonicalTerm::Falsum
            | CanonicalTerm::Truth => {}
            CanonicalTerm::Intrinsic(tag) => {
                if matches!(
                    tag,
                    CoreIntrinsicTag::Sep | CoreIntrinsicTag::Repl | CoreIntrinsicTag::ISetLfp
                ) {
                    out.insert(FofExclusion::HigherOrderIntrinsic(*tag));
                }
            }
            CanonicalTerm::LogicalSelect(ty) => {
                out.insert(FofExclusion::HigherOrderLogicalSelection(ty.clone()));
            }
            CanonicalTerm::App(l, r)
            | CanonicalTerm::And(l, r)
            | CanonicalTerm::Or(l, r)
            | CanonicalTerm::Imp(l, r) => {
                stack.push(l);
                stack.push(r);
            }
            CanonicalTerm::Lam(_, b) => {
                out.insert(FofExclusion::HigherOrderLambda);
                stack.push(b);
            }
            CanonicalTerm::Not(p) => stack.push(p),
            CanonicalTerm::Eq(op_ty, l, r) => {
                if matches!(op_ty, CoreType::Arrow(_, _)) {
                    out.insert(FofExclusion::HigherOrderEquality(op_ty.clone()));
                }
                stack.push(l);
                stack.push(r);
            }
            CanonicalTerm::Forall(binder_ty, b) | CanonicalTerm::Exists(binder_ty, b) => {
                if *binder_ty != CoreType::Set {
                    out.insert(FofExclusion::HigherOrderBinder(binder_ty.clone()));
                }
                stack.push(b);
            }
        }
    }
}

pub fn foundation_axiom_dependencies<G>(term: &CanonicalTerm<G>) -> BTreeSet<FoundationAxiomTag> {
    let mut out = BTreeSet::new();
    collect_axiom_deps(term, &mut out);
    out
}

fn collect_axiom_deps<G>(term: &CanonicalTerm<G>, out: &mut BTreeSet<FoundationAxiomTag>) {
    let mut visited = std::collections::HashSet::new();
    let mut stack = vec![term];
    while let Some(cur) = stack.pop() {
        if !visited.insert(cur as *const CanonicalTerm<G> as usize) {
            continue;
        }
        match cur {
            CanonicalTerm::Intrinsic(tag) => match tag {
                CoreIntrinsicTag::Empty => {
                    out.insert(FoundationAxiomTag::EmptyCharacteristic);
                }
                CoreIntrinsicTag::PairSet => {
                    out.insert(FoundationAxiomTag::PairSetCharacteristic);
                }
                CoreIntrinsicTag::FamilyUnion => {
                    out.insert(FoundationAxiomTag::FamilyUnionCharacteristic);
                }
                CoreIntrinsicTag::PowerSet => {
                    out.insert(FoundationAxiomTag::PowerSetCharacteristic);
                }
                CoreIntrinsicTag::Sep => {
                    out.insert(FoundationAxiomTag::SeparationCharacteristic);
                }
                CoreIntrinsicTag::Repl => {
                    out.insert(FoundationAxiomTag::ReplacementCharacteristic);
                }
                CoreIntrinsicTag::GlobalChoice => {
                    out.insert(FoundationAxiomTag::GlobalChoiceMember);
                }
                CoreIntrinsicTag::OrderedPair => {
                    out.insert(FoundationAxiomTag::OrderedPairInjective);
                }
                CoreIntrinsicTag::FirstProjection => {
                    out.insert(FoundationAxiomTag::OrderedPairFirst);
                }
                CoreIntrinsicTag::SecondProjection => {
                    out.insert(FoundationAxiomTag::OrderedPairSecond);
                }
                CoreIntrinsicTag::Member | CoreIntrinsicTag::UnivOf | CoreIntrinsicTag::ISetLfp => {
                }
            },
            CanonicalTerm::App(l, r)
            | CanonicalTerm::And(l, r)
            | CanonicalTerm::Or(l, r)
            | CanonicalTerm::Imp(l, r)
            | CanonicalTerm::Eq(_, l, r) => {
                stack.push(r.as_ref());
                stack.push(l.as_ref());
            }
            CanonicalTerm::Lam(_, b)
            | CanonicalTerm::Not(b)
            | CanonicalTerm::Forall(_, b)
            | CanonicalTerm::Exists(_, b) => {
                stack.push(b.as_ref());
            }
            CanonicalTerm::Bound(_)
            | CanonicalTerm::Global(_)
            | CanonicalTerm::LogicalSelect(_)
            | CanonicalTerm::OpaqueInteger(_)
            | CanonicalTerm::Falsum
            | CanonicalTerm::Truth => {}
        }
    }
}

pub fn compiled_foundation_intrinsic_rows() -> Vec<(CoreIntrinsicTag, CoreType)> {
    CoreIntrinsicTag::ALL
        .iter()
        .map(|&tag| (tag, tag.core_type()))
        .collect()
}

pub fn compiled_foundation_rule_rows() -> Vec<FoundationRuleInput> {
    KernelRuleTag::ALL
        .iter()
        .map(|&tag| FoundationRuleInput {
            tag,
            signature: tag.expected_signature(),
        })
        .collect()
}

pub fn expected_foundation_backend_class(tag: FoundationAxiomTag) -> FoundationBackendClass {
    use FofExclusion::*;
    let s = CoreType::Set;
    let p = CoreType::Prop;
    match tag {
        FoundationAxiomTag::EmptyCharacteristic
        | FoundationAxiomTag::PairSetCharacteristic
        | FoundationAxiomTag::FamilyUnionCharacteristic
        | FoundationAxiomTag::PowerSetCharacteristic
        | FoundationAxiomTag::SetExtensionality
        | FoundationAxiomTag::UnivOfContains
        | FoundationAxiomTag::UnivOfTransitive
        | FoundationAxiomTag::UnivOfFamilyUnionClosed
        | FoundationAxiomTag::UnivOfPowerSetClosed
        | FoundationAxiomTag::GlobalChoiceMember
        | FoundationAxiomTag::OrderedPairInjective
        | FoundationAxiomTag::OrderedPairFirst
        | FoundationAxiomTag::OrderedPairSecond => FoundationBackendClass::FofProjectable,
        FoundationAxiomTag::SeparationCharacteristic => FoundationBackendClass::RequiresTh0(vec![
            HigherOrderBinder(CoreType::arrow(s, p)),
            HigherOrderIntrinsic(CoreIntrinsicTag::Sep),
        ]),
        FoundationAxiomTag::ReplacementCharacteristic
        | FoundationAxiomTag::UnivOfReplacementClosed
        | FoundationAxiomTag::UnivOfMinimal => FoundationBackendClass::RequiresTh0(vec![
            HigherOrderBinder(CoreType::arrow(s.clone(), s)),
            HigherOrderIntrinsic(CoreIntrinsicTag::Repl),
        ]),
        FoundationAxiomTag::SetInduction => {
            FoundationBackendClass::RequiresTh0(vec![HigherOrderBinder(CoreType::arrow(s, p))])
        }
        FoundationAxiomTag::PropositionalExtensionality
        | FoundationAxiomTag::DoubleNegationElim => {
            FoundationBackendClass::RequiresTh0(vec![HigherOrderBinder(p)])
        }
    }
}

// Builder helpers for constructing the 20 foundation axioms faithfully.
type FB<'id> = CoreBuilder<'id, Infallible>;
type FExpr<'id> = Result<CheckedExpr<'id, Infallible>, CoreBuilderError<Infallible>>;

fn app2<'id>(b: &FB<'id>, tag: CoreIntrinsicTag, x: FExpr<'id>, y: FExpr<'id>) -> FExpr<'id> {
    let f = b.intrinsic(tag)?;
    let fx = b.apply(f, x?)?;
    b.apply(fx, y?)
}

fn app1<'id>(b: &FB<'id>, tag: CoreIntrinsicTag, x: FExpr<'id>) -> FExpr<'id> {
    let f = b.intrinsic(tag)?;
    b.apply(f, x?)
}

fn member_b<'id>(b: &FB<'id>, elem: FExpr<'id>, set: FExpr<'id>) -> FExpr<'id> {
    app2(b, CoreIntrinsicTag::Member, elem, set)
}

fn iff_b<'id>(b: &FB<'id>, l: FExpr<'id>, r: FExpr<'id>) -> FExpr<'id> {
    b.equality(CoreType::Prop, l?, r?)
}

fn eq_set_b<'id>(b: &FB<'id>, l: FExpr<'id>, r: FExpr<'id>) -> FExpr<'id> {
    b.equality(CoreType::Set, l?, r?)
}

fn subset_b<'id>(b: &mut FB<'id>, left: &LocalRef<'id>, right: &LocalRef<'id>) -> FExpr<'id> {
    b.for_all(CoreType::Set, |b, elem| {
        let m1 = member_b(b, b.use_local(&elem), b.use_local(left))?;
        let m2 = member_b(b, b.use_local(&elem), b.use_local(right))?;
        b.imply(m1, m2)
    })
}

fn subset_expr_b<'id, FL, FR>(b: &mut FB<'id>, left: FL, right: FR) -> FExpr<'id>
where
    FL: Fn(&FB<'id>) -> FExpr<'id>,
    FR: Fn(&FB<'id>) -> FExpr<'id>,
{
    b.for_all(CoreType::Set, |b, elem| {
        let m1 = member_b(b, b.use_local(&elem), left(b))?;
        let m2 = member_b(b, b.use_local(&elem), right(b))?;
        b.imply(m1, m2)
    })
}

fn transitive_b<'id, FU>(b: &mut FB<'id>, universe: FU) -> FExpr<'id>
where
    FU: Fn(&FB<'id>) -> FExpr<'id>,
{
    b.for_all(CoreType::Set, |b, set| {
        let p = member_b(b, b.use_local(&set), universe(b))?;
        let c = subset_expr_b(b, |b| b.use_local(&set), &universe)?;
        b.imply(p, c)
    })
}

fn family_union_closed_b<'id, FU>(b: &mut FB<'id>, universe: FU) -> FExpr<'id>
where
    FU: Fn(&FB<'id>) -> FExpr<'id>,
{
    b.for_all(CoreType::Set, |b, set| {
        let p = member_b(b, b.use_local(&set), universe(b))?;
        let u = app1(b, CoreIntrinsicTag::FamilyUnion, b.use_local(&set))?;
        let c = member_b(b, Ok(u), universe(b))?;
        b.imply(p, c)
    })
}

fn power_set_closed_b<'id, FU>(b: &mut FB<'id>, universe: FU) -> FExpr<'id>
where
    FU: Fn(&FB<'id>) -> FExpr<'id>,
{
    b.for_all(CoreType::Set, |b, set| {
        let p = member_b(b, b.use_local(&set), universe(b))?;
        let ps = app1(b, CoreIntrinsicTag::PowerSet, b.use_local(&set))?;
        let c = member_b(b, Ok(ps), universe(b))?;
        b.imply(p, c)
    })
}

fn replacement_closed_b<'id, FU>(b: &mut FB<'id>, universe: FU) -> FExpr<'id>
where
    FU: Fn(&FB<'id>) -> FExpr<'id>,
{
    let fn_ty = CoreType::arrow(CoreType::Set, CoreType::Set);
    b.for_all(CoreType::Set, |b, set| {
        b.for_all(fn_ty.clone(), |b, func| {
            let p1 = member_b(b, b.use_local(&set), universe(b))?;
            let p2 = b.for_all(CoreType::Set, |b, elem| {
                let m = member_b(b, b.use_local(&elem), b.use_local(&set))?;
                let fx = b.apply(b.use_local(&func)?, b.use_local(&elem)?)?;
                let in_u = member_b(b, Ok(fx), universe(b))?;
                b.imply(m, in_u)
            })?;
            let repl = app2(
                b,
                CoreIntrinsicTag::Repl,
                b.use_local(&set),
                b.use_local(&func),
            )?;
            let concl = member_b(b, Ok(repl), universe(b))?;
            let imp2 = b.imply(p2, concl)?;
            b.imply(p1, imp2)
        })
    })
}

fn build_axiom_term<'id>(b: &mut FB<'id>, tag: FoundationAxiomTag) -> FExpr<'id> {
    match tag {
        FoundationAxiomTag::EmptyCharacteristic => b.for_all(CoreType::Set, |b, elem| {
            let lhs = member_b(b, b.use_local(&elem), b.intrinsic(CoreIntrinsicTag::Empty));
            iff_b(b, lhs, b.falsum())
        }),
        FoundationAxiomTag::PairSetCharacteristic => b.for_all(CoreType::Set, |b, left| {
            b.for_all(CoreType::Set, |b, right| {
                b.for_all(CoreType::Set, |b, elem| {
                    let pair = app2(
                        b,
                        CoreIntrinsicTag::PairSet,
                        b.use_local(&left),
                        b.use_local(&right),
                    );
                    let lhs = member_b(b, b.use_local(&elem), pair);
                    let eq1 = eq_set_b(b, b.use_local(&elem), b.use_local(&left))?;
                    let eq2 = eq_set_b(b, b.use_local(&elem), b.use_local(&right))?;
                    let rhs = b.disjunction(eq1, eq2);
                    iff_b(b, lhs, rhs)
                })
            })
        }),
        FoundationAxiomTag::FamilyUnionCharacteristic => b.for_all(CoreType::Set, |b, family| {
            b.for_all(CoreType::Set, |b, elem| {
                let lhs = member_b(
                    b,
                    b.use_local(&elem),
                    app1(b, CoreIntrinsicTag::FamilyUnion, b.use_local(&family)),
                );
                let rhs = b.exists(CoreType::Set, |b, mset| {
                    let c1 = member_b(b, b.use_local(&mset), b.use_local(&family))?;
                    let c2 = member_b(b, b.use_local(&elem), b.use_local(&mset))?;
                    b.conjunction(c1, c2)
                });
                iff_b(b, lhs, rhs)
            })
        }),
        FoundationAxiomTag::PowerSetCharacteristic => b.for_all(CoreType::Set, |b, set| {
            b.for_all(CoreType::Set, |b, cand| {
                let lhs = member_b(
                    b,
                    b.use_local(&cand),
                    app1(b, CoreIntrinsicTag::PowerSet, b.use_local(&set)),
                );
                let rhs = subset_b(b, &cand, &set);
                iff_b(b, lhs, rhs)
            })
        }),
        FoundationAxiomTag::SeparationCharacteristic => b.for_all(CoreType::Set, |b, set| {
            b.for_all(CoreType::arrow(CoreType::Set, CoreType::Prop), |b, pred| {
                b.for_all(CoreType::Set, |b, elem| {
                    let sep = app2(
                        b,
                        CoreIntrinsicTag::Sep,
                        b.use_local(&set),
                        b.use_local(&pred),
                    );
                    let lhs = member_b(b, b.use_local(&elem), sep);
                    let c1 = member_b(b, b.use_local(&elem), b.use_local(&set))?;
                    let c2 = b.apply(b.use_local(&pred)?, b.use_local(&elem)?)?;
                    let rhs = b.conjunction(c1, c2);
                    iff_b(b, lhs, rhs)
                })
            })
        }),
        FoundationAxiomTag::ReplacementCharacteristic => b.for_all(CoreType::Set, |b, set| {
            b.for_all(CoreType::arrow(CoreType::Set, CoreType::Set), |b, func| {
                b.for_all(CoreType::Set, |b, image| {
                    let repl = app2(
                        b,
                        CoreIntrinsicTag::Repl,
                        b.use_local(&set),
                        b.use_local(&func),
                    );
                    let lhs = member_b(b, b.use_local(&image), repl);
                    let rhs = b.exists(CoreType::Set, |b, elem| {
                        let c1 = member_b(b, b.use_local(&elem), b.use_local(&set))?;
                        let fx = b.apply(b.use_local(&func)?, b.use_local(&elem)?)?;
                        let c2 = eq_set_b(b, b.use_local(&image), Ok(fx))?;
                        b.conjunction(c1, c2)
                    });
                    iff_b(b, lhs, rhs)
                })
            })
        }),
        FoundationAxiomTag::SetExtensionality => b.for_all(CoreType::Set, |b, left| {
            b.for_all(CoreType::Set, |b, right| {
                let s1 = subset_b(b, &left, &right)?;
                let s2 = subset_b(b, &right, &left)?;
                let eq = eq_set_b(b, b.use_local(&left), b.use_local(&right))?;
                let imp2 = b.imply(s2, eq)?;
                b.imply(s1, imp2)
            })
        }),
        FoundationAxiomTag::SetInduction => {
            b.for_all(CoreType::arrow(CoreType::Set, CoreType::Prop), |b, pred| {
                let step = b.for_all(CoreType::Set, |b, set| {
                    let ih = b.for_all(CoreType::Set, |b, elem| {
                        let m = member_b(b, b.use_local(&elem), b.use_local(&set))?;
                        let pe = b.apply(b.use_local(&pred)?, b.use_local(&elem)?)?;
                        b.imply(m, pe)
                    })?;
                    let ps = b.apply(b.use_local(&pred)?, b.use_local(&set)?)?;
                    b.imply(ih, ps)
                })?;
                let concl = b.for_all(CoreType::Set, |b, set| {
                    b.apply(b.use_local(&pred)?, b.use_local(&set)?)
                })?;
                b.imply(step, concl)
            })
        }
        FoundationAxiomTag::PropositionalExtensionality => b.for_all(CoreType::Prop, |b, left| {
            b.for_all(CoreType::Prop, |b, right| {
                let lr = b.imply(b.use_local(&left)?, b.use_local(&right)?)?;
                let rl = b.imply(b.use_local(&right)?, b.use_local(&left)?)?;
                let eq = b.equality(CoreType::Prop, b.use_local(&left)?, b.use_local(&right)?)?;
                let imp2 = b.imply(rl, eq)?;
                b.imply(lr, imp2)
            })
        }),
        FoundationAxiomTag::DoubleNegationElim => b.for_all(CoreType::Prop, |b, prop| {
            let n1 = b.negation(b.use_local(&prop)?)?;
            let n2 = b.negation(n1)?;
            b.imply(n2, b.use_local(&prop)?)
        }),
        FoundationAxiomTag::UnivOfContains => b.for_all(CoreType::Set, |b, rank| {
            member_b(
                b,
                b.use_local(&rank),
                app1(b, CoreIntrinsicTag::UnivOf, b.use_local(&rank)),
            )
        }),
        FoundationAxiomTag::UnivOfTransitive => b.for_all(CoreType::Set, |b, rank| {
            transitive_b(b, |b| app1(b, CoreIntrinsicTag::UnivOf, b.use_local(&rank)))
        }),
        FoundationAxiomTag::UnivOfFamilyUnionClosed => b.for_all(CoreType::Set, |b, rank| {
            family_union_closed_b(b, |b| app1(b, CoreIntrinsicTag::UnivOf, b.use_local(&rank)))
        }),
        FoundationAxiomTag::UnivOfPowerSetClosed => b.for_all(CoreType::Set, |b, rank| {
            power_set_closed_b(b, |b| app1(b, CoreIntrinsicTag::UnivOf, b.use_local(&rank)))
        }),
        FoundationAxiomTag::UnivOfReplacementClosed => b.for_all(CoreType::Set, |b, rank| {
            replacement_closed_b(b, |b| app1(b, CoreIntrinsicTag::UnivOf, b.use_local(&rank)))
        }),
        FoundationAxiomTag::UnivOfMinimal => b.for_all(CoreType::Set, |b, rank| {
            b.for_all(CoreType::Set, |b, univ| {
                let p1 = member_b(b, b.use_local(&rank), b.use_local(&univ))?;
                let p2 = transitive_b(b, |b| b.use_local(&univ))?;
                let p3 = family_union_closed_b(b, |b| b.use_local(&univ))?;
                let p4 = power_set_closed_b(b, |b| b.use_local(&univ))?;
                let p5 = replacement_closed_b(b, |b| b.use_local(&univ))?;
                let concl = subset_expr_b(
                    b,
                    |b| app1(b, CoreIntrinsicTag::UnivOf, b.use_local(&rank)),
                    |b| b.use_local(&univ),
                )?;
                let i5 = b.imply(p5, concl)?;
                let i4 = b.imply(p4, i5)?;
                let i3 = b.imply(p3, i4)?;
                let i2 = b.imply(p2, i3)?;
                b.imply(p1, i2)
            })
        }),
        FoundationAxiomTag::GlobalChoiceMember => b.for_all(CoreType::Set, |b, set| {
            b.for_all(CoreType::Set, |b, elem| {
                let p = member_b(b, b.use_local(&elem), b.use_local(&set))?;
                let c = member_b(
                    b,
                    app1(b, CoreIntrinsicTag::GlobalChoice, b.use_local(&set)),
                    b.use_local(&set),
                )?;
                b.imply(p, c)
            })
        }),
        FoundationAxiomTag::OrderedPairInjective => b.for_all(CoreType::Set, |b, fl| {
            b.for_all(CoreType::Set, |b, sl| {
                b.for_all(CoreType::Set, |b, fr| {
                    b.for_all(CoreType::Set, |b, sr| {
                        let pl = app2(
                            b,
                            CoreIntrinsicTag::OrderedPair,
                            b.use_local(&fl),
                            b.use_local(&sl),
                        );
                        let pr = app2(
                            b,
                            CoreIntrinsicTag::OrderedPair,
                            b.use_local(&fr),
                            b.use_local(&sr),
                        );
                        let lhs = eq_set_b(b, pl, pr);
                        let e1 = eq_set_b(b, b.use_local(&fl), b.use_local(&fr))?;
                        let e2 = eq_set_b(b, b.use_local(&sl), b.use_local(&sr))?;
                        let rhs = b.conjunction(e1, e2);
                        iff_b(b, lhs, rhs)
                    })
                })
            })
        }),
        FoundationAxiomTag::OrderedPairFirst => b.for_all(CoreType::Set, |b, fst| {
            b.for_all(CoreType::Set, |b, snd| {
                let pair = app2(
                    b,
                    CoreIntrinsicTag::OrderedPair,
                    b.use_local(&fst),
                    b.use_local(&snd),
                );
                let proj = app1(b, CoreIntrinsicTag::FirstProjection, pair);
                eq_set_b(b, proj, b.use_local(&fst))
            })
        }),
        FoundationAxiomTag::OrderedPairSecond => b.for_all(CoreType::Set, |b, fst| {
            b.for_all(CoreType::Set, |b, snd| {
                let pair = app2(
                    b,
                    CoreIntrinsicTag::OrderedPair,
                    b.use_local(&fst),
                    b.use_local(&snd),
                );
                let proj = app1(b, CoreIntrinsicTag::SecondProjection, pair);
                eq_set_b(b, proj, b.use_local(&snd))
            })
        }),
    }
}

pub fn compiled_foundation_axiom_rows(
) -> Result<Vec<FoundationAxiomInput>, Vec<FoundationAxiomConstructionError>> {
    let mut errors = Vec::new();
    let mut rows = Vec::with_capacity(FoundationAxiomTag::ALL.len());
    for tag in FoundationAxiomTag::ALL {
        match run_closed_builder_void(|b| build_axiom_term(b, tag)) {
            Err(e) => errors.push(FoundationAxiomConstructionError::BuilderFailed(tag, e)),
            Ok(frozen) => {
                if *frozen.core_type() != CoreType::Prop {
                    errors.push(FoundationAxiomConstructionError::TypeMismatch(
                        tag,
                        frozen.core_type().clone(),
                    ));
                } else {
                    rows.push(FoundationAxiomInput {
                        tag,
                        frozen,
                        backend_class: expected_foundation_backend_class(tag),
                    });
                }
            }
        }
    }
    if errors.is_empty() {
        Ok(rows)
    } else {
        Err(errors)
    }
}

fn check_coverage<T: Copy + Eq, E>(
    expected: &[T],
    actual: &[T],
    missing: fn(T) -> E,
    duplicate: fn(T) -> E,
    out: &mut Vec<E>,
) {
    for &tag in expected {
        let count = actual.iter().filter(|&&t| t == tag).count();
        if count == 0 {
            out.push(missing(tag));
        } else if count > 1 {
            out.push(duplicate(tag));
        }
    }
}

pub fn audit_foundation_manifest(
    intrinsic_rows: &[(CoreIntrinsicTag, CoreType)],
    rule_rows: &[FoundationRuleInput],
    axiom_rows: &[FoundationAxiomInput],
) -> Result<CheckedFoundation, FoundationError> {
    let expected_rows =
        compiled_foundation_axiom_rows().map_err(FoundationError::ConstructionFailed)?;
    let expected_map: BTreeMap<FoundationAxiomTag, FrozenCheckedCore<Infallible>> = expected_rows
        .into_iter()
        .map(|r| (r.tag, r.frozen))
        .collect();

    let mut errors = Vec::new();

    let actual_intrinsics: Vec<CoreIntrinsicTag> = intrinsic_rows.iter().map(|(t, _)| *t).collect();
    check_coverage(
        &CoreIntrinsicTag::ALL,
        &actual_intrinsics,
        FoundationManifestError::MissingIntrinsic,
        FoundationManifestError::DuplicateIntrinsic,
        &mut errors,
    );
    for (tag, actual) in intrinsic_rows {
        let expected = tag.core_type();
        if *actual != expected {
            errors.push(FoundationManifestError::IntrinsicTypeMismatch {
                tag: *tag,
                expected,
                actual: actual.clone(),
            });
        }
    }

    let actual_rules: Vec<KernelRuleTag> = rule_rows.iter().map(|r| r.tag).collect();
    check_coverage(
        &KernelRuleTag::ALL,
        &actual_rules,
        FoundationManifestError::MissingRule,
        FoundationManifestError::DuplicateRule,
        &mut errors,
    );
    for row in rule_rows {
        let expected = row.tag.expected_signature();
        if row.signature != expected {
            errors.push(FoundationManifestError::RuleSignatureMismatch {
                tag: row.tag,
                expected,
                actual: row.signature.clone(),
            });
        }
    }

    let actual_axioms: Vec<FoundationAxiomTag> = axiom_rows.iter().map(|r| r.tag).collect();
    check_coverage(
        &FoundationAxiomTag::ALL,
        &actual_axioms,
        FoundationManifestError::MissingAxiom,
        FoundationManifestError::DuplicateAxiom,
        &mut errors,
    );
    for row in axiom_rows {
        if *row.frozen.core_type() != CoreType::Prop {
            errors.push(FoundationManifestError::AxiomTypeMismatch(
                row.tag,
                row.frozen.core_type().clone(),
            ));
            continue;
        }
        if expected_map.get(&row.tag) != Some(&row.frozen) {
            errors.push(FoundationManifestError::AxiomStatementMismatch(row.tag));
        }
        let actual_class = classify_frozen_core(&row.frozen);
        if row.backend_class != actual_class {
            errors.push(FoundationManifestError::AxiomBackendClassMismatch {
                tag: row.tag,
                declared: row.backend_class.clone(),
                actual: actual_class,
            });
        }
    }

    if !errors.is_empty() {
        return Err(FoundationError::ManifestRejected(errors));
    }

    let axioms = axiom_rows
        .iter()
        .map(|r| {
            (
                r.tag,
                CheckedFoundationAxiom {
                    frozen: r.frozen.clone(),
                    backend_class: r.backend_class.clone(),
                },
            )
        })
        .collect();
    let rules = rule_rows
        .iter()
        .map(|r| (r.tag, r.signature.clone()))
        .collect();
    Ok(CheckedFoundation { axioms, rules })
}

/// Build and audit the canonical compiled HOL/HOTG foundation.
pub fn checked_foundation() -> Result<CheckedFoundation, FoundationError> {
    let axioms = compiled_foundation_axiom_rows().map_err(FoundationError::ConstructionFailed)?;
    let intrinsics = compiled_foundation_intrinsic_rows();
    let rules = compiled_foundation_rule_rows();
    audit_foundation_manifest(&intrinsics, &rules, &axioms)
}
