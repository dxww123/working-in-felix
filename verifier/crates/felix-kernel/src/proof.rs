//! Proof-producing natural-deduction combinators (`Felix.Checking.Kernel.Proof`).
//!
//! Builders check every step through `semantics` and retain a sealed
//! `KernelDerivation` tree that can be independently replayed.

use felix_core::{
    check_scoped_canonical_core, weaken_checked_scoped_core, CanonicalTerm, CheckedFoundation,
    CoreCheckError, CoreContext, CoreType, FoundationAxiomTag, FrozenCheckedCore, GlobalTyping,
    ScopedCheckedCore,
};

use crate::conversion::{
    witness_conversion_checked, ConversionFailure, ConversionLimit, ConversionWitnessResult,
    SuccessfulConversion, PRODUCTION_CONVERSION_OPERATION_LIMIT,
};
use crate::derivation::{DerivationNode, HypothesisIx, ImportIx, KernelDerivation};
use crate::semantics::{
    conjunction_introduction, conjunction_left_elimination, conjunction_right_elimination,
    disjunction_elimination, disjunction_left_introduction, disjunction_right_introduction,
    equality_congruence_application, equality_congruence_lambda, equality_modus_ponens,
    equality_reflexivity, existential_elimination, existential_introduction, falsum_elimination,
    forall_elimination, forall_introduction, implication_elimination, implication_introduction,
    negation_elimination, negation_introduction, truth_introduction, KernelSemanticsError,
};

/// Lexical and hypothesis context for proof construction.
#[derive(Clone, Debug)]
pub struct ProofContext<G> {
    foundation: CheckedFoundation,
    global_typing: GlobalTyping<G>,
    types: CoreContext,
    hypotheses: Vec<ScopedCheckedCore<G>>,
}

impl<G: Clone + Ord> ProofContext<G> {
    pub fn root(foundation: CheckedFoundation, global_typing: GlobalTyping<G>) -> Self {
        Self {
            foundation,
            global_typing,
            types: CoreContext::empty(),
            hypotheses: Vec::new(),
        }
    }

    pub fn scoped(
        foundation: CheckedFoundation,
        global_typing: GlobalTyping<G>,
        types: CoreContext,
        hypotheses: Vec<ScopedCheckedCore<G>>,
    ) -> Self {
        Self {
            foundation,
            global_typing,
            types,
            hypotheses,
        }
    }

    pub fn foundation(&self) -> &CheckedFoundation {
        &self.foundation
    }

    pub fn global_typing(&self) -> &GlobalTyping<G> {
        &self.global_typing
    }

    pub fn types(&self) -> &CoreContext {
        &self.types
    }

    pub fn hypotheses(&self) -> &[ScopedCheckedCore<G>] {
        &self.hypotheses
    }

    pub fn extend_hypothesis(&self, hyp: ScopedCheckedCore<G>) -> Self {
        let mut hyps = Vec::with_capacity(self.hypotheses.len() + 1);
        hyps.push(hyp);
        hyps.extend_from_slice(&self.hypotheses);
        Self {
            foundation: self.foundation.clone(),
            global_typing: self.global_typing.clone(),
            types: self.types.clone(),
            hypotheses: hyps,
        }
    }

    pub fn extend_binder(&self, binder_type: CoreType) -> Self {
        let types = self.types.push(binder_type.clone());
        let hypotheses = self
            .hypotheses
            .iter()
            .map(|h| weaken_checked_scoped_core(binder_type.clone(), h))
            .collect();
        Self {
            foundation: self.foundation.clone(),
            global_typing: self.global_typing.clone(),
            types,
            hypotheses,
        }
    }

    pub fn scoped_term(
        &self,
        term: &CanonicalTerm<G>,
    ) -> Result<ScopedCheckedCore<G>, CoreCheckError> {
        check_scoped_canonical_core(&self.global_typing, &self.types, term)
    }
}

/// Sealed pair of a proven statement and its replayable `KernelDerivation`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BuiltProof<G> {
    statement: ScopedCheckedCore<G>,
    derivation: KernelDerivation<G>,
}

impl<G> BuiltProof<G> {
    pub(crate) fn replay(
        foundation: &CheckedFoundation,
        gt: &GlobalTyping<G>,
        imports: &[FrozenCheckedCore<G>],
        context: &CoreContext,
        hypotheses: &[ScopedCheckedCore<G>],
        derivation: &KernelDerivation<G>,
    ) -> Result<Self, crate::DerivationReplayError>
    where
        G: Clone + Ord,
    {
        let statement =
            crate::replay_derivation(foundation, gt, imports, context, hypotheses, derivation)?;
        Ok(Self {
            statement,
            derivation: derivation.clone(),
        })
    }

    pub fn statement(&self) -> &ScopedCheckedCore<G> {
        &self.statement
    }

    pub fn derivation(&self) -> &KernelDerivation<G> {
        &self.derivation
    }

    pub fn weaken_hypotheses(&self, amount: usize) -> Self
    where
        G: Clone,
    {
        Self {
            statement: self.statement.clone(),
            derivation: self.derivation.weaken_hypotheses(amount, 0),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProofBuildError {
    HypothesisOutOfRange(HypothesisIx),
    Semantics(KernelSemanticsError),
    ConversionFailed(ConversionFailure),
    NotConvertible,
}

pub fn imported_proof<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    index: ImportIx,
    fact: &FrozenCheckedCore<G>,
) -> BuiltProof<G> {
    BuiltProof {
        statement: fact.embed_in_context(ctx.types().clone()),
        derivation: KernelDerivation::new(DerivationNode::UseImportedFact(index)),
    }
}

pub fn foundation_proof<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    tag: FoundationAxiomTag,
) -> BuiltProof<G> {
    let ax = ctx.foundation().axiom_frozen(tag).eliminate_void::<G>();
    BuiltProof {
        statement: ax.embed_in_context(ctx.types().clone()),
        derivation: KernelDerivation::new(DerivationNode::UseFoundationFact(tag)),
    }
}

pub fn hypothesis_proof<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    index: HypothesisIx,
) -> Result<BuiltProof<G>, ProofBuildError> {
    let hyp = ctx
        .hypotheses()
        .get(index.0)
        .cloned()
        .ok_or(ProofBuildError::HypothesisOutOfRange(index))?;
    if hyp.context() != ctx.types() {
        return Err(ProofBuildError::Semantics(
            KernelSemanticsError::ContextMismatch(ctx.types().clone(), hyp.context().clone()),
        ));
    }
    if *hyp.core_type() != CoreType::Prop {
        return Err(ProofBuildError::Semantics(
            KernelSemanticsError::ExpectedProposition(hyp.core_type().clone()),
        ));
    }
    Ok(BuiltProof {
        statement: hyp,
        derivation: KernelDerivation::new(DerivationNode::UseLocalHypothesis(index)),
    })
}

pub fn truth_introduction_proof<G: Clone + Ord>(
    ctx: &ProofContext<G>,
) -> Result<BuiltProof<G>, ProofBuildError> {
    let statement =
        truth_introduction(ctx.global_typing(), ctx.types()).map_err(ProofBuildError::Semantics)?;
    Ok(BuiltProof {
        statement,
        derivation: KernelDerivation::new(DerivationNode::TruthIntroduction),
    })
}

pub fn negation_introduction_proof<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    premise: ScopedCheckedCore<G>,
    falsum_proof: BuiltProof<G>,
) -> Result<BuiltProof<G>, ProofBuildError> {
    let statement = negation_introduction(ctx.global_typing(), &premise, falsum_proof.statement())
        .map_err(ProofBuildError::Semantics)?;
    Ok(BuiltProof {
        statement,
        derivation: KernelDerivation::new(DerivationNode::NegationIntroduction(
            premise,
            falsum_proof.derivation,
        )),
    })
}

pub fn negation_elimination_proof<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    premise: BuiltProof<G>,
    negation: BuiltProof<G>,
) -> Result<BuiltProof<G>, ProofBuildError> {
    let statement = negation_elimination(
        ctx.global_typing(),
        premise.statement(),
        negation.statement(),
    )
    .map_err(ProofBuildError::Semantics)?;
    Ok(BuiltProof {
        statement,
        derivation: KernelDerivation::new(DerivationNode::NegationElimination(
            premise.derivation,
            negation.derivation,
        )),
    })
}

pub fn conjunction_introduction_proof<G: Clone + Ord>(
    left: BuiltProof<G>,
    right: BuiltProof<G>,
) -> Result<BuiltProof<G>, ProofBuildError> {
    let statement = conjunction_introduction(left.statement(), right.statement())
        .map_err(ProofBuildError::Semantics)?;
    Ok(BuiltProof {
        statement,
        derivation: KernelDerivation::new(DerivationNode::ConjunctionIntroduction(
            left.derivation,
            right.derivation,
        )),
    })
}

pub fn conjunction_left_proof<G: Clone + Ord>(
    conj: BuiltProof<G>,
) -> Result<BuiltProof<G>, ProofBuildError> {
    let statement =
        conjunction_left_elimination(conj.statement()).map_err(ProofBuildError::Semantics)?;
    Ok(BuiltProof {
        statement,
        derivation: KernelDerivation::new(DerivationNode::ConjunctionLeftElimination(
            conj.derivation,
        )),
    })
}

pub fn conjunction_right_proof<G: Clone + Ord>(
    conj: BuiltProof<G>,
) -> Result<BuiltProof<G>, ProofBuildError> {
    let statement =
        conjunction_right_elimination(conj.statement()).map_err(ProofBuildError::Semantics)?;
    Ok(BuiltProof {
        statement,
        derivation: KernelDerivation::new(DerivationNode::ConjunctionRightElimination(
            conj.derivation,
        )),
    })
}

pub fn disjunction_left_proof<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    left: BuiltProof<G>,
    right: ScopedCheckedCore<G>,
) -> Result<BuiltProof<G>, ProofBuildError> {
    let statement = disjunction_left_introduction(ctx.global_typing(), left.statement(), &right)
        .map_err(ProofBuildError::Semantics)?;
    Ok(BuiltProof {
        statement,
        derivation: KernelDerivation::new(DerivationNode::DisjunctionLeftIntroduction(
            left.derivation,
            right,
        )),
    })
}

pub fn disjunction_right_proof<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    left: ScopedCheckedCore<G>,
    right: BuiltProof<G>,
) -> Result<BuiltProof<G>, ProofBuildError> {
    let statement = disjunction_right_introduction(ctx.global_typing(), &left, right.statement())
        .map_err(ProofBuildError::Semantics)?;
    Ok(BuiltProof {
        statement,
        derivation: KernelDerivation::new(DerivationNode::DisjunctionRightIntroduction(
            left,
            right.derivation,
        )),
    })
}

pub fn disjunction_elimination_proof<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    disj: BuiltProof<G>,
    left_branch: BuiltProof<G>,
    right_branch: BuiltProof<G>,
) -> Result<BuiltProof<G>, ProofBuildError> {
    let statement = disjunction_elimination(
        ctx.global_typing(),
        disj.statement(),
        left_branch.statement(),
        right_branch.statement(),
    )
    .map_err(ProofBuildError::Semantics)?;
    Ok(BuiltProof {
        statement,
        derivation: KernelDerivation::new(DerivationNode::DisjunctionElimination(
            disj.derivation,
            left_branch.derivation,
            right_branch.derivation,
        )),
    })
}

pub fn existential_introduction_proof<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    witness: ScopedCheckedCore<G>,
    body: ScopedCheckedCore<G>,
    instantiated: BuiltProof<G>,
) -> Result<BuiltProof<G>, ProofBuildError> {
    let statement = existential_introduction(
        ctx.global_typing(),
        &witness,
        &body,
        instantiated.statement(),
    )
    .map_err(ProofBuildError::Semantics)?;
    Ok(BuiltProof {
        statement,
        derivation: KernelDerivation::new(DerivationNode::ExistentialIntroduction(
            witness,
            body,
            instantiated.derivation,
        )),
    })
}

pub fn existential_elimination_proof<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    existential: BuiltProof<G>,
    result: ScopedCheckedCore<G>,
    body_imp: BuiltProof<G>,
) -> Result<BuiltProof<G>, ProofBuildError> {
    let statement = existential_elimination(
        ctx.global_typing(),
        existential.statement(),
        &result,
        body_imp.statement(),
    )
    .map_err(ProofBuildError::Semantics)?;
    Ok(BuiltProof {
        statement,
        derivation: KernelDerivation::new(DerivationNode::ExistentialElimination(
            existential.derivation,
            result,
            body_imp.derivation,
        )),
    })
}

pub fn implication_elimination_proof<G: Clone + Ord>(
    imp: BuiltProof<G>,
    premise: BuiltProof<G>,
) -> Result<BuiltProof<G>, ProofBuildError> {
    let statement = implication_elimination(imp.statement(), premise.statement())
        .map_err(ProofBuildError::Semantics)?;
    Ok(BuiltProof {
        statement,
        derivation: KernelDerivation::new(DerivationNode::ImplicationElimination(
            imp.derivation,
            premise.derivation,
        )),
    })
}

pub fn implication_introduction_proof<G: Clone + Ord>(
    premise: ScopedCheckedCore<G>,
    conclusion: BuiltProof<G>,
) -> Result<BuiltProof<G>, ProofBuildError> {
    let statement = implication_introduction(&premise, conclusion.statement())
        .map_err(ProofBuildError::Semantics)?;
    Ok(BuiltProof {
        statement,
        derivation: KernelDerivation::new(DerivationNode::ImplicationIntroduction(
            premise,
            conclusion.derivation,
        )),
    })
}

pub fn forall_elimination_proof<G: Clone + Ord>(
    universal: BuiltProof<G>,
    argument: ScopedCheckedCore<G>,
) -> Result<BuiltProof<G>, ProofBuildError> {
    let statement =
        forall_elimination(universal.statement(), &argument).map_err(ProofBuildError::Semantics)?;
    Ok(BuiltProof {
        statement,
        derivation: KernelDerivation::new(DerivationNode::ForallElimination(
            universal.derivation,
            argument,
        )),
    })
}

pub fn forall_introduction_proof<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    binder_type: CoreType,
    body: BuiltProof<G>,
) -> Result<BuiltProof<G>, ProofBuildError> {
    let statement = forall_introduction(ctx.global_typing(), binder_type.clone(), body.statement())
        .map_err(ProofBuildError::Semantics)?;
    Ok(BuiltProof {
        statement,
        derivation: KernelDerivation::new(DerivationNode::ForallIntroduction(
            binder_type,
            body.derivation,
        )),
    })
}

pub fn falsum_elimination_proof<G: Clone + Ord>(
    falsum: BuiltProof<G>,
    goal: ScopedCheckedCore<G>,
) -> Result<BuiltProof<G>, ProofBuildError> {
    let statement =
        falsum_elimination(falsum.statement(), &goal).map_err(ProofBuildError::Semantics)?;
    Ok(BuiltProof {
        statement,
        derivation: KernelDerivation::new(DerivationNode::FalsumElimination(
            falsum.derivation,
            goal,
        )),
    })
}

pub fn equality_reflexivity_proof<G: Clone + Ord>(
    term: ScopedCheckedCore<G>,
) -> Result<BuiltProof<G>, ProofBuildError> {
    let statement = equality_reflexivity(&term).map_err(ProofBuildError::Semantics)?;
    Ok(BuiltProof {
        statement,
        derivation: KernelDerivation::new(DerivationNode::EqualityReflexivity(term)),
    })
}

pub fn equality_congruence_application_proof<G: Clone + Ord>(
    f_eq: BuiltProof<G>,
    a_eq: BuiltProof<G>,
) -> Result<BuiltProof<G>, ProofBuildError> {
    let statement = equality_congruence_application(f_eq.statement(), a_eq.statement())
        .map_err(ProofBuildError::Semantics)?;
    Ok(BuiltProof {
        statement,
        derivation: KernelDerivation::new(DerivationNode::EqualityCongruenceApplication(
            f_eq.derivation,
            a_eq.derivation,
        )),
    })
}

pub fn equality_congruence_lambda_proof<G: Clone + Ord>(
    binder_type: CoreType,
    body_eq: BuiltProof<G>,
) -> Result<BuiltProof<G>, ProofBuildError> {
    let statement = equality_congruence_lambda(binder_type.clone(), body_eq.statement())
        .map_err(ProofBuildError::Semantics)?;
    Ok(BuiltProof {
        statement,
        derivation: KernelDerivation::new(DerivationNode::EqualityCongruenceLambda(
            binder_type,
            body_eq.derivation,
        )),
    })
}

pub fn equality_modus_ponens_proof<G: Clone + Ord>(
    eq_proof: BuiltProof<G>,
    premise: BuiltProof<G>,
) -> Result<BuiltProof<G>, ProofBuildError> {
    let statement = equality_modus_ponens(eq_proof.statement(), premise.statement())
        .map_err(ProofBuildError::Semantics)?;
    Ok(BuiltProof {
        statement,
        derivation: KernelDerivation::new(DerivationNode::EqualityModusPonens(
            eq_proof.derivation,
            premise.derivation,
        )),
    })
}

pub fn conversion_proof<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    proof: BuiltProof<G>,
    target: ScopedCheckedCore<G>,
) -> Result<BuiltProof<G>, ProofBuildError> {
    conversion_proof_with_limit(ctx, PRODUCTION_CONVERSION_OPERATION_LIMIT, proof, target)
}

/// Convert `proof` using an already-checked sealed `SuccessfulConversion` witness
/// without re-running the conversion engine. Verifies that both source and
/// target are propositions, that the witness source matches `proof.statement()`,
/// and merges all sealed global type evidence onto the resulting statement.
pub fn conversion_proof_from_witness<G: Clone + Ord>(
    proof: BuiltProof<G>,
    witness: &SuccessfulConversion<G>,
) -> Result<BuiltProof<G>, ProofBuildError> {
    if *proof.statement().core_type() != CoreType::Prop
        || *witness.target().core_type() != CoreType::Prop
        || proof.statement() != witness.source()
    {
        return Err(ProofBuildError::NotConvertible);
    }
    let statement = felix_core::scoped_with_merged_globals(
        witness.target(),
        &[proof.statement(), witness.source()],
    )
    .map_err(|_| ProofBuildError::NotConvertible)?;
    Ok(BuiltProof {
        statement,
        derivation: KernelDerivation::convert_with_witness(proof.derivation, witness),
    })
}

pub fn conversion_proof_with_limit<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    limit: ConversionLimit,
    proof: BuiltProof<G>,
    target: ScopedCheckedCore<G>,
) -> Result<BuiltProof<G>, ProofBuildError> {
    let report = witness_conversion_checked(ctx.global_typing(), limit, proof.statement(), &target);
    match report.into_result() {
        Err(e) => Err(ProofBuildError::ConversionFailed(e)),
        Ok(ConversionWitnessResult::NotConvertible) => Err(ProofBuildError::NotConvertible),
        Ok(ConversionWitnessResult::Convertible(witness)) => {
            conversion_proof_from_witness(proof, &witness)
        }
    }
}

pub fn double_negation_elimination_proof<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    proposition: ScopedCheckedCore<G>,
    double_neg: BuiltProof<G>,
) -> Result<BuiltProof<G>, ProofBuildError> {
    let dne = foundation_proof(ctx, FoundationAxiomTag::DoubleNegationElim);
    let inst = forall_elimination_proof(dne, proposition)?;
    implication_elimination_proof(inst, double_neg)
}

pub fn set_lfp_bound_proof<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    domain: ScopedCheckedCore<G>,
    operator: ScopedCheckedCore<G>,
) -> Result<BuiltProof<G>, crate::set_lfp::SetLfpRuleError> {
    let statement =
        crate::set_lfp::set_lfp_bound(ctx.foundation(), ctx.global_typing(), &domain, &operator)?;
    Ok(BuiltProof {
        statement,
        derivation: KernelDerivation::new(DerivationNode::ApplySetLfpBound(domain, operator)),
    })
}

pub fn set_lfp_least_proof<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    domain: ScopedCheckedCore<G>,
    operator: ScopedCheckedCore<G>,
    candidate: ScopedCheckedCore<G>,
    closed_premise: BuiltProof<G>,
    bounded_premise: BuiltProof<G>,
) -> Result<BuiltProof<G>, crate::set_lfp::SetLfpRuleError> {
    let statement = crate::set_lfp::set_lfp_least(
        ctx.foundation(),
        ctx.global_typing(),
        &domain,
        &operator,
        &candidate,
        closed_premise.statement(),
        bounded_premise.statement(),
    )?;
    Ok(BuiltProof {
        statement,
        derivation: KernelDerivation::new(DerivationNode::ApplySetLfpLeast(
            domain,
            operator,
            candidate,
            closed_premise.derivation,
            bounded_premise.derivation,
        )),
    })
}

pub fn set_lfp_fixed_proof<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    domain: ScopedCheckedCore<G>,
    operator: ScopedCheckedCore<G>,
    monotone_premise: BuiltProof<G>,
) -> Result<BuiltProof<G>, crate::set_lfp::SetLfpRuleError> {
    let statement = crate::set_lfp::set_lfp_fixed(
        ctx.foundation(),
        ctx.global_typing(),
        &domain,
        &operator,
        monotone_premise.statement(),
    )?;
    Ok(BuiltProof {
        statement,
        derivation: KernelDerivation::new(DerivationNode::ApplySetLfpFixed(
            domain,
            operator,
            monotone_premise.derivation,
        )),
    })
}

#[allow(clippy::too_many_arguments)]
pub fn set_lfp_induct_proof<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    domain: ScopedCheckedCore<G>,
    operator: ScopedCheckedCore<G>,
    predicate: ScopedCheckedCore<G>,
    element: ScopedCheckedCore<G>,
    monotone_premise: BuiltProof<G>,
    member_premise: BuiltProof<G>,
    closure_premise: BuiltProof<G>,
) -> Result<BuiltProof<G>, crate::set_lfp::SetLfpRuleError> {
    let statement = crate::set_lfp::set_lfp_induct(
        ctx.foundation(),
        ctx.global_typing(),
        &domain,
        &operator,
        &predicate,
        &element,
        monotone_premise.statement(),
        member_premise.statement(),
        closure_premise.statement(),
    )?;
    Ok(BuiltProof {
        statement,
        derivation: KernelDerivation::new(DerivationNode::ApplySetLfpInduct(
            domain,
            operator,
            predicate,
            element,
            monotone_premise.derivation,
            member_premise.derivation,
            closure_premise.derivation,
        )),
    })
}
