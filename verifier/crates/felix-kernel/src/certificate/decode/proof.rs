use felix_core::FoundationAxiomTag;

use super::{w, Invalid, Reader, Result, Tables};
use crate::{
    derivation::DerivationNode, ConversionCost, HypothesisIx, ImportIx, KernelDerivation,
    PRODUCTION_CONVERSION_OPERATION_LIMIT,
};

pub(super) struct Proof<G> {
    pub(super) value: KernelDerivation<G>,
    pub(super) required_imports: usize,
    pub(super) required_hypotheses: usize,
    height: u64,
}

// A claim only. Kernel replay independently recomputes and checks exact cost.
fn cost(r: &mut Reader) -> Result<ConversionCost> {
    let amount = u64::from(r.word()?);
    if amount > PRODUCTION_CONVERSION_OPERATION_LIMIT.amount() {
        return Err(Invalid("conversion cost"));
    }
    Ok(ConversionCost::from_raw(amount))
}

impl<G: Clone + Ord> Tables<'_, G> {
    pub(super) fn read_proof(&mut self, r: &mut Reader, tag: u8) -> Result<()> {
        use DerivationNode::*;
        let mut height = 1;
        let mut imports = 0;
        let mut hypotheses = 0;
        let mut child = |r: &mut Reader, discharged: usize| -> Result<_> {
            let p = r.reference(&self.proofs)?;
            height = height.max(p.height + 1);
            imports = imports.max(p.required_imports);
            hypotheses = hypotheses.max(p.required_hypotheses.saturating_sub(discharged));
            Ok(p.value.clone())
        };
        let scope = |r: &mut Reader| -> Result<_> { Ok(r.reference(&self.scopes)?.clone()) };
        let node = match tag {
            w::USE_IMPORTED_FACT => UseImportedFact(ImportIx(r.index()?)),
            w::USE_LOCAL_HYPOTHESIS => UseLocalHypothesis(HypothesisIx(r.index()?)),
            w::USE_FOUNDATION_FACT => UseFoundationFact(
                FoundationAxiomTag::from_code(r.code()?)
                    .map_err(|_| Invalid("foundation axiom"))?,
            ),
            w::TRUTH_INTRODUCTION => TruthIntroduction,
            w::NEGATION_INTRODUCTION => NegationIntroduction(scope(r)?, child(r, 1)?),
            w::NEGATION_ELIMINATION => NegationElimination(child(r, 0)?, child(r, 0)?),
            w::CONJUNCTION_INTRODUCTION => ConjunctionIntroduction(child(r, 0)?, child(r, 0)?),
            w::CONJUNCTION_LEFT_ELIMINATION => ConjunctionLeftElimination(child(r, 0)?),
            w::CONJUNCTION_RIGHT_ELIMINATION => ConjunctionRightElimination(child(r, 0)?),
            w::DISJUNCTION_LEFT_INTRODUCTION => {
                DisjunctionLeftIntroduction(child(r, 0)?, scope(r)?)
            }
            w::DISJUNCTION_RIGHT_INTRODUCTION => {
                DisjunctionRightIntroduction(scope(r)?, child(r, 0)?)
            }
            w::DISJUNCTION_ELIMINATION => {
                DisjunctionElimination(child(r, 0)?, child(r, 0)?, child(r, 0)?)
            }
            w::EXISTENTIAL_INTRODUCTION => {
                ExistentialIntroduction(scope(r)?, scope(r)?, child(r, 0)?)
            }
            w::EXISTENTIAL_ELIMINATION => {
                ExistentialElimination(child(r, 0)?, scope(r)?, child(r, 0)?)
            }
            w::IMPLICATION_ELIMINATION => ImplicationElimination(child(r, 0)?, child(r, 0)?),
            w::FORALL_ELIMINATION => ForallElimination(child(r, 0)?, scope(r)?),
            w::FALSUM_ELIMINATION => FalsumElimination(child(r, 0)?, scope(r)?),
            w::IMPLICATION_INTRODUCTION => ImplicationIntroduction(scope(r)?, child(r, 1)?),
            w::FORALL_INTRODUCTION => ForallIntroduction(self.ty(r)?, child(r, 0)?),
            w::CONVERT_JUDGEMENT => ConvertJudgement(child(r, 0)?, scope(r)?, cost(r)?),
            w::EQUALITY_REFLEXIVITY => EqualityReflexivity(scope(r)?),
            w::EQUALITY_CONGRUENCE_APPLICATION => {
                EqualityCongruenceApplication(child(r, 0)?, child(r, 0)?)
            }
            w::EQUALITY_CONGRUENCE_LAMBDA => EqualityCongruenceLambda(self.ty(r)?, child(r, 0)?),
            w::EQUALITY_MODUS_PONENS => EqualityModusPonens(child(r, 0)?, child(r, 0)?),
            w::APPLY_SET_LFP_BOUND => ApplySetLfpBound(scope(r)?, scope(r)?),
            w::APPLY_SET_LFP_LEAST => {
                ApplySetLfpLeast(scope(r)?, scope(r)?, scope(r)?, child(r, 0)?, child(r, 0)?)
            }
            w::APPLY_SET_LFP_FIXED => ApplySetLfpFixed(scope(r)?, scope(r)?, child(r, 0)?),
            w::APPLY_SET_LFP_INDUCT => ApplySetLfpInduct(
                scope(r)?,
                scope(r)?,
                scope(r)?,
                scope(r)?,
                child(r, 0)?,
                child(r, 0)?,
                child(r, 0)?,
            ),
            _ => return Err(Invalid("unknown tag")),
        };
        match &node {
            UseImportedFact(ix) => {
                imports = ix.0.checked_add(1).ok_or(Invalid("import overflow"))?
            }
            UseLocalHypothesis(ix) => {
                hypotheses = ix.0.checked_add(1).ok_or(Invalid("hypothesis overflow"))?
            }
            _ => {}
        }
        r.depth(height)?;
        self.proofs.push(Proof {
            value: KernelDerivation::new(node),
            required_imports: imports,
            required_hypotheses: hypotheses,
            height,
        });
        Ok(())
    }
}
