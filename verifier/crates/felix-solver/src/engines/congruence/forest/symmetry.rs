//! Derive both implications under the binder. Nothing under the binder
//! is put in the outer congruence partition or assumed commutative.
use super::*;

fn reverse<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    body: &ScopedCheckedCore<G>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<BuiltProof<G>, ReconstructError> {
    let child = ctx.extend_hypothesis(body.clone());
    let src = rec.use_hypothesis_in(&child, 0)?;
    let proof = match body.term() {
        CanonicalTerm::And(..) => {
            let b = rec.prove_and_right(src.clone())?;
            let a = rec.prove_and_left(src)?;
            rec.prove_and_intro(b, a)?
        }
        CanonicalTerm::Eq(..) => rec.prove_symm_in(&child, src)?,
        CanonicalTerm::Or(a, b) => {
            let a = child
                .scoped_term(a)
                .map_err(|_| ReconstructError::CoreCheck)?;
            let b = child
                .scoped_term(b)
                .map_err(|_| ReconstructError::CoreCheck)?;
            let left = child.extend_hypothesis(a.clone());
            let right = child.extend_hypothesis(b.clone());
            let pa = rec.use_hypothesis_in(&left, 0)?;
            let pb = rec.use_hypothesis_in(&right, 0)?;
            let ba = rec.prove_or_right_in(&left, b.clone(), pa)?;
            let ab = rec.prove_or_left_in(&right, pb, a.clone())?;
            let l = rec.prove_imp_intro(a, ba)?;
            let r = rec.prove_imp_intro(b, ab)?;
            rec.prove_or_elim_in(&child, src, l, r)?
        }
        _ => return Err(ReconstructError::CoreCheck),
    };
    rec.prove_imp_intro(body.clone(), proof)
}

pub(super) fn prove<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    from: &CanonicalTerm<G>,
    to: &CanonicalTerm<G>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<BuiltProof<G>, ReconstructError> {
    let (CanonicalTerm::Lam(ty, l), CanonicalTerm::Lam(_, r)) = (from, to) else {
        return Err(ReconstructError::CoreCheck);
    };
    let inner = ctx.extend_binder(ty.clone());
    let a = inner
        .scoped_term(l)
        .map_err(|_| ReconstructError::CoreCheck)?;
    let b = inner
        .scoped_term(r)
        .map_err(|_| ReconstructError::CoreCheck)?;
    let ab = reverse(&inner, &a, rec)?;
    let ba = reverse(&inner, &b, rec)?;
    let eq = rec.prove_prop_eq_from_iff_in(&inner, a, b, ab, ba)?;
    rec.prove_cong_lam(ty.clone(), eq)
}
