//! Follow the CNF derivation in both polarities inside a clause proof.

use super::super::super::ground::ground_term;
use super::super::super::skolem::SkolemState;
use crate::engines::superposition::cnf::CnfStep;
use crate::engines::superposition::term::{CanonEnv, FoLit, FoSubst, FoTerm};
use crate::reconstruct::{ProofReconstructor, ReconstructError};
use felix_core::{CanonicalTerm, CoreType};
use felix_kernel::{BuiltProof, ProofContext};
use std::collections::BTreeMap;
use std::sync::Arc;

pub(super) struct StepEvaluator<'a, G: Ord> {
    /// Positive atom proofs directly available from negative clause literals (`bar(¬A) = A`, ZERO DNE!).
    pos_map: BTreeMap<CanonicalTerm<G>, BuiltProof<G>>,
    /// Negative atom proofs directly available from positive clause literals (`bar(+A) = ¬A`).
    neg_map: BTreeMap<CanonicalTerm<G>, BuiltProof<G>>,
    ground_subst: &'a FoSubst,
    env: &'a CanonEnv<'a, G>,
    state: &'a SkolemState<G>,
    base_extra_hyps: usize,
}

impl<'a, G: Clone + Ord> StepEvaluator<'a, G> {
    pub(super) fn new(
        lits: &[FoLit],
        bar_lit_pfs: &[BuiltProof<G>],
        ground_subst: &'a FoSubst,
        env: &'a CanonEnv<'a, G>,
        state: &'a SkolemState<G>,
        base_extra_hyps: usize,
    ) -> Self {
        let mut pos_map = BTreeMap::new();
        let mut neg_map = BTreeMap::new();
        for (lit, bar_pf) in lits.iter().zip(bar_lit_pfs.iter()) {
            let atom_t = env.to_canonical_atom(&lit.atom);
            if lit.positive {
                neg_map.entry(atom_t).or_insert_with(|| bar_pf.clone());
            } else {
                pos_map.entry(atom_t).or_insert_with(|| bar_pf.clone());
            }
        }
        Self {
            pos_map,
            neg_map,
            ground_subst,
            env,
            state,
            base_extra_hyps,
        }
    }

    fn lookup_neg(
        &self,
        sub_ctx: &ProofContext<G>,
        phi_pf: BuiltProof<G>,
        shift: usize,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        let term = phi_pf.statement().term();
        if let Some(neg_pf) = self.neg_map.get(term) {
            return rec.prove_not_elim_in(sub_ctx, phi_pf, neg_pf.weaken_hypotheses(shift));
        }
        if let CanonicalTerm::Eq(ty, l, r) = term {
            let swapped = CanonicalTerm::Eq(ty.clone(), r.clone(), l.clone());
            if let Some(neg_pf) = self.neg_map.get(&swapped) {
                let sym = rec.prove_symm_in(sub_ctx, phi_pf)?;
                return rec.prove_not_elim_in(sub_ctx, sym, neg_pf.weaken_hypotheses(shift));
            }
        }
        Err(ReconstructError::CoreCheck)
    }

    fn lookup_pos(
        &self,
        sub_ctx: &ProofContext<G>,
        phi: &CanonicalTerm<G>,
        shift: usize,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        if let Some(pos_pf) = self.pos_map.get(phi) {
            return Ok(pos_pf.weaken_hypotheses(shift));
        }
        if let CanonicalTerm::Eq(ty, l, r) = phi {
            if l == r {
                let sc = sub_ctx
                    .scoped_term(l)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                return rec.prove_refl(&sc);
            }
            let swapped = CanonicalTerm::Eq(ty.clone(), r.clone(), l.clone());
            if let Some(pos_pf) = self.pos_map.get(&swapped) {
                return rec.prove_symm_in(sub_ctx, pos_pf.weaken_hypotheses(shift));
            }
        }
        Err(ReconstructError::CoreCheck)
    }

    pub(super) fn refute(
        &mut self,
        sub_ctx: &ProofContext<G>,
        mut phi_pf: BuiltProof<G>,
        mut step: &CnfStep,
        shift: usize,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        // Iteratively consume arbitrary-depth conjunction projections (`MAX_CONJ_DEPTH = 512`)
        // so deep unhoisted conjunct leaves never risk stack overflow.
        loop {
            match step {
                CnfStep::BetaEtaConvert { target_id, inner } => {
                    let target = self.env.table.norm_target(*target_id);
                    let shifted = if self.env.opened_binders == 0 {
                        target.clone()
                    } else {
                        felix_core::shift_canonical(self.env.opened_binders, 0, target)
                    };
                    let target_sc = sub_ctx
                        .scoped_term(&shifted)
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    phi_pf = rec.prove_convert_in(sub_ctx, phi_pf, &target_sc)?;
                    step = inner;
                }
                CnfStep::AndRefuteLeft(inner) => {
                    phi_pf = rec.prove_and_left(phi_pf)?;
                    step = inner;
                }
                CnfStep::AndRefuteRight(inner) => {
                    phi_pf = rec.prove_and_right(phi_pf)?;
                    step = inner;
                }
                _ => break,
            }
        }
        match step {
            CnfStep::Leaf => {
                if *phi_pf.statement().term() == CanonicalTerm::Falsum {
                    return Ok(phi_pf);
                }
                self.lookup_neg(sub_ctx, phi_pf, shift, rec)
            }
            CnfStep::Not(inner) => {
                let inner_t = match phi_pf.statement().term() {
                    CanonicalTerm::Not(a) => a.as_ref().clone(),
                    _ => return Err(ReconstructError::CoreCheck),
                };
                let inner_pf = self.prove(sub_ctx, &inner_t, inner, shift, rec)?;
                rec.prove_not_elim_in(sub_ctx, inner_pf, phi_pf)
            }
            CnfStep::OrRefute(sa, sb) => {
                let (a_t, b_t) = match phi_pf.statement().term() {
                    CanonicalTerm::Or(a, b) => (a.as_ref().clone(), b.as_ref().clone()),
                    _ => return Err(ReconstructError::CoreCheck),
                };
                let a_sc = sub_ctx
                    .scoped_term(&a_t)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                let b_sc = sub_ctx
                    .scoped_term(&b_t)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                let ext_l = sub_ctx.extend_hypothesis(a_sc.clone());
                let a_pf = rec.use_hypothesis_in(&ext_l, 0)?;
                let fal_l = self.refute(&ext_l, a_pf, sa, shift + 1, rec)?;
                let imp_l = rec.prove_imp_intro(a_sc, fal_l)?;

                let ext_r = sub_ctx.extend_hypothesis(b_sc.clone());
                let b_pf = rec.use_hypothesis_in(&ext_r, 0)?;
                let fal_r = self.refute(&ext_r, b_pf, sb, shift + 1, rec)?;
                let imp_r = rec.prove_imp_intro(b_sc, fal_r)?;
                rec.prove_or_elim_in(sub_ctx, phi_pf, imp_l, imp_r)
            }
            CnfStep::ImpRefute(sa, sb) => {
                let a_t = match phi_pf.statement().term() {
                    CanonicalTerm::Imp(a, _) => a.as_ref().clone(),
                    _ => return Err(ReconstructError::CoreCheck),
                };
                let a_pf = self.prove(sub_ctx, &a_t, sa, shift, rec)?;
                let b_pf = rec.prove_imp_elim(phi_pf, a_pf)?;
                self.refute(sub_ctx, b_pf, sb, shift, rec)
            }
            CnfStep::IffRefuteFwd(sa, sb) => {
                let a_t = match phi_pf.statement().term() {
                    CanonicalTerm::Eq(CoreType::Prop, a, _) => a.as_ref().clone(),
                    _ => return Err(ReconstructError::CoreCheck),
                };
                let a_pf = self.prove(sub_ctx, &a_t, sa, shift, rec)?;
                let b_pf = rec.prove_eq_mp(phi_pf, a_pf)?;
                self.refute(sub_ctx, b_pf, sb, shift, rec)
            }
            CnfStep::IffRefuteBwd(sb, sa) => {
                let b_t = match phi_pf.statement().term() {
                    CanonicalTerm::Eq(CoreType::Prop, _, b) => b.as_ref().clone(),
                    _ => return Err(ReconstructError::CoreCheck),
                };
                let b_pf = self.prove(sub_ctx, &b_t, sb, shift, rec)?;
                let sym = rec.prove_symm_in(sub_ctx, phi_pf)?;
                let a_pf = rec.prove_eq_mp(sym, b_pf)?;
                self.refute(sub_ctx, a_pf, sa, shift, rec)
            }
            CnfStep::ForallRefute { var, inner } => {
                let g = ground_term(&FoTerm::Var(*var), self.ground_subst, self.env.table);
                let w = self.env.to_canonical_term(&g);
                let w_sc = sub_ctx
                    .scoped_term(&w)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                let inst_pf = rec.prove_forall_elim(phi_pf, w_sc)?;
                self.refute(sub_ctx, inst_pf, inner, shift, rec)
            }
            CnfStep::ForallRefuteTerm { term, inner } => {
                let g = ground_term(term, self.ground_subst, self.env.table);
                let w = self.env.to_canonical_term(&g);
                let w_sc = sub_ctx
                    .scoped_term(&w)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                let inst_pf = rec.prove_forall_elim(phi_pf, w_sc)?;
                self.refute(sub_ctx, inst_pf, inner, shift, rec)
            }
            CnfStep::LambdaDefUnpack {
                vars,
                swapped,
                inner,
            } => {
                if *swapped {
                    phi_pf = rec.prove_symm_in(sub_ctx, phi_pf)?;
                }
                let (mut cur_ty, mut cur_lhs, mut cur_rhs) = match phi_pf.statement().term() {
                    CanonicalTerm::Eq(ty, l, r) => {
                        (ty.clone(), l.as_ref().clone(), r.as_ref().clone())
                    }
                    _ => return Err(ReconstructError::CoreCheck),
                };
                for &var in vars {
                    let CoreType::Arrow(_, ref next_cod) = cur_ty else {
                        return Err(ReconstructError::CoreCheck);
                    };
                    let CanonicalTerm::Lam(_, ref lam_body) = cur_rhs else {
                        return Err(ReconstructError::CoreCheck);
                    };
                    let next_ty = next_cod.as_ref().clone();
                    let g = ground_term(&FoTerm::Var(var), self.ground_subst, self.env.table);
                    let w = self.env.to_canonical_term(&g);
                    let w_sc = sub_ctx
                        .scoped_term(&w)
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    let refl = rec.prove_refl(&w_sc)?;
                    phi_pf = rec.prove_cong_app(phi_pf, refl)?;
                    cur_lhs = CanonicalTerm::App(Arc::new(cur_lhs), Arc::new(w.clone()));
                    cur_rhs = felix_core::instantiate_canonical(&w, lam_body.as_ref());
                    cur_ty = next_ty;
                }
                let target_eq = CanonicalTerm::Eq(cur_ty, Arc::new(cur_lhs), Arc::new(cur_rhs));
                let target_sc = sub_ctx
                    .scoped_term(&target_eq)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                let unpacked_pf = rec.prove_convert_in(sub_ctx, phi_pf, &target_sc)?;
                self.refute(sub_ctx, unpacked_pf, inner, shift, rec)
            }
            CnfStep::ExistsRefuteSkolem {
                sk_sym,
                args,
                inner,
            } => {
                let g_args: Vec<FoTerm> = args
                    .iter()
                    .map(|a| ground_term(a, self.ground_subst, self.env.table))
                    .collect();
                let sk_term = FoTerm::app(*sk_sym, g_args);
                let &hyp_level = self
                    .state
                    .sk_drinker_hyp
                    .get(&sk_term)
                    .ok_or(ReconstructError::CoreCheck)?;
                let hyp_ix = self
                    .state
                    .hyp_ix_from_level(hyp_level, self.base_extra_hyps + shift);
                let drinker_pf = rec.use_hypothesis_in(sub_ctx, hyp_ix)?;
                let body_pf = rec.prove_imp_elim(drinker_pf, phi_pf)?;
                self.refute(sub_ctx, body_pf, inner, shift, rec)
            }
            _ => Err(ReconstructError::CoreCheck),
        }
    }

    pub(super) fn prove(
        &mut self,
        sub_ctx: &ProofContext<G>,
        phi: &CanonicalTerm<G>,
        step: &CnfStep,
        shift: usize,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        match step {
            CnfStep::Leaf => {
                if *phi == CanonicalTerm::Truth {
                    return rec.prove_truth_in(sub_ctx);
                }
                self.lookup_pos(sub_ctx, phi, shift, rec)
            }
            CnfStep::Not(inner) => {
                let CanonicalTerm::Not(a) = phi else {
                    return Err(ReconstructError::CoreCheck);
                };
                let a_sc = sub_ctx
                    .scoped_term(a)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                let ext = sub_ctx.extend_hypothesis(a_sc.clone());
                let a_pf = rec.use_hypothesis_in(&ext, 0)?;
                let fal = self.refute(&ext, a_pf, inner, shift + 1, rec)?;
                rec.prove_not_intro_in(sub_ctx, a_sc, fal)
            }
            CnfStep::AndProve(sa, sb) => {
                let CanonicalTerm::And(a, b) = phi else {
                    return Err(ReconstructError::CoreCheck);
                };
                let a_pf = self.prove(sub_ctx, a, sa, shift, rec)?;
                let b_pf = self.prove(sub_ctx, b, sb, shift, rec)?;
                rec.prove_and_intro(a_pf, b_pf)
            }
            CnfStep::OrProveLeft(sa) => {
                let CanonicalTerm::Or(a, b) = phi else {
                    return Err(ReconstructError::CoreCheck);
                };
                let a_pf = self.prove(sub_ctx, a, sa, shift, rec)?;
                let b_sc = sub_ctx
                    .scoped_term(b)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                rec.prove_or_left_in(sub_ctx, a_pf, b_sc)
            }
            CnfStep::OrProveRight(sb) => {
                let CanonicalTerm::Or(a, b) = phi else {
                    return Err(ReconstructError::CoreCheck);
                };
                let a_sc = sub_ctx
                    .scoped_term(a)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                let b_pf = self.prove(sub_ctx, b, sb, shift, rec)?;
                rec.prove_or_right_in(sub_ctx, a_sc, b_pf)
            }
            CnfStep::ImpProveByRefuteAnt(sa) => {
                let CanonicalTerm::Imp(a, b) = phi else {
                    return Err(ReconstructError::CoreCheck);
                };
                let a_sc = sub_ctx
                    .scoped_term(a)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                let b_sc = sub_ctx
                    .scoped_term(b)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                let ext = sub_ctx.extend_hypothesis(a_sc.clone());
                let a_pf = rec.use_hypothesis_in(&ext, 0)?;
                let fal = self.refute(&ext, a_pf, sa, shift + 1, rec)?;
                let b_pf = rec.prove_ex_falso(fal, &b_sc)?;
                rec.prove_imp_intro(a_sc, b_pf)
            }
            CnfStep::ImpProveByProveConcl(sb) => {
                let CanonicalTerm::Imp(a, b) = phi else {
                    return Err(ReconstructError::CoreCheck);
                };
                let a_sc = sub_ctx
                    .scoped_term(a)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                let ext = sub_ctx.extend_hypothesis(a_sc.clone());
                let b_pf = self.prove(&ext, b, sb, shift + 1, rec)?;
                rec.prove_imp_intro(a_sc, b_pf)
            }
            CnfStep::IffProve { fwd, bwd } => {
                let CanonicalTerm::Eq(CoreType::Prop, a, b) = phi else {
                    return Err(ReconstructError::CoreCheck);
                };
                let a_sc = sub_ctx
                    .scoped_term(a)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                let b_sc = sub_ctx
                    .scoped_term(b)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                let imp_ab = CanonicalTerm::Imp(a.clone(), b.clone());
                let imp_ba = CanonicalTerm::Imp(b.clone(), a.clone());
                let pf_ab = self.prove(sub_ctx, &imp_ab, fwd, shift, rec)?;
                let pf_ba = self.prove(sub_ctx, &imp_ba, bwd, shift, rec)?;
                rec.prove_prop_eq_from_iff_in(sub_ctx, a_sc, b_sc, pf_ab, pf_ba)
            }
            CnfStep::ExistsProve { var, inner } => {
                let CanonicalTerm::Exists(ty, body) = phi else {
                    return Err(ReconstructError::CoreCheck);
                };
                let g = ground_term(&FoTerm::Var(*var), self.ground_subst, self.env.table);
                let w = self.env.to_canonical_term(&g);
                let w_sc = sub_ctx
                    .scoped_term(&w)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                let ext_b = sub_ctx.extend_binder(ty.clone());
                let body_sc = ext_b
                    .scoped_term(body)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                let inst_t = felix_core::instantiate_canonical(&w, body.as_ref());
                let inst_pf = self.prove(sub_ctx, &inst_t, inner, shift, rec)?;
                rec.prove_exists_intro_in(sub_ctx, w_sc, body_sc, inst_pf)
            }
            CnfStep::ForallProveSkolem {
                sk_sym,
                args,
                inner,
            } => {
                let CanonicalTerm::Forall(_, body) = phi else {
                    return Err(ReconstructError::CoreCheck);
                };
                let g_args: Vec<FoTerm> = args
                    .iter()
                    .map(|a| ground_term(a, self.ground_subst, self.env.table))
                    .collect();
                let sk_term = FoTerm::app(*sk_sym, g_args);
                let w = self.env.to_canonical_term(&sk_term);
                let inst_t = felix_core::instantiate_canonical(&w, body.as_ref());
                let inst_pf = self.prove(sub_ctx, &inst_t, inner, shift, rec)?;
                let &hyp_level = self
                    .state
                    .sk_drinker_hyp
                    .get(&sk_term)
                    .ok_or(ReconstructError::CoreCheck)?;
                let hyp_ix = self
                    .state
                    .hyp_ix_from_level(hyp_level, self.base_extra_hyps + shift);
                let drinker_pf = rec.use_hypothesis_in(sub_ctx, hyp_ix)?;
                rec.prove_imp_elim(drinker_pf, inst_pf)
            }
            _ => Err(ReconstructError::CoreCheck),
        }
    }
}
