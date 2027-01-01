//! Dispatch one ground proof step by its recorded inference. Each branch consumes
//! the same local scope and shares the caller's proof builder and inline cache.

mod equality;
mod factoring;
mod ho;
mod input;
mod propositional;
mod resolution;

use super::dag::{GroundClauseKey, GroundDagNode, LemmaRef};
use super::skolem::SkolemState;
use super::spines::HoistedSpines;
use crate::engines::superposition::calculus::{ClauseArena, StepOrigin};
use crate::engines::superposition::term::{CanonEnv, ClauseId, FoAtom, FoLit, FoSubst, SymTable};
use crate::reconstruct::{ProofReconstructor, ReconstructError};
use felix_kernel::{BuiltProof, ProofContext};
use std::collections::{BTreeMap, HashMap};

type StepProof<G> = Result<(BuiltProof<G>, usize), ReconstructError>;

struct Step<'a, 'proof, G: Ord> {
    arena: &'a ClauseArena,
    state: &'a SkolemState<G>,
    outer_depth: usize,
    lemma_level: &'a BTreeMap<GroundClauseKey, LemmaRef>,
    hoisted_spines: &'a HoistedSpines,
    avatar_assumes: &'a HashMap<(bool, FoAtom), (usize, FoLit)>,
    avatar_comp_assumes: &'a HashMap<u32, usize>,
    inlined: &'a mut BTreeMap<GroundClauseKey, (usize, usize, BuiltProof<G>)>,
    table: &'a SymTable<G>,
    rec: &'a mut ProofReconstructor<'proof, G>,
    cid: ClauseId,
    ground_subst: &'a FoSubst,
    g_lits: &'a [FoLit],
    env: &'a CanonEnv<'a, G>,
    sk_ctx: &'a ProofContext<G>,
}

#[allow(clippy::too_many_arguments)]
pub(super) fn reconstruct_step<G: Clone + Ord>(
    node: &GroundDagNode,
    arena: &ClauseArena,
    state: &SkolemState<G>,
    env: &CanonEnv<'_, G>,
    outer_depth: usize,
    lemma_level: &BTreeMap<GroundClauseKey, LemmaRef>,
    hoisted_spines: &HoistedSpines,
    avatar_assumes: &HashMap<(bool, FoAtom), (usize, FoLit)>,
    avatar_comp_assumes: &HashMap<u32, usize>,
    inlined: &mut BTreeMap<GroundClauseKey, (usize, usize, BuiltProof<G>)>,
    table: &SymTable<G>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<(BuiltProof<G>, usize), ReconstructError> {
    let clause = arena.get(node.cid);
    let step = Step {
        arena,
        state,
        outer_depth,
        lemma_level,
        hoisted_spines,
        avatar_assumes,
        avatar_comp_assumes,
        inlined,
        table,
        rec,
        cid: node.cid,
        ground_subst: &node.ground_subst,
        g_lits: &node.g_lits,
        env,
        sk_ctx: &state.ctx,
    };
    match &clause.origin {
        StepOrigin::Input(meta) => step.input(meta),
        StepOrigin::GroundEufLemma => step.ground_euf(),
        StepOrigin::AvatarAssume => step.avatar_assume(),
        StepOrigin::AvatarAssumeComp { comp_id } => step.avatar_assume_comp(*comp_id),
        StepOrigin::AvatarExport { inner, assumed } => step.avatar_export(inner, assumed),
        StepOrigin::AvatarSplit {
            parent,
            assumed,
            parts,
        } => step.avatar_split(*parent, assumed, parts),
        StepOrigin::UnitPredDiseq {
            pos_c,
            neg_c,
            neg_offset,
            diff_arg,
            mgu,
        } => step.unit_predicate_disequality(pos_c, neg_c, neg_offset, diff_arg, mgu),
        StepOrigin::SatChain { steps, conflict } => step.sat_chain(steps, conflict),
        StepOrigin::DedupLit {
            parent,
            keep_lit,
            drop_lit,
            flipped,
        } => step.deduplicate(parent, keep_lit, drop_lit, flipped),
        StepOrigin::Factoring {
            parent,
            keep_lit,
            drop_lit,
            eq_flipped,
            mgu,
        } => step.factor(parent, keep_lit, drop_lit, eq_flipped, mgu),
        StepOrigin::EqualityResolution { parent, lit, mgu } => {
            step.equality_resolution(parent, lit, mgu)
        }
        StepOrigin::EqualityFactoring {
            parent,
            lit1,
            lit2,
            flip1,
            flip2,
            mgu,
        } => step.equality_factoring(parent, lit1, lit2, flip1, flip2, mgu),
        StepOrigin::Resolution {
            c1,
            lit1,
            c2,
            lit2,
            c2_offset,
            eq_flipped,
            mgu,
        } => step.resolution(c1, lit1, c2, lit2, c2_offset, eq_flipped, mgu),
        StepOrigin::Superposition {
            eq_c,
            eq_lit,
            lhs_to_rhs,
            target_c,
            target_lit,
            target_offset,
            arg_index,
            path,
            mgu,
        } => step.superposition(
            eq_c,
            eq_lit,
            lhs_to_rhs,
            target_c,
            target_lit,
            target_offset,
            arg_index,
            path,
            mgu,
        ),
        StepOrigin::Demodulation {
            eq_c,
            lhs_to_rhs,
            target_c,
            target_lit,
            arg_index,
            path,
            matcher,
        } => step.demodulation(
            eq_c, lhs_to_rhs, target_c, target_lit, arg_index, path, matcher,
        ),
        StepOrigin::UnitCut { parent, cuts } => step.unit_cut(parent, cuts),
        StepOrigin::FoolParamod {
            parent,
            lit_idx,
            arg_index,
            path,
            replace_with_top,
        } => step.fool_paramod(parent, lit_idx, arg_index, path, *replace_with_top),
        StepOrigin::ArgCong {
            parent,
            eq_lit,
            fresh_var,
        } => step.arg_cong(parent, eq_lit, fresh_var),
        StepOrigin::BoolEqSimp {
            parent,
            lit_idx,
            deleted,
            const_is_top,
            const_on_left,
        } => step.bool_eq_simp(parent, lit_idx, deleted, const_is_top, const_on_left),
        StepOrigin::BoolEqExpand {
            parent,
            lit_idx,
            branch,
        } => step.bool_eq_expand(parent, lit_idx, branch),
        StepOrigin::BoolUnitToEq {
            parent,
            lit_idx,
            positive,
        } => step.bool_unit_to_eq(parent, *lit_idx, *positive),
        StepOrigin::BoolNarrow {
            parent,
            lit_idx,
            arg_index,
            path,
            subst,
        } => step.bool_narrow(parent, *lit_idx, *arg_index, path, subst),
        StepOrigin::BoolHoist {
            parent,
            lit_idx,
            arg_index,
            path,
            kind,
        } => step.bool_hoist(parent, *lit_idx, *arg_index, path, *kind),
        StepOrigin::BoolPropExpand {
            parent,
            lit_idx,
            branch,
        } => step.bool_prop_expand(parent, *lit_idx, *branch),
        StepOrigin::EtaReduce {
            parent,
            lit_idx,
            arg_index,
            path,
            arity,
        } => step.eta_reduce(parent, *lit_idx, *arg_index, path, *arity),
        StepOrigin::LambdaSup {
            eq_c,
            lhs_to_rhs,
            target_c,
            target_lit,
            arg_index,
            path,
            dom_arity,
            matcher,
        } => step.lambda_sup(
            eq_c,
            *lhs_to_rhs,
            target_c,
            *target_lit,
            *arg_index,
            path,
            *dom_arity,
            matcher,
        ),
        StepOrigin::HoBetaSubst(data) => {
            step.ho_beta_subst(&data.parent, &data.subst, &data.actions)
        }
        StepOrigin::LeibnizElim(data) => {
            step.leibniz_elim(&data.parent, data.kind, &data.subst, &data.converted)
        }
        StepOrigin::PosExt {
            parent,
            lit_idx,
            ext_var,
            diff_sym,
        } => step.pos_ext(parent, lit_idx, ext_var, diff_sym),
        StepOrigin::PosPredExt {
            fwd,
            bwd,
            fwd_var,
            bwd_var,
            diff_sym,
        } => step.pos_pred_ext(fwd, bwd, fwd_var, bwd_var, diff_sym),
        StepOrigin::NegExt {
            parent,
            lit_idx,
            diff_sym,
            prop_branch,
        } => step.neg_ext(parent, lit_idx, diff_sym, prop_branch),
        StepOrigin::GroundInstance { parent, subst } => step.ground_instance(parent, subst),
        StepOrigin::DirectGuardStrip {
            parent,
            subst,
            guard_units,
        } => step.direct_guard_strip(parent, subst, guard_units),
        StepOrigin::DynamicAlias => step.dynamic_alias(),
        StepOrigin::UniversalLift { .. } => Err(ReconstructError::CoreCheck),
        StepOrigin::LiftGuardAssume { guard_lit_idx } => step.lift_guard_assume(*guard_lit_idx),
    }
}
