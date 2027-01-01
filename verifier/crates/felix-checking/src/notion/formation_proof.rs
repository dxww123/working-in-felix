//! Metered kernel replay of compact `ScopedRecipe` DAGs strictly via sealed `felix-kernel`
//! combinators (`Felix.Checking.Notion.FormationProof`).
//!
//! Every node inside a scope is materialized **at most once** (`Vec<Option<BuiltProof>>`),
//! and `FrozenCheckedCore` theorem facts are interned into `auto_imports` ONLY when actually
//! present in the compacted winning recipe.

use felix_core::{
    open_scoped_exists, open_scoped_implication, split_scoped_equality, CanonicalTerm, CoreType,
    FoundationAxiomTag, FrozenCheckedCore, GlobalTyping, ScopedCheckedCore,
};
use felix_kernel::{
    conjunction_introduction_proof, conjunction_left_proof, conjunction_right_proof,
    conversion_proof_from_witness, disjunction_left_proof, disjunction_right_proof,
    equality_congruence_application_proof, equality_modus_ponens_proof, equality_reflexivity_proof,
    existential_introduction_proof, forall_elimination_proof, forall_introduction_proof,
    foundation_proof, hypothesis_proof, implication_elimination_proof,
    implication_introduction_proof, imported_proof, truth_introduction_proof,
    witness_conversion_checked, BuiltProof, ConversionPool, ConversionWitnessResult, HypothesisIx,
    ImportIx, ProofContext, PRODUCTION_CONVERSION_OPERATION_LIMIT,
};

use crate::identity::GlobalId;

use super::formation::{FormationRecipeNode, ScopedRecipe};

fn resolve_import(
    fixed_imports: &[FrozenCheckedCore<GlobalId>],
    auto_imports: &mut Option<&mut (impl crate::obvious::AutoImports + ?Sized)>,
    statement: &FrozenCheckedCore<GlobalId>,
) -> Option<ImportIx> {
    if let Some(buf) = auto_imports.as_deref_mut() {
        return Some(buf.intern_anonymous(statement));
    }
    fixed_imports
        .iter()
        .position(|imp| imp == statement)
        .map(ImportIx)
}

pub(crate) fn convert_within_pool(
    gt: &GlobalTyping<GlobalId>,
    _pctx: &ProofContext<GlobalId>,
    proof: BuiltProof<GlobalId>,
    target: &ScopedCheckedCore<GlobalId>,
    pool: &mut ConversionPool,
) -> Option<BuiltProof<GlobalId>> {
    if proof.statement() == target {
        return Some(proof);
    }
    let limit = pool.cap_limit(PRODUCTION_CONVERSION_OPERATION_LIMIT);
    if limit.amount() == 0 {
        return None;
    }
    let report = witness_conversion_checked(gt, limit, proof.statement(), target);
    *pool = pool.debit(report.cost())?;
    match report.into_result().ok()? {
        ConversionWitnessResult::Convertible(witness) => {
            conversion_proof_from_witness(proof, &witness).ok()
        }
        ConversionWitnessResult::NotConvertible => None,
    }
}

fn build_eq_sym(
    pctx: &ProofContext<GlobalId>,
    eq_pf: BuiltProof<GlobalId>,
    pool: &mut ConversionPool,
) -> Option<BuiltProof<GlobalId>> {
    let (_, lhs, rhs) = split_scoped_equality(eq_pf.statement())?;
    if lhs == rhs {
        return Some(eq_pf);
    }
    let mut conv_spent = 0u64;
    crate::obvious::conversion::eq_sym_metered(pctx, pool, &mut conv_spent, eq_pf).ok()
}

fn build_eq_trans(
    pctx: &ProofContext<GlobalId>,
    p1: BuiltProof<GlobalId>,
    p2: BuiltProof<GlobalId>,
    pool: &mut ConversionPool,
) -> Option<BuiltProof<GlobalId>> {
    let mut conv_spent = 0u64;
    crate::obvious::conversion::eq_trans_metered(pctx, pool, &mut conv_spent, p1, p2).ok()
}

/// Replay `recipe` in `pctx` iteratively (explicit heap frame stack so 1,024-deep
/// nested `∀`/`→` telescopes never overflow 512 KiB Windows stacks, `R14-G3-F13`).
#[allow(clippy::too_many_arguments)]
pub fn replay_scoped_recipe(
    gt: &GlobalTyping<GlobalId>,
    root_pctx: &ProofContext<GlobalId>,
    fixed_imports: &[FrozenCheckedCore<GlobalId>],
    auto_imports: &mut Option<&mut Vec<FrozenCheckedCore<GlobalId>>>,
    root_recipe: &ScopedRecipe,
    pool: &mut ConversionPool,
    nodes_remaining: &mut usize,
    root_scope_depth: usize,
    max_depth: usize,
) -> Option<BuiltProof<GlobalId>> {
    replay_scoped_recipe_inner(
        gt,
        root_pctx,
        fixed_imports,
        auto_imports,
        root_recipe,
        pool,
        nodes_remaining,
        root_scope_depth,
        max_depth,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn replay_scoped_recipe_inner(
    gt: &GlobalTyping<GlobalId>,
    root_pctx: &ProofContext<GlobalId>,
    fixed_imports: &[FrozenCheckedCore<GlobalId>],
    auto_imports: &mut Option<&mut (impl crate::obvious::AutoImports + ?Sized)>,
    root_recipe: &ScopedRecipe,
    pool: &mut ConversionPool,
    nodes_remaining: &mut usize,
    root_scope_depth: usize,
    max_depth: usize,
) -> Option<BuiltProof<GlobalId>> {
    enum PendingWrap {
        Forall(CoreType),
        Imp(ScopedCheckedCore<GlobalId>),
    }
    struct ScopeFrame<'a> {
        pctx: ProofContext<GlobalId>,
        recipe: &'a ScopedRecipe,
        built: Vec<Option<BuiltProof<GlobalId>>>,
        next_idx: usize,
        scope_depth: usize,
        waiting: Option<(usize, PendingWrap)>,
    }
    if root_scope_depth > max_depth {
        return None;
    }
    let mut stack = vec![ScopeFrame {
        pctx: root_pctx.clone(),
        recipe: root_recipe,
        built: vec![None; root_recipe.nodes.len()],
        next_idx: 0,
        scope_depth: root_scope_depth,
        waiting: None,
    }];
    let mut completed_child: Option<BuiltProof<GlobalId>> = None;
    while let Some(frame) = stack.last_mut() {
        if let Some((slot, wrap)) = frame.waiting.take() {
            let child_pf = completed_child.take()?;
            let wrapped = match wrap {
                PendingWrap::Forall(ty) => {
                    forall_introduction_proof(&frame.pctx, ty, child_pf).ok()?
                }
                PendingWrap::Imp(prem_sc) => {
                    implication_introduction_proof(prem_sc, child_pf).ok()?
                }
            };
            frame.built[slot] = Some(wrapped);
        }
        let mut pushed_child = None;
        while frame.next_idx < frame.recipe.nodes.len() {
            let idx = frame.next_idx;
            frame.next_idx += 1;
            if *nodes_remaining == 0 {
                return None;
            }
            *nodes_remaining -= 1;
            let pctx = &frame.pctx;
            let recipe = frame.recipe;
            let built = &mut frame.built;
            let proof = match &recipe.nodes[idx] {
                FormationRecipeNode::Hypothesis(h_ix) => {
                    hypothesis_proof(pctx, HypothesisIx(*h_ix)).ok()?
                }
                FormationRecipeNode::Import(imp_idx) => {
                    let fact = &recipe.imports[*imp_idx];
                    let ix = resolve_import(fixed_imports, auto_imports, fact)?;
                    imported_proof(pctx, ix, fact)
                }
                FormationRecipeNode::TruthIntro => truth_introduction_proof(pctx).ok()?,
                FormationRecipeNode::ConjLeft(a) => {
                    let pa = built[a.0 as usize].as_ref()?.clone();
                    conjunction_left_proof(pa).ok()?
                }
                FormationRecipeNode::ConjRight(a) => {
                    let pa = built[a.0 as usize].as_ref()?.clone();
                    conjunction_right_proof(pa).ok()?
                }
                FormationRecipeNode::ConjIntro(a, b) => {
                    let pa = built[a.0 as usize].as_ref()?.clone();
                    let pb = built[b.0 as usize].as_ref()?.clone();
                    conjunction_introduction_proof(pa, pb).ok()?
                }
                FormationRecipeNode::DisjLeft(a, rhs) => {
                    let pa = built[a.0 as usize].as_ref()?.clone();
                    let r_sc = pctx.scoped_term(rhs).ok()?;
                    disjunction_left_proof(pctx, pa, r_sc).ok()?
                }
                FormationRecipeNode::DisjRight(lhs, b) => {
                    let l_sc = pctx.scoped_term(lhs).ok()?;
                    let pb = built[b.0 as usize].as_ref()?.clone();
                    disjunction_right_proof(pctx, l_sc, pb).ok()?
                }
                FormationRecipeNode::EqRefl(t) => {
                    let t_sc = pctx.scoped_term(t).ok()?;
                    equality_reflexivity_proof(t_sc).ok()?
                }
                FormationRecipeNode::EqSym(a) => {
                    let pa = built[a.0 as usize].as_ref()?.clone();
                    build_eq_sym(pctx, pa, pool)?
                }
                FormationRecipeNode::EqTrans(a, b) => {
                    let pa = built[a.0 as usize].as_ref()?.clone();
                    let pb = built[b.0 as usize].as_ref()?.clone();
                    build_eq_trans(pctx, pa, pb, pool)?
                }
                FormationRecipeNode::EqCongrApp(f, a) => {
                    let pf = built[f.0 as usize].as_ref()?.clone();
                    let pa = built[a.0 as usize].as_ref()?.clone();
                    equality_congruence_application_proof(pf, pa).ok()?
                }
                FormationRecipeNode::EqMp(eq_r, p_r) => {
                    let peq = built[eq_r.0 as usize].as_ref()?.clone();
                    let pp = built[p_r.0 as usize].as_ref()?.clone();
                    equality_modus_ponens_proof(peq, pp).ok()?
                }
                FormationRecipeNode::NotCongr(eq_r, not_r) => {
                    let peq = built[eq_r.0 as usize].as_ref()?.clone();
                    let pnot = built[not_r.0 as usize].as_ref()?.clone();
                    let (_, a_sc, b_sc) = split_scoped_equality(peq.statement())?;
                    let not_lam = pctx
                        .scoped_term(&CanonicalTerm::lam(
                            CoreType::Prop,
                            CanonicalTerm::not(CanonicalTerm::Bound(0)),
                        ))
                        .ok()?;
                    let refl_lam = equality_reflexivity_proof(not_lam).ok()?;
                    let app_eq = equality_congruence_application_proof(refl_lam, peq).ok()?;
                    let target_eq = pctx
                        .scoped_term(&CanonicalTerm::eq_term(
                            CoreType::Prop,
                            CanonicalTerm::not(a_sc.term().clone()),
                            CanonicalTerm::not(b_sc.term().clone()),
                        ))
                        .ok()?;
                    let conv_eq = convert_within_pool(gt, pctx, app_eq, &target_eq, pool)?;
                    equality_modus_ponens_proof(conv_eq, pnot).ok()?
                }
                FormationRecipeNode::ForallElim(r, arg) => {
                    let pr = built[r.0 as usize].as_ref()?.clone();
                    let arg_sc = pctx.scoped_term(arg).ok()?;
                    forall_elimination_proof(pr, arg_sc).ok()?
                }
                FormationRecipeNode::ImpElim(f, a) => {
                    let pf = built[f.0 as usize].as_ref()?.clone();
                    let pa = built[a.0 as usize].as_ref()?.clone();
                    implication_elimination_proof(pf, pa).ok()?
                }
                FormationRecipeNode::ExistsIntro {
                    ex_goal,
                    witness,
                    body,
                } => {
                    let ex_sc = pctx.scoped_term(ex_goal).ok()?;
                    let (_, body_sc) = open_scoped_exists(&ex_sc)?;
                    let w_sc = pctx.scoped_term(witness).ok()?;
                    let pb = built[body.0 as usize].as_ref()?.clone();
                    existential_introduction_proof(pctx, w_sc, body_sc, pb).ok()?
                }
                FormationRecipeNode::IffIntro(lr, rl) => {
                    let plr = built[lr.0 as usize].as_ref()?.clone();
                    let prl = built[rl.0 as usize].as_ref()?.clone();
                    let (l_sc, r_sc) = open_scoped_implication(plr.statement())?;
                    let pext =
                        foundation_proof(pctx, FoundationAxiomTag::PropositionalExtensionality);
                    let p1 = forall_elimination_proof(pext, l_sc).ok()?;
                    let p2 = forall_elimination_proof(p1, r_sc).ok()?;
                    let p3 = implication_elimination_proof(p2, plr).ok()?;
                    implication_elimination_proof(p3, prl).ok()?
                }
                FormationRecipeNode::Convert { inner, target } => {
                    let pi = built[inner.0 as usize].as_ref()?.clone();
                    let t_sc = pctx.scoped_term(target).ok()?;
                    convert_within_pool(gt, pctx, pi, &t_sc, pool)?
                }
                FormationRecipeNode::ScopedForallIntro { binder_ty, child } => {
                    let next_depth = frame.scope_depth + 1;
                    if next_depth > max_depth {
                        return None;
                    }
                    let child_ctx = pctx.extend_binder(binder_ty.clone());
                    let child_recipe = &recipe.children[*child];
                    frame.waiting = Some((idx, PendingWrap::Forall(binder_ty.clone())));
                    pushed_child = Some(ScopeFrame {
                        pctx: child_ctx,
                        recipe: child_recipe,
                        built: vec![None; child_recipe.nodes.len()],
                        next_idx: 0,
                        scope_depth: next_depth,
                        waiting: None,
                    });
                    break;
                }
                FormationRecipeNode::ScopedImpIntro { premise, child } => {
                    let next_depth = frame.scope_depth + 1;
                    if next_depth > max_depth {
                        return None;
                    }
                    let prem_sc = pctx.scoped_term(premise).ok()?;
                    let child_ctx = pctx.extend_hypothesis(prem_sc.clone());
                    let child_recipe = &recipe.children[*child];
                    frame.waiting = Some((idx, PendingWrap::Imp(prem_sc)));
                    pushed_child = Some(ScopeFrame {
                        pctx: child_ctx,
                        recipe: child_recipe,
                        built: vec![None; child_recipe.nodes.len()],
                        next_idx: 0,
                        scope_depth: next_depth,
                        waiting: None,
                    });
                    break;
                }
            };
            built[idx] = Some(proof);
        }
        if let Some(child_frame) = pushed_child {
            stack.push(child_frame);
            continue;
        }
        let mut done = stack.pop()?;
        let root_pf = done.built.get_mut(done.recipe.root.0 as usize)?.take()?;
        if stack.is_empty() {
            return Some(root_pf);
        }
        completed_child = Some(root_pf);
    }
    None
}
