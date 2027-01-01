//! Semantic AVATAR fallback. Close each component over its local variables,
//! then reconstruct both branches in the original proof context.

use std::collections::BTreeMap;
use std::sync::Arc;

use felix_core::CanonicalTerm;
use felix_kernel::ProofContext;

use super::cnf::clausify_problem;
use super::ordering::{LitSelection, OrderingKind};
use super::progress::{Progress, SearchResult};
use super::reconstruct_clausal::reconstruct_refutation_in_ctx;
use super::search::{
    prune_pure_literal_clauses, saturate_pass, SaturationOutcome, SplitComponent, StrategySpec,
};
use super::term::{CanonEnv, FoAtom, FoLit, FoTerm, SymTable, VarId};
use crate::engines::{percent, BudgetTracker};
use crate::reconstruct::ProofReconstructor;
use crate::{IncompleteReason, SolverPremise};

const MAX_AVATAR_SPLIT_DEPTH: usize = 5;

fn encode_term_under_binders<G: Clone + Ord>(
    term: &FoTerm,
    vars: &[VarId],
    env: &CanonEnv<'_, G>,
) -> CanonicalTerm<G> {
    let r = vars.len();
    match term {
        FoTerm::Var(v) => {
            let pos = vars.iter().position(|x| x == v).unwrap_or(0);
            CanonicalTerm::Bound(r - 1 - pos)
        }
        FoTerm::App(_, _) if vars.is_empty() => env.to_canonical_term(term),
        FoTerm::App(sym, args) => {
            let c_args: Vec<CanonicalTerm<G>> = args
                .iter()
                .map(|a| encode_term_under_binders(a, vars, env))
                .collect();
            env.apply_sym_to_canonical(*sym, &c_args)
        }
    }
}

fn encode_atom_under_binders<G: Clone + Ord>(
    atom: &FoAtom,
    vars: &[VarId],
    env: &CanonEnv<'_, G>,
) -> CanonicalTerm<G> {
    if vars.is_empty() {
        return env.to_canonical_atom(atom);
    }
    match atom {
        FoAtom::Pred(sym, args) => {
            let c_args: Vec<CanonicalTerm<G>> = args
                .iter()
                .map(|a| encode_term_under_binders(a, vars, env))
                .collect();
            env.apply_sym_to_canonical(*sym, &c_args)
        }
        FoAtom::Eq(l, r) => CanonicalTerm::Eq(
            env.term_core_type(l),
            Arc::new(encode_term_under_binders(l, vars, env)),
            Arc::new(encode_term_under_binders(r, vars, env)),
        ),
    }
}

pub(super) fn collect_canonical_split_cands<G: Clone + Ord>(
    cands: &[SplitComponent],
    table: &SymTable<G>,
    ref_ctx: &ProofContext<G>,
    out: &mut Vec<CanonicalTerm<G>>,
) {
    if out.len() >= 4 || cands.is_empty() {
        return;
    }
    let empty_sk = BTreeMap::new();
    for comp in cands {
        if out.len() >= 4 {
            break;
        }
        let ct = if comp.lits.len() == 1 && comp.vars.is_empty() {
            let env = CanonEnv::new(table, &empty_sk, 0);
            env.to_canonical_atom(&comp.lits[0].atom)
        } else {
            let r = comp.vars.len();
            let env = CanonEnv::new(table, &empty_sk, r);
            let mut body: Option<CanonicalTerm<G>> = None;
            for lit in comp.lits.iter().rev() {
                let atom_ct = encode_atom_under_binders(&lit.atom, &comp.vars, &env);
                let lit_ct = if lit.positive {
                    atom_ct
                } else {
                    CanonicalTerm::Not(Arc::new(atom_ct))
                };
                body = Some(match body {
                    None => lit_ct,
                    Some(rest) => CanonicalTerm::Or(Arc::new(lit_ct), Arc::new(rest)),
                });
            }
            let Some(mut closed) = body else {
                continue;
            };
            for v in comp.vars.iter().rev() {
                closed = CanonicalTerm::Forall(table.sort_type(v.sort()).clone(), Arc::new(closed));
            }
            closed
        };
        let already_hyp = ref_ctx.hypotheses().iter().any(|h| {
            *h.term() == ct
                || matches!(h.term(), CanonicalTerm::Not(inner) if inner.as_ref() == &ct)
        });
        if !already_hyp && !out.contains(&ct) && ref_ctx.scoped_term(&ct).is_ok() {
            out.push(ct);
        }
    }
}

fn collect_outermost_skolems<G: Clone + Ord>(
    term: &FoTerm,
    table: &SymTable<G>,
    out: &mut Vec<FoTerm>,
) {
    if let FoTerm::App(sym, args) = term {
        if table.is_skolem(*sym) {
            if !out.contains(term) {
                out.push(term.clone());
            }
        } else {
            for a in args {
                collect_outermost_skolems(a, table, out);
            }
        }
    }
}

fn collect_atom_outermost_skolems<G: Clone + Ord>(
    atom: &FoAtom,
    table: &SymTable<G>,
    out: &mut Vec<FoTerm>,
) {
    match atom {
        FoAtom::Pred(_, args) => {
            for a in args {
                collect_outermost_skolems(a, table, out);
            }
        }
        FoAtom::Eq(l, r) => {
            collect_outermost_skolems(l, table, out);
            collect_outermost_skolems(r, table, out);
        }
    }
}

fn lit_to_canonical_hyp<G: Clone + Ord>(lit: &FoLit, env: &CanonEnv<'_, G>) -> CanonicalTerm<G> {
    let a = env.to_canonical_atom(&lit.atom);
    if lit.positive {
        a
    } else {
        CanonicalTerm::Not(Arc::new(a))
    }
}

/// Convert harvested ground negative goal clusters (`¬Φ` paired with up to 3 active ground unit
/// hypotheses `H_1..H_k`) from saturation into:
/// - positive Skolem-free `Prop` terms `H_1 ⇒ ... ⇒ H_k ⇒ Φ` and plain fallback `Φ` in `ref_ctx`, OR
/// - closed Skolem-free induction predicates `λx:Set. ∀ȳ:Set. H_1 ⇒ ... ⇒ H_k ⇒ Φ(x, ȳ)`
///   alongside plain `λx:Set. ∀ȳ:Set. Φ(x, ȳ)` (abstracting `1..=3` outermost `CoreType::Set`
///   Skolem witnesses, zero Skolem escape!) for post-demodulation structural induction injection.
pub(super) fn collect_canonical_demod_goals<G: Clone + Ord>(
    clusters: &[super::search::DemodGoalCluster],
    table: &SymTable<G>,
    ref_ctx: &ProofContext<G>,
    out: &mut Vec<CanonicalTerm<G>>,
) {
    if out.len() >= 40 || clusters.is_empty() {
        return;
    }
    let empty_sk = BTreeMap::new();
    let env0 = CanonEnv::new(table, &empty_sk, 0);
    let set_to_prop = felix_core::CoreType::Arrow(
        Arc::new(felix_core::CoreType::Set),
        Arc::new(felix_core::CoreType::Prop),
    );
    let mut sk_terms = Vec::new();
    let mut hyp_sk = Vec::new();
    for cluster in clusters {
        if out.len() >= 40 {
            break;
        }
        let lit = &cluster.goal;
        if lit.positive || !lit.atom.is_ground() {
            continue;
        }
        sk_terms.clear();
        collect_atom_outermost_skolems(&lit.atom, table, &mut sk_terms);
        if sk_terms.is_empty() {
            let ct = env0.to_canonical_atom(&lit.atom);
            if !cluster.hyps.is_empty() && out.len() < 40 {
                let mut imp = ct.clone();
                let mut added_any = false;
                for h in cluster.hyps.iter().rev() {
                    if !h.atom.is_ground() {
                        continue;
                    }
                    hyp_sk.clear();
                    collect_atom_outermost_skolems(&h.atom, table, &mut hyp_sk);
                    if !hyp_sk.is_empty() {
                        continue;
                    }
                    imp = CanonicalTerm::Imp(Arc::new(lit_to_canonical_hyp(h, &env0)), Arc::new(imp));
                    added_any = true;
                }
                if added_any && !out.contains(&imp) && ref_ctx.scoped_term(&imp).is_ok() {
                    out.push(imp);
                }
            }
            if out.len() < 40 && !out.contains(&ct) && ref_ctx.scoped_term(&ct).is_ok() {
                out.push(ct);
            }
        } else if sk_terms.len() <= 3
            && sk_terms
                .iter()
                .all(|t| *table.term_type(t) == felix_core::CoreType::Set)
        {
            let k = sk_terms.len();
            let valid_hyps: Vec<&FoLit> = cluster
                .hyps
                .iter()
                .filter(|h| {
                    if !h.atom.is_ground() {
                        return false;
                    }
                    hyp_sk.clear();
                    collect_atom_outermost_skolems(&h.atom, table, &mut hyp_sk);
                    hyp_sk.iter().all(|sk| sk_terms.contains(sk))
                })
                .collect();
            // Synthesize closed `λx:Set. ∀ȳ:Set. (H_1 ⇒ ... ⇒ H_m ⇒ Φ)[sk_pick := x, others := ȳ]`
            // alongside plain `λx:Set. ∀ȳ:Set. Φ[...]` per candidate Skolem witness.
            for pick_idx in 0..k {
                if out.len() >= 40 {
                    break;
                }
                let mut sk_map = BTreeMap::new();
                sk_map.insert(sk_terms[pick_idx].clone(), 0usize);
                let mut next_lvl = 1usize;
                for (j, sk) in sk_terms.iter().enumerate() {
                    if j != pick_idx {
                        sk_map.insert(sk.clone(), next_lvl);
                        next_lvl += 1;
                    }
                }
                let env_k = CanonEnv::new(table, &sk_map, k);
                let plain_atom = env_k.to_canonical_atom(&lit.atom);
                if !valid_hyps.is_empty() && out.len() < 40 {
                    let mut body_str = plain_atom.clone();
                    for h in valid_hyps.iter().rev() {
                        body_str = CanonicalTerm::Imp(
                            Arc::new(lit_to_canonical_hyp(h, &env_k)),
                            Arc::new(body_str),
                        );
                    }
                    for _ in 1..k {
                        body_str =
                            CanonicalTerm::Forall(felix_core::CoreType::Set, Arc::new(body_str));
                    }
                    let lam_str = CanonicalTerm::Lam(felix_core::CoreType::Set, Arc::new(body_str));
                    if !out.contains(&lam_str)
                        && ref_ctx
                            .scoped_term(&lam_str)
                            .is_ok_and(|sc| *sc.core_type() == set_to_prop)
                    {
                        out.push(lam_str);
                    }
                }
                if out.len() < 40 {
                    let mut body = plain_atom;
                    for _ in 1..k {
                        body = CanonicalTerm::Forall(felix_core::CoreType::Set, Arc::new(body));
                    }
                    let lam = CanonicalTerm::Lam(felix_core::CoreType::Set, Arc::new(body));
                    if !out.contains(&lam)
                        && ref_ctx
                            .scoped_term(&lam)
                            .is_ok_and(|sc| *sc.core_type() == set_to_prop)
                    {
                        out.push(lam);
                    }
                }
            }
        }
    }
}

/// Semantic ground split. Both branches and the cut must close before
/// publishing their proof state. Work spent on either branch is retained.
pub(super) fn try_avatar_ground_split<G: Clone + Ord>(
    ref_ctx: &ProofContext<G>,
    premises: &[SolverPremise<'_, G>],
    split_atom: &CanonicalTerm<G>,
    depth: usize,
    budget: &mut BudgetTracker,
    reconstructor: &mut ProofReconstructor<'_, G>,
    progress: &mut Progress,
) -> SearchResult<G> {
    if depth >= MAX_AVATAR_SPLIT_DEPTH || budget.remaining_work() < 256 {
        return Ok(None);
    }
    let Ok(a_sc) = ref_ctx.scoped_term(split_atom) else {
        return Ok(None);
    };

    let mut trial = reconstructor.clone();
    let ctx_pos = ref_ctx.extend_hypothesis(a_sc.clone());
    let b1_cap = percent(budget.remaining_work(), 48).max(128);
    let Some(pos) = refute_subbranch(
        &ctx_pos,
        premises,
        depth + 1,
        budget,
        b1_cap,
        &mut trial,
        progress,
    )?
    else {
        return Ok(None);
    };
    let not_a = match trial.prove_not_intro_in(ref_ctx, a_sc, pos) {
        Ok(proof) => proof,
        Err(error) => return progress.failed(error.reason()),
    };

    let not_a_sc = not_a.statement().clone();
    let ctx_neg = ref_ctx.extend_hypothesis(not_a_sc.clone());
    let b2_cap = budget.remaining_work();
    let Some(neg) = refute_subbranch(
        &ctx_neg,
        premises,
        depth + 1,
        budget,
        b2_cap,
        &mut trial,
        progress,
    )?
    else {
        return Ok(None);
    };

    let combined = trial
        .prove_imp_intro(not_a_sc, neg)
        .and_then(|imp| trial.prove_imp_elim(imp, not_a));
    match combined {
        Ok(proof) => {
            *reconstructor = trial;
            Ok(Some(proof))
        }
        Err(error) => progress.failed(error.reason()),
    }
}

fn refute_subbranch<G: Clone + Ord>(
    ref_ctx: &ProofContext<G>,
    premises: &[SolverPremise<'_, G>],
    depth: usize,
    budget: &mut BudgetTracker,
    cap: usize,
    rec: &mut ProofReconstructor<'_, G>,
    progress: &mut Progress,
) -> SearchResult<G> {
    let mut child = budget.with_work_cap(cap);
    let allowance = child.remaining_work();
    if allowance < 64 {
        return Ok(None);
    }
    let result = refute_scoped(ref_ctx, premises, depth, &mut child, rec, progress);
    budget.settle(allowance, &child);
    result
}

fn refute_scoped<G: Clone + Ord>(
    ref_ctx: &ProofContext<G>,
    premises: &[SolverPremise<'_, G>],
    depth: usize,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    progress: &mut Progress,
) -> SearchResult<G> {
    let mut table = SymTable::new();
    let before = budget.remaining_work();
    let prepared = clausify_problem(ref_ctx, premises, &mut table, budget);
    progress.charge(before - budget.remaining_work(), 0);
    let (inputs, all_clausified) = match prepared {
        Ok(prepared) if !prepared.0.is_empty() => prepared,
        Err(IncompleteReason::Rejected(why)) => return Err(why),
        _ => return Ok(None),
    };
    let base_surviving = prune_pure_literal_clauses(&inputs, table.len(), |s| {
        matches!(
            table.kind(s),
            super::term::SymKind::HoApp | super::term::SymKind::PropTrue
        )
    });
    let large_clauses = base_surviving.len() >= 64;

    let fast_strats = [
        StrategySpec::tier1(
            OrderingKind::Kbo,
            LitSelection::Lookahead,
            true,
            true,
            true,
            if large_clauses { 3 } else { 4 },
            if large_clauses { 15 } else { 20 },
            false,
            false,
        ),
        StrategySpec::tier1(
            OrderingKind::Kbo,
            LitSelection::Maximal,
            true,
            true,
            true,
            if large_clauses { 4 } else { 0 },
            20,
            false,
            false,
        ),
    ];

    let sub_meta = table.snapshot_meta();
    let mut next_cands: Vec<CanonicalTerm<G>> = Vec::new();

    for (i, strat) in fast_strats.into_iter().enumerate() {
        let rem = budget.remaining_work();
        if rem < 32 {
            break;
        }
        let pass_cap = if i == 0 {
            if depth < MAX_AVATAR_SPLIT_DEPTH {
                percent(rem, 45).max(32)
            } else {
                percent(rem, 60).max(32)
            }
        } else if depth < MAX_AVATAR_SPLIT_DEPTH {
            percent(rem, 40).max(32)
        } else {
            rem
        };
        let outcome = saturate_pass(
            &inputs,
            &base_surviving,
            &[],
            strat,
            &sub_meta,
            budget,
            pass_cap,
        );
        // A branch being saturated is not evidence of global saturation.
        progress.record(&outcome);
        match outcome {
            SaturationOutcome::Refuted {
                arena,
                empty_clause,
                ..
            } => {
                let proof = progress.rebuild(ref_ctx, rec, budget, |trial, budget| {
                    reconstruct_refutation_in_ctx(
                        empty_clause,
                        &arena,
                        ref_ctx,
                        &table,
                        trial,
                        budget,
                    )
                })?;
                if proof.is_some() {
                    return Ok(proof);
                }
            }
            SaturationOutcome::BudgetExhausted {
                split_candidates, ..
            }
            | SaturationOutcome::ClauseLimit {
                split_candidates, ..
            } => {
                collect_canonical_split_cands(&split_candidates, &table, ref_ctx, &mut next_cands);
            }
            SaturationOutcome::Saturated { complete: true, .. } if all_clausified => {
                return Ok(None);
            }
            SaturationOutcome::Saturated { .. } => {}
        }
    }

    if let Some(next) = next_cands.first() {
        return try_avatar_ground_split(ref_ctx, premises, next, depth, budget, rec, progress);
    }
    Ok(None)
}
