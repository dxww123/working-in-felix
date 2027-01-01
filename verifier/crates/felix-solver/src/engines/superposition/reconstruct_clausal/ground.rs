//! Ground clause literals and lift a child substitution to its renamed parents.

use crate::engines::superposition::cnf::CnfStep;
use crate::engines::superposition::term::{FoAtom, FoLit, FoSubst, FoTerm, SymTable, VarId};
use std::collections::BTreeSet;

/// Ground any remaining variables in an already-substituted term to their sort's closed default inhabitant.
/// Rigid binders opened inside `AvatarSplit` (`v.is_rigid_binder()`) are already closed constants in `leaf_ctx`.
fn ground_term_only<G: Clone + Ord>(term: &FoTerm, table: &SymTable<G>) -> FoTerm {
    match term {
        FoTerm::Var(v) if v.is_rigid_binder() => FoTerm::Var(*v),
        FoTerm::Var(v) => FoTerm::constant(table.default_sym(v.sort())),
        FoTerm::App(f, args) => FoTerm::App(
            *f,
            args.iter().map(|a| ground_term_only(a, table)).collect(),
        ),
    }
}

/// Apply `subst` simultaneously and ground every remaining variable to its sort's default inhabitant.
pub(super) fn ground_term<G: Clone + Ord>(
    term: &FoTerm,
    subst: &FoSubst,
    table: &SymTable<G>,
) -> FoTerm {
    ground_term_only(&subst.apply_term(term), table)
}

pub(super) fn ground_lit<G: Clone + Ord>(
    lit: &FoLit,
    subst: &FoSubst,
    table: &SymTable<G>,
) -> FoLit {
    let applied = subst.apply_lit(lit);
    match applied.atom {
        FoAtom::Pred(p, args) => FoLit {
            positive: applied.positive,
            atom: FoAtom::Pred(p, args.iter().map(|a| ground_term_only(a, table)).collect()),
        },
        FoAtom::Eq(l, r) => FoLit {
            positive: applied.positive,
            atom: FoAtom::Eq(ground_term_only(&l, table), ground_term_only(&r, table)),
        },
    }
}

/// Build the grounding substitution for a parent clause whose variables were optionally
/// renamed by `offset`, unified/matched by `step_subst`, and grounded by `child_ground`.
pub(super) fn lift_ground_subst<G: Clone + Ord>(
    parent_lits: &[FoLit],
    extra_step: Option<&CnfStep>,
    offset: u32,
    step_subst: &FoSubst,
    child_ground: &FoSubst,
    table: &SymTable<G>,
) -> FoSubst {
    let mut vars = BTreeSet::new();
    for l in parent_lits {
        l.collect_vars(&mut vars);
    }
    if let Some(step) = extra_step {
        collect_cnf_step_vars(step, &mut vars);
    }
    let mut out = FoSubst::new();
    for v in vars {
        let renamed = FoTerm::Var(v.rename(offset));
        let after_step = step_subst.apply_term(&renamed);
        let grounded = ground_term(&after_step, child_ground, table);
        out.bind(v, grounded);
    }
    out
}

fn collect_cnf_step_vars(step: &CnfStep, out: &mut BTreeSet<VarId>) {
    match step {
        CnfStep::Leaf => {}
        CnfStep::Not(s)
        | CnfStep::BetaEtaConvert { inner: s, .. }
        | CnfStep::AndRefuteLeft(s)
        | CnfStep::AndRefuteRight(s)
        | CnfStep::OrProveLeft(s)
        | CnfStep::OrProveRight(s)
        | CnfStep::ImpProveByRefuteAnt(s)
        | CnfStep::ImpProveByProveConcl(s) => collect_cnf_step_vars(s, out),
        CnfStep::AndProve(a, b)
        | CnfStep::OrRefute(a, b)
        | CnfStep::ImpRefute(a, b)
        | CnfStep::IffRefuteFwd(a, b)
        | CnfStep::IffRefuteBwd(a, b)
        | CnfStep::IffProve { fwd: a, bwd: b } => {
            collect_cnf_step_vars(a, out);
            collect_cnf_step_vars(b, out);
        }
        CnfStep::ForallRefute { var, inner } | CnfStep::ExistsProve { var, inner } => {
            out.insert(*var);
            collect_cnf_step_vars(inner, out);
        }
        CnfStep::ForallRefuteTerm { term, inner } => {
            term.collect_vars(out);
            collect_cnf_step_vars(inner, out);
        }
        CnfStep::LambdaDefUnpack { vars, inner, .. } => {
            for &v in vars {
                out.insert(v);
            }
            collect_cnf_step_vars(inner, out);
        }
        CnfStep::ExistsRefuteSkolem { args, inner, .. }
        | CnfStep::ForallProveSkolem { args, inner, .. } => {
            for a in args {
                a.collect_vars(out);
            }
            collect_cnf_step_vars(inner, out);
        }
        CnfStep::GeneralSplitComp { mdv_vars } => {
            for v in mdv_vars {
                out.insert(*v);
            }
        }
        CnfStep::GeneralSplitRem {
            mdv_vars,
            parent_step,
            ..
        } => {
            let mut pv = BTreeSet::new();
            collect_cnf_step_vars(parent_step, &mut pv);
            for v in pv {
                if !mdv_vars.contains(&v) {
                    out.insert(v);
                }
            }
        }
    }
}

pub(super) fn atom_arg(atom: &FoAtom, arg_index: usize) -> Option<&FoTerm> {
    match atom {
        FoAtom::Pred(_, args) => args.get(arg_index),
        FoAtom::Eq(l, r) => match arg_index {
            0 => Some(l),
            1 => Some(r),
            _ => None,
        },
    }
}
