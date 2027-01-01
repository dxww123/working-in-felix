//! Native higher-order pre-unification, general β/η reduction, and λ-superposition
//! (0-TCB kernel-reconstructible via `DynamicSym::LamProto`, `HoBetaSubst`, `EtaReduce`,
//! and `LambdaSup`).
//!
//! Inspired by Zipperposition (`Unif.ml`, `Lambda.ml`, `Sup.ml`) and Vampire-HO
//! (`HigherOrder.cpp`, `FluidSup`):
//! - `beta_reduce_term` / `beta_reduce_clause`: general β-reduction for static (`HoMeta.lam_bodies`)
//!   and pass-local dynamic (`ClauseArena.dynamic_lam_bodies`) λ-abstractions.
//! - `eta_reduce_clause`: contract `λz_0..z_{k-1}. inner @ z_0 @ ... @ z_{k-1}` (`z_i ∉ fv(inner)`)
//!   to `inner` (handling both `HoApp` and `curry_parent` uncurried heads).
//! - `ho_pre_unify`: fail-closed bounded higher-order pre-unification combining:
//!   1. Curried right-pairing (`pair_lists_right`) via `ho.curry_parent`,
//!   2. Deterministic Miller pattern unification (`F @ X_1..X_k =?= t`, `1 <= k <= 3`),
//!   3. Bounded JP Projection + Constant/Direct/Rigid-Head Imitation (`1 <= k <= 2`),
//!   4. Bounded Flex-Flex Identification.
//! - `collect_lambda_sup_plans`: rewrite `Bound`-free subterms inside λ-abstraction bodies
//!   using active oriented unit equalities (`StepOrigin::LambdaSup`).

use super::calculus::{
    ClauseArena, HoBetaSubstData, HoLitAction, StepOrigin, UnitEqRule,
};
use super::term::{
    term_sort, BoolOpShape, ClauseId, FoAtom, FoLit, FoSubst, FoTerm, FoolSyms, HoLamBody, HoMeta,
    LamProtoSpec, SymId, VarId, VAR_ID_MASK,
};
use super::unify::{match_term, unify_into};

/// Explicit fail-closed budget for one `ho_pre_unify` invocation.
#[derive(Clone, Copy, Debug)]
pub(super) struct HoUnifBudget {
    pub steps_left: usize,
    pub max_solutions: usize,
    pub max_depth: u8,
}

impl Default for HoUnifBudget {
    fn default() -> Self {
        Self {
            steps_left: 64,
            max_solutions: 4,
            max_depth: 2,
        }
    }
}

/// Pass-local allocator trait allowing `ho_pre_unify` to register new `LamProtoSpec`
/// symbols synchronously so `sym_sorts` and `dynamic_lam_bodies` stay 100% up-to-date
/// during recursive pre-unification and β-reduction!
pub(super) trait LamRegistry {
    fn sym_sorts(&self) -> &[u16];
    fn lookup_dynamic_lam(&self, sym: SymId) -> Option<&LamProtoSpec>;
    fn alloc_lam(&mut self, spec: LamProtoSpec) -> Option<SymId>;
}

/// Read-only `ClauseArena` registry wrapper for `beta_reduce_*` / `eta_reduce_clause`.
impl LamRegistry for (&ClauseArena, &[u16]) {
    #[inline]
    fn sym_sorts(&self) -> &[u16] {
        self.1
    }
    #[inline]
    fn lookup_dynamic_lam(&self, sym: SymId) -> Option<&LamProtoSpec> {
        self.0.dynamic_lam_bodies.get(&sym)
    }
    fn alloc_lam(&mut self, _spec: LamProtoSpec) -> Option<SymId> {
        None
    }
}

/// Look up a λ-abstraction specification in static `HoMeta` or dynamic `ClauseArena`.
#[inline]
pub(super) fn lookup_lam_spec<'a>(
    sym: SymId,
    ho: &'a HoMeta,
    arena: &'a ClauseArena,
) -> Option<&'a LamProtoSpec> {
    ho.lam_bodies
        .get(&sym)
        .or_else(|| arena.dynamic_lam_bodies.get(&sym))
}

#[inline]
fn lookup_lam_spec_reg<'a, R: LamRegistry + ?Sized>(
    sym: SymId,
    ho: &'a HoMeta,
    reg: &'a R,
) -> Option<&'a LamProtoSpec> {
    ho.lam_bodies
        .get(&sym)
        .or_else(|| reg.lookup_dynamic_lam(sym))
}

#[inline]
fn is_bool_const(t: &FoTerm, sym: SymId) -> bool {
    matches!(t, FoTerm::App(f, a) if *f == sym && a.is_empty())
}

/// Find a registered `BoolOpShape` symbol in `ho.bool_ops` matching `pred` for reconstructing
/// a `Prop`-sorted connective term during β-reduction.
fn find_bool_op_sym(ho: &HoMeta, pred: impl Fn(&BoolOpShape) -> bool) -> Option<SymId> {
    ho.bool_ops
        .iter()
        .find_map(|(&sym, shape)| pred(shape).then_some(sym))
}

/// Instantiate a `HoLamBody` into an `FoTerm` given parameter terms `params` (`Param(j)`)
/// and bound argument terms `bound_args` (`bound_args[i]` = `z_i`, where `Bound(k - 1 - i) = z_i`,
/// i.e. `bound_args` is ordered outermost-to-innermost!).
pub(super) fn instantiate_lam_body_to_term(
    body: &HoLamBody,
    params: &[FoTerm],
    bound_args: &[FoTerm],
    fool: Option<FoolSyms>,
    ho: &HoMeta,
) -> Option<FoTerm> {
    let k = bound_args.len();
    match body {
        HoLamBody::Bound(b) => {
            let bi = *b as usize;
            if bi >= k {
                return None;
            }
            Some(bound_args[k - 1 - bi].clone())
        }
        HoLamBody::Param(p) => params.get(*p as usize).cloned(),
        HoLamBody::Top => fool.map(|fs| FoTerm::constant(fs.top_sym)),
        HoLamBody::Bot => fool.map(|fs| FoTerm::constant(fs.bot_sym)),
        HoLamBody::App(sym, args) => {
            let mut out = Vec::with_capacity(args.len());
            for a in args {
                out.push(instantiate_lam_body_to_term(
                    a, params, bound_args, fool, ho,
                )?);
            }
            Some(FoTerm::app(*sym, out))
        }
        HoLamBody::HoApp(ho_sym, f, a) => {
            let ff = instantiate_lam_body_to_term(f, params, bound_args, fool, ho)?;
            let aa = instantiate_lam_body_to_term(a, params, bound_args, fool, ho)?;
            Some(FoTerm::app(*ho_sym, [ff, aa]))
        }
        HoLamBody::Not(a) => {
            let aa = instantiate_lam_body_to_term(a, params, bound_args, fool, ho)?;
            let sym = find_bool_op_sym(ho, |s| matches!(s, BoolOpShape::Not { arg: 0 }))?;
            Some(FoTerm::app(sym, [aa]))
        }
        HoLamBody::And(l, r) => {
            let ll = instantiate_lam_body_to_term(l, params, bound_args, fool, ho)?;
            let rr = instantiate_lam_body_to_term(r, params, bound_args, fool, ho)?;
            let sym = find_bool_op_sym(ho, |s| {
                matches!(s, BoolOpShape::And { lhs: 0, rhs: 1 })
            })?;
            Some(FoTerm::app(sym, [ll, rr]))
        }
        HoLamBody::Or(l, r) => {
            let ll = instantiate_lam_body_to_term(l, params, bound_args, fool, ho)?;
            let rr = instantiate_lam_body_to_term(r, params, bound_args, fool, ho)?;
            let sym = find_bool_op_sym(ho, |s| {
                matches!(s, BoolOpShape::Or { lhs: 0, rhs: 1 })
            })?;
            Some(FoTerm::app(sym, [ll, rr]))
        }
        HoLamBody::Imp(l, r) => {
            let ll = instantiate_lam_body_to_term(l, params, bound_args, fool, ho)?;
            let rr = instantiate_lam_body_to_term(r, params, bound_args, fool, ho)?;
            let sym = find_bool_op_sym(ho, |s| {
                matches!(s, BoolOpShape::Imp { lhs: 0, rhs: 1 })
            })?;
            Some(FoTerm::app(sym, [ll, rr]))
        }
        HoLamBody::Eq(arg_sort, l, r) => {
            let ll = instantiate_lam_body_to_term(l, params, bound_args, fool, ho)?;
            let rr = instantiate_lam_body_to_term(r, params, bound_args, fool, ho)?;
            let sym = find_bool_op_sym(ho, |s| {
                matches!(
                    s,
                    BoolOpShape::Eq {
                        arg_sort: s0,
                        lhs: 0,
                        rhs: 1
                    } if *s0 == *arg_sort
                )
            })?;
            Some(FoTerm::app(sym, [ll, rr]))
        }
    }
}

/// Unpack a chain of `HoApp` applications `head @ a_0 @ ... @ a_{m-1}` into
/// `(head, [(ho_sym_0, a_0), ..., (ho_sym_{m-1}, a_{m-1})])`.
#[inline]
fn unpack_ho_spine<'a>(
    mut term: &'a FoTerm,
    ho: &HoMeta,
    out_args: &mut Vec<(SymId, &'a FoTerm)>,
) -> &'a FoTerm {
    out_args.clear();
    while let FoTerm::App(sym, args) = term {
        if args.len() == 2 && ho.ho_app_by_sym.contains_key(sym) {
            out_args.push((*sym, &args[1]));
            term = &args[0];
        } else {
            break;
        }
    }
    out_args.reverse();
    term
}

/// Bottom-up bounded β-reduction of an `FoTerm` using `ho.lam_bodies` & `reg`.
/// When `allow_static_var_args == false` (used by `beta_reduce_clause` simplification),
/// static CNF λ-templates applied solely to bare variables (`lam @ X`) are preserved so
/// CNF `BetaBridge` axioms and `PosExt` (`lam1 @ X = lam2 @ X`) remain intact, while
/// dynamic λ-abstractions and concrete/Skolem applications (`NegExt`, `Superposition`)
/// β-reduce immediately. Returns `(reduced_term, changed)`.
pub(super) fn beta_reduce_term_with_reg<R: LamRegistry + ?Sized>(
    term: &FoTerm,
    ho: &HoMeta,
    reg: &R,
    fool: Option<FoolSyms>,
    allow_static_var_args: bool,
) -> (FoTerm, bool) {
    fn rec<R: LamRegistry + ?Sized>(
        term: &FoTerm,
        ho: &HoMeta,
        reg: &R,
        fool: Option<FoolSyms>,
        allow_static_var_args: bool,
        fuel: &mut usize,
    ) -> (FoTerm, bool) {
        if *fuel == 0 {
            return (term.clone(), false);
        }
        let FoTerm::App(sym, args) = term else {
            return (term.clone(), false);
        };
        let mut child_changed = false;
        let mut new_args: Option<Vec<FoTerm>> = None;
        for (i, a) in args.iter().enumerate() {
            let (ra, ch) = rec(a, ho, reg, fool, allow_static_var_args, fuel);
            if ch {
                let buf = new_args.get_or_insert_with(|| args.as_slice().to_vec());
                buf[i] = ra;
                child_changed = true;
            }
        }
        let cur = if let Some(na) = new_args {
            FoTerm::app(*sym, na)
        } else {
            term.clone()
        };
        if !ho.ho_app_by_sym.contains_key(sym) {
            return (cur, child_changed);
        }
        let mut spine = Vec::new();
        let head = unpack_ho_spine(&cur, ho, &mut spine);
        if let FoTerm::App(lam_sym, p_args) = head {
            if let Some(spec) = lookup_lam_spec_reg(*lam_sym, ho, reg) {
                let k = spec.dom_sorts.len();
                let is_dynamic = reg.lookup_dynamic_lam(*lam_sym).is_some();
                let eligible = allow_static_var_args
                    || is_dynamic
                    || (spine.len() >= k
                        && spine[..k].iter().any(|&(_, a)| !matches!(a, FoTerm::Var(_))));
                if eligible && k > 0 && spine.len() >= k {
                    let bound_args: Vec<FoTerm> =
                        spine[..k].iter().map(|&(_, a)| a.clone()).collect();
                    if let Some(mut reduced) = instantiate_lam_body_to_term(
                        &spec.body,
                        p_args.as_slice(),
                        &bound_args,
                        fool,
                        ho,
                    ) {
                        *fuel = fuel.saturating_sub(1);
                        for &(app_sym, rest_arg) in &spine[k..] {
                            reduced = FoTerm::app(app_sym, [reduced, rest_arg.clone()]);
                        }
                        if reduced.weight() <= 96 {
                            let (final_t, _) =
                                rec(&reduced, ho, reg, fool, allow_static_var_args, fuel);
                            return (final_t, true);
                        }
                        return (reduced, true);
                    }
                }
            }
        }
        (cur, child_changed)
    }
    let mut fuel = 16usize;
    rec(term, ho, reg, fool, allow_static_var_args, &mut fuel)
}

/// Bottom-up bounded β-reduction of an `FoTerm` using `ho.lam_bodies` & `arena.dynamic_lam_bodies`.
/// Returns `(reduced_term, changed)`.
pub(super) fn beta_reduce_term(
    term: &FoTerm,
    ho: &HoMeta,
    arena: &ClauseArena,
    fool: Option<FoolSyms>,
    allow_static_var_args: bool,
) -> (FoTerm, bool) {
    if ho.lam_bodies.is_empty() && arena.dynamic_lam_bodies.is_empty() {
        return (term.clone(), false);
    }
    let reg = (arena, &[][..]);
    beta_reduce_term_with_reg(term, ho, &reg, fool, allow_static_var_args)
}

/// Outcome of β-reducing a single literal (handling top-level predicate λ bodies like
/// `λz. Eq(s, z)`, `λz. ¬P(z)`, `λz. ⊤`, `λz. ⊥` as well as nested term β-redexes).
enum BetaLitResult {
    Unchanged(FoLit),
    Same(FoLit),
    Flip(FoLit),
    DeleteTrue,
    DeleteFalse,
    DeleteEqRefl,
    DeletePredRefl(FoTerm),
    DeletePredNotRefl(FoTerm),
    Tautology,
}

fn beta_reduce_literal(
    lit: &FoLit,
    ho: &HoMeta,
    arena: &ClauseArena,
    fool: Option<FoolSyms>,
    allow_static_var_args: bool,
) -> BetaLitResult {
    // 1. Check top-level predicate λ-application (`±PropTrue(lam @ ā)` or `±HoApp(lam @ ā, b)`).
    let pred_spine: Option<(SymId, &[FoTerm], Vec<FoTerm>)> = match &lit.atom {
        FoAtom::Pred(p, args) if fool.is_some_and(|fs| *p == fs.prop_true) && args.len() == 1 => {
            let mut sp = Vec::new();
            let head = unpack_ho_spine(&args[0], ho, &mut sp);
            if let FoTerm::App(lam_sym, p_args) = head {
                if !sp.is_empty() {
                    Some((
                        *lam_sym,
                        p_args.as_slice(),
                        sp.into_iter().map(|(_, a)| a.clone()).collect(),
                    ))
                } else {
                    None
                }
            } else {
                None
            }
        }
        FoAtom::Pred(p, args) if args.len() == 2 && ho.ho_app_by_sym.contains_key(p) => {
            let mut sp = Vec::new();
            let head = unpack_ho_spine(&args[0], ho, &mut sp);
            if let FoTerm::App(lam_sym, p_args) = head {
                let mut bound_args: Vec<FoTerm> =
                    sp.into_iter().map(|(_, a)| a.clone()).collect();
                bound_args.push(args[1].clone());
                Some((*lam_sym, p_args.as_slice(), bound_args))
            } else {
                None
            }
        }
        _ => None,
    };

    if let Some((lam_sym, p_args, raw_bound_args)) = pred_spine {
        if let Some(spec) = lookup_lam_spec(lam_sym, ho, arena) {
            let is_dynamic = arena.dynamic_lam_bodies.contains_key(&lam_sym);
            let eligible = allow_static_var_args
                || is_dynamic
                || raw_bound_args.iter().any(|a| !matches!(a, FoTerm::Var(_)));
            if eligible && spec.dom_sorts.len() == raw_bound_args.len() {
                let p_red: Vec<FoTerm> = p_args
                    .iter()
                    .map(|t| beta_reduce_term(t, ho, arena, fool, allow_static_var_args).0)
                    .collect();
                let b_red: Vec<FoTerm> = raw_bound_args
                    .iter()
                    .map(|t| beta_reduce_term(t, ho, arena, fool, allow_static_var_args).0)
                    .collect();
                match &spec.body {
                    HoLamBody::Top => {
                        return if lit.positive {
                            BetaLitResult::Tautology
                        } else {
                            BetaLitResult::DeleteTrue
                        };
                    }
                    HoLamBody::Bot => {
                        return if lit.positive {
                            BetaLitResult::DeleteFalse
                        } else {
                            BetaLitResult::Tautology
                        };
                    }
                    HoLamBody::Eq(_, l, r) => {
                        if let (Some(lt), Some(rt)) = (
                            instantiate_lam_body_to_term(l, &p_red, &b_red, fool, ho),
                            instantiate_lam_body_to_term(r, &p_red, &b_red, fool, ho),
                        ) {
                            let lt =
                                beta_reduce_term(&lt, ho, arena, fool, allow_static_var_args).0;
                            let rt =
                                beta_reduce_term(&rt, ho, arena, fool, allow_static_var_args).0;
                            if lt == rt {
                                return if lit.positive {
                                    BetaLitResult::Tautology
                                } else {
                                    BetaLitResult::DeletePredRefl(lt)
                                };
                            }
                            return BetaLitResult::Same(FoLit {
                                positive: lit.positive,
                                atom: FoAtom::Eq(lt, rt),
                            });
                        }
                    }
                    HoLamBody::Not(inner) => {
                        if let HoLamBody::Eq(_, l, r) = inner.as_ref() {
                            if let (Some(lt), Some(rt)) = (
                                instantiate_lam_body_to_term(l, &p_red, &b_red, fool, ho),
                                instantiate_lam_body_to_term(r, &p_red, &b_red, fool, ho),
                            ) {
                                let lt =
                                    beta_reduce_term(&lt, ho, arena, fool, allow_static_var_args).0;
                                let rt =
                                    beta_reduce_term(&rt, ho, arena, fool, allow_static_var_args).0;
                                if lt == rt {
                                    return if lit.positive {
                                        BetaLitResult::DeletePredNotRefl(lt)
                                    } else {
                                        BetaLitResult::Tautology
                                    };
                                }
                                return BetaLitResult::Flip(FoLit {
                                    positive: !lit.positive,
                                    atom: FoAtom::Eq(lt, rt),
                                });
                            }
                        } else if let Some(inner_t) =
                            instantiate_lam_body_to_term(inner, &p_red, &b_red, fool, ho)
                        {
                            let inner_t =
                                beta_reduce_term(&inner_t, ho, arena, fool, allow_static_var_args)
                                    .0;
                            if let Some(fs) = fool {
                                // `(λz. ¬z) @ ⊤ ≡_β ¬⊤` and `(λz. ¬z) @ ⊥ ≡_β ¬⊥` are NOT
                                // β-convertible to `⊥`/`⊤` in `felix-kernel`; emit `BetaFlip`
                                // (`¬PropTrue(⊤)` / `+PropTrue(⊥)`) and let `bool_eq_simplify`
                                // discharge them soundly via `StepOrigin::BoolEqSimp`.
                                if is_bool_const(&inner_t, fs.top_sym) && !lit.positive {
                                    return BetaLitResult::Tautology;
                                }
                                if is_bool_const(&inner_t, fs.bot_sym) && lit.positive {
                                    return BetaLitResult::Tautology;
                                }
                                return BetaLitResult::Flip(FoLit {
                                    positive: !lit.positive,
                                    atom: FoAtom::pred(fs.prop_true, [inner_t]),
                                });
                            } else if let FoTerm::App(hs, hargs) = inner_t {
                                return BetaLitResult::Flip(FoLit {
                                    positive: !lit.positive,
                                    atom: FoAtom::Pred(hs, hargs),
                                });
                            }
                        }
                    }
                    other => {
                        if let Some(t) =
                            instantiate_lam_body_to_term(other, &p_red, &b_red, fool, ho)
                        {
                            let t = beta_reduce_term(&t, ho, arena, fool, allow_static_var_args).0;
                            if let Some(fs) = fool {
                                if is_bool_const(&t, fs.top_sym) {
                                    return if lit.positive {
                                        BetaLitResult::Tautology
                                    } else {
                                        BetaLitResult::DeleteTrue
                                    };
                                }
                                if is_bool_const(&t, fs.bot_sym) {
                                    return if lit.positive {
                                        BetaLitResult::DeleteFalse
                                    } else {
                                        BetaLitResult::Tautology
                                    };
                                }
                                return BetaLitResult::Same(FoLit {
                                    positive: lit.positive,
                                    atom: FoAtom::pred(fs.prop_true, [t]),
                                });
                            } else if let FoTerm::App(hs, hargs) = t {
                                return BetaLitResult::Same(FoLit {
                                    positive: lit.positive,
                                    atom: FoAtom::Pred(hs, hargs),
                                });
                            }
                        }
                    }
                }
            }
        }
    }

    // 2. General subterm β-reduction inside `Pred` or `Eq` arguments.
    match &lit.atom {
        FoAtom::Eq(l, r) => {
            let (nl, cl) = beta_reduce_term(l, ho, arena, fool, allow_static_var_args);
            let (nr, cr) = beta_reduce_term(r, ho, arena, fool, allow_static_var_args);
            if !cl && !cr {
                return BetaLitResult::Unchanged(lit.clone());
            }
            if nl == nr {
                return if lit.positive {
                    BetaLitResult::Tautology
                } else {
                    BetaLitResult::DeleteEqRefl
                };
            }
            BetaLitResult::Same(FoLit {
                positive: lit.positive,
                atom: FoAtom::Eq(nl, nr),
            })
        }
        FoAtom::Pred(p, args) => {
            let mut changed = false;
            let mut new_args = Vec::with_capacity(args.len());
            for a in args.iter() {
                let (na, ch) = beta_reduce_term(a, ho, arena, fool, allow_static_var_args);
                changed |= ch;
                new_args.push(na);
            }
            if !changed {
                return BetaLitResult::Unchanged(lit.clone());
            }
            if fool.is_some_and(|fs| *p == fs.prop_true) && new_args.len() == 1 {
                let fs = fool.unwrap();
                if is_bool_const(&new_args[0], fs.top_sym) {
                    return if lit.positive {
                        BetaLitResult::Tautology
                    } else {
                        BetaLitResult::DeleteTrue
                    };
                }
                if is_bool_const(&new_args[0], fs.bot_sym) {
                    return if lit.positive {
                        BetaLitResult::DeleteFalse
                    } else {
                        BetaLitResult::Tautology
                    };
                }
            }
            BetaLitResult::Same(FoLit {
                positive: lit.positive,
                atom: FoAtom::pred(*p, new_args),
            })
        }
    }
}

/// Strictly simplifying in-loop β-reduction of λ-applications in `cid`
/// (preserves static `BetaBridge` / `PosExt` variable applications while immediately
/// contracting dynamic λs and concrete/Skolem applications from `NegExt`/`Superposition`).
/// Returns `cid` untouched with zero allocation when no β-redex occurs.
pub(super) fn beta_reduce_clause(
    cid: ClauseId,
    ho: &HoMeta,
    fool: Option<FoolSyms>,
    arena: &mut ClauseArena,
) -> ClauseId {
    if ho.lam_bodies.is_empty() && arena.dynamic_lam_bodies.is_empty() {
        return cid;
    }
    let plan = {
        let cl = arena.get(cid);
        if matches!(
            cl.origin,
            StepOrigin::Input(ref m)
                if matches!(
                    m.source,
                    super::cnf::InputSource::BetaBridgePos(_)
                        | super::cnf::InputSource::BetaBridgeNeg(_)
                )
        ) {
            return cid;
        }
        let mut any_changed = false;
        let mut new_lits = Vec::with_capacity(cl.lits.len());
        let mut actions = Vec::with_capacity(cl.lits.len());
        for lit in &cl.lits {
            match beta_reduce_literal(lit, ho, arena, fool, false) {
                BetaLitResult::Unchanged(l) => {
                    actions.push(HoLitAction::Keep(new_lits.len()));
                    new_lits.push(l);
                }
                BetaLitResult::Same(l) => {
                    any_changed = true;
                    actions.push(HoLitAction::BetaSame(new_lits.len()));
                    new_lits.push(l);
                }
                BetaLitResult::Flip(l) => {
                    any_changed = true;
                    actions.push(HoLitAction::BetaFlip(new_lits.len()));
                    new_lits.push(l);
                }
                BetaLitResult::DeleteTrue => {
                    any_changed = true;
                    actions.push(HoLitAction::DeleteTrue);
                }
                BetaLitResult::DeleteFalse => {
                    any_changed = true;
                    actions.push(HoLitAction::DeleteFalse);
                }
                BetaLitResult::DeleteEqRefl => {
                    any_changed = true;
                    actions.push(HoLitAction::DeleteEqRefl);
                }
                BetaLitResult::DeletePredRefl(t) => {
                    any_changed = true;
                    actions.push(HoLitAction::DeletePredRefl(t));
                }
                BetaLitResult::DeletePredNotRefl(t) => {
                    any_changed = true;
                    actions.push(HoLitAction::DeletePredNotRefl(t));
                }
                BetaLitResult::Tautology => return cid,
            }
        }
        if !any_changed {
            return cid;
        }
        (new_lits, actions, cl.age, cl.deriv_dist)
    };
    let (new_lits, actions, age, dist) = plan;
    arena.alloc(
        new_lits,
        StepOrigin::HoBetaSubst(Box::new(HoBetaSubstData {
            parent: cid,
            subst: FoSubst::new(),
            actions,
        })),
        age,
        dist,
    )
}

/// Apply `subst` to `parent`, β-reduce all literals, and emit a 0-TCB `StepOrigin::HoBetaSubst`
/// clause (returning `None` if tautological or over-weight). Also returns a map from parent
/// literal index to child literal index (`Option<usize>`, `None` if deleted).
#[allow(clippy::too_many_arguments)]
pub(super) fn materialize_ho_beta_subst(
    parent: ClauseId,
    subst: FoSubst,
    ho: &HoMeta,
    fool: Option<FoolSyms>,
    arena: &mut ClauseArena,
    age: u32,
    dist: u8,
) -> Option<(ClauseId, Vec<Option<usize>>)> {
    let (new_lits, actions, lit_map) = {
        let cl = arena.get(parent);
        let mut new_lits = Vec::with_capacity(cl.lits.len());
        let mut actions = Vec::with_capacity(cl.lits.len());
        let mut lit_map = Vec::with_capacity(cl.lits.len());
        for lit in &cl.lits {
            let inst = subst.apply_lit(lit);
            match beta_reduce_literal(&inst, ho, arena, fool, true) {
                BetaLitResult::Unchanged(l) => {
                    if !l.positive {
                        if let FoAtom::Eq(ref a, ref b) = l.atom {
                            if a == b {
                                actions.push(HoLitAction::DeleteEqRefl);
                                lit_map.push(None);
                                continue;
                            }
                        }
                    } else if l.is_eq_tautology() {
                        return None;
                    }
                    let ci = new_lits.len();
                    actions.push(HoLitAction::Keep(ci));
                    lit_map.push(Some(ci));
                    new_lits.push(l);
                }
                BetaLitResult::Same(l) => {
                    let ci = new_lits.len();
                    actions.push(HoLitAction::BetaSame(ci));
                    lit_map.push(Some(ci));
                    new_lits.push(l);
                }
                BetaLitResult::Flip(l) => {
                    let ci = new_lits.len();
                    actions.push(HoLitAction::BetaFlip(ci));
                    lit_map.push(Some(ci));
                    new_lits.push(l);
                }
                BetaLitResult::DeleteTrue => {
                    actions.push(HoLitAction::DeleteTrue);
                    lit_map.push(None);
                }
                BetaLitResult::DeleteFalse => {
                    actions.push(HoLitAction::DeleteFalse);
                    lit_map.push(None);
                }
                BetaLitResult::DeleteEqRefl => {
                    actions.push(HoLitAction::DeleteEqRefl);
                    lit_map.push(None);
                }
                BetaLitResult::DeletePredRefl(t) => {
                    actions.push(HoLitAction::DeletePredRefl(t));
                    lit_map.push(None);
                }
                BetaLitResult::DeletePredNotRefl(t) => {
                    actions.push(HoLitAction::DeletePredNotRefl(t));
                    lit_map.push(None);
                }
                BetaLitResult::Tautology => return None,
            }
        }
        (new_lits, actions, lit_map)
    };
    // Check syntactic tautology before allocating in `arena`.
    for (i, l1) in new_lits.iter().enumerate() {
        if l1.is_eq_tautology() {
            return None;
        }
        for l2 in &new_lits[i + 1..] {
            if l1.positive != l2.positive && l1.atom.eq_mod_symm(&l2.atom) {
                return None;
            }
        }
    }
    let cid = arena.alloc(
        new_lits,
        StepOrigin::HoBetaSubst(Box::new(HoBetaSubstData {
            parent,
            subst,
            actions,
        })),
        age,
        dist,
    );
    Some((cid, lit_map))
}

fn body_contains_any_bound(body: &HoLamBody) -> bool {
    match body {
        HoLamBody::Bound(_) => true,
        HoLamBody::Param(_) | HoLamBody::Top | HoLamBody::Bot => false,
        HoLamBody::App(_, args) => args.iter().any(body_contains_any_bound),
        HoLamBody::HoApp(_, f, a)
        | HoLamBody::Eq(_, f, a)
        | HoLamBody::And(f, a)
        | HoLamBody::Or(f, a)
        | HoLamBody::Imp(f, a) => body_contains_any_bound(f) || body_contains_any_bound(a),
        HoLamBody::Not(a) => body_contains_any_bound(a),
    }
}

/// Check if `spec` (`λz_0..z_{k-1}. body`) is a pure η-redex
/// `λz_0..z_{k-1}. inner @ z_0 @ ... @ z_{k-1}` where `z_0..z_{k-1} ∉ fv(inner)`.
fn try_eta_contract_spec(
    spec: &LamProtoSpec,
    p_args: &[FoTerm],
    ho: &HoMeta,
    fool: Option<FoolSyms>,
    sym_sorts: &[u16],
) -> Option<(FoTerm, usize)> {
    let k = spec.dom_sorts.len();
    if k == 0 {
        return None;
    }
    // Peel `Bound(0)` (innermost z_{k-1}) through `Bound(k-1)` (outermost z_0).
    let mut cur = spec.body.clone();
    for b in 0..k {
        let target = HoLamBody::Bound(b as u8);
        match cur {
            HoLamBody::HoApp(_, f, a) if *a == target => {
                cur = *f;
            }
            HoLamBody::App(f_k1, mut args)
                if args.last() == Some(&target) && ho.curry_parent.contains_key(&f_k1) =>
            {
                let (f_k, _) = ho.curry_parent[&f_k1];
                args.pop();
                cur = HoLamBody::App(f_k, args);
            }
            _ => return None,
        }
    }
    if body_contains_any_bound(&cur) {
        return None;
    }
    let reduced = instantiate_lam_body_to_term(&cur, p_args, &[], fool, ho)?;
    if !sym_sorts.is_empty() && term_sort(&reduced, sym_sorts) != spec.ret_sort {
        return None;
    }
    Some((reduced, k))
}

fn find_eta_redex_in_term(
    term: &FoTerm,
    ho: &HoMeta,
    arena: &ClauseArena,
    fool: Option<FoolSyms>,
    sym_sorts: &[u16],
    path: &mut Vec<usize>,
) -> Option<(FoTerm, usize)> {
    let FoTerm::App(sym, args) = term else {
        return None;
    };
    if let Some(spec) = lookup_lam_spec(*sym, ho, arena) {
        if let Some(hit) = try_eta_contract_spec(spec, args.as_slice(), ho, fool, sym_sorts) {
            return Some(hit);
        }
    }
    for (i, a) in args.iter().enumerate() {
        path.push(i);
        if let Some(hit) = find_eta_redex_in_term(a, ho, arena, fool, sym_sorts, path) {
            return Some(hit);
        }
        path.pop();
    }
    None
}

/// Strictly simplifying in-loop η-contraction (`λz̄. inner @ z̄ -> inner`) via `StepOrigin::EtaReduce`.
pub(super) fn eta_reduce_clause(
    mut cid: ClauseId,
    ho: &HoMeta,
    fool: Option<FoolSyms>,
    sym_sorts: &[u16],
    arena: &mut ClauseArena,
) -> ClauseId {
    if ho.lam_bodies.is_empty() && arena.dynamic_lam_bodies.is_empty() {
        return cid;
    }
    for _ in 0..8 {
        let found = {
            let cl = arena.get(cid);
            let mut hit = None;
            let mut path = Vec::new();
            'lit_loop: for (lit_idx, lit) in cl.lits.iter().enumerate() {
                match &lit.atom {
                    FoAtom::Pred(_, args) => {
                        for (arg_index, a) in args.iter().enumerate() {
                            path.clear();
                            if let Some((rep, arity)) =
                                find_eta_redex_in_term(a, ho, arena, fool, sym_sorts, &mut path)
                            {
                                hit = Some((
                                    lit_idx,
                                    arg_index,
                                    path.clone(),
                                    rep,
                                    arity,
                                    cl.age,
                                    cl.deriv_dist,
                                ));
                                break 'lit_loop;
                            }
                        }
                    }
                    FoAtom::Eq(l, r) => {
                        for (arg_index, side) in [l, r].into_iter().enumerate() {
                            path.clear();
                            if let Some((rep, arity)) =
                                find_eta_redex_in_term(side, ho, arena, fool, sym_sorts, &mut path)
                            {
                                hit = Some((
                                    lit_idx,
                                    arg_index,
                                    path.clone(),
                                    rep,
                                    arity,
                                    cl.age,
                                    cl.deriv_dist,
                                ));
                                break 'lit_loop;
                            }
                        }
                    }
                }
            }
            hit
        };
        let Some((lit_idx, arg_index, path, rep, arity, age, dist)) = found else {
            break;
        };
        let mut lits = arena.get(cid).lits.clone();
        let Some(new_atom) = lits[lit_idx].atom.replace_at(arg_index, &path, &rep) else {
            break;
        };
        lits[lit_idx].atom = new_atom;
        cid = arena.alloc(
            lits,
            StepOrigin::EtaReduce {
                parent: cid,
                lit_idx,
                arg_index,
                path,
                arity,
            },
            age,
            dist,
        );
    }
    cid
}

// ---------------------------------------------------------------------------
// Native Higher-Order Pre-Unification (`ho_pre_unify`)
// ---------------------------------------------------------------------------

/// Peel ONE trailing curried argument from either `HoApp(f, a)` or `f_{k+1}(ā, a)`
/// (via `ho.curry_parent`), returning `(prefix_fun, trailing_arg, arrow_sort)`.
#[inline]
fn peel_curried_one(term: &FoTerm, ho: &HoMeta) -> Option<(FoTerm, FoTerm, u16)> {
    let FoTerm::App(sym, args) = term else {
        return None;
    };
    if args.len() == 2 {
        if let Some(&(arrow_sort, _, _)) = ho.ho_app_by_sym.get(sym) {
            return Some((args[0].clone(), args[1].clone(), arrow_sort));
        }
    }
    if !args.is_empty() {
        if let Some(&(parent_sym, arrow_sort)) = ho.curry_parent.get(sym) {
            let prefix = args[..args.len() - 1].to_vec();
            return Some((
                FoTerm::app(parent_sym, prefix),
                args[args.len() - 1].clone(),
                arrow_sort,
            ));
        }
    }
    None
}

/// Extract a flex spine `F @ a_0 @ ... @ a_{k-1}` (`k >= 1`, `F` is a `VarId`).
fn extract_flex_spine(term: &FoTerm, ho: &HoMeta) -> Option<(VarId, Vec<FoTerm>)> {
    let mut rev_args = Vec::new();
    let mut cur = term;
    while let FoTerm::App(sym, args) = cur {
        if args.len() == 2 && ho.ho_app_by_sym.contains_key(sym) {
            rev_args.push(args[1].clone());
            cur = &args[0];
        } else {
            return None;
        }
    }
    if rev_args.is_empty() {
        return None;
    }
    let FoTerm::Var(f) = cur else {
        return None;
    };
    rev_args.reverse();
    Some((*f, rev_args))
}

fn term_contains_any_subterm(term: &FoTerm, needles: &[FoTerm]) -> bool {
    if needles.iter().any(|n| n == term) {
        return true;
    }
    if let FoTerm::App(_, args) = term {
        args.iter().any(|a| term_contains_any_subterm(a, needles))
    } else {
        false
    }
}

/// Abstract occurrences of `bound_terms[0..k]` (`bound_terms[i]` -> `Bound(k - 1 - i)`)
/// inside `target` into a `HoLamBody`, lifting maximal `bound_terms`-free subterms into
/// `Param(p)` slots (`<= 6` params). Rejects `forbidden_var` (`F`) anywhere in `target`
/// and rejects non-representable symbols (`Skolem`, unsupported templates) that wrap a bound term.
#[allow(clippy::too_many_arguments)]
fn abstract_term_to_lam_body(
    target: &FoTerm,
    bound_terms: &[FoTerm],
    forbidden_var: VarId,
    ho: &HoMeta,
    fool: Option<FoolSyms>,
    is_original: &[bool],
    param_terms: &mut Vec<FoTerm>,
) -> Option<HoLamBody> {
    // Match `bound_terms` BEFORE checking `forbidden_var` so Skolemized higher-order
    // patterns `F @ sk(F) =?= h(sk(F), b)` cleanly abstract `sk(F) -> Bound(0)` whenever
    // every occurrence of `F` in `target` lies strictly inside `bound_terms`!
    let k = bound_terms.len();
    for (i, bt) in bound_terms.iter().enumerate() {
        if target == bt {
            return Some(HoLamBody::Bound((k - 1 - i) as u8));
        }
    }
    // Lift any subterm that contains none of `bound_terms` directly into a reusable `Param(p)`!
    // (Handles Skolems, compound ground subterms, and outer free variables transparently!)
    if !term_contains_any_subterm(target, bound_terms) {
        if target.contains_var(forbidden_var) {
            return None;
        }
        if let Some(fs) = fool {
            if is_bool_const(target, fs.top_sym) {
                return Some(HoLamBody::Top);
            }
            if is_bool_const(target, fs.bot_sym) {
                return Some(HoLamBody::Bot);
            }
        }
        if let Some(pos) = param_terms.iter().position(|p| p == target) {
            return Some(HoLamBody::Param(pos as u8));
        }
        if param_terms.len() >= 6 {
            return None;
        }
        let pos = param_terms.len();
        param_terms.push(target.clone());
        return Some(HoLamBody::Param(pos as u8));
    }
    let FoTerm::App(sym, args) = target else {
        return None;
    };
    if args.len() == 2 && ho.ho_app_by_sym.contains_key(sym) {
        let bf = abstract_term_to_lam_body(
            &args[0],
            bound_terms,
            forbidden_var,
            ho,
            fool,
            is_original,
            param_terms,
        )?;
        let ba = abstract_term_to_lam_body(
            &args[1],
            bound_terms,
            forbidden_var,
            ho,
            fool,
            is_original,
            param_terms,
        )?;
        return Some(HoLamBody::HoApp(*sym, Box::new(bf), Box::new(ba)));
    }
    if let Some(&shape) = ho.bool_ops.get(sym) {
        return match shape {
            BoolOpShape::Not { arg } if arg < args.len() => Some(HoLamBody::Not(Box::new(
                abstract_term_to_lam_body(
                    &args[arg],
                    bound_terms,
                    forbidden_var,
                    ho,
                    fool,
                    is_original,
                    param_terms,
                )?,
            ))),
            BoolOpShape::And { lhs, rhs } if lhs < args.len() && rhs < args.len() => {
                Some(HoLamBody::And(
                    Box::new(abstract_term_to_lam_body(
                        &args[lhs],
                        bound_terms,
                        forbidden_var,
                        ho,
                        fool,
                        is_original,
                        param_terms,
                    )?),
                    Box::new(abstract_term_to_lam_body(
                        &args[rhs],
                        bound_terms,
                        forbidden_var,
                        ho,
                        fool,
                        is_original,
                        param_terms,
                    )?),
                ))
            }
            BoolOpShape::Or { lhs, rhs } if lhs < args.len() && rhs < args.len() => {
                Some(HoLamBody::Or(
                    Box::new(abstract_term_to_lam_body(
                        &args[lhs],
                        bound_terms,
                        forbidden_var,
                        ho,
                        fool,
                        is_original,
                        param_terms,
                    )?),
                    Box::new(abstract_term_to_lam_body(
                        &args[rhs],
                        bound_terms,
                        forbidden_var,
                        ho,
                        fool,
                        is_original,
                        param_terms,
                    )?),
                ))
            }
            BoolOpShape::Imp { lhs, rhs } if lhs < args.len() && rhs < args.len() => {
                Some(HoLamBody::Imp(
                    Box::new(abstract_term_to_lam_body(
                        &args[lhs],
                        bound_terms,
                        forbidden_var,
                        ho,
                        fool,
                        is_original,
                        param_terms,
                    )?),
                    Box::new(abstract_term_to_lam_body(
                        &args[rhs],
                        bound_terms,
                        forbidden_var,
                        ho,
                        fool,
                        is_original,
                        param_terms,
                    )?),
                ))
            }
            BoolOpShape::Eq { arg_sort, lhs, rhs } if lhs < args.len() && rhs < args.len() => {
                Some(HoLamBody::Eq(
                    arg_sort,
                    Box::new(abstract_term_to_lam_body(
                        &args[lhs],
                        bound_terms,
                        forbidden_var,
                        ho,
                        fool,
                        is_original,
                        param_terms,
                    )?),
                    Box::new(abstract_term_to_lam_body(
                        &args[rhs],
                        bound_terms,
                        forbidden_var,
                        ho,
                        fool,
                        is_original,
                        param_terms,
                    )?),
                ))
            }
            BoolOpShape::NotEq { arg_sort, lhs, rhs } if lhs < args.len() && rhs < args.len() => {
                Some(HoLamBody::Not(Box::new(HoLamBody::Eq(
                    arg_sort,
                    Box::new(abstract_term_to_lam_body(
                        &args[lhs],
                        bound_terms,
                        forbidden_var,
                        ho,
                        fool,
                        is_original,
                        param_terms,
                    )?),
                    Box::new(abstract_term_to_lam_body(
                        &args[rhs],
                        bound_terms,
                        forbidden_var,
                        ho,
                        fool,
                        is_original,
                        param_terms,
                    )?),
                ))))
            }
            _ => None,
        };
    }
    if is_original.get(sym.0 as usize).copied().unwrap_or(false) {
        let mut b_args = Vec::with_capacity(args.len());
        for a in args.iter() {
            b_args.push(abstract_term_to_lam_body(
                a,
                bound_terms,
                forbidden_var,
                ho,
                fool,
                is_original,
                param_terms,
            )?);
        }
        return Some(HoLamBody::App(*sym, b_args));
    }
    None
}

/// Bind `var := term` into `subst` (composing existing bindings eagerly so `subst` stays
/// idempotent during pre-unification search!).
fn extend_subst(subst: &FoSubst, var: VarId, val: FoTerm) -> Option<FoSubst> {
    if val.contains_var(var) {
        return None;
    }
    let mut next = FoSubst::new();
    let mut single = FoSubst::new();
    single.bind(var, val.clone());
    for (k, v) in &subst.bindings {
        if *k == var {
            return None;
        }
        next.bind(*k, single.apply_term(v));
    }
    next.bind(var, val);
    Some(next)
}

/// Bounded higher-order pre-unification (`ho_pre_unify`).
/// Returns up to `budget.max_solutions` normalized `FoSubst` pre-unifiers.
#[allow(clippy::too_many_arguments)]
pub(super) fn ho_pre_unify<R: LamRegistry + ?Sized>(
    t1: &FoTerm,
    t2: &FoTerm,
    ho: &HoMeta,
    fool: Option<FoolSyms>,
    is_original: &[bool],
    reg: &mut R,
    next_var: &mut u32,
    budget: &mut HoUnifBudget,
) -> Vec<FoSubst> {
    let mut solutions = Vec::new();
    let eqs = vec![(t1.clone(), t2.clone())];
    solve_eqs(
        eqs,
        FoSubst::new(),
        0,
        ho,
        fool,
        is_original,
        reg,
        next_var,
        budget,
        &mut solutions,
    );
    solutions
}

#[allow(clippy::too_many_arguments)]
fn solve_eqs<R: LamRegistry + ?Sized>(
    mut eqs: Vec<(FoTerm, FoTerm)>,
    mut subst: FoSubst,
    depth: u8,
    ho: &HoMeta,
    fool: Option<FoolSyms>,
    is_original: &[bool],
    reg: &mut R,
    next_var: &mut u32,
    budget: &mut HoUnifBudget,
    solutions: &mut Vec<FoSubst>,
) {
    loop {
        if solutions.len() >= budget.max_solutions || budget.steps_left == 0 {
            return;
        }
        let Some((raw_u, raw_v)) = eqs.pop() else {
            if let Some(norm) = subst.normalized() {
                if !solutions.iter().any(|s| s.bindings == norm.bindings) {
                    solutions.push(norm);
                }
            }
            return;
        };
        budget.steps_left -= 1;

        let u_s = subst.apply_term(&raw_u);
        let v_s = subst.apply_term(&raw_v);
        let (u, _) = beta_reduce_term_with_reg(&u_s, ho, reg, fool, true);
        let (v, _) = beta_reduce_term_with_reg(&v_s, ho, reg, fool, true);

        if u == v {
            continue;
        }
        if term_sort(&u, reg.sym_sorts()) != term_sort(&v, reg.sym_sorts()) {
            return;
        }

        // 1. Bare variable binding (standard FO).
        if let FoTerm::Var(x) = u {
            let Some(ns) = extend_subst(&subst, x, v) else {
                return;
            };
            subst = ns;
            continue;
        }
        if let FoTerm::Var(y) = v {
            let Some(ns) = extend_subst(&subst, y, u) else {
                return;
            };
            subst = ns;
            continue;
        }

        let flex_u = extract_flex_spine(&u, ho);
        let flex_v = extract_flex_spine(&v, ho);

        // 2. Rigid-Rigid decomposition + Curried Right-Pairing (`pair_lists_right`).
        if flex_u.is_none() && flex_v.is_none() {
            if let (FoTerm::App(f1, a1), FoTerm::App(f2, a2)) = (&u, &v) {
                if f1 == f2 && a1.len() == a2.len() {
                    for i in (0..a1.len()).rev() {
                        eqs.push((a1[i].clone(), a2[i].clone()));
                    }
                    continue;
                }
            }
            if let (Some((uf, ua, us)), Some((vf, va, vs))) =
                (peel_curried_one(&u, ho), peel_curried_one(&v, ho))
            {
                if us == vs {
                    eqs.push((ua, va));
                    eqs.push((uf, vf));
                    continue;
                }
            }
            return;
        }

        // 3. Flex-Flex identification (bounded, `depth == 0`).
        if let (Some((fu, au)), Some((fv, av))) = (&flex_u, &flex_v) {
            if au.len() == av.len() && fu.sort() == fv.sort() {
                if fu == fv {
                    for i in (0..au.len()).rev() {
                        eqs.push((au[i].clone(), av[i].clone()));
                    }
                    continue;
                }
                if depth == 0 {
                    // Branch 1: identify `F := G` and unify arguments.
                    if let Some(ns) = extend_subst(&subst, *fu, FoTerm::Var(*fv)) {
                        let mut eqs1 = eqs.clone();
                        for i in (0..au.len()).rev() {
                            eqs1.push((au[i].clone(), av[i].clone()));
                        }
                        solve_eqs(
                            eqs1,
                            ns,
                            depth + 1,
                            ho,
                            fool,
                            is_original,
                            reg,
                            next_var,
                            budget,
                            solutions,
                        );
                    }
                    // Branch 2: constant default combinators if available.
                    if let (Some(&du), Some(&dv)) = (
                        ho.const_default.get(&fu.sort()),
                        ho.const_default.get(&fv.sort()),
                    ) {
                        if !au.iter().any(|a| a.contains_var(*fu) || a.contains_var(*fv))
                            && !av.iter().any(|a| a.contains_var(*fu) || a.contains_var(*fv))
                        {
                            if let Some(ns1) = extend_subst(&subst, *fu, FoTerm::constant(du)) {
                                if let Some(ns2) = extend_subst(&ns1, *fv, FoTerm::constant(dv)) {
                                    solve_eqs(
                                        eqs,
                                        ns2,
                                        depth + 1,
                                        ho,
                                        fool,
                                        is_original,
                                        reg,
                                        next_var,
                                        budget,
                                        solutions,
                                    );
                                }
                            }
                        }
                    }
                }
            }
            return;
        }

        // 4. Flex-Rigid: normalize so `(f_var, f_args)` is flex and `rigid` is rigid.
        let ((f_var, f_args), rigid) = match (flex_u, flex_v) {
            (Some(fl), None) => (fl, v),
            (None, Some(fl)) => (fl, u),
            _ => unreachable!(),
        };
        let k = f_args.len();
        if !(1..=3).contains(&k) {
            return;
        }
        let dom_sorts: Vec<u16> = f_args
            .iter()
            .map(|a| term_sort(a, reg.sym_sorts()))
            .collect();
        let cod_sort = term_sort(&rigid, reg.sym_sorts());

        // 4a. Curried right-pairing shortcut (`F @ a =?= g_{r+1}(b̄, c)` -> `F := g_r(b̄), a =?= c`)
        //     solves partial-app unifications without allocating any lambda!
        //     When `F @ X =?= rigid` is a Miller pattern and `rg_arg != X`, defer curried pairing
        //     until after Miller pattern unification so the unconstrained MGU `F := λz. rigid[X/z]`
        //     is produced first!
        let is_miller_pattern = !rigid.contains_var(f_var)
            && f_args.iter().enumerate().all(|(i, a)| {
                matches!(a, FoTerm::Var(xi) if *xi != f_var && f_args[..i].iter().all(|prev| prev != a))
            });
        let curried_pair = if k == 1 {
            peel_curried_one(&rigid, ho)
                .filter(|(rg_fun, _, rg_arrow)| *rg_arrow == f_var.sort() && !rg_fun.contains_var(f_var))
        } else {
            None
        };
        let prefer_curried_first = curried_pair
            .as_ref()
            .is_some_and(|(_, rg_arg, _)| !is_miller_pattern || *rg_arg == f_args[0]);
        if prefer_curried_first {
            if let Some((rg_fun, rg_arg, _)) = curried_pair.clone() {
                if let Some(ns) = extend_subst(&subst, f_var, rg_fun) {
                    let mut eqs_rp = eqs.clone();
                    eqs_rp.push((f_args[0].clone(), rg_arg));
                    solve_eqs(
                        eqs_rp,
                        ns,
                        depth,
                        ho,
                        fool,
                        is_original,
                        reg,
                        next_var,
                        budget,
                        solutions,
                    );
                }
            }
        }

        // 4b. Deterministic Miller Pattern Unification (`F @ X_1..X_k =?= rigid` where `X_i` are
        //     distinct variables distinct from `F`, and `F ∉ fv(rigid)`).
        if is_miller_pattern {
            let mut param_terms = Vec::new();
            if let Some(body) = abstract_term_to_lam_body(
                &rigid,
                &f_args,
                f_var,
                ho,
                fool,
                is_original,
                &mut param_terms,
            ) {
                let param_sorts: Vec<u16> = param_terms
                    .iter()
                    .map(|p| term_sort(p, reg.sym_sorts()))
                    .collect();
                let spec = LamProtoSpec {
                    ret_sort: f_var.sort(),
                    dom_sorts: dom_sorts.clone(),
                    param_sorts,
                    body,
                };
                if let Some(lam_sym) = reg.alloc_lam(spec) {
                    let binding = FoTerm::app(lam_sym, param_terms);
                    if let Some(ns) = extend_subst(&subst, f_var, binding) {
                        subst = ns;
                        continue;
                    }
                }
            }
            if !prefer_curried_first {
                if let Some((rg_fun, rg_arg, _)) = curried_pair {
                    if let Some(ns) = extend_subst(&subst, f_var, rg_fun) {
                        let mut eqs_rp = eqs.clone();
                        eqs_rp.push((f_args[0].clone(), rg_arg));
                        solve_eqs(
                            eqs_rp,
                            ns,
                            depth,
                            ho,
                            fool,
                            is_original,
                            reg,
                            next_var,
                            budget,
                            solutions,
                        );
                    }
                }
            }
            return;
        }

        // 4c. Bounded Jensen–Pietrzykowski Flex-Rigid Projection & Imitation (`1 <= k <= 2`).
        if depth >= budget.max_depth || k > 2 {
            return;
        }

        // Branch 1: Direct pattern abstraction (`F @ c =?= g(c, d)` or Skolemized
        // `F @ sk(F) =?= g(sk(F), d)` -> `F := λz. g(z, d)`), when at least one `f_args[i]`
        // occurs inside `rigid` and `abstract_term_to_lam_body` eliminates all `f_var` occurrences!
        if term_contains_any_subterm(&rigid, &f_args) {
            let mut param_terms = Vec::new();
            if let Some(body) = abstract_term_to_lam_body(
                &rigid,
                &f_args,
                f_var,
                ho,
                fool,
                is_original,
                &mut param_terms,
            ) {
                let param_sorts: Vec<u16> = param_terms
                    .iter()
                    .map(|p| term_sort(p, reg.sym_sorts()))
                    .collect();
                let spec = LamProtoSpec {
                    ret_sort: f_var.sort(),
                    dom_sorts: dom_sorts.clone(),
                    param_sorts,
                    body,
                };
                if let Some(lam_sym) = reg.alloc_lam(spec) {
                    let binding = FoTerm::app(lam_sym, param_terms);
                    if let Some(ns) = extend_subst(&subst, f_var, binding) {
                        solve_eqs(
                            eqs.clone(),
                            ns,
                            depth + 1,
                            ho,
                            fool,
                            is_original,
                            reg,
                            next_var,
                            budget,
                            solutions,
                        );
                    }
                }
            }
        }

        // Branch 2: Projection (`F := λz_0..z_{k-1}. z_i`) for matching domain sorts.
        for i in 0..k {
            if solutions.len() >= budget.max_solutions || budget.steps_left == 0 {
                return;
            }
            if dom_sorts[i] != cod_sort {
                continue;
            }
            let proj_sym = match (k, i) {
                (1, 0) => ho.proj1.get(&f_var.sort()).copied(),
                (2, 0) => ho.proj2.get(&f_var.sort()).and_then(|p| p.0),
                (2, 1) => ho.proj2.get(&f_var.sort()).and_then(|p| p.1),
                _ => None,
            }
            .or_else(|| {
                reg.alloc_lam(LamProtoSpec {
                    ret_sort: f_var.sort(),
                    dom_sorts: dom_sorts.clone(),
                    param_sorts: Vec::new(),
                    body: HoLamBody::Bound((k - 1 - i) as u8),
                })
            });
            if let Some(psym) = proj_sym {
                if let Some(ns) = extend_subst(&subst, f_var, FoTerm::constant(psym)) {
                    let mut eqs_p = eqs.clone();
                    eqs_p.push((f_args[i].clone(), rigid.clone()));
                    solve_eqs(
                        eqs_p,
                        ns,
                        depth + 1,
                        ho,
                        fool,
                        is_original,
                        reg,
                        next_var,
                        budget,
                        solutions,
                    );
                }
            }
        }

        // Branch 3: Constant Imitation (`F := λz_0..z_{k-1}. rigid`, when `F ∉ fv(rigid)`).
        if !rigid.contains_var(f_var)
            && solutions.len() < budget.max_solutions
            && budget.steps_left > 0
        {
            let k_sym = match k {
                1 => ho.const_k1.get(&f_var.sort()).copied(),
                2 => ho.const_k2.get(&f_var.sort()).copied(),
                _ => None,
            }
            .or_else(|| {
                reg.alloc_lam(LamProtoSpec {
                    ret_sort: f_var.sort(),
                    dom_sorts: dom_sorts.clone(),
                    param_sorts: vec![cod_sort],
                    body: HoLamBody::Param(0),
                })
            });
            if let Some(ksym) = k_sym {
                if let Some(ns) = extend_subst(&subst, f_var, FoTerm::app(ksym, [rigid.clone()]))
                {
                    solve_eqs(
                        eqs.clone(),
                        ns,
                        depth + 1,
                        ho,
                        fool,
                        is_original,
                        reg,
                        next_var,
                        budget,
                        solutions,
                    );
                }
            }
        }

        // Branch 4: General Rigid-Head JP Imitation (`k == 1`, `rigid = h(v_0..v_{m-1})`, `1 <= m <= 2`,
        // `h` is Original and not HoApp): `F := λz. h(H_0 @ z, ..., H_{m-1} @ z)`.
        if k == 1
            && depth + 1 < budget.max_depth
            && solutions.len() < budget.max_solutions
            && budget.steps_left > 0
        {
            if let FoTerm::App(h_sym, v_args) = &rigid {
                if (1..=2).contains(&v_args.len())
                    && !ho.ho_app_by_sym.contains_key(h_sym)
                    && is_original.get(h_sym.0 as usize).copied().unwrap_or(false)
                {
                    let mut h_vars = Vec::with_capacity(v_args.len());
                    let mut h_sorts = Vec::with_capacity(v_args.len());
                    let mut body_args = Vec::with_capacity(v_args.len());
                    let mut sub_eqs = Vec::with_capacity(v_args.len());
                    let mut ok = true;
                    for (j, va) in v_args.iter().enumerate() {
                        let va_sort = term_sort(va, reg.sym_sorts());
                        let Some(&(arr_sort, app_sym)) =
                            ho.arrow_sorts.get(&(dom_sorts[0], va_sort))
                        else {
                            ok = false;
                            break;
                        };
                        if *next_var >= VAR_ID_MASK {
                            ok = false;
                            break;
                        }
                        let hv = VarId::new(*next_var, arr_sort);
                        *next_var += 1;
                        h_vars.push(FoTerm::Var(hv));
                        h_sorts.push(arr_sort);
                        body_args.push(HoLamBody::HoApp(
                            app_sym,
                            Box::new(HoLamBody::Param(j as u8)),
                            Box::new(HoLamBody::Bound(0)),
                        ));
                        sub_eqs.push((
                            FoTerm::app(app_sym, [FoTerm::Var(hv), f_args[0].clone()]),
                            va.clone(),
                        ));
                    }
                    if ok {
                        let spec = LamProtoSpec {
                            ret_sort: f_var.sort(),
                            dom_sorts: dom_sorts.clone(),
                            param_sorts: h_sorts,
                            body: HoLamBody::App(*h_sym, body_args),
                        };
                        if let Some(lam_sym) = reg.alloc_lam(spec) {
                            let binding = FoTerm::app(lam_sym, h_vars);
                            if let Some(ns) = extend_subst(&subst, f_var, binding) {
                                let mut eqs_im = eqs;
                                for se in sub_eqs.into_iter().rev() {
                                    eqs_im.push(se);
                                }
                                solve_eqs(
                                    eqs_im,
                                    ns,
                                    depth + 1,
                                    ho,
                                    fool,
                                    is_original,
                                    reg,
                                    next_var,
                                    budget,
                                    solutions,
                                );
                            }
                        }
                    }
                }
            }
        }
        return;
    }
}

// ---------------------------------------------------------------------------
// Native λ-Superposition (`LambdaSup`): rewriting `Bound`-free subterms inside λ bodies
// ---------------------------------------------------------------------------

/// One ready-to-materialize `LambdaSup` rewrite plan inside a `LamProto` body.
pub(super) struct LambdaSupPlan {
    pub eq_c: ClauseId,
    pub lhs_to_rhs: bool,
    pub target_c: ClauseId,
    pub target_lit: usize,
    pub arg_index: usize,
    pub path: Vec<usize>,
    pub dom_arity: usize,
    pub matcher: FoSubst,
    pub new_spec: LamProtoSpec,
    pub new_p_args: Vec<FoTerm>,
}

/// Compact a `LamProtoSpec` + `p_args` by removing unused `Param` slots and renumbering
/// remaining `Param`s in left-to-right order of first occurrence (matching `cnf/lowering.rs`
/// `build_proto_lifting_sets` so `LambdaSup` results hit existing static `ho.lam_bodies`!).
fn compact_lam_spec_params(
    spec: &mut LamProtoSpec,
    p_args: &mut Vec<FoTerm>,
) {
    fn remap(
        body: &mut HoLamBody,
        old_to_new: &mut [Option<u8>],
        kept: &mut Vec<usize>,
    ) {
        match body {
            HoLamBody::Param(p) => {
                let old = *p as usize;
                if old < old_to_new.len() {
                    let new_idx = match old_to_new[old] {
                        Some(n) => n,
                        None => {
                            let n = kept.len() as u8;
                            old_to_new[old] = Some(n);
                            kept.push(old);
                            n
                        }
                    };
                    *p = new_idx;
                }
            }
            HoLamBody::Bound(_) | HoLamBody::Top | HoLamBody::Bot => {}
            HoLamBody::App(_, args) => {
                for a in args {
                    remap(a, old_to_new, kept);
                }
            }
            HoLamBody::HoApp(_, f, a)
            | HoLamBody::Eq(_, f, a)
            | HoLamBody::And(f, a)
            | HoLamBody::Or(f, a)
            | HoLamBody::Imp(f, a) => {
                remap(f, old_to_new, kept);
                remap(a, old_to_new, kept);
            }
            HoLamBody::Not(a) => remap(a, old_to_new, kept),
        }
    }
    let mut old_to_new = vec![None; p_args.len()];
    let mut kept = Vec::new();
    remap(&mut spec.body, &mut old_to_new, &mut kept);
    let new_p_args: Vec<FoTerm> = kept.iter().map(|&i| p_args[i].clone()).collect();
    let new_param_sorts: Vec<u16> = kept.iter().map(|&i| spec.param_sorts[i]).collect();
    *p_args = new_p_args;
    spec.param_sorts = new_param_sorts;
}

/// Try rewriting one `Bound`-free non-param subterm inside `body` using `rule`,
/// embedding `rhs_fo` cleanly as a `Param(slot)` (matching `cnf/lowering.rs` lifting and
/// supporting arbitrary terms including Skolems).
#[allow(clippy::too_many_arguments)]
fn rewrite_bound_free_in_body(
    body: &HoLamBody,
    p_args: &[FoTerm],
    rule: &UnitEqRule,
    ho: &HoMeta,
    fool: Option<FoolSyms>,
    sym_sorts: &[u16],
) -> Option<(HoLamBody, Option<FoTerm>, FoSubst)> {
    // Only rewrite non-Param `Bound`-free compound/constant subterms (bare `Param` is already
    // handled directly by FO demodulation/superposition!).
    if !matches!(body, HoLamBody::Param(_)) && !body_contains_any_bound(body) {
        if let Some(sub_fo) = instantiate_lam_body_to_term(body, p_args, &[], fool, ho) {
            if sub_fo.head_sym() == Some(rule.from_head) {
                if let Some(matcher) = match_term(&rule.from, &sub_fo, sym_sorts) {
                    let rhs_fo = matcher.apply_term(&rule.to);
                    if rhs_fo != sub_fo {
                        if let Some(fs) = fool {
                            if is_bool_const(&rhs_fo, fs.top_sym) {
                                return Some((HoLamBody::Top, None, matcher));
                            }
                            if is_bool_const(&rhs_fo, fs.bot_sym) {
                                return Some((HoLamBody::Bot, None, matcher));
                            }
                        }
                        // Reuse existing `Param(j)` slot if `p_args[j] == rhs_fo`, else append.
                        let slot = p_args
                            .iter()
                            .position(|p| p == &rhs_fo)
                            .unwrap_or(p_args.len());
                        if slot < 8 {
                            return Some((HoLamBody::Param(slot as u8), Some(rhs_fo), matcher));
                        }
                    }
                }
            }
        }
    }
    match body {
        HoLamBody::Bound(_) | HoLamBody::Param(_) | HoLamBody::Top | HoLamBody::Bot => None,
        HoLamBody::App(sym, args) => {
            for (i, a) in args.iter().enumerate() {
                if let Some((new_a, rhs_fo, m)) =
                    rewrite_bound_free_in_body(a, p_args, rule, ho, fool, sym_sorts)
                {
                    let mut next = args.clone();
                    next[i] = new_a;
                    return Some((HoLamBody::App(*sym, next), rhs_fo, m));
                }
            }
            None
        }
        HoLamBody::HoApp(hs, f, a) => {
            if let Some((nf, rhs_fo, m)) =
                rewrite_bound_free_in_body(f, p_args, rule, ho, fool, sym_sorts)
            {
                return Some((HoLamBody::HoApp(*hs, Box::new(nf), a.clone()), rhs_fo, m));
            }
            let (na, rhs_fo, m) =
                rewrite_bound_free_in_body(a, p_args, rule, ho, fool, sym_sorts)?;
            Some((HoLamBody::HoApp(*hs, f.clone(), Box::new(na)), rhs_fo, m))
        }
        HoLamBody::Eq(s, l, r) => {
            if let Some((nl, rhs_fo, m)) =
                rewrite_bound_free_in_body(l, p_args, rule, ho, fool, sym_sorts)
            {
                return Some((HoLamBody::Eq(*s, Box::new(nl), r.clone()), rhs_fo, m));
            }
            let (nr, rhs_fo, m) =
                rewrite_bound_free_in_body(r, p_args, rule, ho, fool, sym_sorts)?;
            Some((HoLamBody::Eq(*s, l.clone(), Box::new(nr)), rhs_fo, m))
        }
        HoLamBody::Not(a) => {
            let (na, rhs_fo, m) =
                rewrite_bound_free_in_body(a, p_args, rule, ho, fool, sym_sorts)?;
            Some((HoLamBody::Not(Box::new(na)), rhs_fo, m))
        }
        HoLamBody::And(l, r) => {
            if let Some((nl, rhs_fo, m)) =
                rewrite_bound_free_in_body(l, p_args, rule, ho, fool, sym_sorts)
            {
                return Some((HoLamBody::And(Box::new(nl), r.clone()), rhs_fo, m));
            }
            let (nr, rhs_fo, m) =
                rewrite_bound_free_in_body(r, p_args, rule, ho, fool, sym_sorts)?;
            Some((HoLamBody::And(l.clone(), Box::new(nr)), rhs_fo, m))
        }
        HoLamBody::Or(l, r) => {
            if let Some((nl, rhs_fo, m)) =
                rewrite_bound_free_in_body(l, p_args, rule, ho, fool, sym_sorts)
            {
                return Some((HoLamBody::Or(Box::new(nl), r.clone()), rhs_fo, m));
            }
            let (nr, rhs_fo, m) =
                rewrite_bound_free_in_body(r, p_args, rule, ho, fool, sym_sorts)?;
            Some((HoLamBody::Or(l.clone(), Box::new(nr)), rhs_fo, m))
        }
        HoLamBody::Imp(l, r) => {
            if let Some((nl, rhs_fo, m)) =
                rewrite_bound_free_in_body(l, p_args, rule, ho, fool, sym_sorts)
            {
                return Some((HoLamBody::Imp(Box::new(nl), r.clone()), rhs_fo, m));
            }
            let (nr, rhs_fo, m) =
                rewrite_bound_free_in_body(r, p_args, rule, ho, fool, sym_sorts)?;
            Some((HoLamBody::Imp(l.clone(), Box::new(nr)), rhs_fo, m))
        }
    }
}

/// Collect bounded `LambdaSup` rewrite plans rewriting inside λ-abstraction bodies of `target_c`
/// using active oriented unit equalities `rules`.
#[allow(clippy::too_many_arguments)]
pub(super) fn collect_lambda_sup_plans(
    target_c: ClauseId,
    sel: &[usize],
    rules: &[&UnitEqRule],
    ho: &HoMeta,
    fool: Option<FoolSyms>,
    _is_original: &[bool],
    sym_sorts: &[u16],
    arena: &ClauseArena,
    max_plans: usize,
    out: &mut Vec<LambdaSupPlan>,
) {
    if rules.is_empty() || out.len() >= max_plans {
        return;
    }
    let cl = arena.get(target_c);
    if cl.lits.len() > 5 {
        return;
    }

    #[allow(clippy::too_many_arguments)]
    fn scan_term(
        term: &FoTerm,
        target_c: ClauseId,
        target_lit: usize,
        arg_index: usize,
        path: &mut Vec<usize>,
        rules: &[&UnitEqRule],
        ho: &HoMeta,
        fool: Option<FoolSyms>,
        sym_sorts: &[u16],
        arena: &ClauseArena,
        max_plans: usize,
        out: &mut Vec<LambdaSupPlan>,
    ) {
        if out.len() >= max_plans {
            return;
        }
        let FoTerm::App(sym, args) = term else {
            return;
        };
        if let Some(spec) = lookup_lam_spec(*sym, ho, arena) {
            if (1..=4).contains(&spec.dom_sorts.len()) {
                for &rule in rules {
                    if out.len() >= max_plans {
                        return;
                    }
                    if let Some((new_body, extra_param, matcher)) = rewrite_bound_free_in_body(
                        &spec.body,
                        args.as_slice(),
                        rule,
                        ho,
                        fool,
                        sym_sorts,
                    ) {
                        let mut new_p_args = args.as_slice().to_vec();
                        let mut new_param_sorts = spec.param_sorts.clone();
                        if let Some(rhs_fo) = extra_param {
                            if !new_p_args.iter().any(|p| p == &rhs_fo) {
                                new_param_sorts.push(term_sort(&rhs_fo, sym_sorts));
                                new_p_args.push(rhs_fo);
                            }
                        }
                        let mut new_spec = LamProtoSpec {
                            ret_sort: spec.ret_sort,
                            dom_sorts: spec.dom_sorts.clone(),
                            param_sorts: new_param_sorts,
                            body: new_body,
                        };
                        compact_lam_spec_params(&mut new_spec, &mut new_p_args);
                        out.push(LambdaSupPlan {
                            eq_c: rule.clause_id,
                            lhs_to_rhs: rule.lhs_to_rhs,
                            target_c,
                            target_lit,
                            arg_index,
                            path: path.clone(),
                            dom_arity: spec.dom_sorts.len(),
                            matcher,
                            new_spec,
                            new_p_args,
                        });
                    }
                }
            }
        }
        for (i, a) in args.iter().enumerate() {
            path.push(i);
            scan_term(
                a,
                target_c,
                target_lit,
                arg_index,
                path,
                rules,
                ho,
                fool,
                sym_sorts,
                arena,
                max_plans,
                out,
            );
            path.pop();
            if out.len() >= max_plans {
                return;
            }
        }
    }

    let mut path = Vec::new();
    for &lit_idx in sel {
        let lit = &cl.lits[lit_idx];
        match &lit.atom {
            FoAtom::Pred(_, args) => {
                for (arg_index, a) in args.iter().enumerate() {
                    path.clear();
                    scan_term(
                        a,
                        target_c,
                        lit_idx,
                        arg_index,
                        &mut path,
                        rules,
                        ho,
                        fool,
                        sym_sorts,
                        arena,
                        max_plans,
                        out,
                    );
                }
            }
            FoAtom::Eq(l, r) => {
                for (arg_index, side) in [l, r].into_iter().enumerate() {
                    path.clear();
                    scan_term(
                        side,
                        target_c,
                        lit_idx,
                        arg_index,
                        &mut path,
                        rules,
                        ho,
                        fool,
                        sym_sorts,
                        arena,
                        max_plans,
                        out,
                    );
                }
            }
        }
        if out.len() >= max_plans {
            break;
        }
    }
}

/// Helper: check if `u` and `v` are NOT directly FO-unifiable OR at least one side is
/// flex-headed (`F @ ā`) or has a curried-arity mismatch (`HoApp` vs `curry_parent`).
pub(super) fn needs_ho_pre_unify(u: &FoTerm, v: &FoTerm, ho: &HoMeta, sym_sorts: &[u16]) -> bool {
    if extract_flex_spine(u, ho).is_some() || extract_flex_spine(v, ho).is_some() {
        return true;
    }
    if let (FoTerm::App(f1, _), FoTerm::App(f2, _)) = (u, v) {
        if f1 != f2
            && (ho.ho_app_by_sym.contains_key(f1)
                || ho.ho_app_by_sym.contains_key(f2)
                || ho.curry_parent.contains_key(f1)
                || ho.curry_parent.contains_key(f2))
        {
            let mut tmp = FoSubst::new();
            return !unify_into(u, v, sym_sorts, &mut tmp);
        }
    }
    false
}

/// Extract a flex-headed predicate term (`F @ s̄` inside `PropTrue(F @ s̄)` or `HoApp(F, s)`)
/// from a literal for HO binary resolution.
pub(super) fn extract_pred_ho_term(
    atom: &FoAtom,
    ho: &HoMeta,
    fool: Option<FoolSyms>,
) -> Option<FoTerm> {
    let FoAtom::Pred(p, args) = atom else {
        return None;
    };
    if fool.is_some_and(|fs| *p == fs.prop_true) && args.len() == 1 {
        return Some(args[0].clone());
    }
    if args.len() == 2 && ho.ho_app_by_sym.contains_key(p) {
        return Some(FoTerm::app(*p, args.as_slice().to_vec()));
    }
    if fool.is_none() && (ho.curry_parent.contains_key(p) || args.len() <= 3) {
        return Some(FoTerm::app(*p, args.as_slice().to_vec()));
    }
    None
}

/// True iff `atom` is headed by a flex `HoApp` variable (`PropTrue(F @ s̄)` or `HoApp(F, s)`).
#[inline]
pub(super) fn is_flex_pred_atom(atom: &FoAtom, ho: &HoMeta, fool: Option<FoolSyms>) -> bool {
    match atom {
        FoAtom::Pred(p, args) if fool.is_some_and(|fs| *p == fs.prop_true) && args.len() == 1 => {
            extract_flex_spine(&args[0], ho).is_some()
        }
        FoAtom::Pred(p, args) if args.len() == 2 && ho.ho_app_by_sym.contains_key(p) => {
            matches!(args[0], FoTerm::Var(_)) || extract_flex_spine(&args[0], ho).is_some()
        }
        _ => false,
    }
}

/// Collect distinct applied flex subterms `F @ ā` (`1 <= k <= 2`) inside selected literals
/// of `cid` for bounded `FluidSup`.
pub(super) fn collect_flex_subterms(
    cid: ClauseId,
    sel: &[usize],
    ho: &HoMeta,
    arena: &ClauseArena,
    out: &mut Vec<FoTerm>,
) {
    fn scan(t: &FoTerm, ho: &HoMeta, out: &mut Vec<FoTerm>) {
        if out.len() >= 4 {
            return;
        }
        if let Some((_, ref fargs)) = extract_flex_spine(t, ho) {
            if (1..=2).contains(&fargs.len()) && !out.contains(t) {
                out.push(t.clone());
            }
            for a in fargs {
                scan(a, ho, out);
            }
            return;
        }
        if let FoTerm::App(_, args) = t {
            for a in args {
                scan(a, ho, out);
                if out.len() >= 4 {
                    return;
                }
            }
        }
    }
    let cl = arena.get(cid);
    for &idx in sel {
        match &cl.lits[idx].atom {
            FoAtom::Pred(_, args) => {
                for a in args {
                    scan(a, ho, out);
                }
            }
            FoAtom::Eq(l, r) => {
                scan(l, ho, out);
                scan(r, ho, out);
            }
        }
        if out.len() >= 4 {
            break;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashMap;

    struct TestLamReg {
        next_sym: u32,
        sym_sorts: Vec<u16>,
        lams: HashMap<SymId, LamProtoSpec>,
        by_spec: HashMap<LamProtoSpec, SymId>,
    }

    impl TestLamReg {
        fn new(sym_sorts: Vec<u16>) -> Self {
            let next_sym = sym_sorts.len() as u32;
            Self {
                next_sym,
                sym_sorts,
                lams: HashMap::new(),
                by_spec: HashMap::new(),
            }
        }
    }

    impl LamRegistry for TestLamReg {
        fn sym_sorts(&self) -> &[u16] {
            &self.sym_sorts
        }
        fn lookup_dynamic_lam(&self, sym: SymId) -> Option<&LamProtoSpec> {
            self.lams.get(&sym)
        }
        fn alloc_lam(&mut self, spec: LamProtoSpec) -> Option<SymId> {
            if let Some(&s) = self.by_spec.get(&spec) {
                return Some(s);
            }
            let sym = SymId(self.next_sym);
            self.next_sym += 1;
            self.sym_sorts.push(spec.ret_sort);
            self.lams.insert(sym, spec.clone());
            self.by_spec.insert(spec, sym);
            Some(sym)
        }
    }

    #[test]
    fn r44b_ho_pre_unify_miller_pattern_curried_right_pair_and_jp_project_imitate() {
        // Sorts: 0 = Set, 1 = Set -> Set, 2 = Set -> Set -> Set
        let s_set = 0u16;
        let s_arr1 = 1u16;
        let s_arr2 = 2u16;
        // Symbols:
        //   0 = app1 : (Set->Set) -> Set -> Set
        //   1 = app2 : (Set->Set->Set) -> Set -> (Set->Set)
        //   2 = a : Set, 3 = b : Set
        //   4 = g : Set -> Set -> Set (arity 2, curried parent h1 = sym 5)
        //   5 = g1 : Set -> (Set->Set) (arity 1, curried parent g0 = sym 6)
        //   6 = g0 : Set->Set->Set (arity 0)
        //   7 = h : Set -> Set (arity 1)
        let app1 = SymId(0);
        let app2 = SymId(1);
        let sym_a = SymId(2);
        let sym_b = SymId(3);
        let sym_g2 = SymId(4);
        let sym_g1 = SymId(5);
        let sym_g0 = SymId(6);
        let sym_h = SymId(7);

        let mut ho = HoMeta::default();
        ho.ho_app_by_sym.insert(app1, (s_arr1, s_set, s_set));
        ho.ho_app_by_sym.insert(app2, (s_arr2, s_set, s_arr1));
        ho.arrow_sorts.insert((s_set, s_set), (s_arr1, app1));
        ho.arrow_sorts.insert((s_set, s_arr1), (s_arr2, app2));
        ho.curry_parent.insert(sym_g2, (sym_g1, s_arr1));
        ho.curry_parent.insert(sym_g1, (sym_g0, s_arr2));

        let base_sorts = vec![s_set, s_arr1, s_set, s_set, s_set, s_arr1, s_arr2, s_set];
        let is_original = vec![false, false, true, true, true, true, true, true];
        let mut reg = TestLamReg::new(base_sorts);

        // 1. Miller pattern unification: `F @ X =? g(X, b)` -> `F := λz. g(z, b)`.
        let f_var = VarId::new(0, s_arr1);
        let x_var = VarId::new(1, s_set);
        let lhs_pat = FoTerm::app(app1, [FoTerm::Var(f_var), FoTerm::Var(x_var)]);
        let rhs_pat = FoTerm::app(sym_g2, [FoTerm::Var(x_var), FoTerm::constant(sym_b)]);
        let mut nv = 10u32;
        let mut bud = HoUnifBudget {
            steps_left: 64,
            max_solutions: 4,
            max_depth: 2,
        };
        let sols_pat = ho_pre_unify(
            &lhs_pat,
            &rhs_pat,
            &ho,
            None,
            &is_original,
            &mut reg,
            &mut nv,
            &mut bud,
        );
        assert!(!sols_pat.is_empty(), "Miller pattern F@X =? g(X, b) must solve");
        let (red_pat, _) = beta_reduce_term_with_reg(
            &sols_pat[0].apply_term(&lhs_pat),
            &ho,
            &mut reg,
            None,
            true,
        );
        assert_eq!(red_pat, rhs_pat, "β-reduced Miller solution must equal RHS");

        // 2. Curried right-pairing: `F @ b =? g(a, b)` yields `F := g1(a)` (no λ needed!).
        let lhs_cur = FoTerm::app(app1, [FoTerm::Var(f_var), FoTerm::constant(sym_b)]);
        let rhs_cur = FoTerm::app(sym_g2, [FoTerm::constant(sym_a), FoTerm::constant(sym_b)]);
        let mut bud2 = HoUnifBudget {
            steps_left: 64,
            max_solutions: 4,
            max_depth: 2,
        };
        let sols_cur = ho_pre_unify(
            &lhs_cur,
            &rhs_cur,
            &ho,
            None,
            &is_original,
            &mut reg,
            &mut nv,
            &mut bud2,
        );
        let expected_g1a = FoTerm::app(sym_g1, [FoTerm::constant(sym_a)]);
        assert!(
            sols_cur
                .iter()
                .any(|s| s.apply_term(&FoTerm::Var(f_var)) == expected_g1a),
            "curried right-pairing must bind F := g1(a) on F@b =? g(a, b)"
        );

        // 3. JP Projection: `F @ a =? a` produces identity projection `λz. z` (and/or constant `λz. a`).
        let lhs_proj = FoTerm::app(app1, [FoTerm::Var(f_var), FoTerm::constant(sym_a)]);
        let rhs_proj = FoTerm::constant(sym_a);
        let mut bud3 = HoUnifBudget {
            steps_left: 64,
            max_solutions: 4,
            max_depth: 2,
        };
        let sols_proj = ho_pre_unify(
            &lhs_proj,
            &rhs_proj,
            &ho,
            None,
            &is_original,
            &mut reg,
            &mut nv,
            &mut bud3,
        );
        assert!(
            sols_proj.iter().any(|s| {
                if let FoTerm::App(lsym, _) = s.apply_term(&FoTerm::Var(f_var)) {
                    reg.lookup_dynamic_lam(lsym)
                        .is_some_and(|sp| sp.body == HoLamBody::Bound(0))
                } else {
                    false
                }
            }),
            "JP projection must synthesize λz. z on F@a =? a"
        );

        // 4. JP Rigid-Head Imitation: `F @ a =? h(b)` synthesizes a solution whose β-reduction is `h(b)`.
        let rhs_im = FoTerm::app(sym_h, [FoTerm::constant(sym_b)]);
        let mut bud4 = HoUnifBudget {
            steps_left: 64,
            max_solutions: 4,
            max_depth: 2,
        };
        let sols_im = ho_pre_unify(
            &lhs_proj,
            &rhs_im,
            &ho,
            None,
            &is_original,
            &mut reg,
            &mut nv,
            &mut bud4,
        );
        assert!(
            sols_im.iter().any(|s| {
                let (red, _) = beta_reduce_term_with_reg(
                    &s.apply_term(&lhs_proj),
                    &ho,
                    &mut reg,
                    None,
                    true,
                );
                red == rhs_im
            }),
            "JP imitation must solve F@a =? h(b) with exact β-reduction"
        );
    }
}
