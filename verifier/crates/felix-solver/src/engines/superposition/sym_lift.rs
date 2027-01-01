//! 0-TCB Universal Symmetry Lifting (`StepOrigin::UniversalLift`) for relational CDCL(EUF)
//! solvers (`herbrand.rs`, `epr.rs`, and `avatar.rs` proof trimming).
//!
//! Purely structural (ZERO hardcoded symbol names, pure `std`, `#![forbid(unsafe_code)]`):
//! recognizes purely-relational Skolem-free universal axioms (all terms are `SORT_SET`
//! variables) and lifts short CDCL-learned clauses derived solely from those axioms plus
//! ground distinctness facts `u_a != u_b` (either direct input units or level-0 derived
//! disequalities stripped into `StrippedRelLeaf`) into universally quantified lemmas
//! `∀V_0..V_{p-1}. (⋁ V_a = V_b) ∨ C(V̄)`.
//!
//! Each lifted lemma is proved ONCE at the root via `ForallIntro` + `Cut`, shrinking
//! symmetric Ramsey / coloring proofs from hundreds of thousands of repeated resolution
//! steps down to `p + 1` kernel nodes per `GroundInstance` while also accelerating CDCL
//! search via active in-loop symmetry lifting and symmetric-variable orbit pruning.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use super::avatar::{
    lit_is_pos, lit_var, make_lit, materialize_sat_proof_with, SatClause, SatClauseProof,
};
use super::calculus::{deduplicate_literals, ClauseArena, SatAtom, StepOrigin};
use super::cnf::{CnfStep, InputClauseMeta, InputSource};
use super::term::{ClauseId, FoAtom, FoLit, FoSubst, FoTerm, SymId, VarId, SORT_SET};

const MAX_LIFTED_LEMMAS: usize = 20;
const MAX_INLOOP_SEARCH_LIFTS: usize = 10;
const MAX_CONE_CLAUSES: usize = 256;
const MAX_CONE_STEPS: usize = 750;
const MAX_TOTAL_CONE_STEPS: usize = 6_000;
const MAX_GUARDS_PER_LIFT: usize = 36;
const MAX_CORE_BT_STEPS: usize = 16_384;

#[derive(Clone)]
pub(super) struct LiftedLemma {
    pub(super) cid: ClauseId,
    pub(super) vars: Vec<VarId>,
    pub(super) guard_count: usize,
    pub(super) lits: Vec<FoLit>,
    /// Adjacent variable-index pairs `(i, i + 1)` that are syntactic symmetries of this lemma
    /// (swapping `vars[i] <-> vars[i + 1]` preserves both `guards` and `c_lits`), enabling
    /// canonical strictly-increasing instantiation `binding[i] < binding[i + 1]`.
    pub(super) sym_pairs: Vec<(usize, usize)>,
}

/// Metadata recording that a level-0 simplified arena clause `C'` was obtained from
/// `GroundInstance(parent, subst)` by resolving away positive equality literals `guards`
/// against level-0 unit disequality proofs `u_a != u_b`.
#[derive(Clone)]
pub(super) struct StrippedRelLeaf {
    pub(super) parent: ClauseId,
    pub(super) subst: FoSubst,
    pub(super) guards: Vec<(FoTerm, FoTerm)>,
}

pub(super) struct SymLiftCtx {
    pub(super) relational_parents: HashSet<ClauseId>,
    pub(super) stripped_leaves: HashMap<ClauseId, StrippedRelLeaf>,
    /// Shared level-0 disequality proofs `canon_pair(u, v) -> unit_cid` harvested during
    /// search (`herbrand.rs` / `epr.rs`) and `simplify_core_level0` (`avatar.rs`).
    pub(super) l0_diseq_units: HashMap<(FoTerm, FoTerm), ClauseId>,
    ho_app_syms: HashSet<SymId>,
    prop_true_sym: Option<SymId>,
    max_lifted_lemmas: usize,
    max_cone_steps: usize,
    max_total_cone_steps: usize,
    seen_alpha: HashSet<(Vec<(usize, usize)>, Vec<FoLit>)>,
    pub(super) lifted: Vec<LiftedLemma>,
    pub(super) lift_inner_steps: HashMap<ClauseId, usize>,
    pub(super) total_lifted_cone_steps: usize,
    pub(super) last_scanned: usize,
}

/// Structural relation head abstracting both flat first-order predicates `P(t_0, ..., t_{k-1})`
/// and curried TH0 higher-order predicates `HoApp(...HoApp(p_ground, t_0)..., t_{k-1})`
/// (with or without an outer FOOL `PropTrue(...)` wrapper).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum RelHead {
    Flat(SymId),
    PropTrueHoApp {
        prop_true: SymId,
        head: FoTerm,
        ho_syms: Vec<SymId>,
    },
    PredHoApp {
        head: FoTerm,
        ho_syms: Vec<SymId>,
    },
}

fn extract_rel_atom<'a>(
    atom: &'a FoAtom,
    ho_app_syms: &HashSet<SymId>,
    prop_true_sym: Option<SymId>,
) -> Option<(RelHead, Vec<&'a FoTerm>)> {
    let FoAtom::Pred(p, args) = atom else {
        return None;
    };
    if prop_true_sym == Some(*p) && args.len() == 1 && !ho_app_syms.is_empty() {
        let mut cur = &args[0];
        let mut rev_ho = Vec::new();
        let mut rev_args = Vec::new();
        while let FoTerm::App(hs, hargs) = cur {
            if hargs.len() == 2 && ho_app_syms.contains(hs) {
                rev_ho.push(*hs);
                rev_args.push(&hargs[1]);
                cur = &hargs[0];
            } else {
                break;
            }
        }
        if !rev_ho.is_empty() && cur.is_ground() {
            rev_ho.reverse();
            rev_args.reverse();
            return Some((
                RelHead::PropTrueHoApp {
                    prop_true: *p,
                    head: cur.clone(),
                    ho_syms: rev_ho,
                },
                rev_args,
            ));
        }
    } else if ho_app_syms.contains(p) && args.len() == 2 {
        let mut cur = &args[0];
        let mut rev_ho = vec![*p];
        let mut rev_args = vec![&args[1]];
        while let FoTerm::App(hs, hargs) = cur {
            if hargs.len() == 2 && ho_app_syms.contains(hs) {
                rev_ho.push(*hs);
                rev_args.push(&hargs[1]);
                cur = &hargs[0];
            } else {
                break;
            }
        }
        if cur.is_ground() {
            rev_ho.reverse();
            rev_args.reverse();
            return Some((
                RelHead::PredHoApp {
                    head: cur.clone(),
                    ho_syms: rev_ho,
                },
                rev_args,
            ));
        }
    }
    Some((RelHead::Flat(*p), args.iter().collect()))
}

fn rebuild_rel_atom(rel_head: &RelHead, mut new_args: Vec<FoTerm>) -> FoAtom {
    match rel_head {
        RelHead::Flat(p) => FoAtom::pred(*p, new_args),
        RelHead::PropTrueHoApp {
            prop_true,
            head,
            ho_syms,
        } => {
            let mut acc = head.clone();
            for (&hs, arg) in ho_syms.iter().zip(new_args) {
                acc = FoTerm::app(hs, vec![acc, arg]);
            }
            FoAtom::pred(*prop_true, vec![acc])
        }
        RelHead::PredHoApp { head, ho_syms } => {
            debug_assert!(!ho_syms.is_empty() && ho_syms.len() == new_args.len());
            let last_ho = *ho_syms.last().expect("non-empty PredHoApp ho_syms");
            let last_arg = new_args.pop().expect("non-empty PredHoApp args");
            let mut acc = head.clone();
            for (&hs, arg) in ho_syms[..ho_syms.len() - 1].iter().zip(new_args) {
                acc = FoTerm::app(hs, vec![acc, arg]);
            }
            FoAtom::pred(last_ho, vec![acc, last_arg])
        }
    }
}

#[inline]
pub(super) fn canon_term_pair(a: &FoTerm, b: &FoTerm) -> (FoTerm, FoTerm) {
    if a <= b {
        (a.clone(), b.clone())
    } else {
        (b.clone(), a.clone())
    }
}

fn cnf_step_has_skolem(step: &CnfStep) -> bool {
    match step {
        CnfStep::ExistsRefuteSkolem { .. } | CnfStep::ForallProveSkolem { .. } => true,
        CnfStep::Leaf | CnfStep::GeneralSplitComp { .. } => false,
        CnfStep::GeneralSplitRem { parent_step, .. }
        | CnfStep::Not(parent_step)
        | CnfStep::AndRefuteLeft(parent_step)
        | CnfStep::AndRefuteRight(parent_step)
        | CnfStep::OrProveLeft(parent_step)
        | CnfStep::OrProveRight(parent_step)
        | CnfStep::ImpProveByRefuteAnt(parent_step)
        | CnfStep::ImpProveByProveConcl(parent_step)
        | CnfStep::ForallRefute {
            inner: parent_step, ..
        }
        | CnfStep::ExistsProve {
            inner: parent_step, ..
        }
        | CnfStep::ForallRefuteTerm {
            inner: parent_step, ..
        }
        | CnfStep::BetaEtaConvert {
            inner: parent_step, ..
        }
        | CnfStep::LambdaDefUnpack {
            inner: parent_step, ..
        } => cnf_step_has_skolem(parent_step),
        CnfStep::AndProve(a, b)
        | CnfStep::OrRefute(a, b)
        | CnfStep::ImpRefute(a, b)
        | CnfStep::IffRefuteFwd(a, b)
        | CnfStep::IffRefuteBwd(a, b)
        | CnfStep::IffProve { fwd: a, bwd: b } => {
            cnf_step_has_skolem(a) || cnf_step_has_skolem(b)
        }
    }
}

/// Returns `true` iff `lits` + `meta` is a closed Skolem-free purely-relational universal
/// input clause over `SORT_SET` (every term argument — including curried TH0 `HoApp` predicate
/// spines over ground heads — is a `SORT_SET` variable, zero non-head constants/functions).
pub(super) fn is_purely_relational_universal(
    lits: &[FoLit],
    meta: &InputClauseMeta,
    ho_app_syms: &HashSet<SymId>,
    prop_true_sym: Option<SymId>,
) -> bool {
    if lits.is_empty()
        || !matches!(meta.source, InputSource::Premise(_) | InputSource::Hyp(_))
        || cnf_step_has_skolem(&meta.step)
    {
        return false;
    }
    let mut has_var = false;
    let check_term = |t: &FoTerm, hv: &mut bool| match t {
        FoTerm::Var(v) if v.sort() == SORT_SET => {
            *hv = true;
            true
        }
        _ => false,
    };
    for lit in lits {
        let ok = if let Some((_, rel_args)) =
            extract_rel_atom(&lit.atom, ho_app_syms, prop_true_sym)
        {
            rel_args.iter().all(|a| check_term(a, &mut has_var))
        } else if let FoAtom::Eq(l, r) = &lit.atom {
            check_term(l, &mut has_var) && check_term(r, &mut has_var)
        } else {
            false
        };
        if !ok {
            return false;
        }
    }
    has_var
}

impl SymLiftCtx {
    pub(super) fn new() -> Self {
        Self::with_ho_syms(HashSet::new(), None)
    }

    pub(super) fn with_ho_syms(
        ho_app_syms: HashSet<SymId>,
        prop_true_sym: Option<SymId>,
    ) -> Self {
        Self {
            relational_parents: HashSet::new(),
            stripped_leaves: HashMap::new(),
            l0_diseq_units: HashMap::new(),
            ho_app_syms,
            prop_true_sym,
            max_lifted_lemmas: MAX_LIFTED_LEMMAS,
            max_cone_steps: MAX_CONE_STEPS,
            max_total_cone_steps: MAX_TOTAL_CONE_STEPS,
            seen_alpha: HashSet::new(),
            lifted: Vec::new(),
            lift_inner_steps: HashMap::new(),
            total_lifted_cone_steps: 0,
            last_scanned: 0,
        }
    }

    #[inline]
    pub(super) fn ho_app_syms(&self) -> &HashSet<SymId> {
        &self.ho_app_syms
    }

    #[inline]
    pub(super) fn prop_true_sym(&self) -> Option<SymId> {
        self.prop_true_sym
    }

    /// Scale symmetry-lifting budgets for very deep CDCL refutations (`orig_steps > 3_000`)
    /// so multi-round Ramsey/Herbrand proofs have enough room for layered Lift-of-Lift lemmas.
    pub(super) fn enable_deep_limits(&mut self) {
        self.max_lifted_lemmas = self.max_lifted_lemmas.max(48);
        self.max_cone_steps = self.max_cone_steps.max(1_500);
        self.max_total_cone_steps = self.max_total_cone_steps.max(18_000);
    }

    /// Scan `arena` for purely-relational Skolem-free universal input clauses.
    pub(super) fn from_arena(arena: &ClauseArena) -> Self {
        let mut ctx = Self::new();
        for idx in 0..arena.len() {
            let cid = ClauseId(idx as u32);
            let cl = arena.get(cid);
            if let StepOrigin::Input(meta) = &cl.origin {
                if is_purely_relational_universal(
                    &cl.lits,
                    meta,
                    &ctx.ho_app_syms,
                    ctx.prop_true_sym,
                ) {
                    ctx.relational_parents.insert(cid);
                }
            }
        }
        ctx
    }

    #[inline]
    pub(super) fn is_active(&self) -> bool {
        !self.relational_parents.is_empty()
    }

    pub(super) fn register_relational(&mut self, cid: ClauseId) {
        self.relational_parents.insert(cid);
    }

    #[inline]
    pub(super) fn can_lift_more(&self) -> bool {
        self.lifted.len() < self.max_lifted_lemmas
            && self.total_lifted_cone_steps < self.max_total_cone_steps
    }

    #[inline]
    pub(super) fn can_lift_in_search(&self) -> bool {
        self.lifted.len() < MAX_INLOOP_SEARCH_LIFTS
    }

    /// Resolve an arena clause to `(parent_cid, subst, guards)` if it is a direct or
    /// level-0-stripped `GroundInstance` of a relational parent (or `UniversalLift`).
    pub(super) fn resolve_relational_leaf(
        &self,
        arena: &ClauseArena,
        cid: ClauseId,
    ) -> Option<(ClauseId, FoSubst, Vec<(FoTerm, FoTerm)>)> {
        if let Some(info) = self.stripped_leaves.get(&cid) {
            if self.relational_parents.contains(&info.parent) {
                return Some((info.parent, info.subst.clone(), info.guards.clone()));
            }
            return None;
        }
        let (parent, subst) = unwrap_ground_instance(arena, cid)?;
        if self.relational_parents.contains(&parent) {
            Some((parent, subst.clone(), Vec::new()))
        } else {
            None
        }
    }

    /// Return the `UniversalLift` parent `ClauseId` behind an arena clause (unwrapping
    /// `stripped_leaves` and `DedupLit`).
    pub(super) fn lift_parent_of(&self, arena: &ClauseArena, mut cid: ClauseId) -> Option<ClauseId> {
        if let Some(info) = self.stripped_leaves.get(&cid) {
            if matches!(arena.get(info.parent).origin, StepOrigin::UniversalLift { .. }) {
                return Some(info.parent);
            }
            return None;
        }
        for _ in 0..8 {
            match &arena.get(cid).origin {
                StepOrigin::DedupLit { parent, .. } => cid = *parent,
                StepOrigin::GroundInstance { parent, .. }
                | StepOrigin::DirectGuardStrip { parent, .. } => {
                    if matches!(arena.get(*parent).origin, StepOrigin::UniversalLift { .. }) {
                        return Some(*parent);
                    }
                    return None;
                }
                _ => return None,
            }
        }
        None
    }
}

fn unit_diseq_pair(cl: &SatClause, var_atoms: &[FoAtom]) -> Option<(FoTerm, FoTerm)> {
    if cl.lits.len() != 1 || lit_is_pos(cl.lits[0]) {
        return None;
    }
    let atom = var_atoms.get(lit_var(cl.lits[0]))?;
    if let FoAtom::Eq(l, r) = atom {
        if l != r {
            return Some((l.clone(), r.clone()));
        }
    }
    None
}

pub(super) fn unwrap_ground_instance(
    arena: &ClauseArena,
    mut cid: ClauseId,
) -> Option<(ClauseId, &FoSubst)> {
    for _ in 0..8 {
        match &arena.get(cid).origin {
            StepOrigin::DedupLit { parent, .. } => cid = *parent,
            StepOrigin::GroundInstance { parent, subst } => return Some((*parent, subst)),
            _ => return None,
        }
    }
    None
}

/// Verify that a lifted pure-variable `GroundEufLemma` (`Var(0..n_vars)` only) is a valid
/// ground EUF tautology (equality transitivity/reflexivity or predicate/curried-`HoApp`
/// congruence) and NOT a collapsed function-congruence lemma like
/// `z != s(z) | s(z) = s(s(z)) -> V0 != V1 | V1 = V2`.
fn is_pure_var_euf_tautology(
    lits: &[FoLit],
    n_vars: usize,
    ho_app_syms: &HashSet<SymId>,
    prop_true_sym: Option<SymId>,
) -> bool {
    let mut parent: Vec<usize> = (0..n_vars).collect();
    fn find(p: &mut [usize], mut x: usize) -> usize {
        while p[x] != x {
            p[x] = p[p[x]];
            x = p[x];
        }
        x
    }
    let mut pos_eqs: Vec<(usize, usize)> = Vec::new();
    let mut pos_preds: Vec<(RelHead, Vec<usize>)> = Vec::new();
    let mut neg_preds: Vec<(RelHead, Vec<usize>)> = Vec::new();
    for lit in lits {
        if let Some((rel_head, rel_args)) =
            extract_rel_atom(&lit.atom, ho_app_syms, prop_true_sym)
        {
            let mut vs = Vec::with_capacity(rel_args.len());
            for a in rel_args {
                let FoTerm::Var(v) = a else {
                    return false;
                };
                if v.sort() != SORT_SET {
                    return false;
                }
                let iv = v.index() as usize;
                if iv >= n_vars {
                    return false;
                }
                vs.push(iv);
            }
            if lit.positive {
                pos_preds.push((rel_head, vs));
            } else {
                neg_preds.push((rel_head, vs));
            }
        } else if let FoAtom::Eq(FoTerm::Var(va), FoTerm::Var(vb)) = &lit.atom {
            if va.sort() != SORT_SET || vb.sort() != SORT_SET {
                return false;
            }
            let ia = va.index() as usize;
            let ib = vb.index() as usize;
            if ia >= n_vars || ib >= n_vars {
                return false;
            }
            if lit.positive {
                pos_eqs.push((ia, ib));
            } else {
                let ra = find(&mut parent, ia);
                let rb = find(&mut parent, ib);
                if ra != rb {
                    parent[rb] = ra;
                }
            }
        } else {
            return false;
        }
    }
    for (a, b) in pos_eqs {
        if find(&mut parent, a) == find(&mut parent, b) {
            return true;
        }
    }
    for (ps, pa) in &pos_preds {
        for (ns, na) in &neg_preds {
            if ps == ns
                && pa.len() == na.len()
                && pa
                    .iter()
                    .zip(na.iter())
                    .all(|(&x, &y)| find(&mut parent, x) == find(&mut parent, y))
            {
                return true;
            }
        }
    }
    false
}

impl SymLiftCtx {
    /// Preview the effective literals of a ground instance AFTER stripping any level-0
    /// disequality guards `+(u = v)` present in `self.l0_diseq_units` — zero arena mutation
    /// and zero `HashMap` cloning, allowing `herbrand.rs`/`epr.rs` to intern & deduplicate
    /// before allocating into `arena`!
    pub(super) fn preview_stripped_lits(
        &self,
        parent_cid: ClauseId,
        raw_g_lits: &[FoLit],
    ) -> Vec<FoLit> {
        if self.l0_diseq_units.is_empty() || !self.relational_parents.contains(&parent_cid) {
            return raw_g_lits.to_vec();
        }
        let mut kept = Vec::with_capacity(raw_g_lits.len());
        for lit in raw_g_lits {
            if lit.positive {
                if let FoAtom::Eq(l, r) = &lit.atom {
                    if l != r && self.l0_diseq_units.contains_key(&canon_term_pair(l, r)) {
                        continue;
                    }
                }
            }
            kept.push(lit.clone());
        }
        kept
    }

    /// Allocate `GroundInstance(parent_cid, subst)` (or `DirectGuardStrip` directly when
    /// `parent_cid` is a `UniversalLift` whose exact leading guards are in `l0_diseq_units`)
    /// in `arena`, registering `StrippedRelLeaf` in `self.stripped_leaves` (zero `HashMap` cloning!).
    pub(super) fn alloc_ground_instance_stripped(
        &mut self,
        parent_cid: ClauseId,
        dist: u8,
        subst: FoSubst,
        g_lits: Vec<FoLit>,
        arena: &mut ClauseArena,
    ) -> ClauseId {
        // Fast path: direct guard stripping for `UniversalLift` parents (saves ~3x kernel nodes
        // compared to `GroundInstance` + `SatChain` re-currying!).
        if !self.l0_diseq_units.is_empty() {
            if let StepOrigin::UniversalLift { guard_count, .. } = arena.get(parent_cid).origin {
                if guard_count > 0 && g_lits.len() >= guard_count {
                    let mut guard_units = Vec::with_capacity(guard_count);
                    let mut guards = Vec::with_capacity(guard_count);
                    let mut seen_pairs: BTreeSet<(FoTerm, FoTerm)> = BTreeSet::new();
                    let mut direct_ok = true;
                    for glit in &g_lits[..guard_count] {
                        if glit.positive {
                            if let FoAtom::Eq(l, r) = &glit.atom {
                                if l != r {
                                    let pair = canon_term_pair(l, r);
                                    if let Some(&u_cid) = self.l0_diseq_units.get(&pair) {
                                        guard_units.push(u_cid);
                                        if seen_pairs.insert(pair.clone()) {
                                            guards.push(pair);
                                        }
                                        continue;
                                    }
                                }
                            }
                        }
                        direct_ok = false;
                        break;
                    }
                    // Only take the single-step `DirectGuardStrip` shortcut if no body literal
                    // ALSO needs level-0 guard stripping.
                    if direct_ok {
                        let body_has_l0_guard = g_lits[guard_count..].iter().any(|lit| {
                            lit.positive
                                && matches!(
                                    &lit.atom,
                                    FoAtom::Eq(l, r)
                                        if l != r
                                            && self
                                                .l0_diseq_units
                                                .contains_key(&canon_term_pair(l, r))
                                )
                        });
                        if !body_has_l0_guard {
                            let body_lits = g_lits[guard_count..].to_vec();
                            let raw = arena.alloc(
                                body_lits,
                                StepOrigin::DirectGuardStrip {
                                    parent: parent_cid,
                                    subst: subst.clone(),
                                    guard_units,
                                },
                                0,
                                dist,
                            );
                            let final_cid = deduplicate_literals(raw, arena);
                            self.stripped_leaves.insert(
                                final_cid,
                                StrippedRelLeaf {
                                    parent: parent_cid,
                                    subst,
                                    guards,
                                },
                            );
                            return final_cid;
                        }
                    }
                }
            }
        }
        let raw = arena.alloc(
            g_lits,
            StepOrigin::GroundInstance {
                parent: parent_cid,
                subst: subst.clone(),
            },
            0,
            dist,
        );
        let dedup = deduplicate_literals(raw, arena);
        if self.l0_diseq_units.is_empty() || !self.relational_parents.contains(&parent_cid) {
            return dedup;
        }
        let dedup_lits = arena.get(dedup).lits.clone();
        let mut kept_len = 0usize;
        let mut steps: Vec<(usize, ClauseId)> = Vec::new();
        let mut guards: Vec<(FoTerm, FoTerm)> = Vec::new();
        let mut seen_pairs: BTreeSet<(FoTerm, FoTerm)> = BTreeSet::new();
        for lit in &dedup_lits {
            if lit.positive {
                if let FoAtom::Eq(l, r) = &lit.atom {
                    if l != r {
                        let pair = canon_term_pair(l, r);
                        if let Some(&u_cid) = self.l0_diseq_units.get(&pair) {
                            if seen_pairs.insert(pair.clone()) {
                                guards.push(pair);
                                steps.push((0usize, u_cid));
                            }
                            continue;
                        }
                    }
                }
            }
            kept_len += 1;
        }
        if steps.is_empty() {
            return dedup;
        }
        let mut cur_cid = dedup;
        let mut cur_lits = dedup_lits;
        for chunk in steps.chunks(32) {
            let killed: BTreeSet<FoAtom> = chunk
                .iter()
                .map(|&(_, uc)| arena.get(uc).lits[0].atom.canonical_eq_key())
                .collect();
            cur_lits.retain(|l| !(l.positive && killed.contains(&l.atom.canonical_eq_key())));
            cur_cid = arena.alloc(
                cur_lits.clone(),
                StepOrigin::SatChain {
                    conflict: cur_cid,
                    steps: chunk.to_vec(),
                },
                0,
                dist,
            );
        }
        if cur_lits.len() != kept_len {
            return dedup;
        }
        self.stripped_leaves.insert(
            cur_cid,
            StrippedRelLeaf {
                parent: parent_cid,
                subst,
                guards,
            },
        );
        cur_cid
    }
}

fn lift_atom_with_map(
    atom: &FoAtom,
    term_to_vidx: &HashMap<FoTerm, usize>,
    ho_app_syms: &HashSet<SymId>,
    prop_true_sym: Option<SymId>,
) -> Option<FoAtom> {
    if let Some((rel_head, rel_args)) = extract_rel_atom(atom, ho_app_syms, prop_true_sym) {
        let mut nargs = Vec::with_capacity(rel_args.len());
        for a in rel_args {
            let &vi = term_to_vidx.get(a)?;
            nargs.push(FoTerm::Var(VarId::new(vi as u32, SORT_SET)));
        }
        return Some(rebuild_rel_atom(&rel_head, nargs));
    }
    match atom {
        FoAtom::Eq(l, r) => {
            let &il = term_to_vidx.get(l)?;
            let &ir = term_to_vidx.get(r)?;
            Some(FoAtom::Eq(
                FoTerm::Var(VarId::new(il as u32, SORT_SET)),
                FoTerm::Var(VarId::new(ir as u32, SORT_SET)),
            ))
        }
        FoAtom::Pred(..) => None,
    }
}

fn intern_atom_vertices(
    atom: &FoAtom,
    term_to_vidx: &mut HashMap<FoTerm, usize>,
    vidx_terms: &mut Vec<FoTerm>,
    max_vars: usize,
    ho_app_syms: &HashSet<SymId>,
    prop_true_sym: Option<SymId>,
) -> bool {
    let mut intern = |t: &FoTerm| -> bool {
        if !t.is_ground() {
            return false;
        }
        if term_to_vidx.contains_key(t) {
            return true;
        }
        if vidx_terms.len() >= max_vars {
            return false;
        }
        let id = vidx_terms.len();
        vidx_terms.push(t.clone());
        term_to_vidx.insert(t.clone(), id);
        true
    };
    if let Some((_, rel_args)) = extract_rel_atom(atom, ho_app_syms, prop_true_sym) {
        return rel_args.into_iter().all(&mut intern);
    }
    match atom {
        FoAtom::Eq(l, r) => intern(l) && intern(r),
        FoAtom::Pred(..) => false,
    }
}

/// Compute a hub-first canonical variable remapping `old_vidx -> new_vidx` (highest-degree
/// variables first, equal-role symmetric variables adjacent!) plus canonical `(guards, c_lits)`.
fn canonicalize_vars_and_key(
    n_vars: usize,
    guards: &[(usize, usize)],
    c_lits: &[FoLit],
    ho_app_syms: &HashSet<SymId>,
    prop_true_sym: Option<SymId>,
) -> (Vec<usize>, (Vec<(usize, usize)>, Vec<FoLit>)) {
    let mut sigs: Vec<(usize, Vec<(bool, Option<RelHead>, usize)>, usize)> = (0..n_vars)
        .map(|v| (0usize, Vec::new(), v))
        .collect();
    for lit in c_lits {
        if let Some((rel_head, rel_args)) =
            extract_rel_atom(&lit.atom, ho_app_syms, prop_true_sym)
        {
            for (pos, a) in rel_args.iter().enumerate() {
                if let FoTerm::Var(v) = a {
                    let vi = v.index() as usize;
                    sigs[vi].0 += 1;
                    sigs[vi].1.push((lit.positive, Some(rel_head.clone()), pos));
                }
            }
        } else if let FoAtom::Eq(l, r) = &lit.atom {
            for a in [l, r] {
                if let FoTerm::Var(v) = a {
                    let vi = v.index() as usize;
                    sigs[vi].0 += 1;
                    sigs[vi].1.push((lit.positive, None, 0));
                }
            }
        }
    }
    for (_, s, _) in &mut sigs {
        s.sort_unstable();
    }
    // Descending occurrence count places hub variables at `Var(0)` (bound FIRST during
    // instantiation!) and groups symmetric variables with identical roles adjacently!
    sigs.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
    let mut remap = vec![0usize; n_vars];
    for (new_i, &(_, _, old_i)) in sigs.iter().enumerate() {
        remap[old_i] = new_i;
    }
    let cg = remap_guards(guards, &remap);
    let cl = remap_lits(c_lits, &remap, ho_app_syms, prop_true_sym);
    (remap, (cg, cl))
}

fn remap_guards(guards: &[(usize, usize)], remap: &[usize]) -> Vec<(usize, usize)> {
    let mut cg: Vec<(usize, usize)> = guards
        .iter()
        .map(|&(a, b)| {
            let (na, nb) = (remap[a], remap[b]);
            if na <= nb { (na, nb) } else { (nb, na) }
        })
        .collect();
    cg.sort_unstable();
    cg.dedup();
    cg
}

fn remap_lits(
    lits: &[FoLit],
    remap: &[usize],
    ho_app_syms: &HashSet<SymId>,
    prop_true_sym: Option<SymId>,
) -> Vec<FoLit> {
    let mut cl: Vec<FoLit> = lits
        .iter()
        .map(|lit| {
            let atom = if let Some((rel_head, rel_args)) =
                extract_rel_atom(&lit.atom, ho_app_syms, prop_true_sym)
            {
                let remapped_args = rel_args
                    .into_iter()
                    .map(|a| match a {
                        FoTerm::Var(v) => {
                            FoTerm::Var(VarId::new(remap[v.index() as usize] as u32, SORT_SET))
                        }
                        other => other.clone(),
                    })
                    .collect();
                rebuild_rel_atom(&rel_head, remapped_args)
            } else if let FoAtom::Eq(l, r) = &lit.atom {
                let rl = match l {
                    FoTerm::Var(v) => {
                        FoTerm::Var(VarId::new(remap[v.index() as usize] as u32, SORT_SET))
                    }
                    other => other.clone(),
                };
                let rr = match r {
                    FoTerm::Var(v) => {
                        FoTerm::Var(VarId::new(remap[v.index() as usize] as u32, SORT_SET))
                    }
                    other => other.clone(),
                };
                FoAtom::Eq(rl, rr).canonical_eq_key()
            } else {
                lit.atom.clone()
            };
            FoLit {
                positive: lit.positive,
                atom,
            }
        })
        .collect();
    cl.sort();
    cl
}

/// Detect adjacent variable indices `(i, i + 1)` whose swap is a syntactic automorphism of
/// `(guards, c_lits)`, allowing `binding[i] < binding[i + 1]` during tuple enumeration.
fn compute_adjacent_sym_pairs(
    n_vars: usize,
    guards: &[(usize, usize)],
    c_lits: &[FoLit],
    ho_app_syms: &HashSet<SymId>,
    prop_true_sym: Option<SymId>,
) -> Vec<(usize, usize)> {
    if n_vars < 2 {
        return Vec::new();
    }
    let id: Vec<usize> = (0..n_vars).collect();
    let base_g = remap_guards(guards, &id);
    let base_c = remap_lits(c_lits, &id, ho_app_syms, prop_true_sym);
    let mut pairs = Vec::new();
    for i in 0..(n_vars - 1) {
        let mut swap = id.clone();
        swap.swap(i, i + 1);
        if remap_guards(guards, &swap) == base_g
            && remap_lits(c_lits, &swap, ho_app_syms, prop_true_sym) == base_c
        {
            pairs.push((i, i + 1));
        }
    }
    pairs
}

struct LiftAnalysis {
    sat_cid: usize,
    derived_steps: usize,
    total_cone_steps: usize,
    term_to_vidx: HashMap<FoTerm, usize>,
    vidx_terms: Vec<FoTerm>,
    guards: Vec<(usize, usize)>,
    guard_leaves: Vec<(usize, usize, usize)>,
    rel_leaves: Vec<(usize, ClauseId, FoSubst, Vec<(usize, usize)>)>,
    euf_leaves: Vec<(usize, ClauseId)>,
    visited: Vec<usize>,
    alpha_key: (Vec<(usize, usize)>, Vec<FoLit>),
}

impl SymLiftCtx {
    #[allow(clippy::too_many_arguments)]
    fn inspect_candidate(
        &self,
        sat_cid: usize,
        clauses: &[SatClause],
        var_atoms: &[FoAtom],
        arena: &ClauseArena,
        max_vars: usize,
        max_lits: usize,
        min_derived: usize,
        extra_var_slack: usize,
    ) -> Option<LiftAnalysis> {
        let target = clauses.get(sat_cid)?;
        if !matches!(target.proof, SatClauseProof::Derived(_))
            || !(1..=max_lits).contains(&target.lits.len())
        {
            return None;
        }
        let mut term_to_vidx: HashMap<FoTerm, usize> = HashMap::new();
        let mut vidx_terms: Vec<FoTerm> = Vec::new();
        for &l in &target.lits {
            let atom = var_atoms.get(lit_var(l))?;
            if !intern_atom_vertices(
                atom,
                &mut term_to_vidx,
                &mut vidx_terms,
                max_vars,
                &self.ho_app_syms,
                self.prop_true_sym,
            ) {
                return None;
            }
        }
        let target_vcount = vidx_terms.len();
        if target_vcount < 2 {
            return None;
        }

        let mut visited_set: HashSet<usize> = HashSet::new();
        let mut visited: Vec<usize> = Vec::new();
        let mut stack: Vec<usize> = vec![sat_cid];
        let mut derived_steps = 0usize;
        let mut derived_chain_steps = 0usize;
        let mut total_cone_steps = 0usize;
        let mut guard_leaves: Vec<(usize, usize, usize)> = Vec::new();
        let mut rel_leaves: Vec<(usize, ClauseId, FoSubst, Vec<(usize, usize)>)> = Vec::new();
        let mut euf_leaves: Vec<(usize, ClauseId)> = Vec::new();
        let mut raw_guards: Vec<(usize, usize)> = Vec::new();

        while let Some(scid) = stack.pop() {
            if !visited_set.insert(scid) {
                continue;
            }
            if visited.len() >= MAX_CONE_CLAUSES {
                return None;
            }
            visited.push(scid);
            let cl = clauses.get(scid)?;
            if scid != sat_cid {
                if let Some((u, v)) = unit_diseq_pair(cl, var_atoms) {
                    if !intern_atom_vertices(
                        &FoAtom::Eq(u.clone(), v.clone()),
                        &mut term_to_vidx,
                        &mut vidx_terms,
                        max_vars,
                        &self.ho_app_syms,
                        self.prop_true_sym,
                    ) {
                        return None;
                    }
                    let ia = term_to_vidx[&u];
                    let ib = term_to_vidx[&v];
                    if ia == ib {
                        return None;
                    }
                    guard_leaves.push((scid, ia, ib));
                    raw_guards.push(if ia < ib { (ia, ib) } else { (ib, ia) });
                    continue;
                }
            }
            match &cl.proof {
                SatClauseProof::Derived(chain) => {
                    derived_steps += 1;
                    derived_chain_steps = derived_chain_steps.saturating_add(chain.len());
                    total_cone_steps = total_cone_steps.saturating_add(chain.len());
                    if total_cone_steps > self.max_cone_steps {
                        return None;
                    }
                    for &l in &cl.lits {
                        let atom = var_atoms.get(lit_var(l))?;
                        if !intern_atom_vertices(
                            atom,
                            &mut term_to_vidx,
                            &mut vidx_terms,
                            max_vars,
                            &self.ho_app_syms,
                            self.prop_true_sym,
                        ) {
                            return None;
                        }
                    }
                    for &(_, pid) in chain {
                        if pid >= scid {
                            return None;
                        }
                        if !visited_set.contains(&pid) {
                            stack.push(pid);
                        }
                    }
                }
                SatClauseProof::Input(arena_cid) => {
                    let (parent, subst, stripped_guards) =
                        self.resolve_relational_leaf(arena, *arena_cid)?;
                    let mut pvars = BTreeSet::new();
                    for l in &arena.get(parent).lits {
                        l.collect_vars(&mut pvars);
                    }
                    for v in pvars {
                        let t = subst.apply_term(&FoTerm::Var(v));
                        if !t.is_ground() {
                            return None;
                        }
                        if !term_to_vidx.contains_key(&t) {
                            if vidx_terms.len() >= max_vars {
                                return None;
                            }
                            let id = vidx_terms.len();
                            vidx_terms.push(t.clone());
                            term_to_vidx.insert(t, id);
                        }
                    }
                    let mut leaf_guard_vidxs = Vec::with_capacity(stripped_guards.len());
                    for (gu, gv) in &stripped_guards {
                        if !intern_atom_vertices(
                            &FoAtom::Eq(gu.clone(), gv.clone()),
                            &mut term_to_vidx,
                            &mut vidx_terms,
                            max_vars,
                            &self.ho_app_syms,
                            self.prop_true_sym,
                        ) {
                            return None;
                        }
                        let ia = term_to_vidx[gu];
                        let ib = term_to_vidx[gv];
                        if ia == ib {
                            return None;
                        }
                        let pair = if ia < ib { (ia, ib) } else { (ib, ia) };
                        leaf_guard_vidxs.push(pair);
                        raw_guards.push(pair);
                    }
                    total_cone_steps = total_cone_steps.saturating_add(leaf_guard_vidxs.len());
                    if total_cone_steps > self.max_cone_steps {
                        return None;
                    }
                    for &l in &cl.lits {
                        let atom = var_atoms.get(lit_var(l))?;
                        if !intern_atom_vertices(
                            atom,
                            &mut term_to_vidx,
                            &mut vidx_terms,
                            max_vars,
                            &self.ho_app_syms,
                            self.prop_true_sym,
                        ) {
                            return None;
                        }
                    }
                    rel_leaves.push((scid, parent, subst, leaf_guard_vidxs));
                }
                SatClauseProof::EufLemma(arena_cid) => {
                    let ecl = arena.get(*arena_cid);
                    if ecl.lits.is_empty() {
                        return None;
                    }
                    for l in &ecl.lits {
                        if !intern_atom_vertices(
                            &l.atom,
                            &mut term_to_vidx,
                            &mut vidx_terms,
                            max_vars,
                            &self.ho_app_syms,
                            self.prop_true_sym,
                        ) {
                            return None;
                        }
                    }
                    euf_leaves.push((scid, *arena_cid));
                }
            }
        }

        if rel_leaves.is_empty()
            || (derived_steps < min_derived && derived_chain_steps < 6)
            || vidx_terms.len() > target_vcount.saturating_add(extra_var_slack)
        {
            return None;
        }
        raw_guards.sort_unstable();
        raw_guards.dedup();
        if raw_guards.len() > MAX_GUARDS_PER_LIFT {
            return None;
        }

        let raw_c_lits: Vec<FoLit> = target
            .lits
            .iter()
            .map(|&l| {
                let atom = lift_atom_with_map(
                    &var_atoms[lit_var(l)],
                    &term_to_vidx,
                    &self.ho_app_syms,
                    self.prop_true_sym,
                )?;
                Some(FoLit {
                    positive: lit_is_pos(l),
                    atom,
                })
            })
            .collect::<Option<Vec<_>>>()?;

        // Remap variable indices into hub-first canonical order so `Var(0)` is the hub
        // and symmetric variables are adjacent for orbit-pruned instantiation!
        let (remap, alpha_key) = canonicalize_vars_and_key(
            vidx_terms.len(),
            &raw_guards,
            &raw_c_lits,
            &self.ho_app_syms,
            self.prop_true_sym,
        );
        if self.seen_alpha.contains(&alpha_key) {
            return None;
        }
        let mut new_vidx_terms = vec![FoTerm::Var(VarId::new(0, SORT_SET)); vidx_terms.len()];
        let mut new_term_to_vidx = HashMap::with_capacity(term_to_vidx.len());
        for (old_i, t) in vidx_terms.into_iter().enumerate() {
            let ni = remap[old_i];
            new_term_to_vidx.insert(t.clone(), ni);
            new_vidx_terms[ni] = t;
        }
        let guards = alpha_key.0.clone();
        let guard_leaves = guard_leaves
            .into_iter()
            .map(|(scid, a, b)| (scid, remap[a], remap[b]))
            .collect();
        let rel_leaves = rel_leaves
            .into_iter()
            .map(|(scid, parent, subst, lgs)| {
                let mut nlgs: Vec<(usize, usize)> = lgs
                    .into_iter()
                    .map(|(a, b)| {
                        let (na, nb) = (remap[a], remap[b]);
                        if na < nb { (na, nb) } else { (nb, na) }
                    })
                    .collect();
                nlgs.sort_unstable();
                nlgs.dedup();
                (scid, parent, subst, nlgs)
            })
            .collect();

        Some(LiftAnalysis {
            sat_cid,
            derived_steps,
            total_cone_steps,
            term_to_vidx: new_term_to_vidx,
            vidx_terms: new_vidx_terms,
            guards,
            guard_leaves,
            rel_leaves,
            euf_leaves,
            visited,
            alpha_key,
        })
    }

    fn materialize_analysis(
        &mut self,
        an: LiftAnalysis,
        clauses: &[SatClause],
        var_atoms: &[FoAtom],
        max_arena: usize,
        arena: &mut ClauseArena,
    ) -> Option<LiftedLemma> {
        if self.lifted.len() >= self.max_lifted_lemmas
            || self.total_lifted_cone_steps.saturating_add(an.total_cone_steps)
                > self.max_total_cone_steps
            || arena.len().saturating_add(an.visited.len() * 2 + 64) >= max_arena
            || self.seen_alpha.contains(&an.alpha_key)
        {
            return None;
        }
        let mut lifted_atoms: HashMap<usize, SatAtom> = HashMap::new();
        for &scid in &an.visited {
            let cl = clauses.get(scid)?;
            for &l in &cl.lits {
                let v = lit_var(l);
                if let std::collections::hash_map::Entry::Vacant(e) = lifted_atoms.entry(v) {
                    let la = lift_atom_with_map(
                        var_atoms.get(v)?,
                        &an.term_to_vidx,
                        &self.ho_app_syms,
                        self.prop_true_sym,
                    )?;
                    e.insert(SatAtom::Ground(la));
                }
            }
            if let SatClauseProof::Derived(chain) = &cl.proof {
                for &(piv, _) in chain {
                    if let std::collections::hash_map::Entry::Vacant(e) = lifted_atoms.entry(piv) {
                        let la = lift_atom_with_map(
                            var_atoms.get(piv)?,
                            &an.term_to_vidx,
                            &self.ho_app_syms,
                            self.prop_true_sym,
                        )?;
                        e.insert(SatAtom::Ground(la));
                    }
                }
            }
        }

        let mark = arena.len();
        let mut memo: HashMap<usize, ClauseId> = HashMap::new();
        let mut guard_assume_cids: Vec<Option<ClauseId>> = vec![None; an.guards.len()];
        let get_guard_assume = |g_idx: usize,
                                guards: &[(usize, usize)],
                                cache: &mut [Option<ClauseId>],
                                arena: &mut ClauseArena|
         -> ClauseId {
            if let Some(cid) = cache[g_idx] {
                return cid;
            }
            let (a, b) = guards[g_idx];
            let cid = arena.alloc(
                vec![FoLit {
                    positive: false,
                    atom: FoAtom::Eq(
                        FoTerm::Var(VarId::new(a as u32, SORT_SET)),
                        FoTerm::Var(VarId::new(b as u32, SORT_SET)),
                    ),
                }],
                StepOrigin::LiftGuardAssume {
                    guard_lit_idx: g_idx,
                },
                0,
                0,
            );
            cache[g_idx] = Some(cid);
            cid
        };

        // 1. Direct unit guard leaves -> `StepOrigin::LiftGuardAssume { guard_lit_idx }`.
        for &(scid, ia, ib) in &an.guard_leaves {
            let pair = if ia < ib { (ia, ib) } else { (ib, ia) };
            let Some(guard_lit_idx) = an.guards.iter().position(|&g| g == pair) else {
                arena.truncate(mark);
                return None;
            };
            let orig_lit = clauses[scid].lits[0];
            let Some(SatAtom::Ground(lifted_eq)) = lifted_atoms.get(&lit_var(orig_lit)) else {
                arena.truncate(mark);
                return None;
            };
            let cid = arena.alloc(
                vec![FoLit {
                    positive: false,
                    atom: lifted_eq.clone(),
                }],
                StepOrigin::LiftGuardAssume { guard_lit_idx },
                0,
                0,
            );
            memo.insert(scid, cid);
        }

        // 2. Relational leaves (direct OR level-0-stripped) -> lifted `GroundInstance`
        //    (+ optional `SatChain` resolving stripped guards against `LiftGuardAssume`!).
        for (scid, parent, orig_subst, leaf_guards) in &an.rel_leaves {
            let mut lifted_subst = FoSubst::new();
            let mut pvars = BTreeSet::new();
            for l in &arena.get(*parent).lits {
                l.collect_vars(&mut pvars);
            }
            for v in pvars {
                let gt = orig_subst.apply_term(&FoTerm::Var(v));
                let Some(&vi) = an.term_to_vidx.get(&gt) else {
                    arena.truncate(mark);
                    return None;
                };
                lifted_subst.bind(v, FoTerm::Var(VarId::new(vi as u32, SORT_SET)));
            }
            let lifted_raw_lits: Vec<FoLit> = arena
                .get(*parent)
                .lits
                .iter()
                .map(|l| lifted_subst.apply_lit(l))
                .collect();
            // Nested Lift-of-Lift fast path: when `parent` is a `UniversalLift` whose exact
            // leading guards match `leaf_guards` with no extra body stripping, emit a single
            // `StepOrigin::DirectGuardStrip` directly!
            let direct_nested_cid = if !leaf_guards.is_empty() {
                if let StepOrigin::UniversalLift { guard_count, .. } = arena.get(*parent).origin {
                    if guard_count > 0 && lifted_raw_lits.len() >= guard_count {
                        let guard_set: BTreeSet<(usize, usize)> =
                            leaf_guards.iter().copied().collect();
                        let mut guard_units = Vec::with_capacity(guard_count);
                        let mut ok = true;
                        for glit in &lifted_raw_lits[..guard_count] {
                            if glit.positive {
                                if let FoAtom::Eq(FoTerm::Var(va), FoTerm::Var(vb)) = &glit.atom {
                                    let ia = va.index() as usize;
                                    let ib = vb.index() as usize;
                                    let pair = if ia < ib { (ia, ib) } else { (ib, ia) };
                                    if guard_set.contains(&pair) {
                                        if let Some(g_idx) = an.guards.iter().position(|&g| g == pair)
                                        {
                                            guard_units.push(get_guard_assume(
                                                g_idx,
                                                &an.guards,
                                                &mut guard_assume_cids,
                                                arena,
                                            ));
                                            continue;
                                        }
                                    }
                                }
                            }
                            ok = false;
                            break;
                        }
                        if ok {
                            let body_has_guard = lifted_raw_lits[guard_count..].iter().any(|lit| {
                                lit.positive
                                    && matches!(
                                        &lit.atom,
                                        FoAtom::Eq(FoTerm::Var(va), FoTerm::Var(vb))
                                            if {
                                                let ia = va.index() as usize;
                                                let ib = vb.index() as usize;
                                                guard_set.contains(&if ia < ib { (ia, ib) } else { (ib, ia) })
                                            }
                                    )
                            });
                            if !body_has_guard {
                                let raw_d = arena.alloc(
                                    lifted_raw_lits[guard_count..].to_vec(),
                                    StepOrigin::DirectGuardStrip {
                                        parent: *parent,
                                        subst: lifted_subst.clone(),
                                        guard_units,
                                    },
                                    0,
                                    0,
                                );
                                Some(deduplicate_literals(raw_d, arena))
                            } else {
                                None
                            }
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                } else {
                    None
                }
            } else {
                None
            };
            let final_leaf_cid = if let Some(dcid) = direct_nested_cid {
                dcid
            } else {
                let raw_cid = arena.alloc(
                    lifted_raw_lits,
                    StepOrigin::GroundInstance {
                        parent: *parent,
                        subst: lifted_subst,
                    },
                    0,
                    0,
                );
                let dedup_cid = deduplicate_literals(raw_cid, arena);
                if leaf_guards.is_empty() {
                    dedup_cid
                } else {
                    let guard_set: BTreeSet<(usize, usize)> = leaf_guards.iter().copied().collect();
                    let dedup_lits = arena.get(dedup_cid).lits.clone();
                    let mut rem_lits = Vec::with_capacity(dedup_lits.len());
                    let mut used_pairs: BTreeSet<(usize, usize)> = BTreeSet::new();
                    for lit in dedup_lits {
                        let mut stripped = false;
                        if lit.positive {
                            if let FoAtom::Eq(FoTerm::Var(va), FoTerm::Var(vb)) = &lit.atom {
                                let ia = va.index() as usize;
                                let ib = vb.index() as usize;
                                let pair = if ia < ib { (ia, ib) } else { (ib, ia) };
                                if guard_set.contains(&pair) {
                                    used_pairs.insert(pair);
                                    stripped = true;
                                }
                            }
                        }
                        if !stripped {
                            rem_lits.push(lit);
                        }
                    }
                    if used_pairs.is_empty() {
                        dedup_cid
                    } else {
                        let mut steps = Vec::with_capacity(used_pairs.len());
                        for pair in used_pairs {
                            let Some(g_idx) = an.guards.iter().position(|&g| g == pair) else {
                                arena.truncate(mark);
                                return None;
                            };
                            let g_cid = get_guard_assume(
                                g_idx,
                                &an.guards,
                                &mut guard_assume_cids,
                                arena,
                            );
                            steps.push((0usize, g_cid));
                        }
                        arena.alloc(
                            rem_lits,
                            StepOrigin::SatChain {
                                conflict: dedup_cid,
                                steps,
                            },
                            0,
                            0,
                        )
                    }
                }
            };
            // Sanity-check exact literal match (modulo equality symmetry) with `clauses[scid].lits`.
            let expected: BTreeSet<(bool, FoAtom)> = clauses[*scid]
                .lits
                .iter()
                .filter_map(|&l| match lifted_atoms.get(&lit_var(l))? {
                    SatAtom::Ground(a) => Some((lit_is_pos(l), a.canonical_eq_key())),
                    SatAtom::Comp(_) => None,
                })
                .collect();
            let actual: BTreeSet<(bool, FoAtom)> = arena
                .get(final_leaf_cid)
                .lits
                .iter()
                .map(|l| (l.positive, l.atom.canonical_eq_key()))
                .collect();
            if expected != actual {
                arena.truncate(mark);
                return None;
            }
            memo.insert(*scid, final_leaf_cid);
        }

        // 3. Pure vertex EUF leaves -> lifted `StepOrigin::GroundEufLemma` (strictly verified
        //    as a pure-variable EUF tautology so collapsed function congruences are rejected!).
        let n_vars = an.vidx_terms.len();
        for &(scid, orig_euf_cid) in &an.euf_leaves {
            let lifted_lits: Option<Vec<FoLit>> = arena
                .get(orig_euf_cid)
                .lits
                .iter()
                .map(|l| {
                    let a = lift_atom_with_map(
                        &l.atom,
                        &an.term_to_vidx,
                        &self.ho_app_syms,
                        self.prop_true_sym,
                    )?;
                    Some(FoLit {
                        positive: l.positive,
                        atom: a,
                    })
                })
                .collect();
            let Some(ll) = lifted_lits else {
                arena.truncate(mark);
                return None;
            };
            if !is_pure_var_euf_tautology(&ll, n_vars, &self.ho_app_syms, self.prop_true_sym) {
                arena.truncate(mark);
                return None;
            }
            let cid = arena.alloc(ll, StepOrigin::GroundEufLemma, 0, 0);
            memo.insert(scid, cid);
        }

        // 4. Materialize `inner_root` via shared `materialize_sat_proof_with`.
        let mut budget_ticks = 256usize;
        let Some(inner_root) = materialize_sat_proof_with(
            an.sat_cid,
            clauses,
            |v| lifted_atoms.get(&v).cloned(),
            arena,
            &mut memo,
            || {
                if budget_ticks == 0 {
                    return false;
                }
                budget_ticks -= 1;
                true
            },
        ) else {
            arena.truncate(mark);
            return None;
        };
        if arena.len() >= max_arena {
            arena.truncate(mark);
            return None;
        }

        let inner_lits = arena.get(inner_root).lits.clone();
        if inner_lits.len() != clauses[an.sat_cid].lits.len() {
            arena.truncate(mark);
            return None;
        }
        let vars: Vec<VarId> = (0..an.vidx_terms.len())
            .map(|i| VarId::new(i as u32, SORT_SET))
            .collect();
        let sym_pairs = compute_adjacent_sym_pairs(
            vars.len(),
            &an.guards,
            &inner_lits,
            &self.ho_app_syms,
            self.prop_true_sym,
        );
        let mut full_lits: Vec<FoLit> = Vec::with_capacity(an.guards.len() + inner_lits.len());
        for &(a, b) in &an.guards {
            full_lits.push(FoLit {
                positive: true,
                atom: FoAtom::Eq(FoTerm::Var(vars[a]), FoTerm::Var(vars[b])),
            });
        }
        full_lits.extend(inner_lits);
        let lift_cid = arena.alloc(
            full_lits.clone(),
            StepOrigin::UniversalLift {
                vars: vars.clone(),
                guard_count: an.guards.len(),
                inner_root,
            },
            0,
            1,
        );
        self.seen_alpha.insert(an.alpha_key);
        self.relational_parents.insert(lift_cid);
        self.lift_inner_steps.insert(lift_cid, an.total_cone_steps);
        self.total_lifted_cone_steps = self
            .total_lifted_cone_steps
            .saturating_add(an.total_cone_steps);
        let lemma = LiftedLemma {
            cid: lift_cid,
            vars,
            guard_count: an.guards.len(),
            lits: full_lits,
            sym_pairs,
        };
        self.lifted.push(lemma.clone());
        Some(lemma)
    }

    /// In-loop symmetry lifting for `herbrand.rs` / `epr.rs`: scan newly learned CDCL clauses
    /// `last_scanned..clauses.len()` and lift up to `max_new` compact lemmas (`<= 6` vars, `<= 6` lits).
    pub(super) fn lift_recent_learned(
        &mut self,
        clauses: &[SatClause],
        var_atoms: &[FoAtom],
        max_new: usize,
        max_arena: usize,
        arena: &mut ClauseArena,
    ) -> Vec<LiftedLemma> {
        let mut out = Vec::new();
        if !self.is_active() || !self.can_lift_in_search() {
            self.last_scanned = clauses.len();
            return out;
        }
        let start = self.last_scanned.min(clauses.len());
        self.last_scanned = clauses.len();
        let mut cands: Vec<usize> = (start..clauses.len())
            .filter(|&scid| {
                let cl = &clauses[scid];
                matches!(cl.proof, SatClauseProof::Derived(_)) && (1..=6).contains(&cl.lits.len())
            })
            .collect();
        cands.sort_by_key(|&id| (clauses[id].lits.len(), id));
        let mut inspected = 0usize;
        for scid in cands {
            if out.len() >= max_new || !self.can_lift_in_search() || inspected >= 192 {
                break;
            }
            inspected += 1;
            if let Some(an) =
                self.inspect_candidate(scid, clauses, var_atoms, arena, 6, 6, 2, 2)
            {
                if let Some(lem) = self.materialize_analysis(an, clauses, var_atoms, max_arena, arena)
                {
                    out.push(lem);
                }
            }
        }
        out
    }

    /// Active in-loop lifting inside `core_sat` (on level-0-stripped clauses!): scans newly
    /// learned clauses `start_idx..clauses.len()`, ranks shortest/highest-leverage alpha classes,
    /// and lifts up to `max_new` lemmas (supporting nested Lift-of-Lift up to `max_vars`/`max_lits`).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lift_recent_core_clauses(
        &mut self,
        start_idx: usize,
        clauses: &[SatClause],
        var_atoms: &[FoAtom],
        max_vars: usize,
        max_lits: usize,
        max_new: usize,
        max_arena: usize,
        arena: &mut ClauseArena,
    ) -> Vec<LiftedLemma> {
        if !self.is_active() || !self.can_lift_more() || start_idx >= clauses.len() {
            return Vec::new();
        }
        let mut cands: Vec<usize> = (start_idx..clauses.len())
            .filter(|&id| {
                let cl = &clauses[id];
                matches!(cl.proof, SatClauseProof::Derived(_))
                    && (1..=max_lits).contains(&cl.lits.len())
            })
            .collect();
        cands.sort_by_key(|&id| (clauses[id].lits.len(), id));
        let mut by_alpha: BTreeMap<(Vec<(usize, usize)>, Vec<FoLit>), (usize, LiftAnalysis)> =
            BTreeMap::new();
        for scid in cands.into_iter().take(256) {
            if let Some(an) =
                self.inspect_candidate(scid, clauses, var_atoms, arena, max_vars, max_lits, 2, 2)
            {
                let key = an.alpha_key.clone();
                if let Some((freq, best)) = by_alpha.get_mut(&key) {
                    *freq += 1;
                    if an.total_cone_steps < best.total_cone_steps {
                        *best = an;
                    }
                } else {
                    by_alpha.insert(key, (1, an));
                }
            }
        }
        let mut ranked: Vec<(usize, LiftAnalysis)> = by_alpha.into_values().collect();
        ranked.sort_by(|(f1, a1), (f2, a2)| {
            let l1 = clauses[a1.sat_cid].lits.len().max(1);
            let l2 = clauses[a2.sat_cid].lits.len().max(1);
            // Shortest clause first, then highest compression leverage `freq * derived_steps`.
            l1.cmp(&l2)
                .then_with(|| {
                    f2.saturating_mul(a2.derived_steps)
                        .cmp(&f1.saturating_mul(a1.derived_steps))
                })
                .then_with(|| a1.guards.len().cmp(&a2.guards.len()))
                .then_with(|| a1.sat_cid.cmp(&a2.sat_cid))
        });

        let mut out = Vec::new();
        for (_, an) in ranked {
            if out.len() >= max_new || !self.can_lift_more() {
                break;
            }
            if let Some(lem) = self.materialize_analysis(an, clauses, var_atoms, max_arena, arena) {
                out.push(lem);
            }
        }
        out
    }

    /// Instantiate `lemmas` into guard-stripped ground clauses over `core_atoms` (ZERO guard
    /// literals inside `core_sat`!) using `l0_diseq_units` to pre-resolve every `u_a != u_b`
    /// guard ONCE per instance and recording `StrippedRelLeaf` for nested Lift-of-Lift!
    #[allow(clippy::too_many_arguments)]
    pub(super) fn instantiate_lemmas_stripped(
        &mut self,
        lemmas: &[LiftedLemma],
        core_atoms: &[FoAtom],
        l0_diseq_units: &HashMap<(FoTerm, FoTerm), ClauseId>,
        existing_sat_clauses: &mut HashSet<Vec<u32>>,
        max_insts_per_lemma: usize,
        max_arena: usize,
        arena: &mut ClauseArena,
    ) -> Vec<(usize, Vec<u32>, SatClauseProof)> {
        if lemmas.is_empty() || core_atoms.is_empty() {
            return Vec::new();
        }
        let mut atom_to_cvar: HashMap<FoAtom, usize> = HashMap::with_capacity(core_atoms.len());
        let mut pred_tuples: HashMap<RelHead, Vec<Vec<FoTerm>>> = HashMap::new();
        let mut active_verts_set: BTreeSet<FoTerm> = BTreeSet::new();
        for (cv, atom) in core_atoms.iter().enumerate() {
            let key = atom.canonical_eq_key();
            atom_to_cvar.insert(key.clone(), cv);
            if let Some((rel_head, rel_args)) =
                extract_rel_atom(&key, &self.ho_app_syms, self.prop_true_sym)
            {
                let mut tup = Vec::with_capacity(rel_args.len());
                for a in rel_args {
                    active_verts_set.insert(a.clone());
                    tup.push(a.clone());
                }
                pred_tuples.entry(rel_head).or_default().push(tup);
            } else if let FoAtom::Eq(l, r) = &key {
                active_verts_set.insert(l.clone());
                active_verts_set.insert(r.clone());
            }
        }
        for tups in pred_tuples.values_mut() {
            tups.sort();
            tups.dedup();
        }
        let active_verts: Vec<FoTerm> = active_verts_set.into_iter().collect();

        let mut out: Vec<(usize, Vec<u32>, SatClauseProof)> = Vec::new();
        for lem in lemmas {
            let body_len = lem.lits.len().saturating_sub(lem.guard_count);
            let cap = if body_len <= 4 {
                max_insts_per_lemma.saturating_mul(2).min(512)
            } else {
                max_insts_per_lemma.min(256)
            };
            if arena.len().saturating_add(cap * 2 + 16) >= max_arena {
                break;
            }
            let c_lits = &lem.lits[lem.guard_count..];
            let guard_lits = &lem.lits[..lem.guard_count];
            let mut ordered_c_lits: Vec<FoLit> = c_lits.to_vec();
            ordered_c_lits.sort_by_key(|lit| {
                let mut vs = BTreeSet::new();
                lit.collect_vars(&mut vs);
                let min_v = vs.iter().next().map_or(usize::MAX, |v| v.index() as usize);
                (min_v, vs.len())
            });
            let mut in_body = vec![false; lem.vars.len()];
            for lit in c_lits {
                let mut vs = BTreeSet::new();
                lit.collect_vars(&mut vs);
                for v in vs {
                    in_body[v.index() as usize] = true;
                }
            }
            let mut binding: Vec<Option<FoTerm>> = vec![None; lem.vars.len()];
            let mut tuples_found: Vec<Vec<FoTerm>> = Vec::new();
            let mut bt_steps = 0usize;
            enumerate_core_lift_tuples(
                &ordered_c_lits,
                guard_lits,
                &lem.sym_pairs,
                &in_body,
                0,
                &mut binding,
                &pred_tuples,
                l0_diseq_units,
                &atom_to_cvar,
                &active_verts,
                &self.ho_app_syms,
                self.prop_true_sym,
                cap,
                &mut tuples_found,
                &mut bt_steps,
            );

            for tup in tuples_found {
                if arena.len() + 6 >= max_arena {
                    break;
                }
                let mut subst = FoSubst::new();
                for (&v, t) in lem.vars.iter().zip(tup.iter()) {
                    subst.bind(v, t.clone());
                }
                // Check all body literals exist in `core_atoms` and all guards exist in `l0_diseq_units`.
                let mut c_sat_lits = Vec::with_capacity(c_lits.len());
                let mut c_g_lits = Vec::with_capacity(c_lits.len());
                let mut ok = true;
                for lit in c_lits {
                    let gl = subst.apply_lit(lit);
                    let Some(&cv) = atom_to_cvar.get(&gl.atom.canonical_eq_key()) else {
                        ok = false;
                        break;
                    };
                    c_sat_lits.push(make_lit(cv, gl.positive));
                    c_g_lits.push(gl);
                }
                if !ok {
                    continue;
                }
                let mut guard_units: Vec<ClauseId> = Vec::with_capacity(guard_lits.len());
                let mut guard_pairs: Vec<(FoTerm, FoTerm)> = Vec::with_capacity(guard_lits.len());
                let mut seen_guard_pairs: BTreeSet<(FoTerm, FoTerm)> = BTreeSet::new();
                for glit in guard_lits {
                    let g_inst = subst.apply_lit(glit);
                    let FoAtom::Eq(l, r) = &g_inst.atom else {
                        ok = false;
                        break;
                    };
                    if l == r {
                        ok = false;
                        break;
                    }
                    let pair = canon_term_pair(l, r);
                    let Some(&u_cid) = l0_diseq_units.get(&pair) else {
                        ok = false;
                        break;
                    };
                    guard_units.push(u_cid);
                    if seen_guard_pairs.insert(pair.clone()) {
                        guard_pairs.push(pair);
                    }
                }
                if !ok {
                    continue;
                }
                c_sat_lits.sort_unstable();
                c_sat_lits.dedup();
                if !existing_sat_clauses.insert(c_sat_lits.clone()) {
                    continue;
                }
                let final_cid = if guard_units.is_empty() {
                    let raw = arena.alloc(
                        c_g_lits,
                        StepOrigin::GroundInstance {
                            parent: lem.cid,
                            subst: subst.clone(),
                        },
                        0,
                        1,
                    );
                    deduplicate_literals(raw, arena)
                } else {
                    // Single-step `DirectGuardStrip`: `UseHyp + p ForallElim + g ImpElim`,
                    // zero `SatChain` re-currying or `ImpIntro` wrappers!
                    let raw = arena.alloc(
                        c_g_lits,
                        StepOrigin::DirectGuardStrip {
                            parent: lem.cid,
                            subst: subst.clone(),
                            guard_units,
                        },
                        0,
                        1,
                    );
                    deduplicate_literals(raw, arena)
                };
                if arena.get(final_cid).lits.len() != c_sat_lits.len() {
                    continue;
                }
                self.stripped_leaves.insert(
                    final_cid,
                    StrippedRelLeaf {
                        parent: lem.cid,
                        subst,
                        guards: guard_pairs,
                    },
                );
                // Priority `lid = 0` so guard-stripped lifted lemmas sort BEFORE longer original axioms!
                out.push((0usize, c_sat_lits, SatClauseProof::Input(final_cid)));
            }
        }
        out
    }
}

#[allow(clippy::too_many_arguments)]
fn enumerate_core_lift_tuples(
    c_lits: &[FoLit],
    guard_lits: &[FoLit],
    sym_pairs: &[(usize, usize)],
    in_body: &[bool],
    lit_idx: usize,
    binding: &mut [Option<FoTerm>],
    pred_tuples: &HashMap<RelHead, Vec<Vec<FoTerm>>>,
    l0_diseq_units: &HashMap<(FoTerm, FoTerm), ClauseId>,
    atom_to_cvar: &HashMap<FoAtom, usize>,
    active_verts: &[FoTerm],
    ho_app_syms: &HashSet<SymId>,
    prop_true_sym: Option<SymId>,
    max_out: usize,
    out: &mut Vec<Vec<FoTerm>>,
    bt_steps: &mut usize,
) -> bool {
    if out.len() >= max_out || *bt_steps >= MAX_CORE_BT_STEPS {
        return false;
    }
    *bt_steps += 1;

    // Early symmetry-orbit pruning: `binding[a] < binding[b]` for syntactic symmetries `(a, b)`.
    for &(ia, ib) in sym_pairs {
        if let (Some(ta), Some(tb)) = (&binding[ia], &binding[ib]) {
            if ta >= tb {
                return false;
            }
        }
    }

    // Early guard pruning: every bound guard pair must be distinct and proved at level 0!
    for gl in guard_lits {
        if let FoAtom::Eq(FoTerm::Var(va), FoTerm::Var(vb)) = &gl.atom {
            if let (Some(ta), Some(tb)) =
                (&binding[va.index() as usize], &binding[vb.index() as usize])
            {
                if ta == tb || !l0_diseq_units.contains_key(&canon_term_pair(ta, tb)) {
                    return false;
                }
            }
        }
    }

    if lit_idx < c_lits.len() {
        if let Some((rel_head, rel_args)) =
            extract_rel_atom(&c_lits[lit_idx].atom, ho_app_syms, prop_true_sym)
        {
            let Some(tuples) = pred_tuples.get(&rel_head) else {
                return false;
            };
            let mut assigned = Vec::with_capacity(rel_args.len());
            let mut any_found = false;
            for tup in tuples {
                if out.len() >= max_out || *bt_steps >= MAX_CORE_BT_STEPS {
                    return any_found;
                }
                if tup.len() != rel_args.len() {
                    continue;
                }
                assigned.clear();
                let mut ok = true;
                for (a, val) in rel_args.iter().zip(tup.iter()) {
                    let FoTerm::Var(v) = a else {
                        ok = false;
                        break;
                    };
                    let vi = v.index() as usize;
                    match &binding[vi] {
                        Some(cur) if cur != val => {
                            ok = false;
                            break;
                        }
                        Some(_) => {}
                        None => {
                            binding[vi] = Some(val.clone());
                            assigned.push(vi);
                        }
                    }
                }
                if ok
                    && enumerate_core_lift_tuples(
                        c_lits,
                        guard_lits,
                        sym_pairs,
                        in_body,
                        lit_idx + 1,
                        binding,
                        pred_tuples,
                        l0_diseq_units,
                        atom_to_cvar,
                        active_verts,
                        ho_app_syms,
                        prop_true_sym,
                        max_out,
                        out,
                        bt_steps,
                    )
                {
                    any_found = true;
                }
                for &vi in &assigned {
                    binding[vi] = None;
                }
            }
            return any_found;
        }
        if let FoAtom::Eq(FoTerm::Var(va), FoTerm::Var(vb)) = &c_lits[lit_idx].atom {
            let ia = va.index() as usize;
            let ib = vb.index() as usize;
            if let (Some(ta), Some(tb)) = (&binding[ia], &binding[ib]) {
                if atom_to_cvar
                    .contains_key(&FoAtom::Eq(ta.clone(), tb.clone()).canonical_eq_key())
                {
                    return enumerate_core_lift_tuples(
                        c_lits,
                        guard_lits,
                        sym_pairs,
                        in_body,
                        lit_idx + 1,
                        binding,
                        pred_tuples,
                        l0_diseq_units,
                        atom_to_cvar,
                        active_verts,
                        ho_app_syms,
                        prop_true_sym,
                        max_out,
                        out,
                        bt_steps,
                    );
                }
                return false;
            }
        } else {
            return false;
        }
    }

    // Bind any remaining unbound variable (body `Eq` var or auxiliary witness var).
    if let Some(vi) = binding.iter().position(Option::is_none) {
        let is_witness = !in_body[vi];
        let mut any_found = false;
        for v in active_verts {
            if out.len() >= max_out || *bt_steps >= MAX_CORE_BT_STEPS {
                return any_found;
            }
            binding[vi] = Some(v.clone());
            let hit = enumerate_core_lift_tuples(
                c_lits,
                guard_lits,
                sym_pairs,
                in_body,
                lit_idx,
                binding,
                pred_tuples,
                l0_diseq_units,
                atom_to_cvar,
                active_verts,
                ho_app_syms,
                prop_true_sym,
                max_out,
                out,
                bt_steps,
            );
            binding[vi] = None;
            if hit {
                any_found = true;
                // A pure witness variable does not affect `c_lits`, so the first valid witness suffices!
                if is_witness {
                    return true;
                }
            }
        }
        return any_found;
    }

    // Final verification: every `c_lit` must exist in `atom_to_cvar`.
    for lit in c_lits {
        let atom = if let Some((rel_head, rel_args)) =
            extract_rel_atom(&lit.atom, ho_app_syms, prop_true_sym)
        {
            let mut nargs = Vec::with_capacity(rel_args.len());
            for a in rel_args {
                let FoTerm::Var(v) = a else { return false };
                let Some(val) = binding[v.index() as usize].as_ref() else {
                    return false;
                };
                nargs.push(val.clone());
            }
            rebuild_rel_atom(&rel_head, nargs)
        } else if let FoAtom::Eq(FoTerm::Var(va), FoTerm::Var(vb)) = &lit.atom {
            let (Some(ta), Some(tb)) = (
                binding[va.index() as usize].as_ref(),
                binding[vb.index() as usize].as_ref(),
            ) else {
                return false;
            };
            FoAtom::Eq(ta.clone(), tb.clone())
        } else {
            return false;
        };
        if !atom_to_cvar.contains_key(&atom.canonical_eq_key()) {
            return false;
        }
    }
    out.push(binding.iter().map(|b| b.clone().unwrap()).collect());
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pure_var_euf_tautology_accepts_valid_and_rejects_collapsed_func_congruence() {
        let v = |i: u32| FoTerm::Var(VarId::new(i, SORT_SET));
        let p = SymId(7);
        let empty_ho = HashSet::new();
        // Valid transitivity: `V0 != V1 | V1 != V2 | V0 = V2`.
        let trans = vec![
            FoLit { positive: false, atom: FoAtom::Eq(v(0), v(1)) },
            FoLit { positive: false, atom: FoAtom::Eq(v(1), v(2)) },
            FoLit { positive: true, atom: FoAtom::Eq(v(0), v(2)) },
        ];
        assert!(is_pure_var_euf_tautology(&trans, 3, &empty_ho, None));

        // Valid predicate congruence: `V0 != V1 | ~P(V0, V2) | P(V1, V2)`.
        let pred_cong = vec![
            FoLit { positive: false, atom: FoAtom::Eq(v(0), v(1)) },
            FoLit { positive: false, atom: FoAtom::pred(p, vec![v(0), v(2)]) },
            FoLit { positive: true, atom: FoAtom::pred(p, vec![v(1), v(2)]) },
        ];
        assert!(is_pure_var_euf_tautology(&pred_cong, 3, &empty_ho, None));

        // Invalid collapsed function congruence (`z != s(z) | s(z) = s(s(z))` -> `V0 != V1 | V1 = V2`):
        let collapsed = vec![
            FoLit { positive: false, atom: FoAtom::Eq(v(0), v(1)) },
            FoLit { positive: true, atom: FoAtom::Eq(v(1), v(2)) },
        ];
        assert!(!is_pure_var_euf_tautology(&collapsed, 3, &empty_ho, None));
    }
}
