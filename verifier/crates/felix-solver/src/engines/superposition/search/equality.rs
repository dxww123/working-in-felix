//! Register unit equalities and derive commutativity and projector lemmas.

use super::super::calculus::{
    derive_ac_comm_lemma, derive_constructor_projector_lemma, detect_ac_axiom, AcAxiomKind,
    ClauseArena, UnitEqRule,
};
use super::super::ordering::{orient_eq, OrderingKind, SymPrecedence};
use super::super::term::{ClauseId, FoAtom, FoTerm, SymId};
use super::super::unify::match_term;
use super::dtree::{Cell, DTree};
use std::collections::{BTreeSet, HashMap, HashSet};

const MAX_UNORIENTED_RULES_PER_HEAD: usize = 4;

/// Discrimination-tree-indexed unit equality rewrite store for fast forward demodulation.
#[derive(Default)]
pub(in crate::engines::superposition) struct RewriteIndex {
    rules: Vec<UnitEqRule>,
    dtree: DTree<usize>,
    has_head: Vec<bool>,
    unoriented_by_head: HashMap<SymId, usize>,
    scratch: Vec<Cell>,
}

impl RewriteIndex {
    #[inline]
    pub(in crate::engines::superposition) fn is_empty(&self) -> bool {
        self.dtree.is_empty()
    }

    #[inline]
    pub(in crate::engines::superposition) fn has_head(&self, sym: SymId) -> bool {
        self.has_head.get(sym.0 as usize).copied().unwrap_or(false)
    }

    #[inline]
    pub(in crate::engines::superposition) fn rule(&self, idx: usize) -> &UnitEqRule {
        &self.rules[idx]
    }

    #[inline]
    pub(in crate::engines::superposition) fn rules(&self) -> &[UnitEqRule] {
        &self.rules
    }

    pub(in crate::engines::superposition) fn insert(&mut self, rule: UnitEqRule) {
        let idx = self.rules.len();
        let h = rule.from_head.0 as usize;
        if h >= self.has_head.len() {
            self.has_head.resize(h + 1, false);
        }
        self.has_head[h] = true;
        if !rule.preoriented {
            *self.unoriented_by_head.entry(rule.from_head).or_insert(0) += 1;
        }
        self.dtree
            .insert_term(&rule.from, idx, &mut self.scratch);
        self.rules.push(rule);
    }

    #[inline]
    pub(in crate::engines::superposition) fn retrieve_generalizations(
        &self,
        term: &FoTerm,
        out: &mut Vec<usize>,
    ) {
        self.dtree.retrieve_generalizations_term(term, out);
    }

    pub(in crate::engines::superposition) fn compact(&mut self, alive: &[bool]) {
        let live_cnt = self
            .rules
            .iter()
            .filter(|r| alive.get(r.slot).copied().unwrap_or(false))
            .count();
        self.unoriented_by_head.clear();
        self.has_head.fill(false);
        if self.rules.len() > 16 && live_cnt * 3 < self.rules.len() * 2 {
            // Densely repack `rules` and rebuild `dtree` when > 33% of rules are dead.
            self.rules
                .retain(|r| alive.get(r.slot).copied().unwrap_or(false));
            self.dtree.clear();
            for (idx, r) in self.rules.iter().enumerate() {
                let h = r.from_head.0 as usize;
                if h < self.has_head.len() {
                    self.has_head[h] = true;
                }
                self.dtree.insert_term(&r.from, idx, &mut self.scratch);
                if !r.preoriented {
                    *self.unoriented_by_head.entry(r.from_head).or_insert(0) += 1;
                }
            }
        } else {
            let rules = &self.rules;
            self.dtree
                .compact(|&idx| alive.get(rules[idx].slot).copied().unwrap_or(false));
            for r in &self.rules {
                if alive.get(r.slot).copied().unwrap_or(false) {
                    let h = r.from_head.0 as usize;
                    if h < self.has_head.len() {
                        self.has_head[h] = true;
                    }
                    if !r.preoriented {
                        *self.unoriented_by_head.entry(r.from_head).or_insert(0) += 1;
                    }
                }
            }
        }
    }
}

#[derive(Default)]
pub(in crate::engines::superposition) struct AcTracker {
    comm: HashMap<SymId, ClauseId>,
    assoc: HashMap<SymId, (ClauseId, bool)>,
    derived_syms: HashSet<SymId>,
}

impl AcTracker {
    pub(in crate::engines::superposition) fn record_unit_eq(
        &mut self,
        cid: ClauseId,
        l: &FoTerm,
        r: &FoTerm,
        sym_sorts: &[u16],
        arena: &mut ClauseArena,
    ) -> Option<ClauseId> {
        let sym = match detect_ac_axiom(l, r)? {
            AcAxiomKind::Comm(f) => {
                self.comm.entry(f).or_insert(cid);
                f
            }
            AcAxiomKind::Assoc {
                sym: f,
                left_is_lhs,
            } => {
                self.assoc.entry(f).or_insert((cid, left_is_lhs));
                f
            }
        };
        let (&comm_cid, &(assoc_cid, left_is_lhs)) = (self.comm.get(&sym)?, self.assoc.get(&sym)?);
        if !self.derived_syms.insert(sym) {
            return None;
        }
        derive_ac_comm_lemma(comm_cid, assoc_cid, left_is_lhs, sym_sorts, arena)
    }
}

#[allow(clippy::too_many_arguments)]
pub(in crate::engines::superposition) fn register_unit_eq_rules(
    cid: ClauseId,
    slot: usize,
    l: &FoTerm,
    r: &FoTerm,
    deriv_dist: u8,
    ordering: OrderingKind,
    prec: &SymPrecedence,
    sym_sorts: &[u16],
    rewrites: &mut RewriteIndex,
    max_demod_from_weight: &mut usize,
) -> Vec<UnitEqRule> {
    let mut added = Vec::new();
    if let Some(lhs_to_rhs) = orient_eq(ordering, l, r, prec) {
        let (from, to) = if lhs_to_rhs {
            (l.clone(), r.clone())
        } else {
            (r.clone(), l.clone())
        };
        if let Some(from_head) = from.head_sym() {
            *max_demod_from_weight = (*max_demod_from_weight).max(from.weight());
            let rule =
                UnitEqRule::new(cid, slot, lhs_to_rhs, true, from_head, from, to, deriv_dist);
            rewrites.insert(rule.clone());
            added.push(rule);
        }
        return added;
    }

    // Unorientable symmetric-variant positive unit equalities (commutativity `f(X,Y)=f(Y,X)`,
    // guarded-style `mul(G,X,Y)=mul(G,Y,X)`, AC-comm `f(X,f(Y,Z))=f(Y,f(X,Z))`): register for
    // Vampire-style ordered demodulation checking `σ(from) ≻ σ(to)` at match time!
    // Restricting to symmetric variants (`l.head == r.head`, equal weight, mutual matching)
    // avoids wasting demodulation scans on non-orientable distributivity/expansion identities.
    if l.weight() > 16 || r.weight() > 16 || l.weight() != r.weight() {
        return added;
    }
    let (Some(lh), Some(rh)) = (l.head_sym(), r.head_sym()) else {
        return added;
    };
    if lh != rh {
        return added;
    }
    let mut l_vars = BTreeSet::new();
    let mut r_vars = BTreeSet::new();
    l.collect_vars(&mut l_vars);
    r.collect_vars(&mut r_vars);
    if l_vars != r_vars {
        return added;
    }
    let is_symmetric_variant =
        match_term(l, r, sym_sorts).is_some() && match_term(r, l, sym_sorts).is_some();
    if !is_symmetric_variant {
        return added;
    }

    let unoriented_cnt = rewrites.unoriented_by_head.get(&lh).copied().unwrap_or(0);
    if unoriented_cnt >= MAX_UNORIENTED_RULES_PER_HEAD {
        return added;
    }
    *max_demod_from_weight = (*max_demod_from_weight).max(l.weight());
    let rule = UnitEqRule::new(cid, slot, true, false, lh, l.clone(), r.clone(), deriv_dist);
    rewrites.insert(rule.clone());
    added.push(rule);
    added
}

// Eager Constructor-Projector Reduction:
// Detect unary projector rules `p(ctor(x̄)) = x_i` (e.g. `fst(opair(X,Y))=X`, `snd(opair(X,Y))=Y`,
// or 5-field record extractors) and constructor-defining equations `lhs = ctor(t̄)` (`lhs` smaller),
// immediately seeding `p(lhs) = t_i` in ONE `StepOrigin::Superposition` step!
pub(super) fn projector_seeds(
    seed_input_cids: &[ClauseId],
    sym_sorts: &[u16],
    arena: &mut ClauseArena,
    tier2: bool,
    projectors_by_ctor: &mut HashMap<SymId, Vec<(ClauseId, bool)>>,
) -> Vec<ClauseId> {
    let mut projectors: Vec<(ClauseId, bool, SymId)> = Vec::new();
    let mut ctor_defs: Vec<(ClauseId, bool, SymId)> = Vec::new();
    for &cid in seed_input_cids {
        let cl = arena.get(cid);
        if cl.lits.len() != 1 || !cl.lits[0].positive {
            continue;
        }
        let FoAtom::Eq(l, r) = &cl.lits[0].atom else {
            continue;
        };
        // Check unary projector `p(App(ctor, args)) = Var(v)` (either side).
        let mut is_proj = false;
        for (side_l, side_r, lhs_is_left) in [(l, r, true), (r, l, false)] {
            if let (FoTerm::App(_, p_args), FoTerm::Var(v)) = (side_l, side_r) {
                if p_args.len() == 1 {
                    if let FoTerm::App(ctor_sym, c_args) = &p_args[0] {
                        if !c_args.is_empty() && p_args[0].contains_var(*v) {
                            projectors.push((cid, lhs_is_left, *ctor_sym));
                            is_proj = true;
                            break;
                        }
                    }
                }
            }
        }
        if is_proj {
            continue;
        }
        // Check constructor-defining unit `small_lhs = big_ctor_rhs` (either side).
        for (ctor_side, small_side, ctor_is_lhs) in [(l, r, true), (r, l, false)] {
            if let FoTerm::App(ctor_sym, c_args) = ctor_side {
                if !c_args.is_empty()
                    && !matches!(small_side, FoTerm::Var(_))
                    && small_side.weight() < ctor_side.weight()
                {
                    ctor_defs.push((cid, ctor_is_lhs, *ctor_sym));
                }
            }
        }
    }
    if !projectors.is_empty() && projectors.len() <= 8 && tier2 {
        for &(proj_cid, proj_lhs_is_left, proj_sym) in &projectors {
            projectors_by_ctor
                .entry(proj_sym)
                .or_default()
                .push((proj_cid, proj_lhs_is_left));
        }
    }
    if !projectors.is_empty() && projectors.len() <= 8 && !ctor_defs.is_empty() {
        let mut proj_seeded: Vec<ClauseId> = Vec::new();
        'proj_loop: for &(def_cid, def_ctor_is_lhs, def_sym) in &ctor_defs {
            for &(proj_cid, proj_lhs_is_left, proj_sym) in &projectors {
                if def_sym != proj_sym || def_cid == proj_cid {
                    continue;
                }
                if let Some(p_cid) = derive_constructor_projector_lemma(
                    def_cid,
                    def_ctor_is_lhs,
                    proj_cid,
                    proj_lhs_is_left,
                    sym_sorts,
                    arena,
                ) {
                    proj_seeded.push(p_cid);
                    if proj_seeded.len() >= 24 {
                        break 'proj_loop;
                    }
                }
            }
        }
        return proj_seeded;
    }
    Vec::new()
}
