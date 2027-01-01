//! Unit equalities can produce additional clauses before the caller
//! installs rewrite rules. A shared right-hand side is usable only while
//! its owner is live and (under AVATAR) true in the current SAT model.
use super::*;
use crate::engines::superposition::calculus::{
    derive_constructor_projector_lemma, derive_shared_rhs_injectivity, InjectivityRule,
};

type ConstructorsByRhs = HashMap<(SymId, FoTerm), Vec<(ClauseId, usize, bool)>>;

pub(in crate::engines::superposition) struct UnitRules<'a> {
    pub(in crate::engines::superposition) ac: &'a mut AcTracker,
    pub(in crate::engines::superposition) projectors: &'a HashMap<SymId, Vec<(ClauseId, bool)>>,
    pub(in crate::engines::superposition) injectivity: &'a HashMap<SymId, Vec<InjectivityRule>>,
    pub(in crate::engines::superposition) by_rhs: &'a mut ConstructorsByRhs,
    pub(in crate::engines::superposition) alive: &'a [bool],
    pub(in crate::engines::superposition) sym_sorts: &'a [u16],
}

struct Derivation<'a> {
    given: ClauseId,
    slot: usize,
    age: u32,
    arena: &'a mut ClauseArena,
    out: &'a mut Vec<ClauseId>,
}

impl UnitRules<'_> {
    #[allow(clippy::too_many_arguments)]
    pub(in crate::engines::superposition) fn derive(
        &mut self,
        given: ClauseId,
        slot: usize,
        left: &FoTerm,
        right: &FoTerm,
        age: u32,
        arena: &mut ClauseArena,
        out: &mut Vec<ClauseId>,
        valid: impl Fn(ClauseId) -> bool,
    ) {
        if let Some(id) = self
            .ac
            .record_unit_eq(given, left, right, self.sym_sorts, arena)
        {
            out.push(id);
        }
        let mut d = Derivation {
            given,
            slot,
            age,
            arena,
            out,
        };
        if !self.projectors.is_empty() {
            self.apply_projectors(left, right, true, &mut d);
            self.apply_projectors(right, left, false, &mut d);
        }
        if self.injectivity.is_empty() {
            return;
        }
        self.apply_injectivity(left, right, &mut d);
        if left.is_ground() && right.is_ground() {
            self.shared_rhs(left, right, true, &mut d, &valid);
            self.shared_rhs(right, left, false, &mut d, &valid);
        }
    }

    fn apply_projectors(&self, ctor: &FoTerm, small: &FoTerm, left: bool, d: &mut Derivation<'_>) {
        let FoTerm::App(sym, args) = ctor else {
            return;
        };
        if args.is_empty() || matches!(small, FoTerm::Var(_)) || small.weight() >= ctor.weight() {
            return;
        }
        let Some(rules) = self.projectors.get(sym) else {
            return;
        };
        for &(id, proj_left) in rules {
            if id == d.given {
                continue;
            }
            if let Some(lemma) = derive_constructor_projector_lemma(
                d.given,
                left,
                id,
                proj_left,
                self.sym_sorts,
                d.arena,
            ) {
                d.out.push(lemma);
            }
        }
    }

    fn apply_injectivity(&self, l: &FoTerm, r: &FoTerm, d: &mut Derivation<'_>) {
        let (FoTerm::App(f, a), FoTerm::App(g, b)) = (l, r) else {
            return;
        };
        if f != g || a.len() != b.len() {
            return;
        }
        let Some(rules) = self.injectivity.get(f) else {
            return;
        };
        for rule in rules.iter().filter(|rule| rule.arity == a.len()) {
            binary_resolve_inferences(
                rule.cid,
                &[rule.neq_lit],
                rule.max_var,
                d.given,
                &[0],
                self.sym_sorts,
                d.arena,
                d.age,
                d.out,
            );
        }
    }

    fn shared_rhs(
        &mut self,
        ctor: &FoTerm,
        rhs: &FoTerm,
        left: bool,
        d: &mut Derivation<'_>,
        valid: &impl Fn(ClauseId) -> bool,
    ) {
        let FoTerm::App(f, args) = ctor else {
            return;
        };
        if rhs.weight() >= ctor.weight() {
            return;
        }
        let Some(rules) = self.injectivity.get(f) else {
            return;
        };
        let entry = self.by_rhs.entry((*f, rhs.clone())).or_default();
        // A full bucket may have lost its members before the next global
        // compaction. Retired slots never revive. A model change alone,
        // however, is not a reason to erase a still-live owner.
        entry.retain(|&(_, slot, _)| self.alive.get(slot).copied().unwrap_or(false));
        let mut fired = 0;
        for &(cid, _, other_left) in entry.iter() {
            if cid == d.given || !valid(cid) {
                continue;
            }
            for rule in rules.iter().filter(|rule| rule.arity == args.len()) {
                derive_shared_rhs_injectivity(
                    d.given, left, cid, other_left, rule, d.arena, d.age, d.out,
                );
            }
            fired += 1;
            if fired >= 4 {
                break;
            }
        }
        if entry.len() < 8 {
            entry.push((d.given, d.slot, left));
        }
    }
}
