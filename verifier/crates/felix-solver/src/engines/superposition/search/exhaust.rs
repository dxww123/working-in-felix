//! Vampire-style in-loop constructor exhaustion case-splitting (`Z = c_0 ∨ Z = ctor(sk(Z))`).
//!
//! When an algebraic datatype exhaustion axiom (e.g. `∀z. g(z) => z = O ∨ ∃c. g(c) ∧ z = S(c)`)
//! is clausified into `¬g(Z) ∨ Z = O ∨ Z = S(sk(Z))`, superposition cannot rewrite a bare ground
//! constant `a` into `S(sk(a))` because `Z ≺ S(sk(Z))`. Detecting active recursive positions
//! `(f, k)` where constructors appear in definitions/equations and instantiating the exhaustion
//! clause with `{Z := t}` via `StepOrigin::GroundInstance` lets AVATAR immediately split
//! `t = O` vs `t = S(sk(t))` so demodulation unfolds `f(..., S(sk(t)), ...)`.
//!
//! 100% general (zero hardcoded symbol names), 0-TCB (`StepOrigin::GroundInstance` only),
//! AVATAR branch-safe (instantiates only root `Input` clauses with assertion set `∅`).

use std::collections::HashSet;

use super::super::calculus::{ClauseArena, StepOrigin};
use super::super::cnf::InputSource;
use super::super::term::{term_sort, ClauseId, FoAtom, FoLit, FoSubst, FoTerm, SymId, VarId, SORT_SET};
use super::saturation::End;

const MAX_EXHAUST_RULES: usize = 12;
const MAX_EXHAUST_SPLITS_PER_PASS: usize = 12;
const MAX_EXHAUST_SPLITS_PER_GIVEN: usize = 2;
const MAX_EXHAUST_TERM_WEIGHT: usize = 5;
const MAX_EXHAUST_SKOLEM_DEPTH: usize = 2;
const MAX_PENDING_TERMS: usize = 32;

pub(super) struct ExhaustRule {
    pub main_cid: ClauseId,
    pub var: VarId,
    pub guard_sym: Option<SymId>,
    pub ctor_heads: Vec<SymId>,
    /// Sibling clauses from the same exhaustion axiom (e.g. `¬g(Z) ∨ Z = O ∨ g(sk(Z))`),
    /// each paired with its single universal variable.
    pub companions: Vec<(ClauseId, VarId)>,
    /// Active recursive `(symbol, arg_index)` positions where constructors of this rule appear.
    pub active_pos: HashSet<(SymId, usize)>,
}

#[derive(Default)]
pub(super) struct ExhaustIndex {
    pub rules: Vec<ExhaustRule>,
    seen: HashSet<(usize, FoTerm)>,
    pending: Vec<(usize, FoTerm)>,
    pub splits_done: usize,
}

fn root_input_source(mut cid: ClauseId, arena: &ClauseArena) -> Option<InputSource> {
    for _ in 0..4 {
        match &arena.get(cid).origin {
            StepOrigin::Input(meta) => return Some(meta.root_source),
            StepOrigin::DedupLit { parent, .. } | StepOrigin::EqualityResolution { parent, .. } => {
                cid = *parent;
            }
            _ => return None,
        }
    }
    None
}

fn single_clause_var(lits: &[FoLit]) -> Option<VarId> {
    let mut found: Option<VarId> = None;
    let mut ok = true;
    fn visit(t: &FoTerm, found: &mut Option<VarId>, ok: &mut bool) {
        if !*ok {
            return;
        }
        match t {
            FoTerm::Var(v) => match *found {
                None => *found = Some(*v),
                Some(prev) if prev == *v => {}
                Some(_) => *ok = false,
            },
            FoTerm::App(_, args) => {
                for a in args {
                    visit(a, found, ok);
                }
            }
        }
    }
    for lit in lits {
        match &lit.atom {
            FoAtom::Pred(_, args) => {
                for a in args {
                    visit(a, &mut found, &mut ok);
                }
            }
            FoAtom::Eq(l, r) => {
                visit(l, &mut found, &mut ok);
                visit(r, &mut found, &mut ok);
            }
        }
    }
    ok.then_some(found).flatten()
}

fn skolem_nesting_depth(term: &FoTerm, skolem: &[bool]) -> usize {
    match term {
        FoTerm::Var(_) => 0,
        FoTerm::App(sym, args) => {
            let here = usize::from(skolem.get(sym.0 as usize).copied().unwrap_or(false));
            let child = args
                .iter()
                .map(|a| skolem_nesting_depth(a, skolem))
                .max()
                .unwrap_or(0);
            here + child
        }
    }
}

fn is_ctor_pattern_for_var(term: &FoTerm, z: VarId, skolem: &[bool]) -> Option<(SymId, bool)> {
    let FoTerm::App(ctor, args) = term else {
        return None;
    };
    if skolem.get(ctor.0 as usize).copied().unwrap_or(false) {
        return None;
    }
    if args.is_empty() {
        return Some((*ctor, false));
    }
    if args.len() > 4 {
        return None;
    }
    for a in args {
        match a {
            FoTerm::App(sk, sk_args)
                if skolem.get(sk.0 as usize).copied().unwrap_or(false)
                    && sk_args.len() == 1
                    && sk_args[0] == FoTerm::Var(z) => {}
            _ => return None,
        }
    }
    Some((*ctor, true))
}

impl ExhaustIndex {
    #[inline]
    pub(super) fn is_empty(&self) -> bool {
        self.rules.is_empty()
    }

    /// Detect constructor exhaustion clauses and their active recursive positions from
    /// root `seeded_pairs` before AVATAR branching begins (zero assertions guaranteed).
    /// Charges scan work honestly through `charge`.
    pub(super) fn build(
        seeded_pairs: &[(ClauseId, bool)],
        arena: &ClauseArena,
        skolem: &[bool],
        mut charge: impl FnMut(usize) -> Result<(), End>,
    ) -> Result<Self, End> {
        let mut credit = 0usize;
        let mut prepay = |units: usize| -> Result<(), End> {
            credit = credit.saturating_add(units);
            if credit >= 16 {
                let whole = credit / 16;
                credit %= 16;
                charge(whole)?;
            }
            Ok(())
        };
        let mut rules: Vec<ExhaustRule> = Vec::new();
        let mut rule_sources: Vec<Option<InputSource>> = Vec::new();

        for &(cid, is_conj) in seeded_pairs {
            prepay(1)?;
            if rules.len() >= MAX_EXHAUST_RULES || is_conj {
                continue;
            }
            let cl = arena.get(cid);
            if !(1..=6).contains(&cl.lits.len()) {
                continue;
            }
            let Some(z) = single_clause_var(&cl.lits) else {
                continue;
            };
            if z.sort() != SORT_SET {
                continue;
            }
            let mut guard_sym: Option<SymId> = None;
            let mut ctor_heads: Vec<SymId> = Vec::new();
            let mut has_non_nullary = false;
            let mut valid = true;
            for lit in &cl.lits {
                match (&lit.positive, &lit.atom) {
                    (false, FoAtom::Pred(g, args))
                        if args.len() == 1 && args[0] == FoTerm::Var(z) && guard_sym.is_none() =>
                    {
                        guard_sym = Some(*g);
                    }
                    (true, FoAtom::Eq(l, r)) => {
                        let rhs = if *l == FoTerm::Var(z) {
                            r
                        } else if *r == FoTerm::Var(z) {
                            l
                        } else {
                            valid = false;
                            break;
                        };
                        let Some((ctor, non_nullary)) = is_ctor_pattern_for_var(rhs, z, skolem)
                        else {
                            valid = false;
                            break;
                        };
                        if ctor_heads.contains(&ctor) {
                            valid = false;
                            break;
                        }
                        ctor_heads.push(ctor);
                        has_non_nullary |= non_nullary;
                    }
                    _ => {
                        valid = false;
                        break;
                    }
                }
            }
            if !valid || ctor_heads.is_empty() || ctor_heads.len() > 5 {
                continue;
            }
            if ctor_heads.len() == 1 && !has_non_nullary {
                continue;
            }
            if !has_non_nullary && ctor_heads.len() > 4 {
                continue;
            }
            let rsrc = root_input_source(cid, arena);
            if rsrc.is_none() {
                continue;
            }
            if rule_sources.contains(&rsrc) {
                continue;
            }
            let mut companions = Vec::new();
            for &(cid2, is_conj2) in seeded_pairs {
                prepay(1)?;
                if cid2 == cid || is_conj2 || companions.len() >= 4 {
                    continue;
                }
                if root_input_source(cid2, arena) != rsrc {
                    continue;
                }
                let cl2 = arena.get(cid2);
                if !(1..=6).contains(&cl2.lits.len()) {
                    continue;
                }
                if let Some(z2) = single_clause_var(&cl2.lits) {
                    if z2.sort() == z.sort() {
                        companions.push((cid2, z2));
                    }
                }
            }
            rule_sources.push(rsrc);
            rules.push(ExhaustRule {
                main_cid: cid,
                var: z,
                guard_sym,
                ctor_heads,
                companions,
                active_pos: HashSet::new(),
            });
        }

        if rules.is_empty() {
            return Ok(Self::default());
        }

        // Scan input clauses to discover active recursive `(symbol, arg_index)` positions where
        // constructors of each exhaustion rule appear as top-level arguments (Vampire heuristic).
        fn scan_term(
            term: &FoTerm,
            depth: usize,
            skolem: &[bool],
            rule: &mut ExhaustRule,
            prepay: &mut impl FnMut(usize) -> Result<(), End>,
        ) -> Result<(), End> {
            if depth > 4 {
                return Ok(());
            }
            prepay(1)?;
            if let FoTerm::App(f, args) = term {
                if (1..=5).contains(&args.len())
                    && !skolem.get(f.0 as usize).copied().unwrap_or(false)
                    && !rule.ctor_heads.contains(f)
                {
                    for (k, a) in args.iter().enumerate() {
                        if let FoTerm::App(c, _) = a {
                            if rule.ctor_heads.contains(c) {
                                rule.active_pos.insert((*f, k));
                            }
                        }
                    }
                }
                for a in args {
                    scan_term(a, depth + 1, skolem, rule, prepay)?;
                }
            }
            Ok(())
        }

        for &(cid, _) in seeded_pairs {
            prepay(1)?;
            let rsrc = root_input_source(cid, arena);
            let cl = arena.get(cid);
            for (r_idx, rule) in rules.iter_mut().enumerate() {
                if rsrc == rule_sources[r_idx] {
                    continue;
                }
                // Skip pure type-guard closure clauses `¬g(X) ∨ g(ctor(X))`.
                if let Some(g) = rule.guard_sym {
                    if cl.lits.iter().all(|l| {
                        matches!(&l.atom, FoAtom::Pred(p, args) if *p == g && args.len() == 1)
                    }) {
                        continue;
                    }
                }
                for lit in &cl.lits {
                    match &lit.atom {
                        FoAtom::Pred(p, args) => {
                            if Some(*p) != rule.guard_sym && (1..=5).contains(&args.len()) {
                                for (k, a) in args.iter().enumerate() {
                                    if let FoTerm::App(c, _) = a {
                                        if rule.ctor_heads.contains(c) {
                                            rule.active_pos.insert((*p, k));
                                        }
                                    }
                                }
                            }
                            for a in args {
                                scan_term(a, 0, skolem, rule, &mut prepay)?;
                            }
                        }
                        FoAtom::Eq(l, r_t) => {
                            // Skip pure constructor-distinctness / injectivity axioms `ctor1(...) != ctor2(...)`.
                            let both_ctors = l
                                .head_sym()
                                .is_some_and(|h| rule.ctor_heads.contains(&h))
                                && r_t
                                    .head_sym()
                                    .is_some_and(|h| rule.ctor_heads.contains(&h));
                            if !both_ctors {
                                scan_term(l, 0, skolem, rule, &mut prepay)?;
                                scan_term(r_t, 0, skolem, rule, &mut prepay)?;
                            }
                        }
                    }
                }
            }
        }

        rules.retain(|r| !r.active_pos.is_empty());
        Ok(Self {
            rules,
            seen: HashSet::new(),
            pending: Vec::new(),
            splits_done: 0,
        })
    }

    /// Collect up to `MAX_EXHAUST_SPLITS_PER_GIVEN` new exhaustion instantiations triggered by
    /// ground conjecture-connected clause `lits`, verifying sort-guard presence via `has_guard`.
    /// Also wakes any previously seen active-position terms whose sort guard just arrived.
    pub(super) fn collect_splits(
        &mut self,
        lits: &[FoLit],
        skolem: &[bool],
        sym_sorts: &[u16],
        mut has_guard: impl FnMut(SymId, &FoTerm) -> bool,
    ) -> Vec<(ClauseId, FoSubst)> {
        if self.rules.is_empty() || self.splits_done >= MAX_EXHAUST_SPLITS_PER_PASS {
            return Vec::new();
        }
        let mut cands: Vec<(usize, FoTerm)> = Vec::new();

        // If `lits` is a positive ground unary sort guard `g(arg)`, collect matching pending terms
        // without deleting them until they are actually emitted (avoiding loss on cap overflow).
        if let [FoLit {
            positive: true,
            atom: FoAtom::Pred(g, args),
        }] = lits
        {
            if args.len() == 1 && args[0].is_ground() && !self.pending.is_empty() {
                let target = &args[0];
                for &(r_idx, ref pterm) in &self.pending {
                    if self.rules[r_idx].guard_sym == Some(*g)
                        && pterm == target
                        && !self.seen.contains(&(r_idx, pterm.clone()))
                        && !cands.iter().any(|(ri, t)| *ri == r_idx && t == pterm)
                    {
                        cands.push((r_idx, pterm.clone()));
                    }
                }
            }
        }

        fn collect_in_args(
            head: SymId,
            args: &[FoTerm],
            rules: &[ExhaustRule],
            seen: &HashSet<(usize, FoTerm)>,
            skolem: &[bool],
            sym_sorts: &[u16],
            cands: &mut Vec<(usize, FoTerm)>,
        ) {
            for (r_idx, rule) in rules.iter().enumerate() {
                for (k, arg) in args.iter().enumerate() {
                    if !rule.active_pos.contains(&(head, k)) {
                        continue;
                    }
                    if !arg.is_ground()
                        || arg.weight() > MAX_EXHAUST_TERM_WEIGHT
                        || term_sort(arg, sym_sorts) != rule.var.sort()
                        || skolem_nesting_depth(arg, skolem) > MAX_EXHAUST_SKOLEM_DEPTH
                        || arg.head_sym().is_some_and(|h| rule.ctor_heads.contains(&h))
                        || seen.contains(&(r_idx, arg.clone()))
                    {
                        continue;
                    }
                    if !cands.iter().any(|(ri, t)| *ri == r_idx && t == arg) {
                        cands.push((r_idx, arg.clone()));
                    }
                }
            }
        }

        fn visit_term(
            term: &FoTerm,
            depth: usize,
            rules: &[ExhaustRule],
            seen: &HashSet<(usize, FoTerm)>,
            skolem: &[bool],
            sym_sorts: &[u16],
            cands: &mut Vec<(usize, FoTerm)>,
        ) {
            if depth > 6 {
                return;
            }
            if let FoTerm::App(f, args) = term {
                collect_in_args(*f, args, rules, seen, skolem, sym_sorts, cands);
                for a in args {
                    visit_term(a, depth + 1, rules, seen, skolem, sym_sorts, cands);
                }
            }
        }

        for lit in lits {
            match &lit.atom {
                FoAtom::Pred(p, args) => {
                    collect_in_args(*p, args, &self.rules, &self.seen, skolem, sym_sorts, &mut cands);
                    for a in args {
                        visit_term(a, 0, &self.rules, &self.seen, skolem, sym_sorts, &mut cands);
                    }
                }
                FoAtom::Eq(l, r) => {
                    visit_term(l, 0, &self.rules, &self.seen, skolem, sym_sorts, &mut cands);
                    visit_term(r, 0, &self.rules, &self.seen, skolem, sym_sorts, &mut cands);
                }
            }
        }

        // Prefer lighter ground constants/Skolems first.
        cands.sort_by_key(|(ri, t)| (t.weight(), *ri));

        let mut out: Vec<(ClauseId, FoSubst)> = Vec::new();
        let mut added_here = 0usize;
        for (r_idx, arg) in cands {
            if added_here >= MAX_EXHAUST_SPLITS_PER_GIVEN
                || self.splits_done >= MAX_EXHAUST_SPLITS_PER_PASS
            {
                break;
            }
            let rule = &self.rules[r_idx];
            if let Some(g) = rule.guard_sym {
                if !has_guard(g, &arg) {
                    if self.pending.len() < MAX_PENDING_TERMS
                        && !self.pending.iter().any(|(ri, t)| *ri == r_idx && t == &arg)
                    {
                        self.pending.push((r_idx, arg));
                    }
                    continue;
                }
            }
            if let Some(pos) = self
                .pending
                .iter()
                .position(|(ri, t)| *ri == r_idx && t == &arg)
            {
                self.pending.swap_remove(pos);
            }
            self.seen.insert((r_idx, arg.clone()));
            self.splits_done += 1;
            added_here += 1;
            let mut s_main = FoSubst::new();
            s_main.bind(rule.var, arg.clone());
            out.push((rule.main_cid, s_main));
            for &(comp_cid, comp_var) in &rule.companions {
                let mut s_comp = FoSubst::new();
                s_comp.bind(comp_var, arg.clone());
                out.push((comp_cid, s_comp));
            }
        }
        out
    }
}
