//! Encode ground disjunctions, mixed watchers and conditional conflicts.
//! A repeated SAT clause is redundant, but the original proof stays in the arena.
use super::*;
use super::super::calculus::deduplicate_literals;
use std::cmp::Ordering;

/// Variable-oblivious structural comparison so symmetric equalities (`f(x) = g(y)` vs `g(a) = f(b)`)
/// orient consistently before α-renaming in `canonicalize_component`.
fn term_shape_cmp(a: &FoTerm, b: &FoTerm) -> Ordering {
    match (a, b) {
        (FoTerm::Var(va), FoTerm::Var(vb)) => va.sort().cmp(&vb.sort()),
        (FoTerm::Var(_), FoTerm::App(_, _)) => Ordering::Less,
        (FoTerm::App(_, _), FoTerm::Var(_)) => Ordering::Greater,
        (FoTerm::App(sa, aa), FoTerm::App(sb, ab)) => sa
            .cmp(sb)
            .then_with(|| aa.len().cmp(&ab.len()))
            .then_with(|| {
                for (xa, xb) in aa.iter().zip(ab.iter()) {
                    let c = term_shape_cmp(xa, xb);
                    if c != Ordering::Equal {
                        return c;
                    }
                }
                Ordering::Equal
            }),
    }
}

fn term_has_nonground_skolem(term: &FoTerm, is_skolem: &impl Fn(SymId) -> bool) -> bool {
    match term {
        FoTerm::Var(_) => false,
        FoTerm::App(sym, args) => {
            if is_skolem(*sym) && !args.is_empty() && !args.iter().all(FoTerm::is_ground) {
                return true;
            }
            args.iter().any(|a| term_has_nonground_skolem(a, is_skolem))
        }
    }
}

fn lit_has_nonground_skolem(lit: &FoLit, is_skolem: &impl Fn(SymId) -> bool) -> bool {
    match &lit.atom {
        FoAtom::Pred(_, args) => args.iter().any(|a| term_has_nonground_skolem(a, is_skolem)),
        FoAtom::Eq(l, r) => {
            term_has_nonground_skolem(l, is_skolem) || term_has_nonground_skolem(r, is_skolem)
        }
    }
}

fn rename_term_canon(
    term: &FoTerm,
    vmap: &mut HashMap<VarId, VarId>,
    var_map: &mut Vec<VarId>,
    var_sorts: &mut Vec<u16>,
) -> FoTerm {
    match term {
        FoTerm::Var(v) => {
            let nv = *vmap.entry(*v).or_insert_with(|| {
                let idx = var_map.len() as u32;
                let sort = v.sort();
                var_map.push(*v);
                var_sorts.push(sort);
                VarId::new(idx, sort)
            });
            FoTerm::Var(nv)
        }
        FoTerm::App(sym, args) => FoTerm::App(
            *sym,
            args.iter()
                .map(|a| rename_term_canon(a, vmap, var_map, var_sorts))
                .collect(),
        ),
    }
}

/// α-canonicalize one non-ground variable-disjoint component so structurally identical
/// components across clauses share a single SAT variable in `Avatar::comp_to_var`.
/// Returns `(comp, lit_map, var_map)` where `lit_map[k] = (orig_lit_idx, eq_flipped)`
/// and `var_map[j] = orig_var_id` mapped to canonical `VarId(j, sort_j)`.
fn canonicalize_component(
    clause_lits: &[FoLit],
    idxs: &[usize],
) -> (AvatarComp, Vec<(usize, bool)>, Vec<VarId>) {
    let mut ordered: Vec<usize> = idxs.to_vec();
    ordered.sort_by_key(|&i| {
        let l = &clause_lits[i];
        let head = match &l.atom {
            FoAtom::Pred(s, args) => (0u8, s.0, args.len()),
            FoAtom::Eq(_, _) => (1u8, 0, 2),
        };
        (l.positive, head, l.weight(), i)
    });
    let mut vmap: HashMap<VarId, VarId> = HashMap::new();
    let mut var_map: Vec<VarId> = Vec::new();
    let mut var_sorts: Vec<u16> = Vec::new();
    let mut norm_lits: Vec<FoLit> = Vec::with_capacity(ordered.len());
    let mut lit_map: Vec<(usize, bool)> = Vec::with_capacity(ordered.len());
    for orig_idx in ordered {
        let l = &clause_lits[orig_idx];
        let (atom, eq_flipped) = match &l.atom {
            FoAtom::Pred(sym, args) => {
                let nargs = args
                    .iter()
                    .map(|a| rename_term_canon(a, &mut vmap, &mut var_map, &mut var_sorts))
                    .collect();
                (FoAtom::Pred(*sym, nargs), false)
            }
            FoAtom::Eq(lhs, rhs) => {
                let pre_flip = term_shape_cmp(lhs, rhs) == Ordering::Greater;
                let (first, second) = if pre_flip { (rhs, lhs) } else { (lhs, rhs) };
                let nl = rename_term_canon(first, &mut vmap, &mut var_map, &mut var_sorts);
                let nr = rename_term_canon(second, &mut vmap, &mut var_map, &mut var_sorts);
                if nl <= nr {
                    (FoAtom::Eq(nl, nr), pre_flip)
                } else {
                    (FoAtom::Eq(nr, nl), !pre_flip)
                }
            }
        };
        norm_lits.push(FoLit {
            positive: l.positive,
            atom,
        });
        lit_map.push((orig_idx, eq_flipped));
    }
    (
        AvatarComp {
            lits: norm_lits,
            var_sorts,
        },
        lit_map,
        var_map,
    )
}

impl Avatar {
    fn intern(
        &mut self,
        lit: &FoLit,
        max_vars: usize,
        is_cc_safe: impl Fn(SymId) -> bool,
    ) -> Option<u32> {
        let key = lit.atom.canonical_eq_key();
        let var = if let Some(v) = self.atom_to_var.get(&key) {
            *v
        } else {
            if self.atoms.len() >= max_vars {
                return None;
            }
            let v = self.sat.ensure_var();
            match &key {
                FoAtom::Eq(_, _) => {
                    self.euf_eq_count += 1;
                    self.euf_dirty = true;
                }
                FoAtom::Pred(sym, args) if !args.is_empty() && is_cc_safe(*sym) => {
                    self.euf_dirty = true;
                }
                _ => {}
            }
            self.atom_to_var.insert(key.clone(), v);
            self.atoms.push(SatAtom::Ground(key));
            v
        };
        Some(make_lit(var, lit.positive))
    }

    pub(super) fn feed_ground_unit(
        &mut self,
        pass: &mut Pass<'_>,
        id: ClauseId,
    ) -> Result<(), End> {
        if self.euf_eq_count == 0
            || self.sat.clauses.len() >= pass.max_sat_clauses().min(4096)
            || matches!(pass.arena.get(id).origin, StepOrigin::AvatarAssume)
        {
            return Ok(());
        }
        let lit = &pass.arena.get(id).lits[0];
        let Some(&v) = self.atom_to_var.get(&lit.atom.canonical_eq_key()) else {
            return Ok(());
        };
        let sl = make_lit(v, lit.positive);
        self.add_ground(pass, id, vec![sl], false)
    }

    pub(super) fn partition(&mut self, pass: &mut Pass<'_>, id: ClauseId) -> Result<bool, End> {
        let max_vars = if pass.is_deep() { 768 } else { MAX_AVATAR_VARS };
        let max_watchers = if pass.is_deep() { 768 } else { 256 };
        let (lit_len, ground_cnt, ng_cnt) = {
            let lits = &pass.arena.get(id).lits;
            let g = lits.iter().filter(|l| l.atom.is_ground()).count();
            (lits.len(), g, lits.len() - g)
        };
        let sat_cap = pass.max_sat_clauses().min(if pass.is_deep() { 6144 } else { 4096 });

        if ng_cnt == 0 && lit_len <= 10 && self.sat.clauses.len() < sat_cap {
            // Pre-check `max_vars` and arena room BEFORE mutating `self.sat` or `self.atoms`.
            let lits = pass.arena.get(id).lits.clone();
            let mut unseen: HashSet<FoAtom> = HashSet::new();
            for lit in &lits {
                let key = lit.atom.canonical_eq_key();
                if !self.atom_to_var.contains_key(&key) {
                    unseen.insert(key);
                }
            }
            if self.atoms.len() + unseen.len() > max_vars {
                return Ok(false);
            }
            if !pass.has_arena_room() && !self.assertions[id.0 as usize].is_empty() {
                return Ok(false);
            }
            let Some(encoded) = lits
                .iter()
                .map(|lit| self.intern(lit, max_vars, |s| pass.is_cc_safe(s)))
                .collect::<Option<Vec<_>>>()
            else {
                return Ok(false);
            };
            self.add_ground(pass, id, encoded, false)?;
            return Ok(true);
        }

        // Check variable-disjoint component splitting (`C_1(x̄_1) ∨ ... ∨ C_k(x̄_k)` and
        // mixed ground + non-ground `g_1 ∨ ... ∨ C(x̄)`): split atomically into SAT without Skolems!
        let max_comps = if pass.is_tier2() { 10 } else { 8 };
        let max_comp_split_lits = if pass.is_deep() { 14 } else { 12 };
        if ng_cnt >= 1
            && (ng_cnt >= 2 || ground_cnt >= 1)
            && lit_len <= max_comp_split_lits
            && self.sat.clauses.len() < sat_cap
            && self.atoms.len() < max_vars
        {
            let comps = partition_var_disjoint_components(&pass.arena.get(id).lits);
            let ng_count = comps.iter().filter(|(_, vs)| !vs.is_empty()).count();
            if (ng_count >= 2 || (ng_count == 1 && ground_cnt >= 1))
                && comps.len() >= 2
                && comps.len() <= max_comps
            {
                let lits = pass.arena.get(id).lits.clone();
                if self.split_nonground(pass, id, &lits, &comps, max_vars)? {
                    return Ok(true);
                }
            }
        }

        if ground_cnt == 0 || ground_cnt > 6 || self.watchers.len() >= max_watchers {
            return Ok(false);
        }
        let lits = pass.arena.get(id).lits.clone();
        let mut ground = Vec::with_capacity(ground_cnt);
        let mut other = Vec::with_capacity(ng_cnt);
        let mut unseen: HashSet<FoAtom> = HashSet::new();
        for (i, lit) in lits.iter().enumerate() {
            if lit.atom.is_ground() {
                ground.push(i);
                let key = lit.atom.canonical_eq_key();
                if !self.atom_to_var.contains_key(&key) {
                    unseen.insert(key);
                }
            } else {
                other.push(i);
            }
        }
        if self.atoms.len() + unseen.len() > max_vars {
            return Ok(false);
        }
        let mut ground_lits = Vec::with_capacity(ground.len());
        for i in ground {
            let Some(sl) = self.intern(&lits[i], max_vars, |s| pass.is_cc_safe(s)) else {
                return Ok(false);
            };
            ground_lits.push((i, sl));
        }
        self.watchers.push(SplitWatcher {
            cid: id,
            ground_lits,
            nonground_idxs: other,
            stripped_cid: None,
        });
        if self.sat.has_complete_model() {
            self.fire(pass, self.watchers.len() - 1)?;
        } else {
            self.solve_model(pass, false)?;
        }
        Ok(true)
    }

    fn split_nonground(
        &mut self,
        pass: &mut Pass<'_>,
        id: ClauseId,
        lits: &[FoLit],
        comps: &[(Vec<usize>, Vec<VarId>)],
        max_vars: usize,
    ) -> Result<bool, End> {
        if !pass.has_arena_room() {
            return Ok(false);
        }
        // Validate eligibility & canonicalize every component before mutating SAT or arena.
        enum PrepPart {
            Ground {
                parent_lit_idx: usize,
                positive: bool,
            },
            Comp {
                comp: AvatarComp,
                lit_map: Vec<(usize, bool)>,
                var_map: Vec<VarId>,
            },
        }
        let mut prepared = Vec::with_capacity(comps.len());
        let mut new_ground: HashSet<FoAtom> = HashSet::new();
        let mut new_comps: HashSet<AvatarComp> = HashSet::new();

        for (idxs, vars) in comps {
            if vars.is_empty() {
                if idxs.len() != 1 {
                    return Ok(false);
                }
                let idx = idxs[0];
                let key = lits[idx].atom.canonical_eq_key();
                if !self.atom_to_var.contains_key(&key) {
                    new_ground.insert(key.clone());
                }
                prepared.push(PrepPart::Ground {
                    parent_lit_idx: idx,
                    positive: lits[idx].positive,
                });
            } else {
                let (max_comp_lits, max_comp_vars) = if pass.is_tier2() { (6, 6) } else { (4, 4) };
                if idxs.len() > max_comp_lits || vars.len() > max_comp_vars {
                    return Ok(false);
                }
                if idxs
                    .iter()
                    .any(|&i| lit_has_nonground_skolem(&lits[i], &|s| pass.is_skolem(s)))
                {
                    return Ok(false);
                }
                let (comp, lit_map, var_map) = canonicalize_component(lits, idxs);
                if !self.comp_to_var.contains_key(&comp) {
                    new_comps.insert(comp.clone());
                }
                prepared.push(PrepPart::Comp {
                    comp,
                    lit_map,
                    var_map,
                });
            }
        }
        if self.atoms.len() + new_ground.len() + new_comps.len() > max_vars {
            return Ok(false);
        }

        // Pre-check tautology and already-seen SAT clauses BEFORE mutating `sat` / `atoms` / `avatar_comps`.
        let support = self.assertions[id.0 as usize].clone();
        {
            let mut pre_lits: Vec<u32> = support.iter().copied().map(lit_neg).collect();
            let mut all_existing = true;
            for p in &prepared {
                match p {
                    PrepPart::Ground {
                        parent_lit_idx,
                        positive,
                    } => {
                        let key = lits[*parent_lit_idx].atom.canonical_eq_key();
                        if let Some(&v) = self.atom_to_var.get(&key) {
                            pre_lits.push(make_lit(v, *positive));
                        } else {
                            all_existing = false;
                        }
                    }
                    PrepPart::Comp { comp, .. } => {
                        if let Some(&v) = self.comp_to_var.get(comp) {
                            pre_lits.push(make_lit(v, true));
                        } else {
                            all_existing = false;
                        }
                    }
                }
            }
            if pre_lits.iter().any(|&sl| pre_lits.contains(&lit_neg(sl))) {
                return Ok(true);
            }
            if all_existing {
                pre_lits.sort_unstable();
                pre_lits.dedup();
                if self.conflicts.contains(&pre_lits) {
                    return Ok(true);
                }
            }
        }

        // All checks passed: intern every component atomically and emit `StepOrigin::AvatarSplit`.
        let mut encoded: Vec<u32> = Vec::with_capacity(prepared.len());
        let mut parts: Vec<SplitPart> = Vec::with_capacity(prepared.len());
        for p in prepared {
            match p {
                PrepPart::Ground {
                    parent_lit_idx,
                    positive,
                } => {
                    let Some(sl) =
                        self.intern(&lits[parent_lit_idx], max_vars, |s| pass.is_cc_safe(s))
                    else {
                        return Ok(false);
                    };
                    debug_assert_eq!(lit_is_pos(sl), positive);
                    encoded.push(sl);
                    parts.push(SplitPart::Ground { parent_lit_idx });
                }
                PrepPart::Comp {
                    comp,
                    lit_map,
                    var_map,
                } => {
                    let (v, comp_id) = if let Some(&v) = self.comp_to_var.get(&comp) {
                        let SatAtom::Comp(cid) = self.atoms[v] else {
                            unreachable!();
                        };
                        (v, cid)
                    } else {
                        let cid = pass.arena.avatar_comps.len() as u32;
                        pass.arena.avatar_comps.push(comp.clone());
                        // Default phase `false` avoids activating unconstrained non-ground components.
                        let v = self.sat.ensure_var_with_phase(false);
                        self.atoms.push(SatAtom::Comp(cid));
                        self.comp_to_var.insert(comp, v);
                        (v, cid)
                    };
                    encoded.push(make_lit(v, true));
                    parts.push(SplitPart::Comp {
                        comp_id,
                        lit_map,
                        var_map,
                    });
                }
            }
        }

        encoded.extend(support.iter().copied().map(lit_neg));
        if encoded.iter().any(|&sl| encoded.contains(&lit_neg(sl))) {
            return Ok(true);
        }
        encoded.sort_unstable();
        encoded.dedup();
        if !self.conflicts.insert(encoded.clone()) {
            return Ok(true);
        }
        let assumed: Vec<SatLit> = support.iter().map(|&sl| self.sat_literal(sl)).collect();
        let sat_lits: Vec<SatLit> = encoded.iter().map(|&sl| self.sat_literal(sl)).collect();
        let split_cid = pass.arena.alloc(
            Vec::new(),
            StepOrigin::AvatarSplit {
                parent: id,
                assumed,
                parts,
            },
            0,
            0,
        );
        pass.arena.sat_clauses.insert(split_cid, sat_lits);
        self.refresh(&pass.arena);
        match self
            .sat
            .add_clause_dynamic(encoded, SatClauseProof::Input(split_cid))
        {
            Err(root) => Err(self.close(pass, root)),
            Ok((_, backtracked)) if backtracked || !self.sat.has_complete_model() => {
                self.solve_model(pass, false)?;
                Ok(true)
            }
            Ok(_) => Ok(true),
        }
    }

    pub(super) fn export(
        &mut self,
        pass: &mut Pass<'_>,
        id: ClauseId,
        conflict: bool,
    ) -> Result<(), End> {
        self.add_ground(pass, id, Vec::new(), conflict)
    }

    fn add_ground(
        &mut self,
        pass: &mut Pass<'_>,
        id: ClauseId,
        mut encoded: Vec<u32>,
        conflict: bool,
    ) -> Result<(), End> {
        let support = &self.assertions[id.0 as usize];
        encoded.extend(support.iter().copied().map(lit_neg));
        if !conflict && encoded.iter().any(|&sl| encoded.contains(&lit_neg(sl))) {
            return Ok(());
        }
        encoded.sort_unstable();
        encoded.dedup();
        if !self.conflicts.insert(encoded.clone()) && !conflict {
            return Ok(());
        }

        let exported = if support.is_empty() {
            if pass.arena.get(id).lits.len() > encoded.len() {
                if !pass.has_arena_room() {
                    return Err(End::Limit);
                }
                let dedup = deduplicate_literals(id, &mut pass.arena);
                self.refresh(&pass.arena);
                dedup
            } else {
                id
            }
        } else {
            if !pass.has_arena_room() {
                return Err(End::Limit);
            }
            let assumed: Vec<SatLit> = support.iter().map(|&sl| self.sat_literal(sl)).collect();
            let has_comp = assumed.iter().any(|sl| matches!(sl.atom, SatAtom::Comp(_)));
            if has_comp {
                let mut sat_lits: Vec<SatLit> = support
                    .iter()
                    .map(|&sl| self.sat_literal(lit_neg(sl)))
                    .collect();
                for lit in &pass.arena.get(id).lits {
                    let g = SatLit::ground(lit);
                    if !sat_lits.iter().any(|l| {
                        l.positive == g.positive && l.atom.canonical_key() == g.atom.canonical_key()
                    }) {
                        sat_lits.push(g);
                    }
                }
                let cid = pass.arena.alloc(
                    Vec::new(),
                    StepOrigin::AvatarExport { inner: id, assumed },
                    0,
                    0,
                );
                pass.arena.sat_clauses.insert(cid, sat_lits);
                self.refresh(&pass.arena);
                cid
            } else {
                let mut literals: Vec<FoLit> = support
                    .iter()
                    .map(|&sl| self.ground_literal(lit_neg(sl)))
                    .collect();
                for lit in &pass.arena.get(id).lits {
                    if !literals
                        .iter()
                        .any(|l| l.positive == lit.positive && l.atom.eq_mod_symm(&lit.atom))
                    {
                        literals.push(lit.clone());
                    }
                }
                let cid = pass.arena.alloc(
                    literals,
                    StepOrigin::AvatarExport { inner: id, assumed },
                    0,
                    0,
                );
                self.refresh(&pass.arena);
                cid
            }
        };
        match self
            .sat
            .add_clause_dynamic(encoded, SatClauseProof::Input(exported))
        {
            Err(root) => Err(self.close(pass, root)),
            Ok((_, backtracked)) if conflict || backtracked || !self.sat.has_complete_model() => {
                self.solve_model(pass, conflict)
            }
            Ok(_) => Ok(()),
        }
    }

    pub(super) fn sat_literal(&self, sl: u32) -> SatLit {
        SatLit {
            positive: lit_is_pos(sl),
            atom: self.atoms[lit_var(sl)].clone(),
        }
    }

    pub(super) fn ground_literal(&self, sl: u32) -> FoLit {
        match &self.atoms[lit_var(sl)] {
            SatAtom::Ground(atom) => FoLit {
                positive: lit_is_pos(sl),
                atom: atom.clone(),
            },
            SatAtom::Comp(_) => unreachable!("ground_literal called on Comp SAT var"),
        }
    }

    fn solve_model(&mut self, pass: &mut Pass<'_>, conflict: bool) -> Result<(), End> {
        let max_switches = if pass.is_deep() {
            384
        } else {
            MAX_MODEL_SWITCHES
        };
        const MAX_EUF_ROUNDS: usize = 16;
        const MAX_EUF_NODES: usize = 1024;
        const MAX_EUF_VISITS: usize = 2048;
        let mut euf_rounds = 0usize;
        loop {
            let rem_work = pass.remaining_work();
            let rem_clauses = pass.max_sat_clauses().saturating_sub(self.sat.clauses.len());
            let max_confl = rem_work
                .saturating_mul(4)
                .min(rem_clauses)
                .min(MAX_SAT_CONFLICTS_PER_SOLVE);
            if max_confl == 0 {
                return Err(if rem_clauses == 0 {
                    End::Limit
                } else {
                    End::Work
                });
            }
            match self.sat.solve_for_model(max_confl) {
                SatModelOutcome::Unsat(root) => {
                    let c_work = (self.sat.last_conflicts / 4).min(rem_work);
                    if c_work > 0 {
                        let _ = pass.charge(c_work);
                    }
                    return Err(self.close(pass, root));
                }
                SatModelOutcome::BudgetExceeded => {
                    let c_work = (self.sat.last_conflicts / 4).max(1).min(rem_work);
                    let _ = pass.charge(c_work);
                    return Err(if rem_clauses <= max_confl
                        && rem_clauses < rem_work.saturating_mul(4)
                    {
                        End::Limit
                    } else {
                        End::Work
                    });
                }
                SatModelOutcome::Sat => {
                    pass.charge((self.sat.last_conflicts / 4).max(1))?;
                }
            }
            // In-loop Ground EUF conflict check: reject equality-inconsistent SAT models
            // (`a = b, b = c, a ≠ c` or `a = b, P(a), ¬P(b)`) before saturation spends work on them.
            if euf_rounds < MAX_EUF_ROUNDS && !self.euf_disabled && self.euf_eq_count > 0 {
                let should_rebuild = self.euf_dirty
                    && (conflict
                        || self.euf_tpl.is_none()
                        || self.atoms.len().saturating_sub(self.euf_built_atoms)
                            >= (self.euf_built_atoms / 4).max(1));
                if should_rebuild {
                    self.euf_dirty = false;
                    self.euf_built_atoms = self.atoms.len();
                    pass.charge((self.atoms.len() / 64).max(1))?;
                    if let Some(tpl) = EufTemplate::try_build(
                        &self.atoms,
                        |s| pass.is_cc_safe(s),
                        MAX_EUF_NODES,
                        MAX_EUF_VISITS,
                    ) {
                        let n = tpl.nodes.len();
                        self.euf_scratch = Some(FoEuf::new(n));
                        self.euf_tpl = Some(tpl);
                    } else {
                        self.euf_tpl = None;
                        self.euf_scratch = None;
                        self.euf_disabled = true;
                    }
                }
                let euf_confls =
                    if let (Some(tpl), Some(euf)) = (&self.euf_tpl, &mut self.euf_scratch) {
                        let check_weight =
                            (tpl.nodes.len() + tpl.eq_var_ids.len() + tpl.pred_atom_count).max(1);
                        self.euf_check_credit += check_weight;
                        let units = self.euf_check_credit / 512;
                        self.euf_check_credit %= 512;
                        if units > 0 {
                            pass.charge(units)?;
                        }
                        check_euf_conflicts(tpl, euf, &self.sat, &self.atoms, 4)
                    } else {
                        Vec::new()
                    };
                if !euf_confls.is_empty() {
                    pass.charge(1)?;
                    let mut added_any = false;
                    for (mut sat_lits, fo_lits) in euf_confls {
                        sat_lits.sort_unstable();
                        sat_lits.dedup();
                        if sat_lits.is_empty() || !self.conflicts.insert(sat_lits.clone()) {
                            continue;
                        }
                        if !pass.has_arena_room() {
                            return Err(End::Limit);
                        }
                        let lemma_cid =
                            pass.arena.alloc(fo_lits, StepOrigin::GroundEufLemma, 0, 0);
                        self.refresh(&pass.arena);
                        added_any = true;
                        if let Err(root) = self
                            .sat
                            .add_clause_dynamic(sat_lits, SatClauseProof::EufLemma(lemma_cid))
                        {
                            return Err(self.close(pass, root));
                        }
                    }
                    if added_any {
                        euf_rounds += 1;
                        continue;
                    }
                }
            }
            if conflict {
                self.switches += 1;
                if self.switches > max_switches {
                    return Err(End::Work);
                }
            }
            return self.sync_model(pass);
        }
    }

    fn close(&mut self, pass: &mut Pass<'_>, root: usize) -> End {
        let chain = self.sat.analyze_level0_unsat(root);
        let final_id = self.sat.clauses.len();
        self.sat.clauses.push(SatClause {
            lits: vec![],
            proof: SatClauseProof::Derived(chain),
        });
        // Let the pass account for playback while the proof owns the arena.
        let mut arena = std::mem::replace(&mut pass.arena, ClauseArena::new());
        let empty = materialize_sat_proof_atoms(
            final_id,
            &self.sat.clauses,
            &self.atoms,
            &mut arena,
            &mut HashMap::new(),
            || pass.charge(1).is_ok(),
        );
        pass.arena = arena;
        empty
            .filter(|&id| pass.arena.is_empty_refutation(id))
            .map_or(End::Work, End::Refuted)
    }
}
