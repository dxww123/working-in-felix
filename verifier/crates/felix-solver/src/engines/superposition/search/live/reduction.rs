//! Both strategies use the same reduction sequence. A branch only
//! controls which existing clauses are allowed to subsume a candidate.
use super::super::fvi::FeatureVector;
use super::{
    max_weight, subsumes_lits_metered, ClauseArena, ClauseId, FoLit, LiveSet, Selection,
};
use crate::engines::superposition::calculus::{
    binary_subsumption_resolve, condense_clause, deduplicate_literals,
    destructive_equality_resolve, forward_demodulate, forward_literal_rewrite,
    forward_subsumption_demodulate, isolated_var_unit_cut, multi_subsumption_resolve,
    subsumption_equality_resolve, unit_subsumption_resolve,
};
use crate::engines::superposition::ho_infer::{
    bool_eq_simplify, bool_narrow_simplify, flex_flex_simplify, is_bool_tautology,
    pure_pred_var_elim,
};
use crate::engines::superposition::ho_unif::{beta_reduce_clause, eta_reduce_clause};

impl LiveSet {
    fn simplify(
        &self,
        id: ClauseId,
        arena: &mut ClauseArena,
        policy: &Selection<'_>,
        allow: &impl Fn(ClauseId) -> bool,
    ) -> (ClauseId, usize) {
        let id = if !policy.ho.lam_bodies.is_empty() || !arena.dynamic_lam_bodies.is_empty() {
            let b = beta_reduce_clause(id, policy.ho, policy.fool, arena);
            eta_reduce_clause(b, policy.ho, policy.fool, &policy.sym_sorts, arena)
        } else {
            id
        };
        let id = if let Some(fs) = policy.fool {
            let s1 = bool_eq_simplify(id, policy.fool, arena);
            if !policy.ho.bool_ops.is_empty() {
                let s2 = bool_narrow_simplify(s1, fs, policy.ho, arena);
                if s2 != s1 {
                    bool_eq_simplify(s2, policy.fool, arena)
                } else {
                    s2
                }
            } else {
                s1
            }
        } else {
            id
        };
        let id = deduplicate_literals(id, arena);
        let id = if !policy.ho.pred_consts.is_empty() {
            pure_pred_var_elim(id, policy.ho, policy.fool, arena)
        } else {
            id
        };
        let id = if !policy.ho.const_default.is_empty() {
            flex_flex_simplify(id, policy.ho, arena)
        } else {
            id
        };
        let (id, c_cond) =
            condense_clause(id, &policy.sym_sorts, if policy.tier2 { 10 } else { 8 }, arena);
        let id = destructive_equality_resolve(id, arena);
        let (id, c1) = unit_subsumption_resolve(
            id,
            &self.units,
            &self.alive,
            &policy.sym_sorts,
            allow,
            arena,
        );
        if policy.tier2 && arena.get(id).lits.len() >= 2 {
            let (id2, c2) = isolated_var_unit_cut(
                id,
                &self.units,
                &self.alive,
                &policy.sym_sorts,
                allow,
                arena,
            );
            (id2, c_cond + c1 + c2)
        } else {
            (id, c_cond + c1)
        }
    }

    #[inline]
    fn post_shrink_ho_simplify(
        id: ClauseId,
        arena: &mut ClauseArena,
        policy: &Selection<'_>,
    ) -> ClauseId {
        let id = if !policy.ho.lam_bodies.is_empty() || !arena.dynamic_lam_bodies.is_empty() {
            let b = beta_reduce_clause(id, policy.ho, policy.fool, arena);
            eta_reduce_clause(b, policy.ho, policy.fool, &policy.sym_sorts, arena)
        } else {
            id
        };
        let r = if let Some(fs) = policy.fool {
            let s1 = bool_eq_simplify(id, policy.fool, arena);
            if !policy.ho.bool_ops.is_empty() {
                let s2 = bool_narrow_simplify(s1, fs, policy.ho, arena);
                if s2 != s1 {
                    bool_eq_simplify(s2, policy.fool, arena)
                } else {
                    s2
                }
            } else {
                s1
            }
        } else {
            id
        };
        let r = deduplicate_literals(r, arena);
        let r = if !policy.ho.pred_consts.is_empty() {
            pure_pred_var_elim(r, policy.ho, policy.fool, arena)
        } else {
            r
        };
        let r = if !policy.ho.const_default.is_empty() {
            flex_flex_simplify(r, policy.ho, arena)
        } else {
            r
        };
        let r = if policy.tier2 {
            condense_clause(r, &policy.sym_sorts, 8, arena).0
        } else {
            r
        };
        destructive_equality_resolve(r, arena)
    }

    fn demodulate(
        &self,
        id: ClauseId,
        arena: &mut ClauseArena,
        policy: &Selection<'_>,
        allow: &impl Fn(ClauseId) -> bool,
    ) -> (ClauseId, usize) {
        forward_demodulate(
            id,
            &self.rewrites,
            &self.alive,
            policy.skolem,
            policy.strategy.ordering,
            &policy.precedence,
            &policy.sym_sorts,
            allow,
            arena,
        )
    }

    pub(crate) fn reduce_candidate(
        &self,
        id: ClauseId,
        arena: &mut ClauseArena,
        policy: &Selection<'_>,
        allow: impl Fn(ClauseId) -> bool,
    ) -> (ClauseId, usize) {
        let cl = arena.get(id);
        if cl.is_tautology() || (policy.fool.is_some() && is_bool_tautology(cl, policy.fool)) {
            return (id, 0);
        }
        let (id, c1) = self.simplify(id, arena, policy, &allow);
        let cl = arena.get(id);
        if cl.is_tautology() || (policy.fool.is_some() && is_bool_tautology(cl, policy.fool)) {
            return (id, c1);
        }
        let (after, c2) = self.demodulate(id, arena, policy, &allow);
        if after == id {
            (id, c1 + c2)
        } else {
            let (final_id, c3) = self.simplify(after, arena, policy, &allow);
            (final_id, c1 + c2 + c3)
        }
    }

    pub(crate) fn reduce_given(
        &self,
        id: ClauseId,
        arena: &mut ClauseArena,
        policy: &Selection<'_>,
        allow: impl Fn(ClauseId) -> bool,
    ) -> (ClauseId, usize) {
        let sym_sorts = &policy.sym_sorts;
        let (mut cid, mut checks) = self.demodulate(id, arena, policy, &allow);
        if cid != id {
            cid = Self::post_shrink_ho_simplify(cid, arena, policy);
            let cl = arena.get(cid);
            if cl.is_tautology() || (policy.fool.is_some() && is_bool_tautology(cl, policy.fool)) {
                return (cid, checks);
            }
        }
        if policy.tier2 {
            cid = subsumption_equality_resolve(cid, sym_sorts, arena);
        }
        let (u_cid, u_checks) =
            unit_subsumption_resolve(cid, &self.units, &self.alive, sym_sorts, &allow, arena);
        checks += u_checks;
        let u_cid = if policy.tier2 && arena.get(u_cid).lits.len() >= 2 {
            let (iso_cid, iso_checks) =
                isolated_var_unit_cut(u_cid, &self.units, &self.alive, sym_sorts, &allow, arena);
            checks += iso_checks;
            iso_cid
        } else {
            u_cid
        };
        if u_cid != cid {
            cid = Self::post_shrink_ho_simplify(u_cid, arena, policy);
            let cl = arena.get(cid);
            if cl.is_tautology() || (policy.fool.is_some() && is_bool_tautology(cl, policy.fool)) {
                return (cid, checks);
            }
        }
        let (after_bin, bin_checks) =
            binary_subsumption_resolve(cid, &self.binary, &self.alive, sym_sorts, &allow, arena);
        checks += bin_checks;
        let mut reduced = if after_bin == cid {
            cid
        } else {
            let r = Self::post_shrink_ho_simplify(after_bin, arena, policy);
            let cl = arena.get(r);
            if cl.is_tautology() || (policy.fool.is_some() && is_bool_tautology(cl, policy.fool)) {
                return (r, checks);
            }
            let r = if policy.tier2 {
                subsumption_equality_resolve(r, sym_sorts, arena)
            } else {
                r
            };
            let (r, uc) =
                unit_subsumption_resolve(r, &self.units, &self.alive, sym_sorts, &allow, arena);
            checks += uc;
            r
        };
        if policy.tier2 && !self.binary.is_empty() && !arena.get(reduced).lits.is_empty() {
            let (after_flr, flr_checks) = forward_literal_rewrite(
                reduced,
                &self.binary,
                &self.alive,
                policy.strategy.ordering,
                &policy.precedence,
                sym_sorts,
                &allow,
                arena,
            );
            checks += flr_checks;
            if after_flr != reduced {
                let r = Self::post_shrink_ho_simplify(after_flr, arena, policy);
                let cl = arena.get(r);
                if cl.is_tautology()
                    || (policy.fool.is_some() && is_bool_tautology(cl, policy.fool))
                {
                    return (r, checks);
                }
                let r = subsumption_equality_resolve(r, sym_sorts, arena);
                let (r, uc) =
                    unit_subsumption_resolve(r, &self.units, &self.alive, sym_sorts, &allow, arena);
                checks += uc;
                reduced = r;
            }
        }
        if policy.tier2 && !arena.get(reduced).lits.is_empty() && !self.cond_rewrites.is_empty() {
            let (after_fsd, fsd_checks) = forward_subsumption_demodulate(
                reduced,
                &self.cond_rewrites,
                &self.units,
                &self.alive,
                policy.skolem,
                policy.strategy.ordering,
                &policy.precedence,
                sym_sorts,
                &allow,
                arena,
            );
            checks += fsd_checks;
            if after_fsd != reduced {
                let r = Self::post_shrink_ho_simplify(after_fsd, arena, policy);
                let cl = arena.get(r);
                if cl.is_tautology()
                    || (policy.fool.is_some() && is_bool_tautology(cl, policy.fool))
                {
                    return (r, checks);
                }
                let r = if policy.deep {
                    subsumption_equality_resolve(r, sym_sorts, arena)
                } else {
                    r
                };
                let r = if arena.get(r).lits.len() >= 2 {
                    let (b_r, bc) = binary_subsumption_resolve(
                        r,
                        &self.binary,
                        &self.alive,
                        sym_sorts,
                        &allow,
                        arena,
                    );
                    checks += bc;
                    if b_r != r {
                        let b_r = Self::post_shrink_ho_simplify(b_r, arena, policy);
                        let cl = arena.get(b_r);
                        if cl.is_tautology()
                            || (policy.fool.is_some() && is_bool_tautology(cl, policy.fool))
                        {
                            return (b_r, checks);
                        }
                        b_r
                    } else {
                        r
                    }
                } else {
                    r
                };
                let (r, uc) =
                    unit_subsumption_resolve(r, &self.units, &self.alive, sym_sorts, &allow, arena);
                checks += uc;
                reduced = r;
            }
        }
        if policy.tier2 && arena.get(reduced).lits.len() >= 3 && self.fvi.has_len_ge3() {
            let (max_iters, max_cands, max_visited) = if policy.deep {
                (4, 24, 1024)
            } else {
                (2, 12, 512)
            };
            let (after_multi, multi_checks) = multi_subsumption_resolve(
                reduced,
                &self.active,
                &self.alive,
                &self.fvi,
                sym_sorts,
                max_iters,
                max_cands,
                max_visited,
                &allow,
                arena,
            );
            checks += multi_checks;
            if after_multi != reduced {
                let r = Self::post_shrink_ho_simplify(after_multi, arena, policy);
                let cl = arena.get(r);
                if cl.is_tautology()
                    || (policy.fool.is_some() && is_bool_tautology(cl, policy.fool))
                {
                    return (r, checks);
                }
                let r = subsumption_equality_resolve(r, sym_sorts, arena);
                let r = if arena.get(r).lits.len() >= 2 {
                    let (b_r, bc) = binary_subsumption_resolve(
                        r,
                        &self.binary,
                        &self.alive,
                        sym_sorts,
                        &allow,
                        arena,
                    );
                    checks += bc;
                    if b_r != r {
                        let b_r = Self::post_shrink_ho_simplify(b_r, arena, policy);
                        let cl = arena.get(b_r);
                        if cl.is_tautology()
                            || (policy.fool.is_some() && is_bool_tautology(cl, policy.fool))
                        {
                            return (b_r, checks);
                        }
                        b_r
                    } else {
                        r
                    }
                } else {
                    r
                };
                let (r, uc) =
                    unit_subsumption_resolve(r, &self.units, &self.alive, sym_sorts, &allow, arena);
                checks += uc;
                reduced = r;
            }
        }
        (reduced, checks)
    }

    pub(crate) fn subsumed(
        &self,
        lits: &[FoLit],
        arena: &ClauseArena,
        skip_id: Option<ClauseId>,
        sym_sorts: &[u16],
        checks_out: &mut usize,
        allow: impl Fn(ClauseId) -> bool,
    ) -> bool {
        let mut unit_checks = 0usize;
        if self.units.subsumes_if(
            lits,
            &self.alive,
            skip_id,
            sym_sorts,
            &mut unit_checks,
            &allow,
        ) {
            *checks_out = unit_checks;
            return true;
        }
        if lits.len() < 2 || self.fvi.is_empty() {
            *checks_out = unit_checks;
            return false;
        }
        let fv = FeatureVector::from_lits(lits);
        let max = max_weight(lits);
        let mut cands = Vec::new();
        let mut visited = 0usize;
        let alive = &self.alive;
        let active = &self.active;
        self.fvi.find_subsumers(
            &fv,
            64,
            1024,
            &mut visited,
            |slot| {
                if !alive[slot] {
                    return false;
                }
                let entry = &active[slot];
                skip_id != Some(entry.cid) && entry.max_lit_weight <= max && allow(entry.cid)
            },
            &mut cands,
        );
        let mut total_steps = 0usize;
        let mut checked = unit_checks + visited / 16;
        for slot in cands {
            if total_steps >= 256 {
                break;
            }
            let entry = &self.active[slot];
            checked += 1;
            let mut steps = 0usize;
            if subsumes_lits_metered(
                &arena.get(entry.cid).lits,
                lits,
                sym_sorts,
                &mut steps,
            ) {
                *checks_out = checked + (total_steps + steps) / 4;
                return true;
            }
            total_steps += steps;
        }
        *checks_out = checked + total_steps / 4;
        false
    }
}
