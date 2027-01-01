//! Index and select visible lemmas for internal compiler obligations.
use super::*;

#[cfg(test)]
mod tests;

impl EligibleLemmaIndex {
    /// A seed can be a later sibling and can even see its own dependencies
    /// in a different order. Preserve its expensive term analysis and repair
    /// only the order of already-indexed references, once per new view.
    fn align(&mut self, order: &SearchOrder, lemmas: &[CurrentModuleLemmaEntry]) {
        if self.order.same_view(order) {
            return;
        }
        for bucket in self
            .by_prem
            .values_mut()
            .chain(self.by_concl.values_mut())
            .chain(self.by_zero_prem_eq_side.values_mut())
            .chain(self.zero_prem_or_by_concl.values_mut())
            .chain([&mut self.zero_concl, &mut self.zero_prem_non_eq])
        {
            bucket.sort_unstable_by_key(|&i| (order.owner(lemmas[i].0), i));
        }
        self.order = order.clone();
    }
}

impl ModuleDriver {
    /// Lazily synchronize the inverted index over `self.current_module_lemmas`
    /// (`R16-G7-P1-5`), computing `term_is_fof_compatible` and `is_zero_prem_non_eq`
    /// ONCE per lemma only on modules that actually issue an internal compiler ATP query.
    fn sync_eligible_lemma_index(&self) {
        let mut idx = self.eligible_lemma_index.borrow_mut();
        if idx.indexed_len > self.current_module_lemmas.len() {
            idx.clear();
        }
        let order = &self.search_order;
        idx.align(order, &self.current_module_lemmas);
        let start = idx.indexed_len;
        let end = self.current_module_lemmas.len();
        if start == end {
            return;
        }
        // Within one owner both the artifact and seed preserve declaration order.
        let rank = |i: usize| order.owner(self.current_module_lemmas[i].0);
        let insert_in_owner_order = |bucket: &mut Vec<usize>, i: usize| {
            let owner = rank(i);
            if bucket.last().is_some_and(|&last| rank(last) > owner) {
                let position = bucket.partition_point(|&j| rank(j) <= owner);
                bucket.insert(position, i);
            } else {
                bucket.push(i);
            }
        };
        for i in start..end {
            let (_owner, marker, prem_g, concl_g) = &self.current_module_lemmas[i];
            let (is_fof, is_zero_prem_non_eq, eq_sides, is_zero_prem_or) =
                if let Some(fact) = self.facts.get(marker) {
                    let fof = crate::tptp::term_is_fof_compatible(&self.closure, fact.term());
                    if fof && prem_g.is_empty() && !concl_g.is_empty() {
                        let mut body = fact.term();
                        while let CanonicalTerm::Forall(_, b) = body {
                            body = b;
                        }
                        let zne = !matches!(body, CanonicalTerm::Eq(CoreType::Set, _, _));
                        let sides = match body {
                            CanonicalTerm::Eq(CoreType::Prop | CoreType::Set, l, r) => {
                                let mut lg = Vec::new();
                                let mut rg = Vec::new();
                                collect_global_ids(l, &mut lg);
                                collect_global_ids(r, &mut rg);
                                let lset: std::collections::BTreeSet<GlobalId> =
                                    lg.into_iter().collect();
                                let rset: std::collections::BTreeSet<GlobalId> =
                                    rg.into_iter().collect();
                                Some((lset, rset))
                            }
                            _ => None,
                        };
                        let z_or = matches!(body, CanonicalTerm::Or(_, _));
                        (fof, zne, sides, z_or)
                    } else {
                        (fof, false, None, false)
                    }
                } else {
                    (false, false, None, false)
                };
            idx.is_fof.push(is_fof);
            idx.is_zero_prem_non_eq.push(is_zero_prem_non_eq);
            if is_fof {
                for &g in prem_g {
                    insert_in_owner_order(idx.by_prem.entry(g).or_default(), i);
                }
                if concl_g.is_empty() {
                    insert_in_owner_order(&mut idx.zero_concl, i);
                } else {
                    for &g in concl_g {
                        insert_in_owner_order(idx.by_concl.entry(g).or_default(), i);
                    }
                }
                if is_zero_prem_non_eq {
                    insert_in_owner_order(&mut idx.zero_prem_non_eq, i);
                }
                if let Some((ref lset, ref rset)) = eq_sides {
                    for &g in lset.iter().chain(rset.iter()) {
                        insert_in_owner_order(idx.by_zero_prem_eq_side.entry(g).or_default(), i);
                    }
                }
                if is_zero_prem_or {
                    for &g in concl_g {
                        insert_in_owner_order(idx.zero_prem_or_by_concl.entry(g).or_default(), i);
                    }
                }
            }
            idx.zero_prem_eq_sides.push(eq_sides);
        }
        idx.indexed_len = end;
    }

    /// Construct a single typed fallback for both search and diagnostic output.
    /// Only the checker can authorize the source lemma and its intrinsic axioms.
    pub(super) fn internal_fallback(
        &self,
        ctx: &ProofContext<GlobalId>,
        goal: &ScopedCheckedCore<GlobalId>,
        excluded: &[CanonicalTerm<GlobalId>],
        direct: &[Premise],
    ) -> Vec<Premise> {
        let lemmas = self.collect_eligible_internal_lemmas(ctx, goal, excluded, direct);
        let mut needed = BTreeSet::new();
        for (_, fact) in &lemmas {
            needed.extend(felix_core::foundation_axiom_dependencies(fact.term()));
        }
        let mut work: Vec<_> = needed.iter().copied().collect();
        while let Some(tag) = work.pop() {
            let ax = self.foundation.axiom_frozen(tag);
            for dep in felix_core::foundation_axiom_dependencies(ax.term()) {
                if needed.insert(dep) {
                    work.push(dep);
                }
            }
        }
        let mut extras: Vec<_> = lemmas.into_iter().map(Premise::imported).collect();
        for tag in needed {
            let ax = Premise::foundation(&self.foundation, tag);
            if !direct.iter().chain(&extras).any(|p| p.fact == ax.fact)
                && !excluded.contains(ax.fact.term())
            {
                extras.push(ax);
            }
        }
        extras
    }

    /// Collect visible `FofProjectable` search-eligible lemmas (`self.current_module_lemmas`)
    /// relevant to an internal compiler ATP obligation (`ByCase`, `ReplacePred`, `Inductive`),
    /// matching Haskell `Declaration.hs:4743-4747, 5324-5345` (`VampireEligiblePremises`,
    /// `R16-G6-P1-1`, `R16-G7-P1-5`).
    ///
    /// Uses the lazily-built inverted index with fixed-point forward/backward reachability
    /// (no hardcoded 4-hop cap), handles zero-global goals (`x = y ∨ x = z`, `A = B`) and
    /// intrinsic-only conclusions (`concl_g.is_empty()`), and includes visible prelude FOF
    /// foundation axioms (`setext`, `choice_member`, etc.) on the fallback tier without
    /// flooding the lean primary query or unrelated 0-premise set-algebra identities.
    fn collect_eligible_internal_lemmas(
        &self,
        ctx: &ProofContext<GlobalId>,
        goal: &ScopedCheckedCore<GlobalId>,
        excluded_premises: &[CanonicalTerm<GlobalId>],
        existing_premises: &[Premise],
    ) -> Vec<(String, FrozenCheckedCore<GlobalId>)> {
        if self.current_module_lemmas.is_empty() {
            return Vec::new();
        }
        self.sync_eligible_lemma_index();
        let idx = self.eligible_lemma_index.borrow();

        let mut goal_globals = std::collections::BTreeSet::new();
        let mut tmp = Vec::new();
        collect_global_ids(goal.term(), &mut tmp);
        goal_globals.extend(tmp.iter().copied());
        let mut reachable_globals = goal_globals.clone();
        for hyp in ctx.hypotheses() {
            tmp.clear();
            collect_global_ids(hyp.term(), &mut tmp);
            reachable_globals.extend(tmp.iter().copied());
        }

        let is_excluded = |marker: &str| -> bool {
            if excluded_premises.is_empty() {
                return false;
            }
            self.facts
                .get(marker)
                .is_none_or(|f| excluded_premises.iter().any(|ex| ex == f.term()))
        };

        // 1. Fixed-point forward reachability over indexed visible FOF lemmas, including:
        //    - implicational lemmas whose premises are all in `reachable_globals`,
        //    - 0-premise biconditionals/equalities (`L ↔ R` / `L = R`) where EITHER side's
        //      non-empty globals are in `reachable_globals` (`R17-G6-P1-1`), and
        //    - visible FOF `definition_facts` for reachable globals (expanding hypothesis
        //      predicates such as `Define P(x) iff x = a or x = c` in `ByCase`, `R17-G6-P1-1`).
        let order = &self.search_order;
        let mut fwd_queue = order.globals(&reachable_globals);
        let mut fwd_fired = std::collections::HashSet::new();
        let mut matched_indices = std::collections::BTreeSet::new();
        let mut matched_defs: Vec<(String, FrozenCheckedCore<GlobalId>)> = Vec::new();
        let mut expanded_def_gids: std::collections::HashSet<GlobalId> =
            std::collections::HashSet::new();
        while let Some(g) = fwd_queue.pop() {
            if expanded_def_gids.insert(g) {
                if let Some((def_name, def_fact)) = self.visible_definition_fact(g) {
                    if !is_excluded(def_name)
                        && crate::tptp::term_is_fof_compatible(&self.closure, def_fact.term())
                    {
                        matched_defs.push((def_name.clone(), def_fact.clone()));
                        let mut def_gids = Vec::new();
                        collect_global_ids(def_fact.term(), &mut def_gids);
                        for dg in def_gids {
                            if reachable_globals.insert(dg) {
                                fwd_queue.push(dg);
                            }
                        }
                    }
                }
            }
            if let Some(cands) = idx.by_prem.get(&g) {
                for &i in cands {
                    if fwd_fired.contains(&i) {
                        continue;
                    }
                    let (owner, marker, prem_g, concl_g) = &self.current_module_lemmas[i];
                    if !self.is_module_visible(*owner)
                        || !prem_g.is_subset(&reachable_globals)
                        || is_excluded(marker)
                    {
                        continue;
                    }
                    fwd_fired.insert(i);
                    if concl_g.is_empty() {
                        // Forward-reachable lemma with intrinsic-only conclusion (e.g.
                        // `foo(x, y, z) -> x = y ∨ x = z`): always relevant (`R16-G6-P1-1`).
                        matched_indices.insert(i);
                    } else {
                        order.enqueue(&mut fwd_queue, &mut reachable_globals, concl_g);
                    }
                }
            }
            // 0-premise biconditional/equality lemmas (`∀x. L ↔ R` or `∀x. L = R`, `R17-G6-P1-1`):
            // fire forward when either side's globals are non-empty and subset of `reachable_globals`.
            if let Some(eq_cands) = idx.by_zero_prem_eq_side.get(&g) {
                for &i in eq_cands {
                    if fwd_fired.contains(&i) {
                        continue;
                    }
                    let (owner, marker, _, _) = &self.current_module_lemmas[i];
                    if !self.is_module_visible(*owner) || is_excluded(marker) {
                        continue;
                    }
                    let Some((lset, rset)) = &idx.zero_prem_eq_sides[i] else {
                        continue;
                    };
                    let l_hit = !lset.is_empty() && lset.is_subset(&reachable_globals);
                    let r_hit = !rset.is_empty() && rset.is_subset(&reachable_globals);
                    if !l_hit && !r_hit {
                        continue;
                    }
                    fwd_fired.insert(i);
                    // Include 0-premise biconditionals/equalities directly when both sides
                    // are relevant (e.g. `c = b` bridging `P(x) -> x = a ∨ x = c` to `x = b`).
                    if l_hit && r_hit {
                        matched_indices.insert(i);
                    }
                    order.enqueue(&mut fwd_queue, &mut reachable_globals, lset);
                    order.enqueue(&mut fwd_queue, &mut reachable_globals, rset);
                }
            }
        }

        // Include visible 0-premise FOF disjunctions (`∀x. P ∨ Q`) whose globals are all
        // present in `reachable_globals` (`R17-G6-P1-1`).
        for &g in &reachable_globals {
            if let Some(or_cands) = idx.zero_prem_or_by_concl.get(&g) {
                for &i in or_cands {
                    if matched_indices.contains(&i) {
                        continue;
                    }
                    let (owner, marker, _, concl_g) = &self.current_module_lemmas[i];
                    if self.is_module_visible(*owner)
                        && !is_excluded(marker)
                        && concl_g.is_subset(&reachable_globals)
                    {
                        matched_indices.insert(i);
                    }
                }
            }
        }

        // Include visible prelude / 0-premise FOF lemmas with intrinsic-only conclusions
        // (e.g. `setext`, `choice_member`, `FinalPrelude.hs:1151`, `R16-G6-P1-1`).
        for &i in &idx.zero_concl {
            let (owner, marker, prem_g, _) = &self.current_module_lemmas[i];
            if !self.is_module_visible(*owner) || is_excluded(marker) {
                continue;
            }
            if prem_g.is_subset(&reachable_globals) {
                matched_indices.insert(i);
            }
        }

        // Precomputed 0-premise non-`Eq(Set)` predicate globals for backward support.
        let mut backward_support = reachable_globals.clone();
        for &i in &idx.zero_prem_non_eq {
            let (owner, marker, _, concl_g) = &self.current_module_lemmas[i];
            if self.is_module_visible(*owner) && !is_excluded(marker) {
                backward_support.extend(concl_g.iter().copied());
            }
        }

        // 2. Fixed-point backward relevance closure from `goal_globals` plus premises of any
        //    already-matched zero-concl lemmas (no hardcoded 4-hop cap, `R16-G6-P1-1`).
        let mut needed_concl = goal_globals;
        for &mi in &matched_indices {
            needed_concl.extend(self.current_module_lemmas[mi].2.iter().copied());
        }
        let mut bwd_queue = order.globals(&needed_concl);
        while let Some(g) = bwd_queue.pop() {
            if let Some(cands) = idx.by_concl.get(&g) {
                for &i in cands {
                    if matched_indices.contains(&i) {
                        continue;
                    }
                    let (owner, marker, prem_g, concl_g) = &self.current_module_lemmas[i];
                    if !self.is_module_visible(*owner) || is_excluded(marker) {
                        continue;
                    }
                    if !prem_g.is_subset(&backward_support) {
                        continue;
                    }
                    // Match if all conclusion globals are in `needed_concl`, OR if this lemma
                    // was forward-reachable from active hypotheses and produces a needed global,
                    // OR if it is a 0-premise biconditional/equality where one side's globals
                    // are contained in `needed_concl` (e.g. `R(x,y) ↔ y = f(x)` in `ReplacePred`,
                    // `R17-G6-P1-1`).
                    let eq_side_match =
                        idx.zero_prem_eq_sides[i].as_ref().is_some_and(|(ls, rs)| {
                            (!ls.is_empty() && ls.is_subset(&needed_concl))
                                || (!rs.is_empty() && rs.is_subset(&needed_concl))
                        });
                    if !concl_g.is_subset(&needed_concl)
                        && !fwd_fired.contains(&i)
                        && !eq_side_match
                    {
                        continue;
                    }
                    matched_indices.insert(i);
                    order.enqueue(&mut bwd_queue, &mut needed_concl, prem_g);
                    if eq_side_match {
                        order.enqueue(&mut bwd_queue, &mut needed_concl, concl_g);
                    }
                }
            }
        }

        let mut existing_terms: std::collections::HashSet<&CanonicalTerm<GlobalId>> =
            existing_premises.iter().map(|p| p.fact.term()).collect();
        let mut out = Vec::new();
        let mut matched_indices: Vec<_> = matched_indices.into_iter().collect();
        matched_indices
            .sort_unstable_by_key(|&i| (order.owner(self.current_module_lemmas[i].0), i));
        for i in matched_indices {
            let marker = &self.current_module_lemmas[i].1;
            if let Some(fact) = self.facts.get(marker) {
                if existing_terms.insert(fact.term()) {
                    out.push((marker.clone(), fact.clone()));
                }
            }
        }
        for (def_name, def_fact) in matched_defs {
            if !existing_premises
                .iter()
                .any(|p| p.fact.term() == def_fact.term())
                && !out.iter().any(|(_, f)| f.term() == def_fact.term())
            {
                out.push((def_name, def_fact));
            }
        }
        out
    }
}
