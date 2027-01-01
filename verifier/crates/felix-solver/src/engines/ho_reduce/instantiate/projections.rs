use super::*;
impl<G: Clone + Ord> Matches<G> {
    /// Bind the function slots (and any trigger-matched closed `Set` slots) of mixed
    /// schemas first, preserving remaining universal quantifiers over sets while
    /// maintaining `self.ordered`'s goal-first priority order.
    /// Propositional slots require concrete instances.
    pub(in super::super) fn projections(
        &self,
        ax: &HoAxiom<G>,
        cands: &Candidates<G>,
        budget: &mut BudgetTracker,
    ) -> Vec<Assignment<G>> {
        let has_set_slot = ax.prefix_types.contains(&CoreType::Set);
        let has_arrow_slot = ax
            .prefix_types
            .iter()
            .any(|t| matches!(t, CoreType::Arrow(_, _)));
        let has_prop_slot = ax.prefix_types.contains(&CoreType::Prop);
        if !has_set_slot || !has_arrow_slot || has_prop_slot {
            return Vec::new();
        }
        // A trigger can match a function at several different arguments.
        // On retry specialize the function, keeping Set arguments universal
        // so one instance can serve all of those occurrences.
        let ground_sets = ax.has_quantified_antecedent && !budget.local_retry;
        let mut out: Vec<Assignment<G>> = Vec::new();
        let mut ungrounded_out: Vec<Assignment<G>> = Vec::new();
        let mut seen: BTreeSet<Assignment<G>> = BTreeSet::new();
        let mut push_unique = |list: &mut Vec<Assignment<G>>, item: Assignment<G>| {
            if seen.insert(item.clone()) {
                list.push(item);
            }
        };
        for (env_d, opt_args) in &self.ordered {
            let mut proj_grounded: Vec<Option<CanonicalTerm<G>>> =
                vec![None; ax.prefix_types.len()];
            let mut proj_ungrounded: Vec<Option<CanonicalTerm<G>>> =
                vec![None; ax.prefix_types.len()];
            let mut all_ho_closed = true;
            let mut rem_set_nones = 0usize;
            for (i, ty) in ax.prefix_types.iter().enumerate() {
                if *ty != CoreType::Set {
                    if let Some(v) = &opt_args[i] {
                        let unsh = if *env_d == 0 {
                            Some(v.clone())
                        } else {
                            unshift_canonical(v, *env_d, 0)
                        };
                        if let Some(u) = unsh {
                            let norm = beta_norm(&u, budget);
                            proj_grounded[i] = Some(norm.clone());
                            proj_ungrounded[i] = Some(norm);
                        } else {
                            all_ho_closed = false;
                            break;
                        }
                    } else {
                        all_ho_closed = false;
                        break;
                    }
                } else if let Some(v) = &opt_args[i] {
                    let unsh = if *env_d == 0 {
                        Some(v.clone())
                    } else {
                        unshift_canonical(v, *env_d, 0)
                    };
                    if let Some(u) = unsh {
                        proj_grounded[i] = Some(beta_norm(&u, budget));
                    } else {
                        rem_set_nones += 1;
                    }
                } else {
                    rem_set_nones += 1;
                }
            }
            if all_ho_closed {
                if ground_sets {
                    // On quantified-antecedent schemas (`graph_typing`, `binary_graph`),
                    // emit trigger-grounded `Set` slots first so Skolemized domain guards
                    // stay grounded. In Tier-1 / expansion-limited profiles (`Compact`,
                    // `Ground`, `Opaque`), avoid doubling clauses with `proj_ungrounded`
                    // when `rem_set_nones > 0`; in Tier-2/3 default, retain up to 2
                    // top-ranked `proj_ungrounded` fallbacks for domain-equality rewrites.
                    if rem_set_nones > 0 {
                        push_unique(&mut out, (0, proj_grounded));
                        if budget.is_tier2()
                            && !budget.limit_expansion()
                            && budget.profile != crate::engines::SearchProfile::Opaque
                        {
                            push_unique(&mut ungrounded_out, (0, proj_ungrounded));
                        }
                    } else {
                        push_unique(&mut ungrounded_out, (0, proj_ungrounded));
                    }
                } else {
                    // On non-quantified-antecedent schemas (`Sep`, `Repl`, `graph_apply`,
                    // `dom`), ALWAYS emit the universal `∀A:Set.` projection directly even
                    // when `rem_set_nones > 0` or `self.complete_ground == true`.
                    push_unique(&mut out, (0, proj_ungrounded));
                }
            }
        }
        if ground_sets && !out.is_empty() {
            ungrounded_out.truncate(2);
        }
        out.extend(ungrounded_out);
        if !self.complete_ground {
            let allow_non_local = out.is_empty();
            // When `!allow_non_local`, retain trailing non-local `env_d in 1..=8` premise
            // projections in Tier-2/3 default search ONLY:
            // - Tier-2: strictly `self.relevant_premise` (defining `EqDef` premises whose head
            //   occurs in `work_goal`/`work_ctx`, capped at `2`) so unrelated multi-lambda
            //   premises cannot displace relevant definitions from `declared` views.
            // - Tier-3: `self.relevant_premise` prioritized first, up to `4` total.
            let allow_trailing_prem = budget.is_tier2()
                && !budget.limit_expansion()
                && budget.profile != crate::engines::SearchProfile::Opaque;
            let premise_param_cap = if !allow_trailing_prem {
                0
            } else if budget.is_tier3() {
                4
            } else {
                2
            };
            let mut rel_premise_param_out: Vec<Assignment<G>> = Vec::new();
            let mut other_premise_param_out: Vec<Assignment<G>> = Vec::new();
            for pair @ (env_d, opt_args) in &self.ordered {
                if *env_d == 0 || *env_d > 8 {
                    continue;
                }
                let is_local_or_goal = self.local.contains(pair) || self.goal.contains(pair);
                let is_rel_prem = !is_local_or_goal && self.relevant_premise.contains(pair);
                if !allow_non_local && !is_local_or_goal {
                    if premise_param_cap == 0 {
                        continue;
                    }
                    if is_rel_prem {
                        if rel_premise_param_out.len() >= premise_param_cap {
                            continue;
                        }
                    } else if !budget.is_tier3()
                        || rel_premise_param_out.len() + other_premise_param_out.len()
                            >= premise_param_cap
                    {
                        continue;
                    }
                }
                let mut used = vec![false; *env_d];
                let mut all_ho_present = true;
                for (i, ty) in ax.prefix_types.iter().enumerate() {
                    if *ty != CoreType::Set {
                        if let Some(v) = &opt_args[i] {
                            collect_used_env_vars(v, *env_d, 0, &mut used);
                        } else {
                            all_ho_present = false;
                            break;
                        }
                    }
                }
                if !all_ho_present {
                    continue;
                }
                let used_slots: Vec<usize> = used
                    .iter()
                    .enumerate()
                    .filter_map(|(s, &u)| u.then_some(s))
                    .collect();
                if used_slots.is_empty() || used_slots.len() > 3 {
                    continue;
                }
                let mut proj_param: Vec<Option<CanonicalTerm<G>>> =
                    vec![None; ax.prefix_types.len()];
                let mut proj_param_ho_only: Vec<Option<CanonicalTerm<G>>> =
                    vec![None; ax.prefix_types.len()];
                let mut ok = true;
                let mut rem_set_nones = 0usize;
                for (i, ty) in ax.prefix_types.iter().enumerate() {
                    if *ty != CoreType::Set {
                        if let Some(v) = &opt_args[i] {
                            if let Some(cv) = compact_env_term(v, *env_d, 0, &used_slots) {
                                let norm = beta_norm(&cv, budget);
                                proj_param[i] = Some(norm.clone());
                                proj_param_ho_only[i] = Some(norm);
                            } else {
                                ok = false;
                                break;
                            }
                        }
                    } else if let Some(v) = &opt_args[i] {
                        if let Some(cv) = compact_env_term(v, *env_d, 0, &used_slots) {
                            proj_param[i] = Some(beta_norm(&cv, budget));
                        } else {
                            rem_set_nones += 1;
                        }
                    } else {
                        rem_set_nones += 1;
                    }
                }
                if ok {
                    let chosen = if ground_sets && rem_set_nones > 0 {
                        proj_param
                    } else {
                        proj_param_ho_only
                    };
                    if allow_non_local || is_local_or_goal {
                        push_unique(&mut out, (used_slots.len(), chosen));
                    } else if is_rel_prem {
                        push_unique(&mut rel_premise_param_out, (used_slots.len(), chosen));
                    } else {
                        push_unique(&mut other_premise_param_out, (used_slots.len(), chosen));
                    }
                }
            }
            if !allow_non_local && premise_param_cap > 0 {
                let mut rem = premise_param_cap;
                for item in rel_premise_param_out.into_iter().take(rem) {
                    out.push(item);
                    rem -= 1;
                }
                for item in other_premise_param_out.into_iter().take(rem) {
                    out.push(item);
                }
            }
        }
        if out.is_empty() && self.connected && self.trigger_head_present {
            let ho_slots: Vec<usize> = ax
                .prefix_types
                .iter()
                .enumerate()
                .filter_map(|(i, ty)| matches!(ty, CoreType::Arrow(_, _)).then_some(i))
                .collect();
            if ho_slots.len() == 1 {
                let hs = ho_slots[0];
                if let Some(cands) = cands.by_ty.get(&ax.prefix_types[hs]) {
                    for c in cands.iter().take(4) {
                        let mut proj = vec![None; ax.prefix_types.len()];
                        proj[hs] = Some(beta_norm(c, budget));
                        push_unique(&mut out, (0, proj));
                    }
                }
            }
        }
        out
    }
}
fn compact_env_term<G: Clone>(
    term: &CanonicalTerm<G>,
    env_d: usize,
    inner_d: usize,
    used_slots: &[usize],
) -> Option<CanonicalTerm<G>> {
    let mut remap = vec![None; env_d];
    for (position, &old) in used_slots.iter().enumerate() {
        *remap.get_mut(old)? = Some(position);
    }
    triggers::compact_env_vars(term, env_d, used_slots.len(), inner_d, &remap)
}
