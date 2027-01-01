//! Rebuild only the successful path through the two frontiers. All premise
//! slots and guard evidence belong to the enclosing rewrite transaction.
use super::*;

struct Replay<'a, 'b, 'c, G> {
    ctx: &'a ProofContext<G>,
    rules: &'a [DirectedRwRule<G>],
    guards: &'a [HornGuardRule<G>],
    facts: &'a [ExtractedFact<'a, G>],
    cache: HashMap<usize, BuiltProof<G>>,
    rec: &'b mut ProofReconstructor<'c, G>,
}

impl<G: Clone + Ord> Replay<'_, '_, '_, G> {
    fn specialize(
        &mut self,
        fact: usize,
        steps: &[RwPeelStep],
        subst: &[CanonicalTerm<G>],
        guards: &[GuardProof<G>],
        proved: &HashMap<*const Guard<G>, BuiltProof<G>>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        let mut pf = self.fact(fact)?;
        for step in steps {
            pf = match *step {
                RwPeelStep::Forall(i) => {
                    let arg = self
                        .ctx
                        .scoped_term(&subst[i])
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    if *arg.core_type() != CoreType::Set {
                        return Err(ReconstructError::CoreCheck);
                    }
                    self.rec.prove_forall_elim(pf, arg)?
                }
                RwPeelStep::Imp(i) => {
                    let premise = proved[&Arc::as_ptr(&guards[i])].clone();
                    self.rec.prove_imp_elim(pf, premise)?
                }
            }
        }
        Ok(pf)
    }

    fn fact(&mut self, index: usize) -> Result<BuiltProof<G>, ReconstructError> {
        materialize_fact(
            index,
            self.ctx,
            self.facts,
            &mut |_, _, _| Err(ReconstructError::CoreCheck),
            self.rec,
            &mut self.cache,
        )
    }

    fn edge(
        &mut self,
        edge: &RwEdge<G>,
        to: &CanonicalTerm<G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        let mut proved = HashMap::<_, BuiltProof<G>>::new();
        let mut todo: Vec<_> = edge
            .guard_proofs
            .iter()
            .rev()
            .map(|pf| (pf, false))
            .collect();
        while let Some((guard, finish)) = todo.pop() {
            let key = Arc::as_ptr(guard);
            if proved.contains_key(&key) {
                continue;
            }
            let pf = match guard.as_ref() {
                Guard::Fact(i) => self.fact(*i)?,
                Guard::Refl(term) => {
                    let scoped = self
                        .ctx
                        .scoped_term(term)
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    self.rec.prove_refl(&scoped)?
                }
                Guard::AndIntro(l, r) => {
                    if !finish {
                        todo.extend([(guard, true), (r, false), (l, false)]);
                        continue;
                    }
                    let a = proved[&Arc::as_ptr(l)].clone();
                    let b = proved[&Arc::as_ptr(r)].clone();
                    self.rec.prove_and_intro(a, b)?
                }
                Guard::Rule {
                    rule_idx,
                    subst,
                    subproofs,
                } => {
                    if !finish {
                        todo.push((guard, true));
                        todo.extend(subproofs.iter().rev().map(|pf| (pf, false)));
                        continue;
                    }
                    let rule = &self.guards[*rule_idx];
                    self.specialize(rule.fact_idx, &rule.peel_steps, subst, subproofs, &proved)?
                }
            };
            proved.insert(key, pf);
        }

        let rule = &self.rules[edge.rule_idx];
        let mut eq_pf = self.specialize(
            rule.fact_idx,
            &rule.peel_steps,
            &edge.subst,
            &edge.guard_proofs,
            &proved,
        )?;
        let ctx = self.ctx;
        let reconstructor = &mut *self.rec;
        if rule.flipped {
            eq_pf = reconstructor.prove_symm_in(ctx, eq_pf)?;
        }
        if edge.path.is_empty() {
            return Ok(eq_pf);
        }
        let from_sc = ctx
            .scoped_term(&edge.from)
            .map_err(|_| ReconstructError::CoreCheck)?;
        let refl = reconstructor.prove_refl(&from_sc)?;
        let shifted_from = felix_core::shift_canonical(1, 0, &edge.from);
        let rhs_with_hole = replace_at_app_path(&shifted_from, &edge.path, CanonicalTerm::Bound(0));
        let pred_body = CanonicalTerm::Eq(
            CoreType::Set,
            Arc::new(shifted_from),
            Arc::new(rhs_with_hole),
        );
        let target = CanonicalTerm::Eq(
            CoreType::Set,
            Arc::new(edge.from.clone()),
            Arc::new(to.clone()),
        );
        reconstructor.prove_subst_eq_in(ctx, refl, eq_pf, &pred_body, &target)
    }
}

pub(super) fn rebuild<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    facts: &[ExtractedFact<'_, G>],
    rules: &[DirectedRwRule<G>],
    guards: &[HornGuardRule<G>],
    path: Path<G>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<BuiltProof<G>, ReconstructError> {
    let mut replay = Replay {
        ctx,
        rules,
        guards,
        facts,
        cache: HashMap::new(),
        rec,
    };
    let mut result = None;
    for (edge, to, reverse) in path {
        let mut pf = replay.edge(&edge, &to)?;
        if reverse {
            pf = replay.rec.prove_symm_in(ctx, pf)?;
        }
        result = Some(match result {
            Some(previous) => replay.rec.prove_trans_in(ctx, previous, pf)?,
            None => pf,
        });
    }
    result.ok_or(ReconstructError::CoreCheck)
}
