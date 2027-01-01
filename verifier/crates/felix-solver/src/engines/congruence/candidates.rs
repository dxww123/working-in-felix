//! Candidate order follows premise order. No speculative proof or fact
//! cache survives a failed explanation, even within one call to the engine.
use super::{
    facts::{Evidence, ExtractedFact},
    forest::CcEngine,
    *,
};

#[derive(Clone, Copy)]
struct Negative {
    index: usize,
    is_imp: bool,
}

#[derive(Default)]
pub(super) struct Candidates {
    has_eq: bool,
    positive: Vec<(usize, usize)>,
    negative: Vec<(usize, Negative)>,
    disequalities: Vec<(usize, usize, Negative)>,
}

fn is_atom<G>(t: &CanonicalTerm<G>) -> bool {
    !matches!(
        t,
        CanonicalTerm::And(..)
            | CanonicalTerm::Or(..)
            | CanonicalTerm::Imp(..)
            | CanonicalTerm::Forall(..)
            | CanonicalTerm::Exists(..)
    )
}

impl Candidates {
    pub fn needs_refutation(&self) -> bool {
        self.has_eq || !self.disequalities.is_empty() || !self.negative.is_empty()
    }

    pub fn index<'a, G: Clone + Ord>(
        &mut self,
        cc: &mut CcEngine<'a, G>,
        index: usize,
        term: &'a CanonicalTerm<G>,
        work: &mut Work<'_>,
    ) -> Search<()> {
        if let CanonicalTerm::Eq(_, l, r) = term {
            self.has_eq = true;
            let u = cc.intern(l, work)?;
            let v = cc.intern(r, work)?;
            cc.enqueue_eq(u, v, index);
        }
        if let Some((inner, is_imp)) = as_negation(term) {
            let neg = Negative { index, is_imp };
            if let CanonicalTerm::Eq(_, l, r) = inner {
                let u = cc.intern(l, work)?;
                let v = cc.intern(r, work)?;
                self.disequalities.push((u, v, neg));
            } else if is_atom(inner) {
                self.negative.push((cc.intern(inner, work)?, neg));
            }
        } else if is_atom(term) {
            self.positive.push((cc.intern(term, work)?, index));
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    pub fn finish<G: Clone + Ord>(
        self,
        cc: &mut CcEngine<'_, G>,
        goal_eq: Option<(usize, usize)>,
        goal_id: usize,
        proof: &mut ProofGoal<'_, '_, G>,
        rec: &mut ProofReconstructor<'_, G>,
        work: &mut Work<'_>,
    ) -> Search<BuiltProof<G>> {
        cc.propagate(work)?;
        if let Some((l, r)) = goal_eq {
            if cc.find(l) == cc.find(r) {
                if let Some(pf) =
                    proof.try_candidate(cc, Candidate::Equality(l, r), None, rec, work)?
                {
                    return Ok(pf);
                }
            }
        }
        let target = cc.find(goal_id);
        let mut by_class = HashMap::<usize, Vec<(usize, usize)>>::new();
        for &(id, index) in &self.positive {
            work.visit(1)?;
            let class = cc.find(id);
            if class == target {
                let candidate = Candidate::Atom {
                    index,
                    id,
                    target: goal_id,
                };
                if let Some(pf) = proof.try_candidate(cc, candidate, None, rec, work)? {
                    return Ok(pf);
                }
            }
            if !self.negative.is_empty() {
                by_class.entry(class).or_default().push((id, index));
            }
        }
        for (l, r, neg) in self.disequalities {
            work.visit(1)?;
            if cc.find(l) == cc.find(r) {
                if let Some(pf) =
                    proof.try_candidate(cc, Candidate::Equality(l, r), Some(neg), rec, work)?
                {
                    return Ok(pf);
                }
            }
        }
        for (target, neg) in self.negative {
            work.visit(1)?;
            if let Some(sources) = by_class.get(&cc.find(target)) {
                for &(id, index) in sources {
                    work.visit(1)?;
                    let candidate = Candidate::Atom { index, id, target };
                    if let Some(pf) = proof.try_candidate(cc, candidate, Some(neg), rec, work)? {
                        return Ok(pf);
                    }
                }
            }
        }
        if proof.guarded && self.has_eq && work.budget.remaining_work() >= 128 {
            if let (Some(pair), CanonicalTerm::Eq(CoreType::Set, ..)) = (goal_eq, proof.goal.term())
            {
                if let Some(pf) = cc.guarded_equation(pair, &self.positive, proof, rec, work)? {
                    return Ok(pf);
                }
            }
        }
        Err(work.miss)
    }
}

enum Candidate {
    Equality(usize, usize),
    Atom {
        index: usize,
        id: usize,
        target: usize,
    },
}

pub(super) struct ProofGoal<'a, 'b, G> {
    pub ctx: &'a ProofContext<G>,
    pub guarded: bool,
    pub goal: &'a ScopedCheckedCore<G>,
    pub facts: &'a [ExtractedFact<'a, G>],
    pub materialize: &'a mut ExtraMaterializer<'b, G>,
}

impl<G: Clone + Ord> ProofGoal<'_, '_, G> {
    fn try_candidate(
        &mut self,
        cc: &CcEngine<'_, G>,
        candidate: Candidate,
        negative: Option<Negative>,
        rec: &mut ProofReconstructor<'_, G>,
        work: &mut Work<'_>,
    ) -> Search<Option<BuiltProof<G>>> {
        work.attempt(self.goal, rec, |work, rec| {
            let mut evidence = Evidence {
                ctx: self.ctx,
                facts: self.facts,
                materialize: self.materialize,
                cache: HashMap::new(),
            };
            let positive = match candidate {
                Candidate::Equality(l, r) => cc.explain(l, r, &mut evidence, rec, work)?,
                Candidate::Atom { index, id, target } => {
                    let pf = evidence.get(index, rec)?;
                    if id == target {
                        pf
                    } else {
                        let eq = cc.explain(id, target, &mut evidence, rec, work)?;
                        rec.prove_eq_mp(eq, pf).map_err(|e| e.reason())?
                    }
                }
            };
            if let Some(neg) = negative {
                let opposite = evidence.get(neg.index, rec)?;
                close_with_neg(self.ctx, positive, opposite, neg.is_imp, self.goal, rec)
                    .map_err(|e| e.reason())
            } else {
                Ok(positive)
            }
        })
    }
}

fn close_with_neg<G: Clone + Ord>(
    sub_ctx: &ProofContext<G>,
    pos: BuiltProof<G>,
    neg: BuiltProof<G>,
    is_imp_falsum: bool,
    goal: &ScopedCheckedCore<G>,
    reconstructor: &mut ProofReconstructor<'_, G>,
) -> Result<BuiltProof<G>, ReconstructError> {
    let falsum = if is_imp_falsum {
        reconstructor.prove_imp_elim(neg, pos)?
    } else {
        reconstructor.prove_not_elim_in(sub_ctx, pos, neg)?
    };
    reconstructor.prove_ex_falso(falsum, goal)
}
