//! Indexed facts and lazily reconstructed proof origins for a branch.
use super::*;
mod classical;

#[derive(Clone, Debug)]
pub(super) enum FactOrigin<G> {
    Hyp(usize),
    Premise(usize),
    AndLeft(usize),
    AndRight(usize),
    Dne(usize),
    ImpFalsumDne(usize),
    ImpFalsumAndLeft(usize),
    ImpFalsumAndRight(usize),
    ImpElim(usize, usize),
    ModusTollens(usize, usize),
    IffMp(usize, usize),
    IffMpr(usize, usize),
    IffNegMp(usize, usize),
    IffNegMpr(usize, usize),
    NotOrLeft(usize),
    NotOrRight(usize),
    NotImpLeft(usize),
    NotImpRight(usize),
    NotAndLeft { neg_and: usize, right: usize },
    NotAndRight { neg_and: usize, left: usize },
    DisjSyllLeft { disj: usize, neg_left: usize },
    DisjSyllRight { disj: usize, neg_right: usize },
    ForallElim(usize, Vec<CanonicalTerm<G>>),
}

#[derive(Clone, Debug)]
pub(super) struct PoolFact<G> {
    pub(super) term: CanonicalTerm<G>,
    pub(super) origin: FactOrigin<G>,
}

#[derive(Debug)]
pub(super) struct FactPool<G> {
    pub(super) facts: Vec<PoolFact<G>>,
    index: BTreeMap<CanonicalTerm<G>, usize>,
    // Insertion order doubles as a rollback log. Entries only refer to
    // earlier entries, so truncating a suffix preserves every older proof.
    cache: HashMap<usize, (usize, BuiltProof<G>)>,
}

impl<G: Clone + Ord> FactPool<G> {
    pub(super) fn new() -> Self {
        Self {
            facts: Vec::new(),
            index: BTreeMap::new(),
            cache: HashMap::new(),
        }
    }

    pub(super) fn cache_mark(&self) -> usize {
        self.cache.len()
    }

    pub(super) fn rollback_cache(&mut self, mark: usize) {
        if self.cache.len() > mark {
            self.cache.retain(|_, (index, _)| *index < mark);
        }
    }

    pub(super) fn insert(
        &mut self,
        term: CanonicalTerm<G>,
        origin: FactOrigin<G>,
    ) -> Option<usize> {
        if let Some(&existing) = self.index.get(&term) {
            return Some(existing);
        }
        if self.facts.len() >= MAX_POOL_FACTS {
            return None;
        }
        let id = self.facts.len();
        self.index.insert(term.clone(), id);
        self.facts.push(PoolFact { term, origin });
        Some(id)
    }

    pub(super) fn find(&self, term: &CanonicalTerm<G>) -> Option<usize> {
        self.index.get(term).copied()
    }

    pub(super) fn materialize(
        &mut self,
        id: usize,
        sub_ctx: &ProofContext<G>,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Result<BuiltProof<G>, ReconstructError> {
        if let Some((_, pf)) = self.cache.get(&id) {
            return Ok(pf.clone());
        }
        let origin = self.facts[id].origin.clone();
        let pf = match origin {
            FactOrigin::Hyp(ix) => rec.use_hypothesis_in(sub_ctx, ix)?,
            FactOrigin::Premise(ix) => rec.use_premise_in(sub_ctx, ix)?,
            FactOrigin::AndLeft(p) => {
                let p_pf = self.materialize(p, sub_ctx, rec)?;
                rec.prove_and_left(p_pf)?
            }
            FactOrigin::AndRight(p) => {
                let p_pf = self.materialize(p, sub_ctx, rec)?;
                rec.prove_and_right(p_pf)?
            }
            FactOrigin::Dne(p) => {
                let p_pf = self.materialize(p, sub_ctx, rec)?;
                let target = sub_ctx
                    .scoped_term(&self.facts[id].term)
                    .map_err(|_| ReconstructError::CoreCheck)?;
                rec.prove_dne_in(sub_ctx, target, p_pf)?
            }
            FactOrigin::ImpFalsumDne(p) => self.imp_falsum_dne(sub_ctx, rec, p, id)?,
            FactOrigin::ImpFalsumAndLeft(p) => self.imp_falsum_and_left(sub_ctx, rec, p)?,
            FactOrigin::ImpFalsumAndRight(p) => self.imp_falsum_and_right(sub_ctx, rec, p)?,
            FactOrigin::ImpElim(imp_id, arg_id) => {
                let imp_pf = self.materialize(imp_id, sub_ctx, rec)?;
                let arg_pf = self.materialize(arg_id, sub_ctx, rec)?;
                rec.prove_imp_elim(imp_pf, arg_pf)?
            }
            FactOrigin::ModusTollens(imp_id, neg_b_id) => {
                self.modus_tollens(sub_ctx, rec, imp_id, neg_b_id)?
            }
            FactOrigin::IffMp(eq_id, a_id) => {
                let eq_pf = self.materialize(eq_id, sub_ctx, rec)?;
                let a_pf = self.materialize(a_id, sub_ctx, rec)?;
                rec.prove_eq_mp(eq_pf, a_pf)?
            }
            FactOrigin::IffMpr(eq_id, b_id) => {
                let eq_pf = self.materialize(eq_id, sub_ctx, rec)?;
                let b_pf = self.materialize(b_id, sub_ctx, rec)?;
                let sym = rec.prove_symm_in(sub_ctx, eq_pf)?;
                rec.prove_eq_mp(sym, b_pf)?
            }
            FactOrigin::IffNegMp(eq_id, neg_a_id) => {
                self.iff_neg_mp(sub_ctx, rec, eq_id, neg_a_id)?
            }
            FactOrigin::IffNegMpr(eq_id, neg_b_id) => {
                self.iff_neg_mpr(sub_ctx, rec, eq_id, neg_b_id)?
            }
            FactOrigin::NotOrLeft(neg_or_id) => self.not_or_left(sub_ctx, rec, neg_or_id)?,
            FactOrigin::NotOrRight(neg_or_id) => self.not_or_right(sub_ctx, rec, neg_or_id)?,
            FactOrigin::NotImpLeft(neg_imp_id) => self.not_imp_left(sub_ctx, rec, neg_imp_id)?,
            FactOrigin::NotImpRight(neg_imp_id) => self.not_imp_right(sub_ctx, rec, neg_imp_id)?,
            FactOrigin::NotAndLeft { neg_and, right } => {
                self.not_and_left(sub_ctx, rec, neg_and, right)?
            }
            FactOrigin::NotAndRight { neg_and, left } => {
                self.not_and_right(sub_ctx, rec, neg_and, left)?
            }
            FactOrigin::DisjSyllLeft { disj, neg_left } => {
                self.disj_syll_left(sub_ctx, rec, disj, neg_left)?
            }
            FactOrigin::DisjSyllRight { disj, neg_right } => {
                self.disj_syll_right(sub_ctx, rec, disj, neg_right)?
            }
            FactOrigin::ForallElim(all_id, args) => {
                let mut cur = self.materialize(all_id, sub_ctx, rec)?;
                for arg in args {
                    let arg_sc = sub_ctx
                        .scoped_term(&arg)
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    cur = rec.prove_forall_elim(cur, arg_sc)?;
                }
                cur
            }
        };
        self.cache.insert(id, (self.cache.len(), pf.clone()));
        Ok(pf)
    }
}
