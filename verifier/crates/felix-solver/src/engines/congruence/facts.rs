//! Descriptors borrow the original checked roots. In particular imported
//! premises are FrozenCheckedCore: by construction they have no free de
//! Bruijn indices to shift when entering a context with additional binders.
use super::*;

/// Lazy recipe to materialize a kernel proof for an extracted fact only if
/// the proof explanation actually references it.
#[derive(Clone, Copy, Debug)]
pub(crate) enum FactRecipe {
    Hyp(usize),
    Premise(usize),
    Extra(usize),
    AndLeft(usize),
    AndRight(usize),
}
pub(super) struct ExtractedFact<'a, G> {
    pub term: &'a CanonicalTerm<G>,
    pub recipe: FactRecipe,
}

/// Walk the caller's order, alternating neither source IDs nor proof slots.
/// Children retain the descriptor index of their parent. A diamond within
/// one conjunction need only be split again if its second route is shorter.
pub(super) fn facts<'a, G: Clone + Ord>(
    ctx: &'a ProofContext<G>,
    max_hyps: Option<usize>,
    extras: &'a [CanonicalTerm<G>],
    premises: &'a [SolverPremise<'_, G>],
) -> impl Iterator<Item = ExtractedFact<'a, G>> {
    let mut roots = ctx
        .hypotheses()
        .iter()
        .enumerate()
        .take(max_hyps.unwrap_or(usize::MAX))
        .map(|(i, h)| (h.term(), FactRecipe::Hyp(i)))
        .chain(
            extras
                .iter()
                .enumerate()
                .map(|(i, t)| (t, FactRecipe::Extra(i))),
        )
        .chain(
            premises
                .iter()
                .enumerate()
                .map(|(i, p)| (p.fact.term(), FactRecipe::Premise(i))),
        );
    let mut pending = Vec::new();
    let mut seen = HashMap::new();
    let mut index = 0;
    std::iter::from_fn(move || {
        let (term, recipe, depth) = match pending.pop() {
            Some(item) => item,
            None => {
                let (t, r) = roots.next()?;
                seen.clear();
                (t, r, 0)
            }
        };
        if let CanonicalTerm::And(l, r) = term {
            let key = std::ptr::from_ref(term);
            if depth < MAX_CONJ_SPLIT_DEPTH && seen.get(&key).is_none_or(|&old| depth < old) {
                seen.insert(key, depth);
                pending.push((r.as_ref(), FactRecipe::AndRight(index), depth + 1));
                pending.push((l.as_ref(), FactRecipe::AndLeft(index), depth + 1));
            }
        }
        index += 1;
        Some(ExtractedFact { term, recipe })
    })
}

pub(super) fn materialize_fact<G: Clone + Ord>(
    fact_idx: usize,
    sub_ctx: &ProofContext<G>,
    facts: &[ExtractedFact<G>],
    materialize_extra: &mut ExtraMaterializer<'_, G>,
    reconstructor: &mut ProofReconstructor<'_, G>,
    cache: &mut HashMap<usize, BuiltProof<G>>,
) -> Result<BuiltProof<G>, ReconstructError> {
    if let Some(pf) = cache.get(&fact_idx) {
        return Ok(pf.clone());
    }
    let pf = match facts[fact_idx].recipe {
        FactRecipe::Hyp(ix) => reconstructor.use_hypothesis_in(sub_ctx, ix)?,
        FactRecipe::Premise(ix) => reconstructor.use_premise_in(sub_ctx, ix)?,
        FactRecipe::Extra(ix) => materialize_extra(ix, sub_ctx, reconstructor)?,
        FactRecipe::AndLeft(parent) => {
            let p = materialize_fact(
                parent,
                sub_ctx,
                facts,
                materialize_extra,
                reconstructor,
                cache,
            )?;
            reconstructor.prove_and_left(p)?
        }
        FactRecipe::AndRight(parent) => {
            let p = materialize_fact(
                parent,
                sub_ctx,
                facts,
                materialize_extra,
                reconstructor,
                cache,
            )?;
            reconstructor.prove_and_right(p)?
        }
    };
    cache.insert(fact_idx, pf.clone());
    Ok(pf)
}

/// Keep memoized imports local to one candidate. When reconstruction fails
/// the caches disappear together with the candidate's proof nodes and slots.
pub(super) struct Evidence<'a, 'b, G> {
    pub ctx: &'a ProofContext<G>,
    pub facts: &'a [ExtractedFact<'a, G>],
    pub materialize: &'a mut ExtraMaterializer<'b, G>,
    pub cache: HashMap<usize, BuiltProof<G>>,
}

impl<G: Clone + Ord> Evidence<'_, '_, G> {
    pub fn get(
        &mut self,
        index: usize,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Search<BuiltProof<G>> {
        materialize_fact(
            index,
            self.ctx,
            self.facts,
            self.materialize,
            rec,
            &mut self.cache,
        )
        .map_err(|e| e.reason())
    }
}
