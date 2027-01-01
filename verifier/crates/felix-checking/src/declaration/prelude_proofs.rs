//! The four kernel constructions permitted for SetLfp prelude statements.
//! Recipes share the outer domain and operator binders. Only a proof that
//! replays against the exact source statement can leave this module.
use super::*;

type Context = ProofContext<GlobalId>;
type Step = BuiltProof<GlobalId>;
type Recipe = fn(&Context) -> Result<Step, CheckingError>;

fn checked<T>(step: Result<T, impl std::fmt::Debug>) -> Result<T, CheckingError> {
    step.map_err(|err| CheckingError::KernelReplayFailed(format!("SetLfp construction: {err:?}")))
}

fn variable(ctx: &Context, index: usize) -> Result<ScopedCheckedCore<GlobalId>, CheckingError> {
    checked(ctx.scoped_term(&CanonicalTerm::Bound(index)))
}

fn bound(ctx: &Context) -> Result<Step, CheckingError> {
    checked(set_lfp_bound_proof(
        ctx,
        variable(ctx, 1)?,
        variable(ctx, 0)?,
    ))
}

fn least(ctx: &Context) -> Result<Step, CheckingError> {
    let candidate = ctx.extend_binder(CoreType::Set);
    let domain = variable(&candidate, 2)?;
    let operator = variable(&candidate, 1)?;
    let set = variable(&candidate, 0)?;
    let applied = checked(candidate.scoped_term(&CanonicalTerm::app(
        operator.term().clone(),
        set.term().clone(),
    )))?;
    let gt = ctx.global_typing();
    let closed = checked(felix_kernel::subset_proposition(gt, &applied, &set))?;
    let bounded = checked(felix_kernel::subset_proposition(gt, &set, &domain))?;
    let scope = candidate
        .extend_hypothesis(closed.clone())
        .extend_hypothesis(bounded.clone());
    let proof = checked(set_lfp_least_proof(
        &scope,
        domain,
        operator,
        set,
        checked(hypothesis_proof(&scope, HypothesisIx(1)))?,
        checked(hypothesis_proof(&scope, HypothesisIx(0)))?,
    ))?;
    let proof = checked(implication_introduction_proof(bounded, proof))?;
    let proof = checked(implication_introduction_proof(closed, proof))?;
    checked(forall_introduction_proof(ctx, CoreType::Set, proof))
}

fn fixed(ctx: &Context) -> Result<Step, CheckingError> {
    let domain = variable(ctx, 1)?;
    let operator = variable(ctx, 0)?;
    let mono = checked(felix_kernel::bounded_mono_proposition(
        ctx.global_typing(),
        &domain,
        &operator,
    ))?;
    let scope = ctx.extend_hypothesis(mono.clone());
    let proof = checked(set_lfp_fixed_proof(
        &scope,
        domain,
        operator,
        checked(hypothesis_proof(&scope, HypothesisIx(0)))?,
    ))?;
    checked(implication_introduction_proof(mono, proof))
}

fn induct(ctx: &Context) -> Result<Step, CheckingError> {
    let predicate_type = CoreType::arrow(CoreType::Set, CoreType::Prop);
    let predicate_ctx = ctx.extend_binder(predicate_type.clone());
    let element_ctx = predicate_ctx.extend_binder(CoreType::Set);
    let domain = variable(&element_ctx, 3)?;
    let operator = variable(&element_ctx, 2)?;
    let predicate = variable(&element_ctx, 1)?;
    let element = variable(&element_ctx, 0)?;
    let gt = ctx.global_typing();
    let mono = checked(felix_kernel::bounded_mono_proposition(
        gt, &domain, &operator,
    ))?;
    let lfp = checked(felix_kernel::set_lfp_term(gt, &domain, &operator))?;
    let member = checked(felix_kernel::member_proposition(gt, &element, &lfp))?;
    let closed = checked(felix_kernel::induction_closure_proposition(
        gt, &domain, &operator, &predicate,
    ))?;
    let scope = element_ctx
        .extend_hypothesis(mono.clone())
        .extend_hypothesis(member.clone())
        .extend_hypothesis(closed.clone());
    let proof = checked(set_lfp_induct_proof(
        &scope,
        domain,
        operator,
        predicate,
        element,
        checked(hypothesis_proof(&scope, HypothesisIx(2)))?,
        checked(hypothesis_proof(&scope, HypothesisIx(1)))?,
        checked(hypothesis_proof(&scope, HypothesisIx(0)))?,
    ))?;
    let proof = checked(implication_introduction_proof(closed, proof))?;
    let proof = checked(implication_introduction_proof(member, proof))?;
    let proof = checked(implication_introduction_proof(mono, proof))?;
    let proof = checked(forall_introduction_proof(
        &predicate_ctx,
        CoreType::Set,
        proof,
    ))?;
    checked(forall_introduction_proof(ctx, predicate_type, proof))
}

const RECIPES: [Recipe; 4] = [bound, least, fixed, induct];

fn construct(root: &Context, recipe: Recipe) -> Result<Step, CheckingError> {
    let operator = CoreType::arrow(CoreType::Set, CoreType::Set);
    let domain_ctx = root.extend_binder(CoreType::Set);
    let body = recipe(&domain_ctx.extend_binder(operator.clone()))?;
    let proof = checked(forall_introduction_proof(&domain_ctx, operator, body))?;
    checked(forall_introduction_proof(root, CoreType::Set, proof))
}

impl ModuleDriver {
    /// Query the four SetLfp prelude propositions. Declaration checking uses
    /// the fallible entry point directly so replay failures always propagate.
    pub fn try_prove_prelude_set_lfp(
        &self,
        goal: &FrozenCheckedCore<GlobalId>,
    ) -> Option<BuiltProof<GlobalId>> {
        self.replay_prelude_set_lfp(goal).ok().flatten()
    }

    pub(super) fn replay_prelude_set_lfp(
        &self,
        goal: &FrozenCheckedCore<GlobalId>,
    ) -> Result<Option<Step>, CheckingError> {
        let root = Context::root(self.foundation.clone(), self.closure.global_typing());
        for recipe in RECIPES {
            let proof = construct(&root, recipe)?;
            if proof.statement().close().as_ref() == Some(goal) {
                replay::closed(&root, &[], &proof, goal)?;
                return Ok(Some(proof));
            }
        }
        Ok(None)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_the_four_matching_prelude_constructions_replay() {
        let driver = ModuleDriver::new();
        let root = Context::root(driver.foundation.clone(), driver.closure.global_typing());
        let mut goals = BTreeSet::new();
        for recipe in RECIPES {
            let goal = construct(&root, recipe)
                .unwrap()
                .statement()
                .close()
                .unwrap();
            let before = felix_kernel::replay_counters().0;
            let proof = driver.replay_prelude_set_lfp(&goal).unwrap().unwrap();
            assert_eq!(felix_kernel::replay_counters().0 - before, 1);
            assert_eq!(proof.statement().close().as_ref(), Some(&goal));
            assert!(goals.insert(goal));
        }
        let unrelated = root
            .scoped_term(&CanonicalTerm::Truth)
            .unwrap()
            .close()
            .unwrap();
        assert!(driver.replay_prelude_set_lfp(&unrelated).unwrap().is_none());
    }
}
