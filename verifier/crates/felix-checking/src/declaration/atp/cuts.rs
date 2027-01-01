//! A checked type argument from the preceding explicit auto statement.
//! The local proof is rebuilt in that earlier context. Neither a cache entry
//! nor a subsequent source step can authorize the guard or its imports.
use super::*;
use felix_core::CoreIntrinsicTag;
use CanonicalTerm::*;

type Term = CanonicalTerm<GlobalId>;
type Fact = FrozenCheckedCore<GlobalId>;
type Proof = BuiltProof<GlobalId>;

#[derive(Clone, Copy, Debug)]
pub(in crate::declaration) struct PreviousAuto<'a> {
    pub(in crate::declaration) ctx: &'a ProofContext<GlobalId>,
    pub(in crate::declaration) claim: &'a ScopedCheckedCore<GlobalId>,
    pub(in crate::declaration) cited: &'a BTreeSet<String>,
}

fn member(term: &Term) -> Option<(&Term, &Term)> {
    let App(f, domain) = term else { return None };
    let App(op, item) = f.as_ref() else {
        return None;
    };
    matches!(op.as_ref(), Intrinsic(CoreIntrinsicTag::Member)).then_some((item, domain))
}

// Consider only exposed operands of asserted equalities. Never descend under
// a binder, a temporary assumption or an unselected disjunction.
fn operands(term: &Term) -> Vec<&Term> {
    let mut pending = vec![term];
    let mut out = Vec::new();
    let mut fuel = 64;
    while let Some(part) = pending.pop() {
        if fuel == 0 {
            break;
        }
        fuel -= 1;
        match part {
            And(l, r) => pending.extend([r.as_ref(), l.as_ref()]),
            Eq(CoreType::Set, l, r) => {
                for side in [l.as_ref(), r.as_ref()] {
                    if matches!(side, App(..)) {
                        out.push(side);
                    }
                }
            }
            _ => {}
        }
    }
    out
}

fn type_instance(rule: &Term, operand: &Term) -> Option<Term> {
    let (mut n, mut body) = (0, rule);
    while let Forall(CoreType::Set, rest) = body {
        n += 1;
        if n > 16 {
            return None;
        }
        body = rest;
    }
    for _ in 0..16 {
        let Imp(_, rest) = body else { break };
        body = rest;
    }
    let (pattern, _) = member(body)?;
    if n == 0 || !matches!(pattern, App(..)) {
        return None;
    }
    let mut params = vec![None; n];
    if !match_selected_template(pattern, n, 0, operand, &mut params, &[], 0) {
        return None;
    }
    let args: Vec<_> = params.into_iter().collect::<Option<_>>()?;
    Some(instantiate_param_template(body, &args))
}

struct GuardCandidate<'a> {
    ctx: &'a ProofContext<GlobalId>,
    proof: Proof,
    target: ScopedCheckedCore<GlobalId>,
    import_count: usize,
}

impl GuardCandidate<'_> {
    fn eliminate(self, imports: &[Fact], body: Proof) -> Result<Proof, CheckingError> {
        // The solver proved only a conditional statement. Check the evidence
        // before discharging its assumption, in the previous context and with
        // no access to imports introduced by the conditional proof. A failed
        // route probe never needs this replay.
        let prefix = imports.get(..self.import_count).ok_or_else(|| {
            CheckingError::KernelReplayFailed("missing imports for a local cut".into())
        })?;
        replay::scoped(self.ctx, prefix, &self.proof, &self.target)?;
        implication_introduction_proof(self.target, body)
            .and_then(|imp| implication_elimination_proof(imp, self.proof.weaken_hypotheses(1)))
            .map_err(|e| CheckingError::KernelReplayFailed(format!("local cut: {e:?}")))
    }
}

impl<'a> PreviousAuto<'a> {
    fn applies(self, ctx: &ProofContext<GlobalId>) -> bool {
        self.ctx.types() == ctx.types()
            && ctx.hypotheses().split_first() == Some((self.claim, self.ctx.hypotheses()))
    }

    fn guard(
        self,
        driver: &ModuleDriver,
        goal: &ScopedCheckedCore<GlobalId>,
        imports: &mut ProofImports,
    ) -> Option<GuardCandidate<'a>> {
        if self.cited.len() < 2 || self.cited.len() > 32 {
            return None;
        }
        let previous = operands(self.claim.term());
        let current = operands(goal.term());
        let rules: Vec<_> = self
            .cited
            .iter()
            .filter_map(|name| driver.facts.get(name).map(|fact| (name, fact)))
            .collect();
        for operand in previous.into_iter().filter(|x| current.contains(x)).take(4) {
            for (name, rule) in &rules {
                let Some(guard) = type_instance(rule.term(), operand) else {
                    continue;
                };
                let Some((_, domain)) = member(&guard) else {
                    continue;
                };
                let mut leaves = Vec::new();
                for (i, h) in self.ctx.hypotheses().iter().enumerate() {
                    collect_selected_conjuncts(i, h.term(), &mut Vec::new(), &mut leaves);
                }
                let eqs = extract_local_set_eqs(&leaves);
                // An unrelated typing theorem in the citation list does not
                // qualify. Another actually used rule must take this guard.
                if !rules.iter().any(|(_, consumer)| {
                    if consumer == rule {
                        return false;
                    }
                    let Forall(CoreType::Set, b) = consumer.term() else {
                        return false;
                    };
                    let Imp(p, _) = b.as_ref() else { return false };
                    let Some((Bound(0), carrier)) = member(p) else {
                        return false;
                    };
                    let expected = felix_core::instantiate_canonical(operand, carrier);
                    match_selected_template(&expected, 0, 0, domain, &mut [], &eqs, 2)
                }) {
                    continue;
                }
                let Ok(target) = self.ctx.scoped_term(&guard) else {
                    continue;
                };
                let base = imports.len();
                let Some(proof) = driver.try_apply_selected_fact(
                    self.ctx,
                    &target,
                    driver.selected_fact(name, rule),
                    &crate::notion::NotionRegistry::default(),
                    imports,
                ) else {
                    imports.truncate(base);
                    continue;
                };
                let (used, _) = proof.derivation().used_imports_and_external_hypotheses();
                if used.is_empty() || used.iter().any(|i| imports.get(i.0) != Some(*rule)) {
                    imports.truncate(base);
                    continue;
                }
                return Some(GuardCandidate {
                    ctx: self.ctx,
                    proof,
                    target,
                    import_count: imports.len(),
                });
            }
        }
        None
    }
}

impl ModuleDriver {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn try_auto_solver(
        &mut self,
        ctx: &ProofContext<GlobalId>,
        goal: &ScopedCheckedCore<GlobalId>,
        premises: &[Premise],
        direct_count: usize,
        imports: &mut ProofImports,
        attempt: Attempt<'_>,
        opts: AutoDischargeOptions<'_>,
    ) -> Result<Option<(Proof, &'static str)>, CheckingError> {
        let base = imports.len();
        let previous = opts.previous.filter(|p| {
            p.applies(ctx)
                && !self.has_pending_obligations()
                && self.internal_solver.config.enabled
                && opts.refs.is_some()
                && opts.excluded_premises.is_empty()
        });
        let cut = previous.and_then(|step| step.guard(self, goal, imports));
        let extended = cut
            .as_ref()
            .map(|guard| ctx.extend_hypothesis(guard.target.clone()));
        let mut outcome = self
            .try_discharge_with_internal_solver(
                extended.as_ref().unwrap_or(ctx),
                goal,
                premises,
                direct_count,
                imports.append_buffer(),
                attempt,
            )
            .inspect_err(|_| imports.truncate(base))?;
        let mut cut = cut;
        if cut.is_some() && outcome.is_none() {
            imports.truncate(base);
            cut = None;
            outcome = self.try_discharge_with_internal_solver(
                ctx,
                goal,
                premises,
                direct_count,
                imports.append_buffer(),
                attempt,
            )?;
        }
        let Some((proof, engine, used)) = outcome else {
            return Ok(None);
        };
        imports.bind_solver_slots(&used);
        let proof = if let Some(witness) = cut {
            let body = witness
                .eliminate(imports, proof)
                .inspect_err(|_| imports.truncate(base))?;
            replay::check_statement(ctx, body.statement(), goal)
                .inspect_err(|_| imports.truncate(base))?;
            body
        } else {
            proof
        };
        if let (Some(refs), Some(cited)) = (opts.refs, opts.cited) {
            let mut cited = cited.borrow_mut();
            for dependency in used {
                let premise = dependency.premise;
                if matches!(premise.origin, Origin::Imported)
                    && refs.iter().any(|r| r.0 == premise.name)
                    && self.facts.get(&premise.name) == Some(&premise.fact)
                {
                    cited.insert(premise.name.clone());
                }
            }
        }
        Ok(Some((proof, engine)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_missing_guard_or_a_temporary_hypothesis_never_supplies_a_cut() {
        let mut driver = ModuleDriver::new();
        let root = ProofContext::root(driver.foundation.clone(), driver.closure.global_typing());
        let set = CoreType::Set;
        let pair = Term::app(
            Term::app(Intrinsic(CoreIntrinsicTag::OrderedPair), Bound(1)),
            Bound(0),
        );
        let mem = |item: Term| {
            Term::app(
                Term::app(Intrinsic(CoreIntrinsicTag::Member), item.clone()),
                item,
            )
        };
        let proj = |item: Term| {
            Term::eq_term(
                set.clone(),
                Term::app(Intrinsic(CoreIntrinsicTag::FirstProjection), item.clone()),
                item,
            )
        };
        let rule = Term::forall(
            set.clone(),
            Term::forall(set.clone(), Term::imp(Falsum, mem(pair.clone()))),
        );
        let consumer = Term::forall(set.clone(), Term::imp(mem(Bound(0)), proj(Bound(0))));
        for (key, term) in [("build", rule), ("use", consumer)] {
            driver
                .insert_fact_alias(
                    key.into(),
                    root.scoped_term(&term).unwrap().close().unwrap(),
                )
                .unwrap();
        }
        let ctx = root.extend_binder(set.clone()).extend_binder(set.clone());
        let claim = ctx.scoped_term(&proj(pair)).unwrap();
        let cited = BTreeSet::from(["build".into(), "use".into()]);
        let previous = PreviousAuto {
            ctx: &ctx,
            claim: &claim,
            cited: &cited,
        };
        let mut imports = ProofImports::default();
        assert!(previous.guard(&driver, &claim, &mut imports).is_none());
        assert!(imports.is_empty());
        let branch = ctx.extend_hypothesis(ctx.scoped_term(&Falsum).unwrap());
        assert!(!previous.applies(&branch.extend_hypothesis(claim.clone())));
        assert!(!previous.applies(&ctx.extend_binder(CoreType::Set)));
        assert!(previous.applies(&ctx.extend_hypothesis(claim.clone())));
    }

    #[test]
    fn a_missed_solver_route_does_not_replay_a_speculative_guard() {
        let mut driver = ModuleDriver::new();
        driver.set_internal_solver_config(felix_solver::SolverConfig::enabled_default());
        let root = ProofContext::root(driver.foundation.clone(), driver.closure.global_typing());
        let pair = Term::app(
            Term::app(Intrinsic(CoreIntrinsicTag::OrderedPair), Bound(1)),
            Bound(0),
        );
        let mem = |item: Term| {
            Term::app(
                Term::app(Intrinsic(CoreIntrinsicTag::Member), item.clone()),
                item,
            )
        };
        let claim = |item: Term| {
            Term::eq_term(
                CoreType::Set,
                Term::app(Intrinsic(CoreIntrinsicTag::FirstProjection), item.clone()),
                item,
            )
        };
        let rule = Term::forall(
            CoreType::Set,
            Term::forall(CoreType::Set, mem(pair.clone())),
        );
        let consumer = Term::forall(CoreType::Set, Term::imp(mem(Bound(0)), claim(Bound(0))));
        for (key, t) in [("build", rule), ("use", consumer)] {
            driver
                .insert_fact_alias(key.into(), root.scoped_term(&t).unwrap().close().unwrap())
                .unwrap();
        }
        let ctx = root
            .extend_binder(CoreType::Set)
            .extend_binder(CoreType::Set);
        let goal = ctx.scoped_term(&claim(pair)).unwrap();
        let current = ctx.extend_hypothesis(goal.clone());
        let cited = BTreeSet::from(["build".into(), "use".into()]);
        let previous = PreviousAuto {
            ctx: &ctx,
            claim: &goal,
            cited: &cited,
        };
        let mut imports = ProofImports::default();
        assert!(previous.guard(&driver, &goal, &mut imports).is_some());
        assert!(!imports.is_empty());
        imports.truncate(0);
        let before = felix_kernel::replay_counters();
        let opts = AutoDischargeOptions {
            previous: Some(previous),
            refs: Some(&[]),
            ..Default::default()
        };
        let miss = driver
            .try_auto_solver(
                &current,
                &goal,
                &[],
                0,
                &mut imports,
                Attempt::CachedOnly,
                opts,
            )
            .unwrap();
        assert!(miss.is_none());
        assert!(imports.is_empty());
        assert_eq!(felix_kernel::replay_counters(), before);
    }

    #[test]
    fn a_guard_cannot_borrow_an_import_from_the_conditional_proof() {
        let driver = ModuleDriver::new();
        let root = ProofContext::root(driver.foundation.clone(), driver.closure.global_typing());
        let target = root.scoped_term(&Truth).unwrap();
        let later = target.close().unwrap();
        let candidate = GuardCandidate {
            ctx: &root,
            proof: felix_kernel::imported_proof(&root, felix_kernel::ImportIx(0), &later),
            target: target.clone(),
            import_count: 0,
        };
        let current = root
            .extend_hypothesis(target.clone())
            .extend_hypothesis(target);
        let body = hypothesis_proof(&current, HypothesisIx(0)).unwrap();
        assert!(matches!(
            candidate.eliminate(&[later], body),
            Err(CheckingError::KernelReplayFailed(_))
        ));
    }
}
