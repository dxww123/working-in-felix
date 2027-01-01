//! Normalize ground applications using guarded equations. In a curried
//! presentation of an operation its arguments may be wrapped in an ordered
//! pair or several projections. Match the whole tree, keeping that encoding
//! opaque. Every rewrite, including each guard, is proved explicitly.

use super::*;

mod cancellation;
pub(super) mod equation;
pub(super) mod factor;
mod quantified_guard;
pub(super) mod transport;

struct Rule<'a, G> {
    index: usize,
    guard: Option<&'a CanonicalTerm<G>>,
    pattern: &'a CanonicalTerm<G>,
    arity: usize,
    steps: usize,
    flip: bool,
}

/// Orient a reassociation so that the first differing argument gets
/// smaller. This is only a search heuristic, never an assumed identity.
fn orientation<G: Eq>(l: &CanonicalTerm<G>, r: &CanonicalTerm<G>) -> Option<bool> {
    use CanonicalTerm::*;
    match (l, r) {
        (App(a, b), App(c, d)) if a == c => orientation(b, d),
        (App(a, _), App(c, _)) => orientation(a, c),
        (Bound(_), App(..)) => Some(true),
        (App(..), Bound(_)) => Some(false),
        _ => None,
    }
}

fn rule<G: Eq>(index: usize, mut body: &CanonicalTerm<G>, ground: bool) -> Option<Rule<'_, G>> {
    use CanonicalTerm::*;
    let (mut arity, mut steps) = (0, 0);
    let mut guard = None;
    while steps < 16 {
        match body {
            Forall(_, b) => {
                guard = None;
                arity += 1;
                body = b;
            }
            Imp(a, b) => {
                if matches!(a.as_ref(), Eq(CoreType::Set, ..)) {
                    guard = Some(a.as_ref());
                }
                body = b;
            }
            _ => break,
        }
        steps += 1;
    }
    let Eq(CoreType::Set, l, r) = body else {
        return None;
    };
    let (lh, args) = l.application_spine();
    let (rh, right_args) = r.application_spine();
    // Ground computations also use constructor equations such as
    // f(x, s(y)) = g(f(x, y), x). Honor their given direction. The
    // normalizer bounds rewrite count and depth even for cyclic inputs.
    let constructor = ground
        && (1..=2).contains(&arity)
        && matches!(lh, Global(_))
        && args.iter().any(|a| !matches!(a, Bound(_)));
    // Projections and distributivity laws change the operation at the
    // head of an application. Honor their orientation, while leaving
    // permutations within a single operation to the factoring pass.
    let changes_operator = match (args.first(), right_args.first()) {
        (Some(a), Some(b)) => {
            let first = a.application_spine().0;
            let second = b.application_spine().0;
            first != second && matches!(first, Global(_)) && matches!(second, Global(_))
        }
        _ => false,
    };
    let projection = arity > 0
        && steps > arity
        && matches!(lh, Global(_))
        && args.iter().any(|a| matches!(a, App(..)))
        && (lh != rh || changes_operator);
    let flip = if projection {
        false
    } else if lh == rh && arity >= 3 {
        orientation(l, r)?
    } else if constructor
        || (arity > 0
            && args.len() == arity
            && steps == arity
            && args.iter().all(|a| matches!(a, Bound(_))))
    {
        false
    } else {
        return None;
    };
    Some(Rule {
        index,
        guard,
        pattern: if flip { r } else { l },
        arity,
        steps,
        flip,
    })
}

pub(super) fn try_prove<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    work: &mut usize,
) -> Option<BuiltProof<G>> {
    let CanonicalTerm::Eq(CoreType::Set, l, r) = problem.goal.term() else {
        return None;
    };
    if matches!(
        (l.as_ref(), r.as_ref()),
        (
            CanonicalTerm::App(..),
            CanonicalTerm::Global(_) | CanonicalTerm::Intrinsic(_)
        )
    ) {
        return cancellation::try_prove(problem, budget, rec, work);
    }
    if !matches!(
        (l.as_ref(), r.as_ref()),
        (CanonicalTerm::App(..), CanonicalTerm::App(..))
            | (CanonicalTerm::Bound(_), CanonicalTerm::App(..))
            | (CanonicalTerm::App(..), CanonicalTerm::Bound(_))
    ) {
        return None;
    }
    if let Some(proof) = quantified_guard::prove(problem, budget, rec, work) {
        return Some(proof);
    }
    if let Some(proof) = cancellation::try_prove(problem, budget, rec, work) {
        return Some(proof);
    }
    let ground = problem.ctx.types().is_empty();
    let rules: Vec<_> = problem
        .premises
        .iter()
        .enumerate()
        .filter_map(|(i, p)| rule(i, p.fact.term(), ground))
        .take(24)
        .collect();
    if !rules
        .iter()
        .any(|r| r.steps > r.arity && (ground || r.arity >= 3))
    {
        return None;
    }
    let mut slice = budget.with_work_cap((budget.remaining_work() / 2).min(1024));
    let before = slice.remaining_work();
    let mut trial = rec.clone();
    let mut normalizer = Normalizer {
        ctx: problem.ctx,
        rules: &rules,
        guards: std::collections::BTreeMap::new(),
        guard_depth: if ground { 48 } else { 8 },
        visits: 2048,
        rewrites: 64,
    };
    let proof = (|| {
        if !ground {
            let mut attempt = trial.clone();
            if let Some(proof) = factor::prove(problem, &mut slice, &mut attempt) {
                trial = attempt;
                return Some(proof);
            }
        }
        let (left, pf_l) = normalizer.normalize(l, &mut slice, &mut trial, 0)?;
        let (right, pf_r) = normalizer.normalize(r, &mut slice, &mut trial, 0)?;
        if left != right {
            if pf_l.is_none() && pf_r.is_none() {
                return None;
            }
            let eq = CanonicalTerm::Eq(CoreType::Set, left.into(), right.into());
            let target = problem.ctx.scoped_term(&eq).ok()?;
            let part = SolverProblem {
                goal: &target,
                ..problem.clone()
            };
            let mut middle = factor::prove(&part, &mut slice, &mut trial)?;
            if let Some(p) = pf_l {
                middle = trial.prove_trans_in(problem.ctx, p, middle).ok()?;
            }
            if let Some(p) = pf_r {
                let inv = trial.prove_symm_in(problem.ctx, p).ok()?;
                middle = trial.prove_trans_in(problem.ctx, middle, inv).ok()?;
            }
            return Some(middle);
        }
        match (pf_l, pf_r) {
            (Some(a), Some(b)) => {
                let b = trial.prove_symm_in(problem.ctx, b).ok()?;
                trial.prove_trans_in(problem.ctx, a, b).ok()
            }
            (Some(a), None) => Some(a),
            (None, Some(b)) => trial.prove_symm_in(problem.ctx, b).ok(),
            _ => None,
        }
    })();
    let spent = budget.settle(before, &slice);
    *work += spent;
    if proof.is_some() {
        *rec = trial;
    }
    proof
}

struct Normalizer<'a, G> {
    ctx: &'a ProofContext<G>,
    rules: &'a [Rule<'a, G>],
    guards: std::collections::BTreeMap<CanonicalTerm<G>, BuiltProof<G>>,
    guard_depth: usize,
    visits: usize,
    rewrites: usize,
}

impl<G: Clone + Ord> Normalizer<'_, G> {
    fn normalize(
        &mut self,
        term: &CanonicalTerm<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
        depth: usize,
    ) -> Option<(CanonicalTerm<G>, Option<BuiltProof<G>>)> {
        if depth >= 64 || self.visits == 0 || budget.remaining_work() == 0 {
            return None;
        }
        self.visits -= 1;
        let CanonicalTerm::App(f, a) = term else {
            return Some((term.clone(), None));
        };
        // A local name can carry the guard needed for this entire
        // application. Fold before rewriting its arguments destroys the
        // exact match. Bound variables are terminal for this normalizer.
        for (ix, h) in self.ctx.hypotheses().iter().enumerate() {
            if let CanonicalTerm::Eq(CoreType::Set, l, r) = h.term() {
                if r.as_ref() == term && matches!(l.as_ref(), CanonicalTerm::Bound(_)) {
                    if !budget.consume_work(1) {
                        return None;
                    }
                    let eq = rec.use_hypothesis_in(self.ctx, ix).ok()?;
                    return Some((
                        l.as_ref().clone(),
                        Some(rec.prove_symm_in(self.ctx, eq).ok()?),
                    ));
                }
            }
        }
        let (nf, fp) = self.normalize(f, budget, rec, depth + 1)?;
        let (na, ap) = self.normalize(a, budget, rec, depth + 1)?;
        let changed = fp.is_some() || ap.is_some();
        let mut proof = if changed {
            let fp = match fp {
                Some(p) => p,
                None => rec.prove_refl(&self.ctx.scoped_term(f).ok()?).ok()?,
            };
            let ap = match ap {
                Some(p) => p,
                None => rec.prove_refl(&self.ctx.scoped_term(a).ok()?).ok()?,
            };
            Some(rec.prove_cong_app(fp, ap).ok()?)
        } else {
            None
        };
        let current = if changed {
            CanonicalTerm::app(nf, na)
        } else {
            term.clone()
        };
        let Some(step) = self.rewrite(&current, budget, rec) else {
            return Some((current, proof));
        };
        let CanonicalTerm::Eq(_, _, target) = step.statement().term() else {
            return None;
        };
        if self.rewrites == 0 || prop_term_size_bounded(target, 512) > 512 {
            return None;
        }
        self.rewrites -= 1;
        let (result, tail) = self.normalize(target, budget, rec, depth + 1)?;
        proof = Some(match proof {
            None => step,
            Some(p) => rec.prove_trans_in(self.ctx, p, step).ok()?,
        });
        if let Some(tail) = tail {
            proof = Some(rec.prove_trans_in(self.ctx, proof?, tail).ok()?);
        }
        Some((result, proof))
    }

    fn rewrite(
        &mut self,
        t: &CanonicalTerm<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        for (ix, h) in self.ctx.hypotheses().iter().enumerate() {
            if matches!(h.term(),CanonicalTerm::Eq(CoreType::Set,l,r) if l.as_ref()==t&&l!=r)
                && budget.consume_work(1)
            {
                return rec.use_hypothesis_in(self.ctx, ix).ok();
            }
        }
        for rule in self.rules {
            let mut binding = vec![None; rule.arity];
            if !match_pattern(rule.pattern, t, rule.arity, 0, &mut binding) {
                continue;
            }
            // An equation guard can determine a hidden parameter, e.g.
            // z = product(X, family). Matching it never discharges the
            // premise: the rule application still has to prove every guard.
            if let Some(guard) = rule.guard.filter(|_| binding.iter().any(Option::is_none)) {
                for hyp in self.ctx.hypotheses() {
                    if !matches!(hyp.term(), CanonicalTerm::Eq(CoreType::Set, ..)) {
                        continue;
                    }
                    if !budget.consume_work(1) {
                        return None;
                    }
                    let mut next = binding.clone();
                    if match_pattern(guard, hyp.term(), rule.arity, 0, &mut next)
                        && next.iter().all(Option::is_some)
                    {
                        binding = next;
                        break;
                    }
                }
            }
            let Some(args) = binding.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            if !budget.consume_work(1) {
                return None;
            }
            let mut trial = rec.clone();
            let src = trial.use_premise_in(self.ctx, rule.index).ok()?;
            let mut pending = Vec::new();
            let Some(mut step) = backchain::apply_with(
                self.ctx,
                src,
                rule.steps,
                args.into_iter(),
                &mut trial,
                |guard, rec| {
                    if let Some(proof) = self.guards.get(guard) {
                        return Some(proof.clone());
                    }
                    let proof = prove_guard(self.ctx, guard, budget, rec, self.guard_depth)?;
                    pending.push((guard.clone(), proof.clone()));
                    Some(proof)
                },
            ) else {
                continue;
            };
            if rule.flip {
                step = trial.prove_symm_in(self.ctx, step).ok()?;
            }
            // Cached proofs may reference the trial's new import slots. Make
            // them visible only when the entire rewrite commits.
            self.guards.extend(pending);
            *rec = trial;
            return Some(step);
        }
        None
    }
}

/// Split guards first so an atomic fact can be discharged by a local
/// equivalence even when the other conjunct requires a quantified rule.
fn prove_guard<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    guard: &CanonicalTerm<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    use CanonicalTerm::*;
    if depth == 0 {
        return None;
    }
    if let And(a, b) = guard {
        if !budget.consume_work(1) {
            return None;
        }
        let left = prove_guard(ctx, a, budget, rec, depth - 1)?;
        let right = prove_guard(ctx, b, budget, rec, depth - 1)?;
        return rec.prove_and_intro(left, right).ok();
    }
    if let Some(proof) = backchain::prove(ctx, guard, budget, rec, depth) {
        return Some(proof);
    }
    let App(f, target) = guard else {
        return None;
    };
    for (i, h) in ctx.hypotheses().iter().enumerate() {
        let Eq(CoreType::Set, l, r) = h.term() else {
            continue;
        };
        let (other, flip) = if r == target {
            (l, false)
        } else if l == target {
            (r, true)
        } else {
            continue;
        };
        if !budget.consume_work(1) {
            return None;
        }
        let fact = App(f.clone(), other.clone());
        // Guard membership may itself require a closure theorem. Limit
        // congruence to this step so symmetric local equations cannot loop.
        let mut trial = rec.clone();
        let Some(known) = backchain::prove(ctx, &fact, budget, &mut trial, depth - 1) else {
            continue;
        };
        *rec = trial;
        let eq = rec.use_hypothesis_in(ctx, i).ok()?;
        let eq = if flip {
            rec.prove_symm_in(ctx, eq).ok()?
        } else {
            eq
        };
        let fixed = rec.prove_refl(&ctx.scoped_term(f).ok()?).ok()?;
        let congruence = rec.prove_cong_app(fixed, eq).ok()?;
        return rec.prove_eq_mp(congruence, known).ok();
    }
    None
}

#[cfg(test)]
mod tests;
