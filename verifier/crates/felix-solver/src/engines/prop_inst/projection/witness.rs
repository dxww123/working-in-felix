//! A theorem can quantify a sequence of intermediate expressions and end
//! with a conjunction describing one of them. Match the supplied guards;
//! a missing alias may be filled by its definition only when that right
//! side depends exclusively on earlier parameters. The equality is then
//! discharged by reflexivity. No extra imported facts are introduced.
use super::*;
const MAX_CANDIDATES: usize = 8;
const MAX_PARAMETERS: usize = 32;
const MAX_TERM: usize = 1024;

pub(super) fn derive<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    body: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    for (i, p) in problem.premises.iter().enumerate() {
        let (types, tail) = strip_foralls(p.fact.term());
        if types.is_empty()
            || types.len() > MAX_PARAMETERS
            || !types.iter().all(|ty| matches!(ty, CoreType::Set))
        {
            continue;
        }
        let mut result = tail;
        let mut guards = Vec::new();
        while let Term::Imp(g, b) = result {
            guards.push(g.as_ref());
            result = b;
        }
        if guards.len() > MAX_PARAMETERS
            || !guards
                .iter()
                .any(|g| matches!(g, Term::Eq(CoreType::Set, ..)))
            || extract_conj(result).is_none()
        {
            continue;
        }
        let steps = types.len() + guards.len();
        let seed = output_bindings(result, body, types.len(), budget);
        let mut candidates = seed
            .map(|s| instances(problem.ctx, &guards, s, budget))
            .unwrap_or_default();
        if candidates.is_empty() {
            // A reverse or derived contract may describe a different
            // projection of the same theorem. Let its guards determine the
            // parameters when direct output matching is inapplicable.
            candidates = instances(problem.ctx, &guards, vec![None; types.len()], budget);
        }
        for args in candidates {
            if !budget.consume_work(steps) {
                return None;
            }
            let mut trial = rec.clone();
            let theorem = trial.use_premise_in(problem.ctx, i).ok()?;
            let Some(proof) = backchain::apply_with(
                problem.ctx,
                theorem,
                steps,
                args.into_iter(),
                &mut trial,
                |g, r| {
                    if let Term::Eq(_, a, b) = g {
                        if a == b {
                            return r.prove_refl(&problem.ctx.scoped_term(a).ok()?).ok();
                        }
                    }
                    let j = problem
                        .ctx
                        .hypotheses()
                        .iter()
                        .position(|h| h.term() == g)?;
                    r.use_hypothesis_in(problem.ctx, j).ok()
                },
            ) else {
                continue;
            };
            if let Some(pf) = choose(problem.ctx, body, proof, budget, &mut trial) {
                *rec = trial;
                return Some(pf);
            }
        }
    }
    None
}

/// A projected relation may already determine the ambient parameters.
/// Leave the existential variable flexible until its value is available
/// from a proven, fully specialized result.
fn output_bindings<G: Clone + Ord>(
    output: &Term<G>,
    body: &Term<G>,
    n: usize,
    budget: &mut BudgetTracker,
) -> Option<Slots<G>> {
    let candidates = backchain::quantified::conjuncts(output)?;
    for wanted in backchain::quantified::conjuncts(body)? {
        let (head, args) = wanted.application_spine();
        if !matches!(head, Term::Global(_)) || !args.iter().any(|a| matches!(a, Term::Bound(0))) {
            continue;
        }
        'relations: for &fact in &candidates {
            if !budget.consume_work(1) {
                return None;
            }
            let (op, inputs) = fact.application_spine();
            if head != op || args.len() != inputs.len() {
                continue;
            }
            let mut slots = vec![None; n];
            for (x, y) in inputs.into_iter().zip(&args) {
                if matches!(y, Term::Bound(0)) {
                    continue;
                }
                if contains_bound_below(y, 1)
                    || !match_pattern(x, &unshift_canonical(1, 0, y), n, 0, &mut slots)
                {
                    continue 'relations;
                }
            }
            if slots.iter().any(Option::is_some) {
                return Some(slots);
            }
        }
    }
    None
}

fn choose<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    body: &Term<G>,
    derived: BuiltProof<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let body_sc = ctx.extend_binder(CoreType::Set).scoped_term(body).ok()?;
    let extra = derived.statement().clone();
    let child = ctx.extend_hypothesis(extra.clone());
    // Project the entire instantiated contract directly when it is
    // already present. This also avoids guessing an unrelated equation's
    // two sides as possible witnesses.
    if let Some(witness) = project_contract(&child, body, &extra, budget, rec) {
        let (x, pf) = witness;
        let imp = rec.prove_imp_intro(extra.clone(), pf).ok()?;
        let body_pf = rec.prove_imp_elim(imp, derived).ok()?;
        return rec
            .prove_exists_intro_in(ctx, ctx.scoped_term(&x).ok()?, body_sc, body_pf)
            .ok();
    }
    let mut stack = vec![extra.term()];
    while let Some(t) = stack.pop() {
        if !budget.consume_work(1) {
            return None;
        }
        if let Some((_, a, b)) = extract_conj(t) {
            stack.extend([b, a]);
            continue;
        }
        let Term::Eq(CoreType::Set, l, r) = t else {
            continue;
        };
        for x in [r, l] {
            let mut trial = rec.clone();
            let witness = child.scoped_term(x).ok()?;
            let goal = felix_core::instantiate_canonical(x, body);
            let Some(proof) = build(&child, &goal, budget, &mut trial, MAX_DEPTH) else {
                continue;
            };
            let imp = trial.prove_imp_intro(extra.clone(), proof).ok()?;
            let inst = trial.prove_imp_elim(imp, derived.clone()).ok()?;
            let proof = trial
                .prove_exists_intro_in(ctx, witness, body_sc, inst)
                .ok()?;
            *rec = trial;
            return Some(proof);
        }
    }
    None
}

fn project_contract<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    body: &Term<G>,
    source: &ScopedCheckedCore<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<(Term<G>, BuiltProof<G>)> {
    let parts = backchain::quantified::conjuncts(source.term())?;
    let mut index = backchain::quantified::AtomIndex::new();
    for &atom in &parts {
        if matches!(atom, Term::App(..)) {
            index.insert(atom, budget)?;
        }
    }
    for pat in backchain::quantified::conjuncts(body)? {
        if !matches!(pat, Term::App(..)) {
            continue;
        }
        let mut slots = [None];
        if index.matching(pat, &mut slots, budget).is_none() {
            continue;
        }
        let [Some(x)] = slots else {
            continue;
        };
        let goal = felix_core::instantiate_canonical(&x, body);
        if !backchain::quantified::conjuncts(&goal)?
            .iter()
            .all(|atom| parts.contains(atom))
        {
            continue;
        }
        let pf = backchain::prove(ctx, &goal, budget, rec, MAX_DEPTH)?;
        return Some((x, pf));
    }
    None
}

type Slots<G> = Vec<Option<Term<G>>>;

pub(super) fn defined<G: Clone + Ord>(guard: &Term<G>, slots: &Slots<G>) -> Option<Slots<G>> {
    let Term::Eq(CoreType::Set, l, r) = guard else {
        return None;
    };
    let Term::Bound(j) = l.as_ref() else {
        return None;
    };
    let i = slots.len().checked_sub(j + 1)?;
    if slots[i].is_some() || contains_bound_below(r, j + 1) {
        return None;
    }
    let args = slots[..i].iter().cloned().collect::<Option<Vec<_>>>()?;
    let value = instantiate_many(&unshift_canonical(j + 1, 0, r), &args);
    if prop_term_size_bounded(&value, MAX_TERM) >= MAX_TERM {
        return None;
    }
    let mut next = slots.clone();
    next[i] = Some(value);
    Some(next)
}

pub(super) fn instances<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    guards: &[&Term<G>],
    seed: Slots<G>,
    budget: &mut BudgetTracker,
) -> Vec<Vec<Term<G>>> {
    let n = seed.len();
    let mut candidates = vec![(0, seed)];
    for &g in guards {
        let mut next = Vec::new();
        for (score, slots) in candidates {
            let before = next.len();
            for h in ctx.hypotheses() {
                if std::mem::discriminant(g) != std::mem::discriminant(h.term()) {
                    continue;
                }
                if !budget.consume_work(1) {
                    return vec![];
                }
                let mut trial = slots.clone();
                if match_pattern(g, h.term(), n, 0, &mut trial) {
                    next.push((score + 1, trial));
                }
                if next.len() >= MAX_CANDIDATES {
                    break;
                }
            }
            if next.len() == before {
                if let Some(alias) = defined(g, &slots) {
                    next.push((score, alias));
                }
            }
            if next.len() >= MAX_CANDIDATES {
                break;
            }
        }
        next.sort_by_key(|(score, _)| std::cmp::Reverse(*score));
        candidates = next;
    }
    candidates
        .into_iter()
        .filter_map(|(_, s)| s.into_iter().collect())
        .collect()
}
