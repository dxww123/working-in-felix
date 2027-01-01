//! Match a guarded existential theorem against local conjunctions. Index
//! the rigid heads first and bound the number of simultaneous candidates.
use super::*;

const MAX_CANDIDATES: usize = 8;
type Slots<G> = Vec<Option<Term<G>>>;

pub(super) fn projects<G>(mut source: &Term<G>, mut goal: &Term<G>) -> bool {
    for _ in 0..MAX_DEPTH {
        let (Exists(Set, a), Exists(Set, b)) = (source, goal) else {
            return false;
        };
        source = a;
        goal = b;
        if !matches!(goal, Exists(..)) {
            return matches!(source, Exists(Set, ..));
        }
    }
    false
}

/// When only a projection of an existential package is needed, the names
/// used by the remaining witnesses may be absent from the goal. A rigid
/// input with exactly one local match can constrain several parameters
/// before a more ambiguous guard consumes the candidate limit.
fn join_inputs<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    guards: &[&Term<G>],
    n: usize,
    budget: &mut BudgetTracker,
) -> Option<Slots<G>> {
    let mut slots = vec![None; n];
    for &g in guards {
        if !matches!(g, App(..) | Forall(..)) {
            continue;
        }
        let mut only = None;
        for h in ctx.hypotheses().iter().take(MAX_POOL_FACTS) {
            let term = h.term();
            if !potential(g, term) {
                continue;
            }
            if !budget.consume_work(1) {
                return None;
            }
            let mut test = slots.clone();
            if !match_pattern(g, term, n, 0, &mut test) {
                continue;
            }
            if only.as_ref().is_some_and(|v| v != &test) {
                only = None;
                break;
            }
            only = Some(test);
        }
        if let Some(value) = only {
            slots = value;
        }
    }
    slots.iter().any(Option::is_some).then_some(slots)
}

fn potential<G: Clone + Ord>(pattern: &Term<G>, fact: &Term<G>) -> bool {
    match (pattern, fact) {
        (App(..), App(..)) => pattern.application_spine().0 == fact.application_spine().0,
        (Eq(Set, _, a), Eq(Set, _, b)) => {
            matches!(a.as_ref(), Bound(_)) || a.application_spine().0 == b.application_spine().0
        }
        (Not(_), Not(_)) | (Forall(..), Forall(..)) | (And(..), And(..)) => true,
        _ => false,
    }
}
/// When a goal projects some of the outputs, rigid relations mentioning a
/// witness can identify enclosing parameters without a Cartesian product
/// of all ambient typing facts. Keep the witness indices rigid throughout.
fn seed<G: Clone + Ord>(
    mut out: &Term<G>,
    mut goal: &Term<G>,
    n: usize,
    budget: &mut BudgetTracker,
) -> Option<Slots<G>> {
    let mut depth = 0;
    while let (Exists(Set, x), Exists(Set, y)) = (out, goal) {
        out = x;
        goal = y;
        depth += 1;
    }
    if depth == 0 || depth > MAX_DEPTH {
        return None;
    }
    let results = backchain::quantified::conjuncts(out)?;
    let mut seed = vec![None; n];
    for needed in backchain::quantified::conjuncts(goal)? {
        if !matches!(needed, App(..)) || !contains_bound_below(needed, depth) {
            continue;
        }
        let head = needed.application_spine().0;
        let mut candidate = None;
        for &p in &results {
            if !matches!(p, App(..)) || p.application_spine().0 != head {
                continue;
            }
            if !budget.consume_work(1) {
                return None;
            }
            let mut next = seed.clone();
            if !match_pattern(p, needed, n, depth, &mut next) {
                continue;
            }
            if candidate.as_ref().is_some_and(|old| old != &next) {
                candidate = None;
                break;
            }
            candidate = Some(next);
        }
        if let Some(joined) = candidate {
            seed = joined;
        }
    }
    seed.iter().any(Option::is_some).then_some(seed)
}

/// A named constructor in the goal can pin parameters used in early
/// typing guards. Resolve only unambiguous flat definitions. Nested
/// applications may hide local aliases and are left to ordinary matching.
fn anchor<G: Clone + Ord>(
    guards: &[&Term<G>],
    facts: &[&Term<G>],
    slots: &mut Slots<G>,
    budget: &mut BudgetTracker,
) -> Option<()> {
    let n = slots.len();
    for g in guards {
        let Eq(Set, name, value) = g else {
            continue;
        };
        let Bound(i) = name.as_ref() else {
            continue;
        };
        let Some(Some(known)) = slots.get(n.checked_sub(i + 1)?) else {
            continue;
        };
        if !matches!(value.as_ref(), App(..))
            || value
                .application_spine()
                .1
                .iter()
                .any(|v| matches!(v, App(..)))
        {
            continue;
        }
        let mut only = None;
        for fact in facts {
            let Eq(Set, key, _) = fact else {
                continue;
            };
            if key.as_ref() != known {
                continue;
            }
            if !budget.consume_work(1) {
                return None;
            }
            let mut test = slots.clone();
            if !match_pattern(g, fact, n, 0, &mut test) {
                continue;
            }
            if only.as_ref().is_some_and(|old| old != &test) {
                only = None;
                break;
            }
            only = Some(test);
        }
        if let Some(test) = only {
            *slots = test;
        }
    }
    Some(())
}

pub(in super::super) fn candidates<G: Clone + Ord>(
    local: &Local<'_, G>,
    guards: &[&Term<G>],
    mut initial: Slots<G>,
    budget: &mut BudgetTracker,
) -> Option<Vec<Slots<G>>> {
    let mut facts = Vec::new();
    for h in local.ctx.hypotheses() {
        if !budget.consume_work(1) || facts.len() > 256 {
            return None;
        }
        // Preserve joint bindings when the rule asks for a whole conjunction.
        if matches!(h.term(), And(..)) && guards.iter().any(|g| matches!(g, And(..))) {
            facts.push(h.term());
        }
        if let Some(atoms) = backchain::quantified::conjuncts(h.term()) {
            facts.extend(atoms);
        }
    }
    let n = initial.len();
    if n > MAX_DEPTH && initial.iter().any(Option::is_some) {
        anchor(guards, &facts, &mut initial, budget)?;
    }
    let mut rows = vec![initial];
    for &g in guards {
        let mut next = Vec::new();
        for fact in facts.iter().copied().filter(|h| potential(g, h)) {
            for row in &rows {
                if !budget.consume_work(1) {
                    return None;
                }
                let mut attempt = row.clone();
                if local.matches(g, fact, &mut attempt, MAX_DEPTH) && !next.contains(&attempt) {
                    next.push(attempt);
                }
                if next.len() == MAX_CANDIDATES {
                    break;
                }
            }
            if next.len() == MAX_CANDIDATES {
                break;
            }
        }
        // Equality is symmetric. A definition written with its name
        // on the right still supplies the same evidence after reversal.
        if next.is_empty() && matches!(g, Eq(Set, _, _)) {
            for &fact in &facts {
                let Eq(Set, l, r) = fact else {
                    continue;
                };
                let flipped = Eq(Set, r.clone(), l.clone());
                if !potential(g, &flipped) {
                    continue;
                }
                for row in &rows {
                    if !budget.consume_work(1) {
                        return None;
                    }
                    let mut attempt = row.clone();
                    if local.matches(g, &flipped, &mut attempt, MAX_DEPTH)
                        && !next.contains(&attempt)
                    {
                        next.push(attempt);
                    }
                    if next.len() >= MAX_CANDIDATES {
                        break;
                    }
                }
                if next.len() >= MAX_CANDIDATES {
                    break;
                }
            }
        }
        // Some guards introduce abbreviations rather than selecting a
        // local name. Build one only from earlier, determined parameters.
        if next.is_empty() {
            // A guard under a binder may use a different abbreviation.
            // Postpone it only when its parameters have already been
            // determined. The full proof is required by apply_with.
            let vars = felix_core::canonical_free_indices_with(
                &mut || budget.consume_work(1).then_some(()).ok_or(()),
                g,
            )
            .ok()?;
            for row in &rows {
                if vars.iter().all(|i| *i < n && row[n - 1 - i].is_some()) {
                    next.push(row.clone());
                }
            }
        }
        if next.is_empty() {
            next.extend(rows.iter().filter_map(|row| witness::defined(g, row)));
        }
        if next.is_empty() {
            return None;
        }
        rows = next;
    }
    Some(rows)
}

pub(super) fn apply<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    index: usize,
    guards: &[&Term<G>],
    n: usize,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let ctx = problem.ctx;
    let mut local = Local::new(ctx, budget)?;
    let out = conclusion(problem.premises[index].fact.term()).2;
    let seeded = if projects(out, problem.goal.term()) {
        join_inputs(ctx, guards, n, budget)
    } else {
        seed(out, problem.goal.term(), n, budget)
    };
    let options = seeded
        .and_then(|s| candidates(&local, guards, s, budget))
        .or_else(|| candidates(&local, guards, vec![None; n], budget))?;
    for values in options {
        let Some(args) = values.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        if !budget.consume_work(n + guards.len()) {
            return None;
        }
        let mut trial = rec.clone();
        let rule = trial.use_premise_in(ctx, index).ok()?;
        let Some(pf) = backchain::apply_with(
            ctx,
            rule,
            n + guards.len(),
            args.into_iter(),
            &mut trial,
            |g, r| {
                local
                    .guard(g, budget, r, 6)
                    .or_else(|| {
                        if let Eq(Set, x, y) = g {
                            local.link(x, y, budget, r)
                        } else {
                            None
                        }
                    })
                    .or_else(|| along_alias(&mut local, g, budget, r))
                    .or_else(|| {
                        if matches!(g, Forall(..)) {
                            align::use_universal(ctx, g, budget, r)
                        } else {
                            None
                        }
                    })
            },
        ) else {
            local.discard_cache();
            continue;
        };
        let goal = problem.goal.term();
        if pf.statement().term() == goal {
            *rec = trial;
            return Some(pf);
        }
        if matches!(pf.statement().term(), And(..)) {
            let parts = backchain::quantified::conjuncts(pf.statement().term())?;
            for part in parts.into_iter().filter(|t| matches!(t, Exists(Set, ..))) {
                if !budget.consume_work(1) {
                    return None;
                }
                let mut branch = trial.clone();
                let Some(fact) = backchain::project(ctx, pf.clone(), part, &mut branch) else {
                    continue;
                };
                if let Some(proof) = align::open(ctx, goal, fact, 0, budget, &mut branch) {
                    *rec = branch;
                    return Some(proof);
                }
            }
        } else {
            let result = if matches!(pf.statement().term(), Forall(..)) {
                specialize(ctx, goal, pf, budget, &mut trial)
            } else {
                align::open(ctx, goal, pf, 0, budget, &mut trial)
            };
            if let Some(proof) = result {
                *rec = trial;
                return Some(proof);
            }
        }
        local.discard_cache();
    }
    None
}

/// Transport an established predicate through two equations that name
/// the same value. Do not add transitive pairs to the global fact index.
fn along_alias<G: Clone + Ord>(
    db: &mut Local<'_, G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    if let Eq(Set, name, target) = goal {
        let have = db.direct(name, rec)?;
        let Eq(Set, _, value) = have.statement().term() else {
            return None;
        };
        let change = bridge(db, value, target, budget, rec, MAX_DEPTH)?;
        return rec.prove_trans_in(db.ctx, have, change).ok();
    }
    let App(f, to) = goal else {
        return None;
    };
    let ctx = db.ctx;
    for (i, h) in ctx.hypotheses().iter().enumerate() {
        let App(g, from) = h.term() else {
            continue;
        };
        if f != g {
            continue;
        }
        if !budget.consume_work(1) {
            return None;
        }
        let Some(step) = db.bridge_alias(from, to, rec) else {
            continue;
        };
        let head = rec.prove_refl(&ctx.scoped_term(f).ok()?).ok()?;
        let eq = rec.prove_cong_app(head, step).ok()?;
        let have = rec.use_hypothesis_in(ctx, i).ok()?;
        return rec.prove_eq_mp(eq, have).ok();
    }
    None
}

/// Congruence through composite definitions. Each operand can use a
/// shared alias but the search never follows an arbitrary equality chain.
fn bridge<G: Clone + Ord>(
    db: &mut Local<'_, G>,
    from: &Term<G>,
    to: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !budget.consume_work(1) {
        return None;
    }
    if db.compatible(from, to, MAX_DEPTH) {
        return db.congruence(from, to, rec);
    }
    if let Some(pf) = db.bridge_alias(from, to, rec) {
        return Some(pf);
    }
    let (App(f, x), App(g, y)) = (from, to) else {
        return None;
    };
    let op = bridge(db, f, g, budget, rec, depth - 1)?;
    let arg = bridge(db, x, y, budget, rec, depth - 1)?;
    rec.prove_cong_app(op, arg).ok()
}
