//! Focused proof of guarded local-to-global rules. A local cover
//! ∀x. A x → ∃y. B x y often supplies a *different* witness than the
//! one required by a rule ∀x. A x → ∃z. C x z. Open the cover at x,
//! specialize the guards of y and try their outputs as witnesses for z.
//! Equations only guide matching. Congruence proves every transport.
use super::*;
use crate::engines::congruence::solve_with_lazy_extras;
use CanonicalTerm as T;
mod evaluation;
mod pointwise;

const MAX_RULE_STEPS: usize = 12;
const MAX_FACTS: usize = 64;
const MAX_ALTERNATIVES: usize = 8;

fn cover<G>(t: &T<G>) -> bool {
    matches!(t, T::Forall(_, body) if matches!(body.as_ref(),
        T::Imp(_, e) if matches!(e.as_ref(), T::Exists(..))))
}

fn leaves<G: Clone + Ord>(
    proof: BuiltProof<G>,
    out: &mut Vec<BuiltProof<G>>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<()> {
    let mut stack = vec![proof];
    while let Some(pf) = stack.pop() {
        if out.len() + stack.len() >= MAX_FACTS {
            return None;
        }
        if matches!(pf.statement().term(), T::And(..)) {
            stack.push(rec.prove_and_right(pf.clone()).ok()?);
            stack.push(rec.prove_and_left(pf).ok()?);
        } else {
            out.push(pf);
        }
    }
    Some(())
}

fn ground<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &T<G>,
    facts: &[BuiltProof<G>],
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    if !budget.consume_work(1) {
        return None;
    }
    if let Some(pf) = facts.iter().find(|p| p.statement().term() == goal) {
        return Some(pf.clone());
    }
    if let Some(i) = ctx.hypotheses().iter().position(|p| p.term() == goal) {
        return rec.use_hypothesis_in(ctx, i).ok();
    }
    let goal = ctx.scoped_term(goal).ok()?;
    let terms: Vec<_> = facts.iter().map(|p| p.statement().term().clone()).collect();
    let mut materialize = |i: usize, _: &ProofContext<G>, _: &mut ProofReconstructor<'_, G>| {
        facts.get(i).cloned().ok_or(ReconstructError::CoreCheck)
    };
    match solve_with_lazy_extras(ctx, &goal, &[], &terms, &mut materialize, budget, rec) {
        EngineResult::Proved { proof, .. } => Some(proof),
        _ => None,
    }
}

/// Project matching leaves in the original context. Conjunction paths
/// are proof instructions, so a syntactic match alone cannot close a goal.
/// An absent projection may still hold modulo the local equalities.
pub(super) fn justify<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &T<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    fuel: usize,
) -> Option<BuiltProof<G>> {
    budget.consume_work(1).then_some(())?;
    let fuel = fuel.checked_sub(1)?;
    if let T::And(l, r) = goal {
        let l = justify(ctx, l, budget, rec, fuel)?;
        let r = justify(ctx, r, budget, rec, fuel)?;
        return rec.prove_and_intro(l, r).ok();
    }
    let mut credit = 0;
    let mut stack = Vec::new();
    for (index, h) in ctx.hypotheses().iter().enumerate() {
        stack.push((h.term(), Vec::new()));
        while let Some((term, mut path)) = stack.pop() {
            budget.prepay(1, &mut credit).then_some(())?;
            if term == goal {
                let projection = Rule {
                    source: ExtSource::Hyp(index),
                    args: Vec::new(),
                    path,
                };
                return projection.instantiate(ctx, rec);
            }
            if let T::And(l, r) = term {
                if path.len() < MAX_FACTS {
                    let mut right = path.clone();
                    right.push(true);
                    stack.push((r, right));
                    path.push(false);
                    stack.push((l, path));
                }
            }
        }
    }
    ground(ctx, goal, &[], budget, rec)
}

/// Collect only range-restricted rules. For conjunctions of definitions,
/// remember the projections needed after specialization.
struct Rule<G> {
    source: ExtSource,
    args: Vec<T<G>>,
    path: Vec<bool>,
}

fn rules<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &T<G>,
    premises: &[crate::SolverPremise<'_, G>],
    defs_only: bool,
    budget: &mut BudgetTracker,
) -> Option<Vec<Rule<G>>> {
    let mut out = Vec::new();
    let sources = ctx
        .hypotheses()
        .iter()
        .enumerate()
        .map(|(i, h)| (ExtSource::Hyp(i), h.term()))
        .chain(
            premises
                .iter()
                .enumerate()
                .map(|(i, p)| (ExtSource::Premise(i), p.fact.term())),
        );
    let mut credit = 0;
    for (source, mut t) in sources {
        budget.prepay(1, &mut credit).then_some(())?;
        let mut arity = 0;
        while let T::Forall(CoreType::Set, b) = t {
            arity += 1;
            t = b;
            if arity > MAX_RULE_STEPS {
                break;
            }
        }
        if arity == 0 || arity > MAX_RULE_STEPS {
            continue;
        }
        let mut stack = vec![(t, Vec::new())];
        let mut seen = 0;
        while let Some((tail, path)) = stack.pop() {
            seen += 1;
            if seen > MAX_FACTS {
                break;
            }
            budget.prepay(1, &mut credit).then_some(())?;
            let pattern = match tail {
                T::And(a, b) => {
                    let mut left = path.clone();
                    left.push(false);
                    let mut right = path;
                    right.push(true);
                    stack.push((b.as_ref(), right));
                    stack.push((a.as_ref(), left));
                    continue;
                }
                T::Eq(CoreType::Prop, l, _) => l.as_ref(),
                T::Imp(..) if !defs_only && path.is_empty() => {
                    let mut result = tail;
                    for _ in 0..MAX_RULE_STEPS {
                        if let T::Imp(_, b) = result {
                            result = b;
                        } else {
                            break;
                        }
                    }
                    result
                }
                _ => continue,
            };
            if !matches!(pattern, T::App(..)) {
                continue;
            }
            let mut slots = vec![None; arity];
            if match_pred_def_pattern(pattern, goal, arity, &mut slots) {
                if let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() {
                    out.push(Rule { source, args, path });
                    if out.len() >= MAX_ALTERNATIVES {
                        return Some(out);
                    }
                }
            }
        }
    }
    Some(out)
}

impl<G: Clone + Ord> Rule<G> {
    fn instantiate(
        &self,
        ctx: &ProofContext<G>,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let mut pf = match self.source {
            ExtSource::Hyp(i) => rec.use_hypothesis_in(ctx, i),
            ExtSource::Premise(i) => rec.use_premise_in(ctx, i),
        }
        .ok()?;
        for arg in &self.args {
            let x = ctx.scoped_term(arg).ok()?;
            if x.core_type() != &CoreType::Set {
                return None;
            }
            pf = rec.prove_forall_elim(pf, x).ok()?;
        }
        for right in &self.path {
            pf = if *right {
                rec.prove_and_right(pf)
            } else {
                rec.prove_and_left(pf)
            }
            .ok()?;
        }
        Some(pf)
    }
}

// Use case equalities to pick a definition; transport with CC, never by
// accepting a test for syntactic equality in place of an actual proof.
fn normalized<G: Clone + Ord>(ctx: &ProofContext<G>, atom: &T<G>) -> Option<T<G>> {
    crate::dag::scoped_replace(atom, 0, |node, d| {
        if let T::Bound(i) = node {
            if let Some(index) = i.checked_sub(d) {
                for h in ctx.hypotheses() {
                    if let T::Eq(CoreType::Set, l, r) = h.term() {
                        if let (T::Bound(a), T::Bound(b)) = (l.as_ref(), r.as_ref()) {
                            if *a == index {
                                return Ok(Some(T::Bound(b.checked_add(d).ok_or(())?)));
                            }
                        }
                    }
                }
            }
        }
        Ok(None)
    })
}

/// Apply local guarded facts at the fresh witness, then expose the
/// positive sides of definitions. No arbitrary Cartesian groundings.
fn specialize<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<Vec<BuiltProof<G>>> {
    let mut facts = Vec::new();
    leaves(rec.use_hypothesis_in(ctx, 0).ok()?, &mut facts, rec)?;
    let base = facts.len();
    let witness = ctx.scoped_term(&T::Bound(0)).ok()?;
    for (ix, h) in ctx.hypotheses().iter().enumerate() {
        budget.consume_work(1).then_some(())?;
        let T::Forall(ty, b) = h.term() else { continue };
        if ty != witness.core_type() {
            continue;
        }
        let T::Imp(guard, rhs) = b.as_ref() else {
            continue;
        };
        if !matches!(rhs.as_ref(), T::And(..) | T::App(..)) {
            continue;
        }
        let guard = felix_core::instantiate_canonical(&T::Bound(0), guard);
        let Some(pf) = facts[..base]
            .iter()
            .find(|f| f.statement().term() == &guard)
            .cloned()
        else {
            continue;
        };
        let rule = rec.use_hypothesis_in(ctx, ix).ok()?;
        let imp = rec.prove_forall_elim(rule, witness.clone()).ok()?;
        let out = rec.prove_imp_elim(imp, pf).ok()?;
        leaves(out, &mut facts, rec)?;
    }
    let mut begin = base;
    for _ in 0..3 {
        let end = facts.len();
        if begin == end {
            break;
        }
        for i in begin..end {
            let t = facts[i].statement().term();
            if !matches!(t, T::App(..)) {
                continue;
            }
            let atom = normalized(ctx, t)?;
            for rule in rules(ctx, &atom, rec.premises(), true, budget)? {
                let eq = rule.instantiate(ctx, rec)?;
                if !matches!(eq.statement().term(),T::Eq(CoreType::Prop,l,_) if l.as_ref()==&atom) {
                    return None;
                }
                let pf = ground(ctx, &atom, &facts, budget, rec)?;
                let result = rec.prove_eq_mp(eq, pf).ok()?;
                leaves(result, &mut facts, rec)?;
            }
        }
        begin = end;
    }
    Some(facts)
}

fn witness<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &T<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let T::Exists(ty, body) = goal else {
        return None;
    };
    let facts = specialize(ctx, budget, rec)?;
    let mut cands = Vec::new();
    let mut stack = vec![body.as_ref()];
    let mut credit = 0;
    'patterns: while let Some(pat) = stack.pop() {
        if !budget.consume_work(1) {
            return None;
        }
        match pat {
            T::And(a, b) => {
                stack.push(b);
                stack.push(a);
            }
            T::App(..) => {
                for pf in facts.iter().rev() {
                    budget.prepay(1, &mut credit).then_some(())?;
                    let mut slot = [None];
                    if match_pred_def_pattern(pat, pf.statement().term(), 1, &mut slot) {
                        if let Some(arg) = slot[0].take() {
                            if !cands.contains(&arg) {
                                cands.push(arg);
                                if cands.len() == MAX_ALTERNATIVES {
                                    break 'patterns;
                                }
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
    let scoped = ctx.extend_binder(ty.clone()).scoped_term(body).ok()?;
    for arg in cands {
        let sc = ctx.scoped_term(&arg).ok()?;
        if sc.core_type() != ty {
            continue;
        }
        let inst = felix_core::instantiate_canonical(&arg, body);
        let mark = rec.checkpoint();
        if let Some(pf) = prove(ctx, &inst, &facts, budget, rec, 1, MAX_RULE_STEPS) {
            return rec.prove_exists_intro_in(ctx, sc, scoped, pf).ok();
        }
        rec.rollback(mark);
    }
    None
}

fn transfer<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &T<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let T::Forall(ty, b) = goal else { return None };
    let T::Imp(guard, ex) = b.as_ref() else {
        return None;
    };
    if !matches!(ex.as_ref(), T::Exists(..)) {
        return None;
    }
    let ext = ctx.extend_binder(ty.clone());
    let g = ext.scoped_term(guard).ok()?;
    let ext = ext.extend_hypothesis(g.clone());
    let x = ext.scoped_term(&T::Bound(0)).ok()?;
    for (ix, h) in ext.hypotheses().iter().enumerate() {
        budget.consume_work(1).then_some(())?;
        if !cover(h.term()) {
            continue;
        }
        let T::Forall(t, b) = h.term() else {
            continue;
        };
        if t != ty {
            continue;
        }
        let T::Imp(a, _) = b.as_ref() else { continue };
        if &felix_core::instantiate_canonical(x.term(), a) != guard.as_ref() {
            continue;
        }
        let mark = rec.checkpoint();
        let rule = rec.use_hypothesis_in(&ext, ix).ok()?;
        let imp = rec.prove_forall_elim(rule, x.clone()).ok()?;
        let given = rec.use_hypothesis_in(&ext, 0).ok()?;
        let cover_pf = rec.prove_imp_elim(imp, given).ok()?;
        let T::Exists(wty, body) = cover_pf.statement().term() else {
            continue;
        };
        let inner = ext.extend_binder(wty.clone());
        let assumption = inner.scoped_term(body).ok()?;
        let inner = inner.extend_hypothesis(assumption.clone());
        let subgoal = felix_core::shift_canonical(1, 0, ex);
        if let Some(pf) = witness(&inner, &subgoal, budget, rec) {
            let imp = rec.prove_imp_intro(assumption, pf).ok()?;
            let elim = rec
                .prove_exists_elim_in(&ext, cover_pf, ext.scoped_term(ex).ok()?, imp)
                .ok()?;
            let body = rec.prove_imp_intro(g, elim).ok()?;
            return rec.prove_forall_intro_in(ctx, ty.clone(), body).ok();
        }
        rec.rollback(mark);
    }
    None
}

fn prove<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &T<G>,
    facts: &[BuiltProof<G>],
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
    fuel: usize,
) -> Option<BuiltProof<G>> {
    budget.consume_work(1).then_some(())?;
    let fuel = fuel.checked_sub(1)?;
    if let T::And(a, b) = goal {
        let l = prove(ctx, a, facts, budget, rec, depth, fuel)?;
        let r = prove(ctx, b, facts, budget, rec, depth, fuel)?;
        return rec.prove_and_intro(l, r).ok();
    }
    if !matches!(goal, T::App(..)) {
        return None;
    }
    // Try cheap exact facts first. A definition or a direct rule can
    // establish an atom without indexing the whole context for congruence.
    if depth == 0
        || facts.iter().any(|p| p.statement().term() == goal)
        || ctx.hypotheses().iter().any(|h| h.term() == goal)
    {
        return ground(ctx, goal, facts, budget, rec);
    }
    let norm = normalized(ctx, goal)?;
    for rule in rules(ctx, &norm, rec.premises(), false, budget)? {
        let mark = rec.checkpoint();
        let Some(pf) = rule.instantiate(ctx, rec) else {
            rec.rollback(mark);
            continue;
        };
        let result = (|| {
            let mut pf = pf;
            for _ in 0..MAX_RULE_STEPS {
                let stmt = pf.statement().term();
                match stmt {
                    T::Eq(CoreType::Prop, l, r) if l.as_ref() == &norm => {
                        let rhs = prove(ctx, r, facts, budget, rec, depth - 1, fuel)?;
                        let symm = rec.prove_symm_in(ctx, pf).ok()?;
                        pf = rec.prove_eq_mp(symm, rhs).ok()?;
                        break;
                    }
                    T::Imp(g, _) => {
                        let guard = if cover(g) && facts.is_empty() {
                            transfer(ctx, g, budget, rec)?
                        } else {
                            prove(ctx, g, facts, budget, rec, 0, fuel)?
                        };
                        pf = rec.prove_imp_elim(pf, guard).ok()?;
                    }
                    _ => break,
                }
            }
            if pf.statement().term() != &norm {
                return None;
            }
            if &norm == goal {
                Some(pf)
            } else {
                ground(ctx, goal, &[pf], budget, rec)
            }
        })();
        if result.is_some() {
            return result;
        }
        rec.rollback(mark);
    }
    ground(ctx, goal, facts, budget, rec)
}

/// Match only quantified guarded-existence premises, allowing an initial
/// universal prefix and ordinary guards to precede the quantified guard.
fn needs_cover<G>(mut t: &T<G>) -> bool {
    for _ in 0..2 * MAX_RULE_STEPS {
        match t {
            T::Forall(_, body) => t = body,
            T::Imp(g, body) => {
                if cover(g) {
                    return true;
                }
                t = body;
            }
            _ => return false,
        }
    }
    false
}

/// Let a choice of equalities specialize the matching environment before
/// trying to transport a witness. Other disjunctions can remain unopened.
fn pending_equality<G: Clone + Ord>(ctx: &ProofContext<G>) -> bool {
    ctx.hypotheses().iter().any(|h| {
        let T::Or(a, b) = h.term() else { return false };
        matches!(a.as_ref(), T::Eq(CoreType::Set, ..))
            && matches!(b.as_ref(), T::Eq(CoreType::Set, ..))
            && !ctx
                .hypotheses()
                .iter()
                .any(|p| p.term() == a.as_ref() || p.term() == b.as_ref())
    })
}

/// A speculative search borrows at most half the current branch. The normal
/// split and leaf engines retain the rest if no witness can be justified.
pub(super) fn attempt<G: Clone + Ord>(
    branch: &Branch<'_, '_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<EngineResult<G>> {
    let ctx = &branch.work_ctx;
    let goal = branch.work_goal.term();
    if branch.depth == 0
        || budget.profile == crate::engines::SearchProfile::Ground
        || !matches!(goal, T::App(..))
        || ctx.hypotheses().len() > 128
        || rec.premises().len() > 64
        || !ctx.hypotheses().iter().any(|h| cover(h.term()))
        || !rec.premises().iter().any(|p| needs_cover(p.fact.term()))
        || pending_equality(ctx)
    {
        return None;
    }
    let mark = rec.checkpoint();
    let cap = (budget.remaining_work() / 2).min(16384);
    let mut slice = budget.with_work_cap(cap);
    let result = prove(ctx, goal, &[], &mut slice, rec, 4, MAX_RULE_STEPS);
    budget.settle(cap, &slice);
    if let Some(reason) = budget.rejection().or_else(|| rec.rejection()) {
        rec.rollback(mark);
        return Some(EngineResult::Incomplete {
            reason,
            work_used: 0,
            clauses_generated: 0,
        });
    }
    if result.is_none() {
        rec.rollback(mark);
    }
    result.map(|proof| EngineResult::Proved {
        proof,
        work_used: 0,
        clauses_generated: 0,
    })
}

/// The higher-order engine supplies the checkpoint and budget for a
/// single equation. Conjunctions enter through attempt_root below.
pub(in crate::engines) fn try_evaluate<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    if problem.ctx.hypotheses().len() > 128
        || budget.profile == crate::engines::SearchProfile::Ground
    {
        return None;
    }
    evaluation::plan(problem)?.prove(problem, budget, rec)
}

/// These searches are optional. A failed probe restores all proof state,
/// accounts for visited work, and reserves at least half the branch.
pub(super) fn attempt_root<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<EngineResult<G>> {
    if problem.ctx.hypotheses().len() > 128
        || problem.ctx.hypotheses().is_empty()
        || budget.profile == crate::engines::SearchProfile::Ground
    {
        return None;
    }
    let tuple =
        matches!(problem.goal.term(), T::Exists(_, body) if matches!(body.as_ref(), T::Exists(..)));
    let pointwise = pointwise::candidate(problem);
    let equations = evaluation::plan(problem);
    if !tuple && !pointwise && equations.is_none() {
        return None;
    }
    let cap = (budget.remaining_work() / 2).min(8192);
    let mut child = budget.with_work_cap(cap);
    let mark = rec.checkpoint();
    let result = if tuple {
        existential::project_tuple(problem, &mut child, rec)
    } else if pointwise {
        pointwise::prove_ext(problem, &mut child, rec)
    } else {
        equations?.prove(problem, &mut child, rec)
    };
    let work_used = budget.settle(cap, &child);
    if let Some(reason) = budget.rejection().or_else(|| rec.rejection()) {
        rec.rollback(mark);
        return Some(EngineResult::Incomplete {
            reason,
            work_used,
            clauses_generated: 0,
        });
    }
    if result.is_none() {
        rec.rollback(mark);
    }
    result.map(|proof| EngineResult::Proved {
        proof,
        work_used,
        clauses_generated: 0,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{PremiseSource, SolverBudget, SolverPremise, SolverTaskMode};
    use felix_core::{checked_foundation, GlobalTyping};
    use felix_kernel::replay_derivation;

    // ∀x. A x → ∃y. B y
    // ∀y. B y → C (f y) ∧ D (f y)
    // ∀a. (∀x. A x → ∃z. C z ∧ D z) → P a
    // Changing the second conclusion to D y leaves incompatible witnesses.
    fn check(shared_witness: bool, max_work: usize) -> bool {
        let typing = GlobalTyping::from_lookup(|id: &u32| match *id {
            0 => Some(CoreType::Set),
            1 => Some(CoreType::arrow(CoreType::Set, CoreType::Set)),
            2..=6 => Some(CoreType::arrow(CoreType::Set, CoreType::Prop)),
            _ => None,
        });
        let mut ctx = ProofContext::root(checked_foundation().unwrap(), typing);
        let app = |id, x| T::app(T::Global(id), x);
        let at = |id| app(id, T::Bound(0));
        let guarded =
            |body| T::forall(CoreType::Set, T::imp(at(2), T::exists(CoreType::Set, body)));
        let d_arg = if shared_witness { at(1) } else { T::Bound(0) };
        for h in [
            guarded(at(3)),
            T::forall(
                CoreType::Set,
                T::imp(at(3), T::and(app(4, at(1)), app(5, d_arg))),
            ),
        ] {
            ctx = ctx.extend_hypothesis(ctx.scoped_term(&h).unwrap());
        }
        let rule = T::forall(CoreType::Set, T::imp(guarded(T::and(at(4), at(5))), at(6)));
        assert!(needs_cover(&rule));
        let closed = ctx.scoped_term(&rule).unwrap().close().unwrap();
        let premises = [SolverPremise {
            name: "transfer",
            fact: &closed,
            source: PremiseSource::Imported,
        }];
        let goal = ctx.scoped_term(&app(6, T::Global(0))).unwrap();
        let problem = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &premises,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let mut build = BudgetTracker::new_tier2(SolverBudget::default());
        let (branch, wrappers) = strip(
            &ctx,
            &goal,
            &problem,
            1,
            0,
            MAX_GOAL_UNFOLDS,
            &BTreeSet::new(),
            &BTreeSet::new(),
            &mut build,
        );
        assert!(wrappers.is_empty());
        let mut rec = ProofReconstructor::new(&ctx, &premises, 0, 4096);
        let mut budget = BudgetTracker::new_tier2(SolverBudget {
            max_work,
            ..Default::default()
        });
        let result = attempt(&branch, &mut budget, &mut rec);
        assert!(budget.remaining_work() >= max_work - max_work / 2);
        assert!(budget.remaining_work() < max_work);
        let used = rec.into_used_premises();
        match result {
            Some(EngineResult::Proved { proof, .. }) => {
                assert_eq!(used, vec![0]);
                let replayed = replay_derivation(
                    ctx.foundation(),
                    ctx.global_typing(),
                    &[closed],
                    ctx.types(),
                    ctx.hypotheses(),
                    proof.derivation(),
                )
                .unwrap();
                assert_eq!(replayed.term(), goal.term());
                true
            }
            None => {
                assert!(used.is_empty(), "failed search left a dependency behind");
                false
            }
            Some(EngineResult::Incomplete { reason, .. }) => panic!("rejected: {reason:?}"),
        }
    }

    #[test]
    fn transforms_witness_and_replays() {
        assert!(check(true, 8192));
    }

    #[test]
    fn does_not_merge_different_witnesses() {
        assert!(!check(false, 8192));
    }

    #[test]
    fn reserves_work_for_fallback_on_exhaustion() {
        assert!(!check(true, 6));
    }
}
