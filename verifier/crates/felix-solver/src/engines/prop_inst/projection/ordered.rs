//! A binary relation may be known only for a different representation
//! of its operand. Explore root rewrites of an explicitly named operand,
//! never nested arbitrary subterms. Guarded equations are edges in both
//! directions only after their own premises are discharged.
use super::*;
use Term::{And, App, Bound, Eq};

const MAX_FORMS: usize = 16;
const MAX_HOPS: usize = 6;

fn relation<G>(t: &Term<G>) -> Option<(&Term<G>, &Term<G>, &Term<G>)> {
    if let App(f, y) = t {
        if let App(h, x) = f.as_ref() {
            return Some((h, x, y));
        }
    }
    None
}

pub(super) fn relevant<G: Clone + Ord>(problem: &SolverProblem<'_, G>) -> bool {
    let And(a, b) = problem.goal.term() else {
        return false;
    };
    let (Some((f, Bound(_), _)), Some((g, Bound(_), _))) = (relation(a), relation(b)) else {
        return false;
    };
    if f != g || problem.premises.len() > MAX_RULES {
        return false;
    }
    let mut rule = false;
    let mut rewrite = false;
    for p in problem.premises {
        let (n, s, out) = conclusion(p.fact.term());
        if n == 0 || n > MAX_DEPTH || s > 2 * MAX_DEPTH {
            continue;
        }
        if matches!(out,Eq(CoreType::Set,x,y) if matches!((x.as_ref(),y.as_ref()),(App(..),App(..))))
        {
            rewrite = true;
        }
        if matches!(relation(out),Some((h,App(..),_)) if h==f) {
            rule = true;
        }
    }
    rule && rewrite
}

pub(super) fn derive<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let And(a, b) = p.goal.term() else {
        return None;
    };
    let mut local = Local::new(p.ctx, budget)?;
    let left = single(&mut local, a, budget, rec)?;
    let right = single(&mut local, b, budget, rec)?;
    rec.prove_and_intro(left, right).ok()
}

struct Edge<G> {
    index: usize,
    steps: usize,
    reverse: bool,
    args: Vec<Term<G>>,
}

struct Form<G> {
    term: Term<G>,
    via: Option<(usize, Edge<G>)>,
    depth: usize,
}

fn enqueue<G: Clone + Ord>(
    forms: &mut Vec<Form<G>>,
    id: usize,
    i: usize,
    (n, steps, out): (usize, usize, &Term<G>),
    budget: &mut BudgetTracker,
) -> Option<()> {
    let Eq(CoreType::Set, a, b) = out else {
        return Some(());
    };
    let depth = forms[id].depth;
    if depth >= MAX_HOPS {
        return Some(());
    }
    let term = forms[id].term.clone();
    for (from, to, reverse) in [(a, b, false), (b, a, true)] {
        if forms.len() >= MAX_FORMS
            || !matches!(from.as_ref(), App(..))
            || from.application_spine().0 != term.application_spine().0
        {
            continue;
        }
        if !budget.consume_work(1) {
            return None;
        }
        let mut slots = vec![None; n];
        if !match_pattern(from, &term, n, 0, &mut slots) {
            continue;
        }
        let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        let other = instantiate_many(to, &args);
        if prop_term_size_bounded(&other, 1024) > 1024 || forms.iter().any(|f| f.term == other) {
            continue;
        }
        let edge = Edge {
            index: i,
            steps,
            reverse,
            args,
        };
        forms.push(Form {
            term: other,
            via: Some((id, edge)),
            depth: depth + 1,
        });
    }
    Some(())
}

fn single<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    target: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let (h, x, y) = relation(target)?;
    let start = local.direct(x, rec)?;
    let Eq(_, _, initial) = start.statement().term() else {
        return None;
    };
    let mut forms = vec![Form {
        term: initial.as_ref().clone(),
        via: None,
        depth: 0,
    }];
    let mut id = 0;
    while id < forms.len() {
        if !budget.consume_work(1) {
            return None;
        }
        let term = forms[id].term.clone();
        let goal = Term::app(Term::app(h.clone(), term.clone()), y.clone());
        for (i, p) in rec.premises().iter().take(MAX_RULES).enumerate() {
            let (n, steps, out) = conclusion(p.fact.term());
            if n == 0 || n > MAX_DEPTH || steps > 2 * MAX_DEPTH {
                continue;
            }
            if matches!(out, Eq(CoreType::Set, ..)) {
                enqueue(&mut forms, id, i, (n, steps, out), budget)?;
                continue;
            }
            if !matches!(relation(out),Some((op,_,_)) if op==h) {
                continue;
            }
            if !budget.consume_work(1) {
                return None;
            }
            let mut slots = vec![None; n];
            if !local.matches(out, &goal, &mut slots, MAX_DEPTH) {
                continue;
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            if !budget.consume_work(steps) {
                return None;
            }
            let mut trial = rec.clone();
            let run = || {
                let rule = trial.use_premise_in(local.ctx, i).ok()?;
                let pf = backchain::apply_with(
                    local.ctx,
                    rule,
                    steps,
                    args.into_iter(),
                    &mut trial,
                    |g, r| local.known(g, r),
                )?;
                let align = local.congruence(pf.statement().term(), &goal, &mut trial)?;
                let known = trial.prove_eq_mp(align, pf).ok()?;
                let path = follow(local, start.clone(), &forms, id, budget, &mut trial)?;
                let back = trial.prove_symm_in(local.ctx, path).ok()?;
                let fun = trial.prove_refl(&local.ctx.scoped_term(h).ok()?).ok()?;
                let fixed = trial.prove_refl(&local.ctx.scoped_term(y).ok()?).ok()?;
                let left = trial.prove_cong_app(fun, back).ok()?;
                let eq = trial.prove_cong_app(left, fixed).ok()?;
                trial.prove_eq_mp(eq, known).ok()
            };
            if let Some(pf) = run() {
                *rec = trial;
                return Some(pf);
            }
            local.discard_cache();
        }
        id += 1;
    }
    None
}

fn follow<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    mut proof: BuiltProof<G>,
    forms: &[Form<G>],
    mut id: usize,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let mut path = Vec::new();
    while let Some((previous, edge)) = &forms[id].via {
        path.push(edge);
        id = *previous;
    }
    for edge in path.into_iter().rev() {
        if !budget.consume_work(edge.steps) {
            return None;
        }
        let rule = rec.use_premise_in(local.ctx, edge.index).ok()?;
        let mut next = backchain::apply_with(
            local.ctx,
            rule,
            edge.steps,
            edge.args.iter().cloned(),
            rec,
            |g, r| local.known(g, r),
        )?;
        if edge.reverse {
            next = rec.prove_symm_in(local.ctx, next).ok()?;
        }
        proof = rec.prove_trans_in(local.ctx, proof, next).ok()?;
    }
    Some(proof)
}
