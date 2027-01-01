//! Bounded meet-in-the-middle rewriting for ground equational goals.
mod guards;
mod rebuild;
mod rules;
mod terms;

use super::{
    facts::{materialize_fact, ExtractedFact},
    *,
};
use guards::GuardProver;
use rules::Rules;
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap};
use std::sync::Arc;
use terms::{instantiate, matches, pattern, replace_at_app_path, rw_term_size};

const MAX_RW_BINDERS: usize = 6;
const MAX_RW_GUARDS: usize = 6;
const MAX_RW_GUARD_CACHE: usize = 128;
const MAX_RW_TERM_SIZE: usize = 160;
const MAX_RW_STATES_PER_SIDE: usize = 192;
const MAX_RW_WORK: usize = 192;
const MAX_RW_REDEXES_PER_TERM: usize = 8;

#[derive(Clone, Copy)]
enum RwPeelStep {
    Forall(usize),
    Imp(usize),
}

struct DirectedRwRule<G> {
    fact_idx: usize,
    num_binders: usize,
    peel_steps: Vec<RwPeelStep>,
    guards: Vec<CanonicalTerm<G>>,
    flipped: bool,
    pat: CanonicalTerm<G>,
    repl: CanonicalTerm<G>,
    /// Lower priority = tried first:
    /// 0 = head-eliminating (a `Global` in `pat` vanishes in `repl`, e.g. combinators/projections)
    /// 1 = strictly shrinking (`size(repl) < size(pat)`)
    /// 2 = size-preserving
    /// 3 = expanding (`size(repl) > size(pat)`)
    priority: usize,
    repl_size: usize,
}

struct HornGuardRule<G> {
    fact_idx: usize,
    num_binders: usize,
    peel_steps: Vec<RwPeelStep>,
    guards: Vec<CanonicalTerm<G>>,
    head: CanonicalTerm<G>,
    /// True when `vars(guards) ⊆ vars(head)` and `head` is a compound application (safe for backward matching).
    backward_ok: bool,
    /// True when `1 <= guards.len() <= 2` and `vars(head) ⊆ vars(guards)` (safe for bounded forward closure).
    forward_ok: bool,
}

type GuardProof<G> = Arc<Guard<G>>;
enum Guard<G> {
    Fact(usize),
    Refl(CanonicalTerm<G>),
    AndIntro(GuardProof<G>, GuardProof<G>),
    Rule {
        rule_idx: usize,
        subst: Vec<CanonicalTerm<G>>,
        subproofs: Vec<GuardProof<G>>,
    },
}

#[derive(Clone)]
struct RwEdge<G> {
    from: CanonicalTerm<G>,
    rule_idx: usize,
    subst: Vec<CanonicalTerm<G>>,
    guard_proofs: Vec<GuardProof<G>>,
    path: Vec<bool>,
}

enum RwOuterWrap<G> {
    Forall {
        outer_ctx: ProofContext<G>,
        ty: CoreType,
    },
    Imp {
        premise: ScopedCheckedCore<G>,
    },
}

pub(super) fn try_ground_rewrite_goal<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    work: &mut Work<'_>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Search<BuiltProof<G>> {
    let mut cur = problem.goal.term();
    let mut outer = Vec::new();
    for _ in 0..10 {
        match cur {
            CanonicalTerm::Forall(CoreType::Set, body) | CanonicalTerm::Imp(_, body) => {
                outer.push(cur);
                cur = body;
            }
            _ => break,
        }
    }
    let CanonicalTerm::Eq(CoreType::Set, lhs, rhs) = cur else {
        return Err(IncompleteReason::Saturated);
    };
    if rw_term_size(lhs) > MAX_RW_TERM_SIZE || rw_term_size(rhs) > MAX_RW_TERM_SIZE || lhs == rhs {
        return Err(IncompleteReason::Saturated);
    }

    // Avoid cloning contexts or shifting hypotheses until the goal qualifies.
    work.visit(problem.ctx.hypotheses().len())?;
    let mut ctx = problem.ctx.clone();
    let mut wraps = Vec::new();
    for layer in outer {
        work.visit(ctx.hypotheses().len() + 1)?;
        match layer {
            CanonicalTerm::Forall(ty, _) => {
                for hyp in ctx.hypotheses() {
                    crate::dag::scoped(hyp.term(), 0, |_, _| work.visit(1).ok())
                        .ok_or(IncompleteReason::BudgetExhausted)?;
                }
                let next = ctx.extend_binder(ty.clone());
                wraps.push(RwOuterWrap::Forall {
                    outer_ctx: ctx,
                    ty: ty.clone(),
                });
                ctx = next;
            }
            CanonicalTerm::Imp(term, _) => {
                let premise = ctx
                    .scoped_term(term)
                    .map_err(|_| IncompleteReason::ReconstructionLimit)?;
                ctx = ctx.extend_hypothesis(premise.clone());
                wraps.push(RwOuterWrap::Imp { premise });
            }
            _ => unreachable!("only implications and set quantifiers were peeled"),
        }
    }
    let mut facts = Vec::new();
    for f in facts::facts(&ctx, None, &[], problem.premises) {
        work.visit(1)?;
        facts.push(f);
    }
    let (rules, mut guards) = rules::compile(&facts, work)?;
    let path = search(lhs, rhs, &rules, &mut guards, work)?;
    let mut proof = rebuild::rebuild(&ctx, &facts, &rules.all, &guards.rules, path, rec)
        .map_err(|e| e.reason())?;
    for wrap in wraps.into_iter().rev() {
        proof = match wrap {
            RwOuterWrap::Forall { outer_ctx, ty } => {
                rec.prove_forall_intro_in(&outer_ctx, ty, proof)
            }
            RwOuterWrap::Imp { premise } => rec.prove_imp_intro(premise, proof),
        }
        .map_err(|e| e.reason())?;
    }
    Ok(proof)
}

type RwRedex<G> = (
    usize,
    Vec<CanonicalTerm<G>>,
    Vec<GuardProof<G>>,
    Vec<bool>,
    CanonicalTerm<G>,
);

fn collect_rw_redexes<G: Clone + Ord>(
    root: &CanonicalTerm<G>,
    rules: &Rules<G>,
    guards: &mut GuardProver<G>,
    out: &mut Vec<RwRedex<G>>,
    work: &mut Work<'_>,
) -> Search<()> {
    let mut todo = vec![(root, Vec::new())];
    while let Some((cur, path)) = todo.pop() {
        work.visit(1)?;
        'rule: for &index in rules.eligible(cur) {
            let rule = &rules.all[index];
            let mut subst = vec![None; rule.num_binders];
            if !matches(&rule.pat, cur, rule.num_binders, &mut subst, work)? {
                continue;
            }
            let Some(bound) = subst.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            let repl = instantiate(&rule.repl, rule.num_binders, &bound, work)?;
            let next = replace_at_app_path(root, &path, repl);
            if rw_term_size(&next) > MAX_RW_TERM_SIZE || next == *root {
                continue;
            }
            let mut proofs = Vec::with_capacity(rule.guards.len());
            for g in &rule.guards {
                let guard = instantiate(g, rule.num_binders, &bound, work)?;
                let Some(pf) = guards.prove(&guard, 4, work)? else {
                    continue 'rule;
                };
                proofs.push(pf);
            }
            out.push((index, bound, proofs, path.clone(), next));
            if out.len() >= MAX_RW_REDEXES_PER_TERM {
                return Ok(());
            }
        }
        if let CanonicalTerm::App(f, a) = cur {
            let mut right = path.clone();
            right.push(true);
            let mut left = path;
            left.push(false);
            todo.extend([(a.as_ref(), right), (f.as_ref(), left)]);
        }
    }
    Ok(())
}

type Path<G> = Vec<(RwEdge<G>, CanonicalTerm<G>, bool)>;

fn search<G: Clone + Ord>(
    lhs: &CanonicalTerm<G>,
    rhs: &CanonicalTerm<G>,
    rules: &Rules<G>,
    guards: &mut GuardProver<G>,
    work: &mut Work<'_>,
) -> Search<Path<G>> {
    let mut lhs_vis: BTreeMap<CanonicalTerm<G>, (usize, Option<RwEdge<G>>)> = BTreeMap::new();
    let mut rhs_vis: BTreeMap<CanonicalTerm<G>, (usize, Option<RwEdge<G>>)> = BTreeMap::new();
    let mut lhs_q: BinaryHeap<Reverse<(usize, usize, CanonicalTerm<G>)>> = BinaryHeap::new();
    let mut rhs_q: BinaryHeap<Reverse<(usize, usize, CanonicalTerm<G>)>> = BinaryHeap::new();

    lhs_vis.insert(lhs.clone(), (0, None));
    rhs_vis.insert(rhs.clone(), (0, None));
    lhs_q.push(Reverse((rw_term_size(lhs), 0, lhs.clone())));
    rhs_q.push(Reverse((rw_term_size(rhs), 0, rhs.clone())));

    let mut next_seq = 1usize;
    let mut meet_term: Option<CanonicalTerm<G>> = None;
    let mut expand_lhs = true;
    let mut redexes = Vec::new();

    for _ in 0..MAX_RW_WORK {
        if lhs_q.is_empty() && rhs_q.is_empty() {
            break;
        }
        let side_is_lhs = if expand_lhs && !lhs_q.is_empty() {
            true
        } else if !expand_lhs && !rhs_q.is_empty() {
            false
        } else {
            !lhs_q.is_empty()
        };
        expand_lhs = !expand_lhs;

        let cur = if side_is_lhs {
            let Some(Reverse((_, _, t))) = lhs_q.pop() else {
                continue;
            };
            t
        } else {
            let Some(Reverse((_, _, t))) = rhs_q.pop() else {
                continue;
            };
            t
        };

        work.step()?;
        let cur_depth = if side_is_lhs {
            lhs_vis[&cur].0
        } else {
            rhs_vis[&cur].0
        };

        collect_rw_redexes(&cur, rules, guards, &mut redexes, work)?;
        for (r_idx, subst, guard_proofs, path, next_t) in redexes.drain(..) {
            let prio = rules.all[r_idx].priority;
            let (own_vis, opp_vis, own_q) = if side_is_lhs {
                (&mut lhs_vis, &rhs_vis, &mut lhs_q)
            } else {
                (&mut rhs_vis, &lhs_vis, &mut rhs_q)
            };
            if own_vis.contains_key(&next_t) {
                continue;
            }
            if own_vis.len() >= MAX_RW_STATES_PER_SIDE && !opp_vis.contains_key(&next_t) {
                continue;
            }
            own_vis.insert(
                next_t.clone(),
                (
                    cur_depth + 1,
                    Some(RwEdge {
                        from: cur.clone(),
                        rule_idx: r_idx,
                        subst,
                        guard_proofs,
                        path,
                    }),
                ),
            );
            if opp_vis.contains_key(&next_t) {
                meet_term = Some(next_t);
                break;
            }
            let cost = (cur_depth + 1) * 12 + rw_term_size(&next_t) + prio * 40;
            own_q.push(Reverse((cost, next_seq, next_t)));
            next_seq += 1;
        }
        if meet_term.is_some() {
            break;
        }
    }

    let meet = meet_term.ok_or(IncompleteReason::Saturated)?;
    let mut path = Vec::new();
    let mut walk = meet.clone();
    while let Some((_, Some(edge))) = lhs_vis.remove(&walk) {
        let prev = edge.from.clone();
        path.push((edge, walk, false));
        walk = prev;
    }
    path.reverse();
    let mut walk = meet;
    while let Some((_, Some(edge))) = rhs_vis.remove(&walk) {
        let prev = edge.from.clone();
        path.push((edge, walk, true));
        walk = prev;
    }
    Ok(path)
}
