//! Instantiate a predicate split law from an occurrence in the goal.
//! For P (case a f x) ↔ branches(P), abstract that occurrence as a
//! Leibniz predicate, then discharge all branches in their own scopes.
use super::*;
use crate::engines::patterns::substitution::build_leibniz_pred;
use felix_core::instantiate_canonical;
use CoreType::{Prop, Set};
use Term::{And, App, Bound, Eq, Forall, Imp, Lam};

fn split<G>(term: &Term<G>) -> Option<(usize, usize, &Term<G>, bool)> {
    if !matches!(term, Forall(..)) {
        return None;
    }
    let (types, out) = strip_foralls(term);
    let n = types.len();
    if !(2..=MAX_DEPTH).contains(&n) {
        return None;
    }
    let Eq(Prop, l, t) = out else {
        return None;
    };
    for (atom, branches, flip) in [(l, t, false), (t, l, true)] {
        let App(pred, subject) = atom.as_ref() else {
            continue;
        };
        let Bound(i) = pred.as_ref() else {
            continue;
        };
        if *i >= n || !matches!(branches.as_ref(), And(..)) || !matches!(subject.as_ref(), App(..))
        {
            continue;
        }
        let index = n - 1 - i;
        if types[index] == CoreType::arrow(Set, Prop) {
            return Some((n, index, subject, flip));
        }
    }
    None
}

fn head<G: std::cmp::Eq>(a: &Term<G>, b: &Term<G>) -> bool {
    a.application_spine().0 == b.application_spine().0
}

fn sites<'a, G>(a: &'a Term<G>, b: &'a Term<G>) -> Vec<&'a Term<G>> {
    let mut out = vec![a, b];
    for t in [a, b] {
        if let App(_, x) = t {
            out.push(x);
        }
    }
    out
}

fn possible<G: Clone + Ord>(p: &SolverProblem<'_, G>, subject: &Term<G>, x: &Term<G>) -> bool {
    matches!(x, App(..))
        && (head(subject, x)
            || p.premises.iter().any(|rule| {
                let (_, out) = strip_foralls(rule.fact.term());
                matches!(out,Eq(Set,a,b) if head(subject,b) && head(a,x))
            }))
}

pub(super) fn relevant<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> bool {
    let Eq(Set, l, t) = p.goal.term() else {
        return false;
    };
    if p.premises.len() > MAX_RULES || p.ctx.hypotheses().len() > 96 {
        return false;
    }
    p.premises.iter().any(|pr| {
        let Some((_, _, subject, _)) = split(pr.fact.term()) else {
            return false;
        };
        sites(l, t).into_iter().any(|x| possible(p, subject, x))
    })
}

pub(super) fn derive<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let goal = p.goal.term();
    let Eq(Set, l, t) = goal else {
        return None;
    };
    if prop_term_size_bounded(goal, 512) > 512 {
        return None;
    }
    for (i, pr) in p.premises.iter().enumerate() {
        let Some((n, index, pattern, flip)) = split(pr.fact.term()) else {
            continue;
        };
        if prop_term_size_bounded(pr.fact.term(), 512) > 512 {
            continue;
        }
        for candidate in sites(l, t) {
            if !possible(p, pattern, candidate) {
                continue;
            }
            let mark = r.checkpoint();
            let mut run = || {
                let ctx = p.ctx;
                b.consume_work(1).then_some(())?;
                let mut transport = vec![];
                let mut current = goal.clone();
                let mut subject = candidate.clone();
                let mut local = Local::projected(ctx, b)?;
                // Optionally expose the case, then simplify its final input once.
                // Replay both rewrites in reverse on the resulting proof.
                if !head(pattern, candidate) {
                    let step = local.apply(candidate, b, r, true)?;
                    let Eq(Set, _, value) = step.statement().term() else {
                        return None;
                    };
                    if !head(pattern, value) {
                        return None;
                    }
                    subject = value.as_ref().clone();
                    current = adjust(current, step, &mut transport)?;
                }
                if let App(f, x) = &subject {
                    if matches!(x.as_ref(), App(..)) {
                        if let Some(step) = local.apply(x, b, r, true) {
                            let Eq(Set, _, result) = step.statement().term() else {
                                return None;
                            };
                            if prop_term_size_bounded(result, 512) < prop_term_size_bounded(x, 512)
                            {
                                subject = App(f.clone(), result.clone());
                                current = adjust(current, step, &mut transport)?;
                            }
                        }
                    }
                }
                let mut slots = vec![None; n];
                if !match_pattern(pattern, &subject, n, 0, &mut slots) || slots[index].is_some() {
                    return None;
                }
                let body = build_leibniz_pred(&current, &subject)?;
                slots[index] = Some(Term::lam(Set, body));
                let args = slots.into_iter().collect::<Option<Vec<_>>>()?;
                b.consume_work(n).then_some(())?;
                let src = r.use_premise_in(ctx, i).ok()?;
                let iff = backchain::apply_with(ctx, src, n, args.into_iter(), r, |_, _| None)?;
                let Eq(Prop, x, y) = iff.statement().term() else {
                    return None;
                };
                let target = if flip { x } else { y };
                if prop_term_size_bounded(target, 1024) > 1024 {
                    return None;
                }

                let pf = branch(ctx, target, b, r, MAX_DEPTH)?;
                let rule = if flip {
                    iff
                } else {
                    r.prove_symm_in(ctx, iff).ok()?
                };
                let result = r.prove_eq_mp(rule, pf).ok()?;
                let mut proof = r
                    .prove_convert_in(ctx, result, &ctx.scoped_term(&current).ok()?)
                    .ok()?;
                for (before, pred, step) in transport.into_iter().rev() {
                    let eq = r.prove_symm_in(ctx, step).ok()?;
                    proof = r.prove_subst_eq_in(ctx, proof, eq, &pred, &before).ok()?;
                }
                Some(proof)
            };
            if let Some(pf) = run() {
                return Some(pf);
            }
            r.rollback(mark);
        }
    }
    None
}

type Step<G> = (Term<G>, Term<G>, BuiltProof<G>);
fn adjust<G: Clone + Ord>(
    goal: Term<G>,
    step: BuiltProof<G>,
    transport: &mut Vec<Step<G>>,
) -> Option<Term<G>> {
    let Eq(Set, x, y) = step.statement().term() else {
        return None;
    };
    let pred = build_leibniz_pred(&goal, x)?;
    let next = instantiate_canonical(y, &pred);
    if prop_term_size_bounded(&next, 512) > 512 {
        return None;
    }
    transport.push((goal, pred, step));
    Some(next)
}

/// Discharge a branch whose guard contradicts a fact via a proved equivalence.
fn impossible<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let assumption = ctx.hypotheses().first()?.term();
    let Eq(Set, ..) = assumption else {
        return None;
    };
    for (i, pr) in r.premises().iter().enumerate() {
        let (tys, out) = strip_foralls(pr.fact.term());
        let Eq(Prop, l, t) = out else {
            continue;
        };
        if tys.len() > MAX_DEPTH {
            continue;
        }
        for (neg, positive, rev) in [(l, t, true), (t, l, false)] {
            let Term::Not(atom) = neg.as_ref() else {
                continue;
            };
            b.consume_work(1).then_some(())?;
            let mut slots = vec![None; tys.len()];
            if !match_pattern(atom, assumption, tys.len(), 0, &mut slots) {
                continue;
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            let antecedent = instantiate_many(positive, &args);
            let Some(index) = r
                .premises()
                .iter()
                .position(|p| p.fact.term() == &antecedent)
            else {
                continue;
            };
            let src = r.use_premise_in(ctx, i).ok()?;
            let iff = backchain::apply_with(ctx, src, tys.len(), args.into_iter(), r, |_, _| None)?;
            let iff = if rev {
                r.prove_symm_in(ctx, iff).ok()?
            } else {
                iff
            };
            let fact = r.use_premise_in(ctx, index).ok()?;
            let no = r.prove_eq_mp(iff, fact).ok()?;
            let yes = r.use_hypothesis_in(ctx, 0).ok()?;
            let absurd = r.prove_not_elim_in(ctx, yes, no).ok()?;
            return r.prove_ex_falso(absurd, &ctx.scoped_term(goal).ok()?).ok();
        }
    }
    None
}

fn reduce<G: Clone + Ord>(t: &Term<G>, b: &mut BudgetTracker, depth: usize) -> Option<Term<G>> {
    if depth == 0 || !b.consume_work(1) {
        return None;
    }
    let App(f, x) = t else {
        return Some(t.clone());
    };
    let f = reduce(f, b, depth - 1)?;
    let x = reduce(x, b, depth - 1)?;
    if let Lam(_, body) = &f {
        let result = instantiate_canonical(&x, body);
        if prop_term_size_bounded(&result, 512) > 512 {
            return None;
        }
        return reduce(&result, b, depth - 1);
    }
    Some(Term::app(f, x))
}

fn beta<G: Clone>(mut t: Term<G>, b: &mut BudgetTracker) -> Option<Term<G>> {
    for _ in 0..MAX_DEPTH {
        let App(f, x) = &t else {
            return Some(t);
        };
        let Lam(_, body) = f.as_ref() else {
            return Some(t);
        };
        b.consume_work(1).then_some(())?;
        if prop_term_size_bounded(&t, 1024) > 1024 {
            return None;
        }
        t = instantiate_canonical(x, body);
    }
    None
}

fn branch<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !b.consume_work(1) {
        return None;
    }
    match goal {
        And(l, t) => {
            let x = branch(ctx, l, b, r, depth - 1)?;
            let y = branch(ctx, t, b, r, depth - 1)?;
            r.prove_and_intro(x, y).ok()
        }
        Forall(ty, body) => {
            let pf = branch(&ctx.extend_binder(ty.clone()), body, b, r, depth - 1)?;
            r.prove_forall_intro_in(ctx, ty.clone(), pf).ok()
        }
        Imp(g, out) => {
            let hyp = ctx.scoped_term(g).ok()?;
            let pf = branch(&ctx.extend_hypothesis(hyp.clone()), out, b, r, depth - 1)?;
            r.prove_imp_intro(hyp, pf).ok()
        }
        _ => {
            let Eq(Set, l, t) = &beta(goal.clone(), b)? else {
                return None;
            };
            if let Some(pf) = impossible(ctx, goal, b, r) {
                return Some(pf);
            }
            let l = reduce(l, b, MAX_DEPTH)?;
            let t = reduce(t, b, MAX_DEPTH)?;
            let mut local = Local::projected(ctx, b)?;

            let pf = local.equal(&l, &t, b, r, MAX_DEPTH)?;

            r.prove_convert_in(ctx, pf, &ctx.scoped_term(goal).ok()?)
                .ok()
        }
    }
}
#[cfg(test)]
mod tests {
    use super::super::super::test_support::check_using;
    use super::*;
    use felix_core::{checked_foundation, GlobalTyping};

    type T = Term<u32>;
    fn setup() -> ProofContext<u32> {
        let types = GlobalTyping::from_lookup(|id: &u32| {
            Some(match id {
                17 => CoreType::arrow(Set, Set),
                27 => CoreType::arrow(Set, Prop),
                _ => Set,
            })
        });
        ProofContext::root(checked_foundation().unwrap(), types)
    }
    fn eq(x: T, y: T) -> T {
        Eq(Set, x.into(), y.into())
    }
    fn law(reverse: bool) -> T {
        // Predicate follows the value binder, and both branches have distinct guards.
        let choose = T::app(Bound(0), T::app(T::Global(17), Bound(1)));
        let arm = |i| T::imp(eq(Bound(1), T::Global(i)), T::app(Bound(0), T::Global(i)));
        let both = And(arm(11).into(), arm(12).into());
        let (a, b) = if reverse {
            (both, choose)
        } else {
            (choose, both)
        };
        T::forall(
            Set,
            T::forall(CoreType::arrow(Set, Prop), Eq(Prop, a.into(), b.into())),
        )
    }
    fn check(ctx: &ProofContext<u32>, laws: &[(&str, T)], goal: &T, cap: usize) -> bool {
        check_using(ctx, laws, goal, cap, |p, b, r, w| {
            if !relevant(p) {
                return None;
            }
            attempt(b, r, w, |b, r| derive(p, b, r))
        })
    }
    #[test]
    fn both_orientations_replay_and_abstract_a_local_variable() {
        let ctx = setup().extend_binder(Set);
        let subject = T::app(T::Global(17), Bound(0));
        let goal = eq(subject.clone(), Bound(0));
        for reverse in [true, false] {
            let laws = [("split", law(reverse))];
            assert!(check(&ctx, &laws, &goal, 2048));
            assert!(!check(
                &ctx,
                &laws,
                &eq(subject.clone(), T::Global(11)),
                2048
            ));
            assert!(!check(&ctx, &laws, &goal, 2));
        }
    }
    #[test]
    fn contradictory_branch_needs_its_negative_evidence() {
        let ctx = setup();
        let x = T::Global(13);
        let goal = eq(T::Global(12), T::app(T::Global(17), x.clone()));
        let absent = T::forall(
            Set,
            Eq(
                Prop,
                Term::Not(eq(Bound(0), T::Global(11)).into()).into(),
                T::app(T::Global(27), Bound(0)).into(),
            ),
        );
        let mut laws = [
            ("split", law(false)),
            ("guard", absent),
            ("fact", T::app(T::Global(27), x)),
        ];
        assert!(check(&ctx, &laws, &goal, 2048));
        assert!(!check(&ctx, &laws[..2], &goal, 2048));
        laws[2].1 = T::app(T::Global(27), T::Global(14));
        assert!(!check(&ctx, &laws, &goal, 2048));
    }
}
