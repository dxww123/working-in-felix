//! Short chains of conditional equations involving finite constructors.
//! Match the left side before searching for a missing argument. Recover a
//! guard-only argument from a local fact rather than enumerating all terms.
use super::*;

fn match_lhs<G: Clone + Ord>(
    ctx: &Context<G>,
    pat: &Term<G>,
    actual: &Term<G>,
    slots: &mut [Option<Term<G>>],
    depth: usize,
) -> bool {
    if depth > MAX_ITEMS {
        return false;
    }
    // A conditional law may consume a local alias at any argument. Only
    // expose a rigid application, never expand a flexible pattern variable.
    if (constructor(pat) && !constructor(actual))
        || (matches!(actual, Term::Bound(_) | Term::Global(_))
            && matches!(pat, Term::App(..))
            && !matches!(pat.application_spine().0, Term::Bound(_)))
    {
        for h in ctx.hypotheses() {
            let Term::Eq(Set, a, b) = h.term() else {
                continue;
            };
            let alias = if a.as_ref() == actual {
                b
            } else if b.as_ref() == actual {
                a
            } else {
                continue;
            };
            let mut trial = slots.to_vec();
            if match_pattern(pat, alias, slots.len(), 0, &mut trial) {
                slots.clone_from_slice(&trial);
                return true;
            }
        }
        return false;
    }
    if let (Term::App(f, x), Term::App(g, y)) = (pat, actual) {
        return match_lhs(ctx, f, g, slots, depth + 1) && match_lhs(ctx, x, y, slots, depth + 1);
    }
    match_pattern(pat, actual, slots.len(), 0, slots)
}

impl<G: Clone + Ord> Search<'_, '_, G> {
    /// Local equalities can hide a constructor argument in either the
    /// conclusion or the side conditions of an equation. Reconstruct the
    /// congruence one application at a time, with no rewriting under binders.
    fn congruent(
        &mut self,
        ctx: &Context<G>,
        a: &Term<G>,
        b: &Term<G>,
        depth: usize,
    ) -> Option<Proof<G>> {
        if depth > MAX_ITEMS {
            return None;
        }
        if let Some(eq) = self.equality(ctx, a, b) {
            return Some(eq);
        }
        let (Term::App(f, x), Term::App(g, y)) = (a, b) else {
            return None;
        };
        let left = self.congruent(ctx, f, g, depth + 1)?;
        let right = self.congruent(ctx, x, y, depth + 1)?;
        self.rec.prove_cong_app(left, right).ok()
    }

    pub(super) fn projected_member(
        &mut self,
        ctx: &Context<G>,
        goal: &Term<G>,
    ) -> Option<Proof<G>> {
        for (i, h) in ctx.hypotheses().iter().enumerate() {
            if !matches!(h.term(), Term::And(..)) && binary(h.term(), Tag::Member).is_none() {
                continue;
            }
            let source = self.rec.use_hypothesis_in(ctx, i).ok()?;
            if let Some(pf) = self.project(ctx, source, goal, 0) {
                return Some(pf);
            }
        }
        None
    }

    fn project(
        &mut self,
        ctx: &Context<G>,
        pf: Proof<G>,
        goal: &Term<G>,
        depth: usize,
    ) -> Option<Proof<G>> {
        if depth > MAX_ITEMS || !self.budget.consume_work(1) {
            return None;
        }
        let source = pf.statement().term();
        if source == goal {
            return Some(pf);
        }
        if matches!(source, Term::And(..)) {
            let left = self.rec.prove_and_left(pf.clone()).ok()?;
            if let Some(p) = self.project(ctx, left, goal, depth + 1) {
                return Some(p);
            }
            let right = self.rec.prove_and_right(pf).ok()?;
            return self.project(ctx, right, goal, depth + 1);
        }
        let (x, a) = binary(source, Tag::Member)?;
        let (y, b) = binary(goal, Tag::Member)?;
        if x != y && a != b {
            return None;
        }
        let congruence = self.congruent(ctx, source, goal, 0)?;
        self.rec.prove_eq_mp(congruence, pf).ok()
    }

    fn arguments(
        &mut self,
        ctx: &Context<G>,
        mut slots: Vec<Option<Term<G>>>,
        guards: &[&Term<G>],
    ) -> Option<Vec<Term<G>>> {
        let missing = slots.iter().filter(|s| s.is_none()).count();
        if missing > 1 {
            return None;
        }
        if missing == 1 {
            'found: for &guard in guards {
                if binary(guard, Tag::Member).is_none() {
                    continue;
                }
                let mut facts: Vec<_> = ctx.hypotheses().iter().map(|h| h.term()).collect();
                while let Some(fact) = facts.pop() {
                    if !self.budget.consume_work(1) {
                        return None;
                    }
                    if let Term::And(a, b) = fact {
                        facts.push(a);
                        facts.push(b);
                        continue;
                    }
                    let mut trial = slots.clone();
                    if match_pattern(guard, fact, slots.len(), 0, &mut trial)
                        && trial.iter().all(Option::is_some)
                    {
                        slots = trial;
                        break 'found;
                    }
                }
            }
        }
        slots.into_iter().collect()
    }

    pub(super) fn equations(
        &mut self,
        ctx: &Context<G>,
        left: &Term<G>,
        right: &Term<G>,
        remaining: usize,
    ) -> Option<Proof<G>> {
        if remaining == 0 || !matches!(left, Term::App(..)) {
            return None;
        }
        'rules: for i in 0..self.rec.premises().len() {
            if !self.budget.consume_work(1) {
                return None;
            }
            let Some((n, mut tail)) = schema(self.rec.premises()[i].fact.term()) else {
                continue;
            };
            let mut guards = Vec::new();
            while let Term::Imp(guard, b) = tail {
                if guards.len() >= MAX_BINDERS {
                    continue 'rules;
                }
                guards.push(guard.as_ref());
                tail = b;
            }
            let Term::Eq(Set, pat, _) = tail else {
                continue;
            };
            if !matches!(pat.as_ref(), Term::App(..))
                || !guards.iter().any(|g| binary(g, Tag::Member).is_some())
            {
                continue;
            }
            let mut slots = vec![None; n];
            if !match_lhs(ctx, pat, left, &mut slots, 0) {
                continue;
            }
            let Some(args) = self.arguments(ctx, slots, &guards) else {
                continue;
            };
            if let Some(pf) = self.attempt(|s| {
                let pf = s.guarded(ctx, i, &args)?;
                s.follow(ctx, left, right, pf, remaining - 1)
            }) {
                return Some(pf);
            }
        }
        None
    }

    fn follow(
        &mut self,
        ctx: &Context<G>,
        left: &Term<G>,
        right: &Term<G>,
        mut pf: Proof<G>,
        remaining: usize,
    ) -> Option<Proof<G>> {
        let Term::Eq(Set, a, b) = pf.statement().term() else {
            return None;
        };
        let target = b.as_ref().clone();
        if &target == left {
            return None;
        }
        if a.as_ref() != left {
            let alias = self.congruent(ctx, left, a, 0)?;
            pf = self.rec.prove_trans_in(ctx, alias, pf).ok()?;
        }
        if &target == right {
            return Some(pf);
        }
        let next = self.equations(ctx, &target, right, remaining)?;
        self.rec.prove_trans_in(ctx, pf, next).ok()
    }
}
