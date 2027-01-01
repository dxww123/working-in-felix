use super::transform::{rewrite, Edit};
use super::*;

pub(super) fn has_free_bound<G>(term: &CanonicalTerm<G>, target_idx: usize) -> bool {
    let mut found = false;
    crate::dag::scoped(term, 0, |t, depth| {
        found = matches!(t,CanonicalTerm::Bound(i) if i.checked_sub(depth)==Some(target_idx));
        (!found).then_some(())
    });
    found
}

/// Count occurrences, not shared nodes, for the substitution size bound.
/// This is invoked only after the expanded body passed a small size cap.
fn occurrences<G>(body: &CanonicalTerm<G>) -> usize {
    let mut count = 0;
    let mut pending = vec![(body, 0)];
    while let Some((t, d)) = pending.pop() {
        count += usize::from(matches!(t,CanonicalTerm::Bound(i) if *i==d));
        let next = d + usize::from(crate::dag::binds(t));
        pending.extend(crate::dag::children(t).map(|child| (child, next)));
    }
    count
}

struct Limits {
    steps: usize,
    depth: usize,
    arg: usize,
    body: usize,
    result: usize,
}

impl Limits {
    fn normalize<G: Clone>(
        mut self,
        term: &CanonicalTerm<G>,
        budget: &mut BudgetTracker,
    ) -> Option<CanonicalTerm<G>> {
        rewrite(term, self.depth, budget, |node, budget, credit| {
            match node.as_ref() {
                CanonicalTerm::App(f, arg) => {
                    if let CanonicalTerm::Lam(_, body) = f.as_ref() {
                        self.steps = self.steps.checked_sub(1)?;
                        let a = term_size_bounded(arg, self.arg);
                        let b = term_size_bounded(body, self.body);
                        if a > self.arg || b > self.body {
                            return None;
                        }
                        let n = occurrences(body);
                        // A bound leaf disappears at each substitution site.
                        let size = b.checked_add(n.checked_mul(a - 1)?)?;
                        if size > self.result {
                            return None;
                        }
                        budget.prepay(size, credit).then_some(())?;
                        let result = felix_core::instantiate_canonical(arg, body);
                        return Some(Edit::Revisit(Arc::new(result)));
                    }
                }
                CanonicalTerm::Lam(_, b) if self.steps > 0 => {
                    if let CanonicalTerm::App(f, arg) = b.as_ref() {
                        if matches!(arg.as_ref(), CanonicalTerm::Bound(0)) {
                            if let Some(smaller) = unshift_canonical(f, 1, 0) {
                                self.steps -= 1;
                                return Some(Edit::Done(Arc::new(smaller)));
                            }
                        }
                    }
                }
                _ => {}
            }
            Some(Edit::Done(node))
        })
    }
}

pub(super) fn beta_norm_checked<G: Clone>(
    term: &CanonicalTerm<G>,
    budget: &mut BudgetTracker,
) -> Option<CanonicalTerm<G>> {
    Limits {
        steps: MAX_BETA_STEPS,
        depth: 96,
        arg: 256,
        body: 512,
        result: 1024,
    }
    .normalize(term, budget)
}

pub(super) fn beta_norm_checked_wide<G: Clone>(
    term: &CanonicalTerm<G>,
    budget: &mut BudgetTracker,
) -> Option<CanonicalTerm<G>> {
    Limits {
        steps: 2048,
        depth: 128,
        arg: 512,
        body: 1024,
        result: 4096,
    }
    .normalize(term, budget)
}

pub(super) fn beta_norm_checked_church<G: Clone>(
    term: &CanonicalTerm<G>,
    budget: &mut BudgetTracker,
) -> Option<CanonicalTerm<G>> {
    Limits {
        steps: 24576,
        depth: 2400,
        arg: 8192,
        body: 8192,
        result: 24576,
    }
    .normalize(term, budget)
}

pub(super) fn beta_norm<G: Clone>(
    term: &CanonicalTerm<G>,
    budget: &mut BudgetTracker,
) -> CanonicalTerm<G> {
    beta_norm_checked(term, budget).unwrap_or_else(|| term.clone())
}

pub(super) fn has_beta_redex<G>(root: &CanonicalTerm<G>) -> bool {
    crate::dag::any([root], |t| match t {
        CanonicalTerm::App(f, _) => matches!(f.as_ref(), CanonicalTerm::Lam(..)),
        CanonicalTerm::Lam(_, b) => matches!(b.as_ref(),CanonicalTerm::App(f,arg)
            if matches!(arg.as_ref(),CanonicalTerm::Bound(0))&&!has_free_bound(f,0)),
        _ => false,
    })
}
