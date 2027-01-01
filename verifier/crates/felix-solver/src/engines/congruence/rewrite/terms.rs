//! The rewrite limit is on occurrences, even for a DAG. Saturate the
//! postorder sum at limit + 1, preserving the multiplicity of both edges.
use super::*;
use std::collections::HashSet;

#[derive(Clone, Copy)]
struct Shape {
    expr: bool,
    guard: bool,
    size: usize,
}

pub(super) struct Pattern<'a, G> {
    pub vars: u32,
    pub size: usize,
    pub expr: bool,
    pub guard: bool,
    pub globals: BTreeSet<&'a G>,
}

impl<G: Ord> Pattern<'_, G> {
    pub fn priority(&self, next: &Self) -> usize {
        if !self.globals.is_subset(&next.globals) {
            0
        } else if self.size > next.size {
            1
        } else if self.size == next.size {
            2
        } else {
            3
        }
    }
}

pub(super) fn pattern<'a, G: Ord>(
    term: &'a CanonicalTerm<G>,
    binders: usize,
    work: &mut Work<'_>,
) -> Search<Pattern<'a, G>> {
    use CanonicalTerm::*;
    let mut vars = 0;
    let mut globals = BTreeSet::new();
    let mut shapes = HashMap::<_, Shape>::new();
    let mut todo = vec![(term, false)];
    while let Some((t, finish)) = todo.pop() {
        let ptr = std::ptr::from_ref(t);
        if shapes.contains_key(&ptr) {
            continue;
        }
        if !finish {
            work.visit(1)?;
            if let App(l, r) | And(l, r) | Eq(CoreType::Set, l, r) = t {
                todo.extend([(t, true), (r.as_ref(), false), (l.as_ref(), false)]);
                continue;
            }
        }
        let child = |n: &CanonicalTerm<G>| shapes[&std::ptr::from_ref(n)];
        let (expr, guard, size) = match t {
            Global(g) => {
                globals.insert(g);
                (true, true, 1)
            }
            Bound(i) => {
                if *i < binders {
                    vars |= 1u32 << (binders - 1 - *i);
                }
                (true, false, 1)
            }
            App(l, r) => {
                let (a, b) = (child(l), child(r));
                let valid = a.expr && b.expr;
                (
                    valid,
                    valid,
                    (1 + a.size + b.size).min(MAX_RW_TERM_SIZE + 1),
                )
            }
            Eq(CoreType::Set, l, r) => (false, child(l).expr && child(r).expr, 1),
            And(l, r) => (false, child(l).guard && child(r).guard, 1),
            _ => (false, false, 1),
        };
        shapes.insert(ptr, Shape { expr, guard, size });
    }
    let Shape { expr, guard, size } = shapes[&std::ptr::from_ref(term)];
    Ok(Pattern {
        vars,
        size,
        expr,
        guard,
        globals,
    })
}

/// The frontier contains only bounded terms. Stop as soon as a substitution
/// would exceed this limit; never unfold the remainder of a shared term.
pub(super) fn rw_term_size<G>(term: &CanonicalTerm<G>) -> usize {
    let mut stack = vec![term];
    let mut count = 0;
    while let Some(t) = stack.pop() {
        count += 1;
        if count > MAX_RW_TERM_SIZE {
            break;
        }
        if let CanonicalTerm::App(l, r) = t {
            stack.extend([l.as_ref(), r.as_ref()]);
        }
    }
    count
}

/// All variables are first-order. Matching a repeated pair with the same
/// substitution is idempotent: assignments only grow and cannot be overwritten.
pub(super) fn matches<G: Clone + Ord>(
    pat: &CanonicalTerm<G>,
    target: &CanonicalTerm<G>,
    binders: usize,
    subst: &mut [Option<CanonicalTerm<G>>],
    work: &mut Work<'_>,
) -> Search<bool> {
    use CanonicalTerm::*;
    let mut todo = vec![(pat, target)];
    let mut seen = HashSet::new();
    while let Some((p, t)) = todo.pop() {
        work.visit(1)?;
        match (p, t) {
            (Bound(i), _) if *i < binders => {
                let slot = &mut subst[binders - 1 - *i];
                match slot {
                    Some(prev) if prev != t => return Ok(false),
                    Some(_) => {}
                    None => *slot = Some(t.clone()),
                }
            }
            (Bound(i), Bound(j)) if *i - binders == *j => {}
            (Global(g), Global(h)) if g == h => {}
            (App(a, b), App(c, d))
            | (And(a, b), And(c, d))
            | (Eq(CoreType::Set, a, b), Eq(CoreType::Set, c, d)) => {
                if seen.insert((std::ptr::from_ref(p), std::ptr::from_ref(t))) {
                    todo.extend([(b.as_ref(), d.as_ref()), (a.as_ref(), c.as_ref())]);
                }
            }
            _ => return Ok(false),
        }
    }
    Ok(true)
}

pub(super) fn instantiate<G: Clone>(
    template: &CanonicalTerm<G>,
    binders: usize,
    subst: &[CanonicalTerm<G>],
    work: &mut Work<'_>,
) -> Search<CanonicalTerm<G>> {
    if binders == 0 {
        return Ok(template.clone());
    }
    crate::dag::scoped_replace(template, 0, |t, _| {
        work.visit(1).map_err(|_| ())?;
        Ok(match t {
            CanonicalTerm::Bound(i) if *i < binders => Some(subst[binders - 1 - *i].clone()),
            CanonicalTerm::Bound(i) => Some(CanonicalTerm::Bound(*i - binders)),
            _ => None,
        })
    })
    .ok_or(IncompleteReason::BudgetExhausted)
}

pub(super) fn replace_at_app_path<G: Clone>(
    term: &CanonicalTerm<G>,
    path: &[bool],
    replacement: CanonicalTerm<G>,
) -> CanonicalTerm<G> {
    if path.is_empty() {
        return replacement;
    }
    match term {
        CanonicalTerm::App(f, a) => {
            if !path[0] {
                CanonicalTerm::App(
                    Arc::new(replace_at_app_path(f, &path[1..], replacement)),
                    a.clone(),
                )
            } else {
                CanonicalTerm::App(
                    f.clone(),
                    Arc::new(replace_at_app_path(a, &path[1..], replacement)),
                )
            }
        }
        _ => replacement,
    }
}
