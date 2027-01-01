//! A beta step under a Skolem changes the syntactic key of its witness.
//! Preserve the dependency before the two applications become separate binders.

#[cfg(test)]
mod tests;

use super::{FoAtom, FoLit, FoTerm, SkolemScan, SymTable};
use crate::engines::superposition::calculus::HoLitAction;

pub(super) fn record_rewrites<G: Clone + Ord>(
    parent: &[FoLit],
    actions: &[HoLitAction],
    child: &[FoLit],
    table: &SymTable<G>,
    scan: &mut SkolemScan,
) {
    for (before, action) in parent.iter().zip(actions) {
        match action {
            HoLitAction::BetaSame(i) | HoLitAction::BetaFlip(i) => {
                let Some(after) = child.get(*i) else {
                    continue;
                };
                match (&before.atom, &after.atom) {
                    (FoAtom::Eq(l, r), FoAtom::Eq(a, b)) => {
                        visit(l, a, table, scan);
                        visit(r, b, table, scan);
                    }
                    (FoAtom::Pred(f, xs), FoAtom::Pred(g, ys)) if f == g => {
                        for (x, y) in xs.iter().zip(ys.iter()) {
                            visit(x, y, table, scan);
                        }
                    }
                    _ => moved(before, after, table, scan),
                }
            }
            HoLitAction::DeleteEqRefl => {
                if let FoAtom::Eq(l, r) = &before.atom {
                    visit(l, r, table, scan);
                }
            }
            _ => {}
        }
    }
}

fn visit<G: Clone + Ord>(
    before: &FoTerm,
    after: &FoTerm,
    table: &SymTable<G>,
    scan: &mut SkolemScan,
) {
    if before == after {
        return;
    }
    if let (FoTerm::App(f, xs), FoTerm::App(g, ys)) = (before, after) {
        if f != g || xs.len() != ys.len() {
            return;
        }
        if table.is_skolem(*f) {
            let (lo, hi) = if (before.weight(), before) <= (after.weight(), after) {
                (before, after)
            } else {
                (after, before)
            };
            scan.rewrite_pairs.insert((lo.clone(), hi.clone()));
        }
        for (x, y) in xs.iter().zip(ys.iter()) {
            visit(x, y, table, scan);
        }
    }
}

/// A predicate lambda can expose a different atom, possibly negated.
/// Polarity never swaps equality sides. When positions no longer line up,
/// only link an unambiguous instance of the same symbol on each side.
/// Actual binder reuse still requires a proof of all argument equalities.
fn moved<G: Clone + Ord>(
    before: &FoLit,
    after: &FoLit,
    table: &SymTable<G>,
    scan: &mut SkolemScan,
) {
    use std::collections::{BTreeMap, BTreeSet};
    let unique = |lit| {
        let mut terms = BTreeSet::new();
        super::collect_skolems_in_lit(lit, table, &mut terms);
        let mut by_sym = BTreeMap::new();
        for term in terms {
            if let FoTerm::App(sym, _) = &term {
                by_sym
                    .entry(*sym)
                    .and_modify(|v| *v = None)
                    .or_insert(Some(term));
            }
        }
        by_sym
    };
    let old = unique(before);
    if old.is_empty() {
        return;
    }
    for (sym, new) in unique(after) {
        if let (Some(Some(x)), Some(y)) = (old.get(&sym), new) {
            visit(x, &y, table, scan);
        }
    }
}
