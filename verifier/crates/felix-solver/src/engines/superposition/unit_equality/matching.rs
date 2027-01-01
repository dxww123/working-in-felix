//! Matching uses class identifiers, never term shapes, for repeated variables.
//! Index by head first, then by (class, head) for nested patterns.
use super::{graph::Classes, Attempt, Bindings, FoTerm, Graph, Meter, Miss};
use std::collections::HashSet;

pub(super) struct Pattern<'a> {
    slot: usize,
    left: &'a FoTerm,
    right: &'a FoTerm,
    from: &'a FoTerm,
}

impl<'a> Pattern<'a> {
    pub(super) fn new(slot: usize, left: &'a FoTerm, right: &'a FoTerm, from: &'a FoTerm) -> Self {
        Self {
            slot,
            left,
            right,
            from,
        }
    }
}

#[derive(Default)]
pub(super) struct Search {
    instances: HashSet<(usize, Bindings)>,
}

impl Search {
    // Both orientations describe the same input instance. Deduplicate by
    // origin and assignment in variable order before constructing terms.
    fn instance(
        &mut self,
        rule: &Pattern<'_>,
        mut bindings: Bindings,
        graph: &mut Graph,
        meter: &mut Meter<'_>,
    ) -> Attempt<bool> {
        meter.visit(bindings.len() + 1)?;
        bindings.sort_unstable();
        if !self.instances.insert((rule.slot, bindings.clone())) {
            return Ok(false);
        }

        meter.emit()?;
        graph.instantiate(rule.slot, rule.left, rule.right, &bindings, meter)
    }

    // A branch stores only the unfinished pattern positions and its own
    // assignment. Charge the copies before pushing alternatives.
    pub(super) fn matches(
        &mut self,
        rule: &Pattern<'_>,
        classes: &Classes,
        graph: &mut Graph,
        meter: &mut Meter<'_>,
    ) -> Attempt<bool> {
        meter.visit(1)?;
        let roots = match rule.from.head_sym() {
            Some(head) => classes.by_head.get(&head).map_or(&[][..], Vec::as_slice),
            None => &classes.roots,
        };
        let mut changed = false;
        for &root in roots {
            let mut stack = vec![(vec![(rule.from, root)], Bindings::new())];
            'choice: while let Some((mut todo, mut bindings)) = stack.pop() {
                while let Some((pattern, class)) = todo.pop() {
                    meter.visit(1)?;
                    match pattern {
                        FoTerm::Var(v) => {
                            meter.visit(bindings.len())?;
                            if let Some((_, id)) = bindings.iter().find(|(w, _)| w == v) {
                                if *id != class {
                                    continue 'choice;
                                }
                            } else {
                                bindings.push((*v, class));
                            }
                        }
                        FoTerm::App(f, args) => {
                            let Some(alternatives) = classes.applications.get(&(class, *f)) else {
                                continue 'choice;
                            };
                            let Some((first, others)) = alternatives.split_first() else {
                                continue 'choice;
                            };
                            // Save later choices in reverse order, then run
                            // the first in place. A unique application needs
                            // no copies of either pending work or bindings.
                            for ids in others.iter().rev() {
                                meter.visit(1 + todo.len() + args.len() + bindings.len())?;
                                if args.len() != ids.len() {
                                    continue;
                                }
                                let mut rest = todo.clone();
                                rest.extend(args.iter().zip(ids.iter().copied()).rev());
                                stack.push((rest, bindings.clone()));
                            }
                            if args.len() != first.len() {
                                continue 'choice;
                            }
                            meter.visit(1 + args.len())?;
                            todo.extend(args.iter().zip(first.iter().copied()).rev());
                        }
                    }
                }
                match self.instance(rule, bindings, graph, meter) {
                    Ok(did_merge) => changed |= did_merge,
                    Err(Miss::Oversize) => {}
                    Err(other) => return Err(other),
                }
            }
        }
        Ok(changed)
    }
}
