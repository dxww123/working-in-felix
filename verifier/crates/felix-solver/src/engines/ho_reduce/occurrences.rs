//! Rigid application heads are invariant under matching. Build one index
//! per immutable formula slice and round, then run the exact matcher only
//! on possible hits. No substitution or proof decision is cached.
use super::*;
use crate::relevance::symbols::Symbol;
use std::collections::{HashMap, HashSet};
use CanonicalTerm as T;

#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum Key<G> {
    Spine(Symbol<G>, usize),
    SetEq,
}
impl<G: Clone> Key<G> {
    fn from_head(head: &T<G>, arity: usize, depth: usize) -> Option<Self> {
        let symbol = match head {
            T::Global(g) => Symbol::Global(g.clone()),
            T::Intrinsic(i) => Symbol::Intrinsic(*i),
            T::Bound(i) => Symbol::Ambient(i.checked_sub(depth)?),
            T::Eq(CoreType::Set, _, _) if arity == 0 => return Some(Self::SetEq),
            _ => return None,
        };
        Some(Self::Spine(symbol, arity))
    }
}

pub(super) struct Hit<'a, G, S> {
    pub(super) source: S,
    pub(super) term: &'a T<G>,
    pub(super) depth: usize,
}
pub(super) struct Index<'a, G, S>(BTreeMap<Key<G>, Vec<Hit<'a, G, S>>>);

#[derive(Clone, Copy)]
pub(super) enum Scope {
    Definitions,
    Triggers,
}

impl<'a, G: Clone + Ord, S: Copy> Index<'a, G, S> {
    pub(super) fn build(
        roots: impl IntoIterator<Item = (S, &'a T<G>)>,
        scope: Scope,
        mut visit: impl FnMut(usize) -> Option<()>,
    ) -> Option<Self> {
        let mut index = Self(BTreeMap::new());
        for (source, root) in roots {
            let mut seen = HashSet::new();
            let mut spines = HashMap::new();
            let mut todo = vec![(root, 0usize)];
            while let Some((term, depth)) = todo.pop() {
                if !seen.insert((std::ptr::from_ref(term), depth)) {
                    continue;
                }
                visit(1)?;
                let include = match scope {
                    Scope::Definitions => matches!(
                        term,
                        T::App(..) | T::Global(_) | T::Intrinsic(_) | T::Bound(_)
                    ),
                    Scope::Triggers => matches!(term, T::App(..) | T::Eq(CoreType::Set, ..)),
                };
                if include {
                    // Remember every prefix. Without this memo, indexing a
                    // curried application of arity n takes quadratic time.
                    let mut head = term;
                    let mut path = Vec::new();
                    let mut arity = 0usize;
                    while let T::App(f, _) = head {
                        let ptr = std::ptr::from_ref(head);
                        if let Some(&(base, n)) = spines.get(&ptr) {
                            head = base;
                            arity = n;
                            break;
                        }
                        visit(1)?;
                        path.push(ptr);
                        head = f;
                    }
                    for ptr in path.into_iter().rev() {
                        arity = arity.checked_add(1)?;
                        spines.insert(ptr, (head, arity));
                    }
                    if let Some(key) = Key::from_head(head, arity, depth) {
                        index.0.entry(key).or_default().push(Hit {
                            source,
                            term,
                            depth,
                        });
                    }
                }
                let next = if crate::dag::binds(term) {
                    if matches!(scope, Scope::Triggers)
                        && (depth >= MAX_SCAN_BINDER_DEPTH
                            || !matches!(
                                term,
                                T::Forall(CoreType::Set, _)
                                    | T::Exists(CoreType::Set, _)
                                    | T::Lam(CoreType::Set, _)
                            ))
                    {
                        continue;
                    }
                    depth.checked_add(1)?
                } else {
                    depth
                };
                todo.extend(crate::dag::children(term).rev().map(|child| (child, next)));
            }
        }
        Some(index)
    }

    /// Both trigger extraction and definition extraction guarantee a rigid
    /// head outside the prefix (or a paired equality for a trigger).
    pub(super) fn hits(&self, pattern: &T<G>, depth: usize, extra: usize) -> &[Hit<'a, G, S>] {
        let (head, args) = pattern.application_spine();
        args.len()
            .checked_add(extra)
            .and_then(|arity| Key::from_head(head, arity, depth))
            .and_then(|key| self.0.get(&key))
            .map_or(&[], Vec::as_slice)
    }
}

impl<G: Clone + Ord, S> Hit<'_, G, S> {
    /// A matching spine may have fixed arguments, or depend on a local
    /// binder. Check both before considering it a candidate for unfolding.
    pub(super) fn application(&self, def: &EqDef<G>) -> Option<T<G>> {
        let term = unshift_canonical(self.term, self.depth, 0)?;
        let mut prefix = &term;
        for _ in 0..def.def_arg_order.len().checked_add(def.lam_arity)? {
            let T::App(f, _) = prefix else { return None };
            prefix = f;
        }
        (prefix == &def.head).then_some(term)
    }
}
