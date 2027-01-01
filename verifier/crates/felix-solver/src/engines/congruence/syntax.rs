//! Canonical syntax IDs precede the congruence partition. Two independently
//! allocated equal terms must meet, but no shared edge may expand into a tree.
//! Addresses are only memo keys for nodes borrowed for the entire search.
use super::{CanonicalTerm, CoreType, Search, Work};
use std::collections::{BTreeMap, HashMap};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Shape {
    App(usize, usize),
    Lam(usize, usize),
    Forall(usize, usize),
    Exists(usize, usize),
    Not(usize),
    And(usize, usize),
    Or(usize, usize),
    Imp(usize, usize),
    Eq(usize, usize, usize),
    Select(usize),
}

#[derive(Default)]
struct Types {
    seen: HashMap<*const CoreType, usize>,
    arrows: HashMap<(usize, usize), usize>,
}

impl Types {
    fn intern(&mut self, ty: &CoreType, work: &mut Work<'_>) -> Search<usize> {
        match ty {
            CoreType::Set => return Ok(0),
            CoreType::Prop => return Ok(1),
            CoreType::Arrow(..) => {}
        }
        let mut todo = vec![(ty, false)];
        while let Some((node, finish)) = todo.pop() {
            if self.seen.contains_key(&std::ptr::from_ref(node)) {
                continue;
            }
            if !finish {
                work.visit(1)?;
            }
            let id = match node {
                CoreType::Set => 0,
                CoreType::Prop => 1,
                CoreType::Arrow(l, r) if !finish => {
                    todo.extend([(node, true), (r.as_ref(), false), (l.as_ref(), false)]);
                    continue;
                }
                CoreType::Arrow(l, r) => {
                    let left = self.seen[&std::ptr::from_ref(l.as_ref())];
                    let right = self.seen[&std::ptr::from_ref(r.as_ref())];
                    let next = self.arrows.len() + 2;
                    *self.arrows.entry((left, right)).or_insert(next)
                }
            };
            self.seen.insert(std::ptr::from_ref(node), id);
        }
        Ok(self.seen[&std::ptr::from_ref(ty)])
    }
}

pub(super) struct Node<'a, G> {
    pub term: &'a CanonicalTerm<G>,
    pub app: Option<(usize, usize)>,
    pub active: Option<usize>,
}

pub(super) struct Syntax<'a, G> {
    pub nodes: Vec<Node<'a, G>>,
    seen: HashMap<*const CanonicalTerm<G>, usize>,
    // Only nullary symbols without type parameters reach the ordered map.
    // Comparing them cannot recursively walk an application or type diamond.
    symbols: BTreeMap<&'a CanonicalTerm<G>, usize>,
    compound: HashMap<Shape, usize>,
    types: Types,
}

impl<'a, G: Ord> Syntax<'a, G> {
    pub(super) fn new() -> Self {
        Self {
            nodes: Vec::new(),
            seen: HashMap::new(),
            symbols: BTreeMap::new(),
            compound: HashMap::new(),
            types: Types::default(),
        }
    }

    fn shape(&mut self, node: &'a CanonicalTerm<G>, work: &mut Work<'_>) -> Search<Option<Shape>> {
        use CanonicalTerm::*;
        let id = |term: &CanonicalTerm<G>| self.seen[&std::ptr::from_ref(term)];
        Ok(Some(match node {
            Global(_) | Bound(_) | Intrinsic(_) | OpaqueInteger(_) | Truth | Falsum => {
                return Ok(None)
            }
            App(l, r) => Shape::App(id(l), id(r)),
            And(l, r) => Shape::And(id(l), id(r)),
            Or(l, r) => Shape::Or(id(l), id(r)),
            Imp(l, r) => Shape::Imp(id(l), id(r)),
            Not(body) => Shape::Not(id(body)),
            LogicalSelect(t) => Shape::Select(self.types.intern(t, work)?),
            Eq(t, l, r) => Shape::Eq(self.types.intern(t, work)?, id(l), id(r)),
            Lam(t, body) => Shape::Lam(self.types.intern(t, work)?, id(body)),
            Forall(t, body) => Shape::Forall(self.types.intern(t, work)?, id(body)),
            Exists(t, body) => Shape::Exists(self.types.intern(t, work)?, id(body)),
        }))
    }

    /// Look up an already active lambda with exactly reversed operands.
    /// Both terms must have the same binder and, for equality, operand type.
    /// Syntax IDs retain de Bruijn indices, without unfolding shared subterms.
    pub(super) fn symmetric_lambda(
        &mut self,
        index: usize,
        work: &mut Work<'_>,
    ) -> Search<Option<usize>> {
        use CanonicalTerm::*;
        let Lam(ty, body) = self.nodes[index].term else {
            return Ok(None);
        };
        let id = |x: &CanonicalTerm<G>| self.seen[&std::ptr::from_ref(x)];
        let swapped = match body.as_ref() {
            And(a, b) => Shape::And(id(b), id(a)),
            Or(a, b) => Shape::Or(id(b), id(a)),
            Eq(t, a, b) => Shape::Eq(self.types.intern(t, work)?, id(b), id(a)),
            _ => return Ok(None),
        };
        work.visit(1)?;
        let Some(&other) = self.compound.get(&swapped) else {
            return Ok(None);
        };
        let key = Shape::Lam(self.types.intern(ty, work)?, other);
        Ok(self.compound.get(&key).and_then(|&j| self.nodes[j].active))
    }

    pub(super) fn intern(
        &mut self,
        term: &'a CanonicalTerm<G>,
        work: &mut Work<'_>,
    ) -> Search<usize> {
        if let Some(&id) = self.seen.get(&std::ptr::from_ref(term)) {
            return Ok(id);
        }
        let mut todo = vec![(term, false)];
        while let Some((node, finish)) = todo.pop() {
            let ptr = std::ptr::from_ref(node);
            if self.seen.contains_key(&ptr) {
                continue;
            }
            if !finish {
                work.visit(1)?;
                let mut children = crate::dag::children(node).rev();
                if let Some(child) = children.next() {
                    todo.push((node, true));
                    todo.push((child, false));
                    todo.extend(children.map(|other| (other, false)));
                    continue;
                }
            }
            let next = self.nodes.len();
            let shape = self.shape(node, work)?;
            let id = match shape {
                Some(key) => *self.compound.entry(key).or_insert(next),
                None => *self.symbols.entry(node).or_insert(next),
            };
            if id == next {
                let app = match shape {
                    Some(Shape::App(f, a)) => Some((f, a)),
                    _ => None,
                };
                self.nodes.push(Node {
                    term: node,
                    app,
                    active: None,
                });
            }
            self.seen.insert(ptr, id);
        }
        Ok(self.seen[&std::ptr::from_ref(term)])
    }
}
