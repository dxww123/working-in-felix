//! Concrete applications are immutable. Path compression applies only to
//! the class index, never to the tree of reasons used to extract a proof.
use super::{Attempt, Bindings, FoTerm, Id, Meter, Miss, SymId, MAX_SIZE};
use std::collections::HashMap;

#[derive(Clone, Copy, Debug)]
pub(super) enum Reason {
    Equation(usize, bool),
    Congruence,
}
impl Reason {
    pub(super) fn input(slot: usize) -> Self {
        Self::Equation(slot, true)
    }
    fn reversed(self) -> Self {
        match self {
            Self::Equation(id, f) => Self::Equation(id, !f),
            other => other,
        }
    }
}

#[derive(Hash, Clone, Debug, PartialEq, Eq)]
pub(super) struct Key(pub(super) SymId, pub(super) Vec<Id>);
#[derive(Default)]
pub(super) struct Graph {
    pub(super) nodes: Vec<Key>,
    pub(super) sizes: Vec<usize>,
    ids: HashMap<Key, Id>,
    root: Vec<Id>,
    // Never add an edge between already connected nodes. Explanation
    // paths are unique even after path compression in the class index.
    pub(super) edges: Vec<Vec<(Id, Reason)>>,
}

impl Graph {
    fn root(&mut self, mut id: Id, meter: &mut Meter<'_>) -> Attempt<Id> {
        while self.root[id] != id {
            meter.visit(1)?;
            self.root[id] = self.root[self.root[id]];
            id = self.root[id];
        }
        Ok(id)
    }

    pub(super) fn connected(
        &mut self,
        left: Id,
        right: Id,
        meter: &mut Meter<'_>,
    ) -> Attempt<bool> {
        Ok(self.root(left, meter)? == self.root(right, meter)?)
    }

    pub(super) fn merge(
        &mut self,
        left: Id,
        right: Id,
        reason: Reason,
        meter: &mut Meter<'_>,
    ) -> Attempt<bool> {
        let a = self.root(left, meter)?;
        let b = self.root(right, meter)?;
        if a == b {
            return Ok(false);
        }
        self.root[a.max(b)] = a.min(b);
        self.edges[left].push((right, reason));
        self.edges[right].push((left, reason.reversed()));
        Ok(true)
    }

    pub(super) fn add(
        &mut self,
        t: &FoTerm,
        bindings: &Bindings,
        meter: &mut Meter<'_>,
    ) -> Attempt<Id> {
        meter.visit(1)?;
        let (head, args) = match t {
            FoTerm::Var(v) => {
                return bindings
                    .binary_search_by_key(v, |(key, _)| *key)
                    .map(|idx| bindings[idx].1)
                    .map_err(|_| Miss::Unsupported)
            }
            FoTerm::App(f, args) => (*f, args),
        };
        let mut kids = Vec::with_capacity(args.len());
        let mut size = 1;
        for arg in args {
            let child = self.add(arg, bindings, meter)?;
            size += self.sizes[child];
            if size > MAX_SIZE {
                return Err(Miss::Oversize);
            }
            kids.push(child);
        }
        let key = Key(head, kids);
        if let Some(&id) = self.ids.get(&key) {
            return Ok(id);
        }
        let id = self.nodes.len();
        if id >= meter.node_limit {
            return Err(Miss::Capacity);
        }
        self.nodes.push(key.clone());
        self.sizes.push(size);
        self.ids.insert(key, id);
        self.root.push(id);
        self.edges.push(Vec::new());
        Ok(id)
    }

    // An oversized substitution must not seed unrelated subterms in later
    // rounds. No equivalence classes change until both terms are present.
    pub(super) fn instantiate(
        &mut self,
        slot: usize,
        left: &FoTerm,
        right: &FoTerm,
        bindings: &Bindings,
        meter: &mut Meter<'_>,
    ) -> Attempt<bool> {
        let checkpoint = self.nodes.len();
        let terms = self
            .add(left, bindings, meter)
            .and_then(|l| self.add(right, bindings, meter).map(|r| (l, r)));
        match terms {
            Ok((l, r)) => self.merge(l, r, Reason::input(slot), meter),
            Err(error) => {
                for key in self.nodes.drain(checkpoint..) {
                    self.ids.remove(&key);
                }
                self.edges.truncate(checkpoint);
                self.root.truncate(checkpoint);
                self.sizes.truncate(checkpoint);
                Err(error)
            }
        }
    }

    pub(super) fn term(&self, id: Id) -> FoTerm {
        let Key(head, kids) = &self.nodes[id];
        FoTerm::App(*head, kids.iter().map(|&i| self.term(i)).collect())
    }

    // A merge invalidates signatures of parents already scanned. Publish
    // the index only after a whole pass without a merge. Traversal order
    // and the oldest representative are independent of hash table order.
    pub(super) fn rebuild(&mut self, meter: &mut Meter<'_>) -> Attempt<Classes> {
        let mut signatures = HashMap::new();
        loop {
            let mut changed = false;
            signatures.clear();
            let mut view = Classes::default();
            // Unions always link a later representative to an earlier one.
            // The parent's entry is therefore final when we reach its child.
            // Compress once per node instead of chasing a chain for every
            // occurrence of a popular argument and every old merge edge.
            meter.visit(self.root.len())?;
            for i in 0..self.root.len() {
                self.root[i] = self.root[self.root[i]];
                if self.root[i] == i {
                    view.roots.push(i);
                }
            }
            for i in 0..self.nodes.len() {
                meter.visit(1 + self.nodes[i].1.len())?;
                let Key(head, mut args) = self.nodes[i].clone();
                for arg in &mut args {
                    // The signature visit pays for the direct lookup.
                    // Follow (and bill) only links added since compression,
                    // so parents can see a child's merge in this very scan.
                    *arg = self.root(self.root[*arg], meter)?;
                }
                let key = Key(head, args);
                if let Some(&old) = signatures.get(&key) {
                    // A union during this scan can leave two different
                    // representatives for the same class until the next
                    // scan. Equal representatives already imply equality.
                    if self.root[old] != self.root[i] {
                        changed |= self.merge(old, i, Reason::Congruence, meter)?;
                    }
                } else {
                    view.add(self.root[i], key.clone());
                    signatures.insert(key, i);
                }
            }
            if !changed {
                return Ok(view);
            }
        }
    }
}

#[derive(Default)]
pub(super) struct Classes {
    pub(super) roots: Vec<Id>,
    pub(super) by_head: HashMap<SymId, Vec<Id>>,
    pub(super) applications: HashMap<(Id, SymId), Vec<Vec<Id>>>,
}
impl Classes {
    fn add(&mut self, class: Id, Key(head, args): Key) {
        let apps = self.applications.entry((class, head)).or_default();
        if apps.is_empty() {
            self.by_head.entry(head).or_default().push(class);
        }
        apps.push(args);
    }
}
