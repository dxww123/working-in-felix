//! Scope-local persistent union-by-size `EqualityIndex` built **strictly from supplied**
//! local `Eq(Set, l, r)` hypotheses and `Let`-aliases (`Felix.Checking.Notion`).
//!
//! Derived whole equalities (e.g. from `whole_equal(x, y) → x = y`) MUST NOT be added here,
//! preserving Haskell's whole-authority boundary (`notion-whole-derived-equality.tex`).

use std::collections::{HashMap, HashSet, VecDeque};

use felix_core::CanonicalTerm;

use crate::identity::GlobalId;

use super::formation::{FormationArena, RecipeId};

#[derive(Clone, Debug)]
struct EqEdge {
    target: usize,
    recipe: RecipeId,
    /// `true`: `recipe` proves `from = target`; `false`: `recipe` proves `target = from`.
    forward: bool,
}

/// Union-by-size equality graph over `CanonicalTerm<GlobalId>` in a single binder scope.
#[derive(Clone, Debug, Default)]
pub struct EqualityIndex {
    terms: Vec<CanonicalTerm<GlobalId>>,
    index: HashMap<CanonicalTerm<GlobalId>, usize>,
    parent: Vec<usize>,
    size: Vec<usize>,
    adj: Vec<Vec<EqEdge>>,
    /// Deduplicated undirected supplied-edge pairs so redundant shortcut edges
    /// (e.g. `x_0 = x_{1025}` added after a 1,025-hop chain) are retained for
    /// shortest-path BFS (`R14-G6-P2-5`).
    edge_pairs: HashSet<(usize, usize)>,
    /// Distinct equivalence-class member lists indexed by DSU root (maintained on union).
    members: Vec<Vec<usize>>,
}

impl EqualityIndex {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn is_empty(&self) -> bool {
        self.terms.is_empty()
    }

    fn intern(&mut self, term: &CanonicalTerm<GlobalId>) -> usize {
        if let Some(&id) = self.index.get(term) {
            return id;
        }
        let id = self.terms.len();
        self.terms.push(term.clone());
        self.index.insert(term.clone(), id);
        self.parent.push(id);
        self.size.push(1);
        self.adj.push(Vec::new());
        self.members.push(vec![id]);
        id
    }

    fn find_const(&self, mut x: usize) -> usize {
        while self.parent[x] != x {
            x = self.parent[x];
        }
        x
    }

    /// Record a supplied local equality `lhs =_Set rhs` justified by `recipe`.
    pub fn record_supplied_eq(
        &mut self,
        lhs: &CanonicalTerm<GlobalId>,
        rhs: &CanonicalTerm<GlobalId>,
        recipe: RecipeId,
    ) {
        if lhs == rhs {
            return;
        }
        let a = self.intern(lhs);
        let b = self.intern(rhs);
        let pair = if a <= b { (a, b) } else { (b, a) };
        if !self.edge_pairs.insert(pair) {
            return;
        }
        self.adj[a].push(EqEdge {
            target: b,
            recipe,
            forward: true,
        });
        self.adj[b].push(EqEdge {
            target: a,
            recipe,
            forward: false,
        });
        let ra = self.find_const(a);
        let rb = self.find_const(b);
        if ra == rb {
            return;
        }
        if self.size[ra] < self.size[rb] {
            self.parent[ra] = rb;
            self.size[rb] += self.size[ra];
            let moved = std::mem::take(&mut self.members[ra]);
            self.members[rb].extend(moved);
        } else {
            self.parent[rb] = ra;
            self.size[ra] += self.size[rb];
            let moved = std::mem::take(&mut self.members[rb]);
            self.members[ra].extend(moved);
        }
    }

    /// Fast O(α(n)) equivalence check (purely supplied edges; no congruence).
    pub fn directly_equal(
        &self,
        lhs: &CanonicalTerm<GlobalId>,
        rhs: &CanonicalTerm<GlobalId>,
    ) -> bool {
        if lhs == rhs {
            return true;
        }
        let (Some(&a), Some(&b)) = (self.index.get(lhs), self.index.get(rhs)) else {
            return false;
        };
        self.find_const(a) == self.find_const(b)
    }

    /// Return all terms in the supplied equivalence class of `term` (always including `term`
    /// itself first, or `[term]` if not mentioned in any supplied equality).
    pub fn class_terms<'a>(
        &'a self,
        term: &'a CanonicalTerm<GlobalId>,
    ) -> Vec<&'a CanonicalTerm<GlobalId>> {
        let Some(&id) = self.index.get(term) else {
            return vec![term];
        };
        let root = self.find_const(id);
        let mut out = Vec::with_capacity(self.members[root].len());
        out.push(term);
        for &m in &self.members[root] {
            if m != id {
                out.push(&self.terms[m]);
            }
        }
        out
    }

    /// Build a shortest-path equality recipe `lhs = rhs` using supplied edges only,
    /// bounded by `max_chain_len` (`limits.max_equality_chain_length = 1_024`).
    pub fn prove_direct_eq(
        &self,
        lhs: &CanonicalTerm<GlobalId>,
        rhs: &CanonicalTerm<GlobalId>,
        max_chain_len: usize,
        arena: &mut FormationArena,
    ) -> Option<RecipeId> {
        if lhs == rhs {
            return arena.eq_refl(lhs.clone());
        }
        let (&start, &goal) = (self.index.get(lhs)?, self.index.get(rhs)?);
        if self.find_const(start) != self.find_const(goal) {
            return None;
        }
        let n = self.terms.len();
        let mut prev: Vec<Option<(usize, RecipeId, bool)>> = vec![None; n];
        let mut dist: Vec<usize> = vec![usize::MAX; n];
        let mut queue = VecDeque::new();
        dist[start] = 0;
        queue.push_back(start);
        while let Some(u) = queue.pop_front() {
            if u == goal {
                break;
            }
            let d = dist[u];
            if d >= max_chain_len {
                continue;
            }
            for edge in &self.adj[u] {
                if dist[edge.target] == usize::MAX {
                    dist[edge.target] = d + 1;
                    prev[edge.target] = Some((u, edge.recipe, edge.forward));
                    queue.push_back(edge.target);
                }
            }
        }
        if dist[goal] == usize::MAX {
            return None;
        }
        let mut steps: Vec<(RecipeId, bool)> = Vec::with_capacity(dist[goal]);
        let mut cur = goal;
        while cur != start {
            let (p, recipe, forward) = prev[cur]?;
            steps.push((recipe, forward));
            cur = p;
        }
        steps.reverse();
        let mut acc: Option<RecipeId> = None;
        for (recipe, forward) in steps {
            let step_r = if forward {
                recipe
            } else {
                arena.eq_sym(recipe)?
            };
            acc = Some(match acc {
                None => step_r,
                Some(prev_r) => arena.eq_trans(prev_r, step_r)?,
            });
        }
        acc
    }

    /// Shift all terms when entering an extended binder context (`shift_canonical(1, 0, t)`).
    /// Note: callers rebuild `EqualityIndex` in new hypothesis/binder scopes directly from
    /// the child `ProofContext`'s supplied hypotheses so `RecipeId`s stay valid in the child arena.
    pub fn len(&self) -> usize {
        self.terms.len()
    }
}
