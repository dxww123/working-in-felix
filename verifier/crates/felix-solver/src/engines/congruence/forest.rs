//! Congruence over applications. Logical subterms stay opaque. A pair of
//! symmetric predicate lambdas can be connected by an explicit proof edge.
use super::{facts::Evidence, syntax::Syntax, *};
use std::collections::VecDeque;

mod guarded;
mod symmetry;

#[derive(Clone, Copy, Debug)]
enum PfEdge {
    Predicate {
        from: usize,
        to: usize,
    },
    /// Direct equality fact `facts[fact_idx]` proves `from = to` (or `to = from` if `flipped`).
    DirectEq {
        fact_idx: usize,
        flipped: bool,
    },
    /// Application congruence: `from = App(f1, a1)`, `to = App(f2, a2)` with `f1 == f2`, `a1 == a2`.
    Congruence {
        f1: usize,
        a1: usize,
        f2: usize,
        a2: usize,
    },
}

impl PfEdge {
    fn flip(self) -> Self {
        match self {
            Self::Predicate { from, to } => Self::Predicate { from: to, to: from },
            Self::DirectEq { fact_idx, flipped } => Self::DirectEq {
                fact_idx,
                flipped: !flipped,
            },
            Self::Congruence { f1, a1, f2, a2 } => Self::Congruence {
                f1: f2,
                a1: a2,
                f2: f1,
                a2: a1,
            },
        }
    }
}

struct CcNode<'a, G> {
    term: &'a CanonicalTerm<G>,
    app: Option<(usize, usize)>,
}

pub(super) struct CcEngine<'a, G> {
    syntax: Syntax<'a, G>,
    nodes: Vec<CcNode<'a, G>>,
    uf_parent: Vec<usize>,
    // Each class forms a circular list. Union splices two lists in O(1)
    // and singletons need no separate heap allocation.
    next_member: Vec<usize>,
    class_size: Vec<usize>,
    use_list: Vec<Vec<usize>>,
    signature: HashMap<(usize, usize), usize>,
    /// Uncompressed spanning forest: `pf_parent[u] = Some((v, edge))` where `edge` justifies `u = v`.
    pf_parent: Vec<Option<(usize, PfEdge)>>,
    pending: VecDeque<(usize, usize, PfEdge)>,
}

impl<'a, G: Clone + Ord> CcEngine<'a, G> {
    pub(super) fn new() -> Self {
        Self {
            syntax: Syntax::new(),
            nodes: Vec::new(),
            uf_parent: Vec::new(),
            next_member: Vec::new(),
            class_size: Vec::new(),
            use_list: Vec::new(),
            signature: HashMap::new(),
            pf_parent: Vec::new(),
            pending: VecDeque::new(),
        }
    }

    pub(super) fn find(&mut self, mut x: usize) -> usize {
        let mut root = x;
        while self.uf_parent[root] != root {
            root = self.uf_parent[root];
        }
        while self.uf_parent[x] != root {
            let next = self.uf_parent[x];
            self.uf_parent[x] = root;
            x = next;
        }
        root
    }

    /// A structurally exact App needs no union-find entries. Sharing this
    /// interner with the main pass avoids comparing every tree to the goal.
    pub(super) fn same_application(
        &mut self,
        left: &'a CanonicalTerm<G>,
        right: &'a CanonicalTerm<G>,
        work: &mut Work<'_>,
    ) -> Search<bool> {
        Ok(self.syntax.intern(left, work)? == self.syntax.intern(right, work)?)
    }

    pub(super) fn intern(
        &mut self,
        term: &'a CanonicalTerm<G>,
        work: &mut Work<'_>,
    ) -> Search<usize> {
        let root = self.syntax.intern(term, work)?;
        if let Some(id) = self.syntax.nodes[root].active {
            return Ok(id);
        }
        let mut todo = vec![root];
        while let Some(&index) = todo.last() {
            let node = &self.syntax.nodes[index];
            let app = match node.app {
                Some((f, a)) => {
                    let Some(fid) = self.syntax.nodes[f].active else {
                        todo.push(f);
                        continue;
                    };
                    let Some(aid) = self.syntax.nodes[a].active else {
                        todo.push(a);
                        continue;
                    };
                    Some((fid, aid))
                }
                None => None,
            };
            if self.nodes.len() >= MAX_CC_NODES {
                return Err(IncompleteReason::ClauseLimit);
            }
            work.step()?;
            let id = self.nodes.len();
            self.nodes.push(CcNode {
                term: node.term,
                app,
            });
            if matches!(node.term, CanonicalTerm::Lam(..)) {
                if let Some(to) = self.syntax.symmetric_lambda(index, work)? {
                    self.pending
                        .push_back((id, to, PfEdge::Predicate { from: id, to }));
                }
            }
            self.syntax.nodes[index].active = Some(id);
            self.register(id, app);
            todo.pop();
        }
        Ok(self.syntax.nodes[root].active.expect("root was activated"))
    }

    fn register(&mut self, id: usize, app: Option<(usize, usize)>) {
        self.uf_parent.push(id);
        self.next_member.push(id);
        self.class_size.push(1);
        self.use_list.push(Vec::new());
        self.pf_parent.push(None);

        if let Some((f, a)) = app {
            let rf = self.find(f);
            let ra = self.find(a);
            self.use_list[rf].push(id);
            if ra != rf {
                self.use_list[ra].push(id);
            }
            if let Some(&existing) = self.signature.get(&(rf, ra)) {
                if let Some((ef, ea)) = self.nodes[existing].app {
                    self.pending.push_back((
                        id,
                        existing,
                        PfEdge::Congruence {
                            f1: f,
                            a1: a,
                            f2: ef,
                            a2: ea,
                        },
                    ));
                }
            } else {
                self.signature.insert((rf, ra), id);
            }
        }
    }

    pub(super) fn enqueue_eq(&mut self, u: usize, v: usize, fact_idx: usize) {
        if u != v {
            self.pending.push_back((
                u,
                v,
                PfEdge::DirectEq {
                    fact_idx,
                    flipped: false,
                },
            ));
        }
    }

    /// Re-root the uncompressed proof-forest tree containing `u` so that `u` becomes its root.
    fn reroot_pf(&mut self, u: usize) {
        let mut chain: Vec<(usize, usize, PfEdge)> = Vec::new();
        let mut cur = u;
        while let Some((parent, edge)) = self.pf_parent[cur] {
            chain.push((cur, parent, edge));
            cur = parent;
        }
        self.pf_parent[u] = None;
        for (child, parent, edge) in chain {
            // Original: `child -> parent` with `edge: child = parent`.
            // Reversed: `parent -> child` with `edge.flip(): parent = child`.
            self.pf_parent[parent] = Some((child, edge.flip()));
        }
    }

    pub(super) fn propagate(&mut self, work: &mut Work<'_>) -> Search<()> {
        while let Some((u, v, edge)) = self.pending.pop_front() {
            work.step()?;
            let ru = self.find(u);
            let rv = self.find(v);
            if ru == rv {
                continue;
            }
            let smaller = if self.class_size[ru] <= self.class_size[rv] {
                ru
            } else {
                rv
            };
            work.visit(self.class_size[smaller] + self.use_list[smaller].len())?;
            // Link `u` and `v` in the proof forest (smaller class re-rooted).
            if smaller == ru {
                self.reroot_pf(u);
                self.pf_parent[u] = Some((v, edge));
                self.merge_classes(ru, rv);
            } else {
                self.reroot_pf(v);
                self.pf_parent[v] = Some((u, edge.flip()));
                self.merge_classes(rv, ru);
            }
        }
        Ok(())
    }

    fn merge_classes(&mut self, from_rep: usize, into_rep: usize) {
        self.uf_parent[from_rep] = into_rep;
        self.next_member.swap(from_rep, into_rep);
        self.class_size[into_rep] += self.class_size[from_rep];
        self.class_size[from_rep] = 0;

        let moved_uses = std::mem::take(&mut self.use_list[from_rep]);
        for app_id in moved_uses {
            let Some((f, a)) = self.nodes[app_id].app else {
                continue;
            };
            let rf = self.find(f);
            let ra = self.find(a);
            if let Some(&existing) = self.signature.get(&(rf, ra)) {
                if existing != app_id {
                    if let Some((ef, ea)) = self.nodes[existing].app {
                        self.pending.push_back((
                            app_id,
                            existing,
                            PfEdge::Congruence {
                                f1: f,
                                a1: a,
                                f2: ef,
                                a2: ea,
                            },
                        ));
                    }
                }
            } else {
                self.signature.insert((rf, ra), app_id);
                self.use_list[into_rep].push(app_id);
            }
        }
    }

    fn path(&self, u: usize, v: usize, work: &mut Work<'_>) -> Search<Vec<PfEdge>> {
        // Collect ancestor paths to root to find LCA.
        let mut ancestors_u: HashMap<usize, usize> = HashMap::new();
        let mut path_u: Vec<(usize, usize, PfEdge)> = Vec::new();
        let mut cur = u;
        ancestors_u.insert(cur, 0);
        while let Some((p, edge)) = self.pf_parent[cur] {
            work.visit(1)?;
            path_u.push((cur, p, edge));
            cur = p;
            ancestors_u.insert(cur, path_u.len());
        }

        let mut path_v: Vec<(usize, usize, PfEdge)> = Vec::new();
        let mut cur_v = v;
        let lca_u_len = loop {
            if let Some(&len) = ancestors_u.get(&cur_v) {
                break len;
            }
            let Some((p, edge)) = self.pf_parent[cur_v] else {
                return Err(IncompleteReason::ReconstructionLimit);
            };
            work.visit(1)?;
            path_v.push((cur_v, p, edge));
            cur_v = p;
        };

        // Edges from `u` up to `lca`, then down from `lca` to `v`.
        let mut steps: Vec<PfEdge> = Vec::with_capacity(lca_u_len + path_v.len());
        for &(_, _, edge) in &path_u[..lca_u_len] {
            steps.push(edge);
        }
        for &(_, _, edge) in path_v.iter().rev() {
            steps.push(edge.flip());
        }
        Ok(steps)
    }

    /// Explicit continuations keep long explanations off the call stack.
    /// The equality memo belongs to this attempt, exactly like its imports.
    pub(super) fn explain(
        &self,
        u: usize,
        v: usize,
        evidence: &mut Evidence<'_, '_, G>,
        rec: &mut ProofReconstructor<'_, G>,
        work: &mut Work<'_>,
    ) -> Search<BuiltProof<G>> {
        enum Task {
            Explain(usize, usize),
            Save(usize, usize),
            Edge(PfEdge),
            Trans,
            Cong,
        }
        let mut todo = vec![Task::Explain(u, v)];
        let mut memo = HashMap::<(usize, usize), BuiltProof<G>>::new();
        let mut stack = Vec::<BuiltProof<G>>::new();
        while let Some(task) = todo.pop() {
            work.visit(1)?;
            match task {
                Task::Explain(l, r) => {
                    if let Some(pf) = memo.get(&(l, r)) {
                        stack.push(pf.clone());
                        continue;
                    }
                    todo.push(Task::Save(l, r));
                    if l == r {
                        let scoped = evidence
                            .ctx
                            .scoped_term(self.nodes[l].term)
                            .map_err(|_| IncompleteReason::ReconstructionLimit)?;
                        stack.push(rec.prove_refl(&scoped).map_err(|e| e.reason())?);
                    } else {
                        let steps = self.path(l, r, work)?;
                        for (i, edge) in steps.into_iter().enumerate().rev() {
                            if i > 0 {
                                todo.push(Task::Trans);
                            }
                            todo.push(Task::Edge(edge));
                        }
                    }
                }
                Task::Save(l, r) => {
                    let proof = stack.last().ok_or(IncompleteReason::ReconstructionLimit)?;
                    memo.insert((l, r), proof.clone());
                }
                Task::Edge(PfEdge::Predicate { from, to }) => {
                    work.step()?;
                    stack.push(
                        symmetry::prove(
                            evidence.ctx,
                            self.nodes[from].term,
                            self.nodes[to].term,
                            rec,
                        )
                        .map_err(|e| e.reason())?,
                    );
                }
                Task::Edge(PfEdge::DirectEq { fact_idx, flipped }) => {
                    let pf = evidence.get(fact_idx, rec)?;
                    stack.push(if flipped {
                        rec.prove_symm_in(evidence.ctx, pf)
                            .map_err(|e| e.reason())?
                    } else {
                        pf
                    });
                }
                Task::Edge(PfEdge::Congruence { f1, a1, f2, a2 }) => {
                    todo.extend([Task::Cong, Task::Explain(a1, a2), Task::Explain(f1, f2)]);
                }
                Task::Trans | Task::Cong => {
                    let right = stack.pop().ok_or(IncompleteReason::ReconstructionLimit)?;
                    let left = stack.pop().ok_or(IncompleteReason::ReconstructionLimit)?;
                    let result = if matches!(task, Task::Cong) {
                        rec.prove_cong_app(left, right)
                    } else {
                        rec.prove_trans_in(evidence.ctx, left, right)
                    };
                    stack.push(result.map_err(|e| e.reason())?);
                }
            }
        }
        stack.pop().ok_or(IncompleteReason::ReconstructionLimit)
    }
}
