//! Compact hash-consed `FormationRecipeNode` DAG arena (`Felix.Checking.Notion.Formation`).
//!
//! Search constructs lightweight `RecipeId(u32)` handles instead of eagerly building
//! kernel `BuiltProof` trees; only the single winning `ScopedRecipe` is materialized
//! through `felix-kernel` combinators.

use std::collections::HashMap;

use felix_core::{CanonicalTerm, CoreType, FrozenCheckedCore};

use crate::identity::GlobalId;

/// Shallow handle into a scope-local `FormationArena`.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct RecipeId(pub u32);

/// Compact derivation recipe node inside one binder/hypothesis scope.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub enum FormationRecipeNode {
    /// Active hypothesis `HypothesisIx(ix)` in the enclosing `ProofContext`.
    Hypothesis(usize),
    /// Closed theorem fact (indexed into `imports` table, interned into `auto_imports` ONLY on winning replay).
    Import(usize),
    ConjLeft(RecipeId),
    ConjRight(RecipeId),
    ConjIntro(RecipeId, RecipeId),
    DisjLeft(RecipeId, CanonicalTerm<GlobalId>),
    DisjRight(CanonicalTerm<GlobalId>, RecipeId),
    TruthIntro,
    EqRefl(CanonicalTerm<GlobalId>),
    EqSym(RecipeId),
    EqTrans(RecipeId, RecipeId),
    EqCongrApp(RecipeId, RecipeId),
    /// From `p_eq : A =_Prop B` and `p_a : A`, produce `B`.
    EqMp(RecipeId, RecipeId),
    /// From `p_eq : A =_Prop B` and `p_na : ¬A`, produce `¬B`.
    NotCongr(RecipeId, RecipeId),
    ForallElim(RecipeId, CanonicalTerm<GlobalId>),
    ImpElim(RecipeId, RecipeId),
    ExistsIntro {
        ex_goal: CanonicalTerm<GlobalId>,
        witness: CanonicalTerm<GlobalId>,
        body: RecipeId,
    },
    /// From `l_to_r : A → B` and `r_to_l : B → A`, produce `A =_Prop B` via `PropositionalExtensionality`.
    IffIntro(RecipeId, RecipeId),
    /// Beta/eta conversion within the shared formation `ConversionPool`.
    Convert {
        inner: RecipeId,
        target: CanonicalTerm<GlobalId>,
    },
    /// Child scope introducing `∀x:ty. body`.
    ScopedForallIntro {
        binder_ty: CoreType,
        child: usize,
    },
    /// Child scope introducing `premise → body`.
    ScopedImpIntro {
        premise: CanonicalTerm<GlobalId>,
        child: usize,
    },
}

/// Complete self-contained recipe for a goal inside one `ProofContext`.
#[derive(Clone, Debug)]
pub struct ScopedRecipe {
    pub nodes: Vec<FormationRecipeNode>,
    pub imports: Vec<FrozenCheckedCore<GlobalId>>,
    pub children: Vec<ScopedRecipe>,
    pub root: RecipeId,
}

impl Drop for ScopedRecipe {
    fn drop(&mut self) {
        if self.children.is_empty() {
            return;
        }
        let mut stack = std::mem::take(&mut self.children);
        while let Some(mut child) = stack.pop() {
            if !child.children.is_empty() {
                stack.extend(std::mem::take(&mut child.children));
            }
        }
    }
}

/// Per-scope DAG arena enforcing `max_derivation_nodes` and `max_derivation_depth`.
#[derive(Clone, Debug)]
pub struct FormationArena {
    nodes: Vec<FormationRecipeNode>,
    depths: Vec<usize>,
    dedup: HashMap<FormationRecipeNode, RecipeId>,
    imports: Vec<FrozenCheckedCore<GlobalId>>,
    import_index: HashMap<CanonicalTerm<GlobalId>, usize>,
    children: Vec<ScopedRecipe>,
    max_nodes: usize,
    max_depth: usize,
}

impl FormationArena {
    pub fn new(max_nodes: usize, max_depth: usize) -> Self {
        Self {
            nodes: Vec::with_capacity(64),
            depths: Vec::with_capacity(64),
            dedup: HashMap::with_capacity(64),
            imports: Vec::new(),
            import_index: HashMap::new(),
            children: Vec::new(),
            max_nodes,
            max_depth,
        }
    }

    #[inline]
    fn depth_of(&self, id: RecipeId) -> usize {
        self.depths[id.0 as usize]
    }

    fn push(&mut self, node: FormationRecipeNode, depth: usize) -> Option<RecipeId> {
        if let Some(&existing) = self.dedup.get(&node) {
            return Some(existing);
        }
        if depth > self.max_depth || self.nodes.len() >= self.max_nodes {
            return None;
        }
        let id = RecipeId(self.nodes.len() as u32);
        self.nodes.push(node.clone());
        self.depths.push(depth);
        self.dedup.insert(node, id);
        Some(id)
    }

    pub fn hyp(&mut self, ix: usize) -> Option<RecipeId> {
        self.push(FormationRecipeNode::Hypothesis(ix), 0)
    }

    pub fn import_fact(&mut self, fact: FrozenCheckedCore<GlobalId>) -> Option<RecipeId> {
        let imp_idx = if let Some(&idx) = self.import_index.get(fact.term()) {
            idx
        } else {
            let idx = self.imports.len();
            self.import_index.insert(fact.term().clone(), idx);
            self.imports.push(fact);
            idx
        };
        self.push(FormationRecipeNode::Import(imp_idx), 0)
    }

    pub fn truth_intro(&mut self) -> Option<RecipeId> {
        self.push(FormationRecipeNode::TruthIntro, 0)
    }

    pub fn conj_left(&mut self, r: RecipeId) -> Option<RecipeId> {
        let d = self.depth_of(r) + 1;
        self.push(FormationRecipeNode::ConjLeft(r), d)
    }

    pub fn conj_right(&mut self, r: RecipeId) -> Option<RecipeId> {
        let d = self.depth_of(r) + 1;
        self.push(FormationRecipeNode::ConjRight(r), d)
    }

    pub fn conj_intro(&mut self, l: RecipeId, r: RecipeId) -> Option<RecipeId> {
        let d = self.depth_of(l).max(self.depth_of(r)) + 1;
        self.push(FormationRecipeNode::ConjIntro(l, r), d)
    }

    pub fn disj_left(&mut self, l: RecipeId, rhs: CanonicalTerm<GlobalId>) -> Option<RecipeId> {
        let d = self.depth_of(l) + 1;
        self.push(FormationRecipeNode::DisjLeft(l, rhs), d)
    }

    pub fn disj_right(&mut self, lhs: CanonicalTerm<GlobalId>, r: RecipeId) -> Option<RecipeId> {
        let d = self.depth_of(r) + 1;
        self.push(FormationRecipeNode::DisjRight(lhs, r), d)
    }

    pub fn eq_refl(&mut self, term: CanonicalTerm<GlobalId>) -> Option<RecipeId> {
        self.push(FormationRecipeNode::EqRefl(term), 0)
    }

    pub fn eq_sym(&mut self, r: RecipeId) -> Option<RecipeId> {
        let d = self.depth_of(r) + 1;
        self.push(FormationRecipeNode::EqSym(r), d)
    }

    pub fn eq_trans(&mut self, l: RecipeId, r: RecipeId) -> Option<RecipeId> {
        let d = self.depth_of(l).max(self.depth_of(r)) + 1;
        self.push(FormationRecipeNode::EqTrans(l, r), d)
    }

    pub fn eq_congr_app(&mut self, f: RecipeId, a: RecipeId) -> Option<RecipeId> {
        let d = self.depth_of(f).max(self.depth_of(a)) + 1;
        self.push(FormationRecipeNode::EqCongrApp(f, a), d)
    }

    pub fn eq_mp(&mut self, eq_r: RecipeId, p_r: RecipeId) -> Option<RecipeId> {
        let d = self.depth_of(eq_r).max(self.depth_of(p_r)) + 1;
        self.push(FormationRecipeNode::EqMp(eq_r, p_r), d)
    }

    pub fn not_congr(&mut self, eq_r: RecipeId, not_r: RecipeId) -> Option<RecipeId> {
        let d = self.depth_of(eq_r).max(self.depth_of(not_r)) + 1;
        self.push(FormationRecipeNode::NotCongr(eq_r, not_r), d)
    }

    pub fn forall_elim(&mut self, r: RecipeId, arg: CanonicalTerm<GlobalId>) -> Option<RecipeId> {
        let d = self.depth_of(r) + 1;
        self.push(FormationRecipeNode::ForallElim(r, arg), d)
    }

    pub fn imp_elim(&mut self, f: RecipeId, a: RecipeId) -> Option<RecipeId> {
        let d = self.depth_of(f).max(self.depth_of(a)) + 1;
        self.push(FormationRecipeNode::ImpElim(f, a), d)
    }

    pub fn exists_intro(
        &mut self,
        ex_goal: CanonicalTerm<GlobalId>,
        witness: CanonicalTerm<GlobalId>,
        body: RecipeId,
    ) -> Option<RecipeId> {
        let d = self.depth_of(body) + 1;
        self.push(
            FormationRecipeNode::ExistsIntro {
                ex_goal,
                witness,
                body,
            },
            d,
        )
    }

    pub fn iff_intro(&mut self, lr: RecipeId, rl: RecipeId) -> Option<RecipeId> {
        let d = self.depth_of(lr).max(self.depth_of(rl)) + 1;
        self.push(FormationRecipeNode::IffIntro(lr, rl), d)
    }

    pub fn convert(
        &mut self,
        inner: RecipeId,
        target: CanonicalTerm<GlobalId>,
    ) -> Option<RecipeId> {
        let d = self.depth_of(inner) + 1;
        self.push(FormationRecipeNode::Convert { inner, target }, d)
    }

    pub fn scoped_forall_intro(
        &mut self,
        binder_ty: CoreType,
        child_recipe: ScopedRecipe,
    ) -> Option<RecipeId> {
        let child_idx = self.children.len();
        self.children.push(child_recipe);
        self.push(
            FormationRecipeNode::ScopedForallIntro {
                binder_ty,
                child: child_idx,
            },
            1,
        )
    }

    pub fn scoped_imp_intro(
        &mut self,
        premise: CanonicalTerm<GlobalId>,
        child_recipe: ScopedRecipe,
    ) -> Option<RecipeId> {
        let child_idx = self.children.len();
        self.children.push(child_recipe);
        self.push(
            FormationRecipeNode::ScopedImpIntro {
                premise,
                child: child_idx,
            },
            1,
        )
    }

    /// Compact the reachable subgraph rooted at `root` into a lean `ScopedRecipe`
    /// (iterative, so unreachable failed branch recipes are dropped before replay!).
    pub fn extract(mut self, root: RecipeId) -> ScopedRecipe {
        let mut reachable = vec![false; self.nodes.len()];
        let mut stack = vec![root];
        while let Some(id) = stack.pop() {
            let idx = id.0 as usize;
            if reachable[idx] {
                continue;
            }
            reachable[idx] = true;
            match &self.nodes[idx] {
                FormationRecipeNode::Hypothesis(_)
                | FormationRecipeNode::Import(_)
                | FormationRecipeNode::TruthIntro
                | FormationRecipeNode::EqRefl(_)
                | FormationRecipeNode::ScopedForallIntro { .. }
                | FormationRecipeNode::ScopedImpIntro { .. } => {}
                FormationRecipeNode::ConjLeft(a)
                | FormationRecipeNode::ConjRight(a)
                | FormationRecipeNode::DisjLeft(a, _)
                | FormationRecipeNode::DisjRight(_, a)
                | FormationRecipeNode::EqSym(a)
                | FormationRecipeNode::ForallElim(a, _)
                | FormationRecipeNode::ExistsIntro { body: a, .. }
                | FormationRecipeNode::Convert { inner: a, .. } => stack.push(*a),
                FormationRecipeNode::ConjIntro(a, b)
                | FormationRecipeNode::EqTrans(a, b)
                | FormationRecipeNode::EqCongrApp(a, b)
                | FormationRecipeNode::EqMp(a, b)
                | FormationRecipeNode::NotCongr(a, b)
                | FormationRecipeNode::ImpElim(a, b)
                | FormationRecipeNode::IffIntro(a, b) => {
                    stack.push(*a);
                    stack.push(*b);
                }
            }
        }
        let mut remap: Vec<Option<RecipeId>> = vec![None; self.nodes.len()];
        let mut import_remap: Vec<Option<usize>> = vec![None; self.imports.len()];
        let mut child_remap: Vec<Option<usize>> = vec![None; self.children.len()];
        let mut out_nodes = Vec::new();
        let mut out_imports = Vec::new();
        let mut out_children = Vec::new();
        for (idx, is_live) in reachable.into_iter().enumerate() {
            if !is_live {
                continue;
            }
            let r =
                |old: RecipeId, rm: &[Option<RecipeId>]| rm[old.0 as usize].expect("topo order");
            let new_node = match self.nodes[idx].clone() {
                n @ (FormationRecipeNode::Hypothesis(_)
                | FormationRecipeNode::TruthIntro
                | FormationRecipeNode::EqRefl(_)) => n,
                FormationRecipeNode::Import(old_i) => {
                    let ni = *import_remap[old_i].get_or_insert_with(|| {
                        let pos = out_imports.len();
                        out_imports.push(self.imports[old_i].clone());
                        pos
                    });
                    FormationRecipeNode::Import(ni)
                }
                FormationRecipeNode::ConjLeft(a) => FormationRecipeNode::ConjLeft(r(a, &remap)),
                FormationRecipeNode::ConjRight(a) => FormationRecipeNode::ConjRight(r(a, &remap)),
                FormationRecipeNode::ConjIntro(a, b) => {
                    FormationRecipeNode::ConjIntro(r(a, &remap), r(b, &remap))
                }
                FormationRecipeNode::DisjLeft(a, t) => {
                    FormationRecipeNode::DisjLeft(r(a, &remap), t)
                }
                FormationRecipeNode::DisjRight(t, a) => {
                    FormationRecipeNode::DisjRight(t, r(a, &remap))
                }
                FormationRecipeNode::EqSym(a) => FormationRecipeNode::EqSym(r(a, &remap)),
                FormationRecipeNode::EqTrans(a, b) => {
                    FormationRecipeNode::EqTrans(r(a, &remap), r(b, &remap))
                }
                FormationRecipeNode::EqCongrApp(a, b) => {
                    FormationRecipeNode::EqCongrApp(r(a, &remap), r(b, &remap))
                }
                FormationRecipeNode::EqMp(a, b) => {
                    FormationRecipeNode::EqMp(r(a, &remap), r(b, &remap))
                }
                FormationRecipeNode::NotCongr(a, b) => {
                    FormationRecipeNode::NotCongr(r(a, &remap), r(b, &remap))
                }
                FormationRecipeNode::ForallElim(a, t) => {
                    FormationRecipeNode::ForallElim(r(a, &remap), t)
                }
                FormationRecipeNode::ImpElim(a, b) => {
                    FormationRecipeNode::ImpElim(r(a, &remap), r(b, &remap))
                }
                FormationRecipeNode::ExistsIntro {
                    ex_goal,
                    witness,
                    body,
                } => FormationRecipeNode::ExistsIntro {
                    ex_goal,
                    witness,
                    body: r(body, &remap),
                },
                FormationRecipeNode::IffIntro(a, b) => {
                    FormationRecipeNode::IffIntro(r(a, &remap), r(b, &remap))
                }
                FormationRecipeNode::Convert { inner, target } => FormationRecipeNode::Convert {
                    inner: r(inner, &remap),
                    target,
                },
                FormationRecipeNode::ScopedForallIntro { binder_ty, child } => {
                    let nc = *child_remap[child].get_or_insert_with(|| {
                        let pos = out_children.len();
                        let taken = std::mem::replace(
                            &mut self.children[child],
                            ScopedRecipe {
                                nodes: Vec::new(),
                                imports: Vec::new(),
                                children: Vec::new(),
                                root: RecipeId(0),
                            },
                        );
                        out_children.push(taken);
                        pos
                    });
                    FormationRecipeNode::ScopedForallIntro {
                        binder_ty,
                        child: nc,
                    }
                }
                FormationRecipeNode::ScopedImpIntro { premise, child } => {
                    let nc = *child_remap[child].get_or_insert_with(|| {
                        let pos = out_children.len();
                        let taken = std::mem::replace(
                            &mut self.children[child],
                            ScopedRecipe {
                                nodes: Vec::new(),
                                imports: Vec::new(),
                                children: Vec::new(),
                                root: RecipeId(0),
                            },
                        );
                        out_children.push(taken);
                        pos
                    });
                    FormationRecipeNode::ScopedImpIntro { premise, child: nc }
                }
            };
            let new_id = RecipeId(out_nodes.len() as u32);
            out_nodes.push(new_node);
            remap[idx] = Some(new_id);
        }
        ScopedRecipe {
            nodes: out_nodes,
            imports: out_imports,
            children: out_children,
            root: remap[root.0 as usize].expect("root is reachable"),
        }
    }
}
