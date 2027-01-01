//! Branch-local equality & congruence-closure engine over shallow `TermId` handles
//! (`Felix.Checking.Obvious.Equality`).
//!
//! Zero `BuiltProof` allocations occur during search: edges carry only compact `reason: R`
//! IDs. Union-find gives O(α(n)) equivalence queries and O(|apps|) signature-table congruence
//! discovery; BFS builds shortest proof paths on demand, and product-state BFS
//! `(TermId, has_canonical)` with lazy alternate edges enforces `MustUseCanonicalDefinition`.

use std::collections::{HashMap, HashSet, VecDeque};

use super::search::{Catalogue, FormulaId, TermId};
use super::{ObviousError, ObviousLimit};

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum EqualityDirection {
    Forward,
    Reverse,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub struct EqualityStep<R> {
    pub reason: R,
    pub direction: EqualityDirection,
    pub is_canonical: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EqualityPath<R> {
    pub source: TermId,
    pub target: TermId,
    pub steps: Vec<EqualityStep<R>>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum EqualityClash<R> {
    /// `path` proves `lhs = rhs` while `diseq_reason` proves `¬(lhs = rhs)`.
    Disequality {
        path: EqualityPath<R>,
        diseq_reason: R,
    },
    /// `true_reason` proves `P`, `false_reason` proves `¬Q`, and `path` proves `P =_Prop Q`.
    Proposition {
        true_reason: R,
        false_reason: R,
        path: EqualityPath<R>,
    },
}

#[derive(Clone, Debug)]
pub struct CongruenceRequest<R> {
    pub left_app: TermId,
    pub right_app: TermId,
    pub fn_path: EqualityPath<R>,
    pub arg_path: EqualityPath<R>,
    pub has_canonical: bool,
}

#[derive(Clone, Copy, Debug)]
struct Neighbor<R> {
    target: TermId,
    step: EqualityStep<R>,
}

/// Branch-local proof-producing congruence-closure state over `Catalogue` `TermId`s.
#[derive(Clone, Debug)]
pub struct EqualityState<R: Copy + Eq> {
    parent: Vec<u32>,
    size: Vec<u32>,
    /// Circular singly-linked list linking members of each equivalence class for
    /// `O(min(|class|, cap))` `class_members` traversal (`R14-G7-P2-8`).
    next_in_class: Vec<u32>,
    /// Primary spanning/admission-order adjacency list.
    adj: Vec<Vec<Neighbor<R>>>,
    /// Lazy alternate edges (only allocated when an alternate canonical-supported edge arrives
    /// between two already-equivalent terms for `MustUseCanonicalDefinition`).
    alt_adj: Option<HashMap<u32, Vec<Neighbor<R>>>>,
    edge_pairs: HashSet<(u32, u32)>,
    disequalities: Vec<(TermId, TermId, R, bool)>,
    diseq_pairs: HashSet<(u32, u32)>,
    /// DSU-root-indexed disequality watch lists (merged small-to-large in O(D log D) total).
    class_diseqs: HashMap<u32, Vec<usize>>,
    /// DSU-root-indexed true proposition witnesses (at most 1 per class when `!require_canonical`).
    class_true: HashMap<u32, Vec<(TermId, FormulaId, R, bool)>>,
    /// DSU-root-indexed false proposition witnesses (at most 1 per class when `!require_canonical`).
    class_false: HashMap<u32, Vec<(TermId, FormulaId, R, bool)>>,
    true_terms: HashSet<u32>,
    false_terms: HashSet<u32>,
    congruence_pairs: HashSet<(u32, u32)>,
    /// Lazy canonical-supported congruence pairs (only allocated when `require_canonical` is true).
    canonical_congruence_pairs: Option<HashSet<(u32, u32)>>,
    /// Separate non-canonical-only congruence-closure DSU (`R18-G3-P1-1`, `R18-G3-P2-3`),
    /// maintained strictly from non-canonical equalities and non-canonical signature congruence
    /// whenever `require_canonical == true`. Blocks canonical star-representative poisoning and
    /// provides exact `O(α(n))` `has_non_canonical_path` without unmetered BFS.
    non_canon_parent: Vec<u32>,
    non_canon_size: Vec<u32>,
    pub non_canon_pending: bool,
    /// Monotonic merge counter so FO E-matching knows when new equalities appeared.
    pub merge_epoch: u64,
    pub pending_refresh: bool,
}

impl<R: Copy + Eq> Default for EqualityState<R> {
    fn default() -> Self {
        Self::new(0)
    }
}

impl<R: Copy + Eq> EqualityState<R> {
    pub fn new(initial_terms: usize) -> Self {
        let mut st = Self {
            parent: Vec::with_capacity(initial_terms),
            size: Vec::with_capacity(initial_terms),
            next_in_class: Vec::with_capacity(initial_terms),
            adj: Vec::with_capacity(initial_terms),
            alt_adj: None,
            edge_pairs: HashSet::new(),
            disequalities: Vec::new(),
            diseq_pairs: HashSet::new(),
            class_diseqs: HashMap::new(),
            class_true: HashMap::new(),
            class_false: HashMap::new(),
            true_terms: HashSet::new(),
            false_terms: HashSet::new(),
            congruence_pairs: HashSet::new(),
            canonical_congruence_pairs: None,
            non_canon_parent: Vec::new(),
            non_canon_size: Vec::new(),
            non_canon_pending: false,
            merge_epoch: 0,
            pending_refresh: false,
        };
        st.ensure_capacity(initial_terms);
        st
    }

    /// Grow DSU & adjacency arrays cleanly when `Catalogue` admits new terms (e.g. from E-matching
    /// or `resume_refutation_with_input`).
    pub fn ensure_capacity(&mut self, term_count: usize) {
        let cur = self.parent.len();
        if term_count <= cur {
            return;
        }
        self.parent.reserve(term_count - cur);
        self.size.reserve(term_count - cur);
        self.next_in_class.reserve(term_count - cur);
        self.adj.reserve(term_count - cur);
        for i in cur..term_count {
            self.parent.push(i as u32);
            self.size.push(1);
            self.next_in_class.push(i as u32);
            self.adj.push(Vec::new());
        }
        if self.merge_epoch > 0 {
            self.pending_refresh = true;
        }
        if !self.non_canon_parent.is_empty() {
            self.ensure_non_canon_capacity(term_count);
            self.non_canon_pending = true;
        }
    }

    fn ensure_non_canon_capacity(&mut self, term_count: usize) {
        let cur = self.non_canon_parent.len();
        if term_count <= cur {
            return;
        }
        self.non_canon_parent.reserve(term_count - cur);
        self.non_canon_size.reserve(term_count - cur);
        for i in cur..term_count {
            self.non_canon_parent.push(i as u32);
            self.non_canon_size.push(1);
        }
    }

    #[inline]
    fn nc_find_const(&self, id: TermId) -> TermId {
        let mut x = id.0 as usize;
        if x >= self.non_canon_parent.len() {
            return id;
        }
        while self.non_canon_parent[x] as usize != x {
            x = self.non_canon_parent[x] as usize;
        }
        TermId(x as u32)
    }

    #[inline]
    fn nc_union(&mut self, a: TermId, b: TermId) -> bool {
        let ra = self.nc_find_const(a).0 as usize;
        let rb = self.nc_find_const(b).0 as usize;
        if ra == rb {
            return false;
        }
        if self.non_canon_size[ra] < self.non_canon_size[rb] {
            self.non_canon_parent[ra] = rb as u32;
            self.non_canon_size[rb] += self.non_canon_size[ra];
        } else {
            self.non_canon_parent[rb] = ra as u32;
            self.non_canon_size[ra] += self.non_canon_size[rb];
        }
        self.non_canon_pending = true;
        true
    }

    /// True iff `a` and `b` are equivalent under purely non-canonical equalities and
    /// non-canonical congruence closure (`O(α(n))`, `R18-G3-P1-1`, `R18-G3-P2-3`).
    #[inline]
    pub fn are_non_canonically_equal(&self, a: TermId, b: TermId) -> bool {
        a == b || self.nc_find_const(a) == self.nc_find_const(b)
    }

    /// Close `non_canon_parent` under purely non-canonical signature congruence (metered by
    /// `work`), completely independent of canonical `rep_app` selection (`R18-G3-P1-1`).
    pub fn refresh_non_canonical_congruence(
        &mut self,
        catalogue: &Catalogue,
        work: &mut usize,
    ) -> Result<(), ObviousError> {
        if !self.non_canon_pending {
            return Ok(());
        }
        self.ensure_non_canon_capacity(catalogue.term_count());
        let apps = catalogue.app_terms();
        if apps.is_empty() {
            self.non_canon_pending = false;
            return Ok(());
        }
        let mut sig_table: HashMap<(u32, u32), TermId> = HashMap::with_capacity(apps.len());
        loop {
            sig_table.clear();
            let mut merged_any = false;
            for &(app_id, fn_id, arg_id) in apps {
                if *work == 0 {
                    return Err(ObviousError::ResourceExhausted(
                        ObviousLimit::RefutationWorkLimit,
                    ));
                }
                *work -= 1;
                let sig = (self.nc_find_const(fn_id).0, self.nc_find_const(arg_id).0);
                if let Some(&rep_app) = sig_table.get(&sig) {
                    if self.nc_union(rep_app, app_id) {
                        merged_any = true;
                    }
                } else {
                    sig_table.insert(sig, app_id);
                }
            }
            if !merged_any {
                break;
            }
        }
        self.non_canon_pending = false;
        Ok(())
    }

    #[inline]
    pub fn find_const(&self, id: TermId) -> TermId {
        let mut x = id.0 as usize;
        if x >= self.parent.len() {
            return id;
        }
        while self.parent[x] as usize != x {
            x = self.parent[x] as usize;
        }
        TermId(x as u32)
    }

    #[inline]
    pub fn are_equal(&self, a: TermId, b: TermId) -> bool {
        a == b || self.find_const(a) == self.find_const(b)
    }

    #[inline]
    fn ordered(a: TermId, b: TermId) -> (u32, u32) {
        if a.0 <= b.0 {
            (a.0, b.0)
        } else {
            (b.0, a.0)
        }
    }

    /// Record equality `lhs = rhs` justified by `reason`. Returns `Ok(Some(clash))` immediately
    /// if a disequality or opposite-polarity proposition clash is triggered (respecting
    /// `require_canonical` when looking for a canonical-supported clash!).
    #[allow(clippy::too_many_arguments)]
    pub fn record_equality(
        &mut self,
        lhs: TermId,
        rhs: TermId,
        reason: R,
        is_canonical: bool,
        require_canonical: bool,
        work: &mut usize,
    ) -> Result<Option<EqualityClash<R>>, ObviousError> {
        if *work == 0 {
            return Err(ObviousError::ResourceExhausted(
                ObviousLimit::RefutationWorkLimit,
            ));
        }
        *work -= 1;
        let need = (lhs.0.max(rhs.0) as usize) + 1;
        self.ensure_capacity(need);
        if lhs == rhs {
            // Never record canonical self-loops `c = c`: they allow non-simple
            // canonical-definition evidence laundering (`R14-G3-F1`).
            return Ok(None);
        }
        if require_canonical && !is_canonical {
            self.ensure_non_canon_capacity(need);
            let _ = self.nc_union(lhs, rhs);
        }
        let ra = self.find_const(lhs).0 as usize;
        let rb = self.find_const(rhs).0 as usize;
        let pair = Self::ordered(lhs, rhs);
        if ra == rb {
            // Already equivalent; retain alternate canonical edge when tracking canonical support!
            if is_canonical && require_canonical {
                let alt = self.alt_adj.get_or_insert_with(HashMap::new);
                let already_canon = alt
                    .get(&lhs.0)
                    .is_some_and(|v| v.iter().any(|n| n.target == rhs && n.step.is_canonical))
                    || self.adj[lhs.0 as usize]
                        .iter()
                        .any(|n| n.target == rhs && n.step.is_canonical);
                if !already_canon {
                    alt.entry(lhs.0).or_default().push(Neighbor {
                        target: rhs,
                        step: EqualityStep {
                            reason,
                            direction: EqualityDirection::Forward,
                            is_canonical: true,
                        },
                    });
                    alt.entry(rhs.0).or_default().push(Neighbor {
                        target: lhs,
                        step: EqualityStep {
                            reason,
                            direction: EqualityDirection::Reverse,
                            is_canonical: true,
                        },
                    });
                    self.pending_refresh = true;
                    return self.check_class_clashes(ra as u32, require_canonical, work);
                }
            }
            return Ok(None);
        }
        self.edge_pairs.insert(pair);
        self.adj[lhs.0 as usize].push(Neighbor {
            target: rhs,
            step: EqualityStep {
                reason,
                direction: EqualityDirection::Forward,
                is_canonical,
            },
        });
        self.adj[rhs.0 as usize].push(Neighbor {
            target: lhs,
            step: EqualityStep {
                reason,
                direction: EqualityDirection::Reverse,
                is_canonical,
            },
        });
        let (small, big) = if self.size[ra] < self.size[rb] {
            self.parent[ra] = rb as u32;
            self.size[rb] += self.size[ra];
            (ra as u32, rb as u32)
        } else {
            self.parent[rb] = ra as u32;
            self.size[ra] += self.size[rb];
            (rb as u32, ra as u32)
        };
        self.next_in_class.swap(ra, rb);
        self.merge_epoch += 1;
        self.pending_refresh = true;
        self.merge_class_watchers_and_check(small, big, require_canonical, work)
    }

    /// Record disequality `lhs ≠ rhs` justified by `reason`.
    pub fn record_disequality(
        &mut self,
        lhs: TermId,
        rhs: TermId,
        reason: R,
        is_canonical: bool,
        require_canonical: bool,
        work: &mut usize,
    ) -> Result<Option<EqualityClash<R>>, ObviousError> {
        if *work == 0 {
            return Err(ObviousError::ResourceExhausted(
                ObviousLimit::RefutationWorkLimit,
            ));
        }
        *work -= 1;
        let need = (lhs.0.max(rhs.0) as usize) + 1;
        self.ensure_capacity(need);
        let pair = Self::ordered(lhs, rhs);
        let rl = self.find_const(lhs).0;
        let rr = self.find_const(rhs).0;
        if self.diseq_pairs.insert(pair) || (is_canonical && require_canonical) {
            let di = self.disequalities.len();
            self.disequalities.push((lhs, rhs, reason, is_canonical));
            self.class_diseqs.entry(rl).or_default().push(di);
            if rr != rl {
                self.class_diseqs.entry(rr).or_default().push(di);
            }
        }
        if rl == rr {
            let need_edge_canon = require_canonical && !is_canonical;
            let path = if need_edge_canon {
                self.equality_supported_path(lhs, rhs, work)?
            } else {
                self.equality_path(lhs, rhs, work)?
            };
            if let Some(p) = path {
                return Ok(Some(EqualityClash::Disequality {
                    path: p,
                    diseq_reason: reason,
                }));
            }
        }
        Ok(None)
    }

    /// Record a signed proposition witness (`positive == true`: `term` is True; `false`: False).
    #[allow(clippy::too_many_arguments)]
    pub fn record_polarity(
        &mut self,
        term: TermId,
        formula: FormulaId,
        positive: bool,
        reason: R,
        is_canonical: bool,
        require_canonical: bool,
        work: &mut usize,
    ) -> Result<Option<EqualityClash<R>>, ObviousError> {
        if *work == 0 {
            return Err(ObviousError::ResourceExhausted(
                ObviousLimit::RefutationWorkLimit,
            ));
        }
        *work -= 1;
        self.ensure_capacity((term.0 as usize) + 1);
        let root = self.find_const(term).0;
        if positive {
            if self.true_terms.insert(term.0) || (is_canonical && require_canonical) {
                let bucket = self.class_true.entry(root).or_default();
                if require_canonical || bucket.is_empty() {
                    bucket.push((term, formula, reason, is_canonical));
                }
            }
            if let Some(opp) = self.class_false.get(&root) {
                for &(ft, _, fr, fc) in opp {
                    if *work == 0 {
                        return Err(ObviousError::ResourceExhausted(
                            ObviousLimit::RefutationWorkLimit,
                        ));
                    }
                    *work -= 1;
                    let need_canon = require_canonical && !is_canonical && !fc;
                    let path = if need_canon {
                        self.equality_supported_path(term, ft, work)?
                    } else {
                        self.equality_path(term, ft, work)?
                    };
                    if let Some(p) = path {
                        return Ok(Some(EqualityClash::Proposition {
                            true_reason: reason,
                            false_reason: fr,
                            path: p,
                        }));
                    }
                }
            }
        } else {
            if self.false_terms.insert(term.0) || (is_canonical && require_canonical) {
                let bucket = self.class_false.entry(root).or_default();
                if require_canonical || bucket.is_empty() {
                    bucket.push((term, formula, reason, is_canonical));
                }
            }
            if let Some(opp) = self.class_true.get(&root) {
                for &(tt, _, tr, tc) in opp {
                    if *work == 0 {
                        return Err(ObviousError::ResourceExhausted(
                            ObviousLimit::RefutationWorkLimit,
                        ));
                    }
                    *work -= 1;
                    let need_canon = require_canonical && !is_canonical && !tc;
                    let path = if need_canon {
                        self.equality_supported_path(tt, term, work)?
                    } else {
                        self.equality_path(tt, term, work)?
                    };
                    if let Some(p) = path {
                        return Ok(Some(EqualityClash::Proposition {
                            true_reason: tr,
                            false_reason: reason,
                            path: p,
                        }));
                    }
                }
            }
        }
        Ok(None)
    }

    /// Merge DSU-root-indexed disequality and polarity watchers from `small` into `big`
    /// using small-to-large list moves (`O(D log D)` total disequality checks and `O(1)`
    /// amortized polarity checks when `!require_canonical`, strictly metered via `*work`).
    fn merge_class_watchers_and_check(
        &mut self,
        small: u32,
        big: u32,
        require_canonical: bool,
        work: &mut usize,
    ) -> Result<Option<EqualityClash<R>>, ObviousError> {
        let mut d_small = self.class_diseqs.remove(&small);
        if let Some(ref mut ds) = d_small {
            let mut d_big = self.class_diseqs.remove(&big).unwrap_or_default();
            let (shorter, longer) = if ds.len() <= d_big.len() {
                (ds.as_slice(), &mut d_big)
            } else {
                (d_big.as_slice(), ds)
            };
            let mut found_clash = None;
            let mut err_out: Option<ObviousError> = None;
            for &di in shorter {
                if *work == 0 {
                    err_out = Some(ObviousError::ResourceExhausted(
                        ObviousLimit::RefutationWorkLimit,
                    ));
                    break;
                }
                *work -= 1;
                let (lhs, rhs, dr, dc) = self.disequalities[di];
                if self.find_const(lhs) == self.find_const(rhs) {
                    let need_canon = require_canonical && !dc;
                    let path_res = if need_canon {
                        self.equality_supported_path(lhs, rhs, work)
                    } else {
                        self.equality_path(lhs, rhs, work)
                    };
                    match path_res {
                        Ok(Some(p)) => {
                            found_clash = Some(EqualityClash::Disequality {
                                path: p,
                                diseq_reason: dr,
                            });
                            break;
                        }
                        Ok(None) => {}
                        Err(e) => {
                            err_out = Some(e);
                            break;
                        }
                    }
                }
            }
            if let Some(err) = err_out {
                // Restore removed watcher lists before propagating work limit (`R15-G3-P3-1`).
                longer.extend_from_slice(shorter);
                self.class_diseqs.insert(big, std::mem::take(longer));
                return Err(err);
            }
            if found_clash.is_some() {
                // Keep watcher maps consistent before returning clash.
                longer.extend_from_slice(shorter);
                self.class_diseqs.insert(big, std::mem::take(longer));
                return Ok(found_clash);
            }
            longer.reserve(shorter.len());
            for &di in shorter {
                let (lhs, rhs, _, _) = self.disequalities[di];
                // Retain only still-active (or canonical-pending) disequalities.
                if self.find_const(lhs) != self.find_const(rhs)
                    || (require_canonical && !longer.contains(&di))
                {
                    longer.push(di);
                }
            }
            self.class_diseqs.insert(big, std::mem::take(longer));
        }

        let t_small = self.class_true.remove(&small);
        let f_small = self.class_false.remove(&small);
        let mut prop_clash = None;
        let mut prop_err: Option<ObviousError> = None;
        if let (Some(ref ts), Some(fb)) = (&t_small, self.class_false.get(&big)) {
            'outer_tf: for &(tt, _, tr, tc) in ts {
                for &(ft, _, fr, fc) in fb {
                    if *work == 0 {
                        prop_err = Some(ObviousError::ResourceExhausted(
                            ObviousLimit::RefutationWorkLimit,
                        ));
                        break 'outer_tf;
                    }
                    *work -= 1;
                    let need_canon = require_canonical && !tc && !fc;
                    let path_res = if need_canon {
                        self.equality_supported_path(tt, ft, work)
                    } else {
                        self.equality_path(tt, ft, work)
                    };
                    match path_res {
                        Ok(Some(p)) => {
                            prop_clash = Some(EqualityClash::Proposition {
                                true_reason: tr,
                                false_reason: fr,
                                path: p,
                            });
                            break 'outer_tf;
                        }
                        Ok(None) => {}
                        Err(e) => {
                            prop_err = Some(e);
                            break 'outer_tf;
                        }
                    }
                }
            }
        }
        if prop_clash.is_none() && prop_err.is_none() {
            if let (Some(tb), Some(ref fs)) = (self.class_true.get(&big), &f_small) {
                'outer_ft: for &(tt, _, tr, tc) in tb {
                    for &(ft, _, fr, fc) in fs {
                        if *work == 0 {
                            prop_err = Some(ObviousError::ResourceExhausted(
                                ObviousLimit::RefutationWorkLimit,
                            ));
                            break 'outer_ft;
                        }
                        *work -= 1;
                        let need_canon = require_canonical && !tc && !fc;
                        let path_res = if need_canon {
                            self.equality_supported_path(tt, ft, work)
                        } else {
                            self.equality_path(tt, ft, work)
                        };
                        match path_res {
                            Ok(Some(p)) => {
                                prop_clash = Some(EqualityClash::Proposition {
                                    true_reason: tr,
                                    false_reason: fr,
                                    path: p,
                                });
                                break 'outer_ft;
                            }
                            Ok(None) => {}
                            Err(e) => {
                                prop_err = Some(e);
                                break 'outer_ft;
                            }
                        }
                    }
                }
            }
        }
        if let Some(err) = prop_err {
            // Re-insert removed proposition watchers on work-limit exit (`R15-G3-P3-1`).
            if let Some(ts) = t_small {
                self.class_true.entry(big).or_default().extend(ts);
            }
            if let Some(fs) = f_small {
                self.class_false.entry(big).or_default().extend(fs);
            }
            return Err(err);
        }
        if let Some(mut ts) = t_small {
            let entry = self.class_true.entry(big).or_default();
            if require_canonical {
                if ts.len() > entry.len() {
                    std::mem::swap(entry, &mut ts);
                }
                entry.extend(ts);
            } else if entry.is_empty() {
                if let Some(first) = ts.into_iter().next() {
                    entry.push(first);
                }
            }
        }
        if let Some(mut fs) = f_small {
            let entry = self.class_false.entry(big).or_default();
            if require_canonical {
                if fs.len() > entry.len() {
                    std::mem::swap(entry, &mut fs);
                }
                entry.extend(fs);
            } else if entry.is_empty() {
                if let Some(first) = fs.into_iter().next() {
                    entry.push(first);
                }
            }
        }
        Ok(prop_clash)
    }

    /// Re-check clashes inside a single equivalence class `root` after inserting an
    /// alternate canonical-supported edge (`ra == rb && is_canonical && require_canonical`).
    fn check_class_clashes(
        &self,
        root: u32,
        require_canonical: bool,
        work: &mut usize,
    ) -> Result<Option<EqualityClash<R>>, ObviousError> {
        if let Some(ds) = self.class_diseqs.get(&root) {
            for &di in ds {
                if *work == 0 {
                    return Err(ObviousError::ResourceExhausted(
                        ObviousLimit::RefutationWorkLimit,
                    ));
                }
                *work -= 1;
                let (lhs, rhs, dr, dc) = self.disequalities[di];
                if self.find_const(lhs) == self.find_const(rhs) {
                    let need_canon = require_canonical && !dc;
                    let path = if need_canon {
                        self.equality_supported_path(lhs, rhs, work)?
                    } else {
                        self.equality_path(lhs, rhs, work)?
                    };
                    if let Some(p) = path {
                        return Ok(Some(EqualityClash::Disequality {
                            path: p,
                            diseq_reason: dr,
                        }));
                    }
                }
            }
        }
        if let (Some(ts), Some(fs)) = (self.class_true.get(&root), self.class_false.get(&root)) {
            for &(tt, _, tr, tc) in ts {
                for &(ft, _, fr, fc) in fs {
                    if *work == 0 {
                        return Err(ObviousError::ResourceExhausted(
                            ObviousLimit::RefutationWorkLimit,
                        ));
                    }
                    *work -= 1;
                    let need_canon = require_canonical && !tc && !fc;
                    let path = if need_canon {
                        self.equality_supported_path(tt, ft, work)?
                    } else {
                        self.equality_path(tt, ft, work)?
                    };
                    if let Some(p) = path {
                        return Ok(Some(EqualityClash::Proposition {
                            true_reason: tr,
                            false_reason: fr,
                            path: p,
                        }));
                    }
                }
            }
        }
        Ok(None)
    }

    /// Shortest-path BFS `source = target` over primary adjacency edges.
    pub fn equality_path(
        &self,
        source: TermId,
        target: TermId,
        work: &mut usize,
    ) -> Result<Option<EqualityPath<R>>, ObviousError> {
        if source == target {
            return Ok(Some(EqualityPath {
                source,
                target,
                steps: Vec::new(),
            }));
        }
        if !self.are_equal(source, target) {
            return Ok(None);
        }
        let mut prev: HashMap<u32, (u32, EqualityStep<R>)> = HashMap::new();
        let mut queue = VecDeque::new();
        let mut visited: HashSet<u32> = HashSet::new();
        visited.insert(source.0);
        queue.push_back(source.0);
        let mut found = false;
        while let Some(u) = queue.pop_front() {
            if u == target.0 {
                found = true;
                break;
            }
            for nb in &self.adj[u as usize] {
                if *work == 0 {
                    return Err(ObviousError::ResourceExhausted(
                        ObviousLimit::RefutationWorkLimit,
                    ));
                }
                *work -= 1;
                if visited.insert(nb.target.0) {
                    prev.insert(nb.target.0, (u, nb.step));
                    queue.push_back(nb.target.0);
                }
            }
        }
        if !found {
            return Ok(None);
        }
        let mut steps = Vec::new();
        let mut cur = target.0;
        while cur != source.0 {
            let (p, st) = prev[&cur];
            steps.push(st);
            cur = p;
        }
        steps.reverse();
        Ok(Some(EqualityPath {
            source,
            target,
            steps,
        }))
    }

    /// Product-state BFS `(TermId, has_canonical: bool)` finding a proof path `source = target`
    /// that traverses **at least one** canonical-definition-supported edge (`Obvious/Equality.hs`
    /// `equalitySupportedPath`), consulting `alt_adj` lazily!
    pub fn equality_supported_path(
        &self,
        source: TermId,
        target: TermId,
        work: &mut usize,
    ) -> Result<Option<EqualityPath<R>>, ObviousError> {
        // Never accept a trivial reflexive round-trip bounce `t = z = t` through an unused
        // canonical local definition (`R13-G6-B38`: `Let z = ∅. ∅ = ∅ by definition.`).
        if source == target || !self.are_equal(source, target) {
            return Ok(None);
        }
        type SupportState = (u32, bool);
        let mut prev: HashMap<SupportState, (SupportState, EqualityStep<R>)> = HashMap::new();
        let mut visited: HashSet<(u32, bool)> = HashSet::new();
        let mut queue = VecDeque::new();
        visited.insert((source.0, false));
        queue.push_back((source.0, false));
        let mut found = false;
        while let Some((u, has_c)) = queue.pop_front() {
            if u == target.0 && has_c {
                found = true;
                break;
            }
            let primary = self.adj.get(u as usize).map(Vec::as_slice).unwrap_or(&[]);
            let extras = self
                .alt_adj
                .as_ref()
                .and_then(|m| m.get(&u))
                .map(Vec::as_slice)
                .unwrap_or(&[]);
            for nb in primary.iter().chain(extras.iter()) {
                if *work == 0 {
                    return Err(ObviousError::ResourceExhausted(
                        ObviousLimit::RefutationWorkLimit,
                    ));
                }
                *work -= 1;
                if nb.target.0 == u {
                    continue;
                }
                let next_has_c = has_c || nb.step.is_canonical;
                let nxt = (nb.target.0, next_has_c);
                if visited.contains(&nxt) {
                    continue;
                }
                // Enforce a simple (vertex-disjoint) path whenever entering or traversing the
                // canonical layer so non-reflexive queries `x = ∅` cannot bounce through an
                // unused canonical detour `x -> ∅ -> z -> ∅` (`R14-G3-F1`).
                if next_has_c {
                    let mut revisits = false;
                    let mut anc = (u, has_c);
                    loop {
                        if anc.0 == nb.target.0 {
                            revisits = true;
                            break;
                        }
                        if anc == (source.0, false) {
                            break;
                        }
                        if *work == 0 {
                            return Err(ObviousError::ResourceExhausted(
                                ObviousLimit::RefutationWorkLimit,
                            ));
                        }
                        *work -= 1;
                        anc = prev[&anc].0;
                    }
                    if revisits {
                        continue;
                    }
                }
                visited.insert(nxt);
                prev.insert(nxt, ((u, has_c), nb.step));
                queue.push_back(nxt);
            }
        }
        if !found {
            return Ok(None);
        }
        let mut steps = Vec::new();
        let mut cur = (target.0, true);
        while cur != (source.0, false) {
            let (p, st) = prev[&cur];
            steps.push(st);
            cur = p;
        }
        steps.reverse();
        Ok(Some(EqualityPath {
            source,
            target,
            steps,
        }))
    }

    /// True iff `source` and `target` are already connected purely by non-canonical equalities
    /// and non-canonical congruence closure (`O(α(n))`, zero unmetered BFS, `R16-G3-P1-1`,
    /// `R18-G3-P1-1`, `R18-G3-P2-3`).
    #[inline]
    pub fn has_non_canonical_path(&self, source: TermId, target: TermId) -> bool {
        self.are_non_canonically_equal(source, target)
    }

    /// O(|apps|) signature-table congruence discovery (`refreshCongruence`):
    /// returns all newly congruent `(left_app, right_app)` application pairs whose function
    /// and argument roots match while `left_app` and `right_app` are not yet in the same class.
    pub fn refresh_congruence(
        &mut self,
        catalogue: &Catalogue,
        require_canonical: bool,
        work: &mut usize,
    ) -> Result<Vec<CongruenceRequest<R>>, ObviousError> {
        if require_canonical && self.non_canon_pending {
            self.refresh_non_canonical_congruence(catalogue, work)?;
        }
        if !self.pending_refresh {
            return Ok(Vec::new());
        }
        self.ensure_capacity(catalogue.term_count());
        self.pending_refresh = false;
        let apps = catalogue.app_terms();
        let mut sig_table: HashMap<(u32, u32), (TermId, TermId, TermId)> =
            HashMap::with_capacity(apps.len());
        let mut out = Vec::new();
        for &(app_id, fn_id, arg_id) in apps {
            if *work == 0 {
                return Err(ObviousError::ResourceExhausted(
                    ObviousLimit::RefutationWorkLimit,
                ));
            }
            *work -= 1;
            let sig = (self.find_const(fn_id).0, self.find_const(arg_id).0);
            if let Some(&(rep_app, rep_fn, rep_arg)) = sig_table.get(&sig) {
                let pair = Self::ordered(rep_app, app_id);
                if !self.are_equal(rep_app, app_id) {
                    if self.congruence_pairs.insert(pair) {
                        let canon_fn = if require_canonical && rep_fn != fn_id {
                            self.equality_supported_path(rep_fn, fn_id, work)?
                        } else {
                            None
                        };
                        let canon_arg =
                            if require_canonical && canon_fn.is_none() && rep_arg != arg_id {
                                self.equality_supported_path(rep_arg, arg_id, work)?
                            } else {
                                None
                            };
                        let fn_path = match canon_fn {
                            Some(p) => Some(p),
                            None => self.equality_path(rep_fn, fn_id, work)?,
                        };
                        let arg_path = match canon_arg {
                            Some(p) => Some(p),
                            None => self.equality_path(rep_arg, arg_id, work)?,
                        };
                        if let (Some(fn_path), Some(arg_path)) = (fn_path, arg_path) {
                            let raw_canonical = fn_path.steps.iter().any(|s| s.is_canonical)
                                || arg_path.steps.iter().any(|s| s.is_canonical);
                            let has_canonical = raw_canonical
                                && (!require_canonical
                                    || !self.are_non_canonically_equal(rep_app, app_id));
                            if has_canonical && require_canonical {
                                self.canonical_congruence_pairs
                                    .get_or_insert_with(HashSet::new)
                                    .insert(pair);
                            }
                            out.push(CongruenceRequest {
                                left_app: rep_app,
                                right_app: app_id,
                                fn_path,
                                arg_path,
                                has_canonical,
                            });
                        }
                    }
                } else if require_canonical
                    && rep_app != app_id
                    && !self.are_non_canonically_equal(rep_app, app_id)
                {
                    let already = self
                        .canonical_congruence_pairs
                        .as_ref()
                        .is_some_and(|s| s.contains(&pair));
                    if !already {
                        // Even when `rep_app` and `app_id` were already equated via non-canonical
                        // hypotheses, propagate a genuine (non-reflexive) canonical congruence edge
                        // so `MustUseCanonicalDefinition` (`by definition`) finds supported paths!
                        let canon_fn = if rep_fn != fn_id {
                            self.equality_supported_path(rep_fn, fn_id, work)?
                        } else {
                            None
                        };
                        let paths = if let Some(fp) = canon_fn {
                            self.equality_path(rep_arg, arg_id, work)?
                                .map(|ap| (fp, ap))
                        } else if rep_arg != arg_id {
                            if let Some(ap) = self.equality_supported_path(rep_arg, arg_id, work)? {
                                self.equality_path(rep_fn, fn_id, work)?.map(|fp| (fp, ap))
                            } else {
                                None
                            }
                        } else {
                            None
                        };
                        if let Some((fn_path, arg_path)) = paths {
                            self.canonical_congruence_pairs
                                .get_or_insert_with(HashSet::new)
                                .insert(pair);
                            out.push(CongruenceRequest {
                                left_app: rep_app,
                                right_app: app_id,
                                fn_path,
                                arg_path,
                                has_canonical: true,
                            });
                        }
                    }
                }
            } else {
                sig_table.insert(sig, (app_id, fn_id, arg_id));
            }
        }
        Ok(out)
    }

    /// Collect up to `cap` `TermId`s currently equivalent to `target` in `O(min(|class|, cap))`
    /// time using per-class circular links (`R14-G7-P2-8`).
    pub fn class_members(&self, target: TermId, cap: usize) -> Vec<TermId> {
        let mut out = vec![target];
        let start = target.0 as usize;
        if cap <= 1 || start >= self.next_in_class.len() {
            return out;
        }
        let mut cur = self.next_in_class[start];
        while cur != target.0 && out.len() < cap {
            out.push(TermId(cur));
            cur = self.next_in_class[cur as usize];
        }
        out
    }
}
