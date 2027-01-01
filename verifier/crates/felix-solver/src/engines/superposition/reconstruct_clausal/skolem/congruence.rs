//! Test whether ready equalities justify attempting an early congruence proof.

use felix_core::CanonicalTerm;
use felix_kernel::ProofContext;
use std::collections::BTreeMap;

/// Fast pure-term congruence check (zero kernel proof construction!) to test whether the
/// ground positive unit equalities in `state.ctx` + ready `topo` nodes can actually equate
/// every pair `(peer_args_c[i], cur_args_c[i])` before paying speculative hoisting costs!
pub(super) fn pure_cc_equates_args<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    extra_eqs: &[(CanonicalTerm<G>, CanonicalTerm<G>)],
    lhs: &[CanonicalTerm<G>],
    rhs: &[CanonicalTerm<G>],
) -> bool {
    if lhs.len() != rhs.len() {
        return false;
    }
    if lhs == rhs {
        return true;
    }
    fn collect_eqs<G: Clone>(
        t: &CanonicalTerm<G>,
        depth: usize,
        out: &mut Vec<(CanonicalTerm<G>, CanonicalTerm<G>)>,
    ) {
        match t {
            CanonicalTerm::Eq(_, l, r) => out.push((l.as_ref().clone(), r.as_ref().clone())),
            CanonicalTerm::And(a, b) if depth < 8 => {
                collect_eqs(a, depth + 1, out);
                collect_eqs(b, depth + 1, out);
            }
            _ => {}
        }
    }
    let mut eqs: Vec<(CanonicalTerm<G>, CanonicalTerm<G>)> = Vec::new();
    for h in ctx.hypotheses() {
        collect_eqs(h.term(), 0, &mut eqs);
    }
    eqs.extend(extra_eqs.iter().cloned());
    if eqs.is_empty() {
        return false;
    }
    // Lightweight union-find over canonical terms (with 1-level App congruence propagation).
    let mut term_to_id: BTreeMap<CanonicalTerm<G>, usize> = BTreeMap::new();
    let mut app_children: Vec<Option<(usize, usize)>> = Vec::new();
    let mut parent: Vec<usize> = Vec::new();

    fn intern<G: Clone + Ord>(
        t: &CanonicalTerm<G>,
        term_to_id: &mut BTreeMap<CanonicalTerm<G>, usize>,
        app_children: &mut Vec<Option<(usize, usize)>>,
        parent: &mut Vec<usize>,
    ) -> usize {
        if let Some(&id) = term_to_id.get(t) {
            return id;
        }
        let ch = if let CanonicalTerm::App(f, a) = t {
            let fi = intern(f, term_to_id, app_children, parent);
            let ai = intern(a, term_to_id, app_children, parent);
            Some((fi, ai))
        } else {
            None
        };
        let id = parent.len();
        parent.push(id);
        app_children.push(ch);
        term_to_id.insert(t.clone(), id);
        id
    }
    fn find(parent: &mut [usize], mut x: usize) -> usize {
        while parent[x] != x {
            parent[x] = parent[parent[x]];
            x = parent[x];
        }
        x
    }
    fn union(parent: &mut [usize], a: usize, b: usize) -> bool {
        let ra = find(parent, a);
        let rb = find(parent, b);
        if ra != rb {
            parent[ra] = rb;
            true
        } else {
            false
        }
    }

    let mut pairs = Vec::with_capacity(lhs.len());
    for (a, b) in lhs.iter().zip(rhs.iter()) {
        let ia = intern(a, &mut term_to_id, &mut app_children, &mut parent);
        let ib = intern(b, &mut term_to_id, &mut app_children, &mut parent);
        pairs.push((ia, ib));
    }
    for (l, r) in &eqs {
        let il = intern(l, &mut term_to_id, &mut app_children, &mut parent);
        let ir = intern(r, &mut term_to_id, &mut app_children, &mut parent);
        union(&mut parent, il, ir);
    }
    // Congruence closure fixpoint (typically 1-2 iterations on small ground term sets).
    for _ in 0..8 {
        let mut changed = false;
        let mut sig: BTreeMap<(usize, usize), usize> = BTreeMap::new();
        for (id, ch) in app_children.iter().enumerate() {
            if let Some((f, a)) = *ch {
                let key = (find(&mut parent, f), find(&mut parent, a));
                if let Some(&prev) = sig.get(&key) {
                    if union(&mut parent, id, prev) {
                        changed = true;
                    }
                } else {
                    sig.insert(key, id);
                }
            }
        }
        if !changed {
            break;
        }
    }
    pairs
        .into_iter()
        .all(|(ia, ib)| find(&mut parent, ia) == find(&mut parent, ib))
}
