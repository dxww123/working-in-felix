//! Extensional record calculus and kernel-replayed proofs for structure schemas
//! (`Felix.Checking.Record`, `Felix.Checking.Record.Proof`,
//! `Felix.Checking.Structure.Laws`).
//!
//! Records are represented as finite functional sets of `(selector, value)`
//! ordered pairs, where each field selector is a 256-bit balanced binary tree of
//! `Empty` / `{Empty}` built with `OrderedPair`, and each field projection is
//! totalized lookup `λr. FamilyUnion(Repl(Sep(r, λe. fst(e) = s), λe. snd(e)))`.
//!
//! Every law produced here builds a genuine `KernelDerivation` that is
//! independently replayed by `felix_kernel::replay_closed_derivation`.

use felix_core::{
    CanonicalTerm, CoreIntrinsicTag, CoreType, FoundationAxiomTag, FrozenCheckedCore,
};
use felix_kernel::{
    conjunction_introduction_proof, conjunction_left_proof, conjunction_right_proof,
};
use felix_store::ContentHash;

use crate::identity::GlobalId;
use crate::kernel_helpers::{
    self as kh, apply_premises, assume, axiom, build_left_conj, cases, characteristic,
    conjunctions, convert, derive_from_premises, disjunctions, elim_left_disjunction, empty, eq_mp,
    eq_set, eq_sym, eq_trans, exists_e, exists_i, falsum_elim, fst, indexed_hyp, insert_mem_elim,
    insert_mem_head, insert_mem_tail, intro_left_disjunct, introduce_set_foralls, known, member,
    mp, neg_elim, neg_intro, ordered_pair, prop_ext, prove_bit_inequality, reflexive, repl,
    rewrite, rewrite_elem, rewrite_set, sep, set_ext, shift, shift_by, singleton, snd, specialize,
    use_import, variables, with_proof, Build, Ctx, Proof, ProofImport, Term,
};
use crate::set_construction::canonical_set_insert;

/// Stable 256-bit digest nominally identifying a record field selector by
/// `(origin_module, origin_struct, field_name)` using length-prefixed framing
/// so unrelated structures declaring the same field symbol never share a selector.
pub fn field_selector_digest(owner_module: u32, origin_struct: &str, field_name: &str) -> [u8; 32] {
    let mut buf = Vec::with_capacity(32 + origin_struct.len() + field_name.len());
    buf.extend_from_slice(b"felix-field-v2:");
    buf.extend_from_slice(&owner_module.to_be_bytes());
    buf.extend_from_slice(&(origin_struct.len() as u64).to_be_bytes());
    buf.extend_from_slice(origin_struct.as_bytes());
    buf.extend_from_slice(&(field_name.len() as u64).to_be_bytes());
    buf.extend_from_slice(field_name.as_bytes());
    ContentHash::sha256(&buf).0
}

/// Extract the 256 MSB-first bits of a digest.
pub fn digest_bits(digest: &[u8; 32]) -> Vec<bool> {
    let mut bits = Vec::with_capacity(256);
    for &byte in digest {
        for shift_idx in (0..8).rev() {
            bits.push(((byte >> shift_idx) & 1) != 0);
        }
    }
    bits
}

fn bit_code(bit: bool) -> Term {
    if bit {
        singleton(empty())
    } else {
        empty()
    }
}

fn balanced_tree(mut leaves: Vec<Term>) -> Term {
    assert!(!leaves.is_empty() && leaves.len().is_power_of_two());
    while leaves.len() > 1 {
        let mut next = Vec::with_capacity(leaves.len() / 2);
        let mut it = leaves.into_iter();
        while let (Some(l), Some(r)) = (it.next(), it.next()) {
            next.push(ordered_pair(l, r));
        }
        leaves = next;
    }
    leaves.pop().unwrap()
}

/// Canonical 256-leaf balanced binary tree set code for one structure field.
pub fn field_selector_body(digest: &[u8; 32]) -> Term {
    let leaves: Vec<Term> = digest_bits(digest).into_iter().map(bit_code).collect();
    balanced_tree(leaves)
}

/// Totalized lookup `FamilyUnion (Repl (Sep record (λe. fst(e) = selector)) (λe. snd(e)))`.
pub fn record_lookup(selector: Term, record: Term) -> Term {
    let matching = sep(
        record,
        CanonicalTerm::lam(
            CoreType::Set,
            eq_set(fst(CanonicalTerm::Bound(0)), shift(&selector)),
        ),
    );
    family_union_of(repl(
        matching,
        CanonicalTerm::lam(CoreType::Set, snd(CanonicalTerm::Bound(0))),
    ))
}

#[inline]
fn family_union_of(t: Term) -> Term {
    CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::FamilyUnion), t)
}

/// Transparent projection lambda `λr:Set. recordLookup (Global selector) r`.
pub fn field_projection_body(selector_id: GlobalId) -> Term {
    CanonicalTerm::lam(
        CoreType::Set,
        record_lookup(CanonicalTerm::Global(selector_id), CanonicalTerm::Bound(0)),
    )
}

/// `∀e. e ∈ record → e = (fst(e), snd(e))`.
pub fn record_pair_coded(record: Term) -> Term {
    let e = CanonicalTerm::Bound(0);
    CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::imp(
            member(e.clone(), shift(&record)),
            eq_set(e.clone(), ordered_pair(fst(e.clone()), snd(e))),
        ),
    )
}

/// `∀e1, e2. (e1 ∈ r ∧ e2 ∈ r ∧ fst(e1) = fst(e2)) → snd(e1) = snd(e2)`.
pub fn record_right_unique(record: Term) -> Term {
    let e1 = CanonicalTerm::Bound(1);
    let e2 = CanonicalTerm::Bound(0);
    let r2 = shift_by(2, &record);
    CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::imp(
                conjunctions(vec![
                    member(e1.clone(), r2.clone()),
                    member(e2.clone(), r2),
                    eq_set(fst(e1.clone()), fst(e2.clone())),
                ]),
                eq_set(snd(e1), snd(e2)),
            ),
        ),
    )
}

/// `recordPairCoded(r) ∧ recordRightUnique(r)`.
pub fn record_functional(record: Term) -> Term {
    CanonicalTerm::and(
        record_pair_coded(record.clone()),
        record_right_unique(record),
    )
}

/// `∃v. (selector, v) ∈ record`.
pub fn selector_present(selector: Term, record: Term) -> Term {
    CanonicalTerm::exists(
        CoreType::Set,
        member(
            ordered_pair(shift(&selector), CanonicalTerm::Bound(0)),
            shift(&record),
        ),
    )
}

/// `∀e. e ∈ record → ∨_i (fst(e) = selector_i)`.
pub fn selector_closed(selectors: &[Term], record: Term) -> Term {
    let tests: Vec<Term> = selectors
        .iter()
        .map(|s| eq_set(fst(CanonicalTerm::Bound(0)), shift(s)))
        .collect();
    CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::imp(
            member(CanonicalTerm::Bound(0), shift(&record)),
            disjunctions(tests),
        ),
    )
}

/// `recordFunctional(r) ∧ selectorPresent(s_0, r) ∧ ... ∧ selectorPresent(s_{n-1}, r)`.
pub fn record_open_shape(selectors: &[Term], record: Term) -> Term {
    let mut parts = Vec::with_capacity(1 + selectors.len());
    parts.push(record_functional(record.clone()));
    for s in selectors {
        parts.push(selector_present(s.clone(), record.clone()));
    }
    conjunctions(parts)
}

/// `recordOpenShape(selectors, r) ∧ selectorClosed(selectors, r)`.
pub fn record_exact_shape(selectors: &[Term], record: Term) -> Term {
    CanonicalTerm::and(
        record_open_shape(selectors, record.clone()),
        selector_closed(selectors, record),
    )
}

/// Finite set `{(s_0, v_0), ..., (s_{n-1}, v_{n-1})}` built right-to-left with `canonical_set_insert`.
pub fn record_aggregate(entries: &[(Term, Term)]) -> Term {
    entries.iter().rev().fold(empty(), |acc, (s, v)| {
        canonical_set_insert(ordered_pair(s.clone(), v.clone()), acc)
    })
}

/// Extract `(selector_id, value)` pairs from a `record_aggregate` term.
pub fn recognize_record_aggregate(term: &Term) -> Option<Vec<(GlobalId, Term)>> {
    let mut out = Vec::new();
    let mut cur = term;
    loop {
        if *cur == empty() {
            return Some(out);
        }
        // canonical_set_insert(pair, rest) = FamilyUnion(PairSet(PairSet(pair, pair), rest))
        let CanonicalTerm::App(fu, upair) = cur else {
            return None;
        };
        if **fu != CanonicalTerm::Intrinsic(CoreIntrinsicTag::FamilyUnion) {
            return None;
        }
        let CanonicalTerm::App(ps1, rest) = upair.as_ref() else {
            return None;
        };
        let CanonicalTerm::App(ps_tag, sing) = ps1.as_ref() else {
            return None;
        };
        if **ps_tag != CanonicalTerm::Intrinsic(CoreIntrinsicTag::PairSet) {
            return None;
        }
        let CanonicalTerm::App(sp1, elem2) = sing.as_ref() else {
            return None;
        };
        let CanonicalTerm::App(sp_tag, elem1) = sp1.as_ref() else {
            return None;
        };
        if **sp_tag != CanonicalTerm::Intrinsic(CoreIntrinsicTag::PairSet) || elem1 != elem2 {
            return None;
        }
        let CanonicalTerm::App(op1, val) = elem1.as_ref() else {
            return None;
        };
        let CanonicalTerm::App(op_tag, sel) = op1.as_ref() else {
            return None;
        };
        if **op_tag != CanonicalTerm::Intrinsic(CoreIntrinsicTag::OrderedPair) {
            return None;
        }
        let CanonicalTerm::Global(sel_id) = sel.as_ref() else {
            return None;
        };
        out.push((*sel_id, (**val).clone()));
        cur = rest.as_ref();
    }
}

/// Schema restriction `Sep(record, λe. ∨_i (fst(e) = selector_i))`.
pub fn record_reduct(selectors: &[Term], record: Term) -> Term {
    let tests: Vec<Term> = selectors
        .iter()
        .map(|s| eq_set(fst(CanonicalTerm::Bound(0)), shift(s)))
        .collect();
    sep(
        record,
        CanonicalTerm::lam(CoreType::Set, disjunctions(tests)),
    )
}

/// Recognize `record_exact_shape([Global(s_0)..Global(s_{n-1})], subject)`.
pub fn recognize_record_exact_global_shape(term: &Term) -> Option<(Term, Vec<GlobalId>)> {
    let CanonicalTerm::And(_open, closure) = term else {
        return None;
    };
    let CanonicalTerm::Forall(CoreType::Set, imp_body) = closure.as_ref() else {
        return None;
    };
    let CanonicalTerm::Imp(mem, tests) = imp_body.as_ref() else {
        return None;
    };
    let CanonicalTerm::App(mem_e, shifted_subj) = mem.as_ref() else {
        return None;
    };
    let CanonicalTerm::App(mem_tag, e_var) = mem_e.as_ref() else {
        return None;
    };
    if **mem_tag != CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member)
        || **e_var != CanonicalTerm::Bound(0)
    {
        return None;
    }
    let subj = unshift_innermost(shifted_subj)?;
    let mut selectors = Vec::new();
    collect_global_selector_tests(tests, &mut selectors)?;
    let sel_terms: Vec<Term> = selectors
        .iter()
        .copied()
        .map(CanonicalTerm::Global)
        .collect();
    if record_exact_shape(&sel_terms, subj.clone()) == *term {
        Some((subj, selectors))
    } else {
        None
    }
}

fn collect_global_selector_tests(term: &Term, out: &mut Vec<GlobalId>) -> Option<()> {
    // Iterative, DAG-safe traversal rejecting shared `Or`/`Eq` nodes and huge trees
    // (`R12-G4-6`): `record_exact_shape` produces distinct selector-test leaves.
    const MAX_SELECTOR_TEST_STEPS: usize = 65_536;
    let mut stack = vec![term];
    let mut seen: std::collections::HashSet<usize> = std::collections::HashSet::new();
    let mut steps = 0usize;
    while let Some(cur) = stack.pop() {
        steps += 1;
        if steps > MAX_SELECTOR_TEST_STEPS {
            return None;
        }
        let ptr = cur as *const Term as usize;
        if !seen.insert(ptr) {
            return None;
        }
        match cur {
            CanonicalTerm::Falsum => {}
            CanonicalTerm::Or(l, r) => {
                stack.push(r.as_ref());
                stack.push(l.as_ref());
            }
            CanonicalTerm::Eq(CoreType::Set, lhs, rhs) => {
                let CanonicalTerm::App(f_tag, e_var) = lhs.as_ref() else {
                    return None;
                };
                if **f_tag != CanonicalTerm::Intrinsic(CoreIntrinsicTag::FirstProjection)
                    || **e_var != CanonicalTerm::Bound(0)
                {
                    return None;
                }
                let CanonicalTerm::Global(sel_id) = rhs.as_ref() else {
                    return None;
                };
                out.push(*sel_id);
            }
            _ => return None,
        }
    }
    Some(())
}

fn unshift_innermost(term: &Term) -> Option<Term> {
    // Reuse the iterative, pointer-memoized DAG unshifter (`R12-G4-6`).
    crate::elaboration::unshift_unused_binder(term, 0)
}

/// Canonical statement of `prove_projection_membership`:
/// `∀r, y. y ∈ proj(r) ↔ ∃e. e ∈ r ∧ (fst(e) = sel ∧ y ∈ snd(e))`.
pub fn projection_membership_statement(sel_id: GlobalId, proj_id: GlobalId) -> Term {
    let sel = CanonicalTerm::Global(sel_id);
    let proj = CanonicalTerm::Global(proj_id);
    let lhs = member(
        CanonicalTerm::Bound(0),
        CanonicalTerm::app(proj, CanonicalTerm::Bound(1)),
    );
    let rhs = CanonicalTerm::exists(
        CoreType::Set,
        CanonicalTerm::and(
            member(CanonicalTerm::Bound(0), CanonicalTerm::Bound(2)),
            CanonicalTerm::and(
                eq_set(fst(CanonicalTerm::Bound(0)), sel),
                member(CanonicalTerm::Bound(1), snd(CanonicalTerm::Bound(0))),
            ),
        ),
    );
    CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::eq_term(CoreType::Prop, lhs, rhs),
        ),
    )
}

/// Canonical statement of `prove_projection_entry`:
/// `∀r, v. recordFunctional(r) → (sel, v) ∈ r → proj(r) = v`.
pub fn projection_entry_statement(sel_id: GlobalId, proj_id: GlobalId) -> Term {
    let sel = CanonicalTerm::Global(sel_id);
    let proj = CanonicalTerm::Global(proj_id);
    let r = CanonicalTerm::Bound(1);
    let v = CanonicalTerm::Bound(0);
    let body = CanonicalTerm::imp(
        record_functional(r.clone()),
        CanonicalTerm::imp(
            member(ordered_pair(sel, v.clone()), r.clone()),
            eq_set(CanonicalTerm::app(proj, r), v),
        ),
    );
    CanonicalTerm::forall(CoreType::Set, CanonicalTerm::forall(CoreType::Set, body))
}

/// Canonical statement of `prove_projection_agreement`:
/// `∀X, Y. recordFunctional(X) → recordFunctional(Y) → selectorPresent(s, X) →
///  selectorPresent(s, Y) → p(X) = p(Y) → ∀v. (((s, v) ∈ X → (s, v) ∈ Y) ∧ ((s, v) ∈ Y → (s, v) ∈ X))`.
pub fn projection_agreement_statement(sel_id: GlobalId, proj_id: GlobalId) -> Term {
    let sel = CanonicalTerm::Global(sel_id);
    let proj = CanonicalTerm::Global(proj_id);
    let x = CanonicalTerm::Bound(1);
    let y = CanonicalTerm::Bound(0);
    let v = CanonicalTerm::Bound(0);
    let y1 = CanonicalTerm::Bound(1);
    let x1 = CanonicalTerm::Bound(2);
    let sv = ordered_pair(sel.clone(), v);
    let in_x = member(sv.clone(), x1);
    let in_y = member(sv, y1);
    let inner = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::and(
            CanonicalTerm::imp(in_x.clone(), in_y.clone()),
            CanonicalTerm::imp(in_y, in_x),
        ),
    );
    let body = CanonicalTerm::imp(
        record_functional(x.clone()),
        CanonicalTerm::imp(
            record_functional(y.clone()),
            CanonicalTerm::imp(
                selector_present(sel.clone(), x.clone()),
                CanonicalTerm::imp(
                    selector_present(sel, y.clone()),
                    CanonicalTerm::imp(
                        eq_set(
                            CanonicalTerm::app(proj.clone(), x),
                            CanonicalTerm::app(proj, y),
                        ),
                        inner,
                    ),
                ),
            ),
        ),
    );
    CanonicalTerm::forall(CoreType::Set, CanonicalTerm::forall(CoreType::Set, body))
}

/// Canonical statement of `prove_aggregate_exact`:
/// `∀x_0..x_{n-1}. recordExactShape(selectors, agg)`.
pub fn aggregate_exact_statement(selectors: &[GlobalId]) -> Term {
    let sel_terms: Vec<Term> = selectors
        .iter()
        .copied()
        .map(CanonicalTerm::Global)
        .collect();
    let agg = agg_term_for_selectors(selectors);
    let mut term = record_exact_shape(&sel_terms, agg);
    for _ in 0..selectors.len() {
        term = CanonicalTerm::forall(CoreType::Set, term);
    }
    term
}

/// Canonical statement of `prove_aggregate_projection`:
/// `∀x_0..x_{n-1}. proj_idx(agg) = x_idx`.
pub fn aggregate_projection_statement(
    selectors: &[GlobalId],
    proj_id: GlobalId,
    idx: usize,
) -> Term {
    let n = selectors.len();
    let agg = agg_term_for_selectors(selectors);
    let val = CanonicalTerm::Bound(n - 1 - idx);
    let mut term = eq_set(CanonicalTerm::app(CanonicalTerm::Global(proj_id), agg), val);
    for _ in 0..n {
        term = CanonicalTerm::forall(CoreType::Set, term);
    }
    term
}

/// Canonical statement of `prove_reduct_projection`:
/// `∀r. proj_idx(reduct(r)) = proj_idx(r)`.
pub fn reduct_projection_statement(selectors: &[GlobalId], proj_id: GlobalId) -> Term {
    let sel_terms: Vec<Term> = selectors
        .iter()
        .copied()
        .map(CanonicalTerm::Global)
        .collect();
    let r = CanonicalTerm::Bound(0);
    let red = record_reduct(&sel_terms, r.clone());
    let proj = CanonicalTerm::Global(proj_id);
    CanonicalTerm::forall(
        CoreType::Set,
        eq_set(
            CanonicalTerm::app(proj.clone(), red),
            CanonicalTerm::app(proj, r),
        ),
    )
}

// ---------------------------------------------------------------------------
// 1. Per-Field Kernel Proofs
// ---------------------------------------------------------------------------

/// Prove the flattened membership law for a field projection:
/// `∀r, y. y ∈ proj(r) ↔ ∃e. e ∈ r ∧ (fst(e) = sel ∧ y ∈ snd(e))`
/// from `proj_def : ∀r. proj(r) = FamilyUnion(Repl(Sep(r, λe. fst(e) = sel), λe. snd(e)))`.
pub fn prove_projection_membership(
    root: &Ctx,
    sel_id: GlobalId,
    proj_id: GlobalId,
    proj_def: ProofImport<'_>,
) -> Build {
    let sel = CanonicalTerm::Global(sel_id);
    let proj = CanonicalTerm::Global(proj_id);
    introduce_set_foralls(root, 2, |ctx| {
        let r = CanonicalTerm::Bound(1);
        let y = CanonicalTerm::Bound(0);
        let lhs = member(y.clone(), CanonicalTerm::app(proj.clone(), r.clone()));
        let rhs = CanonicalTerm::exists(
            CoreType::Set,
            CanonicalTerm::and(
                member(CanonicalTerm::Bound(0), CanonicalTerm::Bound(2)),
                CanonicalTerm::and(
                    eq_set(fst(CanonicalTerm::Bound(0)), sel.clone()),
                    member(CanonicalTerm::Bound(1), snd(CanonicalTerm::Bound(0))),
                ),
            ),
        );
        let sep_pred = CanonicalTerm::lam(
            CoreType::Set,
            eq_set(fst(CanonicalTerm::Bound(0)), sel.clone()),
        );
        let matching = sep(r.clone(), sep_pred.clone());
        let snd_fn = CanonicalTerm::lam(CoreType::Set, snd(CanonicalTerm::Bound(0)));
        let repl_term = repl(matching.clone(), snd_fn.clone());

        let fwd = assume(ctx, &lhs, |c| {
            let mem_proj = indexed_hyp(c, 0)?;
            let def_eq = use_import(c, proj_def, std::slice::from_ref(&r))?;
            let mem_un = rewrite_set(c, &y, def_eq, mem_proj)?;
            let ex_w = characteristic(
                c,
                FoundationAxiomTag::FamilyUnionCharacteristic,
                &[repl_term.clone(), y.clone()],
                false,
                mem_un,
            )?;
            exists_e(c, ex_w, &rhs, |c1| {
                // Bound(0)=w, Bound(1)=y, Bound(2)=r
                let w = CanonicalTerm::Bound(0);
                let _y1: Term = CanonicalTerm::Bound(1);
                let r1: Term = CanonicalTerm::Bound(2);
                let matching1 = sep(r1.clone(), sep_pred.clone());
                let pair_h = indexed_hyp(c1, 0)?;
                let w_in_repl = conjunction_left_proof(pair_h.clone())
                    .map_err(|e| format!("proj_mem fwd left: {e:?}"))?;
                let y_in_w = conjunction_right_proof(pair_h)
                    .map_err(|e| format!("proj_mem fwd right: {e:?}"))?;
                let ex_e = characteristic(
                    c1,
                    FoundationAxiomTag::ReplacementCharacteristic,
                    &[matching1.clone(), snd_fn.clone(), w.clone()],
                    false,
                    w_in_repl,
                )?;
                let rhs1 = shift(&rhs);
                with_proof(c1, y_in_w, |c1b| {
                    exists_e(c1b, ex_e.weaken_hypotheses(1), &rhs1, |c2| {
                        // Bound(0)=e, Bound(1)=w, Bound(2)=y, Bound(3)=r
                        let e = CanonicalTerm::Bound(0);
                        let w2 = CanonicalTerm::Bound(1);
                        let y2 = CanonicalTerm::Bound(2);
                        let r2 = CanonicalTerm::Bound(3);
                        let pair_e = indexed_hyp(c2, 0)?;
                        let e_in_sep = conjunction_left_proof(pair_e.clone())
                            .map_err(|err| format!("proj_mem c2 left: {err:?}"))?;
                        let w_eq_snd_app = conjunction_right_proof(pair_e)
                            .map_err(|err| format!("proj_mem c2 right: {err:?}"))?;
                        let w_eq_snd =
                            convert(c2, &eq_set(w2.clone(), snd(e.clone())), w_eq_snd_app)?;
                        let sep_pair = characteristic(
                            c2,
                            FoundationAxiomTag::SeparationCharacteristic,
                            &[r2.clone(), sep_pred.clone(), e.clone()],
                            false,
                            e_in_sep,
                        )?;
                        let e_in_r = conjunction_left_proof(sep_pair.clone())
                            .map_err(|err| format!("proj_mem sep left: {err:?}"))?;
                        let fst_eq_app = conjunction_right_proof(sep_pair)
                            .map_err(|err| format!("proj_mem sep right: {err:?}"))?;
                        let fst_eq = convert(c2, &eq_set(fst(e.clone()), sel.clone()), fst_eq_app)?;
                        let y_in_w2 = indexed_hyp(c2, 1)?;
                        let y_in_snd = rewrite_set(c2, &y2, w_eq_snd, y_in_w2)?;
                        let inner_and = conjunction_introduction_proof(fst_eq, y_in_snd)
                            .map_err(|err| format!("proj_mem inner_and: {err:?}"))?;
                        let body = conjunction_introduction_proof(e_in_r, inner_and)
                            .map_err(|err| format!("proj_mem body: {err:?}"))?;
                        let rhs2 = shift(&rhs1);
                        exists_i(c2, &rhs2, &e, body)
                    })
                })
            })
        })?;

        let bwd = assume(ctx, &rhs, |c| {
            let ex_e = indexed_hyp(c, 0)?;
            exists_e(c, ex_e, &lhs, |c1| {
                // Bound(0)=e, Bound(1)=y, Bound(2)=r
                let e = CanonicalTerm::Bound(0);
                let y1 = CanonicalTerm::Bound(1);
                let r1 = CanonicalTerm::Bound(2);
                let matching1 = sep(r1.clone(), sep_pred.clone());
                let repl1 = repl(matching1.clone(), snd_fn.clone());
                let e_in_r = known(c1, &member(e.clone(), r1.clone()))?;
                let fst_eq = known(c1, &eq_set(fst(e.clone()), sel.clone()))?;
                let y_in_snd = known(c1, &member(y1.clone(), snd(e.clone())))?;
                let fst_eq_app =
                    convert(c1, &CanonicalTerm::app(sep_pred.clone(), e.clone()), fst_eq)?;
                let sep_conj = conjunction_introduction_proof(e_in_r, fst_eq_app)
                    .map_err(|err| format!("proj_mem bwd sep_conj: {err:?}"))?;
                let e_in_sep = characteristic(
                    c1,
                    FoundationAxiomTag::SeparationCharacteristic,
                    &[r1.clone(), sep_pred.clone(), e.clone()],
                    true,
                    sep_conj,
                )?;
                let snd_refl = reflexive(c1, &snd(e.clone()))?;
                let snd_eq_app = convert(
                    c1,
                    &eq_set(
                        snd(e.clone()),
                        CanonicalTerm::app(snd_fn.clone(), e.clone()),
                    ),
                    snd_refl,
                )?;
                let repl_conj = conjunction_introduction_proof(e_in_sep, snd_eq_app)
                    .map_err(|err| format!("proj_mem bwd repl_conj: {err:?}"))?;
                let ex_repl_target = CanonicalTerm::exists(
                    CoreType::Set,
                    CanonicalTerm::and(
                        member(CanonicalTerm::Bound(0), shift(&matching1)),
                        eq_set(
                            shift(&snd(e.clone())),
                            CanonicalTerm::app(snd_fn.clone(), CanonicalTerm::Bound(0)),
                        ),
                    ),
                );
                let ex_repl = exists_i(c1, &ex_repl_target, &e, repl_conj)?;
                let snd_in_repl = characteristic(
                    c1,
                    FoundationAxiomTag::ReplacementCharacteristic,
                    &[matching1, snd_fn.clone(), snd(e.clone())],
                    true,
                    ex_repl,
                )?;
                let y_in_un = kh::union_i(c1, &repl1, &y1, &snd(e), snd_in_repl, y_in_snd)?;
                let def_eq_rev = eq_sym(c1, use_import(c1, proj_def, &[r1])?)?;
                rewrite_set(c1, &y1, def_eq_rev, y_in_un)
            })
        })?;

        prop_ext(ctx, &lhs, &rhs, fwd, bwd)
    })
}

/// Prove `∀r, v. recordFunctional(r) → (sel, v) ∈ r → proj(r) = v`
/// from `proj_mem`.
pub fn prove_projection_entry(
    root: &Ctx,
    sel_id: GlobalId,
    proj_id: GlobalId,
    proj_mem: ProofImport<'_>,
) -> Build {
    let sel = CanonicalTerm::Global(sel_id);
    let proj = CanonicalTerm::Global(proj_id);
    introduce_set_foralls(root, 2, |ctx| {
        let r = CanonicalTerm::Bound(1);
        let v = CanonicalTerm::Bound(0);
        let func_r = record_functional(r.clone());
        let entry = member(ordered_pair(sel.clone(), v.clone()), r.clone());
        assume(ctx, &func_r, |c1| {
            assume(c1, &entry, |c2| {
                let proj_r = CanonicalTerm::app(proj.clone(), r.clone());
                let fwd = introduce_set_foralls(c2, 1, |c3| {
                    // Bound(0)=y, Bound(1)=v, Bound(2)=r
                    let y = CanonicalTerm::Bound(0);
                    let v1 = CanonicalTerm::Bound(1);
                    let r1 = CanonicalTerm::Bound(2);
                    let proj_r1 = CanonicalTerm::app(proj.clone(), r1.clone());
                    assume(c3, &member(y.clone(), proj_r1), |c4| {
                        let y_in_proj = indexed_hyp(c4, 0)?;
                        let mem_eq = use_import(c4, proj_mem, &[r1.clone(), y.clone()])?;
                        let ex_e = eq_mp(mem_eq, y_in_proj)?;
                        exists_e(c4, ex_e, &member(y.clone(), v1.clone()), |c5| {
                            // Bound(0)=e, Bound(1)=y, Bound(2)=v, Bound(3)=r
                            let e = CanonicalTerm::Bound(0);
                            let y2 = CanonicalTerm::Bound(1);
                            let v2 = CanonicalTerm::Bound(2);
                            let r2 = CanonicalTerm::Bound(3);
                            let pair_sv = ordered_pair(sel.clone(), v2.clone());
                            let e_in_r = known(c5, &member(e.clone(), r2.clone()))?;
                            let fst_e_eq_s = known(c5, &eq_set(fst(e.clone()), sel.clone()))?;
                            let y_in_snd_e = known(c5, &member(y2.clone(), snd(e.clone())))?;
                            let sv_in_r = known(c5, &member(pair_sv.clone(), r2.clone()))?;
                            let fst_sv_eq_s = axiom(
                                c5,
                                FoundationAxiomTag::OrderedPairFirst,
                                &[sel.clone(), v2.clone()],
                            )?;
                            let s_eq_fst_sv = eq_sym(c5, fst_sv_eq_s)?;
                            let fst_e_eq_fst_sv = eq_trans(c5, fst_e_eq_s, s_eq_fst_sv)?;
                            let ru = known(c5, &record_right_unique(r2))?;
                            let ru_inst = specialize(c5, ru, &[e.clone(), pair_sv.clone()])?;
                            let ru_prem =
                                build_left_conj(c5, vec![e_in_r, sv_in_r, fst_e_eq_fst_sv])?;
                            let snd_e_eq_snd_sv = mp(ru_inst, ru_prem)?;
                            let snd_sv_eq_v = axiom(
                                c5,
                                FoundationAxiomTag::OrderedPairSecond,
                                &[sel.clone(), v2.clone()],
                            )?;
                            let snd_e_eq_v = eq_trans(c5, snd_e_eq_snd_sv, snd_sv_eq_v)?;
                            rewrite_set(c5, &y2, snd_e_eq_v, y_in_snd_e)
                        })
                    })
                })?;

                let bwd = introduce_set_foralls(c2, 1, |c3| {
                    // Bound(0)=y, Bound(1)=v, Bound(2)=r
                    let y = CanonicalTerm::Bound(0);
                    let v1 = CanonicalTerm::Bound(1);
                    let r1 = CanonicalTerm::Bound(2);
                    let pair_sv = ordered_pair(sel.clone(), v1.clone());
                    assume(c3, &member(y.clone(), v1.clone()), |c4| {
                        let y_in_v = indexed_hyp(c4, 0)?;
                        let sv_in_r = known(c4, &member(pair_sv.clone(), r1.clone()))?;
                        let fst_sv = axiom(
                            c4,
                            FoundationAxiomTag::OrderedPairFirst,
                            &[sel.clone(), v1.clone()],
                        )?;
                        let snd_sv_rev = eq_sym(
                            c4,
                            axiom(
                                c4,
                                FoundationAxiomTag::OrderedPairSecond,
                                &[sel.clone(), v1.clone()],
                            )?,
                        )?;
                        let y_in_snd_sv = rewrite_set(c4, &y, snd_sv_rev, y_in_v)?;
                        let inner_and = conjunction_introduction_proof(fst_sv, y_in_snd_sv)
                            .map_err(|e| format!("proj_entry bwd inner: {e:?}"))?;
                        let body = conjunction_introduction_proof(sv_in_r, inner_and)
                            .map_err(|e| format!("proj_entry bwd body: {e:?}"))?;
                        let ex_target = CanonicalTerm::exists(
                            CoreType::Set,
                            CanonicalTerm::and(
                                member(CanonicalTerm::Bound(0), shift(&r1)),
                                CanonicalTerm::and(
                                    eq_set(fst(CanonicalTerm::Bound(0)), sel.clone()),
                                    member(shift(&y), snd(CanonicalTerm::Bound(0))),
                                ),
                            ),
                        );
                        let ex = exists_i(c4, &ex_target, &pair_sv, body)?;
                        let mem_eq_rev = eq_sym(c4, use_import(c4, proj_mem, &[r1, y])?)?;
                        eq_mp(mem_eq_rev, ex)
                    })
                })?;

                set_ext(c2, &proj_r, &v, fwd, bwd)
            })
        })
    })
}

/// Prove per-field projection agreement:
/// `∀X, Y. recordFunctional(X) → recordFunctional(Y) → selectorPresent(s, X) →
///  selectorPresent(s, Y) → p(X) = p(Y) → ∀v. (((s, v) ∈ X → (s, v) ∈ Y) ∧ ((s, v) ∈ Y → (s, v) ∈ X))`.
pub fn prove_projection_agreement(
    root: &Ctx,
    sel_id: GlobalId,
    proj_id: GlobalId,
    proj_entry: ProofImport<'_>,
) -> Build {
    let sel = CanonicalTerm::Global(sel_id);
    let proj = CanonicalTerm::Global(proj_id);
    introduce_set_foralls(root, 2, |ctx| {
        let x = CanonicalTerm::Bound(1);
        let y = CanonicalTerm::Bound(0);
        let px = CanonicalTerm::app(proj.clone(), x.clone());
        let py = CanonicalTerm::app(proj.clone(), y.clone());
        assume(ctx, &record_functional(x.clone()), |c1| {
            assume(c1, &record_functional(y.clone()), |c2| {
                assume(c2, &selector_present(sel.clone(), x.clone()), |c3| {
                    assume(c3, &selector_present(sel.clone(), y.clone()), |c4| {
                        assume(c4, &eq_set(px, py), |c5| {
                            introduce_set_foralls(c5, 1, |c6| {
                                // Bound(0)=v, Bound(1)=Y, Bound(2)=X
                                let v = CanonicalTerm::Bound(0);
                                let y1 = CanonicalTerm::Bound(1);
                                let x1 = CanonicalTerm::Bound(2);
                                let sv = ordered_pair(sel.clone(), v.clone());
                                let in_x = member(sv.clone(), x1.clone());
                                let in_y = member(sv.clone(), y1.clone());
                                let fwd = assume(c6, &in_x, |c7| {
                                    let ex_y =
                                        known(c7, &selector_present(sel.clone(), y1.clone()))?;
                                    exists_e(c7, ex_y, &in_y, |c8| {
                                        // Bound(0)=w, Bound(1)=v, Bound(2)=Y, Bound(3)=X
                                        let w = CanonicalTerm::Bound(0);
                                        let v2 = CanonicalTerm::Bound(1);
                                        let y2 = CanonicalTerm::Bound(2);
                                        let x2 = CanonicalTerm::Bound(3);
                                        let sw_in_y = indexed_hyp(c8, 0)?;
                                        let func_y = known(c8, &record_functional(y2.clone()))?;
                                        let py_eq_w = apply_premises(
                                            use_import(c8, proj_entry, &[y2.clone(), w.clone()])?,
                                            vec![func_y, sw_in_y.clone()],
                                        )?;
                                        let px_eq_py = known(
                                            c8,
                                            &eq_set(
                                                CanonicalTerm::app(proj.clone(), x2.clone()),
                                                CanonicalTerm::app(proj.clone(), y2.clone()),
                                            ),
                                        )?;
                                        let func_x2 = known(c8, &record_functional(x2.clone()))?;
                                        let sv_in_x2 = known(
                                            c8,
                                            &member(
                                                ordered_pair(sel.clone(), v2.clone()),
                                                x2.clone(),
                                            ),
                                        )?;
                                        let px_eq_v2 = apply_premises(
                                            use_import(c8, proj_entry, &[x2, v2.clone()])?,
                                            vec![func_x2, sv_in_x2],
                                        )?;
                                        let w_eq_py = eq_sym(c8, py_eq_w)?;
                                        let py_eq_px = eq_sym(c8, px_eq_py)?;
                                        let w_eq_px = eq_trans(c8, w_eq_py, py_eq_px)?;
                                        let w_eq_v = eq_trans(c8, w_eq_px, px_eq_v2)?;
                                        let pred = CanonicalTerm::lam(
                                            CoreType::Set,
                                            member(
                                                ordered_pair(sel.clone(), CanonicalTerm::Bound(0)),
                                                shift(&y2),
                                            ),
                                        );
                                        rewrite(c8, w_eq_v, &pred, sw_in_y)
                                    })
                                })?;
                                let bwd = assume(c6, &in_y, |c7| {
                                    let ex_x =
                                        known(c7, &selector_present(sel.clone(), x1.clone()))?;
                                    exists_e(c7, ex_x, &in_x, |c8| {
                                        let w = CanonicalTerm::Bound(0);
                                        let v2 = CanonicalTerm::Bound(1);
                                        let y2 = CanonicalTerm::Bound(2);
                                        let x2 = CanonicalTerm::Bound(3);
                                        let sw_in_x = indexed_hyp(c8, 0)?;
                                        let func_x = known(c8, &record_functional(x2.clone()))?;
                                        let px_eq_w = apply_premises(
                                            use_import(c8, proj_entry, &[x2.clone(), w.clone()])?,
                                            vec![func_x, sw_in_x.clone()],
                                        )?;
                                        let px_eq_py = known(
                                            c8,
                                            &eq_set(
                                                CanonicalTerm::app(proj.clone(), x2.clone()),
                                                CanonicalTerm::app(proj.clone(), y2.clone()),
                                            ),
                                        )?;
                                        let func_y2 = known(c8, &record_functional(y2.clone()))?;
                                        let sv_in_y2 = known(
                                            c8,
                                            &member(
                                                ordered_pair(sel.clone(), v2.clone()),
                                                y2.clone(),
                                            ),
                                        )?;
                                        let py_eq_v2 = apply_premises(
                                            use_import(c8, proj_entry, &[y2, v2])?,
                                            vec![func_y2, sv_in_y2],
                                        )?;
                                        let w_eq_px = eq_sym(c8, px_eq_w)?;
                                        let w_eq_py = eq_trans(c8, w_eq_px, px_eq_py)?;
                                        let w_eq_v = eq_trans(c8, w_eq_py, py_eq_v2)?;
                                        let pred = CanonicalTerm::lam(
                                            CoreType::Set,
                                            member(
                                                ordered_pair(sel.clone(), CanonicalTerm::Bound(0)),
                                                shift(&x2),
                                            ),
                                        );
                                        rewrite(c8, w_eq_v, &pred, sw_in_x)
                                    })
                                })?;
                                conjunction_introduction_proof(fwd, bwd)
                                    .map_err(|e| format!("proj_agree conj: {e:?}"))
                            })
                        })
                    })
                })
            })
        })
    })
}

// ---------------------------------------------------------------------------
// 2. Pairwise Selector Distinctness (O(8) OrderedPairInjective steps)
// ---------------------------------------------------------------------------

/// Prove `¬(s1 = s2)` for two distinct 256-bit field selectors from their
/// defining equations `s1 = tree1` and `s2 = tree2`.
pub fn prove_selector_pair_distinct(
    root: &Ctx,
    s1_id: GlobalId,
    d1: &[u8; 32],
    s2_id: GlobalId,
    d2: &[u8; 32],
    s1_def: ProofImport<'_>,
    s2_def: ProofImport<'_>,
) -> Build {
    let bits1 = digest_bits(d1);
    let bits2 = digest_bits(d2);
    let Some(diff_idx) = bits1.iter().zip(bits2.iter()).position(|(a, b)| a != b) else {
        return Err("prove_selector_pair_distinct: identical selector digests".into());
    };
    let eq_goal = eq_set(CanonicalTerm::Global(s1_id), CanonicalTerm::Global(s2_id));
    neg_intro(root, &eq_goal, |ctx| {
        let s1_eq_s2 = indexed_hyp(ctx, 0)?;
        let s1_eq_t1 = use_import(ctx, s1_def, &[])?;
        let s2_eq_t2 = use_import(ctx, s2_def, &[])?;
        let t1_eq_s1 = eq_sym(ctx, s1_eq_t1)?;
        let t1_eq_s2 = eq_trans(ctx, t1_eq_s1, s1_eq_s2)?;
        let mut cur_eq = eq_trans(ctx, t1_eq_s2, s2_eq_t2)?;
        // Follow the 8-step binary path from root to `diff_idx`.
        let mut lo = 0usize;
        let mut hi = 256usize;
        while hi - lo > 1 {
            let mid = (lo + hi) / 2;
            let (lhs, rhs) = match cur_eq.statement().term() {
                CanonicalTerm::Eq(CoreType::Set, lhs, rhs) => (lhs.clone(), rhs.clone()),
                _ => return Err("selector distinct: expected set equality".into()),
            };
            let (CanonicalTerm::App(lp1, lr), CanonicalTerm::App(rp1, rr)) =
                (lhs.as_ref(), rhs.as_ref())
            else {
                return Err("selector distinct: expected OrderedPair app".into());
            };
            let (CanonicalTerm::App(_, ll), CanonicalTerm::App(_, rl)) =
                (lp1.as_ref(), rp1.as_ref())
            else {
                return Err("selector distinct: expected binary OrderedPair".into());
            };
            let inj = axiom(
                ctx,
                FoundationAxiomTag::OrderedPairInjective,
                &[
                    (**ll).clone(),
                    (**lr).clone(),
                    (**rl).clone(),
                    (**rr).clone(),
                ],
            )?;
            let both = eq_mp(inj, cur_eq)?;
            if diff_idx < mid {
                cur_eq = conjunction_left_proof(both)
                    .map_err(|e| format!("selector distinct left: {e:?}"))?;
                hi = mid;
            } else {
                cur_eq = conjunction_right_proof(both)
                    .map_err(|e| format!("selector distinct right: {e:?}"))?;
                lo = mid;
            }
        }
        // Now `cur_eq` is either `Empty = {Empty}` or `{Empty} = Empty`.
        let eq_zero_one = if !bits1[diff_idx] && bits2[diff_idx] {
            cur_eq
        } else {
            eq_sym(ctx, cur_eq)?
        };
        let neq = prove_bit_inequality(ctx)?;
        neg_elim(ctx, eq_zero_one, neq)
    })
}

// ---------------------------------------------------------------------------
// 3. Aggregate Laws
// ---------------------------------------------------------------------------

fn agg_term_for_selectors(selectors: &[GlobalId]) -> Term {
    let vals = variables(selectors.len());
    let pairs: Vec<(Term, Term)> = selectors
        .iter()
        .zip(vals)
        .map(|(s, v)| (CanonicalTerm::Global(*s), v))
        .collect();
    record_aggregate(&pairs)
}

/// Prove `∀x_0..x_{n-1}. (s_idx, x_idx) ∈ agg`.
pub fn prove_aggregate_entry(root: &Ctx, selectors: &[GlobalId], idx: usize) -> Build {
    let n = selectors.len();
    introduce_set_foralls(root, n, |ctx| {
        let vals = variables(n);
        let pairs: Vec<(Term, Term)> = selectors
            .iter()
            .zip(vals)
            .map(|(s, v)| (CanonicalTerm::Global(*s), v))
            .collect();
        let target_pair = ordered_pair(pairs[idx].0.clone(), pairs[idx].1.clone());
        prove_pair_in_suffix(ctx, &pairs, idx, &target_pair)
    })
}

fn prove_pair_in_suffix(
    ctx: &Ctx,
    pairs: &[(Term, Term)],
    idx: usize,
    target_pair: &Term,
) -> Build {
    let cur_pair = ordered_pair(pairs[0].0.clone(), pairs[0].1.clone());
    let tail_term = record_aggregate(&pairs[1..]);
    if idx == 0 {
        insert_mem_head(ctx, &cur_pair, &tail_term)
    } else {
        let in_tail = prove_pair_in_suffix(ctx, &pairs[1..], idx - 1, target_pair)?;
        insert_mem_tail(ctx, target_pair, &cur_pair, &tail_term, in_tail)
    }
}

/// Eliminate membership `z ∈ record_aggregate(pairs)` into branch `f(ctx, idx, proof_of_z_eq_pair_idx)`.
fn elim_aggregate_member<F>(
    ctx: &Ctx,
    z: &Term,
    pairs: &[(Term, Term)],
    mem: Proof,
    target: &Term,
    offset: usize,
    branch: &F,
) -> Build
where
    F: Fn(&Ctx, usize, Proof) -> Build,
{
    if pairs.is_empty() {
        let bot = characteristic(
            ctx,
            FoundationAxiomTag::EmptyCharacteristic,
            std::slice::from_ref(z),
            false,
            mem,
        )?;
        return falsum_elim(ctx, bot, target);
    }
    let head = ordered_pair(pairs[0].0.clone(), pairs[0].1.clone());
    let tail = record_aggregate(&pairs[1..]);
    let split = insert_mem_elim(ctx, z, &head, &tail, mem)?;
    cases(
        ctx,
        split,
        target,
        |b1| {
            let eq_head = indexed_hyp(b1, 0)?;
            branch(b1, offset, eq_head)
        },
        |b2| {
            let in_tail = indexed_hyp(b2, 0)?;
            elim_aggregate_member(b2, z, &pairs[1..], in_tail, target, offset + 1, branch)
        },
    )
}

/// Prove `∀x_0..x_{n-1}. recordPairCoded(agg)`.
pub fn prove_aggregate_pair_coded(root: &Ctx, selectors: &[GlobalId]) -> Build {
    let n = selectors.len();
    introduce_set_foralls(root, n, |ctx| {
        introduce_set_foralls(ctx, 1, |c1| {
            let e = CanonicalTerm::Bound(0);
            let vals: Vec<Term> = (1..=n).rev().map(CanonicalTerm::Bound).collect();
            let pairs: Vec<(Term, Term)> = selectors
                .iter()
                .zip(vals)
                .map(|(s, v)| (CanonicalTerm::Global(*s), v))
                .collect();
            let agg = record_aggregate(&pairs);
            let goal = eq_set(e.clone(), ordered_pair(fst(e.clone()), snd(e.clone())));
            assume(c1, &member(e.clone(), agg), |c2| {
                let mem = indexed_hyp(c2, 0)?;
                elim_aggregate_member(c2, &e, &pairs, mem, &goal, 0, &|b, idx, e_eq_pair| {
                    let (ref s_i, ref v_i) = pairs[idx];
                    let fst_eq = axiom(
                        b,
                        FoundationAxiomTag::OrderedPairFirst,
                        &[s_i.clone(), v_i.clone()],
                    )?;
                    let snd_eq = axiom(
                        b,
                        FoundationAxiomTag::OrderedPairSecond,
                        &[s_i.clone(), v_i.clone()],
                    )?;
                    let op_refl =
                        reflexive(b, &CanonicalTerm::Intrinsic(CoreIntrinsicTag::OrderedPair))?;
                    let op_fst = kh::eq_cong_app(op_refl, eq_sym(b, fst_eq)?)?;
                    let p_eq_fstsnd = kh::eq_cong_app(op_fst, eq_sym(b, snd_eq)?)?;
                    let pred = CanonicalTerm::lam(
                        CoreType::Set,
                        eq_set(
                            CanonicalTerm::Bound(0),
                            ordered_pair(
                                fst(CanonicalTerm::Bound(0)),
                                snd(CanonicalTerm::Bound(0)),
                            ),
                        ),
                    );
                    let rev = eq_sym(b, e_eq_pair)?;
                    rewrite(b, rev, &pred, p_eq_fstsnd)
                })
            })
        })
    })
}

/// Prove `∀x_0..x_{n-1}. selectorClosed(selectors, agg)`.
pub fn prove_aggregate_selector_closed(root: &Ctx, selectors: &[GlobalId]) -> Build {
    let n = selectors.len();
    introduce_set_foralls(root, n, |ctx| {
        introduce_set_foralls(ctx, 1, |c1| {
            let e = CanonicalTerm::Bound(0);
            let vals: Vec<Term> = (1..=n).rev().map(CanonicalTerm::Bound).collect();
            let pairs: Vec<(Term, Term)> = selectors
                .iter()
                .zip(vals)
                .map(|(s, v)| (CanonicalTerm::Global(*s), v))
                .collect();
            let agg = record_aggregate(&pairs);
            let alts: Vec<Term> = selectors
                .iter()
                .map(|s| eq_set(fst(e.clone()), CanonicalTerm::Global(*s)))
                .collect();
            let goal = disjunctions(alts.clone());
            assume(c1, &member(e.clone(), agg), |c2| {
                let mem = indexed_hyp(c2, 0)?;
                elim_aggregate_member(c2, &e, &pairs, mem, &goal, 0, &|b, idx, e_eq_pair| {
                    let (ref s_i, ref v_i) = pairs[idx];
                    let fst_eq = axiom(
                        b,
                        FoundationAxiomTag::OrderedPairFirst,
                        &[s_i.clone(), v_i.clone()],
                    )?;
                    let pred = CanonicalTerm::lam(
                        CoreType::Set,
                        eq_set(fst(CanonicalTerm::Bound(0)), s_i.clone()),
                    );
                    let fst_e_eq_s = rewrite(b, eq_sym(b, e_eq_pair)?, &pred, fst_eq)?;
                    intro_left_disjunct(b, idx, &alts, fst_e_eq_s)
                })
            })
        })
    })
}

/// Prove `∀x_0..x_{n-1}, v. (s_idx, v) ∈ agg → v = x_idx`.
/// `distinct_imps[j]` (for `j != idx`) proves `¬(s_idx = s_j)` or `¬(s_j = s_idx)`.
pub fn prove_aggregate_value_unique(
    root: &Ctx,
    selectors: &[GlobalId],
    idx: usize,
    distinct_imps: &[(usize, bool, ProofImport<'_>)], // (j, is_reversed, import)
) -> Build {
    let n = selectors.len();
    introduce_set_foralls(root, n + 1, |ctx| {
        let v = CanonicalTerm::Bound(0);
        let vals: Vec<Term> = (1..=n).rev().map(CanonicalTerm::Bound).collect();
        let pairs: Vec<(Term, Term)> = selectors
            .iter()
            .zip(vals.iter().cloned())
            .map(|(s, val)| (CanonicalTerm::Global(*s), val))
            .collect();
        let agg = record_aggregate(&pairs);
        let s_idx = CanonicalTerm::Global(selectors[idx]);
        let pair_sv = ordered_pair(s_idx.clone(), v.clone());
        let goal = eq_set(v.clone(), vals[idx].clone());
        assume(ctx, &member(pair_sv.clone(), agg), |c1| {
            let mem = indexed_hyp(c1, 0)?;
            elim_aggregate_member(c1, &pair_sv, &pairs, mem, &goal, 0, &|b, j, eq_p| {
                let (ref s_j, ref val_j) = pairs[j];
                let inj = axiom(
                    b,
                    FoundationAxiomTag::OrderedPairInjective,
                    &[s_idx.clone(), v.clone(), s_j.clone(), val_j.clone()],
                )?;
                let both = eq_mp(inj, eq_p)?;
                if j == idx {
                    conjunction_right_proof(both)
                        .map_err(|e| format!("agg_val_unique right: {e:?}"))
                } else {
                    let s_eq = conjunction_left_proof(both)
                        .map_err(|e| format!("agg_val_unique left: {e:?}"))?;
                    let (_, is_rev, imp) = distinct_imps
                        .iter()
                        .find(|(k, _, _)| *k == j)
                        .ok_or_else(|| {
                            format!("missing selector distinct import for ({idx},{j})")
                        })?;
                    let pos = if *is_rev { eq_sym(b, s_eq)? } else { s_eq };
                    let neq = use_import(b, *imp, &[])?;
                    let bot = neg_elim(b, pos, neq)?;
                    falsum_elim(b, bot, &goal)
                }
            })
        })
    })
}

/// Prove `∀x_0..x_{n-1}. recordFunctional(agg)` from `pair_coded`, `sel_closed`, and `val_unique[0..n]`.
pub fn prove_aggregate_functional(
    root: &Ctx,
    selectors: &[GlobalId],
    pair_coded_imp: ProofImport<'_>,
    sel_closed_imp: ProofImport<'_>,
    val_unique_imps: &[ProofImport<'_>],
) -> Build {
    let n = selectors.len();
    introduce_set_foralls(root, n, |ctx| {
        let vals = variables(n);
        let pc = use_import(ctx, pair_coded_imp, &vals)?;
        let ru = introduce_set_foralls(ctx, 2, |c1| {
            let e1 = CanonicalTerm::Bound(1);
            let e2 = CanonicalTerm::Bound(0);
            let vals2: Vec<Term> = (2..2 + n).rev().map(CanonicalTerm::Bound).collect();
            let pairs2: Vec<(Term, Term)> = selectors
                .iter()
                .zip(vals2.iter().cloned())
                .map(|(s, v)| (CanonicalTerm::Global(*s), v))
                .collect();
            let agg2 = record_aggregate(&pairs2);
            let prem = conjunctions(vec![
                member(e1.clone(), agg2.clone()),
                member(e2.clone(), agg2.clone()),
                eq_set(fst(e1.clone()), fst(e2.clone())),
            ]);
            let goal = eq_set(snd(e1.clone()), snd(e2.clone()));
            assume(c1, &prem, |c2| {
                let e1_in = known(c2, &member(e1.clone(), agg2.clone()))?;
                let sc = use_import(c2, sel_closed_imp, &vals2)?;
                let sc_e1 = mp(specialize(c2, sc, std::slice::from_ref(&e1))?, e1_in)?;
                let alts: Vec<Term> = selectors
                    .iter()
                    .map(|s| eq_set(fst(e1.clone()), CanonicalTerm::Global(*s)))
                    .collect();
                elim_left_disjunction(c2, &alts, sc_e1, &goal, &|b, idx, fst_e1_eq_s| {
                    let e1_in_b = known(b, &member(e1.clone(), agg2.clone()))?;
                    let e2_in_b = known(b, &member(e2.clone(), agg2.clone()))?;
                    let fst1_eq_fst2 = known(b, &eq_set(fst(e1.clone()), fst(e2.clone())))?;
                    let fst_e2_eq_s = eq_trans(b, eq_sym(b, fst1_eq_fst2)?, fst_e1_eq_s.clone())?;
                    let pc_b = use_import(b, pair_coded_imp, &vals2)?;
                    let e1_eq_p = mp(
                        specialize(b, pc_b.clone(), std::slice::from_ref(&e1))?,
                        e1_in_b.clone(),
                    )?;
                    let e2_eq_p = mp(
                        specialize(b, pc_b, std::slice::from_ref(&e2))?,
                        e2_in_b.clone(),
                    )?;
                    let p1_in = rewrite_elem(b, &agg2, e1_eq_p, e1_in_b)?;
                    let p2_in = rewrite_elem(b, &agg2, e2_eq_p, e2_in_b)?;
                    let s_snd1_in = rewrite(
                        b,
                        fst_e1_eq_s,
                        &CanonicalTerm::lam(
                            CoreType::Set,
                            member(
                                ordered_pair(CanonicalTerm::Bound(0), shift(&snd(e1.clone()))),
                                shift(&agg2),
                            ),
                        ),
                        p1_in,
                    )?;
                    let s_snd2_in = rewrite(
                        b,
                        fst_e2_eq_s,
                        &CanonicalTerm::lam(
                            CoreType::Set,
                            member(
                                ordered_pair(CanonicalTerm::Bound(0), shift(&snd(e2.clone()))),
                                shift(&agg2),
                            ),
                        ),
                        p2_in,
                    )?;
                    let mut args1 = vals2.clone();
                    args1.push(snd(e1.clone()));
                    let snd1_eq_x = mp(use_import(b, val_unique_imps[idx], &args1)?, s_snd1_in)?;
                    let mut args2 = vals2.clone();
                    args2.push(snd(e2.clone()));
                    let snd2_eq_x = mp(use_import(b, val_unique_imps[idx], &args2)?, s_snd2_in)?;
                    eq_trans(b, snd1_eq_x, eq_sym(b, snd2_eq_x)?)
                })
            })
        })?;
        conjunction_introduction_proof(pc, ru).map_err(|e| format!("agg_functional conj: {e:?}"))
    })
}

/// Canonical statement of `prove_reduct_membership`:
/// `∀r, e. ((e ∈ reduct(r) → (e ∈ r ∧ ∨_i fst(e) = s_i)) ∧ ((e ∈ r ∧ ∨_i fst(e) = s_i) → e ∈ reduct(r)))`.
pub fn reduct_membership_statement(selectors: &[GlobalId]) -> Term {
    let sel_terms: Vec<Term> = selectors
        .iter()
        .copied()
        .map(CanonicalTerm::Global)
        .collect();
    let r = CanonicalTerm::Bound(1);
    let e = CanonicalTerm::Bound(0);
    let red = record_reduct(&sel_terms, r.clone());
    let rhs_disj = disjunctions(
        selectors
            .iter()
            .map(|s| eq_set(fst(e.clone()), CanonicalTerm::Global(*s)))
            .collect(),
    );
    let lhs = member(e.clone(), red);
    let rhs = CanonicalTerm::and(member(e, r), rhs_disj);
    let body = CanonicalTerm::and(
        CanonicalTerm::imp(lhs.clone(), rhs.clone()),
        CanonicalTerm::imp(rhs, lhs),
    );
    CanonicalTerm::forall(CoreType::Set, CanonicalTerm::forall(CoreType::Set, body))
}

/// Canonical statement of `prove_reduct_exact`:
/// `∀r. recordOpenShape(selectors, r) → recordExactShape(selectors, reduct(r))`.
pub fn reduct_exact_statement(selectors: &[GlobalId]) -> Term {
    let sel_terms: Vec<Term> = selectors
        .iter()
        .copied()
        .map(CanonicalTerm::Global)
        .collect();
    let r = CanonicalTerm::Bound(0);
    let red = record_reduct(&sel_terms, r.clone());
    CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::imp(
            record_open_shape(&sel_terms, r),
            record_exact_shape(&sel_terms, red),
        ),
    )
}

/// Canonical statement of `prove_reduct_identity`:
/// `∀r. recordExactShape(selectors, r) → reduct(r) = r`.
pub fn reduct_identity_statement(selectors: &[GlobalId]) -> Term {
    let sel_terms: Vec<Term> = selectors
        .iter()
        .copied()
        .map(CanonicalTerm::Global)
        .collect();
    let r = CanonicalTerm::Bound(0);
    let red = record_reduct(&sel_terms, r.clone());
    CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::imp(record_exact_shape(&sel_terms, r.clone()), eq_set(red, r)),
    )
}

/// Prove `∀x_0..x_{n-1}. recordExactShape(selectors, agg)`.
pub fn prove_aggregate_exact(
    root: &Ctx,
    selectors: &[GlobalId],
    agg_func_imp: ProofImport<'_>,
    agg_entry_imps: &[ProofImport<'_>],
    agg_sel_closed_imp: ProofImport<'_>,
) -> Build {
    let n = selectors.len();
    introduce_set_foralls(root, n, |ctx| {
        let vals = variables(n);
        let agg = agg_term_for_selectors(selectors);
        let mut open_parts = Vec::with_capacity(1 + n);
        open_parts.push(use_import(ctx, agg_func_imp, &vals)?);
        for (i, sel_id) in selectors.iter().enumerate() {
            let entry_p = use_import(ctx, agg_entry_imps[i], &vals)?;
            let ex_target = selector_present(CanonicalTerm::Global(*sel_id), agg.clone());
            open_parts.push(exists_i(ctx, &ex_target, &vals[i], entry_p)?);
        }
        let open_p = build_left_conj(ctx, open_parts)?;
        let closed_p = use_import(ctx, agg_sel_closed_imp, &vals)?;
        conjunction_introduction_proof(open_p, closed_p)
            .map_err(|e| format!("agg_exact conj: {e:?}"))
    })
}

/// Prove `∀x_0..x_{n-1}. proj_idx(agg) = x_idx`.
pub fn prove_aggregate_projection(
    root: &Ctx,
    selectors: &[GlobalId],
    idx: usize,
    proj_entry_imp: ProofImport<'_>,
    agg_func_imp: ProofImport<'_>,
    agg_entry_imp: ProofImport<'_>,
) -> Build {
    let n = selectors.len();
    introduce_set_foralls(root, n, |ctx| {
        let vals = variables(n);
        let agg = agg_term_for_selectors(selectors);
        let func_p = use_import(ctx, agg_func_imp, &vals)?;
        let entry_p = use_import(ctx, agg_entry_imp, &vals)?;
        let pe = use_import(ctx, proj_entry_imp, &[agg, vals[idx].clone()])?;
        apply_premises(pe, vec![func_p, entry_p])
    })
}

// ---------------------------------------------------------------------------
// 4. Reduct & Extensionality Laws
// ---------------------------------------------------------------------------

/// Prove `∀r, e. ((e ∈ reduct(r) → (e ∈ r ∧ ∨_i fst(e) = s_i)) ∧ ((e ∈ r ∧ ∨_i fst(e) = s_i) → e ∈ reduct(r)))`.
pub fn prove_reduct_membership(root: &Ctx, selectors: &[GlobalId]) -> Build {
    let sel_terms: Vec<Term> = selectors
        .iter()
        .copied()
        .map(CanonicalTerm::Global)
        .collect();
    introduce_set_foralls(root, 2, |ctx| {
        let r = CanonicalTerm::Bound(1);
        let e = CanonicalTerm::Bound(0);
        let red = record_reduct(&sel_terms, r.clone());
        let pred = CanonicalTerm::lam(
            CoreType::Set,
            disjunctions(
                selectors
                    .iter()
                    .map(|s| eq_set(fst(CanonicalTerm::Bound(0)), CanonicalTerm::Global(*s)))
                    .collect(),
            ),
        );
        let rhs_disj = disjunctions(
            selectors
                .iter()
                .map(|s| eq_set(fst(e.clone()), CanonicalTerm::Global(*s)))
                .collect(),
        );
        let lhs = member(e.clone(), red);
        let rhs = CanonicalTerm::and(member(e.clone(), r.clone()), rhs_disj);
        let fwd = assume(ctx, &lhs, |c| {
            let p = indexed_hyp(c, 0)?;
            let sp = characteristic(
                c,
                FoundationAxiomTag::SeparationCharacteristic,
                &[r.clone(), pred.clone(), e.clone()],
                false,
                p,
            )?;
            convert(c, &rhs, sp)
        })?;
        let bwd = assume(ctx, &rhs, |c| {
            let p = indexed_hyp(c, 0)?;
            let app_target = CanonicalTerm::and(
                member(e.clone(), r.clone()),
                CanonicalTerm::app(pred.clone(), e.clone()),
            );
            let aligned = convert(c, &app_target, p)?;
            characteristic(
                c,
                FoundationAxiomTag::SeparationCharacteristic,
                &[r.clone(), pred.clone(), e.clone()],
                true,
                aligned,
            )
        })?;
        conjunction_introduction_proof(fwd, bwd).map_err(|err| format!("reduct_mem conj: {err:?}"))
    })
}

/// Prove `∀r. recordOpenShape(selectors, r) → recordExactShape(selectors, reduct(r))`.
pub fn prove_reduct_exact(
    root: &Ctx,
    selectors: &[GlobalId],
    reduct_mem: ProofImport<'_>,
) -> Build {
    let sel_terms: Vec<Term> = selectors
        .iter()
        .copied()
        .map(CanonicalTerm::Global)
        .collect();
    introduce_set_foralls(root, 1, |ctx| {
        let r = CanonicalTerm::Bound(0);
        let red = record_reduct(&sel_terms, r.clone());
        assume(ctx, &record_open_shape(&sel_terms, r.clone()), |c1| {
            // 1. recordPairCoded(reduct(r))
            let pc = introduce_set_foralls(c1, 1, |c2| {
                let e = CanonicalTerm::Bound(0);
                let r1 = CanonicalTerm::Bound(1);
                let red1 = record_reduct(&sel_terms, r1.clone());
                assume(c2, &member(e.clone(), red1), |c3| {
                    let e_in_red = indexed_hyp(c3, 0)?;
                    let rm = conjunction_left_proof(use_import(
                        c3,
                        reduct_mem,
                        &[r1.clone(), e.clone()],
                    )?)
                    .map_err(|err| format!("reduct_exact pc rm: {err:?}"))?;
                    let e_in_r = conjunction_left_proof(mp(rm, e_in_red)?)
                        .map_err(|err| format!("reduct_exact pc e_in_r: {err:?}"))?;
                    let pc_r = known(c3, &record_pair_coded(r1))?;
                    mp(specialize(c3, pc_r, &[e])?, e_in_r)
                })
            })?;
            // 2. recordRightUnique(reduct(r))
            let ru = introduce_set_foralls(c1, 2, |c2| {
                let e1 = CanonicalTerm::Bound(1);
                let e2 = CanonicalTerm::Bound(0);
                let r2 = CanonicalTerm::Bound(2);
                let red2 = record_reduct(&sel_terms, r2.clone());
                let prem = conjunctions(vec![
                    member(e1.clone(), red2.clone()),
                    member(e2.clone(), red2),
                    eq_set(fst(e1.clone()), fst(e2.clone())),
                ]);
                assume(c2, &prem, |c3| {
                    let e1_in_red = known(
                        c3,
                        &member(e1.clone(), record_reduct(&sel_terms, r2.clone())),
                    )?;
                    let e2_in_red = known(
                        c3,
                        &member(e2.clone(), record_reduct(&sel_terms, r2.clone())),
                    )?;
                    let fst_eq = known(c3, &eq_set(fst(e1.clone()), fst(e2.clone())))?;
                    let rm1 = conjunction_left_proof(use_import(
                        c3,
                        reduct_mem,
                        &[r2.clone(), e1.clone()],
                    )?)
                    .map_err(|err| format!("reduct_exact ru rm1: {err:?}"))?;
                    let rm2 = conjunction_left_proof(use_import(
                        c3,
                        reduct_mem,
                        &[r2.clone(), e2.clone()],
                    )?)
                    .map_err(|err| format!("reduct_exact ru rm2: {err:?}"))?;
                    let e1_in_r = conjunction_left_proof(mp(rm1, e1_in_red)?)
                        .map_err(|err| format!("reduct_exact ru e1: {err:?}"))?;
                    let e2_in_r = conjunction_left_proof(mp(rm2, e2_in_red)?)
                        .map_err(|err| format!("reduct_exact ru e2: {err:?}"))?;
                    let ru_r = known(c3, &record_right_unique(r2))?;
                    let ru_inst = specialize(c3, ru_r, &[e1, e2])?;
                    let ru_prem = build_left_conj(c3, vec![e1_in_r, e2_in_r, fst_eq])?;
                    mp(ru_inst, ru_prem)
                })
            })?;
            let func_red = conjunction_introduction_proof(pc, ru)
                .map_err(|err| format!("reduct_exact func: {err:?}"))?;
            // 3. selectorPresent(s_i, reduct(r)) for each i
            let mut open_parts = vec![func_red];
            for (idx, sel_id) in selectors.iter().enumerate() {
                let s_i = CanonicalTerm::Global(*sel_id);
                let ex_r = known(c1, &selector_present(s_i.clone(), r.clone()))?;
                let target_ex = selector_present(s_i.clone(), red.clone());
                let pres = exists_e(c1, ex_r, &target_ex, |c2| {
                    let v = CanonicalTerm::Bound(0);
                    let r1 = CanonicalTerm::Bound(1);
                    let red1 = record_reduct(&sel_terms, r1.clone());
                    let sv = ordered_pair(s_i.clone(), v.clone());
                    let sv_in_r = indexed_hyp(c2, 0)?;
                    let fst_sv = axiom(
                        c2,
                        FoundationAxiomTag::OrderedPairFirst,
                        &[s_i.clone(), v.clone()],
                    )?;
                    let alts: Vec<Term> = selectors
                        .iter()
                        .map(|s| eq_set(fst(sv.clone()), CanonicalTerm::Global(*s)))
                        .collect();
                    let disj = intro_left_disjunct(c2, idx, &alts, fst_sv)?;
                    let both = conjunction_introduction_proof(sv_in_r, disj)
                        .map_err(|err| format!("reduct_exact pres both: {err:?}"))?;
                    let rm_bwd = conjunction_right_proof(use_import(c2, reduct_mem, &[r1, sv])?)
                        .map_err(|err| format!("reduct_exact pres bwd: {err:?}"))?;
                    let sv_in_red = mp(rm_bwd, both)?;
                    exists_i(c2, &selector_present(s_i.clone(), red1), &v, sv_in_red)
                })?;
                open_parts.push(pres);
            }
            let open_p = build_left_conj(c1, open_parts)?;
            // 4. selectorClosed(selectors, reduct(r))
            let closed_p = introduce_set_foralls(c1, 1, |c2| {
                let e = CanonicalTerm::Bound(0);
                let r1 = CanonicalTerm::Bound(1);
                let red1 = record_reduct(&sel_terms, r1.clone());
                assume(c2, &member(e.clone(), red1), |c3| {
                    let e_in_red = indexed_hyp(c3, 0)?;
                    let rm_fwd = conjunction_left_proof(use_import(c3, reduct_mem, &[r1, e])?)
                        .map_err(|err| format!("reduct_exact closed rm: {err:?}"))?;
                    conjunction_right_proof(mp(rm_fwd, e_in_red)?)
                        .map_err(|err| format!("reduct_exact closed right: {err:?}"))
                })
            })?;
            conjunction_introduction_proof(open_p, closed_p)
                .map_err(|err| format!("reduct_exact final: {err:?}"))
        })
    })
}

/// Prove `∀r. recordExactShape(selectors, r) → reduct(r) = r`.
pub fn prove_reduct_identity(
    root: &Ctx,
    selectors: &[GlobalId],
    reduct_mem: ProofImport<'_>,
) -> Build {
    let sel_terms: Vec<Term> = selectors
        .iter()
        .copied()
        .map(CanonicalTerm::Global)
        .collect();
    introduce_set_foralls(root, 1, |ctx| {
        let r = CanonicalTerm::Bound(0);
        let red = record_reduct(&sel_terms, r.clone());
        assume(ctx, &record_exact_shape(&sel_terms, r.clone()), |c1| {
            let fwd = introduce_set_foralls(c1, 1, |c2| {
                let e = CanonicalTerm::Bound(0);
                let r1 = CanonicalTerm::Bound(1);
                let red1 = record_reduct(&sel_terms, r1.clone());
                assume(c2, &member(e.clone(), red1), |c3| {
                    let e_in_red = indexed_hyp(c3, 0)?;
                    let rm_fwd = conjunction_left_proof(use_import(c3, reduct_mem, &[r1, e])?)
                        .map_err(|err| format!("reduct_id fwd rm: {err:?}"))?;
                    conjunction_left_proof(mp(rm_fwd, e_in_red)?)
                        .map_err(|err| format!("reduct_id fwd left: {err:?}"))
                })
            })?;
            let bwd = introduce_set_foralls(c1, 1, |c2| {
                let e = CanonicalTerm::Bound(0);
                let r1 = CanonicalTerm::Bound(1);
                assume(c2, &member(e.clone(), r1.clone()), |c3| {
                    let e_in_r = indexed_hyp(c3, 0)?;
                    let sc = known(c3, &selector_closed(&sel_terms, r1.clone()))?;
                    let disj = mp(
                        specialize(c3, sc, std::slice::from_ref(&e))?,
                        e_in_r.clone(),
                    )?;
                    let both = conjunction_introduction_proof(e_in_r, disj)
                        .map_err(|err| format!("reduct_id bwd both: {err:?}"))?;
                    let rm_bwd = conjunction_right_proof(use_import(c3, reduct_mem, &[r1, e])?)
                        .map_err(|err| format!("reduct_id bwd rm: {err:?}"))?;
                    mp(rm_bwd, both)
                })
            })?;
            set_ext(c1, &red, &r, fwd, bwd)
        })
    })
}

/// Prove `∀r. proj_idx(reduct(r)) = proj_idx(r)`.
pub fn prove_reduct_projection(
    root: &Ctx,
    selectors: &[GlobalId],
    sel_idx: usize,
    proj_id: GlobalId,
    proj_mem: ProofImport<'_>,
    reduct_mem: ProofImport<'_>,
) -> Build {
    let sel_terms: Vec<Term> = selectors
        .iter()
        .copied()
        .map(CanonicalTerm::Global)
        .collect();
    let sel = CanonicalTerm::Global(selectors[sel_idx]);
    let proj = CanonicalTerm::Global(proj_id);
    introduce_set_foralls(root, 1, |ctx| {
        let r = CanonicalTerm::Bound(0);
        let red = record_reduct(&sel_terms, r.clone());
        let lhs = CanonicalTerm::app(proj.clone(), red);
        let rhs = CanonicalTerm::app(proj.clone(), r);
        let fwd = introduce_set_foralls(ctx, 1, |c1| {
            let y = CanonicalTerm::Bound(0);
            let r1 = CanonicalTerm::Bound(1);
            let red1 = record_reduct(&sel_terms, r1.clone());
            let y_in_p_r = member(y.clone(), CanonicalTerm::app(proj.clone(), r1.clone()));
            assume(
                c1,
                &member(y.clone(), CanonicalTerm::app(proj.clone(), red1.clone())),
                |c2| {
                    let h = indexed_hyp(c2, 0)?;
                    let pm = use_import(c2, proj_mem, &[red1.clone(), y.clone()])?;
                    let ex = eq_mp(pm, h)?;
                    exists_e(c2, ex, &y_in_p_r, |c3| {
                        let e = CanonicalTerm::Bound(0);
                        let y2 = CanonicalTerm::Bound(1);
                        let r2 = CanonicalTerm::Bound(2);
                        let red2 = record_reduct(&sel_terms, r2.clone());
                        let e_in_red = known(c3, &member(e.clone(), red2))?;
                        let fst_eq = known(c3, &eq_set(fst(e.clone()), sel.clone()))?;
                        let y_in_snd = known(c3, &member(y2.clone(), snd(e.clone())))?;
                        let rm_fwd = conjunction_left_proof(use_import(
                            c3,
                            reduct_mem,
                            &[r2.clone(), e.clone()],
                        )?)
                        .map_err(|err| format!("reduct_proj fwd rm: {err:?}"))?;
                        let e_in_r = conjunction_left_proof(mp(rm_fwd, e_in_red)?)
                            .map_err(|err| format!("reduct_proj fwd e_in_r: {err:?}"))?;
                        let inner = conjunction_introduction_proof(fst_eq, y_in_snd)
                            .map_err(|err| format!("reduct_proj fwd inner: {err:?}"))?;
                        let body = conjunction_introduction_proof(e_in_r, inner)
                            .map_err(|err| format!("reduct_proj fwd body: {err:?}"))?;
                        let ex_target = CanonicalTerm::exists(
                            CoreType::Set,
                            CanonicalTerm::and(
                                member(CanonicalTerm::Bound(0), shift(&r2)),
                                CanonicalTerm::and(
                                    eq_set(fst(CanonicalTerm::Bound(0)), sel.clone()),
                                    member(shift(&y2), snd(CanonicalTerm::Bound(0))),
                                ),
                            ),
                        );
                        let ex_r = exists_i(c3, &ex_target, &e, body)?;
                        let pm_rev = eq_sym(c3, use_import(c3, proj_mem, &[r2, y2])?)?;
                        eq_mp(pm_rev, ex_r)
                    })
                },
            )
        })?;
        let bwd = introduce_set_foralls(ctx, 1, |c1| {
            let y = CanonicalTerm::Bound(0);
            let r1 = CanonicalTerm::Bound(1);
            let red1 = record_reduct(&sel_terms, r1.clone());
            let y_in_p_red = member(y.clone(), CanonicalTerm::app(proj.clone(), red1.clone()));
            assume(
                c1,
                &member(y.clone(), CanonicalTerm::app(proj.clone(), r1.clone())),
                |c2| {
                    let h = indexed_hyp(c2, 0)?;
                    let pm = use_import(c2, proj_mem, &[r1.clone(), y.clone()])?;
                    let ex = eq_mp(pm, h)?;
                    exists_e(c2, ex, &y_in_p_red, |c3| {
                        let e = CanonicalTerm::Bound(0);
                        let y2 = CanonicalTerm::Bound(1);
                        let r2 = CanonicalTerm::Bound(2);
                        let red2 = record_reduct(&sel_terms, r2.clone());
                        let e_in_r = known(c3, &member(e.clone(), r2.clone()))?;
                        let fst_eq = known(c3, &eq_set(fst(e.clone()), sel.clone()))?;
                        let y_in_snd = known(c3, &member(y2.clone(), snd(e.clone())))?;
                        let alts: Vec<Term> = selectors
                            .iter()
                            .map(|s| eq_set(fst(e.clone()), CanonicalTerm::Global(*s)))
                            .collect();
                        let disj = intro_left_disjunct(c3, sel_idx, &alts, fst_eq.clone())?;
                        let both = conjunction_introduction_proof(e_in_r, disj)
                            .map_err(|err| format!("reduct_proj bwd both: {err:?}"))?;
                        let rm_bwd =
                            conjunction_right_proof(use_import(c3, reduct_mem, &[r2, e.clone()])?)
                                .map_err(|err| format!("reduct_proj bwd rm: {err:?}"))?;
                        let e_in_red = mp(rm_bwd, both)?;
                        let inner = conjunction_introduction_proof(fst_eq, y_in_snd)
                            .map_err(|err| format!("reduct_proj bwd inner: {err:?}"))?;
                        let body = conjunction_introduction_proof(e_in_red, inner)
                            .map_err(|err| format!("reduct_proj bwd body: {err:?}"))?;
                        let ex_target = CanonicalTerm::exists(
                            CoreType::Set,
                            CanonicalTerm::and(
                                member(CanonicalTerm::Bound(0), shift(&red2)),
                                CanonicalTerm::and(
                                    eq_set(fst(CanonicalTerm::Bound(0)), sel.clone()),
                                    member(shift(&y2), snd(CanonicalTerm::Bound(0))),
                                ),
                            ),
                        );
                        let ex_red = exists_i(c3, &ex_target, &e, body)?;
                        let pm_rev = eq_sym(c3, use_import(c3, proj_mem, &[red2, y2])?)?;
                        eq_mp(pm_rev, ex_red)
                    })
                },
            )
        })?;
        set_ext(ctx, &lhs, &rhs, fwd, bwd)
    })
}

/// Canonical statement of `prove_projection_extensionality`:
/// `∀X, Y. recordExactShape(selectors, X) → recordExactShape(selectors, Y) → (∧_i proj_i(X) = proj_i(Y)) → X = Y`.
pub fn projection_extensionality_target(selectors: &[GlobalId], projections: &[GlobalId]) -> Term {
    let sel_terms: Vec<Term> = selectors
        .iter()
        .copied()
        .map(CanonicalTerm::Global)
        .collect();
    let x = CanonicalTerm::Bound(1);
    let y = CanonicalTerm::Bound(0);
    let proj_eqs = conjunctions(
        projections
            .iter()
            .map(|p| {
                eq_set(
                    CanonicalTerm::app(CanonicalTerm::Global(*p), x.clone()),
                    CanonicalTerm::app(CanonicalTerm::Global(*p), y.clone()),
                )
            })
            .collect(),
    );
    CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::imp(
                record_exact_shape(&sel_terms, x.clone()),
                CanonicalTerm::imp(
                    record_exact_shape(&sel_terms, y.clone()),
                    CanonicalTerm::imp(proj_eqs, eq_set(x, y)),
                ),
            ),
        ),
    )
}

/// Prove `∀X, Y. recordExactShape(selectors, X) → recordExactShape(selectors, Y) →
/// (∧_i proj_i(X) = proj_i(Y)) → X = Y`.
pub fn prove_projection_extensionality(
    root: &Ctx,
    selectors: &[GlobalId],
    projections: &[GlobalId],
    proj_agree_imps: &[ProofImport<'_>],
) -> Build {
    let sel_terms: Vec<Term> = selectors
        .iter()
        .copied()
        .map(CanonicalTerm::Global)
        .collect();
    introduce_set_foralls(root, 2, |ctx| {
        let x = CanonicalTerm::Bound(1);
        let y = CanonicalTerm::Bound(0);
        let proj_eqs = conjunctions(
            projections
                .iter()
                .map(|p| {
                    eq_set(
                        CanonicalTerm::app(CanonicalTerm::Global(*p), x.clone()),
                        CanonicalTerm::app(CanonicalTerm::Global(*p), y.clone()),
                    )
                })
                .collect(),
        );
        assume(ctx, &record_exact_shape(&sel_terms, x.clone()), |c1| {
            assume(c1, &record_exact_shape(&sel_terms, y.clone()), |c2| {
                assume(c2, &proj_eqs, |c3| {
                    let fwd =
                        prove_exact_subset_dir(c3, selectors, projections, proj_agree_imps, true)?;
                    let bwd =
                        prove_exact_subset_dir(c3, selectors, projections, proj_agree_imps, false)?;
                    set_ext(c3, &x, &y, fwd, bwd)
                })
            })
        })
    })
}

fn prove_exact_subset_dir(
    ctx: &Ctx,
    selectors: &[GlobalId],
    projections: &[GlobalId],
    proj_agree_imps: &[ProofImport<'_>],
    x_to_y: bool,
) -> Build {
    let sel_terms: Vec<Term> = selectors
        .iter()
        .copied()
        .map(CanonicalTerm::Global)
        .collect();
    introduce_set_foralls(ctx, 1, |c1| {
        // Bound(0)=e, Bound(1)=Y, Bound(2)=X
        let e = CanonicalTerm::Bound(0);
        let y = CanonicalTerm::Bound(1);
        let x = CanonicalTerm::Bound(2);
        let (src, dst) = if x_to_y { (&x, &y) } else { (&y, &x) };
        let goal = member(e.clone(), dst.clone());
        assume(c1, &member(e.clone(), src.clone()), |c2| {
            let e_in_src = indexed_hyp(c2, 0)?;
            let sc_src = known(c2, &selector_closed(&sel_terms, src.clone()))?;
            let disj = mp(
                specialize(c2, sc_src, std::slice::from_ref(&e))?,
                e_in_src.clone(),
            )?;
            let alts: Vec<Term> = selectors
                .iter()
                .map(|s| eq_set(fst(e.clone()), CanonicalTerm::Global(*s)))
                .collect();
            elim_left_disjunction(c2, &alts, disj, &goal, &|b, idx, fst_e_eq_s| {
                let s_i = CanonicalTerm::Global(selectors[idx]);
                let p_i = CanonicalTerm::Global(projections[idx]);
                let e_in_src_b = known(b, &member(e.clone(), src.clone()))?;
                let pc_src = known(b, &record_pair_coded(src.clone()))?;
                let e_eq_pair = mp(
                    specialize(b, pc_src, std::slice::from_ref(&e))?,
                    e_in_src_b.clone(),
                )?;
                let pair_in_src = rewrite_elem(b, src, e_eq_pair.clone(), e_in_src_b)?;
                let sv_in_src = rewrite(
                    b,
                    fst_e_eq_s.clone(),
                    &CanonicalTerm::lam(
                        CoreType::Set,
                        member(
                            ordered_pair(CanonicalTerm::Bound(0), shift(&snd(e.clone()))),
                            shift(src),
                        ),
                    ),
                    pair_in_src,
                )?;
                let func_x = known(b, &record_functional(x.clone()))?;
                let func_y = known(b, &record_functional(y.clone()))?;
                let pres_x = known(b, &selector_present(s_i.clone(), x.clone()))?;
                let pres_y = known(b, &selector_present(s_i.clone(), y.clone()))?;
                let peq = known(
                    b,
                    &eq_set(
                        CanonicalTerm::app(p_i.clone(), x.clone()),
                        CanonicalTerm::app(p_i, y.clone()),
                    ),
                )?;
                let agree = apply_premises(
                    use_import(b, proj_agree_imps[idx], &[x.clone(), y.clone()])?,
                    vec![func_x, func_y, pres_x, pres_y, peq],
                )?;
                let agree_v = specialize(b, agree, &[snd(e.clone())])?;
                let dir_imp = if x_to_y {
                    conjunction_left_proof(agree_v)
                        .map_err(|err| format!("ext_dir left: {err:?}"))?
                } else {
                    conjunction_right_proof(agree_v)
                        .map_err(|err| format!("ext_dir right: {err:?}"))?
                };
                let sv_in_dst = mp(dir_imp, sv_in_src)?;
                let pair_in_dst = rewrite(
                    b,
                    eq_sym(b, fst_e_eq_s)?,
                    &CanonicalTerm::lam(
                        CoreType::Set,
                        member(
                            ordered_pair(CanonicalTerm::Bound(0), shift(&snd(e.clone()))),
                            shift(dst),
                        ),
                    ),
                    sv_in_dst,
                )?;
                rewrite_elem(b, dst, eq_sym(b, e_eq_pair)?, pair_in_dst)
            })
        })
    })
}

// ---------------------------------------------------------------------------
// 5. Structure Predicate Component & Parent Inheritance Proofs
// ---------------------------------------------------------------------------

/// Prove `∀S, p_1..p_k. M(S, p_1..p_k) → component(S, p_1..p_k)` from `M`'s
/// transparent defining equation `M_def`.
pub fn prove_predicate_component(
    root: &Ctx,
    param_count: usize,
    pred_id: GlobalId,
    pred_def: ProofImport<'_>,
    component: &Term,
) -> Build {
    introduce_set_foralls(root, 1 + param_count, |ctx| {
        let args = variables(1 + param_count);
        let mut pred_app = CanonicalTerm::Global(pred_id);
        for a in &args {
            pred_app = CanonicalTerm::app(pred_app, a.clone());
        }
        assume(ctx, &pred_app, |c1| {
            let hyp_m = indexed_hyp(c1, 0)?;
            let def_eq = use_import(c1, pred_def, &args)?;
            let body = eq_mp(def_eq, hyp_m)?;
            derive_from_premises(c1, &[body], component)
        })
    })
}

/// Prove `∀S, p_1..p_k. Child(S, p_1..p_k) → Parent(S, parent_args)` from
/// `child_def` and `parent_def` (when both definitions are flattened conjunctions
/// whose `recordOpenShape` and requirement conjuncts for `Parent` are present
/// in `Child`).
pub fn prove_parent_inheritance(
    root: &Ctx,
    param_count: usize,
    child_id: GlobalId,
    child_def: ProofImport<'_>,
    _parent_id: GlobalId,
    parent_def: ProofImport<'_>,
    parent_args_in_child_scope: &[Term],
) -> Build {
    introduce_set_foralls(root, 1 + param_count, |ctx| {
        let child_args = variables(1 + param_count);
        let mut child_app = CanonicalTerm::Global(child_id);
        for a in &child_args {
            child_app = CanonicalTerm::app(child_app, a.clone());
        }
        let mut parent_full_args = Vec::with_capacity(1 + parent_args_in_child_scope.len());
        parent_full_args.push(CanonicalTerm::Bound(param_count));
        parent_full_args.extend_from_slice(parent_args_in_child_scope);

        assume(ctx, &child_app, |c1| {
            let hyp_child = indexed_hyp(c1, 0)?;
            let c_eq = use_import(c1, child_def, &child_args)?;
            let c_body = eq_mp(c_eq, hyp_child)?;
            let p_eq = use_import(c1, parent_def, &parent_full_args)?;
            let p_rhs = match p_eq.statement().term() {
                CanonicalTerm::Eq(CoreType::Prop, _, r) => (**r).clone(),
                _ => return Err("parent_inheritance: parent_def is not Prop equality".into()),
            };
            let p_body = derive_from_premises(c1, &[c_body], &p_rhs)?;
            let p_eq_rev = eq_sym(c1, p_eq)?;
            eq_mp(p_eq_rev, p_body)
        })
    })
}

// ---------------------------------------------------------------------------
// 6. Construction / Instance Derived Proofs
// ---------------------------------------------------------------------------

/// Prove `∀p_1..p_k. recordExactShape(selectors, head(p_1..p_k))` from
/// `head_def : ∀p. head(p) = agg(v_0..v_{n-1})` and `agg_exact : ∀x_0..x_{n-1}. recordExactShape(selectors, agg)`.
pub fn prove_named_exact_shape(
    root: &Ctx,
    arity: usize,
    selectors: &[GlobalId],
    head_def: ProofImport<'_>,
    agg_exact: ProofImport<'_>,
    field_values: &[Term],
) -> Build {
    let sel_terms: Vec<Term> = selectors
        .iter()
        .copied()
        .map(CanonicalTerm::Global)
        .collect();
    introduce_set_foralls(root, arity, |ctx| {
        let params = variables(arity);
        let eq_head = use_import(ctx, head_def, &params)?;
        let exact_agg = use_import(ctx, agg_exact, field_values)?;
        let pred = CanonicalTerm::lam(
            CoreType::Set,
            record_exact_shape(&sel_terms, CanonicalTerm::Bound(0)),
        );
        rewrite(ctx, eq_sym(ctx, eq_head)?, &pred, exact_agg)
    })
}

/// Prove `∀p_1..p_k. proj(head(p_1..p_k)) = val_i` from `head_def` and `agg_proj_i`.
pub fn prove_named_aggregate_projection(
    root: &Ctx,
    arity: usize,
    proj_id: GlobalId,
    head_def: ProofImport<'_>,
    agg_proj: ProofImport<'_>,
    field_values: &[Term],
) -> Build {
    introduce_set_foralls(root, arity, |ctx| {
        let params = variables(arity);
        let eq_head = use_import(ctx, head_def, &params)?;
        let p_agg_eq_v = use_import(ctx, agg_proj, field_values)?;
        let proj_refl = reflexive(ctx, &CanonicalTerm::Global(proj_id))?;
        let p_head_eq_p_agg = kh::eq_cong_app(proj_refl, eq_head)?;
        eq_trans(ctx, p_head_eq_p_agg, p_agg_eq_v)
    })
}

/// Prove `∀p_1..p_k. proj(head(p_1..p_k)) = proj(base)` from `head_def` and `reduct_proj_i`.
pub fn prove_named_reduct_projection(
    root: &Ctx,
    arity: usize,
    proj_id: GlobalId,
    head_def: ProofImport<'_>,
    reduct_proj: ProofImport<'_>,
    base_term: &Term,
) -> Build {
    introduce_set_foralls(root, arity, |ctx| {
        let params = variables(arity);
        let eq_head = use_import(ctx, head_def, &params)?;
        let p_red_eq_p_base = use_import(ctx, reduct_proj, std::slice::from_ref(base_term))?;
        let proj_refl = reflexive(ctx, &CanonicalTerm::Global(proj_id))?;
        let p_head_eq_p_red = kh::eq_cong_app(proj_refl, eq_head)?;
        eq_trans(ctx, p_head_eq_p_red, p_red_eq_p_base)
    })
}

/// Prove a `Block::Construction` / `Block::Instance` public structure theorem
/// `∀vars. hyps → M(head(head_args), struct_args)` from:
/// - `math_goal_imp`: the proved mathematical obligations `∀vars. hyps → math_reqs(agg, struct_args)`
/// - `head_def_imp`: `∀p_1..p_arity. head(p_1..p_arity) = agg(p_1..p_arity)`
/// - `pred_def_imp`: `∀S, q_1..q_k. M(S, q_1..q_k) = M_body(S, q_1..q_k)`
/// - optional `agg_exact_imp`: `∀x_0..x_{n-1}. recordExactShape(sels, agg_template)` (when `agg` is an aggregate)
#[derive(Clone, Copy)]
enum RealizationSpineStep {
    Forall,
    Imp,
}

#[allow(clippy::too_many_arguments)]
pub fn prove_realization_public_theorem(
    root: &Ctx,
    public_goal: &Term,
    pred_id: GlobalId,
    head_id: GlobalId,
    math_goal_imp: ProofImport<'_>,
    head_def_imp: ProofImport<'_>,
    pred_def_imp: ProofImport<'_>,
    agg_exact_opt: Option<(ProofImport<'_>, &[GlobalId])>,
) -> Build {
    let mut spine = Vec::new();
    prove_realization_rec(
        root,
        public_goal,
        0,
        0,
        &mut spine,
        pred_id,
        head_id,
        math_goal_imp,
        head_def_imp,
        pred_def_imp,
        agg_exact_opt,
    )
}

#[allow(clippy::too_many_arguments)]
fn prove_realization_rec(
    ctx: &Ctx,
    goal: &Term,
    var_count: usize,
    hyp_count: usize,
    spine: &mut Vec<RealizationSpineStep>,
    pred_id: GlobalId,
    head_id: GlobalId,
    math_goal_imp: ProofImport<'_>,
    head_def_imp: ProofImport<'_>,
    pred_def_imp: ProofImport<'_>,
    agg_exact_opt: Option<(ProofImport<'_>, &[GlobalId])>,
) -> Build {
    match goal {
        CanonicalTerm::Forall(ty, body) => {
            spine.push(RealizationSpineStep::Forall);
            let res = kh::introduce_foralls(ctx, std::slice::from_ref(ty), |inner| {
                prove_realization_rec(
                    inner,
                    body,
                    var_count + 1,
                    hyp_count,
                    spine,
                    pred_id,
                    head_id,
                    math_goal_imp,
                    head_def_imp,
                    pred_def_imp,
                    agg_exact_opt,
                )
            });
            spine.pop();
            res
        }
        CanonicalTerm::Imp(prem, concl) => {
            spine.push(RealizationSpineStep::Imp);
            let res = assume(ctx, prem, |inner| {
                prove_realization_rec(
                    inner,
                    concl,
                    var_count,
                    hyp_count + 1,
                    spine,
                    pred_id,
                    head_id,
                    math_goal_imp,
                    head_def_imp,
                    pred_def_imp,
                    agg_exact_opt,
                )
            });
            spine.pop();
            res
        }
        _ => {
            // `goal` is `M(head(head_args), struct_args...)`.
            let (pred_head, m_args) = goal.application_spine();
            if *pred_head != CanonicalTerm::Global(pred_id) || m_args.is_empty() {
                return Err("realization public goal head mismatch".into());
            }
            let head_app = m_args[0];
            let struct_params: Vec<Term> = m_args[1..].iter().map(|t| (*t).clone()).collect();
            let (h_sym, h_args_ref) = head_app.application_spine();
            if *h_sym != CanonicalTerm::Global(head_id) {
                return Err("realization public goal subject does not match head symbol".into());
            }
            let h_args: Vec<Term> = h_args_ref.iter().map(|t| (*t).clone()).collect();

            // 1. Replay the exact interleaved `Forall` / `Imp` spine onto `math_goal_imp`.
            let mut math_p = felix_kernel::imported_proof(ctx, math_goal_imp.0, math_goal_imp.1);
            let mut next_var = var_count;
            let mut next_hyp = hyp_count;
            for step in spine.iter() {
                match step {
                    RealizationSpineStep::Forall => {
                        next_var -= 1;
                        let v_scoped = ctx
                            .scoped_term(&CanonicalTerm::Bound(next_var))
                            .map_err(|e| format!("realization var check failed: {e:?}"))?;
                        math_p = felix_kernel::forall_elimination_proof(math_p, v_scoped)
                            .map_err(|e| format!("forall_elimination_proof failed: {e:?}"))?;
                    }
                    RealizationSpineStep::Imp => {
                        next_hyp -= 1;
                        let hp = indexed_hyp(ctx, next_hyp)?;
                        math_p = mp(math_p, hp)?;
                    }
                }
            }

            // 2. Specialize `head_def_imp` at `h_args` to obtain `head(h_args) = agg`.
            let head_eq_agg = use_import(ctx, head_def_imp, &h_args)?;
            let agg = match head_eq_agg.statement().term() {
                CanonicalTerm::Eq(CoreType::Set, _, r) => (**r).clone(),
                _ => return Err("realization head_def is not a Set equality".into()),
            };

            // 3. Collect premises for `M_body(agg, struct_params...)`.
            let mut premises = vec![math_p];
            if let Some((agg_exact_imp, selectors)) = agg_exact_opt {
                if let Some(entries) = recognize_record_aggregate(&agg) {
                    if entries.len() == selectors.len()
                        && entries
                            .iter()
                            .zip(selectors.iter())
                            .all(|((sid, _), expected)| sid == expected)
                    {
                        let vals: Vec<Term> = entries.into_iter().map(|(_, v)| v).collect();
                        let exact_p = use_import(ctx, agg_exact_imp, &vals)?;
                        let open_p = conjunction_left_proof(exact_p)
                            .map_err(|e| format!("realization exact left: {e:?}"))?;
                        premises.push(open_p);
                    }
                }
            }

            // 4. Specialize `pred_def_imp` at `(agg, struct_params...)`.
            let mut pred_args_agg = Vec::with_capacity(1 + struct_params.len());
            pred_args_agg.push(agg.clone());
            pred_args_agg.extend(struct_params.iter().cloned());
            let pred_eq_agg = use_import(ctx, pred_def_imp, &pred_args_agg)?;
            let pred_rhs_agg = match pred_eq_agg.statement().term() {
                CanonicalTerm::Eq(CoreType::Prop, _, r) => (**r).clone(),
                _ => return Err("realization pred_def is not a Prop equality".into()),
            };

            // 5. Assemble `M_body(agg, struct_params...)` and fold `M(agg, struct_params...)`.
            let body_p = derive_from_premises(ctx, &premises, &pred_rhs_agg)?;
            let m_agg_p = eq_mp(eq_sym(ctx, pred_eq_agg)?, body_p)?;

            // 6. Transport `M(agg, struct_params...)` along `agg = head(h_args)` to `M(head(h_args), struct_params...)`!
            let mut lam_app =
                CanonicalTerm::app(CanonicalTerm::Global(pred_id), CanonicalTerm::Bound(0));
            for sp in &struct_params {
                lam_app = CanonicalTerm::app(lam_app, shift(sp));
            }
            let transport_pred = CanonicalTerm::lam(CoreType::Set, lam_app);
            rewrite(ctx, eq_sym(ctx, head_eq_agg)?, &transport_pred, m_agg_p)
        }
    }
}

/// Helper to replay and verify any `BuiltProof` against `imports`.
pub fn replay_checked_proof(
    ctx: &Ctx,
    imports: &[FrozenCheckedCore<GlobalId>],
    built: &Proof,
) -> Result<FrozenCheckedCore<GlobalId>, String> {
    let closed = built
        .statement()
        .close()
        .ok_or_else(|| "built proof statement is not closed".to_string())?;
    crate::proof_archive::replay_closed_derivation(
        ctx.foundation(),
        ctx.global_typing(),
        imports,
        built.derivation(),
        &closed,
    )
    .map_err(|e| format!("independent kernel replay failed: {e:?}"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use felix_core::{check_canonical_core, checked_foundation};
    use felix_kernel::{ImportIx, ProofContext};

    use crate::identity::ObjectClosure;

    #[test]
    fn full_record_calculus_0_1_2_3_fields_replays_in_kernel() {
        let foundation = checked_foundation().unwrap();
        let mut closure = ObjectClosure::new();

        // Register 3 fields: carrier, mul, neutral
        let field_names = ["carrier", "mul", "neutral"];
        let mut sel_ids = Vec::new();
        let mut sel_digests = Vec::new();
        let mut sel_defs = Vec::new();
        let mut proj_ids = Vec::new();
        let mut proj_mems = Vec::new();
        let mut proj_entries = Vec::new();
        let mut proj_agrees = Vec::new();

        for name in field_names {
            let dig = field_selector_digest(0, "test_struct", name);
            let sel_body = field_selector_body(&dig);
            let gt0 = closure.global_typing();
            let sel_frozen = check_canonical_core(&gt0, &sel_body).unwrap();
            let sel_id = closure.register(format!("__sel_{name}"), CoreType::Set, Some(sel_frozen));
            let gt1 = closure.global_typing();
            let sel_def = check_canonical_core(
                &gt1,
                &CanonicalTerm::definition_equation_target(sel_id, &CoreType::Set, &sel_body),
            )
            .unwrap();

            let proj_ty = CoreType::arrow(CoreType::Set, CoreType::Set);
            let proj_body = field_projection_body(sel_id);
            let proj_frozen = check_canonical_core(&gt1, &proj_body).unwrap();
            let proj_id = closure.register(name.to_string(), proj_ty.clone(), Some(proj_frozen));
            let gt2 = closure.global_typing();
            let proj_def = check_canonical_core(
                &gt2,
                &CanonicalTerm::definition_equation_target(proj_id, &proj_ty, &proj_body),
            )
            .unwrap();

            let root = ProofContext::root(foundation.clone(), gt2.clone());
            let pm_proof =
                prove_projection_membership(&root, sel_id, proj_id, (ImportIx(0), &proj_def))
                    .unwrap();
            let pm_fact =
                replay_checked_proof(&root, std::slice::from_ref(&proj_def), &pm_proof).unwrap();

            let pe_proof =
                prove_projection_entry(&root, sel_id, proj_id, (ImportIx(0), &pm_fact)).unwrap();
            let pe_fact =
                replay_checked_proof(&root, std::slice::from_ref(&pm_fact), &pe_proof).unwrap();

            let pa_proof =
                prove_projection_agreement(&root, sel_id, proj_id, (ImportIx(0), &pe_fact))
                    .unwrap();
            let pa_fact =
                replay_checked_proof(&root, std::slice::from_ref(&pe_fact), &pa_proof).unwrap();

            sel_ids.push(sel_id);
            sel_digests.push(dig);
            sel_defs.push(sel_def);
            proj_ids.push(proj_id);
            proj_mems.push(pm_fact);
            proj_entries.push(pe_fact);
            proj_agrees.push(pa_fact);
        }

        let gt = closure.global_typing();
        let root = ProofContext::root(foundation.clone(), gt);

        // Pairwise selector distinctness
        let mut distinct_facts: Vec<((usize, usize), FrozenCheckedCore<GlobalId>)> = Vec::new();
        for i in 0..3 {
            for j in (i + 1)..3 {
                let p = prove_selector_pair_distinct(
                    &root,
                    sel_ids[i],
                    &sel_digests[i],
                    sel_ids[j],
                    &sel_digests[j],
                    (ImportIx(0), &sel_defs[i]),
                    (ImportIx(1), &sel_defs[j]),
                )
                .unwrap();
                let f =
                    replay_checked_proof(&root, &[sel_defs[i].clone(), sel_defs[j].clone()], &p)
                        .unwrap();
                distinct_facts.push(((i, j), f));
            }
        }

        // Test schema sizes 0, 1, 2, 3!
        for k in 0..=3 {
            let s = &sel_ids[..k];
            let pr = &proj_ids[..k];

            let pc_p = prove_aggregate_pair_coded(&root, s).unwrap();
            let pc_f = replay_checked_proof(&root, &[], &pc_p).unwrap();

            let sc_p = prove_aggregate_selector_closed(&root, s).unwrap();
            let sc_f = replay_checked_proof(&root, &[], &sc_p).unwrap();

            let mut entry_fs = Vec::new();
            let mut vu_fs = Vec::new();
            for i in 0..k {
                let ep = prove_aggregate_entry(&root, s, i).unwrap();
                entry_fs.push(replay_checked_proof(&root, &[], &ep).unwrap());

                let mut dimps_facts = Vec::new();
                let mut dimps_meta = Vec::new();
                for j in 0..k {
                    if i == j {
                        continue;
                    }
                    let (a, b, rev) = if i < j { (i, j, false) } else { (j, i, true) };
                    let f = distinct_facts
                        .iter()
                        .find(|((x, y), _)| *x == a && *y == b)
                        .unwrap()
                        .1
                        .clone();
                    let ix = ImportIx(dimps_facts.len());
                    dimps_facts.push(f);
                    dimps_meta.push((j, rev, ix));
                }
                let dimps: Vec<(usize, bool, ProofImport<'_>)> = dimps_meta
                    .iter()
                    .map(|(j, rev, ix)| (*j, *rev, (*ix, &dimps_facts[ix.0])))
                    .collect();
                let vup = prove_aggregate_value_unique(&root, s, i, &dimps).unwrap();
                vu_fs.push(replay_checked_proof(&root, &dimps_facts, &vup).unwrap());
            }

            let mut func_imports = vec![pc_f.clone(), sc_f.clone()];
            func_imports.extend(vu_fs.iter().cloned());
            let vu_refs: Vec<ProofImport<'_>> = (0..k)
                .map(|i| (ImportIx(2 + i), &func_imports[2 + i]))
                .collect();
            let af_p = prove_aggregate_functional(
                &root,
                s,
                (ImportIx(0), &func_imports[0]),
                (ImportIx(1), &func_imports[1]),
                &vu_refs,
            )
            .unwrap();
            let af_f = replay_checked_proof(&root, &func_imports, &af_p).unwrap();

            let mut exact_imports = vec![af_f.clone(), sc_f.clone()];
            exact_imports.extend(entry_fs.iter().cloned());
            let entry_refs: Vec<ProofImport<'_>> = (0..k)
                .map(|i| (ImportIx(2 + i), &exact_imports[2 + i]))
                .collect();
            let ae_p = prove_aggregate_exact(
                &root,
                s,
                (ImportIx(0), &exact_imports[0]),
                &entry_refs,
                (ImportIx(1), &exact_imports[1]),
            )
            .unwrap();
            let _ae_f = replay_checked_proof(&root, &exact_imports, &ae_p).unwrap();

            for i in 0..k {
                let ap_imports = vec![proj_entries[i].clone(), af_f.clone(), entry_fs[i].clone()];
                let ap_p = prove_aggregate_projection(
                    &root,
                    s,
                    i,
                    (ImportIx(0), &ap_imports[0]),
                    (ImportIx(1), &ap_imports[1]),
                    (ImportIx(2), &ap_imports[2]),
                )
                .unwrap();
                let _ap_f = replay_checked_proof(&root, &ap_imports, &ap_p).unwrap();
            }

            let rm_p = prove_reduct_membership(&root, s).unwrap();
            let rm_f = replay_checked_proof(&root, &[], &rm_p).unwrap();

            let re_p = prove_reduct_exact(&root, s, (ImportIx(0), &rm_f)).unwrap();
            let _re_f = replay_checked_proof(&root, std::slice::from_ref(&rm_f), &re_p).unwrap();

            let ri_p = prove_reduct_identity(&root, s, (ImportIx(0), &rm_f)).unwrap();
            let _ri_f = replay_checked_proof(&root, std::slice::from_ref(&rm_f), &ri_p).unwrap();

            for i in 0..k {
                let rp_imports = vec![proj_mems[i].clone(), rm_f.clone()];
                let rp_p = prove_reduct_projection(
                    &root,
                    s,
                    i,
                    pr[i],
                    (ImportIx(0), &rp_imports[0]),
                    (ImportIx(1), &rp_imports[1]),
                )
                .unwrap();
                let _rp_f = replay_checked_proof(&root, &rp_imports, &rp_p).unwrap();
            }

            let ext_imports: Vec<FrozenCheckedCore<GlobalId>> = proj_agrees[..k].to_vec();
            let pa_refs: Vec<ProofImport<'_>> =
                (0..k).map(|i| (ImportIx(i), &ext_imports[i])).collect();
            let ext_p = prove_projection_extensionality(&root, s, pr, &pa_refs).unwrap();
            let _ext_f = replay_checked_proof(&root, &ext_imports, &ext_p).unwrap();
        }
    }
}
