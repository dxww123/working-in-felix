//! Inductive sets, algebraic datatypes, and recursive definitions lowered via
//! HOTG `SetLfp`, `Sep`, `Repl`, and `LogicalSelect`
//! (`Felix.Checking.Inductive`, `Felix.Checking.Datatype`, `Felix.Checking.Recursion`).

use felix_core::{CanonicalTerm, CoreIntrinsicTag, CoreType};

use crate::identity::GlobalId;

/// Build the `SetLfp` fixed-point Core term `lfp(carrier, λS : Set. step(S))`.
///
/// `step_body` is a `Set`-valued term in a scope where the recursive set variable
/// `S` is at de Bruijn index `0`.
pub fn build_inductive_lfp_term(
    carrier: CanonicalTerm<GlobalId>,
    step_body: CanonicalTerm<GlobalId>,
) -> CanonicalTerm<GlobalId> {
    CanonicalTerm::app(
        CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::ISetLfp), carrier),
        CanonicalTerm::lam(CoreType::Set, step_body),
    )
}

/// Build the monotone step operator `Sep carrier (λx : Set. P_1(S, x) ∨ ... ∨ P_k(S, x))`
/// from a non-empty list of clause membership predicates (with `x` at index 0, `S` at index 1).
pub fn build_inductive_step_body(
    carrier_shifted_under_s: CanonicalTerm<GlobalId>,
    clause_predicates: Vec<CanonicalTerm<GlobalId>>,
) -> CanonicalTerm<GlobalId> {
    let disj = clause_predicates
        .into_iter()
        .reduce(CanonicalTerm::or)
        .unwrap_or(CanonicalTerm::Falsum);
    CanonicalTerm::app(
        CanonicalTerm::app(
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::Sep),
            carrier_shifted_under_s,
        ),
        CanonicalTerm::lam(CoreType::Set, disj),
    )
}

/// Build a tagged constructor application `OrderedPair(tag_numeral, payload)` for
/// algebraic datatypes (`Felix.Checking.Datatype.Construction`).
pub fn tagged_constructor_term(
    tag_index: usize,
    payload: CanonicalTerm<GlobalId>,
    suc_id: &GlobalId,
) -> CanonicalTerm<GlobalId> {
    tagged_constructor_term_opt(tag_index, payload, Some(suc_id))
}

/// Build a tagged constructor application `OrderedPair(tag_numeral, payload)`,
/// using `suc_id` when available or the canonical ordinal successor
/// `FamilyUnion (PairSet (PairSet t t) t)` otherwise.
pub fn tagged_constructor_term_opt(
    tag_index: usize,
    payload: CanonicalTerm<GlobalId>,
    suc_id: Option<&GlobalId>,
) -> CanonicalTerm<GlobalId> {
    let mut tag = CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty);
    for _ in 0..tag_index {
        tag = match suc_id {
            Some(id) => CanonicalTerm::app(CanonicalTerm::Global(*id), tag),
            None => crate::set_construction::canonical_set_insert(tag.clone(), tag),
        };
    }
    CanonicalTerm::app(
        CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::OrderedPair), tag),
        payload,
    )
}

/// Descriptor of one elaborated datatype constructor clause for law synthesis.
#[derive(Clone, Debug)]
pub struct DatatypeClauseSpec {
    pub name: String,
    pub ctor_id: GlobalId,
    /// Ordered argument domain specs: `None` = recursive (in datatype carrier),
    /// `Some(dom)` = fixed domain term in outer parameter scope `p_1..p_k`.
    pub arg_domains: Vec<Option<CanonicalTerm<GlobalId>>>,
}

/// Build the `SetLfp` definition term for a datatype carrier with `param_count`
/// set parameters `p_1..p_k` and clauses `clauses`.
pub fn build_datatype_lfp_term(
    param_count: usize,
    clauses: &[DatatypeClauseSpec],
) -> CanonicalTerm<GlobalId> {
    // Collect fixed domains + parameters into an ambient universe `UnivOf(base)`.
    let mut base_elems: Vec<CanonicalTerm<GlobalId>> =
        (0..param_count).rev().map(CanonicalTerm::Bound).collect();
    for cl in clauses {
        for dom in cl.arg_domains.iter().flatten() {
            base_elems.push(dom.clone());
        }
    }
    let base_set = crate::set_construction::finite_set_term(base_elems);
    let universe = CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::UnivOf), base_set);
    let universe_under_s = felix_core::shift_canonical(1, 0, &universe);

    // Inside `Sep universe_under_s (λx. ∨_i clause_pred_i)`:
    // Bound(0) = x, Bound(1) = S, Bound(2..2+param_count) = params
    let mut clause_preds = Vec::with_capacity(clauses.len());
    for cl in clauses {
        let m = cl.arg_domains.len();
        // Inside `∃a_1..a_m`: a_m = Bound(0), ..., a_1 = Bound(m-1), x = Bound(m), S = Bound(m+1), params = Bound(m+2..)
        let mut ctor_app = CanonicalTerm::Global(cl.ctor_id);
        for a_idx in (0..m).rev() {
            ctor_app = CanonicalTerm::app(ctor_app, CanonicalTerm::Bound(a_idx));
        }
        let mut body = CanonicalTerm::eq_term(CoreType::Set, CanonicalTerm::Bound(m), ctor_app);
        for (i, dom_opt) in cl.arg_domains.iter().enumerate().rev() {
            let a_var = CanonicalTerm::Bound(m - 1 - i);
            let dom_term = match dom_opt {
                None => CanonicalTerm::Bound(m + 1), // recursive S
                Some(d) => felix_core::shift_canonical(m + 2, 0, d),
            };
            let mem = CanonicalTerm::app(
                CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member), a_var),
                dom_term,
            );
            body = CanonicalTerm::and(mem, body);
        }
        for _ in 0..m {
            body = CanonicalTerm::exists(CoreType::Set, body);
        }
        clause_preds.push(body);
    }

    let step_body = build_inductive_step_body(universe_under_s, clause_preds);
    build_inductive_lfp_term(universe, step_body)
}

/// Build the introduction law for one datatype constructor clause:
/// `∀p_1..p_k. ∀a_1..a_m. a_1 ∈ D_1 → ... → a_m ∈ D_m → ctor(a_1..a_m) ∈ D(p_1..p_k)`.
pub fn build_datatype_intro_law(
    carrier_id: GlobalId,
    param_count: usize,
    clause: &DatatypeClauseSpec,
) -> CanonicalTerm<GlobalId> {
    let m = clause.arg_domains.len();
    let mut carrier_app = CanonicalTerm::Global(carrier_id);
    for p_idx in (0..param_count).rev() {
        carrier_app = CanonicalTerm::app(carrier_app, CanonicalTerm::Bound(m + p_idx));
    }
    let mut ctor_app = CanonicalTerm::Global(clause.ctor_id);
    for a_idx in (0..m).rev() {
        ctor_app = CanonicalTerm::app(ctor_app, CanonicalTerm::Bound(a_idx));
    }
    let mut body = CanonicalTerm::app(
        CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member), ctor_app),
        carrier_app.clone(),
    );
    for (i, dom_opt) in clause.arg_domains.iter().enumerate().rev() {
        let a_var = CanonicalTerm::Bound(m - 1 - i);
        let dom_term = match dom_opt {
            None => carrier_app.clone(),
            Some(d) => felix_core::shift_canonical(m, 0, d),
        };
        let mem = CanonicalTerm::app(
            CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member), a_var),
            dom_term,
        );
        body = CanonicalTerm::imp(mem, body);
    }
    for _ in 0..(m + param_count) {
        body = CanonicalTerm::forall(CoreType::Set, body);
    }
    body
}

/// Build the injectivity law for a constructor of arity `m > 0`:
/// `∀a_1..a_m. ∀b_1..b_m. c(a_1..a_m) = c(b_1..b_m) → (a_1 = b_1 ∧ ... ∧ a_m = b_m)`.
pub fn build_datatype_inj_law(clause: &DatatypeClauseSpec) -> Option<CanonicalTerm<GlobalId>> {
    let m = clause.arg_domains.len();
    if m == 0 {
        return None;
    }
    let mut lhs = CanonicalTerm::Global(clause.ctor_id);
    let mut rhs = CanonicalTerm::Global(clause.ctor_id);
    let mut eqs = Vec::with_capacity(m);
    for i in 0..m {
        let a_var = CanonicalTerm::Bound(2 * m - 1 - i);
        let b_var = CanonicalTerm::Bound(m - 1 - i);
        lhs = CanonicalTerm::app(lhs, a_var.clone());
        rhs = CanonicalTerm::app(rhs, b_var.clone());
        eqs.push(CanonicalTerm::eq_term(CoreType::Set, a_var, b_var));
    }
    let mut law = CanonicalTerm::imp(
        CanonicalTerm::eq_term(CoreType::Set, lhs, rhs),
        CanonicalTerm::conjunction(eqs),
    );
    for _ in 0..(2 * m) {
        law = CanonicalTerm::forall(CoreType::Set, law);
    }
    Some(law)
}

/// Build the disjointness law for two distinct constructors `c1` (arity `m1`) and `c2` (arity `m2`):
/// `∀a_1..a_{m1}. ∀b_1..b_{m2}. ¬(c1(a_1..a_{m1}) = c2(b_1..b_{m2}))`.
pub fn build_datatype_disjoint_law(
    c1: &DatatypeClauseSpec,
    c2: &DatatypeClauseSpec,
) -> CanonicalTerm<GlobalId> {
    let m1 = c1.arg_domains.len();
    let m2 = c2.arg_domains.len();
    let mut lhs = CanonicalTerm::Global(c1.ctor_id);
    for i in 0..m1 {
        lhs = CanonicalTerm::app(lhs, CanonicalTerm::Bound(m1 + m2 - 1 - i));
    }
    let mut rhs = CanonicalTerm::Global(c2.ctor_id);
    for i in 0..m2 {
        rhs = CanonicalTerm::app(rhs, CanonicalTerm::Bound(m2 - 1 - i));
    }
    let mut law = CanonicalTerm::not(CanonicalTerm::eq_term(CoreType::Set, lhs, rhs));
    for _ in 0..(m1 + m2) {
        law = CanonicalTerm::forall(CoreType::Set, law);
    }
    law
}

/// Build the cases elimination law for a datatype:
/// `∀p_1..p_k. ∀x. x ∈ D(p_1..p_k) → ∨_i (∃a_1..a_{m_i}. a_1 ∈ D_1 ∧ ... ∧ x = c_i(a_1..a_{m_i}))`.
pub fn build_datatype_cases_law(
    carrier_id: GlobalId,
    param_count: usize,
    clauses: &[DatatypeClauseSpec],
) -> CanonicalTerm<GlobalId> {
    // Under `∀p_1..p_k. ∀x`: x = Bound(0), params = Bound(1..=param_count)
    let mut carrier_at_x = CanonicalTerm::Global(carrier_id);
    for p_idx in (0..param_count).rev() {
        carrier_at_x = CanonicalTerm::app(carrier_at_x, CanonicalTerm::Bound(1 + p_idx));
    }
    let mut disjuncts = Vec::with_capacity(clauses.len());
    for cl in clauses {
        let m = cl.arg_domains.len();
        let mut ctor_app = CanonicalTerm::Global(cl.ctor_id);
        for a_idx in (0..m).rev() {
            ctor_app = CanonicalTerm::app(ctor_app, CanonicalTerm::Bound(a_idx));
        }
        let mut branch = CanonicalTerm::eq_term(CoreType::Set, CanonicalTerm::Bound(m), ctor_app);
        let carrier_under_a = felix_core::shift_canonical(m, 0, &carrier_at_x);
        for (i, dom_opt) in cl.arg_domains.iter().enumerate().rev() {
            let a_var = CanonicalTerm::Bound(m - 1 - i);
            let dom_term = match dom_opt {
                None => carrier_under_a.clone(),
                Some(d) => felix_core::shift_canonical(m + 1, 0, d),
            };
            let mem = CanonicalTerm::app(
                CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member), a_var),
                dom_term,
            );
            branch = CanonicalTerm::and(mem, branch);
        }
        for _ in 0..m {
            branch = CanonicalTerm::exists(CoreType::Set, branch);
        }
        disjuncts.push(branch);
    }
    let disj = disjuncts
        .into_iter()
        .reduce(CanonicalTerm::or)
        .unwrap_or(CanonicalTerm::Falsum);
    let x_in_d = CanonicalTerm::app(
        CanonicalTerm::app(
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
            CanonicalTerm::Bound(0),
        ),
        carrier_at_x,
    );
    let mut law = CanonicalTerm::forall(CoreType::Set, CanonicalTerm::imp(x_in_d, disj));
    for _ in 0..param_count {
        law = CanonicalTerm::forall(CoreType::Set, law);
    }
    law
}

/// Build the set-induction principle for a datatype:
/// `∀p_1..p_k. ∀C:Set. (step_1 → ... → step_r → ∀x. x ∈ D(p_1..p_k) → x ∈ C)`.
pub fn build_datatype_induct_law(
    carrier_id: GlobalId,
    param_count: usize,
    clauses: &[DatatypeClauseSpec],
) -> CanonicalTerm<GlobalId> {
    // Under `∀p_1..p_k. ∀C`: C = Bound(0), params = Bound(1..=param_count)
    let mut carrier_at_c = CanonicalTerm::Global(carrier_id);
    for p_idx in (0..param_count).rev() {
        carrier_at_c = CanonicalTerm::app(carrier_at_c, CanonicalTerm::Bound(1 + p_idx));
    }
    // Conclusion: `∀x. x ∈ D → x ∈ C` (under x: x = Bound(0), C = Bound(1), D shifted by 1)
    let concl = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::imp(
            CanonicalTerm::app(
                CanonicalTerm::app(
                    CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                    CanonicalTerm::Bound(0),
                ),
                felix_core::shift_canonical(1, 0, &carrier_at_c),
            ),
            CanonicalTerm::app(
                CanonicalTerm::app(
                    CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                    CanonicalTerm::Bound(0),
                ),
                CanonicalTerm::Bound(1),
            ),
        ),
    );

    let mut body = concl;
    for cl in clauses.iter().rev() {
        let m = cl.arg_domains.len();
        // Inside `∀a_1..a_m`: a_m = Bound(0)..a_1 = Bound(m-1), C = Bound(m), params = Bound(m+1..)
        let mut ctor_app = CanonicalTerm::Global(cl.ctor_id);
        for a_idx in (0..m).rev() {
            ctor_app = CanonicalTerm::app(ctor_app, CanonicalTerm::Bound(a_idx));
        }
        let mut step = CanonicalTerm::app(
            CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member), ctor_app),
            CanonicalTerm::Bound(m),
        );
        let carrier_under_a = felix_core::shift_canonical(m, 0, &carrier_at_c);
        for (i, dom_opt) in cl.arg_domains.iter().enumerate().rev() {
            let a_var = CanonicalTerm::Bound(m - 1 - i);
            match dom_opt {
                None => {
                    // Recursive arg: assume `a_i ∈ D` and `a_i ∈ C`
                    let mem_c = CanonicalTerm::app(
                        CanonicalTerm::app(
                            CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                            a_var.clone(),
                        ),
                        CanonicalTerm::Bound(m),
                    );
                    let mem_d = CanonicalTerm::app(
                        CanonicalTerm::app(
                            CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                            a_var,
                        ),
                        carrier_under_a.clone(),
                    );
                    step = CanonicalTerm::imp(mem_d, CanonicalTerm::imp(mem_c, step));
                }
                Some(d) => {
                    let mem_dom = CanonicalTerm::app(
                        CanonicalTerm::app(
                            CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                            a_var,
                        ),
                        felix_core::shift_canonical(m + 1, 0, d),
                    );
                    step = CanonicalTerm::imp(mem_dom, step);
                }
            }
        }
        for _ in 0..m {
            step = CanonicalTerm::forall(CoreType::Set, step);
        }
        body = CanonicalTerm::imp(step, body);
    }

    let mut law = CanonicalTerm::forall(CoreType::Set, body);
    for _ in 0..param_count {
        law = CanonicalTerm::forall(CoreType::Set, law);
    }
    law
}

/// Extract a totalized recursive function value `f(x)` from a functional graph
/// `G ⊆ D × R` via Hilbert selection `Select[Set] (λy : Set. OrderedPair(x, y) ∈ G)`.
pub fn graph_lookup_term(
    graph_shifted_under_y: CanonicalTerm<GlobalId>,
    arg_shifted_under_y: CanonicalTerm<GlobalId>,
) -> CanonicalTerm<GlobalId> {
    let pair = CanonicalTerm::app(
        CanonicalTerm::app(
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::OrderedPair),
            arg_shifted_under_y,
        ),
        CanonicalTerm::Bound(0),
    );
    let mem = CanonicalTerm::app(
        CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member), pair),
        graph_shifted_under_y,
    );
    CanonicalTerm::app(
        CanonicalTerm::LogicalSelect(CoreType::Set),
        CanonicalTerm::lam(CoreType::Set, mem),
    )
}
