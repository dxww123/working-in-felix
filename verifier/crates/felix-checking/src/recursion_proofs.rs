//! Kernel-replayed construction and validation for structural
//! `Block::RecursiveDefinition` declarations (`Felix.Checking.Recursion.*`).
//!
//! Uses verified operations and theorems from `recursion/well-founded-relation.tex`
//! (checking exact `CoreType`, definition ownership, and exact canonical theorem
//! targets — never trusting names blindly).
//!
//! Every emitted constructor equation/equivalence (`{marker}_{case}`) is proved
//! in `felix_kernel` from the datatype's checked laws + well-founded recursion
//! library theorems, and independently replayed via
//! `felix_kernel::replay_closed_derivation`.

use std::collections::{BTreeMap, BTreeSet};

use felix_core::{
    check_canonical_core, CanonicalTerm, CoreIntrinsicTag, CoreType, FoundationAxiomTag,
    FrozenCheckedCore,
};
use felix_kernel::{
    conjunction_introduction_proof, conjunction_left_proof, conjunction_right_proof,
    equality_congruence_lambda_proof,
};

use crate::datatype_proofs::{
    argument_terms, constructor_term, premise_terms, DatatypeClause, DatatypePremise,
};
use crate::identity::{GlobalId, ObjectClosure, ScopedTable};
use crate::kernel_helpers::{
    apply_conditions, assume, assume_premises, axiom, build_left_conj, characteristic,
    conjunctions, convert, disj_left, disjunctions, elim_left_disjunction, eliminate_witnesses,
    empty, eq_cong_app, eq_mp, eq_set, eq_sym, eq_trans, eq_transport, exists_i, exists_many,
    falsum_elim, foralls_typed, indexed_hyp, intro_left_disjunct, introduce_foralls,
    introduce_set_foralls, known, member, mp, neg_elim, ordered_pair, pair_set, parameters_at,
    prop_ext, reflexive, rewrite, sep, shift, shift_by, specialize, use_import, variables,
    weaken_from, with_proof, Build, Ctx, Proof, ProofImport, Term,
};

// ---------------------------------------------------------------------------
// 1. Verified library interface (`Recursion.Library`)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug)]
pub struct RelationOperations {
    pub relation_on: GlobalId,
    pub subset: GlobalId,
    pub product: GlobalId,
    pub relation: GlobalId,
    pub well_founded: GlobalId,
}

#[derive(Clone, Debug)]
pub struct RelationLaws<T> {
    pub relation_membership: T,
    pub relation_bound: T,
    pub binary_relation: T,
    pub induction_converse: T,
}

#[derive(Clone, Copy, Debug)]
pub struct GraphOperations {
    pub relations: RelationOperations,
    pub recursion: GlobalId,
    pub relation_step: GlobalId,
    pub history: GlobalId,
    pub graph_function: GlobalId,
    pub graph_apply: GlobalId,
    pub domain: GlobalId,
    pub restrict: GlobalId,
    pub predecessors: GlobalId,
}

#[derive(Clone, Debug)]
pub struct GraphLaws<T> {
    pub step_characterization: T,
    pub recursion_function: T,
    pub recursion_domain: T,
    pub recursion_specification: T,
    pub restriction_apply: T,
    pub predecessor_membership: T,
    pub graph_default: T,
}

#[derive(Clone, Debug)]
pub struct RecursionLibrary {
    pub ops: GraphOperations,
    pub relation_laws: RelationLaws<FrozenCheckedCore<GlobalId>>,
    pub graph_laws: GraphLaws<FrozenCheckedCore<GlobalId>>,
    pub law_names: Vec<String>,
}

#[derive(Clone, Copy, Debug)]
pub struct ConstructorLaws<'a> {
    pub intro: ProofImport<'a>,
    pub injective: Option<ProofImport<'a>>,
    /// `(later_clause_idx, distinct_import)` for `this_idx < later_idx`.
    pub distinct: &'a [(usize, ProofImport<'a>)],
}

fn invoke(gid: GlobalId, args: &[Term]) -> Term {
    args.iter().fold(CanonicalTerm::Global(gid), |acc, a| {
        CanonicalTerm::app(acc, a.clone())
    })
}

fn apply_all(f: Term, args: &[Term]) -> Term {
    args.iter()
        .fold(f, |acc, a| CanonicalTerm::app(acc, a.clone()))
}

fn edge(rel: Term, a: Term, b: Term) -> Term {
    member(ordered_pair(a, b), rel)
}

fn sets_arrow(n: usize, res: CoreType) -> CoreType {
    (0..n).fold(res, |acc, _| CoreType::arrow(CoreType::Set, acc))
}

fn branch_relation_type() -> CoreType {
    sets_arrow(3, CoreType::Prop)
}

fn progressive_rel(carrier: Term, r: Term, p: Term) -> Term {
    CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::imp(
            member(CanonicalTerm::Bound(0), shift(&carrier)),
            CanonicalTerm::imp(
                CanonicalTerm::forall(
                    CoreType::Set,
                    CanonicalTerm::imp(
                        CanonicalTerm::and(
                            member(CanonicalTerm::Bound(0), shift(&shift(&carrier))),
                            edge(
                                shift(&shift(&r)),
                                CanonicalTerm::Bound(0),
                                CanonicalTerm::Bound(1),
                            ),
                        ),
                        CanonicalTerm::app(shift(&shift(&p)), CanonicalTerm::Bound(0)),
                    ),
                ),
                CanonicalTerm::app(shift(&p), CanonicalTerm::Bound(0)),
            ),
        ),
    )
}

fn induction_principle(carrier: Term, r: Term) -> Term {
    CanonicalTerm::forall(
        CoreType::arrow(CoreType::Set, CoreType::Prop),
        CanonicalTerm::imp(
            progressive_rel(shift(&carrier), shift(&r), CanonicalTerm::Bound(0)),
            CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::imp(
                    member(CanonicalTerm::Bound(0), shift(&shift(&carrier))),
                    CanonicalTerm::app(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                ),
            ),
        ),
    )
}

pub fn relation_support_targets(ops: &RelationOperations) -> RelationLaws<Term> {
    let pred_ty = sets_arrow(2, CoreType::Prop);
    let formed = |a: Term, p: Term| invoke(ops.relation_on, &[a, p]);
    let bounded = |r: Term, a: Term| invoke(ops.subset, &[r, invoke(ops.product, &[a.clone(), a])]);
    let is_rel = |r: Term| CanonicalTerm::app(CanonicalTerm::Global(ops.relation), r);

    RelationLaws {
        relation_membership: foralls_typed(
            &[CoreType::Set, pred_ty.clone(), CoreType::Set, CoreType::Set],
            CanonicalTerm::eq_term(
                CoreType::Prop,
                edge(
                    formed(CanonicalTerm::Bound(3), CanonicalTerm::Bound(2)),
                    CanonicalTerm::Bound(1),
                    CanonicalTerm::Bound(0),
                ),
                CanonicalTerm::and(
                    CanonicalTerm::and(
                        member(CanonicalTerm::Bound(1), CanonicalTerm::Bound(3)),
                        member(CanonicalTerm::Bound(0), CanonicalTerm::Bound(3)),
                    ),
                    apply_all(
                        CanonicalTerm::Bound(2),
                        &[CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)],
                    ),
                ),
            ),
        ),
        relation_bound: foralls_typed(
            &[CoreType::Set, pred_ty],
            bounded(
                formed(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                CanonicalTerm::Bound(1),
            ),
        ),
        binary_relation: foralls_typed(
            &[CoreType::Set, CoreType::Set],
            CanonicalTerm::imp(
                bounded(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                is_rel(CanonicalTerm::Bound(1)),
            ),
        ),
        induction_converse: foralls_typed(
            &[CoreType::Set, CoreType::Set],
            CanonicalTerm::imp(
                is_rel(CanonicalTerm::Bound(1)),
                CanonicalTerm::imp(
                    induction_principle(CanonicalTerm::Bound(0), CanonicalTerm::Bound(1)),
                    invoke(
                        ops.well_founded,
                        &[CanonicalTerm::Bound(0), CanonicalTerm::Bound(1)],
                    ),
                ),
            ),
        ),
    }
}

fn unique_result_step(predicate: Term, elem: Term, h: Term) -> Term {
    CanonicalTerm::exists(
        CoreType::Set,
        CanonicalTerm::and(
            apply_all(
                shift(&predicate),
                &[shift(&elem), shift(&h), CanonicalTerm::Bound(0)],
            ),
            CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::imp(
                    apply_all(
                        shift_by(2, &predicate),
                        &[shift_by(2, &elem), shift_by(2, &h), CanonicalTerm::Bound(0)],
                    ),
                    eq_set(CanonicalTerm::Bound(0), CanonicalTerm::Bound(1)),
                ),
            ),
        ),
    )
}

pub fn graph_support_targets(ops: &GraphOperations) -> GraphLaws<Term> {
    let rels = ops.relations;
    let step = |a: Term, r: Term, s: Term| invoke(ops.relation_step, &[a, r, s]);
    let graph = invoke(
        ops.recursion,
        &[
            CanonicalTerm::Bound(1),
            CanonicalTerm::Bound(2),
            CanonicalTerm::Bound(0),
        ],
    );
    let rec_guard = |concl: Term| {
        foralls_typed(
            &[CoreType::Set, CoreType::Set],
            CanonicalTerm::imp(
                invoke(
                    rels.subset,
                    &[
                        CanonicalTerm::Bound(1),
                        invoke(
                            rels.product,
                            &[CanonicalTerm::Bound(0), CanonicalTerm::Bound(0)],
                        ),
                    ],
                ),
                CanonicalTerm::imp(
                    invoke(
                        rels.well_founded,
                        &[CanonicalTerm::Bound(0), CanonicalTerm::Bound(1)],
                    ),
                    CanonicalTerm::forall(branch_relation_type(), concl),
                ),
            ),
        )
    };

    GraphLaws {
        step_characterization: foralls_typed(
            &[CoreType::Set, CoreType::Set, branch_relation_type()],
            CanonicalTerm::eq_term(
                CoreType::Prop,
                step(
                    CanonicalTerm::Bound(2),
                    CanonicalTerm::Bound(1),
                    CanonicalTerm::Bound(0),
                ),
                CanonicalTerm::forall(
                    CoreType::Set,
                    CanonicalTerm::imp(
                        member(CanonicalTerm::Bound(0), CanonicalTerm::Bound(3)),
                        CanonicalTerm::forall(
                            CoreType::Set,
                            CanonicalTerm::imp(
                                invoke(
                                    ops.history,
                                    &[
                                        CanonicalTerm::Bound(4),
                                        CanonicalTerm::Bound(3),
                                        CanonicalTerm::Bound(1),
                                        CanonicalTerm::Bound(0),
                                    ],
                                ),
                                unique_result_step(
                                    CanonicalTerm::Bound(2),
                                    CanonicalTerm::Bound(1),
                                    CanonicalTerm::Bound(0),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        recursion_function: rec_guard(invoke(ops.graph_function, std::slice::from_ref(&graph))),
        recursion_domain: rec_guard(eq_set(
            invoke(ops.domain, std::slice::from_ref(&graph)),
            CanonicalTerm::Bound(1),
        )),
        recursion_specification: rec_guard(CanonicalTerm::imp(
            step(
                CanonicalTerm::Bound(1),
                CanonicalTerm::Bound(2),
                CanonicalTerm::Bound(0),
            ),
            CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::imp(
                    member(CanonicalTerm::Bound(0), CanonicalTerm::Bound(2)),
                    apply_all(
                        CanonicalTerm::Bound(1),
                        &[
                            CanonicalTerm::Bound(0),
                            invoke(
                                ops.restrict,
                                &[
                                    shift(&graph),
                                    invoke(
                                        ops.predecessors,
                                        &[CanonicalTerm::Bound(3), CanonicalTerm::Bound(0)],
                                    ),
                                ],
                            ),
                            invoke(ops.graph_apply, &[shift(&graph), CanonicalTerm::Bound(0)]),
                        ],
                    ),
                ),
            ),
        )),
        restriction_apply: foralls_typed(
            &[CoreType::Set, CoreType::Set, CoreType::Set],
            CanonicalTerm::imp(
                member(CanonicalTerm::Bound(2), CanonicalTerm::Bound(1)),
                eq_set(
                    invoke(
                        ops.graph_apply,
                        &[
                            invoke(
                                ops.restrict,
                                &[CanonicalTerm::Bound(0), CanonicalTerm::Bound(1)],
                            ),
                            CanonicalTerm::Bound(2),
                        ],
                    ),
                    invoke(
                        ops.graph_apply,
                        &[CanonicalTerm::Bound(0), CanonicalTerm::Bound(2)],
                    ),
                ),
            ),
        ),
        predecessor_membership: foralls_typed(
            &[CoreType::Set, CoreType::Set, CoreType::Set],
            CanonicalTerm::eq_term(
                CoreType::Prop,
                member(
                    CanonicalTerm::Bound(2),
                    invoke(
                        ops.predecessors,
                        &[CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)],
                    ),
                ),
                edge(
                    CanonicalTerm::Bound(1),
                    CanonicalTerm::Bound(2),
                    CanonicalTerm::Bound(0),
                ),
            ),
        ),
        graph_default: foralls_typed(
            &[CoreType::Set, CoreType::Set],
            CanonicalTerm::imp(
                CanonicalTerm::not(member(
                    CanonicalTerm::Bound(1),
                    invoke(ops.domain, &[CanonicalTerm::Bound(0)]),
                )),
                eq_set(
                    invoke(
                        ops.graph_apply,
                        &[CanonicalTerm::Bound(0), CanonicalTerm::Bound(1)],
                    ),
                    empty(),
                ),
            ),
        ),
    }
}

fn head_object_of_definition(term: &Term) -> Option<GlobalId> {
    fn app_head(t: &Term) -> Option<GlobalId> {
        match t {
            CanonicalTerm::App(f, _) => app_head(f),
            CanonicalTerm::Global(g) => Some(*g),
            _ => None,
        }
    }
    match term {
        CanonicalTerm::Forall(_, b) => head_object_of_definition(b),
        CanonicalTerm::Eq(CoreType::Prop, l, _) => {
            if let CanonicalTerm::App(mem_x, set) = l.as_ref() {
                if let CanonicalTerm::App(intr, _) = mem_x.as_ref() {
                    if matches!(
                        intr.as_ref(),
                        CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member)
                    ) {
                        return app_head(set);
                    }
                }
            }
            app_head(l)
        }
        CanonicalTerm::Eq(_, l, _) => app_head(l),
        _ => None,
    }
}

/// Load and strictly validate all 13 operations and 11 theorems from
/// `recursion/well-founded-relation.tex` (`Recursion.Library.loadRecursionLibrary`).
pub fn load_recursion_library(
    closure: &ObjectClosure,
    facts: &ScopedTable<String, FrozenCheckedCore<GlobalId>>,
    definition_facts: &BTreeMap<GlobalId, (String, FrozenCheckedCore<GlobalId>)>,
) -> Build<RecursionLibrary> {
    let gt = closure.global_typing();
    let load_op = |name: &str, expected_ty: CoreType| -> Build<GlobalId> {
        let def_fact = facts.get(name).ok_or_else(|| {
            format!(
                "structural recursion requires recursion/well-founded-relation.tex; missing {name}"
            )
        })?;
        let gid = head_object_of_definition(def_fact.term())
            .or_else(|| closure.lookup_name(name).map(|info| info.id))
            .ok_or_else(|| format!("recursion support definition has no ordinary head: {name}"))?;
        let actual_ty = closure
            .lookup_id(gid)
            .map(|info| info.core_type.clone())
            .ok_or_else(|| format!("recursion support operation missing from closure: {name}"))?;
        if actual_ty != expected_ty {
            return Err(format!(
                "recursion support operation `{name}` has type {actual_ty:?}, expected {expected_ty:?}"
            ));
        }
        // Verify checked definition ownership.
        let owned = definition_facts.get(&gid).is_some_and(|(m, _)| m == name)
            || closure
                .lookup_id(gid)
                .is_some_and(|info| info.definition.is_some());
        if !owned {
            return Err(format!(
                "recursion support operation lacks checked definition ownership: {name}"
            ));
        }
        Ok(gid)
    };

    let rel_ty = sets_arrow(2, CoreType::Prop);
    let step_ty = branch_relation_type();
    let relations = RelationOperations {
        relation_on: load_op(
            "logical_relation_on",
            CoreType::arrow(CoreType::Set, CoreType::arrow(rel_ty, CoreType::Set)),
        )?,
        subset: load_op("subseteq", sets_arrow(2, CoreType::Prop))?,
        product: load_op("times", sets_arrow(2, CoreType::Set))?,
        relation: load_op("relation", sets_arrow(1, CoreType::Prop))?,
        well_founded: load_op("well_founded_on", sets_arrow(2, CoreType::Prop))?,
    };
    let ops = GraphOperations {
        relations,
        recursion: load_op(
            "unbounded_relational_well_founded_recursion_op",
            sets_arrow(2, CoreType::arrow(step_ty.clone(), CoreType::Set)),
        )?,
        relation_step: load_op(
            "unbounded_recursive_relation_step_op",
            sets_arrow(2, CoreType::arrow(step_ty, CoreType::Prop)),
        )?,
        history: load_op(
            "unbounded_recursive_history_op",
            sets_arrow(4, CoreType::Prop),
        )?,
        graph_function: load_op("recursive_set_function_op", sets_arrow(1, CoreType::Prop))?,
        graph_apply: load_op("apply", sets_arrow(2, CoreType::Set))?,
        domain: load_op("dom", sets_arrow(1, CoreType::Set))?,
        restrict: load_op("restrl", sets_arrow(2, CoreType::Set))?,
        predecessors: load_op("downward_closure", sets_arrow(2, CoreType::Set))?,
    };

    let exp_rels = relation_support_targets(&relations);
    let exp_graphs = graph_support_targets(&ops);
    let mut law_names = Vec::new();
    let mut load_law = |name: &str, target: &Term| -> Build<FrozenCheckedCore<GlobalId>> {
        let expected = check_canonical_core(&gt, target)
            .map_err(|e| format!("expected target for `{name}` ill-typed: {e:?}"))?;
        let actual = facts.get(name).ok_or_else(|| {
            format!(
                "structural recursion requires recursion/well-founded-relation.tex; missing {name}"
            )
        })?;
        if actual != &expected {
            return Err(format!(
                "recursion support theorem `{name}` has an incompatible target\n  actual:   {:?}\n  expected: {:?}",
                actual.term(),
                expected.term()
            ));
        }
        law_names.push(name.to_string());
        Ok(actual.clone())
    };

    let relation_laws = RelationLaws {
        relation_membership: load_law(
            "logical_relation_on_membership",
            &exp_rels.relation_membership,
        )?,
        relation_bound: load_law("logical_relation_on_subseteq", &exp_rels.relation_bound)?,
        binary_relation: load_law("binary_relation_is_relation", &exp_rels.binary_relation)?,
        induction_converse: load_law(
            "well_founded_on_from_induction",
            &exp_rels.induction_converse,
        )?,
    };
    let graph_laws = GraphLaws {
        step_characterization: load_law(
            "unbounded_recursive_relation_step_iff",
            &exp_graphs.step_characterization,
        )?,
        recursion_function: load_law(
            "unbounded_relational_well_founded_recursion_function",
            &exp_graphs.recursion_function,
        )?,
        recursion_domain: load_law(
            "unbounded_relational_well_founded_recursion_domain",
            &exp_graphs.recursion_domain,
        )?,
        recursion_specification: load_law(
            "unbounded_relational_well_founded_recursion_specification",
            &exp_graphs.recursion_specification,
        )?,
        restriction_apply: load_law("restrl_apply", &exp_graphs.restriction_apply)?,
        predecessor_membership: load_law(
            "downward_closure_iff",
            &exp_graphs.predecessor_membership,
        )?,
        graph_default: load_law("function_apply_default", &exp_graphs.graph_default)?,
    };

    Ok(RecursionLibrary {
        ops,
        relation_laws,
        graph_laws,
        law_names,
    })
}

// ---------------------------------------------------------------------------
// 2. Branch & subterm terms (`Recursion.Construction` + `Recursion.Relation`)
// ---------------------------------------------------------------------------

pub fn recursive_slots(clause: &DatatypeClause) -> Vec<usize> {
    clause
        .argument_slots
        .iter()
        .copied()
        .filter(|&slot| matches!(clause.premises.get(slot), Some(DatatypePremise::Recursive)))
        .collect()
}

pub fn branch_type_for(result_ty: &CoreType, clause: &DatatypeClause) -> CoreType {
    let mut tys = vec![CoreType::Set; clause.argument_slots.len()];
    tys.extend(std::iter::repeat_n(
        result_ty.clone(),
        recursive_slots(clause).len(),
    ));
    tys.into_iter()
        .rev()
        .fold(result_ty.clone(), |acc, ty| CoreType::arrow(ty, acc))
}

pub fn branch_value(
    clause: &DatatypeClause,
    branch: &Term,
    evaluate: &Term,
    terms: &[Term],
) -> Build<Term> {
    let fields = argument_terms(clause, terms)?;
    let mut args = fields;
    for slot in recursive_slots(clause) {
        let child = terms
            .get(slot)
            .ok_or_else(|| format!("recursive field slot {slot} out of range"))?;
        args.push(CanonicalTerm::app(evaluate.clone(), child.clone()));
    }
    Ok(apply_all(branch.clone(), &args))
}

fn branch_descriptions(
    width: usize,
    carrier: &Term,
    clauses: &[DatatypeClause],
    branches: &[Term],
    evaluate: &Term,
    element: &Term,
    value: &Term,
) -> Build<Vec<Term>> {
    if clauses.len() != branches.len() {
        return Err("branch count does not match datatype".into());
    }
    let mut out = Vec::with_capacity(clauses.len());
    for (clause, branch) in clauses.iter().zip(branches.iter()) {
        let count = clause.premises.len();
        let terms = variables(count);
        let ctor = constructor_term(clause, &terms)?;
        let res = branch_value(
            clause,
            &shift_by(count, branch),
            &shift_by(count, evaluate),
            &terms,
        )?;
        let mut conds = premise_terms(width + count, &shift_by(count, carrier), clause, &terms);
        conds.push(eq_set(shift_by(count, element), ctor));
        conds.push(eq_set(shift_by(count, value), res));
        let body = conjunctions(conds);
        let ex = (0..count).fold(body, |acc, _| CanonicalTerm::exists(CoreType::Set, acc));
        out.push(ex);
    }
    Ok(out)
}

pub fn branch_relation(
    width: usize,
    carrier: &Term,
    clauses: &[DatatypeClause],
    branches: &[Term],
    evaluate: &Term,
    element: &Term,
    value: &Term,
) -> Build<Term> {
    Ok(disjunctions(branch_descriptions(
        width, carrier, clauses, branches, evaluate, element, value,
    )?))
}

fn unique_value(
    width: usize,
    carrier: &Term,
    clauses: &[DatatypeClause],
    branches: &[Term],
    evaluate: &Term,
    element: &Term,
) -> Build<Term> {
    let b1: Vec<Term> = branches.iter().map(shift).collect();
    let b2: Vec<Term> = branches.iter().map(|b| shift_by(2, b)).collect();
    let holds = branch_relation(
        width + 1,
        &shift(carrier),
        clauses,
        &b1,
        &shift(evaluate),
        &shift(element),
        &CanonicalTerm::Bound(0),
    )?;
    let other = branch_relation(
        width + 2,
        &shift_by(2, carrier),
        clauses,
        &b2,
        &shift_by(2, evaluate),
        &shift_by(2, element),
        &CanonicalTerm::Bound(0),
    )?;
    Ok(CanonicalTerm::exists(
        CoreType::Set,
        CanonicalTerm::and(
            holds,
            CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::imp(
                    other,
                    eq_set(CanonicalTerm::Bound(0), CanonicalTerm::Bound(1)),
                ),
            ),
        ),
    ))
}

fn subterm_descriptions(
    width: usize,
    carrier: &Term,
    clauses: &[DatatypeClause],
    child: &Term,
    parent: &Term,
) -> Build<Vec<Term>> {
    let mut out = Vec::with_capacity(clauses.len());
    for clause in clauses {
        let count = clause.premises.len();
        let terms = variables(count);
        let ctor = constructor_term(clause, &terms)?;
        let mut child_eqs = Vec::new();
        for slot in recursive_slots(clause) {
            let c_term = terms
                .get(slot)
                .ok_or_else(|| format!("recursive slot {slot} out of range"))?;
            child_eqs.push(eq_set(shift_by(count, child), c_term.clone()));
        }
        let mut conds = premise_terms(width + count, &shift_by(count, carrier), clause, &terms);
        conds.push(eq_set(shift_by(count, parent), ctor));
        conds.push(disjunctions(child_eqs));
        let body = conjunctions(conds);
        let ex = (0..count).fold(body, |acc, _| CanonicalTerm::exists(CoreType::Set, acc));
        out.push(ex);
    }
    Ok(out)
}

pub fn subterm_predicate(
    width: usize,
    carrier: &Term,
    clauses: &[DatatypeClause],
    child: &Term,
    parent: &Term,
) -> Build<Term> {
    Ok(disjunctions(subterm_descriptions(
        width, carrier, clauses, child, parent,
    )?))
}

pub fn subterm_lambda(width: usize, carrier: &Term, clauses: &[DatatypeClause]) -> Build<Term> {
    let body = subterm_predicate(
        width + 2,
        &shift_by(2, carrier),
        clauses,
        &CanonicalTerm::Bound(1),
        &CanonicalTerm::Bound(0),
    )?;
    Ok(CanonicalTerm::lam(
        CoreType::Set,
        CanonicalTerm::lam(CoreType::Set, body),
    ))
}

pub fn subterm_relation(
    width: usize,
    ops: &RelationOperations,
    carrier: &Term,
    clauses: &[DatatypeClause],
) -> Build<Term> {
    let pred = subterm_lambda(width, carrier, clauses)?;
    Ok(invoke(ops.relation_on, &[carrier.clone(), pred]))
}

pub fn branch_graph_relation(
    width: usize,
    ops: &GraphOperations,
    carrier: &Term,
    clauses: &[DatatypeClause],
    branches: &[Term],
) -> Build<Term> {
    let b3: Vec<Term> = branches.iter().map(|b| shift_by(3, b)).collect();
    let evaluate = CanonicalTerm::lam(
        CoreType::Set,
        invoke(
            ops.graph_apply,
            &[CanonicalTerm::Bound(2), CanonicalTerm::Bound(0)],
        ),
    );
    let body = branch_relation(
        width + 3,
        &shift_by(3, carrier),
        clauses,
        &b3,
        &evaluate,
        &CanonicalTerm::Bound(2),
        &CanonicalTerm::Bound(0),
    )?;
    Ok(CanonicalTerm::lam(
        CoreType::Set,
        CanonicalTerm::lam(CoreType::Set, CanonicalTerm::lam(CoreType::Set, body)),
    ))
}

pub fn recursion_graph(
    width: usize,
    ops: &GraphOperations,
    carrier: &Term,
    clauses: &[DatatypeClause],
    branches: &[Term],
) -> Build<Term> {
    let r = subterm_relation(width, &ops.relations, carrier, clauses)?;
    let step = branch_graph_relation(width, ops, carrier, clauses, branches)?;
    Ok(invoke(ops.recursion, &[carrier.clone(), r, step]))
}

// ---------------------------------------------------------------------------
// 3. Prop recursion encoding/decoding (`Recursion.Proposition`)
// ---------------------------------------------------------------------------

pub fn encode_prop(prop: &Term) -> Term {
    let sing = pair_set(empty(), empty());
    sep(sing, CanonicalTerm::lam(CoreType::Set, shift(prop)))
}

pub fn decode_prop(x: &Term) -> Term {
    member(empty(), x.clone())
}

pub fn decoded_evaluator(eval: &Term) -> Term {
    CanonicalTerm::lam(
        CoreType::Set,
        decode_prop(&CanonicalTerm::app(shift(eval), CanonicalTerm::Bound(0))),
    )
}

pub fn encode_branch(clause: &DatatypeClause, branch: &Term) -> Term {
    let fields = clause.argument_slots.len();
    let rec = recursive_slots(clause).len();
    let count = fields + rec;
    let mut args = Vec::with_capacity(count);
    for i in (rec..count).rev() {
        args.push(CanonicalTerm::Bound(i));
    }
    for i in (0..rec).rev() {
        args.push(decode_prop(&CanonicalTerm::Bound(i)));
    }
    let res = apply_all(shift_by(count, branch), &args);
    let encoded = encode_prop(&res);
    (0..count).fold(encoded, |acc, _| CanonicalTerm::lam(CoreType::Set, acc))
}

pub fn prove_decode_encode(ctx: &Ctx, prop: &Term) -> Build {
    let sing = pair_set(empty(), empty());
    let in_sing = member(empty(), sing.clone());
    let pred = CanonicalTerm::lam(CoreType::Set, shift(prop));
    let refl_e = reflexive(ctx, &empty())?;
    let alt = disj_left(ctx, refl_e, &eq_set(empty(), empty()))?;
    let mem_sing = characteristic(
        ctx,
        FoundationAxiomTag::PairSetCharacteristic,
        &[empty(), empty(), empty()],
        true,
        alt,
    )?;
    let sep_eq = axiom(
        ctx,
        FoundationAxiomTag::SeparationCharacteristic,
        &[sing, pred, empty()],
    )?;
    let norm = convert(
        ctx,
        &CanonicalTerm::eq_term(
            CoreType::Prop,
            decode_prop(&encode_prop(prop)),
            CanonicalTerm::and(in_sing, prop.clone()),
        ),
        sep_eq,
    )?;
    with_proof(ctx, norm, |ctx1| {
        let norm_from_bottom = ctx1.hypotheses().len();
        with_proof(ctx1, mem_sing, |ctx2| {
            let mem_from_bottom = ctx2.hypotheses().len();
            let dec_enc = decode_prop(&encode_prop(prop));
            let fwd = assume(ctx2, &dec_enc, |c| {
                let h = indexed_hyp(c, 0)?;
                let n = indexed_hyp(c, c.hypotheses().len() - norm_from_bottom)?;
                let both = eq_mp(n, h)?;
                conjunction_right_proof(both).map_err(|e| format!("{e:?}"))
            })?;
            let bwd = assume(ctx2, prop, |c| {
                let h = indexed_hyp(c, 0)?;
                let m = indexed_hyp(c, c.hypotheses().len() - mem_from_bottom)?;
                let n = indexed_hyp(c, c.hypotheses().len() - norm_from_bottom)?;
                let both = conjunction_introduction_proof(m, h).map_err(|e| format!("{e:?}"))?;
                let n_rev = eq_sym(c, n)?;
                eq_mp(n_rev, both)
            })?;
            prop_ext(ctx2, &dec_enc, prop, fwd, bwd)
        })
    })
}

pub fn prove_decoded_equation(
    ctx: &Ctx,
    clause: &DatatypeClause,
    branch: &Term,
    set_evaluator: &Term,
    terms: &[Term],
    set_eq: Proof,
) -> Build {
    let ctor = constructor_term(clause, terms)?;
    let eval = decoded_evaluator(set_evaluator);
    let res = branch_value(clause, branch, &eval, terms)?;
    let decoder = reflexive(
        ctx,
        &CanonicalTerm::lam(CoreType::Set, decode_prop(&CanonicalTerm::Bound(0))),
    )?;
    let cong = eq_cong_app(decoder, set_eq)?;
    let norm = convert(
        ctx,
        &CanonicalTerm::eq_term(
            CoreType::Prop,
            CanonicalTerm::app(eval, ctor),
            decode_prop(&encode_prop(&res)),
        ),
        cong,
    )?;
    let dec = prove_decode_encode(ctx, &res)?;
    eq_trans(ctx, norm, dec)
}

// ---------------------------------------------------------------------------
// 4. Kernel proof builders (`Construction`, `Relation`, `Graph`, `Definition`)
// ---------------------------------------------------------------------------

fn split_left_conj(mut p: Proof, count: usize) -> Build<Vec<Proof>> {
    if count == 0 {
        return Ok(Vec::new());
    }
    let mut rev = Vec::with_capacity(count);
    for _ in 1..count {
        rev.push(conjunction_right_proof(p.clone()).map_err(|e| format!("{e:?}"))?);
        p = conjunction_left_proof(p).map_err(|e| format!("{e:?}"))?;
    }
    rev.push(p);
    rev.reverse();
    Ok(rev)
}

fn constructor_clash(
    ctx: &Ctx,
    clauses: &[DatatypeClause],
    laws: &[ConstructorLaws<'_>],
    (left_idx, left_terms): (usize, &[Term]),
    (right_idx, right_terms): (usize, &[Term]),
    same: Proof,
) -> Build {
    let left_fields = argument_terms(&clauses[left_idx], left_terms)?;
    let right_fields = argument_terms(&clauses[right_idx], right_terms)?;
    let (earlier, later) = if left_idx < right_idx {
        (left_idx, right_idx)
    } else {
        (right_idx, left_idx)
    };
    let distinct = laws[earlier]
        .distinct
        .iter()
        .find(|(idx, _)| *idx == later)
        .map(|(_, imp)| *imp)
        .ok_or_else(|| "constructor distinctness law is missing".to_string())?;
    let (args, eq) = if left_idx < right_idx {
        let mut a = left_fields;
        a.extend(right_fields);
        (a, same)
    } else {
        let mut a = right_fields;
        a.extend(left_fields);
        (a, eq_sym(ctx, same)?)
    };
    let neq = use_import(ctx, distinct, &args)?;
    neg_elim(ctx, eq, neq)
}

fn field_equalities(
    ctx: &Ctx,
    clause: &DatatypeClause,
    laws: &ConstructorLaws<'_>,
    left_terms: &[Term],
    right_terms: &[Term],
    same: Proof,
) -> Build<Vec<Proof>> {
    let left_fields = argument_terms(clause, left_terms)?;
    let right_fields = argument_terms(clause, right_terms)?;
    if left_fields.is_empty() {
        return Ok(Vec::new());
    }
    let inj_imp = laws
        .injective
        .ok_or_else(|| "constructor injectivity law is missing".to_string())?;
    let mut args = left_fields.clone();
    args.extend(right_fields);
    let inj = use_import(ctx, inj_imp, &args)?;
    let eq_conj = mp(inj, same)?;
    split_left_conj(eq_conj, left_fields.len())
}

fn branch_congruence(
    ctx: &Ctx,
    clause: &DatatypeClause,
    branch: &Term,
    evaluate: &Term,
    equalities: &[Proof],
) -> Build {
    let mut acc = reflexive(ctx, branch)?;
    let eval_refl = reflexive(ctx, evaluate)?;
    let rec_slots = recursive_slots(clause);
    let mut rec_eqs = Vec::new();
    for (&slot, eq_p) in clause.argument_slots.iter().zip(equalities.iter()) {
        if rec_slots.contains(&slot) {
            rec_eqs.push(eq_cong_app(eval_refl.clone(), eq_p.clone())?);
        }
    }
    for eq_p in equalities.iter().cloned().chain(rec_eqs) {
        acc = eq_cong_app(acc, eq_p)?;
    }
    Ok(acc)
}

pub fn prove_stored_child(
    ctx: &Ctx,
    carrier: &Term,
    clauses: &[DatatypeClause],
    index: usize,
    terms: &[Term],
    child_idx: usize,
) -> Build {
    let clause = &clauses[index];
    let ctor = constructor_term(clause, terms)?;
    let rec_slots = recursive_slots(clause);
    let children: Vec<Term> = rec_slots.iter().map(|&s| terms[s].clone()).collect();
    let child = &children[child_idx];
    let width = ctx.types().len();
    let descs = subterm_descriptions(width, carrier, clauses, child, &ctor)?;
    let mut parts = Vec::new();
    for g in premise_terms(width, carrier, clause, terms) {
        parts.push(known(ctx, &g)?);
    }
    parts.push(reflexive(ctx, &ctor)?);
    let child_eqs: Vec<Term> = children
        .iter()
        .map(|c| eq_set(child.clone(), c.clone()))
        .collect();
    let choice = intro_left_disjunct(ctx, child_idx, &child_eqs, reflexive(ctx, child)?)?;
    parts.push(choice);
    let body = build_left_conj(ctx, parts)?;
    let ex = exists_many(ctx, &descs[index], terms, body)?;
    intro_left_disjunct(ctx, index, &descs, ex)
}

fn predecessor_property(
    width: usize,
    carrier: &Term,
    clauses: &[DatatypeClause],
    pred: &Term,
    parent: &Term,
) -> Build<Term> {
    let edge = subterm_predicate(
        width + 1,
        &shift(carrier),
        clauses,
        &CanonicalTerm::Bound(0),
        &shift(parent),
    )?;
    Ok(CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::imp(
            edge,
            CanonicalTerm::app(shift(pred), CanonicalTerm::Bound(0)),
        ),
    ))
}

fn progressive_property(
    width: usize,
    carrier: &Term,
    clauses: &[DatatypeClause],
    pred: &Term,
) -> Build<Term> {
    let preds = predecessor_property(
        width + 1,
        &shift(carrier),
        clauses,
        &shift(pred),
        &CanonicalTerm::Bound(0),
    )?;
    Ok(CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::imp(
            member(CanonicalTerm::Bound(0), shift(carrier)),
            CanonicalTerm::imp(
                preds,
                CanonicalTerm::app(shift(pred), CanonicalTerm::Bound(0)),
            ),
        ),
    ))
}

fn prove_predecessor_property(
    root: &Ctx,
    carrier: &Term,
    clauses: &[DatatypeClause],
    laws: &[ConstructorLaws<'_>],
    pred: &Term,
    index: usize,
    terms: &[Term],
) -> Build {
    let clause = &clauses[index];
    let ctor = constructor_term(clause, terms)?;
    introduce_set_foralls(root, 1, |ctx_c| {
        let child = CanonicalTerm::Bound(0);
        let d_c = weaken_from(root, ctx_c, carrier);
        let ctor_c = weaken_from(root, ctx_c, &ctor);
        let descs = subterm_descriptions(ctx_c.types().len(), &d_c, clauses, &child, &ctor_c)?;
        let disj = disjunctions(descs.clone());
        assume(ctx_c, &disj, |ctx| {
            let rel = indexed_hyp(ctx, 0)?;
            let target = CanonicalTerm::app(weaken_from(root, ctx, pred), child.clone());
            elim_left_disjunction(
                ctx,
                &descs,
                rel,
                &target,
                &|other_ctx, other_idx, desc_p| {
                    let other = &clauses[other_idx];
                    eliminate_witnesses(
                        other_ctx,
                        other.premises.len(),
                        desc_p,
                        &target,
                        |cmp_ctx| {
                            let left_terms: Vec<Term> = terms
                                .iter()
                                .map(|t| weaken_from(root, cmp_ctx, t))
                                .collect();
                            let right_terms = variables(other.premises.len());
                            let y = weaken_from(ctx_c, cmp_ctx, &child);
                            let p = weaken_from(root, cmp_ctx, pred);
                            let right_ctor = constructor_term(other, &right_terms)?;
                            let left_ctor = weaken_from(root, cmp_ctx, &ctor);
                            let same = known(cmp_ctx, &eq_set(left_ctor, right_ctor))?;
                            let tgt = CanonicalTerm::app(p.clone(), y.clone());
                            if index != other_idx {
                                let contra = constructor_clash(
                                    cmp_ctx,
                                    clauses,
                                    laws,
                                    (index, &left_terms),
                                    (other_idx, &right_terms),
                                    same,
                                )?;
                                falsum_elim(cmp_ctx, contra, &tgt)
                            } else {
                                let eqs = field_equalities(
                                    cmp_ctx,
                                    clause,
                                    &laws[index],
                                    &left_terms,
                                    &right_terms,
                                    same,
                                )?;
                                let rec_slots = recursive_slots(clause);
                                let children: Vec<Term> =
                                    rec_slots.iter().map(|&s| right_terms[s].clone()).collect();
                                let alts: Vec<Term> = children
                                    .iter()
                                    .map(|c| eq_set(y.clone(), c.clone()))
                                    .collect();
                                let choice = known(cmp_ctx, &disjunctions(alts.clone()))?;
                                // Store all field equalities as hypotheses so they remain valid inside `elim_left_disjunction`.
                                elim_left_disjunction(
                                    cmp_ctx,
                                    &alts,
                                    choice,
                                    &tgt,
                                    &|chosen_ctx, child_idx, y_eq_rchild| {
                                        let slot = rec_slots[child_idx];
                                        let pos = clause
                                            .argument_slots
                                            .iter()
                                            .position(|&s| s == slot)
                                            .ok_or_else(|| {
                                                "recursive slot not in argument_slots".to_string()
                                            })?;
                                        // Re-derive `left_field = right_field` cleanly in `chosen_ctx` (hypotheses may have been added).
                                        let same_here = known(
                                            chosen_ctx,
                                            &eq_set(
                                                weaken_from(root, chosen_ctx, &ctor),
                                                constructor_term(other, &right_terms)?,
                                            ),
                                        )?;
                                        let eqs_here = field_equalities(
                                            chosen_ctx,
                                            clause,
                                            &laws[index],
                                            &left_terms,
                                            &right_terms,
                                            same_here,
                                        )?;
                                        let _ = &eqs;
                                        let field_eq = eqs_here[pos].clone();
                                        let field = &left_terms[slot];
                                        let orig = known(
                                            chosen_ctx,
                                            &CanonicalTerm::app(p.clone(), field.clone()),
                                        )?;
                                        let bwd = eq_sym(chosen_ctx, field_eq)?;
                                        let to_field = eq_trans(chosen_ctx, y_eq_rchild, bwd)?;
                                        let to_child = eq_sym(chosen_ctx, to_field)?;
                                        eq_transport(chosen_ctx, to_child, &p, orig)
                                    },
                                )
                            }
                        },
                    )
                },
            )
        })
    })
}

pub fn prove_subterm_induction(
    root: &Ctx,
    parameters: &[Term],
    carrier: &Term,
    clauses: &[DatatypeClause],
    pred_induct_law: ProofImport<'_>,
    laws: &[ConstructorLaws<'_>],
) -> Build {
    introduce_foralls(
        root,
        &[CoreType::arrow(CoreType::Set, CoreType::Prop)],
        |ctx_p| {
            let d = weaken_from(root, ctx_p, carrier);
            let pred = CanonicalTerm::Bound(0);
            let prog = progressive_property(ctx_p.types().len(), &d, clauses, &pred)?;
            assume(ctx_p, &prog, |ctx| {
                let mut branch_proofs = Vec::with_capacity(clauses.len());
                for (index, clause) in clauses.iter().enumerate() {
                    let bp = introduce_set_foralls(ctx, clause.premises.len(), |ctx_f| {
                        let terms = variables(clause.premises.len());
                        let d_f = weaken_from(ctx_p, ctx_f, &d);
                        let p_f = weaken_from(ctx_p, ctx_f, &pred);
                        let guards = premise_terms(ctx_f.types().len(), &d_f, clause, &terms);
                        let mut hyps = guards.clone();
                        for (prem, t) in clause.premises.iter().zip(terms.iter()) {
                            if matches!(prem, DatatypePremise::Recursive) {
                                hyps.push(CanonicalTerm::app(p_f.clone(), t.clone()));
                            }
                        }
                        assume_premises(ctx_f, &hyps, |ctx_h| {
                            let mut intro_args: Vec<Term> = parameters
                                .iter()
                                .map(|p| weaken_from(root, ctx_h, p))
                                .collect();
                            intro_args.extend(terms.iter().cloned());
                            let intro = use_import(ctx_h, laws[index].intro, &intro_args)?;
                            let mut g_proofs = Vec::with_capacity(guards.len());
                            for g in &guards {
                                g_proofs.push(known(ctx_h, g)?);
                            }
                            let in_carrier = apply_conditions(ctx_h, intro, g_proofs)?;
                            let ctor = constructor_term(clause, &terms)?;
                            let step = known(ctx_h, &weaken_from(ctx, ctx_h, &prog))?;
                            let inst = specialize(ctx_h, step, &[ctor])?;
                            let at_ctor = mp(inst, in_carrier)?;
                            let preds = prove_predecessor_property(
                                ctx_h, &d_f, clauses, laws, &p_f, index, &terms,
                            )?;
                            mp(at_ctor, preds)
                        })
                    })?;
                    branch_proofs.push(bp);
                }
                let mut ind_args: Vec<Term> = parameters
                    .iter()
                    .map(|p| weaken_from(root, ctx, p))
                    .collect();
                ind_args.push(pred.clone());
                let ind = use_import(ctx, pred_induct_law, &ind_args)?;
                let closed = build_left_conj(ctx, branch_proofs)?;
                mp(ind, closed)
            })
        },
    )
}

pub fn prove_subterm_well_founded(
    root: &Ctx,
    ops: &RelationOperations,
    laws: &RelationLaws<ProofImport<'_>>,
    carrier: &Term,
    clauses: &[DatatypeClause],
    subterm_ind: ProofImport<'_>,
    args: &[Term],
) -> Build {
    let width = root.types().len();
    let pred_lam = subterm_lambda(width, carrier, clauses)?;
    let r = subterm_relation(width, ops, carrier, clauses)?;
    let bounded = use_import(
        root,
        laws.relation_bound,
        &[carrier.clone(), pred_lam.clone()],
    )?;
    let binary = use_import(root, laws.binary_relation, &[r.clone(), carrier.clone()])?;
    let is_rel = mp(binary, bounded)?;

    let ord_ind = introduce_foralls(
        root,
        &[CoreType::arrow(CoreType::Set, CoreType::Prop)],
        |ctx_p| {
            let d = shift(carrier);
            let r1 = shift(&r);
            let p = CanonicalTerm::Bound(0);
            let prog = progressive_rel(d.clone(), r1.clone(), p.clone());
            assume(ctx_p, &prog, |ctx_pr| {
                let steps = introduce_set_foralls(ctx_pr, 1, |ctx_par| {
                    let d1 = shift(&d);
                    let p1 = shift(&p);
                    let parent = CanonicalTerm::Bound(0);
                    assume(ctx_par, &member(parent.clone(), d1.clone()), |ctx_m| {
                        let children = subterm_predicate(
                            width + 3,
                            &shift(&d1),
                            clauses,
                            &CanonicalTerm::Bound(0),
                            &shift(&parent),
                        )?;
                        let hyps_t = CanonicalTerm::forall(
                            CoreType::Set,
                            CanonicalTerm::imp(
                                children,
                                CanonicalTerm::app(shift(&p1), CanonicalTerm::Bound(0)),
                            ),
                        );
                        assume(ctx_m, &hyps_t, |ctx_ch| {
                            let preds = introduce_set_foralls(ctx_ch, 1, |ctx_c| {
                                let child = CanonicalTerm::Bound(0);
                                let parent1 = shift(&parent);
                                let d2 = shift(&d1);
                                let r3 = shift_by(3, &r);
                                let prem = CanonicalTerm::and(
                                    member(child.clone(), d2.clone()),
                                    edge(r3.clone(), child.clone(), parent1.clone()),
                                );
                                assume(ctx_c, &prem, |c| {
                                    let mem_law = use_import(
                                        c,
                                        laws.relation_membership,
                                        &[
                                            d2.clone(),
                                            shift_by(3, &pred_lam),
                                            child.clone(),
                                            parent1.clone(),
                                        ],
                                    )?;
                                    let ge = known(
                                        c,
                                        &edge(r3.clone(), child.clone(), parent1.clone()),
                                    )?;
                                    let desc = eq_mp(mem_law, ge)?;
                                    let log_edge = conjunction_right_proof(desc)
                                        .map_err(|e| format!("{e:?}"))?;
                                    let ih = known(c, &shift(&hyps_t))?;
                                    let inst = specialize(c, ih, std::slice::from_ref(&child))?;
                                    let child_desc = subterm_predicate(
                                        width + 3,
                                        &d2,
                                        clauses,
                                        &child,
                                        &parent1,
                                    )?;
                                    let conv = convert(c, &child_desc, log_edge)?;
                                    mp(inst, conv)
                                })
                            })?;
                            let step = known(ctx_ch, &shift(&prog))?;
                            let at_par = specialize(ctx_ch, step, std::slice::from_ref(&parent))?;
                            let in_car = known(ctx_ch, &member(parent.clone(), d1.clone()))?;
                            let app = mp(at_par, in_car)?;
                            mp(app, preds)
                        })
                    })
                })?;
                let mut si_args: Vec<Term> = args.iter().map(shift).collect();
                si_args.push(p);
                let spec = use_import(ctx_pr, subterm_ind, &si_args)?;
                mp(spec, steps)
            })
        },
    )?;

    let conv = use_import(root, laws.induction_converse, &[r, carrier.clone()])?;
    let needs_ind = mp(conv, is_rel)?;
    mp(needs_ind, ord_ind)
}

pub fn prove_branch_functionality(
    root: &Ctx,
    parameters: &[Term],
    carrier: &Term,
    clauses: &[DatatypeClause],
    branches: &[Term],
    cases_law: ProofImport<'_>,
    laws: &[ConstructorLaws<'_>],
) -> Build {
    introduce_foralls(
        root,
        &[CoreType::Set, CoreType::arrow(CoreType::Set, CoreType::Set)],
        |ctx| {
            let elem = CanonicalTerm::Bound(1);
            let eval = CanonicalTerm::Bound(0);
            let d = weaken_from(root, ctx, carrier);
            let bs: Vec<Term> = branches.iter().map(|b| weaken_from(root, ctx, b)).collect();
            assume(ctx, &member(elem.clone(), d.clone()), |ctx_m| {
                let mut c_args: Vec<Term> = parameters
                    .iter()
                    .map(|p| weaken_from(root, ctx_m, p))
                    .collect();
                c_args.push(elem.clone());
                let cases = use_import(ctx_m, cases_law, &c_args)?;
                let prem = known(ctx_m, &member(elem.clone(), d.clone()))?;
                let disj_p = mp(cases, prem)?;
                let mut alts = Vec::with_capacity(clauses.len());
                for cl in clauses {
                    alts.push(crate::datatype_proofs::clause_formula(
                        ctx_m.types().len(),
                        &d,
                        &elem,
                        cl,
                    )?);
                }
                let target = unique_value(ctx_m.types().len(), &d, clauses, &bs, &eval, &elem)?;
                elim_left_disjunction(ctx_m, &alts, disj_p, &target, &|case_ctx, index, alt_p| {
                    let clause = &clauses[index];
                    eliminate_witnesses(case_ctx, clause.premises.len(), alt_p, &target, |chosen| {
                        let terms = variables(clause.premises.len());
                        let d1 = weaken_from(ctx, chosen, &d);
                        let bs1: Vec<Term> =
                            bs.iter().map(|b| weaken_from(ctx, chosen, b)).collect();
                        let eval1 = weaken_from(ctx, chosen, &eval);
                        let elem1 = weaken_from(ctx, chosen, &elem);
                        let val = branch_value(clause, &bs1[index], &eval1, &terms)?;
                        let descs = branch_descriptions(
                            chosen.types().len(),
                            &d1,
                            clauses,
                            &bs1,
                            &eval1,
                            &elem1,
                            &val,
                        )?;
                        let ctor = constructor_term(clause, &terms)?;
                        let mut parts = Vec::new();
                        for g in premise_terms(chosen.types().len(), &d1, clause, &terms) {
                            parts.push(known(chosen, &g)?);
                        }
                        parts.push(known(chosen, &eq_set(elem1.clone(), ctor))?);
                        parts.push(reflexive(chosen, &val)?);
                        let body = build_left_conj(chosen, parts)?;
                        let ex = exists_many(chosen, &descs[index], &terms, body)?;
                        let holds = intro_left_disjunct(chosen, index, &descs, ex)?;

                        let unique = introduce_set_foralls(chosen, 1, |ctx_o| {
                            let other = CanonicalTerm::Bound(0);
                            let orig = shift(&val);
                            let d2 = shift(&d1);
                            let bs2: Vec<Term> = bs1.iter().map(shift).collect();
                            let eval2 = shift(&eval1);
                            let elem2 = shift(&elem1);
                            let descs2 = branch_descriptions(
                                ctx_o.types().len(),
                                &d2,
                                clauses,
                                &bs2,
                                &eval2,
                                &elem2,
                                &other,
                            )?;
                            let disj2 = disjunctions(descs2.clone());
                            assume(ctx_o, &disj2, |ctx_r| {
                                let rel_p = indexed_hyp(ctx_r, 0)?;
                                let eq_tgt = eq_set(other.clone(), orig.clone());
                                elim_left_disjunction(
                                    ctx_r,
                                    &descs2,
                                    rel_p,
                                    &eq_tgt,
                                    &|other_ctx, other_idx, other_desc| {
                                        let other_cl = &clauses[other_idx];
                                        eliminate_witnesses(
                                            other_ctx,
                                            other_cl.premises.len(),
                                            other_desc,
                                            &eq_tgt,
                                            |cmp_ctx| {
                                                let left_terms: Vec<Term> = terms
                                                    .iter()
                                                    .map(|t| weaken_from(chosen, cmp_ctx, t))
                                                    .collect();
                                                let right_terms =
                                                    variables(other_cl.premises.len());
                                                let x = weaken_from(chosen, cmp_ctx, &elem1);
                                                let left_c = constructor_term(clause, &left_terms)?;
                                                let right_c =
                                                    constructor_term(other_cl, &right_terms)?;
                                                let to_left = eq_sym(
                                                    cmp_ctx,
                                                    known(cmp_ctx, &eq_set(x.clone(), left_c))?,
                                                )?;
                                                let to_right = known(cmp_ctx, &eq_set(x, right_c))?;
                                                let same = eq_trans(cmp_ctx, to_left, to_right)?;
                                                let tgt_here = eq_set(
                                                    weaken_from(ctx_o, cmp_ctx, &other),
                                                    weaken_from(ctx_o, cmp_ctx, &orig),
                                                );
                                                if index == other_idx {
                                                    let eqs = field_equalities(
                                                        cmp_ctx,
                                                        clause,
                                                        &laws[index],
                                                        &left_terms,
                                                        &right_terms,
                                                        same,
                                                    )?;
                                                    let b_cmp =
                                                        weaken_from(chosen, cmp_ctx, &bs1[index]);
                                                    let e_cmp =
                                                        weaken_from(chosen, cmp_ctx, &eval1);
                                                    let val_eq = branch_congruence(
                                                        cmp_ctx, clause, &b_cmp, &e_cmp, &eqs,
                                                    )?;
                                                    let other_val = branch_value(
                                                        other_cl,
                                                        &b_cmp,
                                                        &e_cmp,
                                                        &right_terms,
                                                    )?;
                                                    let out_eq = known(
                                                        cmp_ctx,
                                                        &eq_set(
                                                            weaken_from(ctx_o, cmp_ctx, &other),
                                                            other_val,
                                                        ),
                                                    )?;
                                                    let rev = eq_sym(cmp_ctx, val_eq)?;
                                                    eq_trans(cmp_ctx, out_eq, rev)
                                                } else {
                                                    let contra = constructor_clash(
                                                        cmp_ctx,
                                                        clauses,
                                                        laws,
                                                        (index, &left_terms),
                                                        (other_idx, &right_terms),
                                                        same,
                                                    )?;
                                                    falsum_elim(cmp_ctx, contra, &tgt_here)
                                                }
                                            },
                                        )
                                    },
                                )
                            })
                        })?;

                        let both = conjunction_introduction_proof(holds, unique)
                            .map_err(|e| format!("{e:?}"))?;
                        let goal =
                            unique_value(chosen.types().len(), &d1, clauses, &bs1, &eval1, &elem1)?;
                        exists_i(chosen, &goal, &val, both)
                    })
                })
            })
        },
    )
}

fn prove_constructor_branch(
    ctx: &Ctx,
    carrier: &Term,
    clauses: &[DatatypeClause],
    branches: &[Term],
    evaluate: &Term,
    index: usize,
    terms: &[Term],
) -> Build {
    let clause = &clauses[index];
    let ctor = constructor_term(clause, terms)?;
    let val = branch_value(clause, &branches[index], evaluate, terms)?;
    let width = ctx.types().len();
    let descs = branch_descriptions(width, carrier, clauses, branches, evaluate, &ctor, &val)?;
    let mut parts = Vec::new();
    for g in premise_terms(width, carrier, clause, terms) {
        parts.push(known(ctx, &g)?);
    }
    parts.push(reflexive(ctx, &ctor)?);
    parts.push(reflexive(ctx, &val)?);
    let body = build_left_conj(ctx, parts)?;
    let ex = exists_many(ctx, &descs[index], terms, body)?;
    intro_left_disjunct(ctx, index, &descs, ex)
}

#[allow(clippy::too_many_arguments)]
pub fn prove_relation_step(
    root: &Ctx,
    ops: &GraphOperations,
    laws: &GraphLaws<ProofImport<'_>>,
    carrier: &Term,
    clauses: &[DatatypeClause],
    branches: &[Term],
    functionality: ProofImport<'_>,
    args: &[Term],
) -> Build {
    let width = root.types().len();
    let r = subterm_relation(width, &ops.relations, carrier, clauses)?;
    let s = branch_graph_relation(width, ops, carrier, clauses, branches)?;
    let char_p = use_import(
        root,
        laws.step_characterization,
        &[carrier.clone(), r.clone(), s],
    )?;
    let prem = introduce_set_foralls(root, 1, |ctx_e| {
        assume(
            ctx_e,
            &member(CanonicalTerm::Bound(0), shift(carrier)),
            |ctx_m| {
                introduce_set_foralls(ctx_m, 1, |ctx_h| {
                    let elem = CanonicalTerm::Bound(1);
                    let h = CanonicalTerm::Bound(0);
                    let eval = CanonicalTerm::lam(
                        CoreType::Set,
                        invoke(
                            ops.graph_apply,
                            &[CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)],
                        ),
                    );
                    let hist = invoke(
                        ops.history,
                        &[shift_by(2, carrier), shift_by(2, &r), elem.clone(), h],
                    );
                    assume(ctx_h, &hist, |c| {
                        let mut f_args: Vec<Term> = args.iter().map(|a| shift_by(2, a)).collect();
                        f_args.push(elem.clone());
                        f_args.push(eval);
                        let uniq = use_import(c, functionality, &f_args)?;
                        let mem = known(c, &member(elem, shift_by(2, carrier)))?;
                        mp(uniq, mem)
                    })
                })
            },
        )
    })?;
    let rhs = match char_p.statement().term() {
        CanonicalTerm::Eq(CoreType::Prop, _, right) => (**right).clone(),
        _ => return Err("relation step law is not a proposition equality".into()),
    };
    let conv = convert(root, &rhs, prem)?;
    let bwd = eq_sym(root, char_p)?;
    eq_mp(bwd, conv)
}

#[allow(clippy::too_many_arguments)]
pub fn prove_graph_property(
    ctx: &Ctx,
    ops: &GraphOperations,
    rel_laws: &RelationLaws<ProofImport<'_>>,
    carrier: &Term,
    clauses: &[DatatypeClause],
    branches: &[Term],
    well_founded: ProofImport<'_>,
    args: &[Term],
    law: ProofImport<'_>,
) -> Build {
    let width = ctx.types().len();
    let r = subterm_relation(width, &ops.relations, carrier, clauses)?;
    let pred_lam = subterm_lambda(width, carrier, clauses)?;
    let s = branch_graph_relation(width, ops, carrier, clauses, branches)?;
    let bounded = use_import(ctx, rel_laws.relation_bound, &[carrier.clone(), pred_lam])?;
    let wf = use_import(ctx, well_founded, args)?;
    let thm = use_import(ctx, law, &[r, carrier.clone()])?;
    let step1 = mp(thm, bounded)?;
    let step2 = mp(step1, wf)?;
    specialize(ctx, step2, &[s])
}

fn equal_unique_values_in_ctx(
    ctx: &Ctx,
    unique: Proof,
    (left, left_p): (&Term, Proof),
    (right, right_p): (&Term, Proof),
) -> Build {
    // Eliminate `∃y. P(y) ∧ ∀z. P(z) → z = y` FIRST, then lift `left_p` and `right_p`?
    // Even cleaner: prove `(P(left) ∧ P(right)) → left = right` via `exists_e(unique)`, then `mp`!
    let lp_t = left_p.statement().term().clone();
    let rp_t = right_p.statement().term().clone();
    let imp_target = CanonicalTerm::imp(
        CanonicalTerm::and(lp_t.clone(), rp_t.clone()),
        eq_set(left.clone(), right.clone()),
    );
    let imp_proof = crate::kernel_helpers::exists_e(ctx, unique, &imp_target, |c1| {
        let wit_conj = indexed_hyp(c1, 0)?;
        let all_eq = conjunction_right_proof(wit_conj).map_err(|e| format!("{e:?}"))?;
        with_proof(c1, all_eq, |c2| {
            let all_fb = c2.hypotheses().len();
            let ant = CanonicalTerm::and(shift(&lp_t), shift(&rp_t));
            assume(c2, &ant, |c3| {
                let h = indexed_hyp(c3, 0)?;
                let l_p = conjunction_left_proof(h.clone()).map_err(|e| format!("{e:?}"))?;
                let r_p = conjunction_right_proof(h).map_err(|e| format!("{e:?}"))?;
                let all_p = indexed_hyp(c3, c3.hypotheses().len() - all_fb)?;
                let l_eq_y = mp(specialize(c3, all_p.clone(), &[shift(left)])?, l_p)?;
                let r_eq_y = mp(specialize(c3, all_p, &[shift(right)])?, r_p)?;
                let y_eq_r = eq_sym(c3, r_eq_y)?;
                eq_trans(c3, l_eq_y, y_eq_r)
            })
        })
    })?;
    let both = conjunction_introduction_proof(left_p, right_p).map_err(|e| format!("{e:?}"))?;
    mp(imp_proof, both)
}

#[allow(clippy::too_many_arguments)]
pub fn prove_constructor_equation(
    root: &Ctx,
    ops: &GraphOperations,
    rel_laws: &RelationLaws<ProofImport<'_>>,
    graph_laws: &GraphLaws<ProofImport<'_>>,
    carrier: &Term,
    clauses: &[DatatypeClause],
    branches: &[Term],
    index: usize,
    intro_law: ProofImport<'_>,
    dt_params: &[Term],
    spec_law: ProofImport<'_>,
    func_law: ProofImport<'_>,
    args: &[Term],
) -> Build {
    let clause = &clauses[index];
    let count = clause.premises.len();
    introduce_set_foralls(root, count, |ctx_f| {
        let d = shift_by(count, carrier);
        let bs: Vec<Term> = branches.iter().map(|b| shift_by(count, b)).collect();
        let terms = variables(count);
        let width = ctx_f.types().len();
        let guards = premise_terms(width, &d, clause, &terms);
        assume_premises(ctx_f, &guards, |ctx| {
            let branch = &bs[index];
            let ctor = constructor_term(clause, &terms)?;
            let mut intro_args: Vec<Term> = dt_params.iter().map(|p| shift_by(count, p)).collect();
            intro_args.extend(terms.iter().cloned());
            let intro = use_import(ctx, intro_law, &intro_args)?;
            let mut g_proofs = Vec::with_capacity(guards.len());
            for g in &guards {
                g_proofs.push(known(ctx, g)?);
            }
            let in_carrier = apply_conditions(ctx, intro, g_proofs)?;

            let r = subterm_relation(width, &ops.relations, &d, clauses)?;
            let pred_lam = subterm_lambda(width, &d, clauses)?;
            let graph = recursion_graph(width, ops, &d, clauses, &bs)?;
            let downward = invoke(ops.predecessors, &[r.clone(), ctor.clone()]);
            let restricted = invoke(ops.restrict, &[graph.clone(), downward.clone()]);
            let evaluate = CanonicalTerm::lam(
                CoreType::Set,
                invoke(ops.graph_apply, &[shift(&graph), CanonicalTerm::Bound(0)]),
            );
            let eval_hist = CanonicalTerm::lam(
                CoreType::Set,
                invoke(
                    ops.graph_apply,
                    &[shift(&restricted), CanonicalTerm::Bound(0)],
                ),
            );
            let value = invoke(ops.graph_apply, &[graph.clone(), ctor.clone()]);

            let mut spec_args: Vec<Term> = args.iter().map(|a| shift_by(count, a)).collect();
            spec_args.push(ctor.clone());
            let step = use_import(ctx, spec_law, &spec_args)?;
            let describes_val = mp(step, in_carrier.clone())?;
            let described_branch =
                prove_constructor_branch(ctx, &d, clauses, &bs, &eval_hist, index, &terms)?;
            let hist_val = branch_value(clause, branch, &eval_hist, &terms)?;

            let mut func_args: Vec<Term> = args.iter().map(|a| shift_by(count, a)).collect();
            func_args.push(ctor.clone());
            func_args.push(eval_hist.clone());
            let uniq = mp(use_import(ctx, func_law, &func_args)?, in_carrier.clone())?;

            let desc_t = branch_relation(width, &d, clauses, &bs, &eval_hist, &ctor, &value)?;
            let describes_val_conv = convert(ctx, &desc_t, describes_val)?;
            let to_history = equal_unique_values_in_ctx(
                ctx,
                uniq,
                (&value, describes_val_conv),
                (&hist_val, described_branch),
            )?;

            let rec_slots = recursive_slots(clause);
            let mut child_eqs = Vec::with_capacity(rec_slots.len());
            for (child_idx, &slot) in rec_slots.iter().enumerate() {
                let child = &terms[slot];
                let log_edge = prove_stored_child(ctx, &d, clauses, index, &terms, child_idx)?;
                let mem_law = use_import(
                    ctx,
                    rel_laws.relation_membership,
                    &[d.clone(), pred_lam.clone(), child.clone(), ctor.clone()],
                )?;
                let child_mem = known(ctx, &member(child.clone(), d.clone()))?;
                let bounds = conjunction_introduction_proof(child_mem, in_carrier.clone())
                    .map_err(|e| format!("{e:?}"))?;
                let desc_c = conjunction_introduction_proof(bounds, log_edge)
                    .map_err(|e| format!("{e:?}"))?;
                let rhs = match mem_law.statement().term() {
                    CanonicalTerm::Eq(CoreType::Prop, _, right) => (**right).clone(),
                    _ => return Err("relation membership law is not Prop equality".into()),
                };
                let conv = convert(ctx, &rhs, desc_c)?;
                let graph_edge = eq_mp(eq_sym(ctx, mem_law)?, conv)?;
                let dw_law = eq_sym(
                    ctx,
                    use_import(
                        ctx,
                        graph_laws.predecessor_membership,
                        &[child.clone(), r.clone(), ctor.clone()],
                    )?,
                )?;
                let pred_p = eq_mp(dw_law, graph_edge)?;
                let restr_p = mp(
                    use_import(
                        ctx,
                        graph_laws.restriction_apply,
                        &[child.clone(), downward.clone(), graph.clone()],
                    )?,
                    pred_p,
                )?;
                let eq_child = convert(
                    ctx,
                    &eq_set(
                        CanonicalTerm::app(eval_hist.clone(), child.clone()),
                        CanonicalTerm::app(evaluate.clone(), child.clone()),
                    ),
                    restr_p,
                )?;
                child_eqs.push(eq_child);
            }

            let fields = argument_terms(clause, &terms)?;
            let mut histories_agree = reflexive(ctx, branch)?;
            for f in &fields {
                histories_agree = eq_cong_app(histories_agree, reflexive(ctx, f)?)?;
            }
            for ceq in child_eqs {
                histories_agree = eq_cong_app(histories_agree, ceq)?;
            }
            let equation = eq_trans(ctx, to_history, histories_agree)?;
            let res = branch_value(clause, branch, &evaluate, &terms)?;
            convert(
                ctx,
                &eq_set(CanonicalTerm::app(evaluate, ctor), res),
                equation,
            )
        })
    })
}

pub fn prove_evaluator_definition(
    ctx: &Ctx,
    object: GlobalId,
    result_ty: &CoreType,
    def_imp: ProofImport<'_>,
    args: &[Term],
    evaluator: &Term,
) -> Build {
    let eq = match def_imp.1.term() {
        CanonicalTerm::Eq(..) => {
            let mut cur = use_import(ctx, def_imp, &[])?;
            for a in args {
                cur = eq_cong_app(cur, reflexive(ctx, a)?)?;
            }
            cur
        }
        CanonicalTerm::Forall(..) => {
            let ext = ctx.extend_binder(CoreType::Set);
            let mut all_args: Vec<Term> = args.iter().map(shift).collect();
            all_args.push(CanonicalTerm::Bound(0));
            let pw = use_import(&ext, def_imp, &all_args)?;
            equality_congruence_lambda_proof(CoreType::Set, pw)
                .map_err(|e| format!("equality_congruence_lambda_proof failed: {e:?}"))?
        }
        _ => return Err("recursor has no defining equation".into()),
    };
    let named = invoke(object, args);
    convert(
        ctx,
        &CanonicalTerm::eq_term(
            CoreType::arrow(CoreType::Set, result_ty.clone()),
            named,
            evaluator.clone(),
        ),
        eq,
    )
}

pub fn remove_header(ctx: &Ctx, header: &Term, evaluator: &Term) -> Build {
    let ext = ctx.extend_binder(CoreType::Set);
    let cond = shift(header);
    let val = CanonicalTerm::app(shift(evaluator), CanonicalTerm::Bound(0));
    let guarded = CanonicalTerm::and(cond.clone(), val.clone());
    let fwd = assume(&ext, &guarded, |c| {
        let h = indexed_hyp(c, 0)?;
        conjunction_right_proof(h).map_err(|e| format!("{e:?}"))
    })?;
    let bwd = assume(&ext, &val, |c| {
        let h = indexed_hyp(c, 0)?;
        let cp = known(c, &cond)?;
        conjunction_introduction_proof(cp, h).map_err(|e| format!("{e:?}"))
    })?;
    let eq_pt = prop_ext(&ext, &guarded, &val, fwd, bwd)?;
    let eq_lam = equality_congruence_lambda_proof(CoreType::Set, eq_pt)
        .map_err(|e| format!("remove_header lambda cong failed: {e:?}"))?;
    convert(
        ctx,
        &CanonicalTerm::eq_term(
            CoreType::arrow(CoreType::Set, CoreType::Prop),
            CanonicalTerm::lam(CoreType::Set, guarded),
            evaluator.clone(),
        ),
        eq_lam,
    )
}

pub fn transport_evaluator_property(
    ctx: &Ctx,
    equality: Proof,
    property: &Term,
    expected: &Term,
    proof: Proof,
) -> Build {
    let rev = eq_sym(ctx, equality)?;
    let transported = rewrite(ctx, rev, property, proof)?;
    convert(ctx, expected, transported)
}

/// Documented Haskell conversion operation budget used for optional beta-normalization
/// of public named constructor equations (`felix/benchmark/readme.md`).
pub(crate) const MAX_REC_BETA_NODES: usize =
    felix_kernel::PRODUCTION_CONVERSION_OPERATION_LIMIT.amount() as usize;

/// Iteratively beta-reduce lambda redexes inside a canonical term (zero native recursion
/// depth cap; bounded only by `fuel` and `node_budget` using `felix_core`'s iterative
/// DAG-safe substitution) so public named recursive equations are emitted in clean FOF
/// form without stack overflow or exponential allocation blowup (`R3-G4-5`).
pub(crate) fn beta_reduce_canonical(
    term: &Term,
    fuel: &mut usize,
    node_budget: &mut usize,
    _depth: usize,
) -> Option<Term> {
    use std::sync::Arc;
    enum Step {
        Visit(Arc<Term>),
        FinishApp,
        FinishNot,
        FinishAnd,
        FinishOr,
        FinishImp,
        FinishEq(CoreType),
        FinishLam(CoreType),
        FinishForall(CoreType),
        FinishExists(CoreType),
    }
    let mut steps = vec![Step::Visit(Arc::new(term.clone()))];
    let mut out: Vec<Arc<Term>> = Vec::new();
    while let Some(step) = steps.pop() {
        match step {
            Step::Visit(cur) => {
                if *node_budget == 0 {
                    return None;
                }
                *node_budget -= 1;
                if *fuel == 0 {
                    out.push(cur);
                    continue;
                }
                match cur.as_ref() {
                    CanonicalTerm::App(f, a) => {
                        steps.push(Step::FinishApp);
                        steps.push(Step::Visit(Arc::clone(a)));
                        steps.push(Step::Visit(Arc::clone(f)));
                    }
                    CanonicalTerm::Not(p) => {
                        steps.push(Step::FinishNot);
                        steps.push(Step::Visit(Arc::clone(p)));
                    }
                    CanonicalTerm::And(l, r) => {
                        steps.push(Step::FinishAnd);
                        steps.push(Step::Visit(Arc::clone(r)));
                        steps.push(Step::Visit(Arc::clone(l)));
                    }
                    CanonicalTerm::Or(l, r) => {
                        steps.push(Step::FinishOr);
                        steps.push(Step::Visit(Arc::clone(r)));
                        steps.push(Step::Visit(Arc::clone(l)));
                    }
                    CanonicalTerm::Imp(l, r) => {
                        steps.push(Step::FinishImp);
                        steps.push(Step::Visit(Arc::clone(r)));
                        steps.push(Step::Visit(Arc::clone(l)));
                    }
                    CanonicalTerm::Eq(ty, l, r) => {
                        steps.push(Step::FinishEq(ty.clone()));
                        steps.push(Step::Visit(Arc::clone(r)));
                        steps.push(Step::Visit(Arc::clone(l)));
                    }
                    CanonicalTerm::Lam(ty, b) => {
                        steps.push(Step::FinishLam(ty.clone()));
                        steps.push(Step::Visit(Arc::clone(b)));
                    }
                    CanonicalTerm::Forall(ty, b) => {
                        steps.push(Step::FinishForall(ty.clone()));
                        steps.push(Step::Visit(Arc::clone(b)));
                    }
                    CanonicalTerm::Exists(ty, b) => {
                        steps.push(Step::FinishExists(ty.clone()));
                        steps.push(Step::Visit(Arc::clone(b)));
                    }
                    CanonicalTerm::Bound(_)
                    | CanonicalTerm::Global(_)
                    | CanonicalTerm::Intrinsic(_)
                    | CanonicalTerm::LogicalSelect(_)
                    | CanonicalTerm::OpaqueInteger(_)
                    | CanonicalTerm::Falsum
                    | CanonicalTerm::Truth => out.push(cur),
                }
            }
            Step::FinishApp => {
                let a_red = out.pop()?;
                let f_red = out.pop()?;
                if let CanonicalTerm::Lam(_, body) = f_red.as_ref() {
                    if *fuel > 0 {
                        *fuel -= 1;
                        let (res, after) = felix_core::counted_instantiate_canonical_at(
                            *node_budget as u64,
                            0,
                            a_red.as_ref(),
                            body.as_ref(),
                        );
                        *node_budget = after as usize;
                        let inst = res.ok()?;
                        steps.push(Step::Visit(Arc::new(inst)));
                        continue;
                    }
                }
                out.push(Arc::new(CanonicalTerm::App(f_red, a_red)));
            }
            Step::FinishNot => {
                let p = out.pop()?;
                out.push(Arc::new(CanonicalTerm::Not(p)));
            }
            Step::FinishAnd => {
                let r = out.pop()?;
                let l = out.pop()?;
                out.push(Arc::new(CanonicalTerm::And(l, r)));
            }
            Step::FinishOr => {
                let r = out.pop()?;
                let l = out.pop()?;
                out.push(Arc::new(CanonicalTerm::Or(l, r)));
            }
            Step::FinishImp => {
                let r = out.pop()?;
                let l = out.pop()?;
                out.push(Arc::new(CanonicalTerm::Imp(l, r)));
            }
            Step::FinishEq(ty) => {
                let r = out.pop()?;
                let l = out.pop()?;
                out.push(Arc::new(CanonicalTerm::Eq(ty, l, r)));
            }
            Step::FinishLam(ty) => {
                let b = out.pop()?;
                out.push(Arc::new(CanonicalTerm::Lam(ty, b)));
            }
            Step::FinishForall(ty) => {
                let b = out.pop()?;
                out.push(Arc::new(CanonicalTerm::Forall(ty, b)));
            }
            Step::FinishExists(ty) => {
                let b = out.pop()?;
                out.push(Arc::new(CanonicalTerm::Exists(ty, b)));
            }
        }
    }
    out.pop().map(|a| (*a).clone())
}

/// Prove the public named constructor equation/equivalence `{marker}_{case}`:
/// `∀params, fields. (headers ∧ premise_guards) → named(params, ctor(args)) = branch_value(args, named(params, rec_children))`.
#[allow(clippy::too_many_arguments)]
pub fn prove_named_constructor_equation(
    root: &Ctx,
    param_count: usize,
    result_ty: &CoreType,
    named_id: GlobalId,
    named_def: ProofImport<'_>,
    carrier: &Term,
    clauses: &[DatatypeClause],
    clause_idx: usize,
    raw_branch: &Term,
    headers: &[Term],
    set_evaluator_in_params: &Term,
    raw_ctor_eq_imp: ProofImport<'_>,
) -> Build {
    let clause = &clauses[clause_idx];
    let field_count = clause.premises.len();
    introduce_set_foralls(root, param_count + field_count, |ctx_all| {
        let params = parameters_at(param_count, ctx_all);
        let fields = variables(field_count);
        let carrier_f = shift_by(field_count, carrier);
        let branch_f = shift_by(field_count, raw_branch);
        let set_eval_f = shift_by(field_count, set_evaluator_in_params);
        let headers_f: Vec<Term> = headers.iter().map(|h| shift_by(field_count, h)).collect();
        let mut guards = headers_f.clone();
        guards.extend(premise_terms(
            ctx_all.types().len(),
            &carrier_f,
            clause,
            &fields,
        ));
        assume_premises(ctx_all, &guards, |ctx| {
            let mut raw_args = params.clone();
            raw_args.extend(fields.iter().cloned());
            let ord = use_import(ctx, raw_ctor_eq_imp, &raw_args)?;
            let applied_set = match ord.statement().term() {
                CanonicalTerm::Imp(g_term, _) => mp(ord.clone(), known(ctx, g_term)?)?,
                _ => ord,
            };
            let applied = if *result_ty == CoreType::Prop {
                prove_decoded_equation(ctx, clause, &branch_f, &set_eval_f, &fields, applied_set)?
            } else {
                applied_set
            };

            let base_eval = if *result_ty == CoreType::Prop {
                decoded_evaluator(&set_eval_f)
            } else {
                set_eval_f.clone()
            };
            let guarded_eval = if *result_ty == CoreType::Prop && !headers_f.is_empty() {
                CanonicalTerm::lam(
                    CoreType::Set,
                    CanonicalTerm::and(
                        shift(&conjunctions(headers_f.clone())),
                        CanonicalTerm::app(shift(&base_eval), CanonicalTerm::Bound(0)),
                    ),
                )
            } else {
                base_eval.clone()
            };
            let def_eq = prove_evaluator_definition(
                ctx,
                named_id,
                result_ty,
                named_def,
                &params,
                &guarded_eval,
            )?;
            let eval_eq = if *result_ty == CoreType::Prop && !headers_f.is_empty() {
                let unguarded = remove_header(ctx, &conjunctions(headers_f.clone()), &base_eval)?;
                eq_trans(ctx, def_eq, unguarded)?
            } else {
                def_eq
            };

            let ctor = constructor_term(clause, &fields)?;
            let named_app = invoke(named_id, &params);
            let rhs_val = branch_value(clause, &branch_f, &named_app, &fields)?;
            let lhs_app = CanonicalTerm::app(named_app, ctor.clone());
            let expected =
                CanonicalTerm::eq_term(result_ty.clone(), lhs_app.clone(), rhs_val.clone());
            let mut fuel = 1024usize;
            let mut node_budget = MAX_REC_BETA_NODES;
            let rhs_norm = beta_reduce_canonical(&rhs_val, &mut fuel, &mut node_budget, 0)
                .unwrap_or_else(|| rhs_val.clone());
            let expected_norm = CanonicalTerm::eq_term(result_ty.clone(), lhs_app, rhs_norm);
            let shifted_fields: Vec<Term> = fields.iter().map(shift).collect();
            let prop_rhs = branch_value(
                clause,
                &shift(&branch_f),
                &CanonicalTerm::Bound(0),
                &shifted_fields,
            )?;
            let property = CanonicalTerm::lam(
                CoreType::arrow(CoreType::Set, result_ty.clone()),
                CanonicalTerm::eq_term(
                    result_ty.clone(),
                    CanonicalTerm::app(CanonicalTerm::Bound(0), shift(&ctor)),
                    prop_rhs,
                ),
            );
            let eq_pf = transport_evaluator_property(ctx, eval_eq, &property, &expected, applied)?;
            if expected_norm != expected {
                convert(ctx, &expected_norm, eq_pf)
            } else {
                Ok(eq_pf)
            }
        })
    })
}

// ---------------------------------------------------------------------------
// 5. Recursive-call syntactic rewriting & checking (`Recursion.Frontend`)
// ---------------------------------------------------------------------------

/// Replace valid structural self-calls `head(params, rec_child_j)` with local
/// variable `rec_var_j` before elaborating a branch body. Any remaining mention
/// of `head_marker` fails strictly!
pub fn rewrite_set_branch_expr(
    head_marker: &str,
    param_keys: &[String],
    rec_var_map: &BTreeMap<String, felix_syntax::VarSymbol>,
    shadowed: &BTreeSet<String>,
    expr: &felix_syntax::Expr,
) -> Result<felix_syntax::Expr, String> {
    use felix_syntax::Expr;
    match expr {
        Expr::Op(_loc, item, args) if item.marker.0 == head_marker => {
            if args.len() != param_keys.len() + 1 {
                return Err(
                    "recursive call must apply the declared head with fixed parameters to a recursive subterm"
                        .into(),
                );
            }
            for (arg, pkey) in args.iter().zip(param_keys.iter()) {
                match arg {
                    Expr::Var(v) if v.name_key() == *pkey && !shadowed.contains(pkey) => {}
                    _ => {
                        return Err(
                            "recursive call must preserve all fixed parameters unchanged".into(),
                        );
                    }
                }
            }
            let last = args.last().unwrap();
            match last {
                Expr::Var(v) if !shadowed.contains(&v.name_key()) => {
                    if let Some(rec_var) = rec_var_map.get(&v.name_key()) {
                        Ok(Expr::Var(rec_var.clone()))
                    } else {
                        Err(
                            "recursive call argument must be a direct stored recursive subterm"
                                .into(),
                        )
                    }
                }
                _ => {
                    Err("recursive call argument must be a direct stored recursive subterm".into())
                }
            }
        }
        Expr::Op(loc, item, args) => {
            let mut out = Vec::with_capacity(args.len());
            for a in args {
                out.push(rewrite_set_branch_expr(
                    head_marker,
                    param_keys,
                    rec_var_map,
                    shadowed,
                    a,
                )?);
            }
            Ok(Expr::Op(loc.clone(), item.clone(), out))
        }
        Expr::FiniteSet(loc, elems) => {
            let mut out = Vec::with_capacity(elems.len());
            for e in elems {
                out.push(rewrite_set_branch_expr(
                    head_marker,
                    param_keys,
                    rec_var_map,
                    shadowed,
                    e,
                )?);
            }
            Ok(Expr::FiniteSet(loc.clone(), out))
        }
        Expr::StructOp(loc, sym, arg) => {
            let new_arg = match arg {
                Some(a) => Some(Box::new(rewrite_set_branch_expr(
                    head_marker,
                    param_keys,
                    rec_var_map,
                    shadowed,
                    a,
                )?)),
                None => None,
            };
            Ok(Expr::StructOp(loc.clone(), sym.clone(), new_arg))
        }
        Expr::Sep(loc, var, dom, pred) => {
            let new_dom =
                rewrite_set_branch_expr(head_marker, param_keys, rec_var_map, shadowed, dom)?;
            let mut s2 = shadowed.clone();
            s2.insert(var.name_key());
            let new_pred = rewrite_branch_stmt(head_marker, param_keys, rec_var_map, &s2, pred)?;
            Ok(Expr::Sep(
                loc.clone(),
                var.clone(),
                Box::new(new_dom),
                Box::new(new_pred),
            ))
        }
        Expr::Replace(loc, val, bounds, cond) => {
            let mut s2 = shadowed.clone();
            let mut new_bounds = Vec::with_capacity(bounds.len());
            for (v, b) in bounds {
                let nb = rewrite_set_branch_expr(head_marker, param_keys, rec_var_map, &s2, b)?;
                s2.insert(v.name_key());
                new_bounds.push((v.clone(), nb));
            }
            let new_val = rewrite_set_branch_expr(head_marker, param_keys, rec_var_map, &s2, val)?;
            let new_cond = match cond {
                Some(c) => Some(Box::new(rewrite_branch_stmt(
                    head_marker,
                    param_keys,
                    rec_var_map,
                    &s2,
                    c,
                )?)),
                None => None,
            };
            Ok(Expr::Replace(
                loc.clone(),
                Box::new(new_val),
                new_bounds,
                new_cond,
            ))
        }
        Expr::HigherApply(loc, f, a, notation) => Ok(Expr::HigherApply(
            loc.clone(),
            Box::new(rewrite_typed_expr(
                head_marker,
                param_keys,
                rec_var_map,
                shadowed,
                f,
            )?),
            Box::new(rewrite_typed_expr(
                head_marker,
                param_keys,
                rec_var_map,
                shadowed,
                a,
            )?),
            notation.clone(),
        )),
        Expr::Lambda(loc, vars, ty, body) => {
            let mut s2 = shadowed.clone();
            for v in vars {
                s2.insert(v.name_key());
            }
            Ok(Expr::Lambda(
                loc.clone(),
                vars.clone(),
                ty.clone(),
                Box::new(rewrite_typed_expr(
                    head_marker,
                    param_keys,
                    rec_var_map,
                    &s2,
                    body,
                )?),
            ))
        }
        Expr::Select(loc, ty, pred) => Ok(Expr::Select(
            loc.clone(),
            ty.clone(),
            Box::new(rewrite_typed_expr(
                head_marker,
                param_keys,
                rec_var_map,
                shadowed,
                pred,
            )?),
        )),
        Expr::ReplacePred(loc, y_var, x_var, dom, pred) => {
            let new_dom =
                rewrite_set_branch_expr(head_marker, param_keys, rec_var_map, shadowed, dom)?;
            let mut s2 = shadowed.clone();
            s2.insert(y_var.name_key());
            s2.insert(x_var.name_key());
            let new_pred = rewrite_branch_stmt(head_marker, param_keys, rec_var_map, &s2, pred)?;
            Ok(Expr::ReplacePred(
                loc.clone(),
                y_var.clone(),
                x_var.clone(),
                Box::new(new_dom),
                Box::new(new_pred),
            ))
        }
        Expr::StructAggregate(loc, opt_app, entries) => {
            let new_app = match opt_app {
                Some(app) => Some(rewrite_struct_app_expr(
                    head_marker,
                    param_keys,
                    rec_var_map,
                    shadowed,
                    app,
                )?),
                None => None,
            };
            let new_entries =
                rewrite_struct_entries(head_marker, param_keys, rec_var_map, shadowed, entries)?;
            Ok(Expr::StructAggregate(loc.clone(), new_app, new_entries))
        }
        Expr::StructReduct(loc, app, base) => Ok(Expr::StructReduct(
            loc.clone(),
            rewrite_struct_app_expr(head_marker, param_keys, rec_var_map, shadowed, app)?,
            Box::new(rewrite_set_branch_expr(
                head_marker,
                param_keys,
                rec_var_map,
                shadowed,
                base,
            )?),
        )),
        Expr::StructReconstruction(loc, app, base, entries) => Ok(Expr::StructReconstruction(
            loc.clone(),
            rewrite_struct_app_expr(head_marker, param_keys, rec_var_map, shadowed, app)?,
            Box::new(rewrite_set_branch_expr(
                head_marker,
                param_keys,
                rec_var_map,
                shadowed,
                base,
            )?),
            rewrite_struct_entries(head_marker, param_keys, rec_var_map, shadowed, entries)?,
        )),
        Expr::Var(_)
        | Expr::NaturalNumeral(_, _)
        | Expr::OpaqueInteger(_, _)
        | Expr::TypedConstant(_, _, _) => Ok(expr.clone()),
    }
}

fn rewrite_struct_app_expr(
    head_marker: &str,
    param_keys: &[String],
    rec_var_map: &BTreeMap<String, felix_syntax::VarSymbol>,
    shadowed: &BTreeSet<String>,
    app: &felix_syntax::StructApplication<felix_syntax::Expr>,
) -> Result<felix_syntax::StructApplication<felix_syntax::Expr>, String> {
    let mut args = Vec::with_capacity(app.arguments.len());
    for a in &app.arguments {
        args.push(rewrite_set_branch_expr(
            head_marker,
            param_keys,
            rec_var_map,
            shadowed,
            a,
        )?);
    }
    Ok(felix_syntax::StructApplication {
        phrase: app.phrase.clone(),
        arguments: args,
    })
}

fn rewrite_struct_entries(
    head_marker: &str,
    param_keys: &[String],
    rec_var_map: &BTreeMap<String, felix_syntax::VarSymbol>,
    shadowed: &BTreeSet<String>,
    entries: &[felix_syntax::StructAggregateEntry],
) -> Result<Vec<felix_syntax::StructAggregateEntry>, String> {
    let mut out = Vec::with_capacity(entries.len());
    for entry in entries {
        match entry {
            felix_syntax::StructAggregateEntry::Positional(e) => {
                out.push(felix_syntax::StructAggregateEntry::Positional(
                    rewrite_set_branch_expr(head_marker, param_keys, rec_var_map, shadowed, e)?,
                ));
            }
            felix_syntax::StructAggregateEntry::Named {
                location,
                symbol,
                value,
            } => {
                out.push(felix_syntax::StructAggregateEntry::Named {
                    location: location.clone(),
                    symbol: symbol.clone(),
                    value: rewrite_set_branch_expr(
                        head_marker,
                        param_keys,
                        rec_var_map,
                        shadowed,
                        value,
                    )?,
                });
            }
        }
    }
    Ok(out)
}

fn rewrite_typed_expr(
    head_marker: &str,
    param_keys: &[String],
    rec_var_map: &BTreeMap<String, felix_syntax::VarSymbol>,
    shadowed: &BTreeSet<String>,
    te: &felix_syntax::TypedExpression,
) -> Result<felix_syntax::TypedExpression, String> {
    match te {
        felix_syntax::TypedExpression::Expr(e) => {
            Ok(felix_syntax::TypedExpression::Expr(Box::new(
                rewrite_set_branch_expr(head_marker, param_keys, rec_var_map, shadowed, e)?,
            )))
        }
        felix_syntax::TypedExpression::Formula(f) => {
            Ok(felix_syntax::TypedExpression::Formula(Box::new(
                rewrite_branch_formula(head_marker, param_keys, rec_var_map, shadowed, f)?,
            )))
        }
    }
}

fn rewrite_branch_formula(
    head_marker: &str,
    param_keys: &[String],
    rec_var_map: &BTreeMap<String, felix_syntax::VarSymbol>,
    shadowed: &BTreeSet<String>,
    f: &felix_syntax::Formula,
) -> Result<felix_syntax::Formula, String> {
    use felix_syntax::{Chain, Expr, Formula, Relation};
    fn rw_rel(
        hm: &str,
        pk: &[String],
        rm: &BTreeMap<String, felix_syntax::VarSymbol>,
        sh: &BTreeSet<String>,
        r: &Relation,
    ) -> Result<Relation, String> {
        match r {
            Relation::Symbol(loc, sym, params) => {
                let mut out = Vec::with_capacity(params.len());
                for p in params {
                    out.push(rewrite_set_branch_expr(hm, pk, rm, sh, p)?);
                }
                Ok(Relation::Symbol(loc.clone(), sym.clone(), out))
            }
            Relation::Expr(loc, e) => Ok(Relation::Expr(
                loc.clone(),
                Box::new(rewrite_set_branch_expr(hm, pk, rm, sh, e)?),
            )),
        }
    }
    fn rw_chain(
        hm: &str,
        pk: &[String],
        rm: &BTreeMap<String, felix_syntax::VarSymbol>,
        sh: &BTreeSet<String>,
        c: &Chain,
    ) -> Result<Chain, String> {
        match c {
            Chain::Base {
                lhs,
                sign,
                relation,
                rhs,
            } => {
                let mut nl = Vec::with_capacity(lhs.len());
                for e in lhs {
                    nl.push(rewrite_set_branch_expr(hm, pk, rm, sh, e)?);
                }
                let nr_rel = rw_rel(hm, pk, rm, sh, relation)?;
                let mut nr = Vec::with_capacity(rhs.len());
                for e in rhs {
                    nr.push(rewrite_set_branch_expr(hm, pk, rm, sh, e)?);
                }
                Ok(Chain::Base {
                    lhs: nl,
                    sign: *sign,
                    relation: nr_rel,
                    rhs: nr,
                })
            }
            Chain::Cons {
                lhs,
                sign,
                relation,
                rest,
            } => {
                let mut nl = Vec::with_capacity(lhs.len());
                for e in lhs {
                    nl.push(rewrite_set_branch_expr(hm, pk, rm, sh, e)?);
                }
                let nr_rel = rw_rel(hm, pk, rm, sh, relation)?;
                let nrest = rw_chain(hm, pk, rm, sh, rest)?;
                Ok(Chain::Cons {
                    lhs: nl,
                    sign: *sign,
                    relation: nr_rel,
                    rest: Box::new(nrest),
                })
            }
        }
    }
    match f {
        Formula::Predicate(loc, _, m, args) if m.0 == head_marker => {
            if args.len() != param_keys.len() + 1 {
                return Err(
                    "recursive predicate call must preserve fixed parameters and apply to a recursive subterm"
                        .into(),
                );
            }
            for (arg, pkey) in args.iter().zip(param_keys.iter()) {
                match arg {
                    Expr::Var(v) if v.name_key() == *pkey && !shadowed.contains(pkey) => {}
                    _ => {
                        return Err(
                            "recursive predicate call must preserve all fixed parameters unchanged"
                                .into(),
                        );
                    }
                }
            }
            let last = args.last().unwrap();
            match last {
                Expr::Var(v) if !shadowed.contains(&v.name_key()) => {
                    if let Some(rec_var) = rec_var_map.get(&v.name_key()) {
                        let _ = loc;
                        Ok(Formula::Expression(Box::new(Expr::Var(rec_var.clone()))))
                    } else {
                        Err(
                            "recursive predicate call argument must be a direct stored recursive subterm"
                                .into(),
                        )
                    }
                }
                _ => Err(
                    "recursive predicate call argument must be a direct stored recursive subterm"
                        .into(),
                ),
            }
        }
        Formula::Predicate(loc, pred, m, args) => {
            let mut out = Vec::with_capacity(args.len());
            for a in args {
                out.push(rewrite_set_branch_expr(
                    head_marker,
                    param_keys,
                    rec_var_map,
                    shadowed,
                    a,
                )?);
            }
            Ok(Formula::Predicate(
                loc.clone(),
                pred.clone(),
                m.clone(),
                out,
            ))
        }
        Formula::Chain(c) => Ok(Formula::Chain(rw_chain(
            head_marker,
            param_keys,
            rec_var_map,
            shadowed,
            c,
        )?)),
        Formula::SetMap(loc, symbol, fun, dom, cod) => Ok(Formula::SetMap(
            loc.clone(),
            symbol.clone(),
            Box::new(rewrite_set_branch_expr(
                head_marker,
                param_keys,
                rec_var_map,
                shadowed,
                fun,
            )?),
            Box::new(rewrite_set_branch_expr(
                head_marker,
                param_keys,
                rec_var_map,
                shadowed,
                dom,
            )?),
            Box::new(rewrite_set_branch_expr(
                head_marker,
                param_keys,
                rec_var_map,
                shadowed,
                cod,
            )?),
        )),
        Formula::Expression(e) => Ok(Formula::Expression(Box::new(rewrite_set_branch_expr(
            head_marker,
            param_keys,
            rec_var_map,
            shadowed,
            e,
        )?))),
        Formula::Connected(loc, conn, l, r) => Ok(Formula::Connected(
            loc.clone(),
            *conn,
            Box::new(rewrite_branch_formula(
                head_marker,
                param_keys,
                rec_var_map,
                shadowed,
                l,
            )?),
            Box::new(rewrite_branch_formula(
                head_marker,
                param_keys,
                rec_var_map,
                shadowed,
                r,
            )?),
        )),
        Formula::Neg(loc, inner) => Ok(Formula::Neg(
            loc.clone(),
            Box::new(rewrite_branch_formula(
                head_marker,
                param_keys,
                rec_var_map,
                shadowed,
                inner,
            )?),
        )),
        Formula::Quantified(loc, q, vars, bound, body) => {
            let nb = match bound {
                felix_syntax::Bound::Unbounded => felix_syntax::Bound::Unbounded,
                felix_syntax::Bound::Bounded {
                    location,
                    sign,
                    relation,
                    target,
                } => felix_syntax::Bound::Bounded {
                    location: location.clone(),
                    sign: *sign,
                    relation: rw_rel(head_marker, param_keys, rec_var_map, shadowed, relation)?,
                    target: Box::new(rewrite_set_branch_expr(
                        head_marker,
                        param_keys,
                        rec_var_map,
                        shadowed,
                        target,
                    )?),
                },
            };
            let mut s2 = shadowed.clone();
            for v in vars {
                s2.insert(v.name_key());
            }
            Ok(Formula::Quantified(
                loc.clone(),
                *q,
                vars.clone(),
                nb,
                Box::new(rewrite_branch_formula(
                    head_marker,
                    param_keys,
                    rec_var_map,
                    &s2,
                    body,
                )?),
            ))
        }
        Formula::TypedQuantified(loc, q, vars, ty, body) => {
            let mut s2 = shadowed.clone();
            for v in vars {
                s2.insert(v.name_key());
            }
            Ok(Formula::TypedQuantified(
                loc.clone(),
                *q,
                vars.clone(),
                ty.clone(),
                Box::new(rewrite_branch_formula(
                    head_marker,
                    param_keys,
                    rec_var_map,
                    &s2,
                    body,
                )?),
            ))
        }
        Formula::Constant(loc, c) => Ok(Formula::Constant(loc.clone(), *c)),
    }
}

fn rewrite_branch_relation(
    head_marker: &str,
    param_keys: &[String],
    rec_var_map: &BTreeMap<String, felix_syntax::VarSymbol>,
    shadowed: &BTreeSet<String>,
    r: &felix_syntax::Relation,
) -> Result<felix_syntax::Relation, String> {
    match r {
        felix_syntax::Relation::Symbol(loc, sym, params) => {
            let mut out = Vec::with_capacity(params.len());
            for p in params {
                out.push(rewrite_set_branch_expr(
                    head_marker,
                    param_keys,
                    rec_var_map,
                    shadowed,
                    p,
                )?);
            }
            Ok(felix_syntax::Relation::Symbol(
                loc.clone(),
                sym.clone(),
                out,
            ))
        }
        felix_syntax::Relation::Expr(loc, e) => Ok(felix_syntax::Relation::Expr(
            loc.clone(),
            Box::new(rewrite_set_branch_expr(
                head_marker,
                param_keys,
                rec_var_map,
                shadowed,
                e,
            )?),
        )),
    }
}

fn rewrite_branch_bound(
    head_marker: &str,
    param_keys: &[String],
    rec_var_map: &BTreeMap<String, felix_syntax::VarSymbol>,
    shadowed: &BTreeSet<String>,
    bound: &felix_syntax::Bound,
) -> Result<felix_syntax::Bound, String> {
    match bound {
        felix_syntax::Bound::Unbounded => Ok(felix_syntax::Bound::Unbounded),
        felix_syntax::Bound::Bounded {
            location,
            sign,
            relation,
            target,
        } => Ok(felix_syntax::Bound::Bounded {
            location: location.clone(),
            sign: *sign,
            relation: rewrite_branch_relation(
                head_marker,
                param_keys,
                rec_var_map,
                shadowed,
                relation,
            )?,
            target: Box::new(rewrite_set_branch_expr(
                head_marker,
                param_keys,
                rec_var_map,
                shadowed,
                target,
            )?),
        }),
    }
}

fn rewrite_branch_term(
    head_marker: &str,
    param_keys: &[String],
    rec_var_map: &BTreeMap<String, felix_syntax::VarSymbol>,
    shadowed: &BTreeSet<String>,
    term: &felix_syntax::Term,
) -> Result<felix_syntax::Term, String> {
    match term {
        felix_syntax::Term::Expr(e) => Ok(felix_syntax::Term::Expr(rewrite_set_branch_expr(
            head_marker,
            param_keys,
            rec_var_map,
            shadowed,
            e,
        )?)),
        felix_syntax::Term::Fun(f) => {
            let mut args = Vec::with_capacity(f.args.len());
            for a in &f.args {
                args.push(rewrite_branch_term(
                    head_marker,
                    param_keys,
                    rec_var_map,
                    shadowed,
                    a,
                )?);
            }
            Ok(felix_syntax::Term::Fun(felix_syntax::Fun {
                location: f.location.clone(),
                phrase: f.phrase.clone(),
                args,
            }))
        }
        felix_syntax::Term::Iota(loc, var, body) => {
            let mut s2 = shadowed.clone();
            s2.insert(var.name_key());
            Ok(felix_syntax::Term::Iota(
                loc.clone(),
                var.clone(),
                Box::new(rewrite_branch_stmt(
                    head_marker,
                    param_keys,
                    rec_var_map,
                    &s2,
                    body,
                )?),
            ))
        }
        felix_syntax::Term::Quantified(q, loc, np) => Ok(felix_syntax::Term::Quantified(
            *q,
            loc.clone(),
            Box::new(rewrite_branch_noun_phrase(
                head_marker,
                param_keys,
                rec_var_map,
                shadowed,
                np,
            )?),
        )),
    }
}

fn rewrite_branch_verb_phrase(
    head_marker: &str,
    param_keys: &[String],
    rec_var_map: &BTreeMap<String, felix_syntax::VarSymbol>,
    shadowed: &BTreeSet<String>,
    vp: &felix_syntax::VerbPhrase,
) -> Result<felix_syntax::VerbPhrase, String> {
    let rw_adjs = |adjs: &[felix_syntax::Adj]| -> Result<Vec<felix_syntax::Adj>, String> {
        let mut out = Vec::with_capacity(adjs.len());
        for a in adjs {
            let mut args = Vec::with_capacity(a.args.len());
            for t in &a.args {
                args.push(rewrite_branch_term(
                    head_marker,
                    param_keys,
                    rec_var_map,
                    shadowed,
                    t,
                )?);
            }
            out.push(felix_syntax::Adj {
                location: a.location.clone(),
                item: a.item.clone(),
                args,
            });
        }
        Ok(out)
    };
    let rw_verb = |v: &felix_syntax::Verb| -> Result<felix_syntax::Verb, String> {
        let mut args = Vec::with_capacity(v.args.len());
        for t in &v.args {
            args.push(rewrite_branch_term(
                head_marker,
                param_keys,
                rec_var_map,
                shadowed,
                t,
            )?);
        }
        Ok(felix_syntax::Verb {
            location: v.location.clone(),
            item: v.item.clone(),
            args,
        })
    };
    match vp {
        felix_syntax::VerbPhrase::Verb(v) => Ok(felix_syntax::VerbPhrase::Verb(rw_verb(v)?)),
        felix_syntax::VerbPhrase::VerbNot(v) => Ok(felix_syntax::VerbPhrase::VerbNot(rw_verb(v)?)),
        felix_syntax::VerbPhrase::Adj(adjs) => Ok(felix_syntax::VerbPhrase::Adj(rw_adjs(adjs)?)),
        felix_syntax::VerbPhrase::AdjNot(adjs) => {
            Ok(felix_syntax::VerbPhrase::AdjNot(rw_adjs(adjs)?))
        }
    }
}

fn rewrite_branch_adj_ls(
    head_marker: &str,
    param_keys: &[String],
    rec_var_map: &BTreeMap<String, felix_syntax::VarSymbol>,
    shadowed: &BTreeSet<String>,
    adjs: &[felix_syntax::AdjL],
) -> Result<Vec<felix_syntax::AdjL>, String> {
    let mut out = Vec::with_capacity(adjs.len());
    for a in adjs {
        let mut args = Vec::with_capacity(a.args.len());
        for t in &a.args {
            args.push(rewrite_branch_term(
                head_marker,
                param_keys,
                rec_var_map,
                shadowed,
                t,
            )?);
        }
        out.push(felix_syntax::AdjL {
            location: a.location.clone(),
            item: a.item.clone(),
            args,
        });
    }
    Ok(out)
}

fn rewrite_branch_adj_rs(
    head_marker: &str,
    param_keys: &[String],
    rec_var_map: &BTreeMap<String, felix_syntax::VarSymbol>,
    shadowed: &BTreeSet<String>,
    adjs: &[felix_syntax::AdjR],
) -> Result<Vec<felix_syntax::AdjR>, String> {
    let mut out = Vec::with_capacity(adjs.len());
    for a in adjs {
        match a {
            felix_syntax::AdjR::Adj {
                location,
                item,
                args,
            } => {
                let mut nargs = Vec::with_capacity(args.len());
                for t in args {
                    nargs.push(rewrite_branch_term(
                        head_marker,
                        param_keys,
                        rec_var_map,
                        shadowed,
                        t,
                    )?);
                }
                out.push(felix_syntax::AdjR::Adj {
                    location: location.clone(),
                    item: item.clone(),
                    args: nargs,
                });
            }
            felix_syntax::AdjR::AttrThat(vp) => {
                out.push(felix_syntax::AdjR::AttrThat(Box::new(
                    rewrite_branch_verb_phrase(head_marker, param_keys, rec_var_map, shadowed, vp)?,
                )));
            }
        }
    }
    Ok(out)
}

fn rewrite_branch_noun_phrase(
    head_marker: &str,
    param_keys: &[String],
    rec_var_map: &BTreeMap<String, felix_syntax::VarSymbol>,
    shadowed: &BTreeSet<String>,
    np: &felix_syntax::NounPhrase,
) -> Result<felix_syntax::NounPhrase, String> {
    let left_adjs = rewrite_branch_adj_ls(
        head_marker,
        param_keys,
        rec_var_map,
        shadowed,
        &np.left_adjs,
    )?;
    let mut noun_args = Vec::with_capacity(np.noun.args.len());
    for t in &np.noun.args {
        noun_args.push(rewrite_branch_term(
            head_marker,
            param_keys,
            rec_var_map,
            shadowed,
            t,
        )?);
    }
    let bound = rewrite_branch_bound(head_marker, param_keys, rec_var_map, shadowed, &np.bound)?;
    let mut s2 = shadowed.clone();
    for v in &np.names {
        s2.insert(v.name_key());
    }
    let right_adjs =
        rewrite_branch_adj_rs(head_marker, param_keys, rec_var_map, &s2, &np.right_adjs)?;
    let such_that = match &np.such_that {
        Some(st) => Some(Box::new(rewrite_branch_stmt(
            head_marker,
            param_keys,
            rec_var_map,
            &s2,
            st,
        )?)),
        None => None,
    };
    Ok(felix_syntax::NounPhrase {
        left_adjs,
        noun: felix_syntax::Noun {
            location: np.noun.location.clone(),
            item: np.noun.item.clone(),
            args: noun_args,
        },
        names: np.names.clone(),
        bound,
        right_adjs,
        such_that,
    })
}

fn rewrite_branch_struct_app_term(
    head_marker: &str,
    param_keys: &[String],
    rec_var_map: &BTreeMap<String, felix_syntax::VarSymbol>,
    shadowed: &BTreeSet<String>,
    app: &felix_syntax::StructApplication<felix_syntax::Term>,
) -> Result<felix_syntax::StructApplication<felix_syntax::Term>, String> {
    let mut args = Vec::with_capacity(app.arguments.len());
    for a in &app.arguments {
        args.push(rewrite_branch_term(
            head_marker,
            param_keys,
            rec_var_map,
            shadowed,
            a,
        )?);
    }
    Ok(felix_syntax::StructApplication {
        phrase: app.phrase.clone(),
        arguments: args,
    })
}

pub fn rewrite_branch_stmt(
    head_marker: &str,
    param_keys: &[String],
    rec_var_map: &BTreeMap<String, felix_syntax::VarSymbol>,
    shadowed: &BTreeSet<String>,
    stmt: &felix_syntax::Stmt,
) -> Result<felix_syntax::Stmt, String> {
    use felix_syntax::Stmt;
    match stmt {
        Stmt::Formula(f) => Ok(Stmt::Formula(rewrite_branch_formula(
            head_marker,
            param_keys,
            rec_var_map,
            shadowed,
            f,
        )?)),
        Stmt::VerbPhrase { args, verb } => {
            let mut nargs = Vec::with_capacity(args.len());
            for t in args {
                nargs.push(rewrite_branch_term(
                    head_marker,
                    param_keys,
                    rec_var_map,
                    shadowed,
                    t,
                )?);
            }
            Ok(Stmt::VerbPhrase {
                args: nargs,
                verb: rewrite_branch_verb_phrase(
                    head_marker,
                    param_keys,
                    rec_var_map,
                    shadowed,
                    verb,
                )?,
            })
        }
        Stmt::Noun {
            polarity,
            args,
            noun,
        } => {
            let mut nargs = Vec::with_capacity(args.len());
            for t in args {
                nargs.push(rewrite_branch_term(
                    head_marker,
                    param_keys,
                    rec_var_map,
                    shadowed,
                    t,
                )?);
            }
            Ok(Stmt::Noun {
                polarity: *polarity,
                args: nargs,
                noun: Box::new(rewrite_branch_noun_phrase(
                    head_marker,
                    param_keys,
                    rec_var_map,
                    shadowed,
                    noun,
                )?),
            })
        }
        Stmt::Struct(subj, snp) => Ok(Stmt::Struct(
            Box::new(rewrite_branch_term(
                head_marker,
                param_keys,
                rec_var_map,
                shadowed,
                subj,
            )?),
            felix_syntax::StructNounPhrase {
                left_modifiers: rewrite_branch_adj_ls(
                    head_marker,
                    param_keys,
                    rec_var_map,
                    shadowed,
                    &snp.left_modifiers,
                )?,
                core: rewrite_branch_struct_app_term(
                    head_marker,
                    param_keys,
                    rec_var_map,
                    shadowed,
                    &snp.core,
                )?,
                right_modifiers: rewrite_branch_adj_rs(
                    head_marker,
                    param_keys,
                    rec_var_map,
                    shadowed,
                    &snp.right_modifiers,
                )?,
                residual: match &snp.residual {
                    Some(r) => Some(Box::new(rewrite_branch_stmt(
                        head_marker,
                        param_keys,
                        rec_var_map,
                        shadowed,
                        r,
                    )?)),
                    None => None,
                },
            },
        )),
        Stmt::ExactStruct(subj, app) => Ok(Stmt::ExactStruct(
            Box::new(rewrite_branch_term(
                head_marker,
                param_keys,
                rec_var_map,
                shadowed,
                subj,
            )?),
            rewrite_branch_struct_app_term(head_marker, param_keys, rec_var_map, shadowed, app)?,
        )),
        Stmt::Exists(loc, np) => Ok(Stmt::Exists(
            loc.clone(),
            Box::new(rewrite_branch_noun_phrase(
                head_marker,
                param_keys,
                rec_var_map,
                shadowed,
                np,
            )?),
        )),
        Stmt::Neg(loc, inner) => Ok(Stmt::Neg(
            loc.clone(),
            Box::new(rewrite_branch_stmt(
                head_marker,
                param_keys,
                rec_var_map,
                shadowed,
                inner,
            )?),
        )),
        Stmt::Connected {
            connective,
            location,
            left,
            right,
        } => Ok(Stmt::Connected {
            connective: *connective,
            location: location.clone(),
            left: Box::new(rewrite_branch_stmt(
                head_marker,
                param_keys,
                rec_var_map,
                shadowed,
                left,
            )?),
            right: Box::new(rewrite_branch_stmt(
                head_marker,
                param_keys,
                rec_var_map,
                shadowed,
                right,
            )?),
        }),
        Stmt::SymbolicQuantified {
            location,
            quantifier,
            vars,
            bound,
            such_that,
            body,
        } => {
            let nb = rewrite_branch_bound(head_marker, param_keys, rec_var_map, shadowed, bound)?;
            let mut s2 = shadowed.clone();
            for v in vars {
                s2.insert(v.name_key());
            }
            let nst = match such_that {
                Some(st) => Some(Box::new(rewrite_branch_stmt(
                    head_marker,
                    param_keys,
                    rec_var_map,
                    &s2,
                    st,
                )?)),
                None => None,
            };
            let nbody = rewrite_branch_stmt(head_marker, param_keys, rec_var_map, &s2, body)?;
            Ok(Stmt::SymbolicQuantified {
                location: location.clone(),
                quantifier: *quantifier,
                vars: vars.clone(),
                bound: nb,
                such_that: nst,
                body: Box::new(nbody),
            })
        }
        Stmt::QuantPhrase {
            location,
            phrase,
            body,
        } => {
            let new_np = rewrite_branch_noun_phrase(
                head_marker,
                param_keys,
                rec_var_map,
                shadowed,
                &phrase.noun_phrase,
            )?;
            let mut s2 = shadowed.clone();
            for v in &phrase.noun_phrase.names {
                s2.insert(v.name_key());
            }
            let nbody = rewrite_branch_stmt(head_marker, param_keys, rec_var_map, &s2, body)?;
            Ok(Stmt::QuantPhrase {
                location: location.clone(),
                phrase: felix_syntax::QuantPhrase {
                    quantifier: phrase.quantifier,
                    noun_phrase: new_np,
                },
                body: Box::new(nbody),
            })
        }
    }
}
