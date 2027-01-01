//! Kernel-replayed construction and validation for direct set-valued
//! `Block::Inductive` declarations (`Felix.Checking.Inductive` +
//! `Felix.Checking.Inductive.Construction`).
//!
//! Every inductive carrier is defined transparently as
//! `λp_1..p_k. SetLfp(D(p), λS. Sep(D(p), λx. ∨_i (∃v_1..v_n. conds_i(S) ∧ x = r_i)))`.
//!
//! Every emitted law (`{M}_intro_1..c`, `{M}_dom_subset`, `{M}_cases`,
//! `{M}_induct`) is proved in `felix_kernel` from the foundation axioms,
//! `SetLfp` rules, verified clause domain guards, and verified monotonicity
//! proofs for any nested recursive carrier contexts, and independently replayed
//! via `felix_kernel::replay_closed_derivation`.

use std::collections::BTreeSet;

use felix_core::{
    check_canonical_core, instantiate_canonical, CanonicalTerm, CheckedFoundation,
    CoreIntrinsicTag, CoreType, FoundationAxiomTag, FrozenCheckedCore, GlobalTyping,
    ScopedCheckedCore,
};
use felix_kernel::{
    conjunction_introduction_proof, conjunction_left_proof, conjunction_right_proof,
    set_lfp_bound_proof, set_lfp_fixed_proof, set_lfp_induct_proof,
};

use crate::identity::GlobalId;
use crate::kernel_helpers::{
    apply_conditions, assume, axiom, build_left_conj, characteristic, conjunctions, convert,
    disjunctions, elim_left_disjunction, eliminate_witnesses, eq_set, eq_sym, exists_e, exists_i,
    exists_many, foralls, implications, indexed_hyp, intro_left_disjunct, introduce_set_foralls,
    member, mp, parameters_at, reflexive, rewrite, rewrite_elem, rewrite_set, sep, shift, shift_by,
    specialize, subset_term, use_import, variables, with_proof, Build, Ctx, Proof, ProofImport,
    Term,
};

/// A validated condition in a direct inductive clause (source AST level).
#[derive(Clone, Debug)]
pub enum ValidatedInductiveCondition {
    Side(felix_syntax::Formula),
    Recursive {
        element: felix_syntax::Expr,
        direct: bool,
        hole_key: String,
        context_expr: felix_syntax::Expr,
    },
}

/// A validated clause in a direct inductive declaration (source AST level).
#[derive(Clone, Debug)]
pub struct ValidatedInductiveClause {
    pub local_vars: Vec<felix_syntax::VarSymbol>,
    pub conditions: Vec<ValidatedInductiveCondition>,
    pub result: felix_syntax::Expr,
}

/// Fully validated source inductive declaration ready for elaboration.
#[derive(Clone, Debug)]
pub struct ValidatedInductive {
    pub carrier_marker: String,
    pub params: Vec<felix_syntax::VarSymbol>,
    pub domain: felix_syntax::Expr,
    pub clauses: Vec<ValidatedInductiveClause>,
}

/// Checked inductive condition in de Bruijn Core.
#[derive(Clone, Debug)]
pub enum CheckedInductiveCondition {
    /// Proposition checked in `[params, clause_vars]`.
    Side(ScopedCheckedCore<GlobalId>),
    /// Direct recursive membership `element ∈ S`, where `element` is checked in `[params, clause_vars]`.
    DirectRecursive {
        element: ScopedCheckedCore<GlobalId>,
    },
    /// Nested recursive membership `element ∈ C[S]`, where `element` is checked in
    /// `[params, clause_vars]` and `context_body` is checked in `[params, clause_vars, S]`
    /// (with `S` as `Bound(0)`).
    NestedRecursive {
        element: ScopedCheckedCore<GlobalId>,
        context_body: ScopedCheckedCore<GlobalId>,
        /// Index into the deduplicated `mono_targets` table.
        mono_slot: usize,
    },
}

/// Checked inductive clause in de Bruijn Core.
#[derive(Clone, Debug)]
pub struct CheckedInductiveClause {
    pub local_var_count: usize,
    pub conditions: Vec<CheckedInductiveCondition>,
    /// Result term checked in `[params, clause_vars]`.
    pub result: ScopedCheckedCore<GlobalId>,
}

/// Checked inductive specification ready for `SetLfp` operator & proof construction.
#[derive(Clone, Debug)]
pub struct CheckedInductiveSpec {
    pub param_count: usize,
    /// Domain `D(params)` checked in `[params]`.
    pub domain: ScopedCheckedCore<GlobalId>,
    pub clauses: Vec<CheckedInductiveClause>,
    /// Deduplicated closed monotonicity targets for nested recursive carrier contexts:
    /// `∀params, vars, A, B. A ⊆ B → C(params, vars, A) ⊆ C(params, vars, B)`.
    pub mono_targets: Vec<(
        usize,
        usize,
        ScopedCheckedCore<GlobalId>,
        FrozenCheckedCore<GlobalId>,
    )>,
}

/// Source of a verified clause domain guard.
#[derive(Clone, Copy, Debug)]
pub enum GuardSource<'a> {
    Foundation(FoundationAxiomTag),
    Imported(ProofImport<'a>),
}

// ---------------------------------------------------------------------------
// 1. Source AST validation (`Felix.Checking.Inductive.validateDirectInductive`)
// ---------------------------------------------------------------------------

pub fn validate_direct_inductive(
    inductive: &felix_syntax::abstract_ast::InductiveDecl,
    block_marker: &str,
) -> Result<ValidatedInductive, String> {
    let carrier_sym = &inductive.head.symbol;
    let carrier_marker = if carrier_sym.marker.0.is_empty() {
        block_marker.to_string()
    } else {
        carrier_sym.marker.0.clone()
    };
    let params = inductive.head.vars.clone();
    let mut param_keys = BTreeSet::new();
    for p in &params {
        let key = p.name_key();
        if !param_keys.insert(key.clone()) {
            return Err(format!("inductive parameter is repeated: {key}"));
        }
    }
    if inductive.intros.is_empty() {
        return Err("inductive declaration must have at least one introduction rule".into());
    }

    validate_first_order_set_expr(&inductive.carrier)?;
    for v in expr_vars(&inductive.carrier) {
        if !param_keys.contains(&v.name_key()) {
            return Err(format!(
                "the inductive domain contains an unbound variable: {}",
                v.name_key()
            ));
        }
    }
    if expr_mentions_carrier(&carrier_marker, &inductive.carrier) {
        return Err("the inductive domain must be independent of its carrier".into());
    }

    let mut clauses = Vec::with_capacity(inductive.intros.len());
    for rule in &inductive.intros {
        clauses.push(validate_clause(
            &carrier_marker,
            &params,
            &param_keys,
            rule,
        )?);
    }

    Ok(ValidatedInductive {
        carrier_marker,
        params,
        domain: inductive.carrier.clone(),
        clauses,
    })
}

fn validate_clause(
    carrier_marker: &str,
    params: &[felix_syntax::VarSymbol],
    param_keys: &BTreeSet<String>,
    rule: &felix_syntax::abstract_ast::InductiveIntro,
) -> Result<ValidatedInductiveClause, String> {
    let mut conditions = Vec::with_capacity(rule.premises.len());
    for prem in &rule.premises {
        conditions.push(validate_condition(carrier_marker, params, prem)?);
    }
    let result = validate_result(carrier_marker, params, &rule.conclusion)?;

    let mut seen = param_keys.clone();
    let mut local_vars = Vec::new();
    for prem in &rule.premises {
        for v in formula_vars(prem) {
            if seen.insert(v.name_key()) {
                local_vars.push(v);
            }
        }
    }
    for v in expr_vars(&result) {
        if seen.insert(v.name_key()) {
            local_vars.push(v);
        }
    }

    Ok(ValidatedInductiveClause {
        local_vars,
        conditions,
        result,
    })
}

fn validate_result(
    carrier_marker: &str,
    params: &[felix_syntax::VarSymbol],
    formula: &felix_syntax::Formula,
) -> Result<felix_syntax::Expr, String> {
    let Some((elem, target)) = membership_formula(formula) else {
        return Err("an inductive result must have the form t \\in F(args)".into());
    };
    if !matches_carrier(carrier_marker, params, target) {
        return Err("an inductive result must have the form t \\in F(args)".into());
    }
    if expr_mentions_carrier(carrier_marker, elem) {
        return Err("an inductive result term must not mention its carrier".into());
    }
    validate_first_order_set_expr(elem)?;
    Ok(elem.clone())
}

fn validate_condition(
    carrier_marker: &str,
    params: &[felix_syntax::VarSymbol],
    formula: &felix_syntax::Formula,
) -> Result<ValidatedInductiveCondition, String> {
    if !formula_mentions_carrier(carrier_marker, formula) {
        validate_first_order_formula(formula)?;
        return Ok(ValidatedInductiveCondition::Side(formula.clone()));
    }
    let Some((rec_term, rec_carrier)) = membership_formula(formula) else {
        return Err(
            "an inductive carrier occurrence must be in the set operand of a membership premise"
                .into(),
        );
    };
    if expr_mentions_carrier(carrier_marker, rec_term) {
        return Err("a recursive occurrence must be in the carrier of a membership premise".into());
    }
    validate_first_order_set_expr(rec_term)?;

    let direct = matches_carrier(carrier_marker, params, rec_carrier);
    let hole_key = "\0__ind_hole".to_string();
    let hole_var =
        felix_syntax::VarSymbol::named(felix_syntax::Location::anonymous(0, 0), hole_key.clone());
    let context_expr = replace_carrier(carrier_marker, params, &hole_var, rec_carrier)?;
    Ok(ValidatedInductiveCondition::Recursive {
        element: rec_term.clone(),
        direct,
        hole_key,
        context_expr,
    })
}

fn membership_formula(
    f: &felix_syntax::Formula,
) -> Option<(&felix_syntax::Expr, &felix_syntax::Expr)> {
    if let felix_syntax::Formula::Chain(felix_syntax::Chain::Base {
        lhs,
        sign: felix_syntax::Sign::Positive,
        relation: felix_syntax::Relation::Symbol(_, rel_sym, rel_params),
        rhs,
    }) = f
    {
        if lhs.len() == 1
            && rhs.len() == 1
            && rel_params.is_empty()
            && matches!(
                crate::set_construction::fixed_semantic_relation(rel_sym),
                Some(crate::set_construction::FixedSemanticMeaning::Intrinsic(
                    CoreIntrinsicTag::Member,
                ))
            )
        {
            return Some((&lhs[0], &rhs[0]));
        }
    }
    None
}

fn matches_carrier(
    carrier_marker: &str,
    params: &[felix_syntax::VarSymbol],
    expr: &felix_syntax::Expr,
) -> bool {
    if let felix_syntax::Expr::Op(_, item, args) = expr {
        if item.marker.0 == carrier_marker && args.len() == params.len() {
            return args.iter().zip(params.iter()).all(|(a, p)| match a {
                felix_syntax::Expr::Var(v) => v.name_key() == p.name_key(),
                _ => false,
            });
        }
    }
    false
}

fn replace_carrier(
    carrier_marker: &str,
    params: &[felix_syntax::VarSymbol],
    hole: &felix_syntax::VarSymbol,
    expr: &felix_syntax::Expr,
) -> Result<felix_syntax::Expr, String> {
    use felix_syntax::Expr;
    enum Work<'a> {
        Visit(&'a Expr),
        BuildOp(felix_syntax::Location, felix_syntax::MixfixItem, usize),
        BuildFiniteSet(felix_syntax::Location, usize),
    }
    let mut stack = vec![Work::Visit(expr)];
    let mut out: Vec<Expr> = Vec::new();
    while let Some(item) = stack.pop() {
        match item {
            Work::Visit(cur) => match cur {
                Expr::Op(loc, item_mf, args) => {
                    if item_mf.marker.0 == carrier_marker {
                        if matches_carrier(carrier_marker, params, cur) {
                            out.push(Expr::Var(hole.clone()));
                        } else {
                            return Err(
                                "the inductive carrier occurs with arguments other than its declared parameters"
                                    .into(),
                            );
                        }
                    } else {
                        stack.push(Work::BuildOp(loc.clone(), item_mf.clone(), args.len()));
                        for a in args.iter().rev() {
                            stack.push(Work::Visit(a));
                        }
                    }
                }
                Expr::FiniteSet(loc, elems) => {
                    stack.push(Work::BuildFiniteSet(loc.clone(), elems.len()));
                    for e in elems.iter().rev() {
                        stack.push(Work::Visit(e));
                    }
                }
                Expr::Var(_) | Expr::NaturalNumeral(..) | Expr::OpaqueInteger(..) => {
                    out.push(cur.clone());
                }
                _ => {
                    return Err(
                        "this recursive carrier context is outside the supported first-order set-term fragment"
                            .into(),
                    );
                }
            },
            Work::BuildOp(loc, item_mf, n) => {
                let start = out.len() - n;
                let new_args = out.split_off(start);
                out.push(Expr::Op(loc, item_mf, new_args));
            }
            Work::BuildFiniteSet(loc, n) => {
                let start = out.len() - n;
                let new_elems = out.split_off(start);
                out.push(Expr::FiniteSet(loc, new_elems));
            }
        }
    }
    Ok(out.pop().unwrap())
}

fn validate_first_order_set_expr(expr: &felix_syntax::Expr) -> Result<(), String> {
    use felix_syntax::Expr;
    let mut stack = vec![expr];
    while let Some(cur) = stack.pop() {
        match cur {
            Expr::Var(_) | Expr::NaturalNumeral(..) | Expr::OpaqueInteger(..) => {}
            Expr::Op(_, _, args) => stack.extend(args.iter().rev()),
            Expr::FiniteSet(_, elems) => stack.extend(elems.iter().rev()),
            _ => {
                return Err(
                    "higher-order, quantified, and set-construction syntax is not supported in direct inductive declarations"
                        .into(),
                );
            }
        }
    }
    Ok(())
}

fn validate_first_order_formula(f: &felix_syntax::Formula) -> Result<(), String> {
    use felix_syntax::{Chain, Formula, Relation};
    let check_rel = |r: &Relation| -> Result<(), String> {
        match r {
            Relation::Symbol(_, _, params) => {
                for p in params {
                    validate_first_order_set_expr(p)?;
                }
                Ok(())
            }
            Relation::Expr(_, e) => validate_first_order_set_expr(e),
        }
    };
    let mut stack = vec![f];
    while let Some(cur) = stack.pop() {
        match cur {
            Formula::Chain(chain) => {
                let mut c = chain;
                loop {
                    match c {
                        Chain::Base {
                            lhs, relation, rhs, ..
                        } => {
                            for e in lhs {
                                validate_first_order_set_expr(e)?;
                            }
                            check_rel(relation)?;
                            for e in rhs {
                                validate_first_order_set_expr(e)?;
                            }
                            break;
                        }
                        Chain::Cons {
                            lhs,
                            relation,
                            rest,
                            ..
                        } => {
                            for e in lhs {
                                validate_first_order_set_expr(e)?;
                            }
                            check_rel(relation)?;
                            c = rest.as_ref();
                        }
                    }
                }
            }
            Formula::SetMap(_, _, fun, dom, cod) => {
                validate_first_order_set_expr(fun)?;
                validate_first_order_set_expr(dom)?;
                validate_first_order_set_expr(cod)?;
            }
            Formula::Predicate(_, _, _, args) => {
                for a in args {
                    validate_first_order_set_expr(a)?;
                }
            }
            Formula::Connected(_, _, l, r) => {
                stack.push(r);
                stack.push(l);
            }
            Formula::Neg(_, inner) => stack.push(inner),
            Formula::Constant(..) => {}
            _ => {
                return Err(
                    "higher-order, quantified, and set-construction syntax is not supported in direct inductive declarations"
                        .into(),
                );
            }
        }
    }
    Ok(())
}

fn push_expr_vars(expr: &felix_syntax::Expr, out: &mut Vec<felix_syntax::VarSymbol>) {
    use felix_syntax::Expr;
    let mut stack = vec![expr];
    while let Some(cur) = stack.pop() {
        match cur {
            Expr::Var(v) => out.push(v.clone()),
            Expr::Op(_, _, args) => stack.extend(args.iter().rev()),
            Expr::FiniteSet(_, elems) => stack.extend(elems.iter().rev()),
            _ => {}
        }
    }
}

fn expr_vars(expr: &felix_syntax::Expr) -> Vec<felix_syntax::VarSymbol> {
    let mut out = Vec::new();
    push_expr_vars(expr, &mut out);
    out
}

fn formula_vars(f: &felix_syntax::Formula) -> Vec<felix_syntax::VarSymbol> {
    use felix_syntax::{Chain, Formula, Relation};
    let push_rel_vars = |r: &Relation, out: &mut Vec<felix_syntax::VarSymbol>| match r {
        Relation::Symbol(_, _, params) => {
            for p in params {
                push_expr_vars(p, out);
            }
        }
        Relation::Expr(_, e) => push_expr_vars(e, out),
    };
    let mut out = Vec::new();
    let mut stack = vec![f];
    while let Some(cur) = stack.pop() {
        match cur {
            Formula::Chain(chain) => {
                let mut c = chain;
                loop {
                    match c {
                        Chain::Base {
                            lhs, relation, rhs, ..
                        } => {
                            for e in lhs {
                                push_expr_vars(e, &mut out);
                            }
                            push_rel_vars(relation, &mut out);
                            for e in rhs {
                                push_expr_vars(e, &mut out);
                            }
                            break;
                        }
                        Chain::Cons {
                            lhs,
                            relation,
                            rest,
                            ..
                        } => {
                            for e in lhs {
                                push_expr_vars(e, &mut out);
                            }
                            push_rel_vars(relation, &mut out);
                            c = rest.as_ref();
                        }
                    }
                }
            }
            Formula::SetMap(_, _, fun, dom, cod) => {
                push_expr_vars(fun, &mut out);
                push_expr_vars(dom, &mut out);
                push_expr_vars(cod, &mut out);
            }
            Formula::Predicate(_, _, _, args) => {
                for a in args {
                    push_expr_vars(a, &mut out);
                }
            }
            Formula::Connected(_, _, l, r) => {
                stack.push(r);
                stack.push(l);
            }
            Formula::Neg(_, inner) => stack.push(inner),
            _ => {}
        }
    }
    out
}

fn aggregate_entry_expr(entry: &felix_syntax::StructAggregateEntry) -> &felix_syntax::Expr {
    match entry {
        felix_syntax::StructAggregateEntry::Positional(e) => e,
        felix_syntax::StructAggregateEntry::Named { value, .. } => value,
    }
}

enum CarrierScanNode<'a> {
    Expr(&'a felix_syntax::Expr),
    Typed(&'a felix_syntax::TypedExpression),
    Stmt(&'a felix_syntax::Stmt),
    Formula(&'a felix_syntax::Formula),
    Bound(&'a felix_syntax::Bound),
    Rel(&'a felix_syntax::Relation),
    SynTerm(&'a felix_syntax::Term),
    Noun(&'a felix_syntax::NounPhrase),
    Verb(&'a felix_syntax::VerbPhrase),
    StructNoun(&'a felix_syntax::StructNounPhrase),
    AdjR(&'a felix_syntax::AdjR),
}

fn scan_nodes_mention_carrier(carrier: &str, mut stack: Vec<CarrierScanNode<'_>>) -> bool {
    use felix_syntax::{
        AdjR, Bound, Chain, Expr, Formula, Relation, Stmt, Term as SynTerm, TypedExpression,
        VerbPhrase,
    };
    while let Some(node) = stack.pop() {
        match node {
            CarrierScanNode::Expr(expr) => match expr {
                Expr::Var(_)
                | Expr::NaturalNumeral(..)
                | Expr::OpaqueInteger(..)
                | Expr::TypedConstant(..) => {}
                Expr::HigherApply(_, f, a, _) => {
                    stack.push(CarrierScanNode::Typed(a));
                    stack.push(CarrierScanNode::Typed(f));
                }
                Expr::Lambda(_, _, _, b) | Expr::Select(_, _, b) => {
                    stack.push(CarrierScanNode::Typed(b));
                }
                Expr::Op(_, item, args) => {
                    if item.marker.0 == carrier {
                        return true;
                    }
                    stack.extend(args.iter().map(CarrierScanNode::Expr));
                }
                Expr::StructOp(_, _, arg) => {
                    if let Some(a) = arg.as_deref() {
                        stack.push(CarrierScanNode::Expr(a));
                    }
                }
                Expr::FiniteSet(_, elems) => {
                    stack.extend(elems.iter().map(CarrierScanNode::Expr));
                }
                Expr::Sep(_, _, b, p) | Expr::ReplacePred(_, _, _, b, p) => {
                    stack.push(CarrierScanNode::Stmt(p));
                    stack.push(CarrierScanNode::Expr(b));
                }
                Expr::Replace(_, val, bounds, cond) => {
                    if let Some(c) = cond.as_deref() {
                        stack.push(CarrierScanNode::Stmt(c));
                    }
                    stack.extend(bounds.iter().map(|(_, b)| CarrierScanNode::Expr(b)));
                    stack.push(CarrierScanNode::Expr(val));
                }
                Expr::StructAggregate(_, app, entries) => {
                    if let Some(a) = app {
                        stack.extend(a.arguments.iter().map(CarrierScanNode::Expr));
                    }
                    stack.extend(
                        entries
                            .iter()
                            .map(|e| CarrierScanNode::Expr(aggregate_entry_expr(e))),
                    );
                }
                Expr::StructReduct(_, app, r) => {
                    stack.extend(app.arguments.iter().map(CarrierScanNode::Expr));
                    stack.push(CarrierScanNode::Expr(r));
                }
                Expr::StructReconstruction(_, app, r, entries) => {
                    stack.extend(app.arguments.iter().map(CarrierScanNode::Expr));
                    stack.push(CarrierScanNode::Expr(r));
                    stack.extend(
                        entries
                            .iter()
                            .map(|e| CarrierScanNode::Expr(aggregate_entry_expr(e))),
                    );
                }
            },
            CarrierScanNode::Typed(te) => match te {
                TypedExpression::Expr(e) => stack.push(CarrierScanNode::Expr(e)),
                TypedExpression::Formula(f) => stack.push(CarrierScanNode::Formula(f)),
            },
            CarrierScanNode::Stmt(s) => match s {
                Stmt::Formula(f) => stack.push(CarrierScanNode::Formula(f)),
                Stmt::Neg(_, inner) => stack.push(CarrierScanNode::Stmt(inner)),
                Stmt::Connected { left, right, .. } => {
                    stack.push(CarrierScanNode::Stmt(right));
                    stack.push(CarrierScanNode::Stmt(left));
                }
                Stmt::SymbolicQuantified {
                    bound,
                    such_that,
                    body,
                    ..
                } => {
                    stack.push(CarrierScanNode::Stmt(body));
                    if let Some(c) = such_that.as_deref() {
                        stack.push(CarrierScanNode::Stmt(c));
                    }
                    stack.push(CarrierScanNode::Bound(bound));
                }
                Stmt::Exists(_, np) => stack.push(CarrierScanNode::Noun(np)),
                Stmt::QuantPhrase { phrase, body, .. } => {
                    stack.push(CarrierScanNode::Stmt(body));
                    stack.push(CarrierScanNode::Noun(&phrase.noun_phrase));
                }
                Stmt::VerbPhrase { args, verb } => {
                    stack.extend(args.iter().map(CarrierScanNode::SynTerm));
                    stack.push(CarrierScanNode::Verb(verb));
                }
                Stmt::Noun { args, noun, .. } => {
                    stack.extend(args.iter().map(CarrierScanNode::SynTerm));
                    stack.push(CarrierScanNode::Noun(noun));
                }
                Stmt::Struct(subj, snp) => {
                    stack.push(CarrierScanNode::SynTerm(subj));
                    stack.push(CarrierScanNode::StructNoun(snp));
                }
                Stmt::ExactStruct(subj, app) => {
                    stack.push(CarrierScanNode::SynTerm(subj));
                    stack.extend(app.arguments.iter().map(CarrierScanNode::SynTerm));
                }
            },
            CarrierScanNode::SynTerm(t) => match t {
                SynTerm::Expr(e) => stack.push(CarrierScanNode::Expr(e)),
                SynTerm::Fun(fun) => {
                    stack.extend(fun.args.iter().map(CarrierScanNode::SynTerm));
                }
                SynTerm::Iota(_, _, body) => stack.push(CarrierScanNode::Stmt(body)),
                SynTerm::Quantified(_, _, np) => stack.push(CarrierScanNode::Noun(np)),
            },
            CarrierScanNode::Noun(np) => {
                for al in &np.left_adjs {
                    stack.extend(al.args.iter().map(CarrierScanNode::SynTerm));
                }
                stack.extend(np.noun.args.iter().map(CarrierScanNode::SynTerm));
                stack.push(CarrierScanNode::Bound(&np.bound));
                for ar in &np.right_adjs {
                    stack.push(CarrierScanNode::AdjR(ar));
                }
                if let Some(r) = np.such_that.as_deref() {
                    stack.push(CarrierScanNode::Stmt(r));
                }
            }
            CarrierScanNode::StructNoun(snp) => {
                stack.extend(snp.core.arguments.iter().map(CarrierScanNode::SynTerm));
                for al in &snp.left_modifiers {
                    stack.extend(al.args.iter().map(CarrierScanNode::SynTerm));
                }
                for ar in &snp.right_modifiers {
                    stack.push(CarrierScanNode::AdjR(ar));
                }
                if let Some(r) = snp.residual.as_deref() {
                    stack.push(CarrierScanNode::Stmt(r));
                }
            }
            CarrierScanNode::AdjR(ar) => match ar {
                AdjR::Adj { args, .. } => {
                    stack.extend(args.iter().map(CarrierScanNode::SynTerm));
                }
                AdjR::AttrThat(vp) => stack.push(CarrierScanNode::Verb(vp)),
            },
            CarrierScanNode::Verb(vp) => match vp {
                VerbPhrase::Adj(adjs) | VerbPhrase::AdjNot(adjs) => {
                    for a in adjs {
                        stack.extend(a.args.iter().map(CarrierScanNode::SynTerm));
                    }
                }
                VerbPhrase::Verb(v) | VerbPhrase::VerbNot(v) => {
                    stack.extend(v.args.iter().map(CarrierScanNode::SynTerm));
                }
            },
            CarrierScanNode::Bound(b) => match b {
                Bound::Unbounded => {}
                Bound::Bounded {
                    relation, target, ..
                } => {
                    stack.push(CarrierScanNode::Rel(relation));
                    stack.push(CarrierScanNode::Expr(target));
                }
            },
            CarrierScanNode::Rel(r) => match r {
                Relation::Symbol(_, _, params) => {
                    stack.extend(params.iter().map(CarrierScanNode::Expr));
                }
                Relation::Expr(_, e) => stack.push(CarrierScanNode::Expr(e)),
            },
            CarrierScanNode::Formula(f) => match f {
                Formula::Chain(chain) => {
                    let mut c = chain;
                    loop {
                        match c {
                            Chain::Base {
                                lhs, relation, rhs, ..
                            } => {
                                stack.extend(lhs.iter().map(CarrierScanNode::Expr));
                                stack.push(CarrierScanNode::Rel(relation));
                                stack.extend(rhs.iter().map(CarrierScanNode::Expr));
                                break;
                            }
                            Chain::Cons {
                                lhs,
                                relation,
                                rest,
                                ..
                            } => {
                                stack.extend(lhs.iter().map(CarrierScanNode::Expr));
                                stack.push(CarrierScanNode::Rel(relation));
                                c = rest.as_ref();
                            }
                        }
                    }
                }
                Formula::SetMap(_, _, fun, dom, cod) => {
                    stack.push(CarrierScanNode::Expr(cod));
                    stack.push(CarrierScanNode::Expr(dom));
                    stack.push(CarrierScanNode::Expr(fun));
                }
                Formula::Expression(e) => stack.push(CarrierScanNode::Expr(e)),
                Formula::Predicate(_, _, _, args) => {
                    stack.extend(args.iter().map(CarrierScanNode::Expr));
                }
                Formula::Connected(_, _, l, r) => {
                    stack.push(CarrierScanNode::Formula(r));
                    stack.push(CarrierScanNode::Formula(l));
                }
                Formula::Neg(_, inner) => stack.push(CarrierScanNode::Formula(inner)),
                Formula::Quantified(_, _, _, bound, body) => {
                    stack.push(CarrierScanNode::Formula(body));
                    stack.push(CarrierScanNode::Bound(bound));
                }
                Formula::TypedQuantified(_, _, _, _, body) => {
                    stack.push(CarrierScanNode::Formula(body));
                }
                Formula::Constant(..) => {}
            },
        }
    }
    false
}

fn expr_mentions_carrier(carrier: &str, expr: &felix_syntax::Expr) -> bool {
    scan_nodes_mention_carrier(carrier, vec![CarrierScanNode::Expr(expr)])
}

fn formula_mentions_carrier(carrier: &str, f: &felix_syntax::Formula) -> bool {
    scan_nodes_mention_carrier(carrier, vec![CarrierScanNode::Formula(f)])
}

// ---------------------------------------------------------------------------
// 2. Term builders (`SetLfp` operator, guards, monotonicities, targets)
// ---------------------------------------------------------------------------

fn instantiate_context_at(context_body: &Term, replacement: &Term, extra_depth: usize) -> Term {
    let lifted = felix_core::shift_canonical(extra_depth, 1, context_body);
    instantiate_canonical(replacement, &lifted)
}

fn condition_term_at(
    cond: &CheckedInductiveCondition,
    candidate: &Term,
    extra_depth: usize,
) -> Term {
    match cond {
        CheckedInductiveCondition::Side(f) => shift_by(extra_depth, f.term()),
        CheckedInductiveCondition::DirectRecursive { element } => {
            member(shift_by(extra_depth, element.term()), candidate.clone())
        }
        CheckedInductiveCondition::NestedRecursive {
            element,
            context_body,
            ..
        } => {
            let elem = shift_by(extra_depth, element.term());
            let carrier = instantiate_context_at(context_body.term(), candidate, extra_depth);
            member(elem, carrier)
        }
    }
}

fn shift_params_past_middle(term: &Term, var_count: usize, mid: usize) -> Term {
    felix_core::shift_canonical(mid, var_count, term)
}

fn condition_term_with_middle(
    cond: &CheckedInductiveCondition,
    var_count: usize,
    mid: usize,
    candidate: &Term,
) -> Term {
    match cond {
        CheckedInductiveCondition::Side(f) => shift_params_past_middle(f.term(), var_count, mid),
        CheckedInductiveCondition::DirectRecursive { element } => member(
            shift_params_past_middle(element.term(), var_count, mid),
            candidate.clone(),
        ),
        CheckedInductiveCondition::NestedRecursive {
            element,
            context_body,
            ..
        } => {
            let elem = shift_params_past_middle(element.term(), var_count, mid);
            let shifted_ctx = felix_core::shift_canonical(mid, var_count + 1, context_body.term());
            let carrier = instantiate_canonical(candidate, &shifted_ctx);
            member(elem, carrier)
        }
    }
}

fn clause_body_in_mid(
    mid: usize,
    candidate_in_mid: &Term,
    elem_in_mid: &Term,
    clause: &CheckedInductiveClause,
) -> Term {
    let n = clause.local_var_count;
    let cand = shift_by(n, candidate_in_mid);
    let elem = shift_by(n, elem_in_mid);
    let mut conjuncts: Vec<Term> = clause
        .conditions
        .iter()
        .map(|c| condition_term_with_middle(c, n, mid, &cand))
        .collect();
    let res = shift_params_past_middle(clause.result.term(), n, mid);
    conjuncts.push(eq_set(elem, res));
    let body = conjunctions(conjuncts);
    (0..n).fold(body, |acc, _| CanonicalTerm::exists(CoreType::Set, acc))
}

fn operator_predicate_in_mid(
    spec: &CheckedInductiveSpec,
    mid: usize,
    candidate_in_mid: &Term,
) -> Term {
    let cand_x = shift(candidate_in_mid);
    let x = CanonicalTerm::Bound(0);
    let branches: Vec<Term> = spec
        .clauses
        .iter()
        .map(|cl| clause_body_in_mid(mid + 1, &cand_x, &x, cl))
        .collect();
    CanonicalTerm::lam(CoreType::Set, disjunctions(branches))
}

pub fn inductive_operator_in_mid(spec: &CheckedInductiveSpec, mid: usize) -> Term {
    let dom = shift_by(mid + 1, spec.domain.term());
    let pred = operator_predicate_in_mid(spec, mid + 1, &CanonicalTerm::Bound(0));
    CanonicalTerm::lam(CoreType::Set, sep(dom, pred))
}

pub fn inductive_lfp_in_params(spec: &CheckedInductiveSpec) -> Term {
    let dom = spec.domain.term().clone();
    let op = inductive_operator_in_mid(spec, 0);
    CanonicalTerm::app(
        CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::ISetLfp), dom),
        op,
    )
}

pub fn inductive_carrier_lambda(spec: &CheckedInductiveSpec) -> Term {
    let mut body = inductive_lfp_in_params(spec);
    for _ in 0..spec.param_count {
        body = CanonicalTerm::lam(CoreType::Set, body);
    }
    body
}

pub fn clause_guard_target(
    gt: &GlobalTyping<GlobalId>,
    spec: &CheckedInductiveSpec,
    clause_idx: usize,
) -> Build<FrozenCheckedCore<GlobalId>> {
    let cl = &spec.clauses[clause_idx];
    let n = cl.local_var_count;
    let dom = shift_by(n, spec.domain.term());
    let conds: Vec<Term> = cl
        .conditions
        .iter()
        .map(|c| condition_term_at(c, &dom, 0))
        .collect();
    let concl = member(cl.result.term().clone(), dom);
    let body = implications(conds, concl);
    let closed = foralls(spec.param_count + n, body);
    check_canonical_core(gt, &closed)
        .map_err(|e| format!("inductive guard target ill-typed: {e:?}"))
}

pub fn nested_monotonicity_target(
    gt: &GlobalTyping<GlobalId>,
    param_count: usize,
    var_count: usize,
    context_body: &ScopedCheckedCore<GlobalId>,
) -> Build<FrozenCheckedCore<GlobalId>> {
    let left = instantiate_context_at(context_body.term(), &CanonicalTerm::Bound(1), 2);
    let right = instantiate_context_at(context_body.term(), &CanonicalTerm::Bound(0), 2);
    let body = CanonicalTerm::imp(
        subset_term(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
        subset_term(left, right),
    );
    let closed = foralls(param_count + var_count + 2, body);
    check_canonical_core(gt, &closed)
        .map_err(|e| format!("inductive monotonicity target ill-typed: {e:?}"))
}

fn lift_infallible_term(t: &CanonicalTerm<std::convert::Infallible>) -> Term {
    match t {
        CanonicalTerm::Bound(i) => CanonicalTerm::Bound(*i),
        CanonicalTerm::Global(v) => match *v {},
        CanonicalTerm::Intrinsic(tag) => CanonicalTerm::Intrinsic(*tag),
        CanonicalTerm::LogicalSelect(ty) => CanonicalTerm::LogicalSelect(ty.clone()),
        CanonicalTerm::OpaqueInteger(n) => CanonicalTerm::OpaqueInteger(n.clone()),
        CanonicalTerm::Falsum => CanonicalTerm::Falsum,
        CanonicalTerm::Truth => CanonicalTerm::Truth,
        CanonicalTerm::Not(p) => CanonicalTerm::not(lift_infallible_term(p)),
        CanonicalTerm::And(l, r) => {
            CanonicalTerm::and(lift_infallible_term(l), lift_infallible_term(r))
        }
        CanonicalTerm::Or(l, r) => {
            CanonicalTerm::or(lift_infallible_term(l), lift_infallible_term(r))
        }
        CanonicalTerm::Imp(l, r) => {
            CanonicalTerm::imp(lift_infallible_term(l), lift_infallible_term(r))
        }
        CanonicalTerm::Eq(ty, l, r) => {
            CanonicalTerm::eq_term(ty.clone(), lift_infallible_term(l), lift_infallible_term(r))
        }
        CanonicalTerm::App(l, r) => {
            CanonicalTerm::app(lift_infallible_term(l), lift_infallible_term(r))
        }
        CanonicalTerm::Lam(ty, b) => CanonicalTerm::lam(ty.clone(), lift_infallible_term(b)),
        CanonicalTerm::Forall(ty, b) => CanonicalTerm::forall(ty.clone(), lift_infallible_term(b)),
        CanonicalTerm::Exists(ty, b) => CanonicalTerm::exists(ty.clone(), lift_infallible_term(b)),
    }
}

pub fn match_foundation_guard(
    foundation: &CheckedFoundation,
    target: &FrozenCheckedCore<GlobalId>,
) -> Option<FoundationAxiomTag> {
    FoundationAxiomTag::ALL
        .iter()
        .copied()
        .find(|&tag| lift_infallible_term(foundation.axiom_frozen(tag).term()) == *target.term())
}

pub fn try_prove_structural_monotonicity(
    root: &Ctx,
    param_count: usize,
    var_count: usize,
    context_body: &Term,
) -> Option<Proof> {
    introduce_set_foralls(root, param_count + var_count + 2, |ctx| {
        let a_sub_b = subset_term(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0));
        assume(ctx, &a_sub_b, |ctx1| {
            let sub_p = indexed_hyp(ctx1, 0)?;
            prove_mono_step(ctx1, context_body, sub_p)
        })
    })
    .ok()
}

fn term_mentions_hole(term: &Term, hole_depth: usize) -> bool {
    let mut stack = vec![(term, hole_depth)];
    let mut seen: std::collections::HashSet<(usize, usize)> = std::collections::HashSet::new();
    while let Some((cur, depth)) = stack.pop() {
        let ptr = cur as *const Term as usize;
        if !seen.insert((ptr, depth)) {
            continue;
        }
        match cur {
            CanonicalTerm::Bound(i) => {
                if *i == depth {
                    return true;
                }
            }
            CanonicalTerm::Global(_)
            | CanonicalTerm::Intrinsic(_)
            | CanonicalTerm::LogicalSelect(_)
            | CanonicalTerm::OpaqueInteger(_)
            | CanonicalTerm::Falsum
            | CanonicalTerm::Truth => {}
            CanonicalTerm::Not(p) => stack.push((p, depth)),
            CanonicalTerm::And(l, r)
            | CanonicalTerm::Or(l, r)
            | CanonicalTerm::Imp(l, r)
            | CanonicalTerm::Eq(_, l, r)
            | CanonicalTerm::App(l, r) => {
                stack.push((r, depth));
                stack.push((l, depth));
            }
            CanonicalTerm::Lam(_, b)
            | CanonicalTerm::Forall(_, b)
            | CanonicalTerm::Exists(_, b) => {
                if let Some(next) = depth.checked_add(1) {
                    stack.push((b, next));
                }
            }
        }
    }
    false
}

fn prove_mono_step(ctx: &Ctx, context_body: &Term, sub_p: Proof) -> Build {
    let mut spine: Vec<(CoreIntrinsicTag, &Term)> = Vec::new();
    let mut cur = context_body;
    let mut acc = loop {
        if !term_mentions_hole(cur, 0) {
            let c = instantiate_context_at(cur, &CanonicalTerm::Bound(1), 2);
            break introduce_set_foralls(ctx, 1, |ctx_x| {
                let mem = member(CanonicalTerm::Bound(0), shift(&c));
                assume(ctx_x, &mem, |c| indexed_hyp(c, 0))
            })?;
        }
        if matches!(cur, CanonicalTerm::Bound(0)) {
            break sub_p;
        }
        if let CanonicalTerm::App(f, inner) = cur {
            if let CanonicalTerm::Intrinsic(
                tag @ (CoreIntrinsicTag::PowerSet | CoreIntrinsicTag::FamilyUnion),
            ) = f.as_ref()
            {
                spine.push((*tag, inner.as_ref()));
                cur = inner.as_ref();
                continue;
            }
        }
        return Err("nested carrier context is not structurally monotone in kernel".into());
    };
    for (tag, inner) in spine.into_iter().rev() {
        let inner_a = instantiate_context_at(inner, &CanonicalTerm::Bound(1), 2);
        let inner_b = instantiate_context_at(inner, &CanonicalTerm::Bound(0), 2);
        acc = match tag {
            CoreIntrinsicTag::PowerSet => with_proof(ctx, acc, |ctx1| {
                let ih_from_bottom = ctx1.hypotheses().len();
                introduce_set_foralls(ctx1, 1, |ctx_x| {
                    let x = CanonicalTerm::Bound(0);
                    let pa = CanonicalTerm::app(
                        CanonicalTerm::Intrinsic(CoreIntrinsicTag::PowerSet),
                        shift(&inner_a),
                    );
                    assume(ctx_x, &member(x.clone(), pa), |ctx2| {
                        let x_in_pa = indexed_hyp(ctx2, 0)?;
                        let x_sub_a = characteristic(
                            ctx2,
                            FoundationAxiomTag::PowerSetCharacteristic,
                            &[shift(&inner_a), x.clone()],
                            false,
                            x_in_pa,
                        )?;
                        let x_sub_b = with_proof(ctx2, x_sub_a, |ctx3| {
                            let xsa_from_bottom = ctx3.hypotheses().len();
                            introduce_set_foralls(ctx3, 1, |ctx_y| {
                                let y = CanonicalTerm::Bound(0);
                                assume(ctx_y, &member(y.clone(), shift(&x)), |ctx4| {
                                    let y_in_x = indexed_hyp(ctx4, 0)?;
                                    let y_in_a = mp(
                                        specialize(
                                            ctx4,
                                            indexed_hyp(
                                                ctx4,
                                                ctx4.hypotheses().len() - xsa_from_bottom,
                                            )?,
                                            std::slice::from_ref(&y),
                                        )?,
                                        y_in_x,
                                    )?;
                                    mp(
                                        specialize(
                                            ctx4,
                                            indexed_hyp(
                                                ctx4,
                                                ctx4.hypotheses().len() - ih_from_bottom,
                                            )?,
                                            &[y],
                                        )?,
                                        y_in_a,
                                    )
                                })
                            })
                        })?;
                        characteristic(
                            ctx2,
                            FoundationAxiomTag::PowerSetCharacteristic,
                            &[shift(&inner_b), x],
                            true,
                            x_sub_b,
                        )
                    })
                })
            })?,
            CoreIntrinsicTag::FamilyUnion => with_proof(ctx, acc, |ctx1| {
                let ih_from_bottom = ctx1.hypotheses().len();
                introduce_set_foralls(ctx1, 1, |ctx_x| {
                    let x = CanonicalTerm::Bound(0);
                    let ua = CanonicalTerm::app(
                        CanonicalTerm::Intrinsic(CoreIntrinsicTag::FamilyUnion),
                        shift(&inner_a),
                    );
                    let ub = CanonicalTerm::app(
                        CanonicalTerm::Intrinsic(CoreIntrinsicTag::FamilyUnion),
                        shift(&inner_b),
                    );
                    assume(ctx_x, &member(x.clone(), ua), |ctx2| {
                        let x_in_ua = indexed_hyp(ctx2, 0)?;
                        let ex = characteristic(
                            ctx2,
                            FoundationAxiomTag::FamilyUnionCharacteristic,
                            &[shift(&inner_a), x.clone()],
                            false,
                            x_in_ua,
                        )?;
                        let target = member(x.clone(), ub.clone());
                        exists_e(ctx2, ex, &target, |ctx3| {
                            let conj = indexed_hyp(ctx3, 0)?;
                            let y = CanonicalTerm::Bound(0);
                            let y_in_a = conjunction_left_proof(conj.clone())
                                .map_err(|e| format!("{e:?}"))?;
                            let x_in_y =
                                conjunction_right_proof(conj).map_err(|e| format!("{e:?}"))?;
                            let y_in_b = mp(
                                specialize(
                                    ctx3,
                                    indexed_hyp(ctx3, ctx3.hypotheses().len() - ih_from_bottom)?,
                                    std::slice::from_ref(&y),
                                )?,
                                y_in_a,
                            )?;
                            let pair = conjunction_introduction_proof(y_in_b, x_in_y)
                                .map_err(|e| format!("{e:?}"))?;
                            let ex_b = exists_i(
                                ctx3,
                                &CanonicalTerm::exists(
                                    CoreType::Set,
                                    CanonicalTerm::and(
                                        member(CanonicalTerm::Bound(0), shift_by(2, &inner_b)),
                                        member(shift(&x), CanonicalTerm::Bound(0)),
                                    ),
                                ),
                                &y,
                                pair,
                            )?;
                            characteristic(
                                ctx3,
                                FoundationAxiomTag::FamilyUnionCharacteristic,
                                &[shift_by(2, &inner_b), shift(&x)],
                                true,
                                ex_b,
                            )
                        })
                    })
                })
            })?,
            _ => unreachable!(),
        };
    }
    Ok(acc)
}

// ---------------------------------------------------------------------------
// 3. Kernel proof builders for bounded monotonicity, dom_subset, intro, cases, induct
// ---------------------------------------------------------------------------

pub fn prove_inductive_bounded_mono(
    pctx: &Ctx,
    spec: &CheckedInductiveSpec,
    mono_imports: &[ProofImport<'_>],
) -> Build {
    let dom = spec.domain.term().clone();
    let op = inductive_operator_in_mid(spec, 0);

    // 1. Boundedness: `Op(D) ⊆ D` (i.e. `∀x. x ∈ Op(D) → x ∈ D`)
    let bounded = introduce_set_foralls(pctx, 1, |ctx_x| {
        let x = CanonicalTerm::Bound(0);
        let d1 = shift(&dom);
        let op1 = shift(&op);
        let pred_d = operator_predicate_in_mid(spec, 1, &d1);
        assume(
            ctx_x,
            &member(x.clone(), CanonicalTerm::app(op1, d1.clone())),
            |ctx1| {
                let h = indexed_hyp(ctx1, 0)?;
                let in_sep = convert(ctx1, &member(x.clone(), sep(d1.clone(), pred_d.clone())), h)?;
                let char_p = characteristic(
                    ctx1,
                    FoundationAxiomTag::SeparationCharacteristic,
                    &[d1, pred_d, x],
                    false,
                    in_sep,
                )?;
                conjunction_left_proof(char_p).map_err(|e| format!("{e:?}"))
            },
        )
    })?;

    // 2. Monotonicity: `∀A, B. (A ⊆ B ∧ B ⊆ D) → Op(A) ⊆ Op(B)`
    let mono = introduce_set_foralls(pctx, 2, |ctx_ab| {
        let a = CanonicalTerm::Bound(1);
        let b = CanonicalTerm::Bound(0);
        let d2 = shift_by(2, &dom);
        let op2 = shift_by(2, &op);
        let ant = CanonicalTerm::and(
            subset_term(a.clone(), b.clone()),
            subset_term(b.clone(), d2.clone()),
        );
        assume(ctx_ab, &ant, |ctx1| {
            let ant_p = indexed_hyp(ctx1, 0)?;
            let sub_ab_p = conjunction_left_proof(ant_p).map_err(|e| format!("{e:?}"))?;
            with_proof(ctx1, sub_ab_p, |ctx1b| {
                let sub_ab_from_bottom = ctx1b.hypotheses().len();
                introduce_set_foralls(ctx1b, 1, |ctx_x| {
                    let x = CanonicalTerm::Bound(0);
                    let op_a = CanonicalTerm::app(shift(&op2), shift(&a));
                    let op_b = CanonicalTerm::app(shift(&op2), shift(&b));
                    let pred_a = operator_predicate_in_mid(spec, 3, &shift(&a));
                    let pred_b = operator_predicate_in_mid(spec, 3, &shift(&b));
                    let d3 = shift(&d2);
                    let sep_a = sep(d3.clone(), pred_a.clone());
                    assume(ctx_x, &member(x.clone(), op_a), |ctx2| {
                        let h = indexed_hyp(ctx2, 0)?;
                        let in_sep_a = convert(ctx2, &member(x.clone(), sep_a), h)?;
                        let char_a = characteristic(
                            ctx2,
                            FoundationAxiomTag::SeparationCharacteristic,
                            &[d3.clone(), pred_a.clone(), x.clone()],
                            false,
                            in_sep_a,
                        )?;
                        let x_in_d =
                            conjunction_left_proof(char_a.clone()).map_err(|e| format!("{e:?}"))?;
                        let disj_a =
                            conjunction_right_proof(char_a).map_err(|e| format!("{e:?}"))?;
                        let disj_b_terms: Vec<Term> = spec
                            .clauses
                            .iter()
                            .map(|cl| clause_body_in_mid(3, &shift(&b), &x, cl))
                            .collect();
                        let disj_b_target = disjunctions(disj_b_terms.clone());
                        let disj_a_terms: Vec<Term> = spec
                            .clauses
                            .iter()
                            .map(|cl| clause_body_in_mid(3, &shift(&a), &x, cl))
                            .collect();
                        let disj_a_conv =
                            convert(ctx2, &disjunctions(disj_a_terms.clone()), disj_a)?;
                        let disj_b_proof = elim_left_disjunction(
                            ctx2,
                            &disj_a_terms,
                            disj_a_conv,
                            &disj_b_target,
                            &|cctx, c_idx, branch_p| {
                                let cl = &spec.clauses[c_idx];
                                let n = cl.local_var_count;
                                eliminate_witnesses(cctx, n, branch_p, &disj_b_target, |wctx| {
                                    let conj_p = indexed_hyp(wctx, 0)?;
                                    let m = cl.conditions.len();
                                    let mut parts = split_left_conj(conj_p, m + 1)?;
                                    let eq_p = parts.pop().unwrap();
                                    let mut new_parts = Vec::with_capacity(m + 1);
                                    let sub_ab_w = indexed_hyp(
                                        wctx,
                                        wctx.hypotheses().len() - sub_ab_from_bottom,
                                    )?;
                                    let a_w = CanonicalTerm::Bound(n + 2);
                                    let b_w = CanonicalTerm::Bound(n + 1);
                                    for (ci, cond) in cl.conditions.iter().enumerate() {
                                        let cp = parts[ci].clone();
                                        match cond {
                                            CheckedInductiveCondition::Side(_) => {
                                                new_parts.push(cp);
                                            }
                                            CheckedInductiveCondition::DirectRecursive {
                                                element,
                                            } => {
                                                let elem_w =
                                                    shift_params_past_middle(element.term(), n, 3);
                                                let imp_p =
                                                    specialize(wctx, sub_ab_w.clone(), &[elem_w])?;
                                                new_parts.push(mp(imp_p, cp)?);
                                            }
                                            CheckedInductiveCondition::NestedRecursive {
                                                element,
                                                mono_slot,
                                                ..
                                            } => {
                                                let elem_w =
                                                    shift_params_past_middle(element.term(), n, 3);
                                                let mut args =
                                                    Vec::with_capacity(spec.param_count + n + 2);
                                                args.extend(parameters_at(spec.param_count, wctx));
                                                args.extend(variables(n));
                                                args.push(a_w.clone());
                                                args.push(b_w.clone());
                                                let m_inst = use_import(
                                                    wctx,
                                                    mono_imports[*mono_slot],
                                                    &args,
                                                )?;
                                                let c_sub = mp(m_inst, sub_ab_w.clone())?;
                                                let c_mem_imp = specialize(wctx, c_sub, &[elem_w])?;
                                                new_parts.push(mp(c_mem_imp, cp)?);
                                            }
                                        }
                                    }
                                    new_parts.push(eq_p);
                                    let new_conj = build_left_conj(wctx, new_parts)?;
                                    let witnesses = variables(n);
                                    let ex_target = shift_by(n, &disj_b_terms[c_idx]);
                                    let ex_p = exists_many(wctx, &ex_target, &witnesses, new_conj)?;
                                    let shifted_branches: Vec<Term> =
                                        disj_b_terms.iter().map(|t| shift_by(n, t)).collect();
                                    intro_left_disjunct(wctx, c_idx, &shifted_branches, ex_p)
                                })
                            },
                        )?;
                        let pred_b_x = convert(
                            ctx2,
                            &CanonicalTerm::app(pred_b.clone(), x.clone()),
                            disj_b_proof,
                        )?;
                        let pair = conjunction_introduction_proof(x_in_d, pred_b_x)
                            .map_err(|e| format!("{e:?}"))?;
                        let in_sep_b = characteristic(
                            ctx2,
                            FoundationAxiomTag::SeparationCharacteristic,
                            &[d3, pred_b, x.clone()],
                            true,
                            pair,
                        )?;
                        convert(ctx2, &member(x, op_b), in_sep_b)
                    })
                })
            })
        })
    })?;

    conjunction_introduction_proof(bounded, mono).map_err(|e| format!("{e:?}"))
}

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

fn carrier_eq_lfp_in_ctx(
    ctx: &Ctx,
    param_count: usize,
    carrier_shifted: &Term,
    lfp_shifted: &Term,
    carrier_def: ProofImport<'_>,
) -> Build {
    let params = parameters_at(param_count, ctx);
    let eq = use_import(ctx, carrier_def, &params)?;
    convert(
        ctx,
        &eq_set(carrier_shifted.clone(), lfp_shifted.clone()),
        eq,
    )
}

pub fn prove_inductive_dom_subset(
    pctx: &Ctx,
    carrier_term: &Term,
    spec: &CheckedInductiveSpec,
    carrier_def: ProofImport<'_>,
) -> Build {
    let dom = pctx
        .scoped_term(spec.domain.term())
        .map_err(|e| format!("{e:?}"))?;
    let op = pctx
        .scoped_term(&inductive_operator_in_mid(spec, 0))
        .map_err(|e| format!("{e:?}"))?;
    let lfp_sub = set_lfp_bound_proof(pctx, dom, op).map_err(|e| format!("{e:?}"))?;
    let eq = carrier_eq_lfp_in_ctx(
        pctx,
        spec.param_count,
        carrier_term,
        &inductive_lfp_in_params(spec),
        carrier_def,
    )?;
    let eq_rev = eq_sym(pctx, eq)?;
    rewrite(
        pctx,
        eq_rev,
        &CanonicalTerm::lam(
            CoreType::Set,
            subset_term(CanonicalTerm::Bound(0), shift(spec.domain.term())),
        ),
        lfp_sub,
    )
}

pub fn prove_inductive_fixed(
    pctx: &Ctx,
    carrier_term: &Term,
    spec: &CheckedInductiveSpec,
    carrier_def: ProofImport<'_>,
    mono_p: Proof,
) -> Build {
    let dom = pctx
        .scoped_term(spec.domain.term())
        .map_err(|e| format!("{e:?}"))?;
    let op_term = inductive_operator_in_mid(spec, 0);
    let op = pctx.scoped_term(&op_term).map_err(|e| format!("{e:?}"))?;
    let lfp_fixed = set_lfp_fixed_proof(pctx, dom, op, mono_p).map_err(|e| format!("{e:?}"))?;
    let eq = carrier_eq_lfp_in_ctx(
        pctx,
        spec.param_count,
        carrier_term,
        &inductive_lfp_in_params(spec),
        carrier_def,
    )?;
    let eq_rev = eq_sym(pctx, eq)?;
    rewrite(
        pctx,
        eq_rev,
        &CanonicalTerm::lam(
            CoreType::Set,
            eq_set(
                CanonicalTerm::Bound(0),
                CanonicalTerm::app(shift(&op_term), CanonicalTerm::Bound(0)),
            ),
        ),
        lfp_fixed,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn prove_inductive_intro(
    pctx: &Ctx,
    carrier_term: &Term,
    spec: &CheckedInductiveSpec,
    clause_idx: usize,
    dom_subset_imp: ProofImport<'_>,
    fixed_imp: ProofImport<'_>,
    guard_source: GuardSource<'_>,
    mono_imports: &[ProofImport<'_>],
) -> Build {
    let cl = &spec.clauses[clause_idx];
    let n = cl.local_var_count;
    introduce_set_foralls(pctx, n, |ctx_v| {
        let f_v = shift_by(n, carrier_term);
        let d_v = shift_by(n, spec.domain.term());
        let conds_f: Vec<Term> = cl
            .conditions
            .iter()
            .map(|c| condition_term_at(c, &f_v, 0))
            .collect();
        let build_body = |ctx_b: &Ctx, cond_proofs: Vec<Proof>| -> Build {
            let params_in_b = parameters_at(spec.param_count, ctx_b);
            let f_sub_d = use_import(ctx_b, dom_subset_imp, &params_in_b)?;
            let mut guard_prems = Vec::with_capacity(cl.conditions.len());
            for (ci, cond) in cl.conditions.iter().enumerate() {
                let cp = cond_proofs[ci].clone();
                match cond {
                    CheckedInductiveCondition::Side(_) => guard_prems.push(cp),
                    CheckedInductiveCondition::DirectRecursive { element } => {
                        let imp = specialize(ctx_b, f_sub_d.clone(), &[element.term().clone()])?;
                        guard_prems.push(mp(imp, cp)?);
                    }
                    CheckedInductiveCondition::NestedRecursive {
                        element, mono_slot, ..
                    } => {
                        let mut args = Vec::with_capacity(spec.param_count + n + 2);
                        args.extend(params_in_b.iter().cloned());
                        args.extend(variables(n));
                        args.push(f_v.clone());
                        args.push(d_v.clone());
                        let m_inst = use_import(ctx_b, mono_imports[*mono_slot], &args)?;
                        let c_sub = mp(m_inst, f_sub_d.clone())?;
                        let imp = specialize(ctx_b, c_sub, &[element.term().clone()])?;
                        guard_prems.push(mp(imp, cp)?);
                    }
                }
            }
            let mut guard_args = Vec::with_capacity(spec.param_count + n);
            guard_args.extend(params_in_b.iter().cloned());
            guard_args.extend(variables(n));
            let guard_inst = match guard_source {
                GuardSource::Foundation(tag) => axiom(ctx_b, tag, &guard_args)?,
                GuardSource::Imported(imp) => use_import(ctx_b, imp, &guard_args)?,
            };
            let r_in_d = apply_conditions(ctx_b, guard_inst, guard_prems)?;

            let mut branch_parts = cond_proofs;
            branch_parts.push(reflexive(ctx_b, cl.result.term())?);
            let branch_conj = build_left_conj(ctx_b, branch_parts)?;
            let r_term = cl.result.term().clone();
            let op_pred = operator_predicate_in_mid(spec, n, &f_v);
            let branches_at_r: Vec<Term> = spec
                .clauses
                .iter()
                .map(|c| clause_body_in_mid(n, &f_v, &r_term, c))
                .collect();
            let ex_p = exists_many(
                ctx_b,
                &branches_at_r[clause_idx],
                &variables(n),
                branch_conj,
            )?;
            let disj_p = intro_left_disjunct(ctx_b, clause_idx, &branches_at_r, ex_p)?;
            let pred_at_r = convert(
                ctx_b,
                &CanonicalTerm::app(op_pred.clone(), r_term.clone()),
                disj_p,
            )?;

            let pair =
                conjunction_introduction_proof(r_in_d, pred_at_r).map_err(|e| format!("{e:?}"))?;
            let in_sep = characteristic(
                ctx_b,
                FoundationAxiomTag::SeparationCharacteristic,
                &[d_v.clone(), op_pred, r_term.clone()],
                true,
                pair,
            )?;
            let op_v = inductive_operator_in_mid(spec, n);
            let in_op_f = convert(
                ctx_b,
                &member(r_term.clone(), CanonicalTerm::app(op_v, f_v.clone())),
                in_sep,
            )?;
            let fixed_eq = use_import(ctx_b, fixed_imp, &params_in_b)?;
            let fixed_rev = eq_sym(ctx_b, fixed_eq)?;
            rewrite_set(ctx_b, &r_term, fixed_rev, in_op_f)
        };

        if conds_f.is_empty() {
            build_body(ctx_v, Vec::new())
        } else {
            let prem_conj = conjunctions(conds_f.clone());
            assume(ctx_v, &prem_conj, |ctx_b| {
                let h = indexed_hyp(ctx_b, 0)?;
                let parts = split_left_conj(h, conds_f.len())?;
                build_body(ctx_b, parts)
            })
        }
    })
}

pub fn prove_inductive_cases(
    pctx: &Ctx,
    carrier_term: &Term,
    spec: &CheckedInductiveSpec,
    fixed_imp: ProofImport<'_>,
) -> Build {
    introduce_set_foralls(pctx, 1, |ctx_x| {
        let x = CanonicalTerm::Bound(0);
        let f_x = shift(carrier_term);
        let d_x = shift(spec.domain.term());
        assume(ctx_x, &member(x.clone(), f_x.clone()), |ctx1| {
            let x_in_f = indexed_hyp(ctx1, 0)?;
            let params_x = parameters_at(spec.param_count, ctx1);
            let fixed_eq = use_import(ctx1, fixed_imp, &params_x)?;
            let in_op = rewrite_set(ctx1, &x, fixed_eq, x_in_f)?;
            let op_pred = operator_predicate_in_mid(spec, 1, &f_x);
            let in_sep = convert(
                ctx1,
                &member(x.clone(), sep(d_x.clone(), op_pred.clone())),
                in_op,
            )?;
            let char_p = characteristic(
                ctx1,
                FoundationAxiomTag::SeparationCharacteristic,
                &[d_x, op_pred, x.clone()],
                false,
                in_sep,
            )?;
            let pred_p = conjunction_right_proof(char_p).map_err(|e| format!("{e:?}"))?;
            let branches: Vec<Term> = spec
                .clauses
                .iter()
                .map(|cl| clause_body_in_mid(1, &f_x, &x, cl))
                .collect();
            convert(ctx1, &disjunctions(branches), pred_p)
        })
    })
}

fn clause_closure_term(mid: usize, x_in_mid: &Term, cl: &CheckedInductiveClause) -> Term {
    let n = cl.local_var_count;
    let x_n = shift_by(n, x_in_mid);
    let conds: Vec<Term> = cl
        .conditions
        .iter()
        .map(|c| condition_term_with_middle(c, n, mid, &x_n))
        .collect();
    let res = shift_params_past_middle(cl.result.term(), n, mid);
    let concl = member(res, x_n);
    foralls(n, implications(conds, concl))
}

pub fn prove_inductive_induct(
    pctx: &Ctx,
    carrier_term: &Term,
    spec: &CheckedInductiveSpec,
    carrier_def: ProofImport<'_>,
    mono_p: Proof,
    mono_imports: &[ProofImport<'_>],
) -> Build {
    with_proof(pctx, mono_p, |ctx0| {
        let mono_from_bottom = ctx0.hypotheses().len();
        introduce_set_foralls(ctx0, 1, |ctx_x| {
            let x_set = CanonicalTerm::Bound(0);
            let closures: Vec<Term> = spec
                .clauses
                .iter()
                .map(|cl| clause_closure_term(1, &x_set, cl))
                .collect();
            let closure_conj = conjunctions(closures);
            assume(ctx_x, &closure_conj, |ctx1| {
                let closures_from_bottom = ctx1.hypotheses().len();
                introduce_set_foralls(ctx1, 1, |ctx_e| {
                    let e = CanonicalTerm::Bound(0);
                    let f_e = shift_by(2, carrier_term);
                    let x_e = CanonicalTerm::Bound(1);
                    let d_e = shift_by(2, spec.domain.term());
                    let op_e = inductive_operator_in_mid(spec, 2);
                    let lfp_e = CanonicalTerm::app(
                        CanonicalTerm::app(
                            CanonicalTerm::Intrinsic(CoreIntrinsicTag::ISetLfp),
                            d_e.clone(),
                        ),
                        op_e.clone(),
                    );
                    assume(ctx_e, &member(e.clone(), f_e.clone()), |ctx2| {
                        let e_in_f = indexed_hyp(ctx2, 0)?;
                        let eq_lfp = carrier_eq_lfp_in_ctx(
                            ctx2,
                            spec.param_count,
                            &f_e,
                            &lfp_e,
                            carrier_def,
                        )?;
                        let e_in_lfp = rewrite_set(ctx2, &e, eq_lfp, e_in_f)?;

                        let pred_term = CanonicalTerm::lam(
                            CoreType::Set,
                            member(CanonicalTerm::Bound(0), shift(&x_e)),
                        );
                        let mono_in_ctx2 =
                            indexed_hyp(ctx2, ctx2.hypotheses().len() - mono_from_bottom)?;

                        // `∀z. z ∈ Op(Sep(Lfp, P)) → P(z)`
                        let sep_lfp_p = sep(lfp_e.clone(), pred_term.clone());
                        let sep_sub_x = introduce_set_foralls(ctx2, 1, |ctx_y| {
                            let y = CanonicalTerm::Bound(0);
                            let slp_y = shift(&sep_lfp_p);
                            assume(ctx_y, &member(y.clone(), slp_y), |ctx_y1| {
                                let y_in_sep = indexed_hyp(ctx_y1, 0)?;
                                let ch = characteristic(
                                    ctx_y1,
                                    FoundationAxiomTag::SeparationCharacteristic,
                                    &[shift(&lfp_e), shift(&pred_term), y.clone()],
                                    false,
                                    y_in_sep,
                                )?;
                                let p_y =
                                    conjunction_right_proof(ch).map_err(|e| format!("{e:?}"))?;
                                convert(ctx_y1, &member(y, shift(&x_e)), p_y)
                            })
                        })?;
                        let ind_closure = with_proof(ctx2, sep_sub_x, |ctx4| {
                            let ssx_from_bottom = ctx4.hypotheses().len();
                            introduce_set_foralls(ctx4, 1, |ctx_z| {
                                let z = CanonicalTerm::Bound(0);
                                let s_z = shift(&sep_lfp_p);
                                let d_z = shift(&d_e);
                                let op_z = inductive_operator_in_mid(spec, 3);
                                let op_pred = operator_predicate_in_mid(spec, 3, &s_z);
                                assume(
                                    ctx_z,
                                    &member(z.clone(), CanonicalTerm::app(op_z, s_z.clone())),
                                    |ctx5| {
                                        let z_in_op = indexed_hyp(ctx5, 0)?;
                                        let z_in_sep = convert(
                                            ctx5,
                                            &member(z.clone(), sep(d_z.clone(), op_pred.clone())),
                                            z_in_op,
                                        )?;
                                        let char_p = characteristic(
                                            ctx5,
                                            FoundationAxiomTag::SeparationCharacteristic,
                                            &[d_z, op_pred, z.clone()],
                                            false,
                                            z_in_sep,
                                        )?;
                                        let disj_raw = conjunction_right_proof(char_p)
                                            .map_err(|e| format!("{e:?}"))?;
                                        let branches: Vec<Term> = spec
                                            .clauses
                                            .iter()
                                            .map(|cl| clause_body_in_mid(3, &s_z, &z, cl))
                                            .collect();
                                        let disj_p = convert(
                                            ctx5,
                                            &disjunctions(branches.clone()),
                                            disj_raw,
                                        )?;
                                        let target_pz =
                                            CanonicalTerm::app(shift(&pred_term), z.clone());
                                        elim_left_disjunction(
                                            ctx5,
                                            &branches,
                                            disj_p,
                                            &target_pz,
                                            &|cctx, c_idx, branch_p| {
                                                let cl = &spec.clauses[c_idx];
                                                let n = cl.local_var_count;
                                                eliminate_witnesses(
                                                    cctx,
                                                    n,
                                                    branch_p,
                                                    &target_pz,
                                                    |wctx| {
                                                        // Stack in `wctx`: `[params, X, e, z, v_1..v_n]`
                                                        // `X` is `Bound(n + 2)`, `e` is `Bound(n + 1)`, `z` is `Bound(n)`.
                                                        let conj_p = indexed_hyp(wctx, 0)?;
                                                        let m = cl.conditions.len();
                                                        let mut parts =
                                                            split_left_conj(conj_p, m + 1)?;
                                                        let z_eq_r = parts.pop().unwrap();
                                                        let ssx_w = indexed_hyp(
                                                            wctx,
                                                            wctx.hypotheses().len()
                                                                - ssx_from_bottom,
                                                        )?;
                                                        let s_w = shift_by(n, &s_z);
                                                        let x_w = CanonicalTerm::Bound(n + 2);
                                                        let mut x_conds = Vec::with_capacity(m);
                                                        for (ci, cond) in
                                                            cl.conditions.iter().enumerate()
                                                        {
                                                            let cp = parts[ci].clone();
                                                            match cond {
                                                                CheckedInductiveCondition::Side(
                                                                    _,
                                                                ) => x_conds.push(cp),
                                                                CheckedInductiveCondition::DirectRecursive {
                                                                    element,
                                                                } => {
                                                                    let elem_w =
                                                                        shift_params_past_middle(
                                                                            element.term(),
                                                                            n,
                                                                            3,
                                                                        );
                                                                    let imp = specialize(
                                                                        wctx,
                                                                        ssx_w.clone(),
                                                                        &[elem_w],
                                                                    )?;
                                                                    x_conds.push(mp(imp, cp)?);
                                                                }
                                                                CheckedInductiveCondition::NestedRecursive {
                                                                    element,
                                                                    mono_slot,
                                                                    ..
                                                                } => {
                                                                    let elem_w =
                                                                        shift_params_past_middle(
                                                                            element.term(),
                                                                            n,
                                                                            3,
                                                                        );
                                                                    let mut args =
                                                                        Vec::with_capacity(
                                                                            spec.param_count
                                                                                + n
                                                                                + 2,
                                                                        );
                                                                    args.extend(parameters_at(
                                                                        spec.param_count,
                                                                        wctx,
                                                                    ));
                                                                    args.extend(variables(n));
                                                                    args.push(s_w.clone());
                                                                    args.push(x_w.clone());
                                                                    let m_inst = use_import(
                                                                        wctx,
                                                                        mono_imports[*mono_slot],
                                                                        &args,
                                                                    )?;
                                                                    let c_sub =
                                                                        mp(m_inst, ssx_w.clone())?;
                                                                    let imp = specialize(
                                                                        wctx,
                                                                        c_sub,
                                                                        &[elem_w],
                                                                    )?;
                                                                    x_conds.push(mp(imp, cp)?);
                                                                }
                                                            }
                                                        }
                                                        let all_cl_p = indexed_hyp(
                                                            wctx,
                                                            wctx.hypotheses().len()
                                                                - closures_from_bottom,
                                                        )?;
                                                        let all_cls = split_left_conj(
                                                            all_cl_p,
                                                            spec.clauses.len(),
                                                        )?;
                                                        let cl_law = specialize(
                                                            wctx,
                                                            all_cls[c_idx].clone(),
                                                            &variables(n),
                                                        )?;
                                                        let r_in_x = apply_conditions(
                                                            wctx, cl_law, x_conds,
                                                        )?;
                                                        let r_eq_z = eq_sym(wctx, z_eq_r)?;
                                                        let z_in_x = rewrite_elem(
                                                            wctx, &x_w, r_eq_z, r_in_x,
                                                        )?;
                                                        convert(
                                                            wctx,
                                                            &shift_by(n, &target_pz),
                                                            z_in_x,
                                                        )
                                                    },
                                                )
                                            },
                                        )
                                    },
                                )
                            })
                        })?;

                        let dom_sc = ctx2.scoped_term(&d_e).map_err(|e| format!("{e:?}"))?;
                        let op_sc = ctx2.scoped_term(&op_e).map_err(|e| format!("{e:?}"))?;
                        let pred_sc = ctx2.scoped_term(&pred_term).map_err(|e| format!("{e:?}"))?;
                        let e_sc = ctx2.scoped_term(&e).map_err(|e| format!("{e:?}"))?;
                        let p_e = set_lfp_induct_proof(
                            ctx2,
                            dom_sc,
                            op_sc,
                            pred_sc,
                            e_sc,
                            mono_in_ctx2,
                            e_in_lfp,
                            ind_closure,
                        )
                        .map_err(|e| format!("{e:?}"))?;
                        convert(ctx2, &member(e, x_e), p_e)
                    })
                })
            })
        })
    })
}
