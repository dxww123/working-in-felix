//! Set encodings and kernel-replayed proofs for algebraic datatypes and
//! structural induction (`Felix.Checking.Datatype.Construction`).
//!
//! Constructors are encoded via Kuratowski pairs `k(tag, tuple(args))` where
//! `tag` is a fixed-width binary tuple of `Empty` / `{Empty}`. The carrier is
//! the bounded least fixed point `SetLfp(UnivOf(seed), operator)`.
//!
//! Every emitted law (`intro`, `inj`, `disjoint`, `cases`, `induct`,
//! `pred_induct`) is proved in `felix_kernel` and independently replayed via
//! `felix_kernel::replay_closed_derivation`.

use felix_core::{
    instantiate_canonical, CanonicalTerm, CoreIntrinsicTag, CoreType, FoundationAxiomTag,
    FrozenCheckedCore, ScopedCheckedCore,
};
use felix_kernel::{
    conjunction_introduction_proof, conjunction_left_proof, conjunction_right_proof,
    set_lfp_bound_proof, set_lfp_fixed_proof, set_lfp_induct_proof,
};

use crate::identity::GlobalId;
use crate::kernel_helpers::{
    self as kh, apply_conditions, apply_premises, assume, assume_premises, axiom, build_left_conj,
    by_cases, cases, characteristic, conjunctions, convert, disj_left, disj_right, disjunctions,
    elim_left_disjunction, eliminate_witnesses, empty, empty_subset, eq_cong_app, eq_set, eq_sym,
    eq_trans, exists_e, exists_i, exists_many, falsum_elim, foralls, hyp, implications,
    indexed_hyp, intro_left_disjunct, introduce_foralls, introduce_set_foralls, known, member, mp,
    neg_elim, neg_intro, pair_left, pair_right, pair_set, power_set, reflexive, repl, rewrite,
    rewrite_elem, rewrite_set, sep, set_ext, shift, shift_by, singleton, singleton_member,
    specialize, subset_term, union_i, univ_of, use_family, use_import, variables, weaken_from,
    with_proof, Build, Ctx, Proof, ProofImport, Term,
};
use crate::set_construction::canonical_set_insert;

/// One premise of a datatype constructor clause.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DatatypePremise {
    Recursive,
    /// Fixed domain term checked in the family-parameter context `p_1..p_k`.
    FixedDomain(ScopedCheckedCore<GlobalId>),
}

/// Checked clause description matching `Datatype.Construction.Clause`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DatatypeClause {
    pub case_name: String,
    pub ctor_name: String,
    pub constructor: GlobalId,
    /// Premise indices feeding the constructor's argument positions.
    pub argument_slots: Vec<usize>,
    pub premises: Vec<DatatypePremise>,
}

/// Shared Kuratowski + universe helper resources proved once per `ModuleDriver`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DatatypeBasisResources {
    pub kuratowski_id: GlobalId,
    pub kuratowski_def: FrozenCheckedCore<GlobalId>,
    pub kuratowski_inj: FrozenCheckedCore<GlobalId>,
    pub bit_ineq: FrozenCheckedCore<GlobalId>,
    pub univ_empty: FrozenCheckedCore<GlobalId>,
    pub univ_pair: FrozenCheckedCore<GlobalId>,
    pub univ_kuratowski: FrozenCheckedCore<GlobalId>,
}

/// Retained descriptor of a checked datatype for structural induction and structural recursion.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DatatypeDescriptor {
    pub marker: String,
    pub carrier_id: GlobalId,
    pub param_count: usize,
    pub clauses: Vec<DatatypeClause>,
    pub intro_law_names: Vec<String>,
    pub inj_law_names: Vec<Option<String>>,
    /// For each clause `i`, list of `(other_clause_idx, disjoint_law_name)` where `i < other`.
    pub disjoint_law_names: Vec<Vec<(usize, String)>>,
    pub cases_law_name: String,
    pub induct_law_name: String,
    pub pred_induct_law_name: String,
}

#[derive(Clone, Copy, Debug)]
pub struct UniverseImports<'a> {
    pub univ_empty: ProofImport<'a>,
    pub univ_pair: ProofImport<'a>,
    pub univ_kuratowski: ProofImport<'a>,
}

/// Normalize a datatype case heading (`Felix.Syntax.Abstract.datatypeCaseKey`).
pub fn datatype_case_key(spelling: &str) -> Option<String> {
    let trimmed = spelling.trim();
    let first = trimmed.chars().next()?;
    let is_letter = |c: char| c.is_ascii_alphabetic();
    let is_ws = |c: char| matches!(c, ' ' | '\t' | '\n' | '\r' | '\x0c' | '\x0b');
    if !is_letter(first) {
        return None;
    }
    if !spelling
        .chars()
        .all(|c| is_letter(c) || c.is_ascii_digit() || c == '_' || is_ws(c))
    {
        return None;
    }
    let words: Vec<String> = trimmed
        .split_whitespace()
        .map(|w| w.to_ascii_lowercase())
        .collect();
    if words.is_empty() {
        None
    } else {
        Some(words.join("_"))
    }
}

/// Validate the deliberately supported first-order/set source language for a
/// non-recursive datatype premise domain (`Datatype.hs:546-755`).
/// Iterative over an explicit heap stack so deeply nested domains cannot overflow small stacks.
pub fn validate_datatype_domain_syntax(expr: &felix_syntax::Expr) -> Result<(), String> {
    use felix_syntax::{
        AdjR, Bound, Chain, Expr, Formula, NounPhrase, Relation, Stmt, Term as SynTerm, VerbPhrase,
    };
    enum Item<'a> {
        Expr(&'a Expr),
        Stmt(&'a Stmt),
        Formula(&'a Formula),
        Chain(&'a Chain),
        Relation(&'a Relation),
        Bound(&'a Bound),
        Term(&'a SynTerm),
        Np(&'a NounPhrase),
        Vp(&'a VerbPhrase),
    }
    let reject = || Err("this syntax is not supported in datatype premise domains".to_string());
    let mut stack = vec![Item::Expr(expr)];
    while let Some(item) = stack.pop() {
        match item {
            Item::Expr(e) => match e {
                Expr::TypedConstant(..)
                | Expr::HigherApply(..)
                | Expr::Lambda(..)
                | Expr::Select(..)
                | Expr::StructAggregate(..)
                | Expr::StructReduct(..)
                | Expr::StructReconstruction(..)
                | Expr::ReplacePred(..) => return reject(),
                Expr::Op(_, _, args) | Expr::FiniteSet(_, args) => {
                    for a in args {
                        stack.push(Item::Expr(a));
                    }
                }
                Expr::StructOp(_, _, arg) => {
                    if let Some(a) = arg {
                        stack.push(Item::Expr(a));
                    }
                }
                Expr::Sep(_, _, bound, pred) => {
                    stack.push(Item::Expr(bound));
                    stack.push(Item::Stmt(pred));
                }
                Expr::Replace(_, val, bounds, cond) => {
                    stack.push(Item::Expr(val));
                    for (_, b) in bounds {
                        stack.push(Item::Expr(b));
                    }
                    if let Some(c) = cond {
                        stack.push(Item::Stmt(c));
                    }
                }
                Expr::Var(_) | Expr::NaturalNumeral(..) | Expr::OpaqueInteger(..) => {}
            },
            Item::Stmt(s) => match s {
                Stmt::Formula(f) => stack.push(Item::Formula(f)),
                Stmt::VerbPhrase { args, verb } => {
                    for t in args {
                        stack.push(Item::Term(t));
                    }
                    stack.push(Item::Vp(verb));
                }
                Stmt::Noun { args, noun, .. } => {
                    for t in args {
                        stack.push(Item::Term(t));
                    }
                    stack.push(Item::Np(noun));
                }
                Stmt::Struct(subject, phrase) => {
                    stack.push(Item::Term(subject));
                    for m in &phrase.left_modifiers {
                        for a in &m.args {
                            stack.push(Item::Term(a));
                        }
                    }
                    for a in &phrase.core.arguments {
                        stack.push(Item::Term(a));
                    }
                    for r in &phrase.right_modifiers {
                        match r {
                            AdjR::Adj { args, .. } => {
                                for a in args {
                                    stack.push(Item::Term(a));
                                }
                            }
                            AdjR::AttrThat(vp) => stack.push(Item::Vp(vp)),
                        }
                    }
                    if let Some(c) = &phrase.residual {
                        stack.push(Item::Stmt(c));
                    }
                }
                Stmt::ExactStruct(..) => return reject(),
                Stmt::Neg(_, inner) => stack.push(Item::Stmt(inner)),
                Stmt::Exists(_, np) => stack.push(Item::Np(np)),
                Stmt::Connected { left, right, .. } => {
                    stack.push(Item::Stmt(left));
                    stack.push(Item::Stmt(right));
                }
                Stmt::QuantPhrase { phrase, body, .. } => {
                    stack.push(Item::Np(&phrase.noun_phrase));
                    stack.push(Item::Stmt(body));
                }
                Stmt::SymbolicQuantified {
                    bound,
                    such_that,
                    body,
                    ..
                } => {
                    stack.push(Item::Bound(bound));
                    if let Some(c) = such_that {
                        stack.push(Item::Stmt(c));
                    }
                    stack.push(Item::Stmt(body));
                }
            },
            Item::Formula(f) => match f {
                Formula::Chain(c) => stack.push(Item::Chain(c)),
                Formula::SetMap(_, _, fun, dom, cod) => {
                    stack.push(Item::Expr(fun));
                    stack.push(Item::Expr(dom));
                    stack.push(Item::Expr(cod));
                }
                Formula::Expression(_) | Formula::TypedQuantified(..) => return reject(),
                Formula::Predicate(_, _, _, args) => {
                    for a in args {
                        stack.push(Item::Expr(a));
                    }
                }
                Formula::Connected(_, _, l, r) => {
                    stack.push(Item::Formula(l));
                    stack.push(Item::Formula(r));
                }
                Formula::Neg(_, inner) => stack.push(Item::Formula(inner)),
                Formula::Quantified(_, _, _, bound, body) => {
                    stack.push(Item::Bound(bound));
                    stack.push(Item::Formula(body));
                }
                Formula::Constant(..) => {}
            },
            Item::Chain(c) => match c {
                Chain::Base {
                    lhs, relation, rhs, ..
                } => {
                    for e in lhs {
                        stack.push(Item::Expr(e));
                    }
                    stack.push(Item::Relation(relation));
                    for e in rhs {
                        stack.push(Item::Expr(e));
                    }
                }
                Chain::Cons {
                    lhs,
                    relation,
                    rest,
                    ..
                } => {
                    for e in lhs {
                        stack.push(Item::Expr(e));
                    }
                    stack.push(Item::Relation(relation));
                    stack.push(Item::Chain(rest));
                }
            },
            Item::Relation(r) => match r {
                Relation::Symbol(_, _, params) => {
                    for p in params {
                        stack.push(Item::Expr(p));
                    }
                }
                Relation::Expr(_, e) => stack.push(Item::Expr(e)),
            },
            Item::Bound(b) => match b {
                Bound::Unbounded => {}
                Bound::Bounded {
                    relation, target, ..
                } => {
                    stack.push(Item::Relation(relation));
                    stack.push(Item::Expr(target));
                }
            },
            Item::Term(t) => match t {
                SynTerm::Expr(e) => stack.push(Item::Expr(e)),
                SynTerm::Fun(fun) => {
                    for a in &fun.args {
                        stack.push(Item::Term(a));
                    }
                }
                SynTerm::Iota(..) => return reject(),
                SynTerm::Quantified(_, _, np) => stack.push(Item::Np(np)),
            },
            Item::Np(np) => {
                for l in &np.left_adjs {
                    for a in &l.args {
                        stack.push(Item::Term(a));
                    }
                }
                for a in &np.noun.args {
                    stack.push(Item::Term(a));
                }
                stack.push(Item::Bound(&np.bound));
                for r in &np.right_adjs {
                    match r {
                        AdjR::Adj { args, .. } => {
                            for a in args {
                                stack.push(Item::Term(a));
                            }
                        }
                        AdjR::AttrThat(vp) => stack.push(Item::Vp(vp)),
                    }
                }
                if let Some(c) = &np.such_that {
                    stack.push(Item::Stmt(c));
                }
            }
            Item::Vp(vp) => match vp {
                VerbPhrase::Verb(v) | VerbPhrase::VerbNot(v) => {
                    for a in &v.args {
                        stack.push(Item::Term(a));
                    }
                }
                VerbPhrase::Adj(adjs) | VerbPhrase::AdjNot(adjs) => {
                    for adj in adjs {
                        for a in &adj.args {
                            stack.push(Item::Term(a));
                        }
                    }
                }
            },
        }
    }
    Ok(())
}

pub fn kuratowski(a: Term, b: Term) -> Term {
    pair_set(singleton(a.clone()), pair_set(a, b))
}

pub fn kuratowski_body() -> Term {
    CanonicalTerm::lam(
        CoreType::Set,
        CanonicalTerm::lam(
            CoreType::Set,
            kuratowski(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
        ),
    )
}

pub fn tuple(k: GlobalId, elems: &[Term]) -> Term {
    elems.iter().rev().fold(empty(), |acc, a| {
        CanonicalTerm::app(CanonicalTerm::app(CanonicalTerm::Global(k), a.clone()), acc)
    })
}

pub fn tag_digits(count: usize, index: usize) -> Vec<Term> {
    let bit_len = {
        let mut n = count.saturating_sub(1);
        let mut bits = 0usize;
        while n > 0 {
            bits += 1;
            n >>= 1;
        }
        bits.max(1)
    };
    let mut digits = Vec::with_capacity(bit_len);
    let mut i = index;
    for _ in 0..bit_len {
        digits.push(if (i & 1) == 1 {
            singleton(empty())
        } else {
            empty()
        });
        i >>= 1;
    }
    digits.reverse();
    digits
}

pub fn constructor_body(k: GlobalId, count: usize, index: usize, arity: usize) -> Term {
    let tag = tuple(k, &tag_digits(count, index));
    let payload = tuple(k, &variables(arity));
    let mut body = CanonicalTerm::app(CanonicalTerm::app(CanonicalTerm::Global(k), tag), payload);
    for _ in 0..arity {
        body = CanonicalTerm::lam(CoreType::Set, body);
    }
    body
}

pub fn argument_terms(clause: &DatatypeClause, terms: &[Term]) -> Build<Vec<Term>> {
    clause
        .argument_slots
        .iter()
        .map(|&slot| {
            terms
                .get(slot)
                .cloned()
                .ok_or_else(|| format!("datatype argument slot {slot} out of range"))
        })
        .collect()
}

pub fn constructor_term(clause: &DatatypeClause, terms: &[Term]) -> Build<Term> {
    let args = argument_terms(clause, terms)?;
    let mut acc = CanonicalTerm::Global(clause.constructor);
    for a in args {
        acc = CanonicalTerm::app(acc, a);
    }
    Ok(acc)
}

pub fn domain_at(width: usize, domain: &ScopedCheckedCore<GlobalId>) -> Term {
    let dom_w = domain.context().len();
    assert!(
        width >= dom_w,
        "datatype domain escaped its parameter context"
    );
    shift_by(width - dom_w, domain.term())
}

pub fn premise_terms(
    width: usize,
    recursive: &Term,
    clause: &DatatypeClause,
    terms: &[Term],
) -> Vec<Term> {
    clause
        .premises
        .iter()
        .zip(terms.iter())
        .map(|(prem, var)| {
            let dom = match prem {
                DatatypePremise::Recursive => recursive.clone(),
                DatatypePremise::FixedDomain(d) => domain_at(width, d),
            };
            member(var.clone(), dom)
        })
        .collect()
}

pub fn clause_formula(
    width: usize,
    recursive: &Term,
    element: &Term,
    clause: &DatatypeClause,
) -> Build<Term> {
    let count = clause.premises.len();
    let terms = variables(count);
    let result = constructor_term(clause, &terms)?;
    let mut parts = premise_terms(width + count, &shift_by(count, recursive), clause, &terms);
    parts.push(eq_set(shift_by(count, element), result));
    let mut body = conjunctions(parts);
    for _ in 0..count {
        body = CanonicalTerm::exists(CoreType::Set, body);
    }
    Ok(body)
}

pub fn operator_predicate(
    width: usize,
    clauses: &[DatatypeClause],
    recursive: &Term,
) -> Build<Term> {
    let mut alts = Vec::with_capacity(clauses.len());
    let rec_s = shift(recursive);
    for cl in clauses {
        alts.push(clause_formula(
            width + 1,
            &rec_s,
            &CanonicalTerm::Bound(0),
            cl,
        )?);
    }
    Ok(CanonicalTerm::lam(CoreType::Set, disjunctions(alts)))
}

pub fn fixed_domains(width: usize, clauses: &[DatatypeClause]) -> Vec<Term> {
    let mut out = Vec::new();
    for cl in clauses {
        for p in &cl.premises {
            if let DatatypePremise::FixedDomain(d) = p {
                out.push(domain_at(width, d));
            }
        }
    }
    out
}

pub fn seed_term(width: usize, clauses: &[DatatypeClause]) -> Term {
    let mut elems = vec![empty()];
    elems.extend(fixed_domains(width, clauses));
    elems
        .into_iter()
        .fold(empty(), |acc, e| canonical_set_insert(e, acc))
}

pub fn carrier_terms(width: usize, clauses: &[DatatypeClause]) -> Build<(Term, Term, Term)> {
    let pred = operator_predicate(width + 1, clauses, &CanonicalTerm::Bound(0))?;
    let bound = univ_of(seed_term(width, clauses));
    let operator = CanonicalTerm::lam(CoreType::Set, sep(shift(&bound), pred));
    let carrier = CanonicalTerm::app(
        CanonicalTerm::app(
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::ISetLfp),
            bound.clone(),
        ),
        operator.clone(),
    );
    Ok((bound, operator, carrier))
}

pub fn introduction_target(width: usize, carrier: &Term, clause: &DatatypeClause) -> Build<Term> {
    let count = clause.premises.len();
    let terms = variables(count);
    let rec = shift_by(count, carrier);
    let result = constructor_term(clause, &terms)?;
    let prems = premise_terms(width + count, &rec, clause, &terms);
    Ok(foralls(count, implications(prems, member(result, rec))))
}

fn apply_property(prop: &Term, arg: &Term) -> Term {
    if let CanonicalTerm::Lam(CoreType::Set, body) = prop {
        instantiate_canonical(arg, body)
    } else {
        CanonicalTerm::app(prop.clone(), arg.clone())
    }
}

pub fn predicate_case_target(
    width: usize,
    predicate: &Term,
    carrier: &Term,
    clause: &DatatypeClause,
) -> Build<Term> {
    let count = clause.premises.len();
    let terms = variables(count);
    let prop = shift_by(count, predicate);
    let guards = premise_terms(width + count, &shift_by(count, carrier), clause, &terms);
    let mut hyps = Vec::new();
    for (p, v) in clause.premises.iter().zip(terms.iter()) {
        if matches!(p, DatatypePremise::Recursive) {
            hyps.push(apply_property(&prop, v));
        }
    }
    let result = constructor_term(clause, &terms)?;
    let mut all_prems = guards;
    all_prems.extend(hyps);
    Ok(foralls(
        count,
        implications(all_prems, apply_property(&prop, &result)),
    ))
}

/// Source-facing bounded case target where each domain guard sits beside its binder:
/// `∀a_1. a_1 ∈ D_1 → ∀a_2. a_2 ∈ D_2 → ... → (IHs → P(ctor(args)))`.
pub fn predicate_case_bounded_target(
    width: usize,
    predicate: &Term,
    carrier: &Term,
    clause: &DatatypeClause,
) -> Build<Term> {
    let count = clause.premises.len();
    if count == 0 {
        return predicate_case_target(width, predicate, carrier, clause);
    }
    let terms = variables(count);
    let prop = shift_by(count, predicate);
    let guards = premise_terms(width + count, &shift_by(count, carrier), clause, &terms);
    let result = constructor_term(clause, &terms)?;
    let ihs: Vec<Term> = clause
        .premises
        .iter()
        .zip(terms.iter())
        .filter(|(p, _)| matches!(p, DatatypePremise::Recursive))
        .map(|(_, v)| apply_property(&prop, v))
        .collect();
    let mut body = implications(ihs, apply_property(&prop, &result));
    for (idx, mut domain_guard) in guards.into_iter().enumerate().rev() {
        for _ in 0..(count - idx - 1) {
            domain_guard = instantiate_canonical(&empty(), &domain_guard);
        }
        body = CanonicalTerm::forall(CoreType::Set, CanonicalTerm::imp(domain_guard, body));
    }
    Ok(body)
}

/// Derive flat `predicate_case_target` from the bounded form sitting at local hypothesis `hyp_idx`.
pub fn prove_predicate_case_from_bounded(
    root: &Ctx,
    predicate: &Term,
    carrier: &Term,
    clause: &DatatypeClause,
    hyp_idx: usize,
) -> Build {
    let count = clause.premises.len();
    let target = predicate_case_target(kh::context_width(root), predicate, carrier, clause)?;
    introduce_set_foralls(root, count, |ctx| {
        if count == 0 {
            return indexed_hyp(ctx, hyp_idx);
        }
        let mut opened = &target;
        for _ in 0..count {
            match opened {
                CanonicalTerm::Forall(CoreType::Set, b) => opened = b,
                _ => return Err("predicate_case_from_bounded: missing quantifier".into()),
            }
        }
        let CanonicalTerm::Imp(antecedent, _) = opened else {
            return Err("predicate_case_from_bounded: missing domain guards".into());
        };
        assume(ctx, antecedent, |c| {
            let mut cur = indexed_hyp(c, hyp_idx + 1)?;
            for v in variables(count) {
                cur = specialize(c, cur, &[v])?;
                if let CanonicalTerm::Imp(prem, _) = cur.statement().term() {
                    let prem = (**prem).clone();
                    let prem_p = known(c, &prem)?;
                    cur = mp(cur, prem_p)?;
                }
            }
            if clause
                .premises
                .iter()
                .any(|p| matches!(p, DatatypePremise::Recursive))
            {
                if let CanonicalTerm::Imp(ih_prem, _) = cur.statement().term() {
                    let ih_prem = (**ih_prem).clone();
                    let ih_p = known(c, &ih_prem)?;
                    cur = mp(cur, ih_p)?;
                }
            }
            Ok(cur)
        })
    })
}

// ---------------------------------------------------------------------------
// Shared Kuratowski & Universe Basis Proofs
// ---------------------------------------------------------------------------

fn first_coordinate(ctx: &Ctx, a: &Term, b: &Term, c: &Term, d: &Term, equality: Proof) -> Build {
    let mem = pair_left(ctx, &singleton(a.clone()), &pair_set(a.clone(), b.clone()))?;
    let transported = rewrite_set(ctx, &singleton(a.clone()), equality, mem)?;
    let alts = characteristic(
        ctx,
        FoundationAxiomTag::PairSetCharacteristic,
        &[
            singleton(c.clone()),
            pair_set(c.clone(), d.clone()),
            singleton(a.clone()),
        ],
        false,
        transported,
    )?;
    let goal = eq_set(c.clone(), a.clone());
    let res = cases(
        ctx,
        alts,
        &goal,
        |b1| {
            let eq_rev = eq_sym(b1, indexed_hyp(b1, 0)?)?;
            let in_sc = pair_left(b1, c, c)?;
            let in_sa = rewrite_set(b1, c, eq_rev, in_sc)?;
            singleton_member(b1, c, a, in_sa)
        },
        |b2| {
            let eq_rev = eq_sym(b2, indexed_hyp(b2, 0)?)?;
            let in_pcd = pair_left(b2, c, d)?;
            let in_sa = rewrite_set(b2, c, eq_rev, in_pcd)?;
            singleton_member(b2, c, a, in_sa)
        },
    )?;
    eq_sym(ctx, res)
}

fn second_alternatives(
    ctx: &Ctx,
    a: &Term,
    b: &Term,
    c: &Term,
    d: &Term,
    equality: Proof,
) -> Build {
    let mem = pair_right(ctx, &singleton(a.clone()), &pair_set(a.clone(), b.clone()))?;
    let transported = rewrite_set(ctx, &pair_set(a.clone(), b.clone()), equality, mem)?;
    let alts = characteristic(
        ctx,
        FoundationAxiomTag::PairSetCharacteristic,
        &[
            singleton(c.clone()),
            pair_set(c.clone(), d.clone()),
            pair_set(a.clone(), b.clone()),
        ],
        false,
        transported,
    )?;
    let target = CanonicalTerm::or(eq_set(b.clone(), c.clone()), eq_set(b.clone(), d.clone()));
    cases(
        ctx,
        alts,
        &target,
        |b1| {
            let eq = indexed_hyp(b1, 0)?;
            let in_pab = pair_right(b1, a, b)?;
            let in_sc = rewrite_set(b1, b, eq, in_pab)?;
            let bc = singleton_member(b1, b, c, in_sc)?;
            disj_left(b1, bc, &eq_set(b.clone(), d.clone()))
        },
        |b2| {
            let eq = indexed_hyp(b2, 0)?;
            let in_pab = pair_right(b2, a, b)?;
            let in_pcd = rewrite_set(b2, b, eq, in_pab)?;
            characteristic(
                b2,
                FoundationAxiomTag::PairSetCharacteristic,
                &[c.clone(), d.clone(), b.clone()],
                false,
                in_pcd,
            )
        },
    )
}

pub fn prove_kuratowski_injective(root: &Ctx, k: GlobalId, k_def: ProofImport<'_>) -> Build {
    introduce_set_foralls(root, 4, |ctx| {
        let a = CanonicalTerm::Bound(3);
        let b = CanonicalTerm::Bound(2);
        let c = CanonicalTerm::Bound(1);
        let d = CanonicalTerm::Bound(0);
        let k_app = |x: &Term, y: &Term| {
            CanonicalTerm::app(
                CanonicalTerm::app(CanonicalTerm::Global(k), x.clone()),
                y.clone(),
            )
        };
        let expanded = eq_set(
            kuratowski(a.clone(), b.clone()),
            kuratowski(c.clone(), d.clone()),
        );
        assume(ctx, &eq_set(k_app(&a, &b), k_app(&c, &d)), |c1| {
            let orig = indexed_hyp(c1, 0)?;
            let left = eq_sym(c1, use_import(c1, k_def, &[a.clone(), b.clone()])?)?;
            let right = use_import(c1, k_def, &[c.clone(), d.clone()])?;
            let eq_exp = eq_trans(c1, eq_trans(c1, left, orig)?, right)?;
            with_proof(c1, eq_exp, |c2| {
                let exp_h = hyp(c2, &expanded)?;
                let first = first_coordinate(c2, &a, &b, &c, &d, exp_h)?;
                with_proof(c2, first, |c3| {
                    let normalized = eq_set(
                        kuratowski(a.clone(), b.clone()),
                        kuratowski(a.clone(), d.clone()),
                    );
                    let ca = eq_sym(c3, hyp(c3, &eq_set(a.clone(), c.clone()))?)?;
                    let src = hyp(c3, &expanded)?;
                    let pred = CanonicalTerm::lam(
                        CoreType::Set,
                        eq_set(
                            kuratowski(shift(&a), shift(&b)),
                            kuratowski(CanonicalTerm::Bound(0), shift(&d)),
                        ),
                    );
                    let norm_p = rewrite(c3, ca, &pred, src)?;
                    let second = with_proof(c3, norm_p, |c4| {
                        let norm_h = hyp(c4, &normalized)?;
                        let choices = second_alternatives(c4, &a, &b, &a, &d, norm_h)?;
                        let bd_goal = eq_set(b.clone(), d.clone());
                        cases(
                            c4,
                            choices,
                            &bd_goal,
                            |b_ba| {
                                let rev_eq = eq_sym(b_ba, hyp(b_ba, &normalized)?)?;
                                let rev_choices =
                                    second_alternatives(b_ba, &a, &d, &a, &b, rev_eq)?;
                                cases(
                                    b_ba,
                                    rev_choices,
                                    &bd_goal,
                                    |br1| {
                                        let ba = hyp(br1, &eq_set(b.clone(), a.clone()))?;
                                        let ad =
                                            eq_sym(br1, hyp(br1, &eq_set(d.clone(), a.clone()))?)?;
                                        eq_trans(br1, ba, ad)
                                    },
                                    |br2| eq_sym(br2, hyp(br2, &eq_set(d.clone(), b.clone()))?),
                                )
                            },
                            |b_bd| hyp(b_bd, &bd_goal),
                        )
                    })?;
                    let ac = hyp(c3, &eq_set(a.clone(), c.clone()))?;
                    conjunction_introduction_proof(ac, second)
                        .map_err(|e| format!("kuratowski_inj conj: {e:?}"))
                })
            })
        })
    })
}

pub fn prove_universe_empty(root: &Ctx) -> Build {
    introduce_set_foralls(root, 1, |ctx| {
        let seed = CanonicalTerm::Bound(0);
        let u = univ_of(seed.clone());
        let sub = empty_subset(ctx, &seed)?;
        let in_pow = characteristic(
            ctx,
            FoundationAxiomTag::PowerSetCharacteristic,
            &[seed.clone(), empty()],
            true,
            sub,
        )?;
        let contained = axiom(
            ctx,
            FoundationAxiomTag::UnivOfContains,
            std::slice::from_ref(&seed),
        )?;
        let pow_closed = axiom(
            ctx,
            FoundationAxiomTag::UnivOfPowerSetClosed,
            &[seed.clone(), seed.clone()],
        )?;
        let pow_mem = mp(pow_closed, contained)?;
        let trans = axiom(
            ctx,
            FoundationAxiomTag::UnivOfTransitive,
            &[seed.clone(), power_set(seed)],
        )?;
        let subset_p = mp(trans, pow_mem)?;
        let imp_p = specialize(ctx, subset_p, &[empty()])?;
        let res = mp(imp_p, in_pow)?;
        convert(ctx, &member(empty(), u), res)
    })
}

fn selection_condition(a: &Term, b: &Term, t: &Term, x: &Term) -> Term {
    CanonicalTerm::or(
        CanonicalTerm::and(eq_set(t.clone(), empty()), eq_set(x.clone(), a.clone())),
        CanonicalTerm::and(
            CanonicalTerm::not(eq_set(t.clone(), empty())),
            eq_set(x.clone(), b.clone()),
        ),
    )
}

fn selection_predicate(a: &Term, b: &Term, t: &Term) -> Term {
    CanonicalTerm::lam(
        CoreType::Set,
        selection_condition(&shift(a), &shift(b), &shift(t), &CanonicalTerm::Bound(0)),
    )
}

fn selection(a: &Term, b: &Term, t: &Term) -> Term {
    kh::family_union(sep(
        pair_set(a.clone(), b.clone()),
        selection_predicate(a, b, t),
    ))
}

fn selection_equation(ctx: &Ctx, a: &Term, b: &Term, t: &Term, take_left: bool) -> Build {
    let finish = |matches: bool,
                  cond: &Term,
                  selected: &Term,
                  x: &Term,
                  z: &Term,
                  goal: &Term,
                  branch: &Ctx|
     -> Build {
        if matches {
            let eq = known(branch, &eq_set(x.clone(), selected.clone()))?;
            let mem = known(branch, &member(z.clone(), x.clone()))?;
            rewrite_set(branch, z, eq, mem)
        } else {
            let pos = known(branch, cond)?;
            let neg = known(branch, &CanonicalTerm::not(cond.clone()))?;
            let bot = neg_elim(branch, pos, neg)?;
            falsum_elim(branch, bot, &member(z.clone(), goal.clone()))
        }
    };

    let fwd = introduce_set_foralls(ctx, 1, |c1| {
        let z = CanonicalTerm::Bound(0);
        let a1 = shift(a);
        let b1 = shift(b);
        let t1 = shift(t);
        let fam = sep(
            pair_set(a1.clone(), b1.clone()),
            selection_predicate(&a1, &b1, &t1),
        );
        let sel_target = if take_left { a1.clone() } else { b1.clone() };
        assume(
            c1,
            &member(z.clone(), kh::family_union(fam.clone())),
            |c2| {
                let mem = indexed_hyp(c2, 0)?;
                let wit = characteristic(
                    c2,
                    FoundationAxiomTag::FamilyUnionCharacteristic,
                    &[fam, z.clone()],
                    false,
                    mem,
                )?;
                exists_e(c2, wit, &member(z.clone(), sel_target.clone()), |c3| {
                    let x = CanonicalTerm::Bound(0);
                    let z2 = CanonicalTerm::Bound(1);
                    let a2 = shift(&a1);
                    let b2 = shift(&b1);
                    let t2 = shift(&t1);
                    let pred2 = selection_predicate(&a2, &b2, &t2);
                    let sel2 = if take_left { a2.clone() } else { b2.clone() };
                    let cond = eq_set(t2.clone(), empty());
                    let in_fam = known(
                        c3,
                        &member(
                            x.clone(),
                            sep(pair_set(a2.clone(), b2.clone()), pred2.clone()),
                        ),
                    )?;
                    let separated = characteristic(
                        c3,
                        FoundationAxiomTag::SeparationCharacteristic,
                        &[pair_set(a2.clone(), b2.clone()), pred2, x.clone()],
                        false,
                        in_fam,
                    )?;
                    let pred_p = convert(
                        c3,
                        &selection_condition(&a2, &b2, &t2, &x),
                        conjunction_right_proof(separated)
                            .map_err(|e| format!("sel_eq right: {e:?}"))?,
                    )?;
                    cases(
                        c3,
                        pred_p,
                        &member(z2.clone(), sel2.clone()),
                        |br1| finish(take_left, &cond, &a2, &x, &z2, &sel2, br1),
                        |br2| finish(!take_left, &cond, &b2, &x, &z2, &sel2, br2),
                    )
                })
            },
        )
    })?;

    let bwd = introduce_set_foralls(ctx, 1, |c1| {
        let z = CanonicalTerm::Bound(0);
        let a1 = shift(a);
        let b1 = shift(b);
        let t1 = shift(t);
        let chosen = if take_left { a1.clone() } else { b1.clone() };
        let pred = selection_predicate(&a1, &b1, &t1);
        let fam = sep(pair_set(a1.clone(), b1.clone()), pred.clone());
        assume(c1, &member(z.clone(), chosen.clone()), |c2| {
            let in_pair = if take_left {
                pair_left(c2, &a1, &b1)?
            } else {
                pair_right(c2, &a1, &b1)?
            };
            let cond_t = if take_left {
                eq_set(t1.clone(), empty())
            } else {
                CanonicalTerm::not(eq_set(t1.clone(), empty()))
            };
            let cond_p = hyp(c2, &cond_t)?;
            let self_eq = reflexive(c2, &chosen)?;
            let selected = conjunction_introduction_proof(cond_p, self_eq)
                .map_err(|e| format!("sel_eq bwd sel: {e:?}"))?;
            let left_t = CanonicalTerm::and(
                eq_set(t1.clone(), empty()),
                eq_set(chosen.clone(), a1.clone()),
            );
            let right_t = CanonicalTerm::and(
                CanonicalTerm::not(eq_set(t1.clone(), empty())),
                eq_set(chosen.clone(), b1.clone()),
            );
            let disj = if take_left {
                disj_left(c2, selected, &right_t)?
            } else {
                disj_right(c2, &left_t, selected)?
            };
            let conj = conjunction_introduction_proof(in_pair, disj)
                .map_err(|e| format!("sel_eq bwd conj: {e:?}"))?;
            let in_fam = characteristic(
                c2,
                FoundationAxiomTag::SeparationCharacteristic,
                &[pair_set(a1.clone(), b1.clone()), pred, chosen.clone()],
                true,
                conj,
            )?;
            let in_chosen = indexed_hyp(c2, 0)?;
            union_i(c2, &fam, &z, &chosen, in_fam, in_chosen)
        })
    })?;

    set_ext(
        ctx,
        &selection(a, b, t),
        if take_left { a } else { b },
        fwd,
        bwd,
    )
}

pub fn prove_universe_pair(
    root: &Ctx,
    empty_lemma: ProofImport<'_>,
    bit_lemma: ProofImport<'_>,
) -> Build {
    introduce_set_foralls(root, 3, |ctx| {
        let e = CanonicalTerm::Bound(2);
        let a = CanonicalTerm::Bound(1);
        let b = CanonicalTerm::Bound(0);
        let u = univ_of(e.clone());
        let index_set = power_set(power_set(empty()));
        let func = CanonicalTerm::lam(
            CoreType::Set,
            selection(&shift(&a), &shift(&b), &CanonicalTerm::Bound(0)),
        );
        let image = repl(index_set.clone(), func.clone());
        assume(ctx, &member(a.clone(), u.clone()), |c1| {
            assume(c1, &member(b.clone(), u.clone()), |c2| {
                let zero = use_import(c2, empty_lemma, std::slice::from_ref(&e))?;
                let closed1 = axiom(
                    c2,
                    FoundationAxiomTag::UnivOfPowerSetClosed,
                    &[e.clone(), empty()],
                )?;
                let once = mp(closed1, zero)?;
                let closed2 = axiom(
                    c2,
                    FoundationAxiomTag::UnivOfPowerSetClosed,
                    &[e.clone(), power_set(empty())],
                )?;
                let dom_in_u = mp(closed2, once)?;
                let range_p = introduce_set_foralls(c2, 1, |c3| {
                    let t = CanonicalTerm::Bound(0);
                    let a1 = shift(&a);
                    let b1 = shift(&b);
                    let u1 = shift(&u);
                    let f1 = shift(&func);
                    assume(c3, &member(t.clone(), index_set.clone()), |c4| {
                        let target = member(selection(&a1, &b1, &t), u1.clone());
                        let branch = |pick: bool, ext: &Ctx| -> Build {
                            let eq_rev = eq_sym(ext, selection_equation(ext, &a1, &b1, &t, pick)?)?;
                            let mem = hyp(
                                ext,
                                &member(if pick { a1.clone() } else { b1.clone() }, u1.clone()),
                            )?;
                            rewrite_elem(ext, &u1, eq_rev, mem)
                        };
                        let sel_p = by_cases(
                            c4,
                            &eq_set(t.clone(), empty()),
                            &target,
                            |ext| branch(true, ext),
                            |ext| branch(false, ext),
                        )?;
                        convert(c4, &member(CanonicalTerm::app(f1, t), u1), sel_p)
                    })
                })?;
                let closure = axiom(
                    c2,
                    FoundationAxiomTag::UnivOfReplacementClosed,
                    &[e.clone(), index_set.clone(), func.clone()],
                )?;
                let bounded = mp(mp(closure, dom_in_u)?, range_p)?;

                // Prove `image = {a, b}` by SetExtensionality
                let fwd = introduce_set_foralls(c2, 1, |c3| {
                    let z = CanonicalTerm::Bound(0);
                    let a1 = shift(&a);
                    let b1 = shift(&b);
                    let f1 = shift(&func);
                    let img1 = shift(&image);
                    assume(c3, &member(z.clone(), img1), |c4| {
                        let mem = indexed_hyp(c4, 0)?;
                        let wit = characteristic(
                            c4,
                            FoundationAxiomTag::ReplacementCharacteristic,
                            &[index_set.clone(), f1.clone(), z.clone()],
                            false,
                            mem,
                        )?;
                        exists_e(
                            c4,
                            wit,
                            &member(z.clone(), pair_set(a1.clone(), b1.clone())),
                            |c5| {
                                let t = CanonicalTerm::Bound(0);
                                let z2 = CanonicalTerm::Bound(1);
                                let a2 = shift(&a1);
                                let b2 = shift(&b1);
                                let f2 = shift(&f1);
                                let branch = |pick: bool, ext: &Ctx| -> Build {
                                    let val_eq = convert(
                                        ext,
                                        &eq_set(
                                            CanonicalTerm::app(f2.clone(), t.clone()),
                                            if pick { a2.clone() } else { b2.clone() },
                                        ),
                                        selection_equation(ext, &a2, &b2, &t, pick)?,
                                    )?;
                                    let orig = known(
                                        ext,
                                        &eq_set(
                                            z2.clone(),
                                            CanonicalTerm::app(f2.clone(), t.clone()),
                                        ),
                                    )?;
                                    let res = eq_trans(ext, orig, val_eq)?;
                                    let alts = if pick {
                                        disj_left(ext, res, &eq_set(z2.clone(), b2.clone()))?
                                    } else {
                                        disj_right(ext, &eq_set(z2.clone(), a2.clone()), res)?
                                    };
                                    characteristic(
                                        ext,
                                        FoundationAxiomTag::PairSetCharacteristic,
                                        &[a2.clone(), b2.clone(), z2.clone()],
                                        true,
                                        alts,
                                    )
                                };
                                by_cases(
                                    c5,
                                    &eq_set(t.clone(), empty()),
                                    &member(z2.clone(), pair_set(a2.clone(), b2.clone())),
                                    |ext| branch(true, ext),
                                    |ext| branch(false, ext),
                                )
                            },
                        )
                    })
                })?;

                let bwd = introduce_set_foralls(c2, 1, |c3| {
                    let z = CanonicalTerm::Bound(0);
                    let a1 = shift(&a);
                    let b1 = shift(&b);
                    let f1 = shift(&func);
                    let img1 = shift(&image);
                    assume(
                        c3,
                        &member(z.clone(), pair_set(a1.clone(), b1.clone())),
                        |c4| {
                            let mem = indexed_hyp(c4, 0)?;
                            let alts = characteristic(
                                c4,
                                FoundationAxiomTag::PairSetCharacteristic,
                                &[a1.clone(), b1.clone(), z.clone()],
                                false,
                                mem,
                            )?;
                            let wit_branch = |pick: bool, br: &Ctx| -> Build {
                                let witness = if pick { empty() } else { singleton(empty()) };
                                let inside = if pick {
                                    let es = empty_subset(br, &power_set(empty()))?;
                                    characteristic(
                                        br,
                                        FoundationAxiomTag::PowerSetCharacteristic,
                                        &[power_set(empty()), empty()],
                                        true,
                                        es,
                                    )?
                                } else {
                                    let sub = introduce_set_foralls(br, 1, |br1| {
                                        let x = CanonicalTerm::Bound(0);
                                        assume(br1, &member(x.clone(), singleton(empty())), |br2| {
                                            let m = indexed_hyp(br2, 0)?;
                                            let eq_rev = eq_sym(
                                                br2,
                                                singleton_member(br2, &x, &empty(), m)?,
                                            )?;
                                            let es0 = empty_subset(br2, &empty())?;
                                            let emp_in_pow = characteristic(
                                                br2,
                                                FoundationAxiomTag::PowerSetCharacteristic,
                                                &[empty(), empty()],
                                                true,
                                                es0,
                                            )?;
                                            rewrite_elem(
                                                br2,
                                                &power_set(empty()),
                                                eq_rev,
                                                emp_in_pow,
                                            )
                                        })
                                    })?;
                                    characteristic(
                                        br,
                                        FoundationAxiomTag::PowerSetCharacteristic,
                                        &[power_set(empty()), singleton(empty())],
                                        true,
                                        sub,
                                    )?
                                };
                                let cond_p = if pick {
                                    reflexive(br, &empty())?
                                } else {
                                    neg_intro(br, &eq_set(singleton(empty()), empty()), |ext| {
                                        let opp = eq_sym(ext, indexed_hyp(ext, 0)?)?;
                                        let uneq = use_import(ext, bit_lemma, &[])?;
                                        neg_elim(ext, opp, uneq)
                                    })?
                                };
                                let val_p = with_proof(br, cond_p, |ext| {
                                    selection_equation(ext, &a1, &b1, &witness, pick)
                                })?;
                                let chosen = if pick { a1.clone() } else { b1.clone() };
                                let val_at_wit = eq_sym(
                                    br,
                                    convert(
                                        br,
                                        &eq_set(
                                            CanonicalTerm::app(f1.clone(), witness.clone()),
                                            chosen.clone(),
                                        ),
                                        val_p,
                                    )?,
                                )?;
                                let orig = hyp(br, &eq_set(z.clone(), chosen))?;
                                let eq_z = eq_trans(br, orig, val_at_wit)?;
                                let body = conjunction_introduction_proof(inside, eq_z)
                                    .map_err(|err| format!("univ_pair wit body: {err:?}"))?;
                                let ex_t = CanonicalTerm::exists(
                                    CoreType::Set,
                                    CanonicalTerm::and(
                                        member(CanonicalTerm::Bound(0), index_set.clone()),
                                        eq_set(
                                            shift(&z),
                                            CanonicalTerm::app(shift(&f1), CanonicalTerm::Bound(0)),
                                        ),
                                    ),
                                );
                                let ex = exists_i(br, &ex_t, &witness, body)?;
                                characteristic(
                                    br,
                                    FoundationAxiomTag::ReplacementCharacteristic,
                                    &[index_set.clone(), f1.clone(), z.clone()],
                                    true,
                                    ex,
                                )
                            };
                            cases(
                                c4,
                                alts,
                                &member(z.clone(), img1),
                                |br1| wit_branch(true, br1),
                                |br2| wit_branch(false, br2),
                            )
                        },
                    )
                })?;
                let eq_img = set_ext(c2, &image, &pair_set(a, b), fwd, bwd)?;
                rewrite_elem(c2, &u, eq_img, bounded)
            })
        })
    })
}

pub fn prove_universe_kuratowski(
    root: &Ctx,
    k_def: ProofImport<'_>,
    pair_lemma: ProofImport<'_>,
) -> Build {
    introduce_set_foralls(root, 3, |ctx| {
        let e = CanonicalTerm::Bound(2);
        let a = CanonicalTerm::Bound(1);
        let b = CanonicalTerm::Bound(0);
        let u = univ_of(e.clone());
        let close_pair = |c: &Ctx, x: &Term, y: &Term, px: Proof, py: Proof| -> Build {
            let cl = use_import(c, pair_lemma, &[e.clone(), x.clone(), y.clone()])?;
            mp(mp(cl, px)?, py)
        };
        assume(ctx, &member(a.clone(), u.clone()), |c1| {
            assume(c1, &member(b.clone(), u.clone()), |c2| {
                let pa = hyp(c2, &member(a.clone(), u.clone()))?;
                let pb = hyp(c2, &member(b.clone(), u.clone()))?;
                let single = close_pair(c2, &a, &a, pa.clone(), pa.clone())?;
                let paired = close_pair(c2, &a, &b, pa, pb)?;
                let code = close_pair(
                    c2,
                    &singleton(a.clone()),
                    &pair_set(a.clone(), b.clone()),
                    single,
                    paired,
                )?;
                let eq_rev = eq_sym(c2, use_import(c2, k_def, &[a, b])?)?;
                rewrite_elem(c2, &u, eq_rev, code)
            })
        })
    })
}

// ---------------------------------------------------------------------------
// Per-Datatype Kernel Proofs
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn operator_member_i(
    ctx: &Ctx,
    clauses: &[DatatypeClause],
    recursive: &Term,
    element: &Term,
    index: usize,
    witnesses: &[Term],
    premises: Vec<Proof>,
    equality: Proof,
    bounded: Proof,
) -> Build {
    let w = kh::context_width(ctx);
    let (bound, operator, _) = carrier_terms(w, clauses)?;
    let mut alts = Vec::with_capacity(clauses.len());
    for cl in clauses {
        alts.push(clause_formula(w, recursive, element, cl)?);
    }
    let mut parts = premises;
    parts.push(equality);
    let body = build_left_conj(ctx, parts)?;
    let ex = exists_many(ctx, &alts[index], witnesses, body)?;
    let disj = intro_left_disjunct(ctx, index, &alts, ex)?;
    let both = conjunction_introduction_proof(bounded, disj)
        .map_err(|e| format!("op_mem_i both: {e:?}"))?;
    let pred = operator_predicate(w, clauses, recursive)?;
    let res = characteristic(
        ctx,
        FoundationAxiomTag::SeparationCharacteristic,
        &[bound, pred, element.clone()],
        true,
        both,
    )?;
    convert(
        ctx,
        &member(
            element.clone(),
            CanonicalTerm::app(operator, recursive.clone()),
        ),
        res,
    )
}

fn elim_operator_member<F>(
    ctx: &Ctx,
    clauses: &[DatatypeClause],
    recursive: &Term,
    element: &Term,
    proof: Proof,
    target: &Term,
    build: &F,
) -> Build
where
    F: Fn(&Ctx, usize, &DatatypeClause) -> Build,
{
    let w = kh::context_width(ctx);
    let (bound, _, _) = carrier_terms(w, clauses)?;
    let pred = operator_predicate(w, clauses, recursive)?;
    let mut alts = Vec::with_capacity(clauses.len());
    for cl in clauses {
        alts.push(clause_formula(w, recursive, element, cl)?);
    }
    let sep_raw = characteristic(
        ctx,
        FoundationAxiomTag::SeparationCharacteristic,
        &[bound.clone(), pred, element.clone()],
        false,
        proof,
    )?;
    let sep_p = convert(
        ctx,
        &CanonicalTerm::and(member(element.clone(), bound), disjunctions(alts.clone())),
        sep_raw,
    )?;
    with_proof(ctx, sep_p, |c1| {
        let disj = known(c1, &disjunctions(alts.clone()))?;
        elim_left_disjunction(c1, &alts, disj, target, &|c2, idx, cl_p| {
            let cl = &clauses[idx];
            eliminate_witnesses(c2, cl.premises.len(), cl_p, target, |c3| build(c3, idx, cl))
        })
    })
}

pub fn prove_bounded_mono(root: &Ctx, clauses: &[DatatypeClause]) -> Build {
    let bounded = introduce_set_foralls(root, 1, |ctx| {
        let w = kh::context_width(ctx);
        let (bound, operator, _) = carrier_terms(w, clauses)?;
        let z = CanonicalTerm::Bound(0);
        assume(
            ctx,
            &member(z.clone(), CanonicalTerm::app(operator, bound.clone())),
            |c1| {
                let mem = indexed_hyp(c1, 0)?;
                let pred = operator_predicate(w, clauses, &bound)?;
                let separated = characteristic(
                    c1,
                    FoundationAxiomTag::SeparationCharacteristic,
                    &[bound, pred, z],
                    false,
                    mem,
                )?;
                conjunction_left_proof(separated).map_err(|e| format!("bm left: {e:?}"))
            },
        )
    })?;

    let monotone = introduce_set_foralls(root, 2, |ctx| {
        let w = kh::context_width(ctx);
        let (bound, _, _) = carrier_terms(w, clauses)?;
        let prem = CanonicalTerm::and(
            subset_term(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
            subset_term(CanonicalTerm::Bound(0), bound),
        );
        assume(ctx, &prem, |c1| {
            introduce_set_foralls(c1, 1, |c2| {
                let x = CanonicalTerm::Bound(2);
                let y = CanonicalTerm::Bound(1);
                let z = CanonicalTerm::Bound(0);
                let (_, operator, _) = carrier_terms(kh::context_width(c2), clauses)?;
                let goal = member(z.clone(), CanonicalTerm::app(operator.clone(), y.clone()));
                assume(
                    c2,
                    &member(z.clone(), CanonicalTerm::app(operator, x.clone())),
                    |c3| {
                        let mem = indexed_hyp(c3, 0)?;
                        elim_operator_member(c3, clauses, &x, &z, mem, &goal, &|c4, idx, cl| {
                            let count = cl.premises.len();
                            let x1 = shift_by(count, &x);
                            let y1 = shift_by(count, &y);
                            let z1 = shift_by(count, &z);
                            let terms = variables(count);
                            let w4 = kh::context_width(c4);
                            let mut prem_proofs = Vec::with_capacity(count);
                            for (p, v) in cl.premises.iter().zip(terms.iter()) {
                                match p {
                                    DatatypePremise::FixedDomain(d) => {
                                        prem_proofs
                                            .push(known(c4, &member(v.clone(), domain_at(w4, d)))?);
                                    }
                                    DatatypePremise::Recursive => {
                                        let src = known(c4, &member(v.clone(), x1.clone()))?;
                                        let sub = known(c4, &subset_term(x1.clone(), y1.clone()))?;
                                        let imp = specialize(c4, sub, std::slice::from_ref(v))?;
                                        prem_proofs.push(mp(imp, src)?);
                                    }
                                }
                            }
                            let ctor = constructor_term(cl, &terms)?;
                            let eq_p = known(c4, &eq_set(z1.clone(), ctor))?;
                            let (w_bound, _, _) = carrier_terms(w4, clauses)?;
                            let in_bound = known(c4, &member(z1.clone(), w_bound))?;
                            operator_member_i(
                                c4,
                                clauses,
                                &y1,
                                &z1,
                                idx,
                                &terms,
                                prem_proofs,
                                eq_p,
                                in_bound,
                            )
                        })
                    },
                )
            })
        })
    })?;

    let both = conjunction_introduction_proof(bounded, monotone)
        .map_err(|e| format!("prove_bounded_mono conj: {e:?}"))?;
    let (bound, operator, _) = carrier_terms(kh::context_width(root), clauses)?;
    let dom = kh::check(root, &bound)?;
    let op = kh::check(root, &operator)?;
    let target = felix_kernel::bounded_mono_proposition(root.global_typing(), &dom, &op)
        .map_err(|e| format!("bounded_mono_proposition: {e:?}"))?;
    convert(root, target.term(), both)
}

pub fn prove_carrier_bound(
    ctx: &Ctx,
    carrier: &Term,
    clauses: &[DatatypeClause],
    def_imp: ProofImport<'_>,
) -> Build {
    let (bound, operator, _) = carrier_terms(kh::context_width(ctx), clauses)?;
    let dom = kh::check(ctx, &bound)?;
    let op = kh::check(ctx, &operator)?;
    let bounded =
        set_lfp_bound_proof(ctx, dom, op).map_err(|e| format!("set_lfp_bound_proof: {e:?}"))?;
    let eq_rev = eq_sym(ctx, use_family(ctx, ctx, def_imp, &[])?)?;
    let pred = CanonicalTerm::lam(
        CoreType::Set,
        subset_term(CanonicalTerm::Bound(0), shift(&bound)),
    );
    let res = rewrite(ctx, eq_rev, &pred, bounded)?;
    convert(ctx, &subset_term(carrier.clone(), bound), res)
}

pub fn prove_carrier_fixed(
    ctx: &Ctx,
    carrier: &Term,
    clauses: &[DatatypeClause],
    def_imp: ProofImport<'_>,
    mono_imp: ProofImport<'_>,
) -> Build {
    let (bound, operator, _) = carrier_terms(kh::context_width(ctx), clauses)?;
    let dom = kh::check(ctx, &bound)?;
    let op = kh::check(ctx, &operator)?;
    let mono = use_family(ctx, ctx, mono_imp, &[])?;
    let fixed = set_lfp_fixed_proof(ctx, dom, op, mono)
        .map_err(|e| format!("set_lfp_fixed_proof: {e:?}"))?;
    let eq_def = use_family(ctx, ctx, def_imp, &[])?;
    let init = eq_trans(ctx, eq_def.clone(), fixed)?;
    let eq_rev = eq_sym(ctx, eq_def)?;
    let op_refl = reflexive(ctx, &operator)?;
    let images = eq_cong_app(op_refl, eq_rev)?;
    let res = eq_trans(ctx, init, images)?;
    convert(
        ctx,
        &eq_set(
            carrier.clone(),
            CanonicalTerm::app(operator, carrier.clone()),
        ),
        res,
    )
}

pub fn prove_domain_bound(ctx: &Ctx, clauses: &[DatatypeClause], domain: &Term) -> Build {
    let mut elems = vec![empty()];
    elems.extend(fixed_domains(kh::context_width(ctx), clauses));
    let mut cur_set = empty();
    let mut mem_p: Option<Proof> = None;
    for elem in elems {
        let next = canonical_set_insert(elem.clone(), cur_set.clone());
        let sing = singleton(elem.clone());
        let fam = pair_set(sing.clone(), cur_set.clone());
        if elem == *domain {
            let in_fam = pair_left(ctx, &sing, &cur_set)?;
            let in_sing = pair_left(ctx, &elem, &elem)?;
            mem_p = Some(union_i(ctx, &fam, domain, &sing, in_fam, in_sing)?);
        } else if let Some(prev) = mem_p.take() {
            let in_fam = pair_right(ctx, &sing, &cur_set)?;
            mem_p = Some(union_i(ctx, &fam, domain, &cur_set, in_fam, prev)?);
        }
        cur_set = next;
    }
    let in_seed = mem_p.ok_or_else(|| "datatype domain absent from universe seed".to_string())?;
    let seed = seed_term(kh::context_width(ctx), clauses);
    let seed_in_u = axiom(
        ctx,
        FoundationAxiomTag::UnivOfContains,
        std::slice::from_ref(&seed),
    )?;
    let trans = axiom(
        ctx,
        FoundationAxiomTag::UnivOfTransitive,
        &[seed.clone(), seed.clone()],
    )?;
    let sub = mp(trans, seed_in_u)?;
    let dom_in_u = mp(specialize(ctx, sub, std::slice::from_ref(domain))?, in_seed)?;
    let dom_trans = axiom(
        ctx,
        FoundationAxiomTag::UnivOfTransitive,
        &[seed, domain.clone()],
    )?;
    mp(dom_trans, dom_in_u)
}

fn close_kuratowski(
    ctx: &Ctx,
    lemma: ProofImport<'_>,
    seed: &Term,
    a: &Term,
    b: &Term,
    pa: Proof,
    pb: Proof,
) -> Build {
    let cl = use_import(ctx, lemma, &[seed.clone(), a.clone(), b.clone()])?;
    apply_premises(cl, vec![pa, pb])
}

fn tuple_closed(
    ctx: &Ctx,
    k: GlobalId,
    seed: &Term,
    lemmas: UniverseImports<'_>,
    items: &[(Term, Proof)],
) -> Build {
    match items.split_first() {
        None => use_import(ctx, lemmas.univ_empty, std::slice::from_ref(seed)),
        Some(((elem, mem), rest)) => {
            let rem_p = tuple_closed(ctx, k, seed, lemmas, rest)?;
            let rest_terms: Vec<Term> = rest.iter().map(|(t, _)| t.clone()).collect();
            close_kuratowski(
                ctx,
                lemmas.univ_kuratowski,
                seed,
                elem,
                &tuple(k, &rest_terms),
                mem.clone(),
                rem_p,
            )
        }
    }
}

pub fn prove_guard(
    root: &Ctx,
    k: GlobalId,
    clauses: &[DatatypeClause],
    index: usize,
    ctor_def: ProofImport<'_>,
    lemmas: UniverseImports<'_>,
    domain_bounds: &[(Term, ProofImport<'_>)],
) -> Build {
    let clause = &clauses[index];
    let count = clause.premises.len();
    let terms = variables(count);
    let digits = tag_digits(clauses.len(), index);
    introduce_set_foralls(root, count, |ctx| {
        let w = kh::context_width(ctx);
        let seed = seed_term(w, clauses);
        let bound = univ_of(seed.clone());
        let prems = premise_terms(w, &bound, clause, &terms);
        assume_premises(ctx, &prems, |c1| {
            let mut memberships = Vec::with_capacity(count);
            for (p, v) in clause.premises.iter().zip(terms.iter()) {
                match p {
                    DatatypePremise::Recursive => {
                        memberships.push(known(c1, &member(v.clone(), bound.clone()))?);
                    }
                    DatatypePremise::FixedDomain(dom) => {
                        let set = domain_at(w, dom);
                        let src = known(c1, &member(v.clone(), set))?;
                        let root_dom = domain_at(kh::context_width(root), dom);
                        let (_, bound_imp) = domain_bounds
                            .iter()
                            .find(|(t, _)| *t == root_dom)
                            .ok_or_else(|| "datatype guard lost its domain bound".to_string())?;
                        let imp = use_family(root, c1, *bound_imp, std::slice::from_ref(v))?;
                        memberships.push(mp(imp, src)?);
                    }
                }
            }
            let args = argument_terms(clause, &terms)?;
            let mut arg_pairs = Vec::with_capacity(args.len());
            for (&slot, arg_t) in clause.argument_slots.iter().zip(args.iter()) {
                arg_pairs.push((arg_t.clone(), memberships[slot].clone()));
            }
            let payload_p = tuple_closed(c1, k, &seed, lemmas, &arg_pairs)?;
            let mut digit_pairs = Vec::with_capacity(digits.len());
            for d in &digits {
                let dp = if *d == empty() {
                    use_import(c1, lemmas.univ_empty, std::slice::from_ref(&seed))?
                } else {
                    let zero = use_import(c1, lemmas.univ_empty, std::slice::from_ref(&seed))?;
                    let cl = use_import(c1, lemmas.univ_pair, &[seed.clone(), empty(), empty()])?;
                    apply_premises(cl, vec![zero.clone(), zero])?
                };
                digit_pairs.push((d.clone(), dp));
            }
            let tag_p = tuple_closed(c1, k, &seed, lemmas, &digit_pairs)?;
            let code_p = close_kuratowski(
                c1,
                lemmas.univ_kuratowski,
                &seed,
                &tuple(k, &digits),
                &tuple(k, &args),
                tag_p,
                payload_p,
            )?;
            let eq_rev = eq_sym(c1, use_import(c1, ctor_def, &args)?)?;
            rewrite_elem(c1, &bound, eq_rev, code_p)
        })
    })
}

pub fn prove_introduction(
    root: &Ctx,
    carrier: &Term,
    clauses: &[DatatypeClause],
    index: usize,
    bound_imp: ProofImport<'_>,
    fixed_imp: ProofImport<'_>,
    guard_imp: ProofImport<'_>,
) -> Build {
    let clause = &clauses[index];
    let count = clause.premises.len();
    let terms = variables(count);
    introduce_set_foralls(root, count, |ctx| {
        let d = weaken_from(root, ctx, carrier);
        let w = kh::context_width(ctx);
        let (bound, _, _) = carrier_terms(w, clauses)?;
        let prems = premise_terms(w, &d, clause, &terms);
        assume_premises(ctx, &prems, |c1| {
            let mut prem_proofs = Vec::with_capacity(count);
            for pt in &prems {
                prem_proofs.push(known(c1, pt)?);
            }
            let mut guard_prems = Vec::with_capacity(count);
            for ((p, v), pf) in clause
                .premises
                .iter()
                .zip(terms.iter())
                .zip(prem_proofs.iter())
            {
                match p {
                    DatatypePremise::FixedDomain(_) => guard_prems.push(pf.clone()),
                    DatatypePremise::Recursive => {
                        let imp = use_family(root, c1, bound_imp, std::slice::from_ref(v))?;
                        guard_prems.push(mp(imp, pf.clone())?);
                    }
                }
            }
            let guard_p = use_family(root, c1, guard_imp, &terms)?;
            let bounded = apply_conditions(c1, guard_p, guard_prems)?;
            let result = constructor_term(clause, &terms)?;
            let bounded_c = convert(c1, &member(result.clone(), bound), bounded)?;
            let eq_refl = reflexive(c1, &result)?;
            let in_op = operator_member_i(
                c1,
                clauses,
                &d,
                &result,
                index,
                &terms,
                prem_proofs,
                eq_refl,
                bounded_c,
            )?;
            let fixed_rev = eq_sym(c1, use_family(root, c1, fixed_imp, &[])?)?;
            rewrite_set(c1, &result, fixed_rev, in_op)
        })
    })
}

pub fn cases_target(width: usize, carrier: &Term, clauses: &[DatatypeClause]) -> Build<Term> {
    let d = shift(carrier);
    let x = CanonicalTerm::Bound(0);
    let mut alts = Vec::with_capacity(clauses.len());
    for cl in clauses {
        alts.push(clause_formula(width + 1, &d, &x, cl)?);
    }
    Ok(CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::imp(member(x, d), disjunctions(alts)),
    ))
}

pub fn induction_target(width: usize, carrier: &Term, clauses: &[DatatypeClause]) -> Build<Term> {
    let mut closures = Vec::with_capacity(clauses.len());
    for cl in clauses {
        closures.push(introduction_target(
            width + 1,
            &CanonicalTerm::Bound(0),
            cl,
        )?);
    }
    let d = shift_by(2, carrier);
    let concl = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::imp(
            member(CanonicalTerm::Bound(0), d),
            member(CanonicalTerm::Bound(0), CanonicalTerm::Bound(1)),
        ),
    );
    Ok(CanonicalTerm::forall(
        CoreType::Set,
        implications(closures, concl),
    ))
}

pub fn predicate_induction_target(
    width: usize,
    carrier: &Term,
    clauses: &[DatatypeClause],
) -> Build<Term> {
    let d = shift(carrier);
    let pred = CanonicalTerm::Bound(0);
    let mut case_targets = Vec::with_capacity(clauses.len());
    for cl in clauses {
        case_targets.push(predicate_case_target(width + 1, &pred, &d, cl)?);
    }
    let d1 = shift(&d);
    let pred1 = shift(&pred);
    let concl = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::imp(
            member(CanonicalTerm::Bound(0), d1),
            CanonicalTerm::app(pred1, CanonicalTerm::Bound(0)),
        ),
    );
    Ok(CanonicalTerm::forall(
        CoreType::arrow(CoreType::Set, CoreType::Prop),
        implications(case_targets, concl),
    ))
}

pub fn injectivity_target(clause: &DatatypeClause) -> Term {
    let arity = clause.argument_slots.len();
    let terms = variables(2 * arity);
    let left = &terms[..arity];
    let right = &terms[arity..];
    let app = |args: &[Term]| -> Term {
        let mut acc = CanonicalTerm::Global(clause.constructor);
        for a in args {
            acc = CanonicalTerm::app(acc, a.clone());
        }
        acc
    };
    let eqs: Vec<Term> = left
        .iter()
        .zip(right.iter())
        .map(|(a, b)| eq_set(a.clone(), b.clone()))
        .collect();
    let mut body = CanonicalTerm::imp(eq_set(app(left), app(right)), conjunctions(eqs));
    for _ in 0..(2 * arity) {
        body = CanonicalTerm::forall(CoreType::Set, body);
    }
    body
}

pub fn disjointness_target(left: &DatatypeClause, right: &DatatypeClause) -> Term {
    let l_arity = left.argument_slots.len();
    let r_arity = right.argument_slots.len();
    let terms = variables(l_arity + r_arity);
    let l_args = &terms[..l_arity];
    let r_args = &terms[l_arity..];
    let app = |ctor: GlobalId, args: &[Term]| -> Term {
        let mut acc = CanonicalTerm::Global(ctor);
        for a in args {
            acc = CanonicalTerm::app(acc, a.clone());
        }
        acc
    };
    let mut body = CanonicalTerm::not(eq_set(
        app(left.constructor, l_args),
        app(right.constructor, r_args),
    ));
    for _ in 0..(l_arity + r_arity) {
        body = CanonicalTerm::forall(CoreType::Set, body);
    }
    body
}

pub fn prove_cases(
    root: &Ctx,
    carrier: &Term,
    clauses: &[DatatypeClause],
    fixed_imp: ProofImport<'_>,
) -> Build {
    introduce_set_foralls(root, 1, |ctx| {
        let d = weaken_from(root, ctx, carrier);
        let w = kh::context_width(ctx);
        let (bound, _, _) = carrier_terms(w, clauses)?;
        let x = CanonicalTerm::Bound(0);
        assume(ctx, &member(x.clone(), d.clone()), |c1| {
            let orig = indexed_hyp(c1, 0)?;
            let fixed = use_family(root, c1, fixed_imp, &[])?;
            let unfolded = rewrite_set(c1, &x, fixed, orig)?;
            let pred = operator_predicate(w, clauses, &d)?;
            let separated = characteristic(
                c1,
                FoundationAxiomTag::SeparationCharacteristic,
                &[bound, pred, x.clone()],
                false,
                unfolded,
            )?;
            let disj =
                conjunction_right_proof(separated).map_err(|e| format!("cases right: {e:?}"))?;
            let mut alts = Vec::with_capacity(clauses.len());
            for cl in clauses {
                alts.push(clause_formula(w, &d, &x, cl)?);
            }
            convert(c1, &disjunctions(alts), disj)
        })
    })
}

pub fn prove_induction(
    root: &Ctx,
    carrier: &Term,
    clauses: &[DatatypeClause],
    def_imp: ProofImport<'_>,
    mono_imp: ProofImport<'_>,
) -> Build {
    introduce_set_foralls(root, 1, |c_sub| {
        let w_sub = kh::context_width(c_sub);
        let mut closures = Vec::with_capacity(clauses.len());
        for cl in clauses {
            closures.push(introduction_target(w_sub, &CanonicalTerm::Bound(0), cl)?);
        }
        assume_premises(c_sub, &closures, |c_cl| {
            introduce_set_foralls(c_cl, 1, |c_el| {
                let d = weaken_from(root, c_el, carrier);
                assume(c_el, &member(CanonicalTerm::Bound(0), d.clone()), |ctx| {
                    let w = kh::context_width(ctx);
                    let (bound, operator, fixed_pt) = carrier_terms(w, clauses)?;
                    let subset = CanonicalTerm::Bound(1);
                    let element = CanonicalTerm::Bound(0);
                    let predicate = CanonicalTerm::lam(
                        CoreType::Set,
                        member(CanonicalTerm::Bound(0), shift(&subset)),
                    );
                    let restricted = sep(fixed_pt.clone(), predicate.clone());
                    let closure_p = introduce_set_foralls(ctx, 1, |c_st| {
                        let step_el = CanonicalTerm::Bound(0);
                        let restr1 = shift(&restricted);
                        let sub1 = shift(&subset);
                        let op1 = shift(&operator);
                        assume(
                            c_st,
                            &member(step_el.clone(), CanonicalTerm::app(op1, restr1.clone())),
                            |c_step| {
                                let mem = indexed_hyp(c_step, 0)?;
                                elim_operator_member(
                                    c_step,
                                    clauses,
                                    &restr1,
                                    &step_el,
                                    mem,
                                    &member(step_el.clone(), sub1.clone()),
                                    &|c_wit, _idx, cl| {
                                        let count = cl.premises.len();
                                        let s = shift_by(count, &sub1);
                                        let z = shift_by(count, &step_el);
                                        let restr_w = shift_by(count, &restr1);
                                        let cond = CanonicalTerm::lam(
                                            CoreType::Set,
                                            member(CanonicalTerm::Bound(0), shift(&s)),
                                        );
                                        let terms = variables(count);
                                        let w_wit = kh::context_width(c_wit);
                                        let (_, _, wit_fp) = carrier_terms(w_wit, clauses)?;
                                        let mut prem_proofs = Vec::with_capacity(count);
                                        for (p, v) in cl.premises.iter().zip(terms.iter()) {
                                            match p {
                                                DatatypePremise::FixedDomain(dom) => {
                                                    prem_proofs.push(known(
                                                        c_wit,
                                                        &member(v.clone(), domain_at(w_wit, dom)),
                                                    )?);
                                                }
                                                DatatypePremise::Recursive => {
                                                    let orig = known(
                                                        c_wit,
                                                        &member(v.clone(), restr_w.clone()),
                                                    )?;
                                                    let separated = characteristic(
                                                        c_wit,
                                                        FoundationAxiomTag::SeparationCharacteristic,
                                                        &[wit_fp.clone(), cond.clone(), v.clone()],
                                                        false,
                                                        orig,
                                                    )?;
                                                    let r = conjunction_right_proof(separated)
                                                        .map_err(|e| {
                                                            format!("induct sep right: {e:?}")
                                                        })?;
                                                    prem_proofs.push(convert(
                                                        c_wit,
                                                        &member(v.clone(), s.clone()),
                                                        r,
                                                    )?);
                                                }
                                            }
                                        }
                                        let cl_tgt = introduction_target(w_wit, &s, cl)?;
                                        let src_cl = known(c_wit, &cl_tgt)?;
                                        let spec_cl = specialize(c_wit, src_cl, &terms)?;
                                        let closed = apply_conditions(c_wit, spec_cl, prem_proofs)?;
                                        let ctor = constructor_term(cl, &terms)?;
                                        let eq_rev =
                                            eq_sym(c_wit, known(c_wit, &eq_set(z, ctor))?)?;
                                        rewrite_elem(c_wit, &s, eq_rev, closed)
                                    },
                                )
                            },
                        )
                    })?;
                    let dom_c = kh::check(ctx, &bound)?;
                    let op_c = kh::check(ctx, &operator)?;
                    let pred_c = kh::check(ctx, &predicate)?;
                    let el_c = kh::check(ctx, &element)?;
                    let cl_tgt = felix_kernel::induction_closure_proposition(
                        ctx.global_typing(),
                        &dom_c,
                        &op_c,
                        &pred_c,
                    )
                    .map_err(|e| format!("induction_closure_proposition: {e:?}"))?;
                    let checked_cl = convert(ctx, cl_tgt.term(), closure_p)?;
                    let mono = use_family(root, ctx, mono_imp, &[])?;
                    let eq_def = use_family(root, ctx, def_imp, &[])?;
                    let orig = hyp(ctx, &member(element.clone(), d))?;
                    let in_fp = rewrite_set(ctx, &element, eq_def, orig)?;
                    let res = set_lfp_induct_proof(
                        ctx, dom_c, op_c, pred_c, el_c, mono, in_fp, checked_cl,
                    )
                    .map_err(|e| format!("set_lfp_induct_proof: {e:?}"))?;
                    convert(ctx, &member(element, subset), res)
                })
            })
        })
    })
}

pub fn prove_predicate_induction(
    root: &Ctx,
    carrier: &Term,
    clauses: &[DatatypeClause],
    induct_imp: ProofImport<'_>,
    intro_imps: &[ProofImport<'_>],
) -> Build {
    introduce_foralls(
        root,
        &[CoreType::arrow(CoreType::Set, CoreType::Prop)],
        |c_p| {
            let d = shift(carrier);
            let pred = CanonicalTerm::Bound(0);
            let restricted = sep(d.clone(), pred.clone());
            let w_p = kh::context_width(c_p);
            let mut case_targets = Vec::with_capacity(clauses.len());
            for cl in clauses {
                case_targets.push(predicate_case_target(w_p, &pred, &d, cl)?);
            }
            assume_premises(c_p, &case_targets, |c_cases| {
                let mut closures = Vec::with_capacity(clauses.len());
                for (cl, &intro_imp) in clauses.iter().zip(intro_imps.iter()) {
                    let count = cl.premises.len();
                    let terms = variables(count);
                    let cl_p = introduce_set_foralls(c_cases, count, |ctx| {
                        let d1 = weaken_from(c_cases, ctx, &d);
                        let pred1 = weaken_from(c_cases, ctx, &pred);
                        let restr1 = sep(d1.clone(), pred1.clone());
                        let w = kh::context_width(ctx);
                        let prems = premise_terms(w, &restr1, cl, &terms);
                        assume_premises(ctx, &prems, |c1| {
                            let mut guards = Vec::with_capacity(count);
                            let mut hyps = Vec::new();
                            for (p, v) in cl.premises.iter().zip(terms.iter()) {
                                match p {
                                    DatatypePremise::FixedDomain(dom) => {
                                        guards.push(known(
                                            c1,
                                            &member(v.clone(), domain_at(w, dom)),
                                        )?);
                                    }
                                    DatatypePremise::Recursive => {
                                        let orig = known(c1, &member(v.clone(), restr1.clone()))?;
                                        let separated = characteristic(
                                            c1,
                                            FoundationAxiomTag::SeparationCharacteristic,
                                            &[d1.clone(), pred1.clone(), v.clone()],
                                            false,
                                            orig,
                                        )?;
                                        guards.push(
                                            conjunction_left_proof(separated.clone())
                                                .map_err(|e| format!("pred_ind guard: {e:?}"))?,
                                        );
                                        hyps.push(
                                            conjunction_right_proof(separated)
                                                .map_err(|e| format!("pred_ind hyp: {e:?}"))?,
                                        );
                                    }
                                }
                            }
                            let intro = use_family(root, c1, intro_imp, &terms)?;
                            let in_carrier = apply_conditions(c1, intro, guards.clone())?;
                            let case_tgt = predicate_case_target(w, &pred1, &d1, cl)?;
                            let prop_case = specialize(c1, known(c1, &case_tgt)?, &terms)?;
                            let mut all_args = guards;
                            all_args.extend(hyps);
                            let prop_p = apply_conditions(c1, prop_case, all_args)?;
                            let both = conjunction_introduction_proof(in_carrier, prop_p)
                                .map_err(|e| format!("pred_ind both: {e:?}"))?;
                            let result = constructor_term(cl, &terms)?;
                            characteristic(
                                c1,
                                FoundationAxiomTag::SeparationCharacteristic,
                                &[d1, pred1, result],
                                true,
                                both,
                            )
                        })
                    })?;
                    closures.push(cl_p);
                }
                let set_ind =
                    use_family(root, c_cases, induct_imp, std::slice::from_ref(&restricted))?;
                let subset_p = apply_conditions(c_cases, set_ind, closures)?;
                with_proof(c_cases, subset_p, |c_sub| {
                    introduce_set_foralls(c_sub, 1, |ctx| {
                        let d1 = shift(&d);
                        let pred1 = shift(&pred);
                        let restr1 = shift(&restricted);
                        let el = CanonicalTerm::Bound(0);
                        assume(ctx, &member(el.clone(), d1.clone()), |c1| {
                            let orig = indexed_hyp(c1, 0)?;
                            let sub = known(c1, &subset_term(d1.clone(), restr1))?;
                            let in_sep = mp(specialize(c1, sub, std::slice::from_ref(&el))?, orig)?;
                            let separated = characteristic(
                                c1,
                                FoundationAxiomTag::SeparationCharacteristic,
                                &[d1, pred1, el],
                                false,
                                in_sep,
                            )?;
                            conjunction_right_proof(separated)
                                .map_err(|e| format!("pred_ind final: {e:?}"))
                        })
                    })
                })
            })
        },
    )
}

fn expand_ctor_eq(
    ctx: &Ctx,
    left_def: ProofImport<'_>,
    left_args: &[Term],
    right_def: ProofImport<'_>,
    right_args: &[Term],
    orig: Proof,
) -> Build {
    let l = eq_sym(ctx, use_import(ctx, left_def, left_args)?)?;
    let r = use_import(ctx, right_def, right_args)?;
    eq_trans(ctx, eq_trans(ctx, l, orig)?, r)
}

fn inject_kuratowski(
    ctx: &Ctx,
    inj_imp: ProofImport<'_>,
    a: &Term,
    b: &Term,
    c: &Term,
    d: &Term,
    eq_p: Proof,
) -> Build {
    let inj = use_import(ctx, inj_imp, &[a.clone(), b.clone(), c.clone(), d.clone()])?;
    mp(inj, eq_p)
}

pub fn prove_injective(
    root: &Ctx,
    k: GlobalId,
    ctor_count: usize,
    index: usize,
    clause: &DatatypeClause,
    ctor_def: ProofImport<'_>,
    k_inj: ProofImport<'_>,
) -> Build {
    let arity = clause.argument_slots.len();
    let terms = variables(2 * arity);
    let left = &terms[..arity];
    let right = &terms[arity..];
    let app = |args: &[Term]| -> Term {
        let mut acc = CanonicalTerm::Global(clause.constructor);
        for a in args {
            acc = CanonicalTerm::app(acc, a.clone());
        }
        acc
    };
    let tag = tuple(k, &tag_digits(ctor_count, index));
    introduce_set_foralls(root, 2 * arity, |ctx| {
        assume(ctx, &eq_set(app(left), app(right)), |c1| {
            let orig = indexed_hyp(c1, 0)?;
            let expanded = expand_ctor_eq(c1, ctor_def, left, ctor_def, right, orig)?;
            let comps = inject_kuratowski(
                c1,
                k_inj,
                &tag,
                &tuple(k, left),
                &tag,
                &tuple(k, right),
                expanded,
            )?;
            let payload =
                conjunction_right_proof(comps).map_err(|e| format!("inj payload: {e:?}"))?;
            collect_tuple_eqs(c1, k, k_inj, left, right, payload, Vec::new())
        })
    })
}

fn collect_tuple_eqs(
    ctx: &Ctx,
    k: GlobalId,
    k_inj: ProofImport<'_>,
    left: &[Term],
    right: &[Term],
    eq_p: Proof,
    mut obtained: Vec<Proof>,
) -> Build {
    match (left.split_first(), right.split_first()) {
        (None, None) => build_left_conj(ctx, obtained),
        (Some((a, l_rest)), Some((b, r_rest))) => {
            let comps =
                inject_kuratowski(ctx, k_inj, a, &tuple(k, l_rest), b, &tuple(k, r_rest), eq_p)?;
            let head_eq =
                conjunction_left_proof(comps.clone()).map_err(|e| format!("inj head: {e:?}"))?;
            let tail_eq = conjunction_right_proof(comps).map_err(|e| format!("inj tail: {e:?}"))?;
            obtained.push(head_eq);
            collect_tuple_eqs(ctx, k, k_inj, l_rest, r_rest, tail_eq, obtained)
        }
        _ => Err("datatype injectivity tuple arity mismatch".into()),
    }
}

#[allow(clippy::too_many_arguments)]
pub fn prove_distinct(
    root: &Ctx,
    k: GlobalId,
    ctor_count: usize,
    left_index: usize,
    left: &DatatypeClause,
    left_def: ProofImport<'_>,
    right_index: usize,
    right: &DatatypeClause,
    right_def: ProofImport<'_>,
    k_inj: ProofImport<'_>,
    bit_ineq: ProofImport<'_>,
) -> Build {
    let l_arity = left.argument_slots.len();
    let r_arity = right.argument_slots.len();
    let terms = variables(l_arity + r_arity);
    let l_args = &terms[..l_arity];
    let r_args = &terms[l_arity..];
    let app = |ctor: GlobalId, args: &[Term]| -> Term {
        let mut acc = CanonicalTerm::Global(ctor);
        for a in args {
            acc = CanonicalTerm::app(acc, a.clone());
        }
        acc
    };
    let l_val = app(left.constructor, l_args);
    let r_val = app(right.constructor, r_args);
    let l_digits = tag_digits(ctor_count, left_index);
    let r_digits = tag_digits(ctor_count, right_index);
    introduce_set_foralls(root, l_arity + r_arity, |ctx| {
        neg_intro(ctx, &eq_set(l_val.clone(), r_val.clone()), |c1| {
            let orig = indexed_hyp(c1, 0)?;
            let expanded = expand_ctor_eq(c1, left_def, l_args, right_def, r_args, orig)?;
            let comps = inject_kuratowski(
                c1,
                k_inj,
                &tuple(k, &l_digits),
                &tuple(k, l_args),
                &tuple(k, &r_digits),
                &tuple(k, r_args),
                expanded,
            )?;
            let tags_eq =
                conjunction_left_proof(comps).map_err(|e| format!("distinct tags: {e:?}"))?;
            find_tag_clash(c1, k, k_inj, bit_ineq, &l_digits, &r_digits, tags_eq)
        })
    })
}

fn find_tag_clash(
    ctx: &Ctx,
    k: GlobalId,
    k_inj: ProofImport<'_>,
    bit_ineq: ProofImport<'_>,
    l_digits: &[Term],
    r_digits: &[Term],
    eq_p: Proof,
) -> Build {
    match (l_digits.split_first(), r_digits.split_first()) {
        (Some((a, l_rest)), Some((b, r_rest))) => {
            let comps =
                inject_kuratowski(ctx, k_inj, a, &tuple(k, l_rest), b, &tuple(k, r_rest), eq_p)?;
            if a == b {
                let tail =
                    conjunction_right_proof(comps).map_err(|e| format!("clash tail: {e:?}"))?;
                find_tag_clash(ctx, k, k_inj, bit_ineq, l_rest, r_rest, tail)
            } else {
                let bit_eq =
                    conjunction_left_proof(comps).map_err(|e| format!("clash bit: {e:?}"))?;
                let directed = if *a == empty() {
                    bit_eq
                } else {
                    eq_sym(ctx, bit_eq)?
                };
                let uneq = use_import(ctx, bit_ineq, &[])?;
                neg_elim(ctx, directed, uneq)
            }
        }
        _ => Err("datatype constructor tags are not distinct".into()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use felix_core::{
        check_canonical_core, check_scoped_canonical_core, checked_foundation, CoreContext,
    };
    use felix_kernel::{ImportIx, ProofContext};

    use crate::identity::ObjectClosure;
    use crate::record_proofs::replay_checked_proof;

    #[test]
    fn full_parameterized_propositional_datatype_laws_replay_in_kernel() {
        let foundation = checked_foundation().unwrap();
        let mut closure = ObjectClosure::new();

        // 1. Register Kuratowski basis and replay all 5 basis lemmas
        let k_ty = CoreType::arrow(CoreType::Set, CoreType::arrow(CoreType::Set, CoreType::Set));
        let k_body = kuratowski_body();
        let gt0 = closure.global_typing();
        let k_frozen = check_canonical_core(&gt0, &k_body).unwrap();
        let k_id = closure.register("__dt_kpair", k_ty.clone(), Some(k_frozen));
        let gt1 = closure.global_typing();
        let k_def = check_canonical_core(
            &gt1,
            &CanonicalTerm::definition_equation_target(k_id, &k_ty, &k_body),
        )
        .unwrap();

        let root1 = ProofContext::root(foundation.clone(), gt1);
        let k_inj_p = prove_kuratowski_injective(&root1, k_id, (ImportIx(0), &k_def)).unwrap();
        let k_inj = replay_checked_proof(&root1, std::slice::from_ref(&k_def), &k_inj_p).unwrap();

        let bit_p = kh::prove_bit_inequality(&root1).unwrap();
        let bit_ineq = replay_checked_proof(&root1, &[], &bit_p).unwrap();

        let ue_p = prove_universe_empty(&root1).unwrap();
        let univ_empty = replay_checked_proof(&root1, &[], &ue_p).unwrap();

        let up_p =
            prove_universe_pair(&root1, (ImportIx(0), &univ_empty), (ImportIx(1), &bit_ineq))
                .unwrap();
        let univ_pair =
            replay_checked_proof(&root1, &[univ_empty.clone(), bit_ineq.clone()], &up_p).unwrap();

        let uk_p =
            prove_universe_kuratowski(&root1, (ImportIx(0), &k_def), (ImportIx(1), &univ_pair))
                .unwrap();
        let univ_kuratowski =
            replay_checked_proof(&root1, &[k_def.clone(), univ_pair.clone()], &uk_p).unwrap();

        // 2. Define parameterized `plform(A)`:
        //    - bot : Set
        //    - var : Set -> Set (for a ∈ A)
        //    - imp : Set -> Set -> Set (for p ∈ plform(A), q ∈ plform(A))
        let mut ctor_ids = Vec::new();
        let mut ctor_defs = Vec::new();
        for (idx, (name, arity)) in [("bot", 0usize), ("var", 1), ("imp", 2)]
            .into_iter()
            .enumerate()
        {
            let mut ty = CoreType::Set;
            for _ in 0..arity {
                ty = CoreType::arrow(CoreType::Set, ty);
            }
            let body = constructor_body(k_id, 3, idx, arity);
            let gt_b = closure.global_typing();
            let frozen = check_canonical_core(&gt_b, &body).unwrap();
            let cid = closure.register(name, ty.clone(), Some(frozen));
            let gt_a = closure.global_typing();
            let cdef = check_canonical_core(
                &gt_a,
                &CanonicalTerm::definition_equation_target(cid, &ty, &body),
            )
            .unwrap();
            ctor_ids.push(cid);
            ctor_defs.push(cdef);
        }

        let gt_c = closure.global_typing();
        let param_ctx = CoreContext::empty().push(CoreType::Set);
        let dom_a =
            check_scoped_canonical_core(&gt_c, &param_ctx, &CanonicalTerm::Bound(0)).unwrap();

        let clauses = vec![
            DatatypeClause {
                case_name: "falsity".into(),
                ctor_name: "bot".into(),
                constructor: ctor_ids[0],
                argument_slots: vec![],
                premises: vec![],
            },
            DatatypeClause {
                case_name: "atom".into(),
                ctor_name: "var".into(),
                constructor: ctor_ids[1],
                argument_slots: vec![0],
                premises: vec![DatatypePremise::FixedDomain(dom_a)],
            },
            DatatypeClause {
                case_name: "implication".into(),
                ctor_name: "imp".into(),
                constructor: ctor_ids[2],
                argument_slots: vec![0, 1],
                premises: vec![DatatypePremise::Recursive, DatatypePremise::Recursive],
            },
        ];

        let (_, _, carrier_body_inner) = carrier_terms(1, &clauses).unwrap();
        let carrier_lam = CanonicalTerm::lam(CoreType::Set, carrier_body_inner);
        let carrier_ty = CoreType::arrow(CoreType::Set, CoreType::Set);
        let carrier_frozen = check_canonical_core(&gt_c, &carrier_lam).unwrap();
        let carrier_id = closure.register("plform", carrier_ty.clone(), Some(carrier_frozen));
        let gt_d = closure.global_typing();
        let carrier_def = check_canonical_core(
            &gt_d,
            &CanonicalTerm::definition_equation_target(carrier_id, &carrier_ty, &carrier_lam),
        )
        .unwrap();

        let root = ProofContext::root(foundation.clone(), gt_d);
        let u_imps = UniverseImports {
            univ_empty: (ImportIx(1), &univ_empty),
            univ_pair: (ImportIx(2), &univ_pair),
            univ_kuratowski: (ImportIx(3), &univ_kuratowski),
        };

        // Domain bound for parameter A (Bound(0) under `∀A`)
        let db_p = introduce_set_foralls(&root, 1, |c| {
            prove_domain_bound(c, &clauses, &CanonicalTerm::Bound(0))
        })
        .unwrap();
        let db_f = replay_checked_proof(&root, &[], &db_p).unwrap();

        // Guards for all 3 clauses
        let mut guard_fs = Vec::new();
        for (i, ctor_def) in ctor_defs.iter().enumerate() {
            let imports = vec![
                ctor_def.clone(),
                univ_empty.clone(),
                univ_pair.clone(),
                univ_kuratowski.clone(),
                db_f.clone(),
            ];
            let g_p = introduce_set_foralls(&root, 1, |c| {
                let dbs = vec![(CanonicalTerm::Bound(0), (ImportIx(4), &imports[4]))];
                prove_guard(
                    c,
                    k_id,
                    &clauses,
                    i,
                    (ImportIx(0), &imports[0]),
                    u_imps,
                    &dbs,
                )
            })
            .unwrap();
            guard_fs.push(replay_checked_proof(&root, &imports, &g_p).unwrap());
        }

        // BoundedMono
        let bm_p = introduce_set_foralls(&root, 1, |c| prove_bounded_mono(c, &clauses)).unwrap();
        let bm_f = replay_checked_proof(&root, &[], &bm_p).unwrap();

        // CarrierBound
        let carrier_app =
            CanonicalTerm::app(CanonicalTerm::Global(carrier_id), CanonicalTerm::Bound(0));
        let cb_p = introduce_set_foralls(&root, 1, |c| {
            prove_carrier_bound(c, &carrier_app, &clauses, (ImportIx(0), &carrier_def))
        })
        .unwrap();
        let cb_f = replay_checked_proof(&root, std::slice::from_ref(&carrier_def), &cb_p).unwrap();

        // CarrierFixed
        let cf_p = introduce_set_foralls(&root, 1, |c| {
            prove_carrier_fixed(
                c,
                &carrier_app,
                &clauses,
                (ImportIx(0), &carrier_def),
                (ImportIx(1), &bm_f),
            )
        })
        .unwrap();
        let cf_f =
            replay_checked_proof(&root, &[carrier_def.clone(), bm_f.clone()], &cf_p).unwrap();

        // Intro laws
        let mut intro_fs = Vec::new();
        for (i, guard_f) in guard_fs.iter().enumerate() {
            let imps = vec![cb_f.clone(), cf_f.clone(), guard_f.clone()];
            let ip = introduce_set_foralls(&root, 1, |c| {
                prove_introduction(
                    c,
                    &carrier_app,
                    &clauses,
                    i,
                    (ImportIx(0), &imps[0]),
                    (ImportIx(1), &imps[1]),
                    (ImportIx(2), &imps[2]),
                )
            })
            .unwrap();
            intro_fs.push(replay_checked_proof(&root, &imps, &ip).unwrap());
        }

        // Cases law
        let cases_p = introduce_set_foralls(&root, 1, |c| {
            prove_cases(c, &carrier_app, &clauses, (ImportIx(0), &cf_f))
        })
        .unwrap();
        let _cases_f = replay_checked_proof(&root, std::slice::from_ref(&cf_f), &cases_p).unwrap();

        // Set induction law
        let ind_p = introduce_set_foralls(&root, 1, |c| {
            prove_induction(
                c,
                &carrier_app,
                &clauses,
                (ImportIx(0), &carrier_def),
                (ImportIx(1), &bm_f),
            )
        })
        .unwrap();
        let ind_f =
            replay_checked_proof(&root, &[carrier_def.clone(), bm_f.clone()], &ind_p).unwrap();

        // Predicate induction law
        let mut pi_imps = vec![ind_f.clone()];
        pi_imps.extend(intro_fs.iter().cloned());
        let intro_refs: Vec<ProofImport<'_>> =
            (0..3).map(|i| (ImportIx(1 + i), &pi_imps[1 + i])).collect();
        let pi_p = introduce_set_foralls(&root, 1, |c| {
            prove_predicate_induction(
                c,
                &carrier_app,
                &clauses,
                (ImportIx(0), &pi_imps[0]),
                &intro_refs,
            )
        })
        .unwrap();
        let _pi_f = replay_checked_proof(&root, &pi_imps, &pi_p).unwrap();

        // Injectivity laws for arity > 0
        for i in 1..3 {
            let inj_p = prove_injective(
                &root,
                k_id,
                3,
                i,
                &clauses[i],
                (ImportIx(0), &ctor_defs[i]),
                (ImportIx(1), &k_inj),
            )
            .unwrap();
            let _inj_f =
                replay_checked_proof(&root, &[ctor_defs[i].clone(), k_inj.clone()], &inj_p)
                    .unwrap();
        }

        // Pairwise disjointness laws
        for i in 0..3 {
            for j in (i + 1)..3 {
                let d_p = prove_distinct(
                    &root,
                    k_id,
                    3,
                    i,
                    &clauses[i],
                    (ImportIx(0), &ctor_defs[i]),
                    j,
                    &clauses[j],
                    (ImportIx(1), &ctor_defs[j]),
                    (ImportIx(2), &k_inj),
                    (ImportIx(3), &bit_ineq),
                )
                .unwrap();
                let _d_f = replay_checked_proof(
                    &root,
                    &[
                        ctor_defs[i].clone(),
                        ctor_defs[j].clone(),
                        k_inj.clone(),
                        bit_ineq.clone(),
                    ],
                    &d_p,
                )
                .unwrap();
            }
        }
    }
}
