//! Iterative `Clone`, `PartialEq`, bounded `fmt::Debug` (and iterative
//! `Ord`/`Hash`/`to_core_type` for `ConcreteType`) across all mutually
//! recursive AST types in `abstract_ast` so arbitrarily deep parse trees never
//! overflow the native call stack.

use std::cmp::Ordering;
use std::fmt;
use std::hash::{Hash, Hasher};

use crate::abstract_ast::{
    Adj, AdjL, AdjR, Bound, Calc, CalcQuantifier, CalcRelationLink, Case, Chain, ConcreteType,
    Connective, Expr, FixBinder, Formula, Fun, Justification, LexicalItemSgPl, MixfixItem,
    NamedCase, Noun, NounPhrase, PrefixPredicate, Proof, ProofEnd, QuantPhrase, Quantifier,
    Relation, RelationSymbol, Sign, Stmt, StructAggregateEntry, StructApplication,
    StructNounPhrase, StructSymbol, Term, TypedExpression, VarSymbol, Verb, VerbPhrase,
};
use crate::location::Location;
use crate::token::Token;

const MAX_DEBUG_NODES: usize = 4096;

// ---------------------------------------------------------------------------
// ConcreteType: iterative Clone, PartialEq, Ord, Hash, Debug, to_core_type
// ---------------------------------------------------------------------------

impl ConcreteType {
    #[inline]
    fn tag(&self) -> u8 {
        match self {
            ConcreteType::Prop => 0,
            ConcreteType::Set => 1,
            ConcreteType::Arrow(_, _) => 2,
        }
    }

    pub fn to_core_type(&self) -> felix_core::CoreType {
        enum Step<'a> {
            Visit(&'a ConcreteType),
            FinishArrow,
        }
        let mut stack = vec![Step::Visit(self)];
        let mut out: Vec<felix_core::CoreType> = Vec::new();
        while let Some(step) = stack.pop() {
            match step {
                Step::Visit(ConcreteType::Prop) => out.push(felix_core::CoreType::Prop),
                Step::Visit(ConcreteType::Set) => out.push(felix_core::CoreType::Set),
                Step::Visit(ConcreteType::Arrow(d, c)) => {
                    stack.push(Step::FinishArrow);
                    stack.push(Step::Visit(c));
                    stack.push(Step::Visit(d));
                }
                Step::FinishArrow => {
                    let c = out.pop().expect("codomain");
                    let d = out.pop().expect("domain");
                    out.push(felix_core::CoreType::arrow(d, c));
                }
            }
        }
        out.pop().expect("root core type")
    }
}

impl Clone for ConcreteType {
    fn clone(&self) -> Self {
        match self {
            ConcreteType::Prop => return ConcreteType::Prop,
            ConcreteType::Set => return ConcreteType::Set,
            ConcreteType::Arrow(_, _) => {}
        }
        enum Step<'a> {
            Visit(&'a ConcreteType),
            FinishArrow,
        }
        let mut stack = vec![Step::Visit(self)];
        let mut out: Vec<ConcreteType> = Vec::new();
        while let Some(step) = stack.pop() {
            match step {
                Step::Visit(ConcreteType::Prop) => out.push(ConcreteType::Prop),
                Step::Visit(ConcreteType::Set) => out.push(ConcreteType::Set),
                Step::Visit(ConcreteType::Arrow(d, c)) => {
                    stack.push(Step::FinishArrow);
                    stack.push(Step::Visit(c));
                    stack.push(Step::Visit(d));
                }
                Step::FinishArrow => {
                    let c = out.pop().expect("codomain");
                    let d = out.pop().expect("domain");
                    out.push(ConcreteType::arrow(d, c));
                }
            }
        }
        out.pop().expect("root concrete type")
    }
}

impl PartialEq for ConcreteType {
    fn eq(&self, other: &Self) -> bool {
        let mut stack = vec![(self, other)];
        while let Some((l, r)) = stack.pop() {
            match (l, r) {
                (ConcreteType::Prop, ConcreteType::Prop)
                | (ConcreteType::Set, ConcreteType::Set) => {}
                (ConcreteType::Arrow(ld, lc), ConcreteType::Arrow(rd, rc)) => {
                    stack.push((lc, rc));
                    stack.push((ld, rd));
                }
                _ => return false,
            }
        }
        true
    }
}

impl Eq for ConcreteType {}

impl Ord for ConcreteType {
    fn cmp(&self, other: &Self) -> Ordering {
        let mut stack = vec![(self, other)];
        while let Some((l, r)) = stack.pop() {
            match (l, r) {
                (ConcreteType::Arrow(ld, lc), ConcreteType::Arrow(rd, rc)) => {
                    stack.push((lc, rc));
                    stack.push((ld, rd));
                }
                _ => {
                    let ord = l.tag().cmp(&r.tag());
                    if ord != Ordering::Equal {
                        return ord;
                    }
                }
            }
        }
        Ordering::Equal
    }
}

impl PartialOrd for ConcreteType {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Hash for ConcreteType {
    fn hash<H: Hasher>(&self, state: &mut H) {
        let mut stack = vec![self];
        while let Some(ty) = stack.pop() {
            ty.tag().hash(state);
            if let ConcreteType::Arrow(d, c) = ty {
                stack.push(c);
                stack.push(d);
            }
        }
    }
}

impl fmt::Debug for ConcreteType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        enum Piece<'a> {
            Type(&'a ConcreteType),
            Lit(&'static str),
        }
        let mut stack = vec![Piece::Type(self)];
        let mut remaining = MAX_DEBUG_NODES;
        while let Some(piece) = stack.pop() {
            match piece {
                Piece::Lit(s) => f.write_str(s)?,
                Piece::Type(ty) => {
                    if remaining == 0 {
                        f.write_str("<...>")?;
                        continue;
                    }
                    remaining -= 1;
                    match ty {
                        ConcreteType::Prop => f.write_str("Prop")?,
                        ConcreteType::Set => f.write_str("Set")?,
                        ConcreteType::Arrow(d, c) => {
                            stack.push(Piece::Lit(")"));
                            stack.push(Piece::Type(c));
                            stack.push(Piece::Lit(", "));
                            stack.push(Piece::Type(d));
                            stack.push(Piece::Lit("Arrow("));
                        }
                    }
                }
            }
        }
        Ok(())
    }
}

impl fmt::Display for ConcreteType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        enum Piece<'a> {
            Type(&'a ConcreteType),
            Lit(&'static str),
        }
        let mut stack = vec![Piece::Type(self)];
        let mut remaining = MAX_DEBUG_NODES;
        while let Some(piece) = stack.pop() {
            match piece {
                Piece::Lit(s) => f.write_str(s)?,
                Piece::Type(ty) => {
                    if remaining == 0 {
                        f.write_str("...")?;
                        continue;
                    }
                    remaining -= 1;
                    match ty {
                        ConcreteType::Prop => f.write_str("Prop")?,
                        ConcreteType::Set => f.write_str("Set")?,
                        ConcreteType::Arrow(d, c) => {
                            let wrap_dom = matches!(d.as_ref(), ConcreteType::Arrow(_, _));
                            stack.push(Piece::Type(c));
                            stack.push(Piece::Lit(if wrap_dom { ") -> " } else { " -> " }));
                            stack.push(Piece::Type(d));
                            if wrap_dom {
                                stack.push(Piece::Lit("("));
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// Iterative PartialEq for Expr, Chain, Formula, Term, Stmt, Proof
// ---------------------------------------------------------------------------

enum EqPair<'a> {
    Expr(&'a Expr, &'a Expr),
    Chain(&'a Chain, &'a Chain),
    Formula(&'a Formula, &'a Formula),
    Term(&'a Term, &'a Term),
    Stmt(&'a Stmt, &'a Stmt),
    Proof(&'a Proof, &'a Proof),
}

fn push_expr_slices<'a>(stack: &mut Vec<EqPair<'a>>, l: &'a [Expr], r: &'a [Expr]) -> bool {
    if l.len() != r.len() {
        return false;
    }
    for (a, b) in l.iter().zip(r.iter()).rev() {
        stack.push(EqPair::Expr(a, b));
    }
    true
}

fn push_term_slices<'a>(stack: &mut Vec<EqPair<'a>>, l: &'a [Term], r: &'a [Term]) -> bool {
    if l.len() != r.len() {
        return false;
    }
    for (a, b) in l.iter().zip(r.iter()).rev() {
        stack.push(EqPair::Term(a, b));
    }
    true
}

fn push_typed_expr_eq<'a>(
    stack: &mut Vec<EqPair<'a>>,
    l: &'a TypedExpression,
    r: &'a TypedExpression,
) -> bool {
    match (l, r) {
        (TypedExpression::Expr(a), TypedExpression::Expr(b)) => {
            stack.push(EqPair::Expr(a, b));
            true
        }
        (TypedExpression::Formula(a), TypedExpression::Formula(b)) => {
            stack.push(EqPair::Formula(a, b));
            true
        }
        _ => false,
    }
}

fn push_rel_eq<'a>(stack: &mut Vec<EqPair<'a>>, l: &'a Relation, r: &'a Relation) -> bool {
    match (l, r) {
        (Relation::Symbol(l1, s1, a1), Relation::Symbol(l2, s2, a2)) => {
            l1 == l2 && s1 == s2 && push_expr_slices(stack, a1, a2)
        }
        (Relation::Expr(l1, e1), Relation::Expr(l2, e2)) => {
            if l1 != l2 {
                return false;
            }
            stack.push(EqPair::Expr(e1, e2));
            true
        }
        _ => false,
    }
}

fn push_bound_eq<'a>(stack: &mut Vec<EqPair<'a>>, l: &'a Bound, r: &'a Bound) -> bool {
    match (l, r) {
        (Bound::Unbounded, Bound::Unbounded) => true,
        (
            Bound::Bounded {
                location: l1,
                sign: s1,
                relation: r1,
                target: t1,
            },
            Bound::Bounded {
                location: l2,
                sign: s2,
                relation: r2,
                target: t2,
            },
        ) => {
            if l1 != l2 || s1 != s2 {
                return false;
            }
            stack.push(EqPair::Expr(t1, t2));
            push_rel_eq(stack, r1, r2)
        }
        _ => false,
    }
}

fn push_struct_app_expr_eq<'a>(
    stack: &mut Vec<EqPair<'a>>,
    l: &'a StructApplication<Expr>,
    r: &'a StructApplication<Expr>,
) -> bool {
    l.phrase == r.phrase && push_expr_slices(stack, &l.arguments, &r.arguments)
}

fn push_struct_app_term_eq<'a>(
    stack: &mut Vec<EqPair<'a>>,
    l: &'a StructApplication<Term>,
    r: &'a StructApplication<Term>,
) -> bool {
    l.phrase == r.phrase && push_term_slices(stack, &l.arguments, &r.arguments)
}

fn push_struct_entries_eq<'a>(
    stack: &mut Vec<EqPair<'a>>,
    l: &'a [StructAggregateEntry],
    r: &'a [StructAggregateEntry],
) -> bool {
    if l.len() != r.len() {
        return false;
    }
    for (a, b) in l.iter().zip(r.iter()).rev() {
        match (a, b) {
            (StructAggregateEntry::Positional(e1), StructAggregateEntry::Positional(e2)) => {
                stack.push(EqPair::Expr(e1, e2));
            }
            (
                StructAggregateEntry::Named {
                    location: l1,
                    symbol: s1,
                    value: v1,
                },
                StructAggregateEntry::Named {
                    location: l2,
                    symbol: s2,
                    value: v2,
                },
            ) => {
                if l1 != l2 || s1 != s2 {
                    return false;
                }
                stack.push(EqPair::Expr(v1, v2));
            }
            _ => return false,
        }
    }
    true
}

fn push_vp_eq<'a>(stack: &mut Vec<EqPair<'a>>, l: &'a VerbPhrase, r: &'a VerbPhrase) -> bool {
    match (l, r) {
        (VerbPhrase::Verb(v1), VerbPhrase::Verb(v2))
        | (VerbPhrase::VerbNot(v1), VerbPhrase::VerbNot(v2)) => {
            v1.location == v2.location
                && v1.item == v2.item
                && push_term_slices(stack, &v1.args, &v2.args)
        }
        (VerbPhrase::Adj(a1), VerbPhrase::Adj(a2))
        | (VerbPhrase::AdjNot(a1), VerbPhrase::AdjNot(a2)) => {
            if a1.len() != a2.len() {
                return false;
            }
            for (x, y) in a1.iter().zip(a2.iter()).rev() {
                if x.location != y.location || x.item != y.item {
                    return false;
                }
                if !push_term_slices(stack, &x.args, &y.args) {
                    return false;
                }
            }
            true
        }
        _ => false,
    }
}

fn push_adj_ls_eq<'a>(stack: &mut Vec<EqPair<'a>>, l: &'a [AdjL], r: &'a [AdjL]) -> bool {
    if l.len() != r.len() {
        return false;
    }
    for (a, b) in l.iter().zip(r.iter()).rev() {
        if a.location != b.location || a.item != b.item {
            return false;
        }
        if !push_term_slices(stack, &a.args, &b.args) {
            return false;
        }
    }
    true
}

fn push_adj_rs_eq<'a>(stack: &mut Vec<EqPair<'a>>, l: &'a [AdjR], r: &'a [AdjR]) -> bool {
    if l.len() != r.len() {
        return false;
    }
    for (a, b) in l.iter().zip(r.iter()).rev() {
        match (a, b) {
            (
                AdjR::Adj {
                    location: l1,
                    item: i1,
                    args: a1,
                },
                AdjR::Adj {
                    location: l2,
                    item: i2,
                    args: a2,
                },
            ) => {
                if l1 != l2 || i1 != i2 || !push_term_slices(stack, a1, a2) {
                    return false;
                }
            }
            (AdjR::AttrThat(vp1), AdjR::AttrThat(vp2)) => {
                if !push_vp_eq(stack, vp1, vp2) {
                    return false;
                }
            }
            _ => return false,
        }
    }
    true
}

fn push_np_eq<'a>(stack: &mut Vec<EqPair<'a>>, l: &'a NounPhrase, r: &'a NounPhrase) -> bool {
    if l.noun.location != r.noun.location || l.noun.item != r.noun.item || l.names != r.names {
        return false;
    }
    match (&l.such_that, &r.such_that) {
        (None, None) => {}
        (Some(s1), Some(s2)) => stack.push(EqPair::Stmt(s1, s2)),
        _ => return false,
    }
    push_adj_rs_eq(stack, &l.right_adjs, &r.right_adjs)
        && push_bound_eq(stack, &l.bound, &r.bound)
        && push_term_slices(stack, &l.noun.args, &r.noun.args)
        && push_adj_ls_eq(stack, &l.left_adjs, &r.left_adjs)
}

fn push_snp_eq<'a>(
    stack: &mut Vec<EqPair<'a>>,
    l: &'a StructNounPhrase,
    r: &'a StructNounPhrase,
) -> bool {
    match (&l.residual, &r.residual) {
        (None, None) => {}
        (Some(s1), Some(s2)) => stack.push(EqPair::Stmt(s1, s2)),
        _ => return false,
    }
    push_adj_rs_eq(stack, &l.right_modifiers, &r.right_modifiers)
        && push_struct_app_term_eq(stack, &l.core, &r.core)
        && push_adj_ls_eq(stack, &l.left_modifiers, &r.left_modifiers)
}

fn run_eq_loop(mut stack: Vec<EqPair<'_>>) -> bool {
    while let Some(pair) = stack.pop() {
        match pair {
            EqPair::Expr(l, r) => match (l, r) {
                (Expr::Var(a), Expr::Var(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (Expr::NaturalNumeral(l1, n1), Expr::NaturalNumeral(l2, n2)) => {
                    if l1 != l2 || n1 != n2 {
                        return false;
                    }
                }
                (Expr::OpaqueInteger(l1, n1), Expr::OpaqueInteger(l2, n2)) => {
                    if l1 != l2 || n1 != n2 {
                        return false;
                    }
                }
                (Expr::TypedConstant(l1, t1, ty1), Expr::TypedConstant(l2, t2, ty2)) => {
                    if l1 != l2 || t1 != t2 || ty1 != ty2 {
                        return false;
                    }
                }
                (Expr::HigherApply(l1, f1, a1, n1), Expr::HigherApply(l2, f2, a2, n2)) => {
                    if l1 != l2
                        || n1 != n2
                        || !push_typed_expr_eq(&mut stack, a1, a2)
                        || !push_typed_expr_eq(&mut stack, f1, f2)
                    {
                        return false;
                    }
                }
                (Expr::Lambda(l1, v1, ty1, b1), Expr::Lambda(l2, v2, ty2, b2)) => {
                    if l1 != l2 || v1 != v2 || ty1 != ty2 || !push_typed_expr_eq(&mut stack, b1, b2)
                    {
                        return false;
                    }
                }
                (Expr::Select(l1, ty1, b1), Expr::Select(l2, ty2, b2)) => {
                    if l1 != l2 || ty1 != ty2 || !push_typed_expr_eq(&mut stack, b1, b2) {
                        return false;
                    }
                }
                (Expr::Op(l1, m1, a1), Expr::Op(l2, m2, a2)) => {
                    if l1 != l2 || m1 != m2 || !push_expr_slices(&mut stack, a1, a2) {
                        return false;
                    }
                }
                (Expr::StructOp(l1, s1, e1), Expr::StructOp(l2, s2, e2)) => {
                    if l1 != l2 || s1 != s2 {
                        return false;
                    }
                    match (e1, e2) {
                        (None, None) => {}
                        (Some(a), Some(b)) => stack.push(EqPair::Expr(a, b)),
                        _ => return false,
                    }
                }
                (Expr::FiniteSet(l1, a1), Expr::FiniteSet(l2, a2)) => {
                    if l1 != l2 || !push_expr_slices(&mut stack, a1, a2) {
                        return false;
                    }
                }
                (Expr::Sep(l1, v1, e1, s1), Expr::Sep(l2, v2, e2, s2)) => {
                    if l1 != l2 || v1 != v2 {
                        return false;
                    }
                    stack.push(EqPair::Stmt(s1, s2));
                    stack.push(EqPair::Expr(e1, e2));
                }
                (Expr::Replace(l1, e1, bs1, st1), Expr::Replace(l2, e2, bs2, st2)) => {
                    if l1 != l2 || bs1.len() != bs2.len() {
                        return false;
                    }
                    match (st1, st2) {
                        (None, None) => {}
                        (Some(a), Some(b)) => stack.push(EqPair::Stmt(a, b)),
                        _ => return false,
                    }
                    for ((v1, d1), (v2, d2)) in bs1.iter().zip(bs2.iter()).rev() {
                        if v1 != v2 {
                            return false;
                        }
                        stack.push(EqPair::Expr(d1, d2));
                    }
                    stack.push(EqPair::Expr(e1, e2));
                }
                (Expr::ReplacePred(l1, v1, w1, e1, s1), Expr::ReplacePred(l2, v2, w2, e2, s2)) => {
                    if l1 != l2 || v1 != v2 || w1 != w2 {
                        return false;
                    }
                    stack.push(EqPair::Stmt(s1, s2));
                    stack.push(EqPair::Expr(e1, e2));
                }
                (Expr::StructAggregate(l1, app1, es1), Expr::StructAggregate(l2, app2, es2)) => {
                    if l1 != l2 {
                        return false;
                    }
                    if !push_struct_entries_eq(&mut stack, es1, es2) {
                        return false;
                    }
                    match (app1, app2) {
                        (None, None) => {}
                        (Some(a), Some(b)) => {
                            if !push_struct_app_expr_eq(&mut stack, a, b) {
                                return false;
                            }
                        }
                        _ => return false,
                    }
                }
                (Expr::StructReduct(l1, app1, e1), Expr::StructReduct(l2, app2, e2)) => {
                    if l1 != l2 || !push_struct_app_expr_eq(&mut stack, app1, app2) {
                        return false;
                    }
                    stack.push(EqPair::Expr(e1, e2));
                }
                (
                    Expr::StructReconstruction(l1, app1, e1, es1),
                    Expr::StructReconstruction(l2, app2, e2, es2),
                ) => {
                    if l1 != l2
                        || !push_struct_entries_eq(&mut stack, es1, es2)
                        || !push_struct_app_expr_eq(&mut stack, app1, app2)
                    {
                        return false;
                    }
                    stack.push(EqPair::Expr(e1, e2));
                }
                _ => return false,
            },
            EqPair::Chain(l, r) => match (l, r) {
                (
                    Chain::Base {
                        lhs: l1,
                        sign: s1,
                        relation: r1,
                        rhs: rh1,
                    },
                    Chain::Base {
                        lhs: l2,
                        sign: s2,
                        relation: r2,
                        rhs: rh2,
                    },
                ) => {
                    if s1 != s2
                        || !push_expr_slices(&mut stack, rh1, rh2)
                        || !push_rel_eq(&mut stack, r1, r2)
                        || !push_expr_slices(&mut stack, l1, l2)
                    {
                        return false;
                    }
                }
                (
                    Chain::Cons {
                        lhs: l1,
                        sign: s1,
                        relation: r1,
                        rest: rs1,
                    },
                    Chain::Cons {
                        lhs: l2,
                        sign: s2,
                        relation: r2,
                        rest: rs2,
                    },
                ) => {
                    if s1 != s2 {
                        return false;
                    }
                    stack.push(EqPair::Chain(rs1, rs2));
                    if !push_rel_eq(&mut stack, r1, r2) || !push_expr_slices(&mut stack, l1, l2) {
                        return false;
                    }
                }
                _ => return false,
            },
            EqPair::Formula(l, r) => match (l, r) {
                (Formula::Chain(a), Formula::Chain(b)) => stack.push(EqPair::Chain(a, b)),
                (Formula::SetMap(l1, m1, f1, d1, c1), Formula::SetMap(l2, m2, f2, d2, c2)) => {
                    if l1 != l2 || m1 != m2 {
                        return false;
                    }
                    stack.push(EqPair::Expr(c1, c2));
                    stack.push(EqPair::Expr(d1, d2));
                    stack.push(EqPair::Expr(f1, f2));
                }
                (Formula::Expression(a), Formula::Expression(b)) => stack.push(EqPair::Expr(a, b)),
                (Formula::Predicate(l1, p1, m1, a1), Formula::Predicate(l2, p2, m2, a2)) => {
                    if l1 != l2 || p1 != p2 || m1 != m2 || !push_expr_slices(&mut stack, a1, a2) {
                        return false;
                    }
                }
                (Formula::Connected(l1, c1, a1, b1), Formula::Connected(l2, c2, a2, b2)) => {
                    if l1 != l2 || c1 != c2 {
                        return false;
                    }
                    stack.push(EqPair::Formula(b1, b2));
                    stack.push(EqPair::Formula(a1, a2));
                }
                (Formula::Neg(l1, p1), Formula::Neg(l2, p2)) => {
                    if l1 != l2 {
                        return false;
                    }
                    stack.push(EqPair::Formula(p1, p2));
                }
                (
                    Formula::Quantified(l1, q1, v1, b1, f1),
                    Formula::Quantified(l2, q2, v2, b2, f2),
                ) => {
                    if l1 != l2 || q1 != q2 || v1 != v2 || !push_bound_eq(&mut stack, b1, b2) {
                        return false;
                    }
                    stack.push(EqPair::Formula(f1, f2));
                }
                (
                    Formula::TypedQuantified(l1, q1, v1, ty1, f1),
                    Formula::TypedQuantified(l2, q2, v2, ty2, f2),
                ) => {
                    if l1 != l2 || q1 != q2 || v1 != v2 || ty1 != ty2 {
                        return false;
                    }
                    stack.push(EqPair::Formula(f1, f2));
                }
                (Formula::Constant(l1, c1), Formula::Constant(l2, c2)) => {
                    if l1 != l2 || c1 != c2 {
                        return false;
                    }
                }
                _ => return false,
            },
            EqPair::Term(l, r) => match (l, r) {
                (Term::Expr(a), Term::Expr(b)) => stack.push(EqPair::Expr(a, b)),
                (Term::Fun(f1), Term::Fun(f2)) => {
                    if f1.location != f2.location
                        || f1.phrase != f2.phrase
                        || !push_term_slices(&mut stack, &f1.args, &f2.args)
                    {
                        return false;
                    }
                }
                (Term::Iota(l1, v1, s1), Term::Iota(l2, v2, s2)) => {
                    if l1 != l2 || v1 != v2 {
                        return false;
                    }
                    stack.push(EqPair::Stmt(s1, s2));
                }
                (Term::Quantified(q1, l1, np1), Term::Quantified(q2, l2, np2)) => {
                    if q1 != q2 || l1 != l2 || !push_np_eq(&mut stack, np1, np2) {
                        return false;
                    }
                }
                _ => return false,
            },
            EqPair::Stmt(l, r) => match (l, r) {
                (Stmt::Formula(a), Stmt::Formula(b)) => stack.push(EqPair::Formula(a, b)),
                (
                    Stmt::VerbPhrase { args: a1, verb: v1 },
                    Stmt::VerbPhrase { args: a2, verb: v2 },
                ) => {
                    if !push_vp_eq(&mut stack, v1, v2) || !push_term_slices(&mut stack, a1, a2) {
                        return false;
                    }
                }
                (
                    Stmt::Noun {
                        polarity: p1,
                        args: a1,
                        noun: n1,
                    },
                    Stmt::Noun {
                        polarity: p2,
                        args: a2,
                        noun: n2,
                    },
                ) => {
                    if p1 != p2
                        || !push_np_eq(&mut stack, n1, n2)
                        || !push_term_slices(&mut stack, a1, a2)
                    {
                        return false;
                    }
                }
                (Stmt::Struct(t1, snp1), Stmt::Struct(t2, snp2)) => {
                    if !push_snp_eq(&mut stack, snp1, snp2) {
                        return false;
                    }
                    stack.push(EqPair::Term(t1, t2));
                }
                (Stmt::ExactStruct(t1, app1), Stmt::ExactStruct(t2, app2)) => {
                    if !push_struct_app_term_eq(&mut stack, app1, app2) {
                        return false;
                    }
                    stack.push(EqPair::Term(t1, t2));
                }
                (Stmt::Neg(l1, s1), Stmt::Neg(l2, s2)) => {
                    if l1 != l2 {
                        return false;
                    }
                    stack.push(EqPair::Stmt(s1, s2));
                }
                (Stmt::Exists(l1, np1), Stmt::Exists(l2, np2)) => {
                    if l1 != l2 || !push_np_eq(&mut stack, np1, np2) {
                        return false;
                    }
                }
                (
                    Stmt::Connected {
                        connective: c1,
                        location: l1,
                        left: a1,
                        right: b1,
                    },
                    Stmt::Connected {
                        connective: c2,
                        location: l2,
                        left: a2,
                        right: b2,
                    },
                ) => {
                    if c1 != c2 || l1 != l2 {
                        return false;
                    }
                    stack.push(EqPair::Stmt(b1, b2));
                    stack.push(EqPair::Stmt(a1, a2));
                }
                (
                    Stmt::QuantPhrase {
                        location: l1,
                        phrase: p1,
                        body: b1,
                    },
                    Stmt::QuantPhrase {
                        location: l2,
                        phrase: p2,
                        body: b2,
                    },
                ) => {
                    if l1 != l2
                        || p1.quantifier != p2.quantifier
                        || !push_np_eq(&mut stack, &p1.noun_phrase, &p2.noun_phrase)
                    {
                        return false;
                    }
                    stack.push(EqPair::Stmt(b1, b2));
                }
                (
                    Stmt::SymbolicQuantified {
                        location: l1,
                        quantifier: q1,
                        vars: v1,
                        bound: b1,
                        such_that: st1,
                        body: bd1,
                    },
                    Stmt::SymbolicQuantified {
                        location: l2,
                        quantifier: q2,
                        vars: v2,
                        bound: b2,
                        such_that: st2,
                        body: bd2,
                    },
                ) => {
                    if l1 != l2 || q1 != q2 || v1 != v2 || !push_bound_eq(&mut stack, b1, b2) {
                        return false;
                    }
                    stack.push(EqPair::Stmt(bd1, bd2));
                    match (st1, st2) {
                        (None, None) => {}
                        (Some(a), Some(b)) => stack.push(EqPair::Stmt(a, b)),
                        _ => return false,
                    }
                }
                _ => return false,
            },
            EqPair::Proof(l, r) => match (l, r) {
                (Proof::Omitted(l1), Proof::Omitted(l2)) => {
                    if l1 != l2 {
                        return false;
                    }
                }
                (Proof::QedEnd(e1, j1), Proof::QedEnd(e2, j2)) => {
                    if j1 != j2 {
                        return false;
                    }
                    match (e1, e2) {
                        (ProofEnd::Ordinary(l1), ProofEnd::Ordinary(l2)) => {
                            if l1 != l2 {
                                return false;
                            }
                        }
                        (ProofEnd::Witness(l1, ws1), ProofEnd::Witness(l2, ws2)) => {
                            if l1 != l2 || ws1.len() != ws2.len() {
                                return false;
                            }
                            for (a, b) in ws1.iter().zip(ws2.iter()).rev() {
                                if !push_typed_expr_eq(&mut stack, a, b) {
                                    return false;
                                }
                            }
                        }
                        _ => return false,
                    }
                }
                (Proof::Contradiction(l1, j1), Proof::Contradiction(l2, j2)) => {
                    if l1 != l2 || j1 != j2 {
                        return false;
                    }
                }
                (Proof::ByCase(l1, cs1), Proof::ByCase(l2, cs2)) => {
                    if l1 != l2 || cs1.len() != cs2.len() {
                        return false;
                    }
                    for (a, b) in cs1.iter().zip(cs2.iter()).rev() {
                        stack.push(EqPair::Proof(&a.proof, &b.proof));
                        stack.push(EqPair::Stmt(&a.case_of, &b.case_of));
                    }
                }
                (Proof::ByContradiction(l1, p1), Proof::ByContradiction(l2, p2))
                | (Proof::ByOrdInduction(l1, p1), Proof::ByOrdInduction(l2, p2)) => {
                    if l1 != l2 {
                        return false;
                    }
                    stack.push(EqPair::Proof(p1, p2));
                }
                (Proof::BySetInduction(l1, t1, p1), Proof::BySetInduction(l2, t2, p2)) => {
                    if l1 != l2 {
                        return false;
                    }
                    stack.push(EqPair::Proof(p1, p2));
                    match (t1, t2) {
                        (None, None) => {}
                        (Some(a), Some(b)) => stack.push(EqPair::Term(a, b)),
                        _ => return false,
                    }
                }
                (
                    Proof::ByStructuralInduction(l1, v1, cs1),
                    Proof::ByStructuralInduction(l2, v2, cs2),
                ) => {
                    if l1 != l2 || v1 != v2 || cs1.len() != cs2.len() {
                        return false;
                    }
                    for (a, b) in cs1.iter().zip(cs2.iter()).rev() {
                        if a.location != b.location || a.name != b.name {
                            return false;
                        }
                        stack.push(EqPair::Proof(&a.proof, &b.proof));
                    }
                }
                (Proof::Assume(l1, s1, p1), Proof::Assume(l2, s2, p2)) => {
                    if l1 != l2 {
                        return false;
                    }
                    stack.push(EqPair::Proof(p1, p2));
                    stack.push(EqPair::Stmt(s1, s2));
                }
                (Proof::Fix(l1, bs1, st1, p1), Proof::Fix(l2, bs2, st2, p2)) => {
                    if l1 != l2 || bs1.len() != bs2.len() {
                        return false;
                    }
                    stack.push(EqPair::Proof(p1, p2));
                    match (st1, st2) {
                        (None, None) => {}
                        (Some(a), Some(b)) => stack.push(EqPair::Stmt(a, b)),
                        _ => return false,
                    }
                    for (a, b) in bs1.iter().zip(bs2.iter()).rev() {
                        match (a, b) {
                            (FixBinder::Symbolic(v1, bd1), FixBinder::Symbolic(v2, bd2)) => {
                                if v1 != v2 || !push_bound_eq(&mut stack, bd1, bd2) {
                                    return false;
                                }
                            }
                            (FixBinder::Typed(v1, ty1), FixBinder::Typed(v2, ty2)) => {
                                if v1 != v2 || ty1 != ty2 {
                                    return false;
                                }
                            }
                            _ => return false,
                        }
                    }
                }
                (Proof::Calc(l1, q1, c1, p1), Proof::Calc(l2, q2, c2, p2)) => {
                    if l1 != l2 {
                        return false;
                    }
                    stack.push(EqPair::Proof(p1, p2));
                    match (q1, q2) {
                        (None, None) => {}
                        (Some(a), Some(b)) => {
                            if a.vars != b.vars || !push_bound_eq(&mut stack, &a.bound, &b.bound) {
                                return false;
                            }
                            match (&a.such_that, &b.such_that) {
                                (None, None) => {}
                                (Some(s1), Some(s2)) => stack.push(EqPair::Stmt(s1, s2)),
                                _ => return false,
                            }
                        }
                        _ => return false,
                    }
                    match (c1, c2) {
                        (
                            Calc::RelationCalculation(e1, ls1),
                            Calc::RelationCalculation(e2, ls2),
                        ) => {
                            if ls1.len() != ls2.len() {
                                return false;
                            }
                            for (a, b) in ls1.iter().zip(ls2.iter()).rev() {
                                if a.sign != b.sign
                                    || a.justification != b.justification
                                    || !push_rel_eq(&mut stack, &a.relation, &b.relation)
                                {
                                    return false;
                                }
                                stack.push(EqPair::Expr(&a.rhs, &b.rhs));
                            }
                            stack.push(EqPair::Expr(e1, e2));
                        }
                        (Calc::Biconditionals(f1, rs1), Calc::Biconditionals(f2, rs2)) => {
                            if rs1.len() != rs2.len() {
                                return false;
                            }
                            for ((fa, ja), (fb, jb)) in rs1.iter().zip(rs2.iter()).rev() {
                                if ja != jb {
                                    return false;
                                }
                                stack.push(EqPair::Formula(fa, fb));
                            }
                            stack.push(EqPair::Formula(f1, f2));
                        }
                        _ => return false,
                    }
                }
                (
                    Proof::TakeVar(l1, v1, b1, s1, j1, p1),
                    Proof::TakeVar(l2, v2, b2, s2, j2, p2),
                ) => {
                    if l1 != l2 || v1 != v2 || j1 != j2 || !push_bound_eq(&mut stack, b1, b2) {
                        return false;
                    }
                    stack.push(EqPair::Proof(p1, p2));
                    stack.push(EqPair::Stmt(s1, s2));
                }
                (
                    Proof::TakeTyped(l1, v1, ty1, s1, j1, p1),
                    Proof::TakeTyped(l2, v2, ty2, s2, j2, p2),
                ) => {
                    if l1 != l2 || v1 != v2 || ty1 != ty2 || j1 != j2 {
                        return false;
                    }
                    stack.push(EqPair::Proof(p1, p2));
                    stack.push(EqPair::Stmt(s1, s2));
                }
                (Proof::TakeNoun(l1, np1, j1, p1), Proof::TakeNoun(l2, np2, j2, p2)) => {
                    if l1 != l2 || j1 != j2 || !push_np_eq(&mut stack, np1, np2) {
                        return false;
                    }
                    stack.push(EqPair::Proof(p1, p2));
                }
                (Proof::Have(l1, s1, j1, p1), Proof::Have(l2, s2, j2, p2))
                | (Proof::Suffices(l1, s1, j1, p1), Proof::Suffices(l2, s2, j2, p2)) => {
                    if l1 != l2 || j1 != j2 {
                        return false;
                    }
                    stack.push(EqPair::Proof(p1, p2));
                    stack.push(EqPair::Stmt(s1, s2));
                }
                (
                    Proof::Since(l1, s1, j1, l1b, s1b, j1b, p1),
                    Proof::Since(l2, s2, j2, l2b, s2b, j2b, p2),
                ) => {
                    if l1 != l2 || j1 != j2 || l1b != l2b || j1b != j2b {
                        return false;
                    }
                    stack.push(EqPair::Proof(p1, p2));
                    stack.push(EqPair::Stmt(s1b, s2b));
                    stack.push(EqPair::Stmt(s1, s2));
                }
                (Proof::Subclaim(l1, s1, p1a, p1b), Proof::Subclaim(l2, s2, p2a, p2b)) => {
                    if l1 != l2 {
                        return false;
                    }
                    stack.push(EqPair::Proof(p1b, p2b));
                    stack.push(EqPair::Proof(p1a, p2a));
                    stack.push(EqPair::Stmt(s1, s2));
                }
                (Proof::Define(l1, v1, e1, p1), Proof::Define(l2, v2, e2, p2)) => {
                    if l1 != l2 || v1 != v2 {
                        return false;
                    }
                    stack.push(EqPair::Proof(p1, p2));
                    stack.push(EqPair::Expr(e1, e2));
                }
                (
                    Proof::DefineTyped(l1, v1, ty1, te1, p1),
                    Proof::DefineTyped(l2, v2, ty2, te2, p2),
                ) => {
                    if l1 != l2
                        || v1 != v2
                        || ty1 != ty2
                        || !push_typed_expr_eq(&mut stack, te1, te2)
                    {
                        return false;
                    }
                    stack.push(EqPair::Proof(p1, p2));
                }
                (
                    Proof::DefineFunction(l1, f1, x1, d1, y1, b1, p1),
                    Proof::DefineFunction(l2, f2, x2, d2, y2, b2, p2),
                ) => {
                    if l1 != l2 || f1 != f2 || x1 != x2 || y1 != y2 {
                        return false;
                    }
                    stack.push(EqPair::Proof(p1, p2));
                    stack.push(EqPair::Expr(b1, b2));
                    stack.push(EqPair::Expr(d1, d2));
                }
                (
                    Proof::DefineFunctionLocal(l1, f1, x1, d1, y1, z1, br1, p1),
                    Proof::DefineFunctionLocal(l2, f2, x2, d2, y2, z2, br2, p2),
                ) => {
                    if l1 != l2
                        || f1 != f2
                        || x1 != x2
                        || y1 != y2
                        || z1 != z2
                        || br1.len() != br2.len()
                    {
                        return false;
                    }
                    stack.push(EqPair::Proof(p1, p2));
                    for ((ea, fa), (eb, fb)) in br1.iter().zip(br2.iter()).rev() {
                        stack.push(EqPair::Formula(fa, fb));
                        stack.push(EqPair::Expr(ea, eb));
                    }
                    stack.push(EqPair::Expr(d1, d2));
                }
                _ => return false,
            },
        }
    }
    true
}

impl PartialEq for Expr {
    fn eq(&self, other: &Self) -> bool {
        run_eq_loop(vec![EqPair::Expr(self, other)])
    }
}
impl Eq for Expr {}

impl PartialEq for Chain {
    fn eq(&self, other: &Self) -> bool {
        run_eq_loop(vec![EqPair::Chain(self, other)])
    }
}
impl Eq for Chain {}

impl PartialEq for Formula {
    fn eq(&self, other: &Self) -> bool {
        run_eq_loop(vec![EqPair::Formula(self, other)])
    }
}
impl Eq for Formula {}

impl PartialEq for Term {
    fn eq(&self, other: &Self) -> bool {
        run_eq_loop(vec![EqPair::Term(self, other)])
    }
}
impl Eq for Term {}

impl PartialEq for Stmt {
    fn eq(&self, other: &Self) -> bool {
        run_eq_loop(vec![EqPair::Stmt(self, other)])
    }
}
impl Eq for Stmt {}

impl PartialEq for Proof {
    fn eq(&self, other: &Self) -> bool {
        run_eq_loop(vec![EqPair::Proof(self, other)])
    }
}
impl Eq for Proof {}

// ---------------------------------------------------------------------------
// Iterative Clone for Expr, Chain, Formula, Term, Stmt, Proof
// ---------------------------------------------------------------------------

enum StructEntryMeta {
    Positional,
    Named(Location, StructSymbol),
}

enum AdjRMeta {
    Adj(Location, crate::abstract_ast::AdjectiveLexicalItem, usize),
    AttrThat,
}

enum VerbPhraseMeta {
    Verb(Location, crate::abstract_ast::VerbLexicalItem, usize),
    VerbNot(Location, crate::abstract_ast::VerbLexicalItem, usize),
    Adj(Vec<(Location, crate::abstract_ast::AdjectiveLexicalItem, usize)>),
    AdjNot(Vec<(Location, crate::abstract_ast::AdjectiveLexicalItem, usize)>),
}

enum FixBinderMeta {
    Symbolic(Vec<VarSymbol>),
    Typed(Vec<VarSymbol>, ConcreteType),
}

enum CloneTask<'a> {
    Expr(&'a Expr),
    Chain(&'a Chain),
    Formula(&'a Formula),
    Term(&'a Term),
    Stmt(&'a Stmt),
    Proof(&'a Proof),
    TypedExpr(&'a TypedExpression),
    Rel(&'a Relation),
    Bound(&'a Bound),
    VerbPhrase(&'a VerbPhrase),
    NounPhrase(&'a NounPhrase),
    StructNounPhrase(&'a StructNounPhrase),

    FinishTypedExprExpr,
    FinishTypedExprFormula,
    FinishRelSymbol(Location, RelationSymbol, usize),
    FinishRelExpr(Location),
    FinishBoundBounded(Location, Sign),
    FinishVerbPhrase(VerbPhraseMeta),
    FinishNounPhrase {
        left_meta: Vec<(Location, crate::abstract_ast::AdjectiveLexicalItem, usize)>,
        noun_loc: Location,
        noun_item: LexicalItemSgPl,
        noun_args: usize,
        names: Vec<VarSymbol>,
        right_meta: Vec<AdjRMeta>,
        has_such_that: bool,
    },
    FinishStructNounPhrase {
        left_meta: Vec<(Location, crate::abstract_ast::AdjectiveLexicalItem, usize)>,
        core_phrase: LexicalItemSgPl,
        core_args: usize,
        right_meta: Vec<AdjRMeta>,
        has_residual: bool,
    },

    FinishExprHigherApply(Location, Option<Box<crate::abstract_ast::BindingNotation>>),
    FinishExprLambda(Location, Vec<VarSymbol>, ConcreteType),
    FinishExprSelect(Location, Option<ConcreteType>),
    FinishExprOp(Location, MixfixItem, usize),
    FinishExprStructOpSome(Location, StructSymbol),
    FinishExprFiniteSet(Location, usize),
    FinishExprSep(Location, VarSymbol),
    FinishExprReplace(Location, Vec<VarSymbol>, bool),
    FinishExprReplacePred(Location, VarSymbol, VarSymbol),
    FinishExprStructAggregate(
        Location,
        Option<(LexicalItemSgPl, usize)>,
        Vec<StructEntryMeta>,
    ),
    FinishExprStructReduct(Location, LexicalItemSgPl, usize),
    FinishExprStructReconstruction(Location, LexicalItemSgPl, usize, Vec<StructEntryMeta>),

    FinishChainBase(usize, Sign, usize),
    FinishChainCons(usize, Sign),

    FinishFormulaChain,
    FinishFormulaSetMap(Location, Option<crate::abstract_ast::Marker>),
    FinishFormulaExpression,
    FinishFormulaPredicate(
        Location,
        PrefixPredicate,
        crate::abstract_ast::Marker,
        usize,
    ),
    FinishFormulaConnected(Location, Connective),
    FinishFormulaNeg(Location),
    FinishFormulaQuantified(Location, Quantifier, Vec<VarSymbol>),
    FinishFormulaTypedQuantified(Location, Quantifier, Vec<VarSymbol>, ConcreteType),

    FinishTermExpr,
    FinishTermFun(Location, LexicalItemSgPl, usize),
    FinishTermIota(Location, VarSymbol),
    FinishTermQuantified(Quantifier, Location),

    FinishStmtFormula,
    FinishStmtVerbPhrase(usize),
    FinishStmtNoun(Sign, usize),
    FinishStmtStruct,
    FinishStmtExactStruct(LexicalItemSgPl, usize),
    FinishStmtNeg(Location),
    FinishStmtExists(Location),
    FinishStmtConnected(Connective, Option<Location>),
    FinishStmtQuantPhrase(Location, Quantifier),
    FinishStmtSymbolicQuantified(Location, Quantifier, Vec<VarSymbol>, bool),

    FinishProofQedWitness(Location, Justification, usize),
    FinishProofByCase(Location, usize),
    FinishProofByContradiction(Location),
    FinishProofBySetInduction(Location, bool),
    FinishProofByOrdInduction(Location),
    FinishProofByStructuralInduction(Location, VarSymbol, Vec<(Location, String)>),
    FinishProofAssume(Location),
    FinishProofFix(Location, Vec<FixBinderMeta>, bool),
    FinishProofCalcRel(
        Location,
        Option<(Vec<VarSymbol>, bool)>,
        Vec<(Sign, Justification)>,
    ),
    FinishProofCalcBicon(Location, Option<(Vec<VarSymbol>, bool)>, Vec<Justification>),
    FinishProofTakeVar(Location, Vec<VarSymbol>, Justification),
    FinishProofTakeTyped(Location, Vec<VarSymbol>, ConcreteType, Justification),
    FinishProofTakeNoun(Location, Justification),
    FinishProofHave(Location, Justification),
    FinishProofSince(Location, Justification, Location, Justification),
    FinishProofSuffices(Location, Justification),
    FinishProofSubclaim(Location),
    FinishProofDefine(Location, VarSymbol),
    FinishProofDefineTyped(Location, VarSymbol, ConcreteType),
    FinishProofDefineFunction(Location, VarSymbol, VarSymbol, VarSymbol),
    FinishProofDefineFunctionLocal(Location, VarSymbol, VarSymbol, VarSymbol, VarSymbol, usize),
}

#[derive(Default)]
struct CloneStacks {
    exprs: Vec<Expr>,
    chains: Vec<Chain>,
    formulas: Vec<Formula>,
    terms: Vec<Term>,
    stmts: Vec<Stmt>,
    proofs: Vec<Proof>,
    typed_exprs: Vec<TypedExpression>,
    rels: Vec<Relation>,
    bounds: Vec<Bound>,
    vps: Vec<VerbPhrase>,
    nps: Vec<NounPhrase>,
    snps: Vec<StructNounPhrase>,
}

fn push_struct_entries<'a>(
    tasks: &mut Vec<CloneTask<'a>>,
    entries: &'a [StructAggregateEntry],
) -> Vec<StructEntryMeta> {
    let mut meta = Vec::with_capacity(entries.len());
    for entry in entries {
        match entry {
            StructAggregateEntry::Positional(_) => meta.push(StructEntryMeta::Positional),
            StructAggregateEntry::Named {
                location, symbol, ..
            } => meta.push(StructEntryMeta::Named(location.clone(), symbol.clone())),
        }
    }
    for entry in entries.iter().rev() {
        match entry {
            StructAggregateEntry::Positional(e) => tasks.push(CloneTask::Expr(e)),
            StructAggregateEntry::Named { value, .. } => tasks.push(CloneTask::Expr(value)),
        }
    }
    meta
}

fn pop_struct_entries(
    exprs: &mut Vec<Expr>,
    meta: Vec<StructEntryMeta>,
) -> Vec<StructAggregateEntry> {
    let n = meta.len();
    let vals = exprs.split_off(exprs.len() - n);
    meta.into_iter()
        .zip(vals)
        .map(|(m, value)| match m {
            StructEntryMeta::Positional => StructAggregateEntry::Positional(value),
            StructEntryMeta::Named(location, symbol) => StructAggregateEntry::Named {
                location,
                symbol,
                value,
            },
        })
        .collect()
}

fn run_clone_loop(mut tasks: Vec<CloneTask<'_>>) -> CloneStacks {
    let mut st = CloneStacks::default();
    while let Some(task) = tasks.pop() {
        match task {
            CloneTask::TypedExpr(te) => match te {
                TypedExpression::Expr(e) => {
                    tasks.push(CloneTask::FinishTypedExprExpr);
                    tasks.push(CloneTask::Expr(e));
                }
                TypedExpression::Formula(f) => {
                    tasks.push(CloneTask::FinishTypedExprFormula);
                    tasks.push(CloneTask::Formula(f));
                }
            },
            CloneTask::FinishTypedExprExpr => {
                let e = st.exprs.pop().expect("typed expr");
                st.typed_exprs.push(TypedExpression::Expr(Box::new(e)));
            }
            CloneTask::FinishTypedExprFormula => {
                let f = st.formulas.pop().expect("typed formula");
                st.typed_exprs.push(TypedExpression::Formula(Box::new(f)));
            }
            CloneTask::Rel(rel) => match rel {
                Relation::Symbol(loc, sym, args) => {
                    tasks.push(CloneTask::FinishRelSymbol(
                        loc.clone(),
                        sym.clone(),
                        args.len(),
                    ));
                    for a in args.iter().rev() {
                        tasks.push(CloneTask::Expr(a));
                    }
                }
                Relation::Expr(loc, e) => {
                    tasks.push(CloneTask::FinishRelExpr(loc.clone()));
                    tasks.push(CloneTask::Expr(e));
                }
            },
            CloneTask::FinishRelSymbol(loc, sym, n) => {
                let args = st.exprs.split_off(st.exprs.len() - n);
                st.rels.push(Relation::Symbol(loc, sym, args));
            }
            CloneTask::FinishRelExpr(loc) => {
                let e = st.exprs.pop().expect("rel expr");
                st.rels.push(Relation::Expr(loc, Box::new(e)));
            }
            CloneTask::Bound(b) => match b {
                Bound::Unbounded => st.bounds.push(Bound::Unbounded),
                Bound::Bounded {
                    location,
                    sign,
                    relation,
                    target,
                } => {
                    tasks.push(CloneTask::FinishBoundBounded(location.clone(), *sign));
                    tasks.push(CloneTask::Expr(target));
                    tasks.push(CloneTask::Rel(relation));
                }
            },
            CloneTask::FinishBoundBounded(location, sign) => {
                let target = Box::new(st.exprs.pop().expect("bound target"));
                let relation = st.rels.pop().expect("bound rel");
                st.bounds.push(Bound::Bounded {
                    location,
                    sign,
                    relation,
                    target,
                });
            }
            CloneTask::VerbPhrase(vp) => match vp {
                VerbPhrase::Verb(v) => {
                    tasks.push(CloneTask::FinishVerbPhrase(VerbPhraseMeta::Verb(
                        v.location.clone(),
                        v.item.clone(),
                        v.args.len(),
                    )));
                    for a in v.args.iter().rev() {
                        tasks.push(CloneTask::Term(a));
                    }
                }
                VerbPhrase::VerbNot(v) => {
                    tasks.push(CloneTask::FinishVerbPhrase(VerbPhraseMeta::VerbNot(
                        v.location.clone(),
                        v.item.clone(),
                        v.args.len(),
                    )));
                    for a in v.args.iter().rev() {
                        tasks.push(CloneTask::Term(a));
                    }
                }
                VerbPhrase::Adj(adjs) => {
                    let meta = adjs
                        .iter()
                        .map(|a| (a.location.clone(), a.item.clone(), a.args.len()))
                        .collect();
                    tasks.push(CloneTask::FinishVerbPhrase(VerbPhraseMeta::Adj(meta)));
                    for a in adjs.iter().rev() {
                        for t in a.args.iter().rev() {
                            tasks.push(CloneTask::Term(t));
                        }
                    }
                }
                VerbPhrase::AdjNot(adjs) => {
                    let meta = adjs
                        .iter()
                        .map(|a| (a.location.clone(), a.item.clone(), a.args.len()))
                        .collect();
                    tasks.push(CloneTask::FinishVerbPhrase(VerbPhraseMeta::AdjNot(meta)));
                    for a in adjs.iter().rev() {
                        for t in a.args.iter().rev() {
                            tasks.push(CloneTask::Term(t));
                        }
                    }
                }
            },
            CloneTask::FinishVerbPhrase(meta) => match meta {
                VerbPhraseMeta::Verb(location, item, n) => {
                    let args = st.terms.split_off(st.terms.len() - n);
                    st.vps.push(VerbPhrase::Verb(Verb {
                        location,
                        item,
                        args,
                    }));
                }
                VerbPhraseMeta::VerbNot(location, item, n) => {
                    let args = st.terms.split_off(st.terms.len() - n);
                    st.vps.push(VerbPhrase::VerbNot(Verb {
                        location,
                        item,
                        args,
                    }));
                }
                VerbPhraseMeta::Adj(metas) => {
                    let total: usize = metas.iter().map(|(_, _, n)| *n).sum();
                    let mut flat = st.terms.split_off(st.terms.len() - total).into_iter();
                    let adjs = metas
                        .into_iter()
                        .map(|(location, item, n)| Adj {
                            location,
                            item,
                            args: flat.by_ref().take(n).collect(),
                        })
                        .collect();
                    st.vps.push(VerbPhrase::Adj(adjs));
                }
                VerbPhraseMeta::AdjNot(metas) => {
                    let total: usize = metas.iter().map(|(_, _, n)| *n).sum();
                    let mut flat = st.terms.split_off(st.terms.len() - total).into_iter();
                    let adjs = metas
                        .into_iter()
                        .map(|(location, item, n)| Adj {
                            location,
                            item,
                            args: flat.by_ref().take(n).collect(),
                        })
                        .collect();
                    st.vps.push(VerbPhrase::AdjNot(adjs));
                }
            },
            CloneTask::NounPhrase(np) => {
                let left_meta: Vec<_> = np
                    .left_adjs
                    .iter()
                    .map(|a| (a.location.clone(), a.item.clone(), a.args.len()))
                    .collect();
                let right_meta: Vec<_> = np
                    .right_adjs
                    .iter()
                    .map(|r| match r {
                        AdjR::Adj {
                            location,
                            item,
                            args,
                        } => AdjRMeta::Adj(location.clone(), item.clone(), args.len()),
                        AdjR::AttrThat(_) => AdjRMeta::AttrThat,
                    })
                    .collect();
                tasks.push(CloneTask::FinishNounPhrase {
                    left_meta,
                    noun_loc: np.noun.location.clone(),
                    noun_item: np.noun.item.clone(),
                    noun_args: np.noun.args.len(),
                    names: np.names.clone(),
                    right_meta,
                    has_such_that: np.such_that.is_some(),
                });
                if let Some(st_box) = &np.such_that {
                    tasks.push(CloneTask::Stmt(st_box));
                }
                for r in np.right_adjs.iter().rev() {
                    match r {
                        AdjR::Adj { args, .. } => {
                            for t in args.iter().rev() {
                                tasks.push(CloneTask::Term(t));
                            }
                        }
                        AdjR::AttrThat(vp) => tasks.push(CloneTask::VerbPhrase(vp)),
                    }
                }
                tasks.push(CloneTask::Bound(&np.bound));
                for t in np.noun.args.iter().rev() {
                    tasks.push(CloneTask::Term(t));
                }
                for a in np.left_adjs.iter().rev() {
                    for t in a.args.iter().rev() {
                        tasks.push(CloneTask::Term(t));
                    }
                }
            }
            CloneTask::FinishNounPhrase {
                left_meta,
                noun_loc,
                noun_item,
                noun_args,
                names,
                right_meta,
                has_such_that,
            } => {
                let such_that = if has_such_that {
                    Some(Box::new(st.stmts.pop().expect("np such_that")))
                } else {
                    None
                };
                let bound = st.bounds.pop().expect("np bound");
                let right_term_total: usize = right_meta
                    .iter()
                    .map(|m| match m {
                        AdjRMeta::Adj(_, _, n) => *n,
                        AdjRMeta::AttrThat => 0,
                    })
                    .sum();
                let right_vp_total = right_meta
                    .iter()
                    .filter(|m| matches!(m, AdjRMeta::AttrThat))
                    .count();
                let left_term_total: usize = left_meta.iter().map(|(_, _, n)| *n).sum();
                let mut right_terms = st
                    .terms
                    .split_off(st.terms.len() - right_term_total)
                    .into_iter();
                let mut right_vps = st.vps.split_off(st.vps.len() - right_vp_total).into_iter();
                let right_adjs = right_meta
                    .into_iter()
                    .map(|m| match m {
                        AdjRMeta::Adj(location, item, n) => AdjR::Adj {
                            location,
                            item,
                            args: right_terms.by_ref().take(n).collect(),
                        },
                        AdjRMeta::AttrThat => {
                            AdjR::AttrThat(Box::new(right_vps.next().expect("attr that vp")))
                        }
                    })
                    .collect();
                let n_args = st.terms.split_off(st.terms.len() - noun_args);
                let mut left_terms = st
                    .terms
                    .split_off(st.terms.len() - left_term_total)
                    .into_iter();
                let left_adjs = left_meta
                    .into_iter()
                    .map(|(location, item, n)| AdjL {
                        location,
                        item,
                        args: left_terms.by_ref().take(n).collect(),
                    })
                    .collect();
                st.nps.push(NounPhrase {
                    left_adjs,
                    noun: Noun {
                        location: noun_loc,
                        item: noun_item,
                        args: n_args,
                    },
                    names,
                    bound,
                    right_adjs,
                    such_that,
                });
            }
            CloneTask::StructNounPhrase(snp) => {
                let left_meta: Vec<_> = snp
                    .left_modifiers
                    .iter()
                    .map(|a| (a.location.clone(), a.item.clone(), a.args.len()))
                    .collect();
                let right_meta: Vec<_> = snp
                    .right_modifiers
                    .iter()
                    .map(|r| match r {
                        AdjR::Adj {
                            location,
                            item,
                            args,
                        } => AdjRMeta::Adj(location.clone(), item.clone(), args.len()),
                        AdjR::AttrThat(_) => AdjRMeta::AttrThat,
                    })
                    .collect();
                tasks.push(CloneTask::FinishStructNounPhrase {
                    left_meta,
                    core_phrase: snp.core.phrase.clone(),
                    core_args: snp.core.arguments.len(),
                    right_meta,
                    has_residual: snp.residual.is_some(),
                });
                if let Some(res) = &snp.residual {
                    tasks.push(CloneTask::Stmt(res));
                }
                for r in snp.right_modifiers.iter().rev() {
                    match r {
                        AdjR::Adj { args, .. } => {
                            for t in args.iter().rev() {
                                tasks.push(CloneTask::Term(t));
                            }
                        }
                        AdjR::AttrThat(vp) => tasks.push(CloneTask::VerbPhrase(vp)),
                    }
                }
                for t in snp.core.arguments.iter().rev() {
                    tasks.push(CloneTask::Term(t));
                }
                for a in snp.left_modifiers.iter().rev() {
                    for t in a.args.iter().rev() {
                        tasks.push(CloneTask::Term(t));
                    }
                }
            }
            CloneTask::FinishStructNounPhrase {
                left_meta,
                core_phrase,
                core_args,
                right_meta,
                has_residual,
            } => {
                let residual = if has_residual {
                    Some(Box::new(st.stmts.pop().expect("snp residual")))
                } else {
                    None
                };
                let right_term_total: usize = right_meta
                    .iter()
                    .map(|m| match m {
                        AdjRMeta::Adj(_, _, n) => *n,
                        AdjRMeta::AttrThat => 0,
                    })
                    .sum();
                let right_vp_total = right_meta
                    .iter()
                    .filter(|m| matches!(m, AdjRMeta::AttrThat))
                    .count();
                let left_term_total: usize = left_meta.iter().map(|(_, _, n)| *n).sum();
                let mut right_terms = st
                    .terms
                    .split_off(st.terms.len() - right_term_total)
                    .into_iter();
                let mut right_vps = st.vps.split_off(st.vps.len() - right_vp_total).into_iter();
                let right_modifiers = right_meta
                    .into_iter()
                    .map(|m| match m {
                        AdjRMeta::Adj(location, item, n) => AdjR::Adj {
                            location,
                            item,
                            args: right_terms.by_ref().take(n).collect(),
                        },
                        AdjRMeta::AttrThat => {
                            AdjR::AttrThat(Box::new(right_vps.next().expect("snp vp")))
                        }
                    })
                    .collect();
                let arguments = st.terms.split_off(st.terms.len() - core_args);
                let mut left_terms = st
                    .terms
                    .split_off(st.terms.len() - left_term_total)
                    .into_iter();
                let left_modifiers = left_meta
                    .into_iter()
                    .map(|(location, item, n)| AdjL {
                        location,
                        item,
                        args: left_terms.by_ref().take(n).collect(),
                    })
                    .collect();
                st.snps.push(StructNounPhrase {
                    left_modifiers,
                    core: StructApplication {
                        phrase: core_phrase,
                        arguments,
                    },
                    right_modifiers,
                    residual,
                });
            }
            CloneTask::Expr(e) => match e {
                Expr::Var(v) => st.exprs.push(Expr::Var(v.clone())),
                Expr::NaturalNumeral(l, n) => st.exprs.push(Expr::NaturalNumeral(l.clone(), *n)),
                Expr::OpaqueInteger(l, n) => {
                    st.exprs.push(Expr::OpaqueInteger(l.clone(), n.clone()))
                }
                Expr::TypedConstant(l, t, ty) => {
                    st.exprs
                        .push(Expr::TypedConstant(l.clone(), t.clone(), ty.clone()))
                }
                Expr::HigherApply(l, f, a, n) => {
                    tasks.push(CloneTask::FinishExprHigherApply(l.clone(), n.clone()));
                    tasks.push(CloneTask::TypedExpr(a));
                    tasks.push(CloneTask::TypedExpr(f));
                }
                Expr::Lambda(l, vs, ty, b) => {
                    tasks.push(CloneTask::FinishExprLambda(
                        l.clone(),
                        vs.clone(),
                        ty.clone(),
                    ));
                    tasks.push(CloneTask::TypedExpr(b));
                }
                Expr::Select(l, ty, b) => {
                    tasks.push(CloneTask::FinishExprSelect(l.clone(), ty.clone()));
                    tasks.push(CloneTask::TypedExpr(b));
                }
                Expr::Op(l, m, args) => {
                    tasks.push(CloneTask::FinishExprOp(l.clone(), m.clone(), args.len()));
                    for a in args.iter().rev() {
                        tasks.push(CloneTask::Expr(a));
                    }
                }
                Expr::StructOp(l, s, None) => {
                    st.exprs.push(Expr::StructOp(l.clone(), s.clone(), None));
                }
                Expr::StructOp(l, s, Some(arg)) => {
                    tasks.push(CloneTask::FinishExprStructOpSome(l.clone(), s.clone()));
                    tasks.push(CloneTask::Expr(arg));
                }
                Expr::FiniteSet(l, args) => {
                    tasks.push(CloneTask::FinishExprFiniteSet(l.clone(), args.len()));
                    for a in args.iter().rev() {
                        tasks.push(CloneTask::Expr(a));
                    }
                }
                Expr::Sep(l, v, dom, cond) => {
                    tasks.push(CloneTask::FinishExprSep(l.clone(), v.clone()));
                    tasks.push(CloneTask::Stmt(cond));
                    tasks.push(CloneTask::Expr(dom));
                }
                Expr::Replace(l, body, bounds, cond) => {
                    let vs = bounds.iter().map(|(v, _)| v.clone()).collect();
                    tasks.push(CloneTask::FinishExprReplace(l.clone(), vs, cond.is_some()));
                    if let Some(c) = cond {
                        tasks.push(CloneTask::Stmt(c));
                    }
                    for (_, d) in bounds.iter().rev() {
                        tasks.push(CloneTask::Expr(d));
                    }
                    tasks.push(CloneTask::Expr(body));
                }
                Expr::ReplacePred(l, v, w, dom, cond) => {
                    tasks.push(CloneTask::FinishExprReplacePred(
                        l.clone(),
                        v.clone(),
                        w.clone(),
                    ));
                    tasks.push(CloneTask::Stmt(cond));
                    tasks.push(CloneTask::Expr(dom));
                }
                Expr::StructAggregate(l, app, entries) => {
                    let app_meta = app.as_ref().map(|a| (a.phrase.clone(), a.arguments.len()));
                    let entry_meta = entries
                        .iter()
                        .map(|en| match en {
                            StructAggregateEntry::Positional(_) => StructEntryMeta::Positional,
                            StructAggregateEntry::Named {
                                location, symbol, ..
                            } => StructEntryMeta::Named(location.clone(), symbol.clone()),
                        })
                        .collect();
                    tasks.push(CloneTask::FinishExprStructAggregate(
                        l.clone(),
                        app_meta,
                        entry_meta,
                    ));
                    let _ = push_struct_entries(&mut tasks, entries);
                    if let Some(a) = app {
                        for arg in a.arguments.iter().rev() {
                            tasks.push(CloneTask::Expr(arg));
                        }
                    }
                }
                Expr::StructReduct(l, app, target) => {
                    tasks.push(CloneTask::FinishExprStructReduct(
                        l.clone(),
                        app.phrase.clone(),
                        app.arguments.len(),
                    ));
                    tasks.push(CloneTask::Expr(target));
                    for arg in app.arguments.iter().rev() {
                        tasks.push(CloneTask::Expr(arg));
                    }
                }
                Expr::StructReconstruction(l, app, base, entries) => {
                    let entry_meta = entries
                        .iter()
                        .map(|en| match en {
                            StructAggregateEntry::Positional(_) => StructEntryMeta::Positional,
                            StructAggregateEntry::Named {
                                location, symbol, ..
                            } => StructEntryMeta::Named(location.clone(), symbol.clone()),
                        })
                        .collect();
                    tasks.push(CloneTask::FinishExprStructReconstruction(
                        l.clone(),
                        app.phrase.clone(),
                        app.arguments.len(),
                        entry_meta,
                    ));
                    let _ = push_struct_entries(&mut tasks, entries);
                    tasks.push(CloneTask::Expr(base));
                    for arg in app.arguments.iter().rev() {
                        tasks.push(CloneTask::Expr(arg));
                    }
                }
            },
            CloneTask::FinishExprHigherApply(l, n) => {
                let a = Box::new(st.typed_exprs.pop().expect("ha arg"));
                let f = Box::new(st.typed_exprs.pop().expect("ha fn"));
                st.exprs.push(Expr::HigherApply(l, f, a, n));
            }
            CloneTask::FinishExprLambda(l, vs, ty) => {
                let b = Box::new(st.typed_exprs.pop().expect("lam body"));
                st.exprs.push(Expr::Lambda(l, vs, ty, b));
            }
            CloneTask::FinishExprSelect(l, ty) => {
                let b = Box::new(st.typed_exprs.pop().expect("sel body"));
                st.exprs.push(Expr::Select(l, ty, b));
            }
            CloneTask::FinishExprOp(l, m, n) => {
                let args = st.exprs.split_off(st.exprs.len() - n);
                st.exprs.push(Expr::Op(l, m, args));
            }
            CloneTask::FinishExprStructOpSome(l, s) => {
                let a = Box::new(st.exprs.pop().expect("struct op arg"));
                st.exprs.push(Expr::StructOp(l, s, Some(a)));
            }
            CloneTask::FinishExprFiniteSet(l, n) => {
                let args = st.exprs.split_off(st.exprs.len() - n);
                st.exprs.push(Expr::FiniteSet(l, args));
            }
            CloneTask::FinishExprSep(l, v) => {
                let cond = Box::new(st.stmts.pop().expect("sep cond"));
                let dom = Box::new(st.exprs.pop().expect("sep dom"));
                st.exprs.push(Expr::Sep(l, v, dom, cond));
            }
            CloneTask::FinishExprReplace(l, vs, has_cond) => {
                let cond = if has_cond {
                    Some(Box::new(st.stmts.pop().expect("replace cond")))
                } else {
                    None
                };
                let doms = st.exprs.split_off(st.exprs.len() - vs.len());
                let body = Box::new(st.exprs.pop().expect("replace body"));
                let bounds = vs.into_iter().zip(doms).collect();
                st.exprs.push(Expr::Replace(l, body, bounds, cond));
            }
            CloneTask::FinishExprReplacePred(l, v, w) => {
                let cond = Box::new(st.stmts.pop().expect("rp cond"));
                let dom = Box::new(st.exprs.pop().expect("rp dom"));
                st.exprs.push(Expr::ReplacePred(l, v, w, dom, cond));
            }
            CloneTask::FinishExprStructAggregate(l, app_meta, entry_meta) => {
                let entries = pop_struct_entries(&mut st.exprs, entry_meta);
                let app = app_meta.map(|(phrase, n)| StructApplication {
                    phrase,
                    arguments: st.exprs.split_off(st.exprs.len() - n),
                });
                st.exprs.push(Expr::StructAggregate(l, app, entries));
            }
            CloneTask::FinishExprStructReduct(l, phrase, n) => {
                let target = Box::new(st.exprs.pop().expect("reduct target"));
                let arguments = st.exprs.split_off(st.exprs.len() - n);
                st.exprs.push(Expr::StructReduct(
                    l,
                    StructApplication { phrase, arguments },
                    target,
                ));
            }
            CloneTask::FinishExprStructReconstruction(l, phrase, n, entry_meta) => {
                let entries = pop_struct_entries(&mut st.exprs, entry_meta);
                let base = Box::new(st.exprs.pop().expect("recon base"));
                let arguments = st.exprs.split_off(st.exprs.len() - n);
                st.exprs.push(Expr::StructReconstruction(
                    l,
                    StructApplication { phrase, arguments },
                    base,
                    entries,
                ));
            }
            CloneTask::Chain(c) => match c {
                Chain::Base {
                    lhs,
                    sign,
                    relation,
                    rhs,
                } => {
                    tasks.push(CloneTask::FinishChainBase(lhs.len(), *sign, rhs.len()));
                    for e in rhs.iter().rev() {
                        tasks.push(CloneTask::Expr(e));
                    }
                    tasks.push(CloneTask::Rel(relation));
                    for e in lhs.iter().rev() {
                        tasks.push(CloneTask::Expr(e));
                    }
                }
                Chain::Cons {
                    lhs,
                    sign,
                    relation,
                    rest,
                } => {
                    tasks.push(CloneTask::FinishChainCons(lhs.len(), *sign));
                    tasks.push(CloneTask::Chain(rest));
                    tasks.push(CloneTask::Rel(relation));
                    for e in lhs.iter().rev() {
                        tasks.push(CloneTask::Expr(e));
                    }
                }
            },
            CloneTask::FinishChainBase(ln, sign, rn) => {
                let rhs = st.exprs.split_off(st.exprs.len() - rn);
                let relation = st.rels.pop().expect("chain rel");
                let lhs = st.exprs.split_off(st.exprs.len() - ln);
                st.chains.push(Chain::Base {
                    lhs,
                    sign,
                    relation,
                    rhs,
                });
            }
            CloneTask::FinishChainCons(ln, sign) => {
                let rest = Box::new(st.chains.pop().expect("chain rest"));
                let relation = st.rels.pop().expect("chain rel");
                let lhs = st.exprs.split_off(st.exprs.len() - ln);
                st.chains.push(Chain::Cons {
                    lhs,
                    sign,
                    relation,
                    rest,
                });
            }
            CloneTask::Formula(f) => match f {
                Formula::Chain(c) => {
                    tasks.push(CloneTask::FinishFormulaChain);
                    tasks.push(CloneTask::Chain(c));
                }
                Formula::SetMap(l, m, f, d, c) => {
                    tasks.push(CloneTask::FinishFormulaSetMap(l.clone(), m.clone()));
                    tasks.push(CloneTask::Expr(c));
                    tasks.push(CloneTask::Expr(d));
                    tasks.push(CloneTask::Expr(f));
                }
                Formula::Expression(e) => {
                    tasks.push(CloneTask::FinishFormulaExpression);
                    tasks.push(CloneTask::Expr(e));
                }
                Formula::Predicate(l, p, m, args) => {
                    tasks.push(CloneTask::FinishFormulaPredicate(
                        l.clone(),
                        p.clone(),
                        m.clone(),
                        args.len(),
                    ));
                    for a in args.iter().rev() {
                        tasks.push(CloneTask::Expr(a));
                    }
                }
                Formula::Connected(l, c, a, b) => {
                    tasks.push(CloneTask::FinishFormulaConnected(l.clone(), *c));
                    tasks.push(CloneTask::Formula(b));
                    tasks.push(CloneTask::Formula(a));
                }
                Formula::Neg(l, p) => {
                    tasks.push(CloneTask::FinishFormulaNeg(l.clone()));
                    tasks.push(CloneTask::Formula(p));
                }
                Formula::Quantified(l, q, vs, b, body) => {
                    tasks.push(CloneTask::FinishFormulaQuantified(
                        l.clone(),
                        *q,
                        vs.clone(),
                    ));
                    tasks.push(CloneTask::Formula(body));
                    tasks.push(CloneTask::Bound(b));
                }
                Formula::TypedQuantified(l, q, vs, ty, body) => {
                    tasks.push(CloneTask::FinishFormulaTypedQuantified(
                        l.clone(),
                        *q,
                        vs.clone(),
                        ty.clone(),
                    ));
                    tasks.push(CloneTask::Formula(body));
                }
                Formula::Constant(l, c) => st.formulas.push(Formula::Constant(l.clone(), *c)),
            },
            CloneTask::FinishFormulaChain => {
                let c = st.chains.pop().expect("f chain");
                st.formulas.push(Formula::Chain(c));
            }
            CloneTask::FinishFormulaSetMap(l, m) => {
                let c = Box::new(st.exprs.pop().expect("sm c"));
                let d = Box::new(st.exprs.pop().expect("sm d"));
                let f = Box::new(st.exprs.pop().expect("sm f"));
                st.formulas.push(Formula::SetMap(l, m, f, d, c));
            }
            CloneTask::FinishFormulaExpression => {
                let e = Box::new(st.exprs.pop().expect("f expr"));
                st.formulas.push(Formula::Expression(e));
            }
            CloneTask::FinishFormulaPredicate(l, p, m, n) => {
                let args = st.exprs.split_off(st.exprs.len() - n);
                st.formulas.push(Formula::Predicate(l, p, m, args));
            }
            CloneTask::FinishFormulaConnected(l, c) => {
                let b = Box::new(st.formulas.pop().expect("fc b"));
                let a = Box::new(st.formulas.pop().expect("fc a"));
                st.formulas.push(Formula::Connected(l, c, a, b));
            }
            CloneTask::FinishFormulaNeg(l) => {
                let p = Box::new(st.formulas.pop().expect("fn p"));
                st.formulas.push(Formula::Neg(l, p));
            }
            CloneTask::FinishFormulaQuantified(l, q, vs) => {
                let body = Box::new(st.formulas.pop().expect("fq body"));
                let b = st.bounds.pop().expect("fq bound");
                st.formulas.push(Formula::Quantified(l, q, vs, b, body));
            }
            CloneTask::FinishFormulaTypedQuantified(l, q, vs, ty) => {
                let body = Box::new(st.formulas.pop().expect("ftq body"));
                st.formulas
                    .push(Formula::TypedQuantified(l, q, vs, ty, body));
            }
            CloneTask::Term(t) => match t {
                Term::Expr(e) => {
                    tasks.push(CloneTask::FinishTermExpr);
                    tasks.push(CloneTask::Expr(e));
                }
                Term::Fun(f) => {
                    tasks.push(CloneTask::FinishTermFun(
                        f.location.clone(),
                        f.phrase.clone(),
                        f.args.len(),
                    ));
                    for a in f.args.iter().rev() {
                        tasks.push(CloneTask::Term(a));
                    }
                }
                Term::Iota(l, v, s) => {
                    tasks.push(CloneTask::FinishTermIota(l.clone(), v.clone()));
                    tasks.push(CloneTask::Stmt(s));
                }
                Term::Quantified(q, l, np) => {
                    tasks.push(CloneTask::FinishTermQuantified(*q, l.clone()));
                    tasks.push(CloneTask::NounPhrase(np));
                }
            },
            CloneTask::FinishTermExpr => {
                let e = st.exprs.pop().expect("term expr");
                st.terms.push(Term::Expr(e));
            }
            CloneTask::FinishTermFun(location, phrase, n) => {
                let args = st.terms.split_off(st.terms.len() - n);
                st.terms.push(Term::Fun(Fun {
                    location,
                    phrase,
                    args,
                }));
            }
            CloneTask::FinishTermIota(l, v) => {
                let s = Box::new(st.stmts.pop().expect("iota stmt"));
                st.terms.push(Term::Iota(l, v, s));
            }
            CloneTask::FinishTermQuantified(q, l) => {
                let np = Box::new(st.nps.pop().expect("term quant np"));
                st.terms.push(Term::Quantified(q, l, np));
            }
            CloneTask::Stmt(s) => match s {
                Stmt::Formula(f) => {
                    tasks.push(CloneTask::FinishStmtFormula);
                    tasks.push(CloneTask::Formula(f));
                }
                Stmt::VerbPhrase { args, verb } => {
                    tasks.push(CloneTask::FinishStmtVerbPhrase(args.len()));
                    tasks.push(CloneTask::VerbPhrase(verb));
                    for a in args.iter().rev() {
                        tasks.push(CloneTask::Term(a));
                    }
                }
                Stmt::Noun {
                    polarity,
                    args,
                    noun,
                } => {
                    tasks.push(CloneTask::FinishStmtNoun(*polarity, args.len()));
                    tasks.push(CloneTask::NounPhrase(noun));
                    for a in args.iter().rev() {
                        tasks.push(CloneTask::Term(a));
                    }
                }
                Stmt::Struct(t, snp) => {
                    tasks.push(CloneTask::FinishStmtStruct);
                    tasks.push(CloneTask::StructNounPhrase(snp));
                    tasks.push(CloneTask::Term(t));
                }
                Stmt::ExactStruct(t, app) => {
                    tasks.push(CloneTask::FinishStmtExactStruct(
                        app.phrase.clone(),
                        app.arguments.len(),
                    ));
                    for a in app.arguments.iter().rev() {
                        tasks.push(CloneTask::Term(a));
                    }
                    tasks.push(CloneTask::Term(t));
                }
                Stmt::Neg(l, inner) => {
                    tasks.push(CloneTask::FinishStmtNeg(l.clone()));
                    tasks.push(CloneTask::Stmt(inner));
                }
                Stmt::Exists(l, np) => {
                    tasks.push(CloneTask::FinishStmtExists(l.clone()));
                    tasks.push(CloneTask::NounPhrase(np));
                }
                Stmt::Connected {
                    connective,
                    location,
                    left,
                    right,
                } => {
                    tasks.push(CloneTask::FinishStmtConnected(
                        *connective,
                        location.clone(),
                    ));
                    tasks.push(CloneTask::Stmt(right));
                    tasks.push(CloneTask::Stmt(left));
                }
                Stmt::QuantPhrase {
                    location,
                    phrase,
                    body,
                } => {
                    tasks.push(CloneTask::FinishStmtQuantPhrase(
                        location.clone(),
                        phrase.quantifier,
                    ));
                    tasks.push(CloneTask::Stmt(body));
                    tasks.push(CloneTask::NounPhrase(&phrase.noun_phrase));
                }
                Stmt::SymbolicQuantified {
                    location,
                    quantifier,
                    vars,
                    bound,
                    such_that,
                    body,
                } => {
                    tasks.push(CloneTask::FinishStmtSymbolicQuantified(
                        location.clone(),
                        *quantifier,
                        vars.clone(),
                        such_that.is_some(),
                    ));
                    tasks.push(CloneTask::Stmt(body));
                    if let Some(st_box) = such_that {
                        tasks.push(CloneTask::Stmt(st_box));
                    }
                    tasks.push(CloneTask::Bound(bound));
                }
            },
            CloneTask::FinishStmtFormula => {
                let f = st.formulas.pop().expect("stmt formula");
                st.stmts.push(Stmt::Formula(f));
            }
            CloneTask::FinishStmtVerbPhrase(n) => {
                let verb = st.vps.pop().expect("stmt vp");
                let args = st.terms.split_off(st.terms.len() - n);
                st.stmts.push(Stmt::VerbPhrase { args, verb });
            }
            CloneTask::FinishStmtNoun(polarity, n) => {
                let noun = Box::new(st.nps.pop().expect("stmt noun"));
                let args = st.terms.split_off(st.terms.len() - n);
                st.stmts.push(Stmt::Noun {
                    polarity,
                    args,
                    noun,
                });
            }
            CloneTask::FinishStmtStruct => {
                let snp = st.snps.pop().expect("stmt snp");
                let t = Box::new(st.terms.pop().expect("stmt struct t"));
                st.stmts.push(Stmt::Struct(t, snp));
            }
            CloneTask::FinishStmtExactStruct(phrase, n) => {
                let arguments = st.terms.split_off(st.terms.len() - n);
                let t = Box::new(st.terms.pop().expect("stmt exact struct t"));
                st.stmts.push(Stmt::ExactStruct(
                    t,
                    StructApplication { phrase, arguments },
                ));
            }
            CloneTask::FinishStmtNeg(l) => {
                let s = Box::new(st.stmts.pop().expect("stmt neg"));
                st.stmts.push(Stmt::Neg(l, s));
            }
            CloneTask::FinishStmtExists(l) => {
                let np = Box::new(st.nps.pop().expect("stmt exists np"));
                st.stmts.push(Stmt::Exists(l, np));
            }
            CloneTask::FinishStmtConnected(connective, location) => {
                let right = Box::new(st.stmts.pop().expect("stmt conn r"));
                let left = Box::new(st.stmts.pop().expect("stmt conn l"));
                st.stmts.push(Stmt::Connected {
                    connective,
                    location,
                    left,
                    right,
                });
            }
            CloneTask::FinishStmtQuantPhrase(location, quantifier) => {
                let body = Box::new(st.stmts.pop().expect("qp body"));
                let noun_phrase = st.nps.pop().expect("qp np");
                st.stmts.push(Stmt::QuantPhrase {
                    location,
                    phrase: QuantPhrase {
                        quantifier,
                        noun_phrase,
                    },
                    body,
                });
            }
            CloneTask::FinishStmtSymbolicQuantified(location, quantifier, vars, has_st) => {
                let body = Box::new(st.stmts.pop().expect("sq body"));
                let such_that = if has_st {
                    Some(Box::new(st.stmts.pop().expect("sq st")))
                } else {
                    None
                };
                let bound = st.bounds.pop().expect("sq bound");
                st.stmts.push(Stmt::SymbolicQuantified {
                    location,
                    quantifier,
                    vars,
                    bound,
                    such_that,
                    body,
                });
            }
            CloneTask::Proof(p) => match p {
                Proof::Omitted(l) => st.proofs.push(Proof::Omitted(l.clone())),
                Proof::QedEnd(ProofEnd::Ordinary(l), j) => {
                    st.proofs
                        .push(Proof::QedEnd(ProofEnd::Ordinary(l.clone()), j.clone()));
                }
                Proof::QedEnd(ProofEnd::Witness(l, ws), j) => {
                    tasks.push(CloneTask::FinishProofQedWitness(
                        l.clone(),
                        j.clone(),
                        ws.len(),
                    ));
                    for w in ws.iter().rev() {
                        tasks.push(CloneTask::TypedExpr(w));
                    }
                }
                Proof::Contradiction(l, j) => {
                    st.proofs.push(Proof::Contradiction(l.clone(), j.clone()));
                }
                Proof::ByCase(l, cs) => {
                    tasks.push(CloneTask::FinishProofByCase(l.clone(), cs.len()));
                    for c in cs.iter().rev() {
                        tasks.push(CloneTask::Proof(&c.proof));
                        tasks.push(CloneTask::Stmt(&c.case_of));
                    }
                }
                Proof::ByContradiction(l, inner) => {
                    tasks.push(CloneTask::FinishProofByContradiction(l.clone()));
                    tasks.push(CloneTask::Proof(inner));
                }
                Proof::BySetInduction(l, opt_t, inner) => {
                    tasks.push(CloneTask::FinishProofBySetInduction(
                        l.clone(),
                        opt_t.is_some(),
                    ));
                    tasks.push(CloneTask::Proof(inner));
                    if let Some(t) = opt_t {
                        tasks.push(CloneTask::Term(t));
                    }
                }
                Proof::ByOrdInduction(l, inner) => {
                    tasks.push(CloneTask::FinishProofByOrdInduction(l.clone()));
                    tasks.push(CloneTask::Proof(inner));
                }
                Proof::ByStructuralInduction(l, v, cs) => {
                    let meta = cs
                        .iter()
                        .map(|c| (c.location.clone(), c.name.clone()))
                        .collect();
                    tasks.push(CloneTask::FinishProofByStructuralInduction(
                        l.clone(),
                        v.clone(),
                        meta,
                    ));
                    for c in cs.iter().rev() {
                        tasks.push(CloneTask::Proof(&c.proof));
                    }
                }
                Proof::Assume(l, s, next) => {
                    tasks.push(CloneTask::FinishProofAssume(l.clone()));
                    tasks.push(CloneTask::Proof(next));
                    tasks.push(CloneTask::Stmt(s));
                }
                Proof::Fix(l, bs, opt_s, next) => {
                    let meta = bs
                        .iter()
                        .map(|b| match b {
                            FixBinder::Symbolic(vs, _) => FixBinderMeta::Symbolic(vs.clone()),
                            FixBinder::Typed(vs, ty) => {
                                FixBinderMeta::Typed(vs.clone(), ty.clone())
                            }
                        })
                        .collect();
                    tasks.push(CloneTask::FinishProofFix(l.clone(), meta, opt_s.is_some()));
                    tasks.push(CloneTask::Proof(next));
                    if let Some(s) = opt_s {
                        tasks.push(CloneTask::Stmt(s));
                    }
                    for b in bs.iter().rev() {
                        if let FixBinder::Symbolic(_, bd) = b {
                            tasks.push(CloneTask::Bound(bd));
                        }
                    }
                }
                Proof::Calc(l, opt_q, calc, next) => {
                    let q_meta = opt_q
                        .as_ref()
                        .map(|q| (q.vars.clone(), q.such_that.is_some()));
                    match calc {
                        Calc::RelationCalculation(start, links) => {
                            let link_meta = links
                                .iter()
                                .map(|lk| (lk.sign, lk.justification.clone()))
                                .collect();
                            tasks.push(CloneTask::FinishProofCalcRel(l.clone(), q_meta, link_meta));
                            tasks.push(CloneTask::Proof(next));
                            for lk in links.iter().rev() {
                                tasks.push(CloneTask::Expr(&lk.rhs));
                                tasks.push(CloneTask::Rel(&lk.relation));
                            }
                            tasks.push(CloneTask::Expr(start));
                        }
                        Calc::Biconditionals(start, rest) => {
                            let justs = rest.iter().map(|(_, j)| j.clone()).collect();
                            tasks.push(CloneTask::FinishProofCalcBicon(l.clone(), q_meta, justs));
                            tasks.push(CloneTask::Proof(next));
                            for (f, _) in rest.iter().rev() {
                                tasks.push(CloneTask::Formula(f));
                            }
                            tasks.push(CloneTask::Formula(start));
                        }
                    }
                    if let Some(q) = opt_q {
                        if let Some(s) = &q.such_that {
                            tasks.push(CloneTask::Stmt(s));
                        }
                        tasks.push(CloneTask::Bound(&q.bound));
                    }
                }
                Proof::TakeVar(l, vs, bd, s, j, next) => {
                    tasks.push(CloneTask::FinishProofTakeVar(
                        l.clone(),
                        vs.clone(),
                        j.clone(),
                    ));
                    tasks.push(CloneTask::Proof(next));
                    tasks.push(CloneTask::Stmt(s));
                    tasks.push(CloneTask::Bound(bd));
                }
                Proof::TakeTyped(l, vs, ty, s, j, next) => {
                    tasks.push(CloneTask::FinishProofTakeTyped(
                        l.clone(),
                        vs.clone(),
                        ty.clone(),
                        j.clone(),
                    ));
                    tasks.push(CloneTask::Proof(next));
                    tasks.push(CloneTask::Stmt(s));
                }
                Proof::TakeNoun(l, np, j, next) => {
                    tasks.push(CloneTask::FinishProofTakeNoun(l.clone(), j.clone()));
                    tasks.push(CloneTask::Proof(next));
                    tasks.push(CloneTask::NounPhrase(np));
                }
                Proof::Have(l, s, j, next) => {
                    tasks.push(CloneTask::FinishProofHave(l.clone(), j.clone()));
                    tasks.push(CloneTask::Proof(next));
                    tasks.push(CloneTask::Stmt(s));
                }
                Proof::Since(l1, s1, j1, l2, s2, j2, next) => {
                    tasks.push(CloneTask::FinishProofSince(
                        l1.clone(),
                        j1.clone(),
                        l2.clone(),
                        j2.clone(),
                    ));
                    tasks.push(CloneTask::Proof(next));
                    tasks.push(CloneTask::Stmt(s2));
                    tasks.push(CloneTask::Stmt(s1));
                }
                Proof::Suffices(l, s, j, next) => {
                    tasks.push(CloneTask::FinishProofSuffices(l.clone(), j.clone()));
                    tasks.push(CloneTask::Proof(next));
                    tasks.push(CloneTask::Stmt(s));
                }
                Proof::Subclaim(l, s, sub, next) => {
                    tasks.push(CloneTask::FinishProofSubclaim(l.clone()));
                    tasks.push(CloneTask::Proof(next));
                    tasks.push(CloneTask::Proof(sub));
                    tasks.push(CloneTask::Stmt(s));
                }
                Proof::Define(l, v, e, next) => {
                    tasks.push(CloneTask::FinishProofDefine(l.clone(), v.clone()));
                    tasks.push(CloneTask::Proof(next));
                    tasks.push(CloneTask::Expr(e));
                }
                Proof::DefineTyped(l, v, ty, te, next) => {
                    tasks.push(CloneTask::FinishProofDefineTyped(
                        l.clone(),
                        v.clone(),
                        ty.clone(),
                    ));
                    tasks.push(CloneTask::Proof(next));
                    tasks.push(CloneTask::TypedExpr(te));
                }
                Proof::DefineFunction(l, f, x, dom, y, body, next) => {
                    tasks.push(CloneTask::FinishProofDefineFunction(
                        l.clone(),
                        f.clone(),
                        x.clone(),
                        y.clone(),
                    ));
                    tasks.push(CloneTask::Proof(next));
                    tasks.push(CloneTask::Expr(body));
                    tasks.push(CloneTask::Expr(dom));
                }
                Proof::DefineFunctionLocal(l, f, x, dom, y, z, branches, next) => {
                    tasks.push(CloneTask::FinishProofDefineFunctionLocal(
                        l.clone(),
                        f.clone(),
                        x.clone(),
                        y.clone(),
                        z.clone(),
                        branches.len(),
                    ));
                    tasks.push(CloneTask::Proof(next));
                    for (e, form) in branches.iter().rev() {
                        tasks.push(CloneTask::Formula(form));
                        tasks.push(CloneTask::Expr(e));
                    }
                    tasks.push(CloneTask::Expr(dom));
                }
            },
            CloneTask::FinishProofQedWitness(l, j, n) => {
                let ws = st.typed_exprs.split_off(st.typed_exprs.len() - n);
                st.proofs.push(Proof::QedEnd(ProofEnd::Witness(l, ws), j));
            }
            CloneTask::FinishProofByCase(l, n) => {
                let ps = st.proofs.split_off(st.proofs.len() - n);
                let ss = st.stmts.split_off(st.stmts.len() - n);
                let cases = ss
                    .into_iter()
                    .zip(ps)
                    .map(|(case_of, proof)| Case { case_of, proof })
                    .collect();
                st.proofs.push(Proof::ByCase(l, cases));
            }
            CloneTask::FinishProofByContradiction(l) => {
                let p = Box::new(st.proofs.pop().expect("bc proof"));
                st.proofs.push(Proof::ByContradiction(l, p));
            }
            CloneTask::FinishProofBySetInduction(l, has_t) => {
                let p = Box::new(st.proofs.pop().expect("bsi proof"));
                let t = if has_t {
                    Some(st.terms.pop().expect("bsi term"))
                } else {
                    None
                };
                st.proofs.push(Proof::BySetInduction(l, t, p));
            }
            CloneTask::FinishProofByOrdInduction(l) => {
                let p = Box::new(st.proofs.pop().expect("boi proof"));
                st.proofs.push(Proof::ByOrdInduction(l, p));
            }
            CloneTask::FinishProofByStructuralInduction(l, v, meta) => {
                let ps = st.proofs.split_off(st.proofs.len() - meta.len());
                let cases = meta
                    .into_iter()
                    .zip(ps)
                    .map(|((location, name), proof)| NamedCase {
                        location,
                        name,
                        proof,
                    })
                    .collect();
                st.proofs.push(Proof::ByStructuralInduction(l, v, cases));
            }
            CloneTask::FinishProofAssume(l) => {
                let next = Box::new(st.proofs.pop().expect("assume next"));
                let s = st.stmts.pop().expect("assume stmt");
                st.proofs.push(Proof::Assume(l, s, next));
            }
            CloneTask::FinishProofFix(l, meta, has_s) => {
                let next = Box::new(st.proofs.pop().expect("fix next"));
                let opt_s = if has_s {
                    Some(st.stmts.pop().expect("fix stmt"))
                } else {
                    None
                };
                let sym_count = meta
                    .iter()
                    .filter(|m| matches!(m, FixBinderMeta::Symbolic(_)))
                    .count();
                let mut bds = st.bounds.split_off(st.bounds.len() - sym_count).into_iter();
                let binders = meta
                    .into_iter()
                    .map(|m| match m {
                        FixBinderMeta::Symbolic(vs) => {
                            FixBinder::Symbolic(vs, bds.next().expect("fix bound"))
                        }
                        FixBinderMeta::Typed(vs, ty) => FixBinder::Typed(vs, ty),
                    })
                    .collect();
                st.proofs.push(Proof::Fix(l, binders, opt_s, next));
            }
            CloneTask::FinishProofCalcRel(l, q_meta, link_meta) => {
                let next = Box::new(st.proofs.pop().expect("calc next"));
                let n = link_meta.len();
                let rhss = st.exprs.split_off(st.exprs.len() - n);
                let rels = st.rels.split_off(st.rels.len() - n);
                let start = st.exprs.pop().expect("calc start");
                let links = link_meta
                    .into_iter()
                    .zip(rels)
                    .zip(rhss)
                    .map(
                        |(((sign, justification), relation), rhs)| CalcRelationLink {
                            sign,
                            relation,
                            rhs,
                            justification,
                        },
                    )
                    .collect();
                let opt_q = q_meta.map(|(vars, has_st)| {
                    let such_that = if has_st {
                        Some(Box::new(st.stmts.pop().expect("calc q st")))
                    } else {
                        None
                    };
                    let bound = st.bounds.pop().expect("calc q bound");
                    CalcQuantifier {
                        vars,
                        bound,
                        such_that,
                    }
                });
                st.proofs.push(Proof::Calc(
                    l,
                    opt_q,
                    Calc::RelationCalculation(start, links),
                    next,
                ));
            }
            CloneTask::FinishProofCalcBicon(l, q_meta, justs) => {
                let next = Box::new(st.proofs.pop().expect("calc next"));
                let n = justs.len();
                let rest_fs = st.formulas.split_off(st.formulas.len() - n);
                let start = st.formulas.pop().expect("calc start f");
                let rest = rest_fs.into_iter().zip(justs).collect();
                let opt_q = q_meta.map(|(vars, has_st)| {
                    let such_that = if has_st {
                        Some(Box::new(st.stmts.pop().expect("calc q st")))
                    } else {
                        None
                    };
                    let bound = st.bounds.pop().expect("calc q bound");
                    CalcQuantifier {
                        vars,
                        bound,
                        such_that,
                    }
                });
                st.proofs.push(Proof::Calc(
                    l,
                    opt_q,
                    Calc::Biconditionals(start, rest),
                    next,
                ));
            }
            CloneTask::FinishProofTakeVar(l, vs, j) => {
                let next = Box::new(st.proofs.pop().expect("tv next"));
                let s = st.stmts.pop().expect("tv stmt");
                let bd = st.bounds.pop().expect("tv bound");
                st.proofs.push(Proof::TakeVar(l, vs, bd, s, j, next));
            }
            CloneTask::FinishProofTakeTyped(l, vs, ty, j) => {
                let next = Box::new(st.proofs.pop().expect("tt next"));
                let s = st.stmts.pop().expect("tt stmt");
                st.proofs.push(Proof::TakeTyped(l, vs, ty, s, j, next));
            }
            CloneTask::FinishProofTakeNoun(l, j) => {
                let next = Box::new(st.proofs.pop().expect("tn next"));
                let np = st.nps.pop().expect("tn np");
                st.proofs.push(Proof::TakeNoun(l, np, j, next));
            }
            CloneTask::FinishProofHave(l, j) => {
                let next = Box::new(st.proofs.pop().expect("have next"));
                let s = st.stmts.pop().expect("have stmt");
                st.proofs.push(Proof::Have(l, s, j, next));
            }
            CloneTask::FinishProofSince(l1, j1, l2, j2) => {
                let next = Box::new(st.proofs.pop().expect("since next"));
                let s2 = st.stmts.pop().expect("since s2");
                let s1 = st.stmts.pop().expect("since s1");
                st.proofs.push(Proof::Since(l1, s1, j1, l2, s2, j2, next));
            }
            CloneTask::FinishProofSuffices(l, j) => {
                let next = Box::new(st.proofs.pop().expect("suff next"));
                let s = st.stmts.pop().expect("suff stmt");
                st.proofs.push(Proof::Suffices(l, s, j, next));
            }
            CloneTask::FinishProofSubclaim(l) => {
                let next = Box::new(st.proofs.pop().expect("sub next"));
                let sub = Box::new(st.proofs.pop().expect("sub inner"));
                let s = st.stmts.pop().expect("sub stmt");
                st.proofs.push(Proof::Subclaim(l, s, sub, next));
            }
            CloneTask::FinishProofDefine(l, v) => {
                let next = Box::new(st.proofs.pop().expect("def next"));
                let e = st.exprs.pop().expect("def expr");
                st.proofs.push(Proof::Define(l, v, e, next));
            }
            CloneTask::FinishProofDefineTyped(l, v, ty) => {
                let next = Box::new(st.proofs.pop().expect("dt next"));
                let te = st.typed_exprs.pop().expect("dt te");
                st.proofs.push(Proof::DefineTyped(l, v, ty, te, next));
            }
            CloneTask::FinishProofDefineFunction(l, f, x, y) => {
                let next = Box::new(st.proofs.pop().expect("df next"));
                let body = st.exprs.pop().expect("df body");
                let dom = st.exprs.pop().expect("df dom");
                st.proofs
                    .push(Proof::DefineFunction(l, f, x, dom, y, body, next));
            }
            CloneTask::FinishProofDefineFunctionLocal(l, f, x, y, z, n) => {
                let next = Box::new(st.proofs.pop().expect("dfl next"));
                let fs = st.formulas.split_off(st.formulas.len() - n);
                let es = st.exprs.split_off(st.exprs.len() - n);
                let dom = st.exprs.pop().expect("dfl dom");
                let branches = es.into_iter().zip(fs).collect();
                st.proofs.push(Proof::DefineFunctionLocal(
                    l, f, x, dom, y, z, branches, next,
                ));
            }
        }
    }
    st
}

impl Clone for Expr {
    fn clone(&self) -> Self {
        run_clone_loop(vec![CloneTask::Expr(self)])
            .exprs
            .pop()
            .expect("cloned expr")
    }
}

impl Clone for Chain {
    fn clone(&self) -> Self {
        run_clone_loop(vec![CloneTask::Chain(self)])
            .chains
            .pop()
            .expect("cloned chain")
    }
}

impl Clone for Formula {
    fn clone(&self) -> Self {
        run_clone_loop(vec![CloneTask::Formula(self)])
            .formulas
            .pop()
            .expect("cloned formula")
    }
}

impl Clone for Term {
    fn clone(&self) -> Self {
        run_clone_loop(vec![CloneTask::Term(self)])
            .terms
            .pop()
            .expect("cloned term")
    }
}

impl Clone for Stmt {
    fn clone(&self) -> Self {
        run_clone_loop(vec![CloneTask::Stmt(self)])
            .stmts
            .pop()
            .expect("cloned stmt")
    }
}

impl Clone for Proof {
    fn clone(&self) -> Self {
        run_clone_loop(vec![CloneTask::Proof(self)])
            .proofs
            .pop()
            .expect("cloned proof")
    }
}

// ---------------------------------------------------------------------------
// Iterative bounded fmt::Debug for Expr, Chain, Formula, Term, Stmt, Proof
// ---------------------------------------------------------------------------

enum DebugPiece<'a> {
    Lit(&'static str),
    Expr(&'a Expr),
    Chain(&'a Chain),
    Formula(&'a Formula),
    Term(&'a Term),
    Stmt(&'a Stmt),
    Proof(&'a Proof),
    TypedExpr(&'a TypedExpression),
    Rel(&'a Relation),
    Bound(&'a Bound),
    Np(&'a NounPhrase),
    Snp(&'a StructNounPhrase),
    Vp(&'a VerbPhrase),
    Type(&'a ConcreteType),
    Token(&'a Token),
    Var(&'a VarSymbol),
    Vars(&'a [VarSymbol]),
}

fn push_list<'a, T, F>(stack: &mut Vec<DebugPiece<'a>>, items: &'a [T], mut wrap: F)
where
    F: FnMut(&'a T) -> DebugPiece<'a>,
{
    stack.push(DebugPiece::Lit("]"));
    for (idx, item) in items.iter().enumerate().rev() {
        stack.push(wrap(item));
        if idx > 0 {
            stack.push(DebugPiece::Lit(", "));
        }
    }
    stack.push(DebugPiece::Lit("["));
}

fn fmt_ast(root: DebugPiece<'_>, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    let mut stack = vec![root];
    let mut remaining = MAX_DEBUG_NODES;
    while let Some(piece) = stack.pop() {
        match piece {
            DebugPiece::Lit(s) => f.write_str(s)?,
            DebugPiece::Type(ty) => fmt::Debug::fmt(ty, f)?,
            DebugPiece::Token(t) => fmt::Debug::fmt(t, f)?,
            DebugPiece::Var(v) => fmt::Debug::fmt(v, f)?,
            DebugPiece::Vars(vs) => fmt::Debug::fmt(vs, f)?,
            DebugPiece::TypedExpr(te) => match te {
                TypedExpression::Expr(e) => {
                    stack.push(DebugPiece::Lit(")"));
                    stack.push(DebugPiece::Expr(e));
                    stack.push(DebugPiece::Lit("Expr("));
                }
                TypedExpression::Formula(fm) => {
                    stack.push(DebugPiece::Lit(")"));
                    stack.push(DebugPiece::Formula(fm));
                    stack.push(DebugPiece::Lit("Formula("));
                }
            },
            DebugPiece::Rel(rel) => match rel {
                Relation::Symbol(_, sym, args) => {
                    stack.push(DebugPiece::Lit(")"));
                    push_list(&mut stack, args, DebugPiece::Expr);
                    write!(f, "Rel::Symbol({sym:?}, ")?;
                }
                Relation::Expr(_, e) => {
                    stack.push(DebugPiece::Lit(")"));
                    stack.push(DebugPiece::Expr(e));
                    stack.push(DebugPiece::Lit("Rel::Expr("));
                }
            },
            DebugPiece::Bound(b) => match b {
                Bound::Unbounded => f.write_str("Unbounded")?,
                Bound::Bounded {
                    sign,
                    relation,
                    target,
                    ..
                } => {
                    stack.push(DebugPiece::Lit(")"));
                    stack.push(DebugPiece::Expr(target));
                    stack.push(DebugPiece::Lit(", "));
                    stack.push(DebugPiece::Rel(relation));
                    write!(f, "Bounded({sign:?}, ")?;
                }
            },
            DebugPiece::Vp(vp) => match vp {
                VerbPhrase::Verb(v) => {
                    stack.push(DebugPiece::Lit(")"));
                    push_list(&mut stack, &v.args, DebugPiece::Term);
                    write!(f, "Verb({:?}, ", v.item.marker)?;
                }
                VerbPhrase::VerbNot(v) => {
                    stack.push(DebugPiece::Lit(")"));
                    push_list(&mut stack, &v.args, DebugPiece::Term);
                    write!(f, "VerbNot({:?}, ", v.item.marker)?;
                }
                VerbPhrase::Adj(adjs) => {
                    stack.push(DebugPiece::Lit(")"));
                    for a in adjs.iter().rev() {
                        push_list(&mut stack, &a.args, DebugPiece::Term);
                    }
                    f.write_str("Adj(")?;
                }
                VerbPhrase::AdjNot(adjs) => {
                    stack.push(DebugPiece::Lit(")"));
                    for a in adjs.iter().rev() {
                        push_list(&mut stack, &a.args, DebugPiece::Term);
                    }
                    f.write_str("AdjNot(")?;
                }
            },
            DebugPiece::Np(np) => {
                stack.push(DebugPiece::Lit(")"));
                if let Some(s) = &np.such_that {
                    stack.push(DebugPiece::Stmt(s));
                    stack.push(DebugPiece::Lit(", st="));
                }
                stack.push(DebugPiece::Bound(&np.bound));
                stack.push(DebugPiece::Lit(", "));
                push_list(&mut stack, &np.noun.args, DebugPiece::Term);
                write!(f, "NounPhrase({:?}, ", np.noun.item.marker)?;
            }
            DebugPiece::Snp(snp) => {
                stack.push(DebugPiece::Lit(")"));
                if let Some(s) = &snp.residual {
                    stack.push(DebugPiece::Stmt(s));
                    stack.push(DebugPiece::Lit(", res="));
                }
                push_list(&mut stack, &snp.core.arguments, DebugPiece::Term);
                write!(f, "StructNounPhrase({:?}, ", snp.core.phrase.marker)?;
            }
            DebugPiece::Expr(e) => {
                if remaining == 0 {
                    f.write_str("<...>")?;
                    continue;
                }
                remaining -= 1;
                match e {
                    Expr::Var(v) => write!(f, "Var({v:?})")?,
                    Expr::NaturalNumeral(_, n) => write!(f, "NaturalNumeral({n})")?,
                    Expr::OpaqueInteger(_, n) => write!(f, "OpaqueInteger({n:?})")?,
                    Expr::TypedConstant(_, tok, ty) => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::Type(ty));
                        stack.push(DebugPiece::Lit(", "));
                        stack.push(DebugPiece::Token(tok));
                        stack.push(DebugPiece::Lit("TypedConstant("));
                    }
                    Expr::HigherApply(_, fun, arg, _) => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::TypedExpr(arg));
                        stack.push(DebugPiece::Lit(", "));
                        stack.push(DebugPiece::TypedExpr(fun));
                        stack.push(DebugPiece::Lit("HigherApply("));
                    }
                    Expr::Lambda(_, vs, ty, body) => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::TypedExpr(body));
                        stack.push(DebugPiece::Lit(", "));
                        stack.push(DebugPiece::Type(ty));
                        stack.push(DebugPiece::Lit(", "));
                        stack.push(DebugPiece::Vars(vs));
                        stack.push(DebugPiece::Lit("Lambda("));
                    }
                    Expr::Select(_, ty, body) => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::TypedExpr(body));
                        if let Some(t) = ty {
                            stack.push(DebugPiece::Lit(", "));
                            stack.push(DebugPiece::Type(t));
                        }
                        stack.push(DebugPiece::Lit("Select("));
                    }
                    Expr::Op(_, m, args) => {
                        stack.push(DebugPiece::Lit(")"));
                        push_list(&mut stack, args, DebugPiece::Expr);
                        write!(f, "Op({:?}, ", m.marker)?;
                    }
                    Expr::StructOp(_, s, opt) => {
                        stack.push(DebugPiece::Lit(")"));
                        if let Some(a) = opt {
                            stack.push(DebugPiece::Expr(a));
                        }
                        write!(f, "StructOp({s:?}, ")?;
                    }
                    Expr::FiniteSet(_, args) => {
                        stack.push(DebugPiece::Lit(")"));
                        push_list(&mut stack, args, DebugPiece::Expr);
                        stack.push(DebugPiece::Lit("FiniteSet("));
                    }
                    Expr::Sep(_, v, dom, cond) => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::Stmt(cond));
                        stack.push(DebugPiece::Lit(", "));
                        stack.push(DebugPiece::Expr(dom));
                        stack.push(DebugPiece::Lit(", "));
                        stack.push(DebugPiece::Var(v));
                        stack.push(DebugPiece::Lit("Sep("));
                    }
                    Expr::Replace(_, body, bounds, cond) => {
                        stack.push(DebugPiece::Lit(")"));
                        if let Some(c) = cond {
                            stack.push(DebugPiece::Stmt(c));
                            stack.push(DebugPiece::Lit(", "));
                        }
                        for (_, d) in bounds.iter().rev() {
                            stack.push(DebugPiece::Expr(d));
                            stack.push(DebugPiece::Lit(", "));
                        }
                        stack.push(DebugPiece::Expr(body));
                        stack.push(DebugPiece::Lit("Replace("));
                    }
                    Expr::ReplacePred(_, v, w, dom, cond) => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::Stmt(cond));
                        stack.push(DebugPiece::Lit(", "));
                        stack.push(DebugPiece::Expr(dom));
                        write!(f, "ReplacePred({v:?}, {w:?}, ")?;
                    }
                    Expr::StructAggregate(_, app, entries) => {
                        stack.push(DebugPiece::Lit(")"));
                        for en in entries.iter().rev() {
                            match en {
                                StructAggregateEntry::Positional(ex)
                                | StructAggregateEntry::Named { value: ex, .. } => {
                                    stack.push(DebugPiece::Expr(ex));
                                    stack.push(DebugPiece::Lit(", "));
                                }
                            }
                        }
                        if let Some(a) = app {
                            push_list(&mut stack, &a.arguments, DebugPiece::Expr);
                        }
                        stack.push(DebugPiece::Lit("StructAggregate("));
                    }
                    Expr::StructReduct(_, app, target) => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::Expr(target));
                        stack.push(DebugPiece::Lit(", "));
                        push_list(&mut stack, &app.arguments, DebugPiece::Expr);
                        stack.push(DebugPiece::Lit("StructReduct("));
                    }
                    Expr::StructReconstruction(_, app, base, entries) => {
                        stack.push(DebugPiece::Lit(")"));
                        for en in entries.iter().rev() {
                            match en {
                                StructAggregateEntry::Positional(ex)
                                | StructAggregateEntry::Named { value: ex, .. } => {
                                    stack.push(DebugPiece::Expr(ex));
                                    stack.push(DebugPiece::Lit(", "));
                                }
                            }
                        }
                        stack.push(DebugPiece::Expr(base));
                        stack.push(DebugPiece::Lit(", "));
                        push_list(&mut stack, &app.arguments, DebugPiece::Expr);
                        stack.push(DebugPiece::Lit("StructReconstruction("));
                    }
                }
            }
            DebugPiece::Chain(c) => {
                if remaining == 0 {
                    f.write_str("<...>")?;
                    continue;
                }
                remaining -= 1;
                match c {
                    Chain::Base {
                        lhs,
                        sign,
                        relation,
                        rhs,
                    } => {
                        stack.push(DebugPiece::Lit(")"));
                        push_list(&mut stack, rhs, DebugPiece::Expr);
                        stack.push(DebugPiece::Lit(", "));
                        stack.push(DebugPiece::Rel(relation));
                        stack.push(DebugPiece::Lit(", "));
                        push_list(&mut stack, lhs, DebugPiece::Expr);
                        write!(f, "Chain::Base({sign:?}, ")?;
                    }
                    Chain::Cons {
                        lhs,
                        sign,
                        relation,
                        rest,
                    } => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::Chain(rest));
                        stack.push(DebugPiece::Lit(", "));
                        stack.push(DebugPiece::Rel(relation));
                        stack.push(DebugPiece::Lit(", "));
                        push_list(&mut stack, lhs, DebugPiece::Expr);
                        write!(f, "Chain::Cons({sign:?}, ")?;
                    }
                }
            }
            DebugPiece::Formula(fm) => {
                if remaining == 0 {
                    f.write_str("<...>")?;
                    continue;
                }
                remaining -= 1;
                match fm {
                    Formula::Chain(c) => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::Chain(c));
                        stack.push(DebugPiece::Lit("Chain("));
                    }
                    Formula::SetMap(_, _, fun, d, c) => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::Expr(c));
                        stack.push(DebugPiece::Lit(", "));
                        stack.push(DebugPiece::Expr(d));
                        stack.push(DebugPiece::Lit(", "));
                        stack.push(DebugPiece::Expr(fun));
                        stack.push(DebugPiece::Lit("SetMap("));
                    }
                    Formula::Expression(e) => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::Expr(e));
                        stack.push(DebugPiece::Lit("Expression("));
                    }
                    Formula::Predicate(_, p, m, args) => {
                        stack.push(DebugPiece::Lit(")"));
                        push_list(&mut stack, args, DebugPiece::Expr);
                        write!(f, "Predicate({p:?}, {m:?}, ")?;
                    }
                    Formula::Connected(_, c, l, r) => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::Formula(r));
                        stack.push(DebugPiece::Lit(", "));
                        stack.push(DebugPiece::Formula(l));
                        write!(f, "Connected({c:?}, ")?;
                    }
                    Formula::Neg(_, p) => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::Formula(p));
                        stack.push(DebugPiece::Lit("Neg("));
                    }
                    Formula::Quantified(_, q, vs, b, body) => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::Formula(body));
                        stack.push(DebugPiece::Lit(", "));
                        stack.push(DebugPiece::Bound(b));
                        stack.push(DebugPiece::Lit(", "));
                        stack.push(DebugPiece::Vars(vs));
                        write!(f, "Quantified({q:?}, ")?;
                    }
                    Formula::TypedQuantified(_, q, vs, ty, body) => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::Formula(body));
                        stack.push(DebugPiece::Lit(", "));
                        stack.push(DebugPiece::Type(ty));
                        stack.push(DebugPiece::Lit(", "));
                        stack.push(DebugPiece::Vars(vs));
                        write!(f, "TypedQuantified({q:?}, ")?;
                    }
                    Formula::Constant(_, c) => write!(f, "Constant({c:?})")?,
                }
            }
            DebugPiece::Term(t) => {
                if remaining == 0 {
                    f.write_str("<...>")?;
                    continue;
                }
                remaining -= 1;
                match t {
                    Term::Expr(e) => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::Expr(e));
                        stack.push(DebugPiece::Lit("Term::Expr("));
                    }
                    Term::Fun(fun) => {
                        stack.push(DebugPiece::Lit(")"));
                        push_list(&mut stack, &fun.args, DebugPiece::Term);
                        write!(f, "Term::Fun({:?}, ", fun.phrase.marker)?;
                    }
                    Term::Iota(_, v, s) => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::Stmt(s));
                        stack.push(DebugPiece::Lit(", "));
                        stack.push(DebugPiece::Var(v));
                        stack.push(DebugPiece::Lit("Term::Iota("));
                    }
                    Term::Quantified(q, _, np) => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::Np(np));
                        write!(f, "Term::Quantified({q:?}, ")?;
                    }
                }
            }
            DebugPiece::Stmt(s) => {
                if remaining == 0 {
                    f.write_str("<...>")?;
                    continue;
                }
                remaining -= 1;
                match s {
                    Stmt::Formula(fm) => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::Formula(fm));
                        stack.push(DebugPiece::Lit("Stmt::Formula("));
                    }
                    Stmt::VerbPhrase { args, verb } => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::Vp(verb));
                        stack.push(DebugPiece::Lit(", "));
                        push_list(&mut stack, args, DebugPiece::Term);
                        stack.push(DebugPiece::Lit("Stmt::VerbPhrase("));
                    }
                    Stmt::Noun {
                        polarity,
                        args,
                        noun,
                    } => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::Np(noun));
                        stack.push(DebugPiece::Lit(", "));
                        push_list(&mut stack, args, DebugPiece::Term);
                        write!(f, "Stmt::Noun({polarity:?}, ")?;
                    }
                    Stmt::Struct(t, snp) => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::Snp(snp));
                        stack.push(DebugPiece::Lit(", "));
                        stack.push(DebugPiece::Term(t));
                        stack.push(DebugPiece::Lit("Stmt::Struct("));
                    }
                    Stmt::ExactStruct(t, app) => {
                        stack.push(DebugPiece::Lit(")"));
                        push_list(&mut stack, &app.arguments, DebugPiece::Term);
                        stack.push(DebugPiece::Lit(", "));
                        stack.push(DebugPiece::Term(t));
                        stack.push(DebugPiece::Lit("Stmt::ExactStruct("));
                    }
                    Stmt::Neg(_, inner) => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::Stmt(inner));
                        stack.push(DebugPiece::Lit("Stmt::Neg("));
                    }
                    Stmt::Exists(_, np) => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::Np(np));
                        stack.push(DebugPiece::Lit("Stmt::Exists("));
                    }
                    Stmt::Connected {
                        connective,
                        left,
                        right,
                        ..
                    } => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::Stmt(right));
                        stack.push(DebugPiece::Lit(", "));
                        stack.push(DebugPiece::Stmt(left));
                        write!(f, "Stmt::Connected({connective:?}, ")?;
                    }
                    Stmt::QuantPhrase { phrase, body, .. } => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::Stmt(body));
                        stack.push(DebugPiece::Lit(", "));
                        stack.push(DebugPiece::Np(&phrase.noun_phrase));
                        write!(f, "Stmt::QuantPhrase({:?}, ", phrase.quantifier)?;
                    }
                    Stmt::SymbolicQuantified {
                        quantifier,
                        vars,
                        bound,
                        such_that,
                        body,
                        ..
                    } => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::Stmt(body));
                        stack.push(DebugPiece::Lit(", "));
                        if let Some(st_box) = such_that {
                            stack.push(DebugPiece::Stmt(st_box));
                            stack.push(DebugPiece::Lit(", "));
                        }
                        stack.push(DebugPiece::Bound(bound));
                        stack.push(DebugPiece::Lit(", "));
                        stack.push(DebugPiece::Vars(vars));
                        write!(f, "Stmt::SymbolicQuantified({quantifier:?}, ")?;
                    }
                }
            }
            DebugPiece::Proof(p) => {
                if remaining == 0 {
                    f.write_str("<...>")?;
                    continue;
                }
                remaining -= 1;
                match p {
                    Proof::Omitted(_) => f.write_str("Proof::Omitted")?,
                    Proof::QedEnd(end, j) => {
                        stack.push(DebugPiece::Lit(")"));
                        if let ProofEnd::Witness(_, ws) = end {
                            push_list(&mut stack, ws, DebugPiece::TypedExpr);
                        }
                        write!(f, "Proof::QedEnd({j:?}, ")?;
                    }
                    Proof::Contradiction(_, j) => write!(f, "Proof::Contradiction({j:?})")?,
                    Proof::ByCase(_, cs) => {
                        stack.push(DebugPiece::Lit(")"));
                        for c in cs.iter().rev() {
                            stack.push(DebugPiece::Proof(&c.proof));
                            stack.push(DebugPiece::Lit(" => "));
                            stack.push(DebugPiece::Stmt(&c.case_of));
                            stack.push(DebugPiece::Lit("; "));
                        }
                        stack.push(DebugPiece::Lit("Proof::ByCase("));
                    }
                    Proof::ByContradiction(_, inner) => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::Proof(inner));
                        stack.push(DebugPiece::Lit("Proof::ByContradiction("));
                    }
                    Proof::BySetInduction(_, opt_t, inner) => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::Proof(inner));
                        if let Some(t) = opt_t {
                            stack.push(DebugPiece::Lit(", "));
                            stack.push(DebugPiece::Term(t));
                        }
                        stack.push(DebugPiece::Lit("Proof::BySetInduction("));
                    }
                    Proof::ByOrdInduction(_, inner) => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::Proof(inner));
                        stack.push(DebugPiece::Lit("Proof::ByOrdInduction("));
                    }
                    Proof::ByStructuralInduction(_, v, cs) => {
                        stack.push(DebugPiece::Lit(")"));
                        for c in cs.iter().rev() {
                            stack.push(DebugPiece::Proof(&c.proof));
                            stack.push(DebugPiece::Lit(", "));
                        }
                        write!(f, "Proof::ByStructuralInduction({v:?}, ")?;
                    }
                    Proof::Assume(_, s, next) => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::Proof(next));
                        stack.push(DebugPiece::Lit(", "));
                        stack.push(DebugPiece::Stmt(s));
                        stack.push(DebugPiece::Lit("Proof::Assume("));
                    }
                    Proof::Fix(_, _, opt_s, next) => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::Proof(next));
                        if let Some(s) = opt_s {
                            stack.push(DebugPiece::Lit(", "));
                            stack.push(DebugPiece::Stmt(s));
                        }
                        stack.push(DebugPiece::Lit("Proof::Fix("));
                    }
                    Proof::Calc(_, _, calc, next) => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::Proof(next));
                        stack.push(DebugPiece::Lit(", "));
                        match calc {
                            Calc::RelationCalculation(start, links) => {
                                for lk in links.iter().rev() {
                                    stack.push(DebugPiece::Expr(&lk.rhs));
                                    stack.push(DebugPiece::Lit(", "));
                                }
                                stack.push(DebugPiece::Expr(start));
                            }
                            Calc::Biconditionals(start, rest) => {
                                for (fm, _) in rest.iter().rev() {
                                    stack.push(DebugPiece::Formula(fm));
                                    stack.push(DebugPiece::Lit(", "));
                                }
                                stack.push(DebugPiece::Formula(start));
                            }
                        }
                        stack.push(DebugPiece::Lit("Proof::Calc("));
                    }
                    Proof::TakeVar(_, vs, bd, s, j, next) => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::Proof(next));
                        stack.push(DebugPiece::Lit(", "));
                        stack.push(DebugPiece::Stmt(s));
                        stack.push(DebugPiece::Lit(", "));
                        stack.push(DebugPiece::Bound(bd));
                        write!(f, "Proof::TakeVar({vs:?}, {j:?}, ")?;
                    }
                    Proof::TakeTyped(_, vs, ty, s, j, next) => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::Proof(next));
                        stack.push(DebugPiece::Lit(", "));
                        stack.push(DebugPiece::Stmt(s));
                        stack.push(DebugPiece::Lit(", "));
                        stack.push(DebugPiece::Type(ty));
                        write!(f, "Proof::TakeTyped({vs:?}, {j:?}, ")?;
                    }
                    Proof::TakeNoun(_, np, j, next) => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::Proof(next));
                        stack.push(DebugPiece::Lit(", "));
                        stack.push(DebugPiece::Np(np));
                        write!(f, "Proof::TakeNoun({j:?}, ")?;
                    }
                    Proof::Have(_, s, j, next) => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::Proof(next));
                        stack.push(DebugPiece::Lit(", "));
                        stack.push(DebugPiece::Stmt(s));
                        write!(f, "Proof::Have({j:?}, ")?;
                    }
                    Proof::Since(_, s1, j1, _, s2, j2, next) => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::Proof(next));
                        stack.push(DebugPiece::Lit(", "));
                        stack.push(DebugPiece::Stmt(s2));
                        stack.push(DebugPiece::Lit(", "));
                        stack.push(DebugPiece::Stmt(s1));
                        write!(f, "Proof::Since({j1:?}, {j2:?}, ")?;
                    }
                    Proof::Suffices(_, s, j, next) => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::Proof(next));
                        stack.push(DebugPiece::Lit(", "));
                        stack.push(DebugPiece::Stmt(s));
                        write!(f, "Proof::Suffices({j:?}, ")?;
                    }
                    Proof::Subclaim(_, s, sub, next) => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::Proof(next));
                        stack.push(DebugPiece::Lit(", "));
                        stack.push(DebugPiece::Proof(sub));
                        stack.push(DebugPiece::Lit(", "));
                        stack.push(DebugPiece::Stmt(s));
                        stack.push(DebugPiece::Lit("Proof::Subclaim("));
                    }
                    Proof::Define(_, v, e, next) => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::Proof(next));
                        stack.push(DebugPiece::Lit(", "));
                        stack.push(DebugPiece::Expr(e));
                        write!(f, "Proof::Define({v:?}, ")?;
                    }
                    Proof::DefineTyped(_, v, ty, te, next) => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::Proof(next));
                        stack.push(DebugPiece::Lit(", "));
                        stack.push(DebugPiece::TypedExpr(te));
                        stack.push(DebugPiece::Lit(", "));
                        stack.push(DebugPiece::Type(ty));
                        write!(f, "Proof::DefineTyped({v:?}, ")?;
                    }
                    Proof::DefineFunction(_, fun, _, dom, _, body, next) => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::Proof(next));
                        stack.push(DebugPiece::Lit(", "));
                        stack.push(DebugPiece::Expr(body));
                        stack.push(DebugPiece::Lit(", "));
                        stack.push(DebugPiece::Expr(dom));
                        write!(f, "Proof::DefineFunction({fun:?}, ")?;
                    }
                    Proof::DefineFunctionLocal(_, fun, _, dom, _, _, branches, next) => {
                        stack.push(DebugPiece::Lit(")"));
                        stack.push(DebugPiece::Proof(next));
                        for (e, fm) in branches.iter().rev() {
                            stack.push(DebugPiece::Formula(fm));
                            stack.push(DebugPiece::Lit(", "));
                            stack.push(DebugPiece::Expr(e));
                            stack.push(DebugPiece::Lit(", "));
                        }
                        stack.push(DebugPiece::Expr(dom));
                        write!(f, "Proof::DefineFunctionLocal({fun:?}, ")?;
                    }
                }
            }
        }
    }
    Ok(())
}

impl fmt::Debug for Expr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt_ast(DebugPiece::Expr(self), f)
    }
}

impl fmt::Debug for Chain {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt_ast(DebugPiece::Chain(self), f)
    }
}

impl fmt::Debug for Formula {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt_ast(DebugPiece::Formula(self), f)
    }
}

impl fmt::Debug for Term {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt_ast(DebugPiece::Term(self), f)
    }
}

impl fmt::Debug for Stmt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt_ast(DebugPiece::Stmt(self), f)
    }
}

impl fmt::Debug for Proof {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt_ast(DebugPiece::Proof(self), f)
    }
}
