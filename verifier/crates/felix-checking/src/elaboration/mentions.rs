//! Iterative, shadowing-aware free variable queries.
use super::*;

fn filter_shadowed_vars(vars: &[String], shadowed: &[VarSymbol]) -> Vec<String> {
    vars.iter()
        .filter(|v| !shadowed.iter().any(|b| b.name_key() == **v))
        .cloned()
        .collect()
}

enum MentionNode<'a> {
    Expr(&'a Expr),
    TypedExpr(&'a TypedExpression),
    Relation(&'a Relation),
    Bound(&'a Bound),
    Chain(&'a Chain),
    Formula(&'a Formula),
    VerbPhrase(&'a VerbPhrase),
    NounPhrase(&'a NounPhrase),
    StructNounPhrase(&'a StructNounPhrase),
    Term(&'a Term),
    Stmt(&'a Stmt),
}

/// Iterative, stack-safe free-variable occurrence scan preserving exact left-to-right
/// traversal order across arbitrarily deep ASTs.
fn mentions_any_var_iter<'a>(root: MentionNode<'a>, vars: &[String]) -> Option<String> {
    if vars.is_empty() {
        return None;
    }
    let mut stack: Vec<(MentionNode<'a>, std::sync::Arc<[String]>)> =
        vec![(root, std::sync::Arc::from(vars))];
    while let Some((node, cur_vars)) = stack.pop() {
        if cur_vars.is_empty() {
            continue;
        }
        match node {
            MentionNode::Expr(expr) => match expr {
                Expr::Var(vs) => {
                    let k = vs.name_key();
                    if cur_vars.iter().any(|v| v == &k) {
                        return Some(k);
                    }
                }
                Expr::NaturalNumeral(..) | Expr::OpaqueInteger(..) | Expr::TypedConstant(..) => {}
                Expr::HigherApply(_, f, a, _) => {
                    stack.push((MentionNode::TypedExpr(a), cur_vars.clone()));
                    stack.push((MentionNode::TypedExpr(f), cur_vars));
                }
                Expr::Lambda(_, lvars, _, body) => {
                    let remaining: std::sync::Arc<[String]> =
                        filter_shadowed_vars(&cur_vars, lvars).into();
                    stack.push((MentionNode::TypedExpr(body), remaining));
                }
                Expr::Select(_, _, body) => {
                    stack.push((MentionNode::TypedExpr(body), cur_vars));
                }
                Expr::Op(_, _, args) | Expr::FiniteSet(_, args) => {
                    for a in args.iter().rev() {
                        stack.push((MentionNode::Expr(a), cur_vars.clone()));
                    }
                }
                Expr::StructOp(_, _, opt_owner) => {
                    if let Some(o) = opt_owner.as_deref() {
                        stack.push((MentionNode::Expr(o), cur_vars));
                    }
                }
                Expr::Sep(_, bv, dom, pred) => {
                    let remaining: std::sync::Arc<[String]> =
                        filter_shadowed_vars(&cur_vars, std::slice::from_ref(bv)).into();
                    stack.push((MentionNode::Stmt(pred), remaining));
                    stack.push((MentionNode::Expr(dom), cur_vars));
                }
                Expr::Replace(_, body, bounds, guard) => {
                    let mut remaining = cur_vars.to_vec();
                    let mut bound_pairs: Vec<(&Expr, std::sync::Arc<[String]>)> =
                        Vec::with_capacity(bounds.len());
                    for (bv, d) in bounds {
                        bound_pairs.push((d, std::sync::Arc::from(remaining.as_slice())));
                        let bk = bv.name_key();
                        remaining.retain(|v| v != &bk);
                    }
                    let rem_arc: std::sync::Arc<[String]> = remaining.into();
                    if let Some(g) = guard.as_deref() {
                        stack.push((MentionNode::Stmt(g), rem_arc.clone()));
                    }
                    stack.push((MentionNode::Expr(body), rem_arc));
                    for (d, d_vars) in bound_pairs.into_iter().rev() {
                        stack.push((MentionNode::Expr(d), d_vars));
                    }
                }
                Expr::ReplacePred(_, out_var, in_var, dom, pred) => {
                    let remaining: std::sync::Arc<[String]> =
                        filter_shadowed_vars(&cur_vars, &[out_var.clone(), in_var.clone()]).into();
                    stack.push((MentionNode::Stmt(pred), remaining));
                    stack.push((MentionNode::Expr(dom), cur_vars));
                }
                Expr::StructAggregate(_, opt_app, entries) => {
                    for e in entries.iter().rev() {
                        match e {
                            StructAggregateEntry::Positional(ex)
                            | StructAggregateEntry::Named { value: ex, .. } => {
                                stack.push((MentionNode::Expr(ex), cur_vars.clone()));
                            }
                        }
                    }
                    if let Some(app) = opt_app {
                        for a in app.arguments.iter().rev() {
                            stack.push((MentionNode::Expr(a), cur_vars.clone()));
                        }
                    }
                }
                Expr::StructReduct(_, app, t) => {
                    stack.push((MentionNode::Expr(t), cur_vars.clone()));
                    for a in app.arguments.iter().rev() {
                        stack.push((MentionNode::Expr(a), cur_vars.clone()));
                    }
                }
                Expr::StructReconstruction(_, app, base, entries) => {
                    for e in entries.iter().rev() {
                        match e {
                            StructAggregateEntry::Positional(ex)
                            | StructAggregateEntry::Named { value: ex, .. } => {
                                stack.push((MentionNode::Expr(ex), cur_vars.clone()));
                            }
                        }
                    }
                    stack.push((MentionNode::Expr(base), cur_vars.clone()));
                    for a in app.arguments.iter().rev() {
                        stack.push((MentionNode::Expr(a), cur_vars.clone()));
                    }
                }
            },
            MentionNode::TypedExpr(te) => match te {
                TypedExpression::Expr(e) => stack.push((MentionNode::Expr(e), cur_vars)),
                TypedExpression::Formula(f) => stack.push((MentionNode::Formula(f), cur_vars)),
            },
            MentionNode::Relation(rel) => match rel {
                Relation::Symbol(_, _, args) => {
                    for a in args.iter().rev() {
                        stack.push((MentionNode::Expr(a), cur_vars.clone()));
                    }
                }
                Relation::Expr(_, e) => stack.push((MentionNode::Expr(e), cur_vars)),
            },
            MentionNode::Bound(bound) => match bound {
                Bound::Unbounded => {}
                Bound::Bounded {
                    relation, target, ..
                } => {
                    stack.push((MentionNode::Expr(target), cur_vars.clone()));
                    stack.push((MentionNode::Relation(relation), cur_vars));
                }
            },
            MentionNode::Chain(chain) => match chain {
                Chain::Base {
                    lhs, relation, rhs, ..
                } => {
                    for e in rhs.iter().rev() {
                        stack.push((MentionNode::Expr(e), cur_vars.clone()));
                    }
                    stack.push((MentionNode::Relation(relation), cur_vars.clone()));
                    for e in lhs.iter().rev() {
                        stack.push((MentionNode::Expr(e), cur_vars.clone()));
                    }
                }
                Chain::Cons {
                    lhs,
                    relation,
                    rest,
                    ..
                } => {
                    stack.push((MentionNode::Chain(rest), cur_vars.clone()));
                    stack.push((MentionNode::Relation(relation), cur_vars.clone()));
                    for e in lhs.iter().rev() {
                        stack.push((MentionNode::Expr(e), cur_vars.clone()));
                    }
                }
            },
            MentionNode::Formula(formula) => match formula {
                Formula::Chain(chain) => stack.push((MentionNode::Chain(chain), cur_vars)),
                Formula::SetMap(_, _, f, dom, cod) => {
                    stack.push((MentionNode::Expr(cod), cur_vars.clone()));
                    stack.push((MentionNode::Expr(dom), cur_vars.clone()));
                    stack.push((MentionNode::Expr(f), cur_vars));
                }
                Formula::Expression(e) => stack.push((MentionNode::Expr(e), cur_vars)),
                Formula::Predicate(_, _, _, args) => {
                    for a in args.iter().rev() {
                        stack.push((MentionNode::Expr(a), cur_vars.clone()));
                    }
                }
                Formula::Connected(_, _, l, r) => {
                    stack.push((MentionNode::Formula(r), cur_vars.clone()));
                    stack.push((MentionNode::Formula(l), cur_vars));
                }
                Formula::Neg(_, inner) => stack.push((MentionNode::Formula(inner), cur_vars)),
                Formula::Quantified(_, _, qvars, bound, body) => {
                    let remaining: std::sync::Arc<[String]> =
                        filter_shadowed_vars(&cur_vars, qvars).into();
                    stack.push((MentionNode::Formula(body), remaining));
                    stack.push((MentionNode::Bound(bound), cur_vars));
                }
                Formula::TypedQuantified(_, _, qvars, _, body) => {
                    let remaining: std::sync::Arc<[String]> =
                        filter_shadowed_vars(&cur_vars, qvars).into();
                    stack.push((MentionNode::Formula(body), remaining));
                }
                Formula::Constant(..) => {}
            },
            MentionNode::VerbPhrase(vp) => match vp {
                VerbPhrase::Verb(v) | VerbPhrase::VerbNot(v) => {
                    for a in v.args.iter().rev() {
                        stack.push((MentionNode::Term(a), cur_vars.clone()));
                    }
                }
                VerbPhrase::Adj(adjs) | VerbPhrase::AdjNot(adjs) => {
                    for adj in adjs.iter().rev() {
                        for t in adj.args.iter().rev() {
                            stack.push((MentionNode::Term(t), cur_vars.clone()));
                        }
                    }
                }
            },
            MentionNode::NounPhrase(np) => {
                let remaining: std::sync::Arc<[String]> =
                    filter_shadowed_vars(&cur_vars, &np.names).into();
                if let Some(st) = np.such_that.as_deref() {
                    stack.push((MentionNode::Stmt(st), remaining.clone()));
                }
                for ar in np.right_adjs.iter().rev() {
                    match ar {
                        AdjR::Adj { args, .. } => {
                            for t in args.iter().rev() {
                                stack.push((MentionNode::Term(t), remaining.clone()));
                            }
                        }
                        AdjR::AttrThat(vp) => {
                            stack.push((MentionNode::VerbPhrase(vp), remaining.clone()));
                        }
                    }
                }
                for adj in np.left_adjs.iter().rev() {
                    for t in adj.args.iter().rev() {
                        stack.push((MentionNode::Term(t), remaining.clone()));
                    }
                }
                for t in np.noun.args.iter().rev() {
                    stack.push((MentionNode::Term(t), remaining.clone()));
                }
                stack.push((MentionNode::Bound(&np.bound), cur_vars));
            }
            MentionNode::StructNounPhrase(snp) => {
                if let Some(st) = snp.residual.as_deref() {
                    stack.push((MentionNode::Stmt(st), cur_vars.clone()));
                }
                for ar in snp.right_modifiers.iter().rev() {
                    match ar {
                        AdjR::Adj { args, .. } => {
                            for t in args.iter().rev() {
                                stack.push((MentionNode::Term(t), cur_vars.clone()));
                            }
                        }
                        AdjR::AttrThat(vp) => {
                            stack.push((MentionNode::VerbPhrase(vp), cur_vars.clone()));
                        }
                    }
                }
                for adj in snp.left_modifiers.iter().rev() {
                    for t in adj.args.iter().rev() {
                        stack.push((MentionNode::Term(t), cur_vars.clone()));
                    }
                }
                for t in snp.core.arguments.iter().rev() {
                    stack.push((MentionNode::Term(t), cur_vars.clone()));
                }
            }
            MentionNode::Term(term) => match term {
                Term::Expr(e) => stack.push((MentionNode::Expr(e), cur_vars)),
                Term::Fun(f) => {
                    for a in f.args.iter().rev() {
                        stack.push((MentionNode::Term(a), cur_vars.clone()));
                    }
                }
                Term::Iota(_, v, st) => {
                    let remaining: std::sync::Arc<[String]> =
                        filter_shadowed_vars(&cur_vars, std::slice::from_ref(v)).into();
                    stack.push((MentionNode::Stmt(st), remaining));
                }
                Term::Quantified(_, _, np) => {
                    stack.push((MentionNode::NounPhrase(np), cur_vars));
                }
            },
            MentionNode::Stmt(stmt) => match stmt {
                Stmt::Formula(f) => stack.push((MentionNode::Formula(f), cur_vars)),
                Stmt::VerbPhrase { args, verb } => {
                    stack.push((MentionNode::VerbPhrase(verb), cur_vars.clone()));
                    for a in args.iter().rev() {
                        stack.push((MentionNode::Term(a), cur_vars.clone()));
                    }
                }
                Stmt::Noun { args, noun, .. } => {
                    stack.push((MentionNode::NounPhrase(noun), cur_vars.clone()));
                    for a in args.iter().rev() {
                        stack.push((MentionNode::Term(a), cur_vars.clone()));
                    }
                }
                Stmt::Struct(subj, snp) => {
                    stack.push((MentionNode::StructNounPhrase(snp), cur_vars.clone()));
                    stack.push((MentionNode::Term(subj), cur_vars));
                }
                Stmt::ExactStruct(subj, app) => {
                    for t in app.arguments.iter().rev() {
                        stack.push((MentionNode::Term(t), cur_vars.clone()));
                    }
                    stack.push((MentionNode::Term(subj), cur_vars));
                }
                Stmt::Neg(_, inner) => stack.push((MentionNode::Stmt(inner), cur_vars)),
                Stmt::Exists(_, np) => stack.push((MentionNode::NounPhrase(np), cur_vars)),
                Stmt::Connected { left, right, .. } => {
                    stack.push((MentionNode::Stmt(right), cur_vars.clone()));
                    stack.push((MentionNode::Stmt(left), cur_vars));
                }
                Stmt::QuantPhrase { phrase, body, .. } => {
                    let remaining: std::sync::Arc<[String]> =
                        filter_shadowed_vars(&cur_vars, &phrase.noun_phrase.names).into();
                    stack.push((MentionNode::Stmt(body), remaining));
                    stack.push((MentionNode::NounPhrase(&phrase.noun_phrase), cur_vars));
                }
                Stmt::SymbolicQuantified {
                    vars: qvars,
                    bound,
                    such_that,
                    body,
                    ..
                } => {
                    let remaining: std::sync::Arc<[String]> =
                        filter_shadowed_vars(&cur_vars, qvars).into();
                    stack.push((MentionNode::Stmt(body), remaining.clone()));
                    if let Some(st) = such_that.as_deref() {
                        stack.push((MentionNode::Stmt(st), remaining));
                    }
                    stack.push((MentionNode::Bound(bound), cur_vars));
                }
            },
        }
    }
    None
}

pub fn expr_mentions_any_var(expr: &Expr, vars: &[String]) -> Option<String> {
    mentions_any_var_iter(MentionNode::Expr(expr), vars)
}

pub fn relation_mentions_any_var(rel: &Relation, vars: &[String]) -> Option<String> {
    mentions_any_var_iter(MentionNode::Relation(rel), vars)
}

pub fn term_mentions_any_var(term: &Term, vars: &[String]) -> Option<String> {
    mentions_any_var_iter(MentionNode::Term(term), vars)
}
