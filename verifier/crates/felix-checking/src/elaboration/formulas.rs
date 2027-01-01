//! Lower formulas, chains and relations.
use super::*;

pub(super) fn connect_terms(
    connective: Connective,
    l: CanonicalTerm<GlobalId>,
    r: CanonicalTerm<GlobalId>,
) -> CanonicalTerm<GlobalId> {
    match connective {
        Connective::Conjunction => CanonicalTerm::and(l, r),
        Connective::Disjunction => CanonicalTerm::or(l, r),
        Connective::Implication => CanonicalTerm::imp(l, r),
        Connective::Equivalence => CanonicalTerm::eq_term(CoreType::Prop, l, r),
        Connective::ExclusiveOr => CanonicalTerm::and(
            CanonicalTerm::or(l.clone(), r.clone()),
            CanonicalTerm::not(CanonicalTerm::and(l, r)),
        ),
        Connective::NegatedDisjunction => CanonicalTerm::not(CanonicalTerm::or(l, r)),
    }
}

pub(super) fn elaborate_formula_raw(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    formula: &Formula,
    env: ElaborationEnv<'_>,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    elaborate_formula_raw_ref(closure, scope, formula, &env, env.ast_depth)
}

pub(super) fn elaborate_formula_raw_ref(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    formula: &Formula,
    env: &ElaborationEnv<'_>,
    ast_depth: usize,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    elaborate_formula_raw_ref_inner(closure, scope, formula, env, ast_depth)
        .inspect_err(|_| env.record_error_location(formula.location()))
}

fn elaborate_formula_raw_ref_inner(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    formula: &Formula,
    env: &ElaborationEnv<'_>,
    ast_depth: usize,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    if ast_depth >= MAX_ELAB_AST_DEPTH {
        return Err(ElaborationError::UnsupportedSyntax(format!(
            "AST nesting depth limit ({MAX_ELAB_AST_DEPTH}) exceeded during elaboration"
        )));
    }
    let next_depth = ast_depth + 1;
    match formula {
        Formula::Constant(_, PropositionalConstant::Bottom) => Ok(CanonicalTerm::Falsum),
        Formula::Constant(_, PropositionalConstant::Top) => Ok(CanonicalTerm::Truth),
        Formula::Expression(e) => {
            elaborate_expr_raw(closure, scope, e, env.with_ast_depth(next_depth))
        }
        Formula::Neg(_, inner) => Ok(CanonicalTerm::not(elaborate_formula_raw_ref(
            closure, scope, inner, env, next_depth,
        )?)),
        Formula::Connected(_, conn, l, r) => {
            let lt = elaborate_formula_raw_ref(closure, scope, l, env, next_depth)?;
            let rt = statements::elaborate_connective_rhs(
                closure,
                scope,
                *conn,
                &lt,
                env.with_ast_depth(next_depth),
                |scope| elaborate_formula_raw_ref(closure, scope, r, env, next_depth),
            )?;
            Ok(connect_terms(*conn, lt, rt))
        }
        Formula::Chain(chain) => {
            elaborate_chain_raw(closure, scope, chain, env.with_ast_depth(next_depth))
        }
        Formula::Predicate(_, _, marker, args) => {
            elaborate_formula_predicate_raw(closure, scope, marker, args, env, next_depth)
        }
        Formula::TypedQuantified(_, quant, vars, ty, body) => {
            elaborate_formula_typed_quantified_raw(
                closure, scope, *quant, vars, ty, body, env, next_depth,
            )
        }
        Formula::Quantified(_, quant, vars, bound, body) => elaborate_formula_quantified_raw(
            closure, scope, *quant, vars, bound, body, env, next_depth,
        ),
        Formula::SetMap(loc, funs, f_expr, dom_expr, cod_expr) => elaborate_formula_set_map_raw(
            closure,
            scope,
            loc,
            funs.as_ref(),
            f_expr,
            dom_expr,
            cod_expr,
            env,
            next_depth,
        ),
    }
}

#[inline(never)]
fn elaborate_formula_predicate_raw(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    marker: &Marker,
    args: &[Expr],
    env: &ElaborationEnv<'_>,
    ast_depth: usize,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    let sub_env = env.with_ast_depth(ast_depth);
    let info = closure
        .lookup_name(&marker.0)
        .ok_or_else(|| ElaborationError::UnknownSymbol(marker.0.clone()))?;
    let arg_structs: Vec<Option<String>> = args
        .iter()
        .map(|a| expr_struct_marker(a, closure, scope, sub_env))
        .collect();
    check_global_struct_soundness(closure, sub_env, info.id, &arg_structs, &marker.0)?;
    let mut elab_args = Vec::with_capacity(args.len());
    for a in args {
        elab_args.push(elaborate_expr_raw(closure, scope, a, sub_env)?);
    }
    apply_global_with_contracts(
        info.id,
        &info.core_type,
        &marker.0,
        elab_args,
        scope,
        sub_env,
    )
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn elaborate_formula_typed_quantified_raw(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    quant: Quantifier,
    vars: &[VarSymbol],
    ty: &felix_syntax::ConcreteType,
    body: &Formula,
    env: &ElaborationEnv<'_>,
    ast_depth: usize,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    ensure_distinct_var_symbols_iter(vars, *env)?;
    for v in vars {
        scope.ensure_fresh_binder_located(&v.name_key(), Some(v.location()), *env)?;
    }
    let core_ty = ty.to_core_type();
    for v in vars {
        scope.push_located(v.name_key(), core_ty.clone(), Some(v.location().clone()));
    }
    let body_res = elaborate_formula_raw_ref(closure, scope, body, env, ast_depth);
    for _ in vars {
        scope.pop();
    }
    let mut acc = body_res?;
    for _ in vars {
        acc = match quant {
            Quantifier::Universally => CanonicalTerm::forall(core_ty.clone(), acc),
            Quantifier::Existentially | Quantifier::Nonexistentially => {
                CanonicalTerm::exists(core_ty.clone(), acc)
            }
        };
    }
    if quant == Quantifier::Nonexistentially {
        acc = CanonicalTerm::not(acc);
    }
    Ok(acc)
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn elaborate_formula_quantified_raw(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    quant: Quantifier,
    vars: &[VarSymbol],
    bound: &Bound,
    body: &Formula,
    env: &ElaborationEnv<'_>,
    ast_depth: usize,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    let stmt_body = Stmt::Formula(body.clone());
    elaborate_quantified_stmt(
        closure,
        scope,
        quant,
        vars,
        bound,
        None,
        &stmt_body,
        env.with_ast_depth(ast_depth),
    )
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn elaborate_formula_set_map_raw(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    loc: &felix_syntax::Location,
    funs: Option<&Marker>,
    f_expr: &Expr,
    dom_expr: &Expr,
    cod_expr: &Expr,
    env: &ElaborationEnv<'_>,
    ast_depth: usize,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    // Desugar `f : A \to B` identically to Haskell `Raw.setMapFormulaChain`:
    // `f \in \funs(A, B)`. This shares both `Expr::Op` (`is_set_only_op("funs")`
    // structure-soundness guards and `UnknownSymbol("funs")` rejection when `funs`
    // is absent) and `elaborate_chain_raw`.
    let funs_expr = Expr::Op(
        loc.clone(),
        MixfixItem {
            pattern: Pattern(vec![Some(Token::Command("funs".into())), None, None]),
            marker: funs
                .cloned()
                .ok_or_else(|| ElaborationError::UnknownSymbol("funs".into()))?,
            assoc: Associativity::NonAssoc,
        },
        vec![dom_expr.clone(), cod_expr.clone()],
    );
    let chain = Chain::Base {
        lhs: vec![f_expr.clone()],
        sign: Sign::Positive,
        relation: Relation::Symbol(
            loc.clone(),
            RelationSymbol {
                token: Token::Command("in".into()),
                parameter_arity: 0,
                marker: Marker("in".into()),
            },
            Vec::new(),
        ),
        rhs: vec![funs_expr],
    };
    elaborate_chain_raw(closure, scope, &chain, env.with_ast_depth(ast_depth))
}

pub(super) fn prepare_chain_relation(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    relation: &Relation,
    env: ElaborationEnv<'_>,
) -> Result<PreparedRelation, ElaborationError> {
    match relation {
        Relation::Symbol(_, sym, params) => {
            let mut elab_params = Vec::with_capacity(params.len());
            for p in params {
                elab_params.push(elaborate_expr_raw(closure, scope, p, env)?);
            }
            Ok(PreparedRelation::Symbol {
                sym: sym.clone(),
                params: elab_params,
            })
        }
        Relation::Expr(_, rel_expr) => Ok(PreparedRelation::Expr(elaborate_expr_raw(
            closure, scope, rel_expr, env,
        )?)),
    }
}

type Core = CanonicalTerm<GlobalId>;

/// An explicit relation after its parameters, receiver, sign and operand
/// adjustments have been resolved in the source scope.
enum Predicate {
    Equality(CoreType),
    Application(Core),
    PairMember(Core),
}

struct ResolvedRelation {
    predicate: Predicate,
    negated: bool,
    sign: Sign,
    projections: [Option<Core>; 2],
}

fn lifted(term: &Core, shift: usize) -> Core {
    if shift == 0 {
        term.clone()
    } else {
        felix_core::shift_canonical(shift, 0, term)
    }
}

fn project(projection: &Option<Core>, term: Core, shift: usize) -> Core {
    match projection {
        Some(f) => Core::app(lifted(f, shift), term),
        None => term,
    }
}

impl ResolvedRelation {
    /// The same application builds the actual proposition and, for calculations,
    /// the predicate under two binders. Only operands vary. In particular an
    /// operand also appearing as a parameter is *not* abstracted there.
    fn apply(&self, left: Core, right: Core, shift: usize) -> Core {
        let left = project(&self.projections[0], left, shift);
        let right = project(&self.projections[1], right, shift);
        let base = match &self.predicate {
            Predicate::Equality(ty) => Core::eq_term(ty.clone(), left, right),
            Predicate::Application(head) => Core::app(Core::app(lifted(head, shift), left), right),
            Predicate::PairMember(relation) => {
                let pair = Core::app(
                    Core::app(Core::Intrinsic(CoreIntrinsicTag::OrderedPair), left),
                    right,
                );
                Core::app(
                    Core::app(Core::Intrinsic(CoreIntrinsicTag::Member), pair),
                    lifted(relation, shift),
                )
            }
        };
        let base = if self.negated { Core::not(base) } else { base };
        match self.sign {
            Sign::Positive => base,
            Sign::Negative => Core::not(base),
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn resolve_relation(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    sign: Sign,
    projections: [Option<Core>; 2],
    prepared: &PreparedRelation,
    left: &Core,
    right: &Core,
    env: ElaborationEnv<'_>,
) -> Result<ResolvedRelation, ElaborationError> {
    let (predicate, negated) = match prepared {
        PreparedRelation::Symbol { sym, params } => {
            if let Some(fixed) = fixed_semantic_relation(sym) {
                match fixed {
                    FixedSemanticMeaning::Equality | FixedSemanticMeaning::Disequality => (
                        Predicate::Equality(infer_term_type(closure, scope, left)),
                        matches!(fixed, FixedSemanticMeaning::Disequality),
                    ),
                    FixedSemanticMeaning::Intrinsic(tag)
                    | FixedSemanticMeaning::NegatedIntrinsic(tag) => (
                        Predicate::Application(Core::Intrinsic(tag)),
                        matches!(fixed, FixedSemanticMeaning::NegatedIntrinsic(_)),
                    ),
                }
            } else {
                let info = closure
                    .lookup_name(&sym.marker.0)
                    .ok_or_else(|| ElaborationError::UnknownSymbol(sym.marker.0.clone()))?;
                let head = terms::global_application_prefix(
                    info.id,
                    &sym.marker.0,
                    params.clone(),
                    &[
                        project(&projections[0], left.clone(), 0),
                        project(&projections[1], right.clone(), 0),
                    ],
                    scope,
                    env,
                )?;
                (Predicate::Application(head), false)
            }
        }
        PreparedRelation::Expr(r) => (Predicate::PairMember(r.clone()), false),
    };
    Ok(ResolvedRelation {
        predicate,
        negated,
        sign,
        projections,
    })
}

pub(crate) struct ChainOperand {
    raw: Core,
    marker: Option<String>,
}

pub(crate) fn elaborate_chain_operand(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    expr: &Expr,
    env: ElaborationEnv<'_>,
) -> Result<ChainOperand, ElaborationError> {
    Ok(ChainOperand {
        marker: expr_struct_marker(expr, closure, scope, env),
        raw: elaborate_expr_raw(closure, scope, expr, env)?,
    })
}

#[allow(clippy::too_many_arguments)]
fn resolve_chain_link(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    sign: Sign,
    source: &Relation,
    prepared: &PreparedRelation,
    left: &ChainOperand,
    right: &ChainOperand,
    env: ElaborationEnv<'_>,
) -> Result<ResolvedRelation, ElaborationError> {
    check_relation_struct_soundness(
        source,
        left.marker.clone(),
        right.marker.clone(),
        closure,
        scope,
        env,
    )?;
    let projections = [
        structures::relation_operand_projection(closure, scope, source, &left.raw, false, env)?,
        structures::relation_operand_projection(closure, scope, source, &right.raw, true, env)?,
    ];
    resolve_relation(
        closure,
        scope,
        sign,
        projections,
        prepared,
        &left.raw,
        &right.raw,
        env,
    )
}

pub(crate) struct CalculationLink {
    pub(crate) left: Core,
    pub(crate) right: Core,
    pub(crate) relator: Core,
    pub(crate) proposition: ScopedCheckedCore<GlobalId>,
}

pub(crate) fn elaborate_calculation_link(
    closure: &ObjectClosure,
    gt: &GlobalTyping<GlobalId>,
    scope: &mut ElaborationScope,
    left: &ChainOperand,
    right: &ChainOperand,
    link: &felix_syntax::abstract_ast::CalcRelationLink,
    env: ElaborationEnv<'_>,
) -> Result<CalculationLink, ElaborationError> {
    let prepared = prepare_chain_relation(closure, scope, &link.relation, env)?;
    let resolved = resolve_chain_link(
        closure,
        scope,
        link.sign,
        &link.relation,
        &prepared,
        left,
        right,
        env,
    )?;
    let raw = resolved.apply(left.raw.clone(), right.raw.clone(), 0);
    let proposition = finalize_and_check_elaborated_term(closure, gt, scope, raw, env)?;
    let abstracted = Core::lam(
        infer_term_type(closure, scope, &left.raw),
        Core::lam(
            infer_term_type(closure, scope, &right.raw),
            resolved.apply(Core::Bound(1), Core::Bound(0), 2),
        ),
    );
    let expand = |term: &Core| match env.abbreviations {
        Some(abbrs) => inline_abbreviations(term, abbrs, 0),
        None => Ok(term.clone()),
    };
    Ok(CalculationLink {
        left: expand(&left.raw)?,
        right: expand(&right.raw)?,
        relator: expand(&abstracted)?,
        proposition,
    })
}

fn elaborate_chain_raw(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    chain: &Chain,
    env: ElaborationEnv<'_>,
) -> Result<Core, ElaborationError> {
    let operands = |scope: &mut ElaborationScope, group: &[Expr]| {
        group
            .iter()
            .map(|e| elaborate_chain_operand(closure, scope, e, env))
            .collect::<Result<Vec<_>, _>>()
    };
    fn lhs(chain: &Chain) -> &[Expr] {
        match chain {
            Chain::Base { lhs, .. } | Chain::Cons { lhs, .. } => lhs.as_slice(),
        }
    }
    let mut parts = Vec::new();
    let mut cur = chain;
    let mut left = operands(scope, lhs(cur))?;
    loop {
        let (sign, source, rhs, next) = match cur {
            Chain::Base {
                sign,
                relation,
                rhs,
                ..
            } => (*sign, relation, rhs.as_slice(), None),
            Chain::Cons {
                sign,
                relation,
                rest,
                ..
            } => (*sign, relation, lhs(rest), Some(rest.as_ref())),
        };
        let right = operands(scope, rhs)?;
        let prepared = prepare_chain_relation(closure, scope, source, env)?;
        for l in &left {
            for r in &right {
                let resolved =
                    resolve_chain_link(closure, scope, sign, source, &prepared, l, r, env)?;
                parts.push(resolved.apply(l.raw.clone(), r.raw.clone(), 0));
            }
        }
        let Some(rest) = next else { break };
        left = right;
        cur = rest;
    }
    Ok(Core::conjunction(parts))
}

pub(super) fn infer_term_type(
    closure: &ObjectClosure,
    scope: &ElaborationScope,
    term: &CanonicalTerm<GlobalId>,
) -> CoreType {
    enum Step {
        LamDom(CoreType),
        AppCod,
    }
    let mut extra_binders: Vec<CoreType> = Vec::new();
    let mut steps: Vec<Step> = Vec::new();
    let mut cur = term;
    let mut ty = loop {
        match cur {
            CanonicalTerm::Bound(i) => {
                let found = if *i < extra_binders.len() {
                    Some(extra_binders[extra_binders.len() - 1 - *i].clone())
                } else {
                    let outer = *i - extra_binders.len();
                    scope.type_at_debruijn(outer).cloned()
                };
                break found.unwrap_or(CoreType::Set);
            }
            CanonicalTerm::Global(id) => {
                break closure
                    .lookup_id(*id)
                    .map(|info| info.core_type.clone())
                    .unwrap_or(CoreType::Set);
            }
            CanonicalTerm::Intrinsic(tag) => break tag.core_type(),
            CanonicalTerm::LogicalSelect(ty) => {
                break CoreType::arrow(CoreType::arrow(ty.clone(), CoreType::Prop), ty.clone());
            }
            CanonicalTerm::OpaqueInteger(_) => break CoreType::Set,
            CanonicalTerm::App(f, _) => {
                steps.push(Step::AppCod);
                cur = f;
            }
            CanonicalTerm::Lam(dom, body) => {
                extra_binders.push(dom.clone());
                steps.push(Step::LamDom(dom.clone()));
                cur = body;
            }
            CanonicalTerm::Falsum
            | CanonicalTerm::Truth
            | CanonicalTerm::Not(_)
            | CanonicalTerm::And(_, _)
            | CanonicalTerm::Or(_, _)
            | CanonicalTerm::Imp(_, _)
            | CanonicalTerm::Eq(_, _, _)
            | CanonicalTerm::Forall(_, _)
            | CanonicalTerm::Exists(_, _) => break CoreType::Prop,
        }
    };
    while let Some(step) = steps.pop() {
        match step {
            Step::LamDom(dom) => {
                ty = CoreType::arrow(dom, ty);
            }
            Step::AppCod => {
                if let CoreType::Arrow(_, ref cod) = ty {
                    ty = (**cod).clone();
                }
            }
        }
    }
    ty
}

pub(super) fn apply_relation_raw(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    sign: Sign,
    rel: &Relation,
    left: CanonicalTerm<GlobalId>,
    right: CanonicalTerm<GlobalId>,
    env: ElaborationEnv<'_>,
) -> Result<CanonicalTerm<GlobalId>, ElaborationError> {
    let prepared = prepare_chain_relation(closure, scope, rel, env)?;
    let projections = [
        structures::relation_operand_projection(closure, scope, rel, &left, false, env)?,
        structures::relation_operand_projection(closure, scope, rel, &right, true, env)?,
    ];
    apply_projected_relation(
        closure,
        scope,
        sign,
        projections,
        &prepared,
        left,
        right,
        env,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn apply_projected_relation(
    closure: &ObjectClosure,
    scope: &mut ElaborationScope,
    sign: Sign,
    projections: [Option<Core>; 2],
    prepared: &PreparedRelation,
    left: Core,
    right: Core,
    env: ElaborationEnv<'_>,
) -> Result<Core, ElaborationError> {
    let relation = resolve_relation(
        closure,
        scope,
        sign,
        projections,
        prepared,
        &left,
        &right,
        env,
    )?;
    Ok(relation.apply(left, right, 0))
}
