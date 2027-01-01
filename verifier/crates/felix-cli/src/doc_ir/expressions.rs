use super::*;

impl LowerCtx<'_> {
    pub(super) fn lower_expr(&mut self, expr: &Expr) -> Vec<DocNode> {
        self.nested(|ctx| ctx.lower_expr_inner(expr))
    }

    fn lower_expr_inner(&mut self, expr: &Expr) -> Vec<DocNode> {
        match expr {
            Expr::Var(v) => vec![self.var_ref_node(v)],
            Expr::NaturalNumeral(_, n) => vec![DocNode::Num(n.to_string())],
            Expr::OpaqueInteger(_, n) => vec![DocNode::Num(n.0.to_string())],
            Expr::TypedConstant(_, tok, _) => {
                let target = self
                    .record_ref(self.syms.resolve_typed_const(tok))
                    .or_else(|| Some("builtin#const".to_string()));
                let label = format_math_token(tok);
                vec![DocNode::MathHint {
                    kind: MathHintKind::Const,
                    marker: label.clone(),
                    fallback: label,
                    target,
                    neg: false,
                    self_head: false,
                    args: Vec::new(),
                }]
            }
            Expr::HigherApply(_, fun, arg, source) => {
                if let Some(spec) = source {
                    if let Some(hint) = self.lower_binding(spec, fun, arg) {
                        return vec![hint];
                    }
                }
                let mut out = self.lower_typed_expr_math(fun);
                let arg_nodes = self.lower_typed_expr_math(arg);
                out.push(DocNode::Fence {
                    left: "(".to_string(),
                    right: ")".to_string(),
                    target: None,
                    children: arg_nodes,
                });
                out
            }
            Expr::Lambda(_, vars, ty, body) => {
                self.vars.push_scope();
                let mut out = vec![sym("λ", Some("builtin#lambda"))];
                out.extend(self.bind_vars_with_type(vars, ty, "Lambda parameter"));
                out.push(sym(".", None));
                out.extend(self.lower_typed_expr_math(body));
                self.vars.pop_scope();
                out
            }
            Expr::Select(_, opt_ty, body) => {
                let mut out = vec![sym("ε", Some("builtin#select"))];
                if let Some(ty) = opt_ty {
                    out.push(DocNode::Type(Self::format_type(ty)));
                }
                out.push(DocNode::Fence {
                    left: "(".to_string(),
                    right: ")".to_string(),
                    target: None,
                    children: self.lower_typed_expr_math(body),
                });
                out
            }
            Expr::Op(_, item, args) => {
                let target = self
                    .record_ref(self.syms.resolve_marker(&item.marker.0))
                    .or_else(|| (item.marker.0 == "sep").then(|| "builtin#sep".to_owned()));
                let lowered_args: Vec<Vec<DocNode>> =
                    args.iter().map(|a| self.lower_expr(a)).collect();
                vec![DocNode::MathHint {
                    kind: MathHintKind::Operator,
                    marker: item.marker.0.clone(),
                    fallback: format_pattern_fallback(&item.pattern),
                    target,
                    neg: false,
                    self_head: false,
                    args: lowered_args,
                }]
            }
            Expr::StructOp(_, sym_op, owner) => {
                let target = self.record_ref(self.syms.resolve_struct_op(&sym_op.0));
                let args = match owner {
                    Some(o) => vec![self.lower_expr(o)],
                    None => Vec::new(),
                };
                vec![DocNode::MathHint {
                    kind: MathHintKind::StructOp,
                    marker: sym_op.0.clone(),
                    fallback: sym_op.0.clone(),
                    target,
                    neg: false,
                    self_head: false,
                    args,
                }]
            }
            Expr::FiniteSet(_, elems) => {
                if elems.is_empty() {
                    let target = self.record_ref(self.syms.resolve_marker("emptyset"));
                    vec![DocNode::MathHint {
                        kind: MathHintKind::Operator,
                        marker: "emptyset".to_string(),
                        fallback: "∅".to_string(),
                        target,
                        neg: false,
                        self_head: false,
                        args: Vec::new(),
                    }]
                } else {
                    let mut inner = Vec::new();
                    for (i, e) in elems.iter().enumerate() {
                        if i > 0 {
                            inner.push(sym(",", None));
                        }
                        inner.extend(self.lower_expr(e));
                    }
                    vec![DocNode::Fence {
                        left: "{".to_string(),
                        right: "}".to_string(),
                        target: Some("builtin#finiteset"),
                        children: inner,
                    }]
                }
            }
            Expr::Sep(_, var, dom, pred) => {
                let dom_nodes = self.lower_expr(dom);
                self.vars.push_scope();
                let mut desc_math = vec![plain_var_node(var, None), sym("∈", Some("builtin#elem"))];
                desc_math.extend(dom_nodes.clone());
                let v_node = self.bind_var_node(
                    var,
                    "Comprehension variable",
                    vec![DocNode::Math(desc_math)],
                );
                let mut lhs = vec![v_node, sym("∈", Some("builtin#elem"))];
                lhs.extend(dom_nodes);
                let rhs = self.lower_stmt(pred);
                self.vars.pop_scope();
                vec![DocNode::SetComp {
                    target: "builtin#sep",
                    lhs,
                    rhs,
                }]
            }
            Expr::Replace(_, body, bounds, guard) => {
                self.vars.push_scope();
                let mut rhs_math = Vec::new();
                for (i, (v, dom)) in bounds.iter().enumerate() {
                    if i > 0 {
                        rhs_math.push(sym(",", None));
                    }
                    let dom_nodes = self.lower_expr(dom);
                    let mut desc_math =
                        vec![plain_var_node(v, None), sym("∈", Some("builtin#elem"))];
                    desc_math.extend(dom_nodes.clone());
                    let v_node = self.bind_var_node(
                        v,
                        "Replacement variable",
                        vec![DocNode::Math(desc_math)],
                    );
                    rhs_math.push(v_node);
                    rhs_math.push(sym("∈", Some("builtin#elem")));
                    rhs_math.extend(dom_nodes);
                }
                let lhs = self.lower_expr(body);
                let mut rhs = vec![DocNode::Math(rhs_math)];
                if let Some(g) = guard {
                    rhs.push(DocNode::Txt("; ".to_string()));
                    rhs.extend(self.lower_stmt(g));
                }
                self.vars.pop_scope();
                vec![DocNode::SetComp {
                    target: "builtin#repl",
                    lhs,
                    rhs,
                }]
            }
            Expr::ReplacePred(_, out_var, in_var, dom, pred) => {
                let dom_nodes = self.lower_expr(dom);
                self.vars.push_scope();
                let out_v = self.bind_var_node(
                    out_var,
                    "Replacement output",
                    vec![DocNode::Math(vec![
                        plain_var_node(out_var, None),
                        sym(":", Some("builtin#type_ann")),
                        DocNode::Type("Set".to_string()),
                    ])],
                );
                let mut in_desc =
                    vec![plain_var_node(in_var, None), sym("∈", Some("builtin#elem"))];
                in_desc.extend(dom_nodes.clone());
                let in_v =
                    self.bind_var_node(in_var, "Replacement input", vec![DocNode::Math(in_desc)]);
                let mut q_math = vec![in_v, sym("∈", Some("builtin#elem"))];
                q_math.extend(dom_nodes);
                let mut rhs = vec![
                    kw("there exists", "builtin#exists"),
                    DocNode::Txt(" ".to_string()),
                    DocNode::Math(q_math),
                    DocNode::Txt(" ".to_string()),
                    kw("such that", "builtin#such_that"),
                    DocNode::Txt(" ".to_string()),
                ];
                rhs.extend(self.lower_stmt(pred));
                self.vars.pop_scope();
                vec![DocNode::SetComp {
                    target: "builtin#repl",
                    lhs: vec![out_v],
                    rhs,
                }]
            }
            Expr::StructAggregate(_, opt_app, entries) => {
                let mut inner = Vec::new();
                for (i, entry) in entries.iter().enumerate() {
                    if i > 0 {
                        inner.push(sym(",", None));
                    }
                    match entry {
                        StructAggregateEntry::Positional(e) => inner.extend(self.lower_expr(e)),
                        StructAggregateEntry::Named { symbol, value, .. } => {
                            let target = self.record_ref(self.syms.resolve_struct_op(&symbol.0));
                            inner.push(DocNode::MathHint {
                                kind: MathHintKind::StructOp,
                                marker: symbol.0.clone(),
                                fallback: symbol.0.clone(),
                                target,
                                neg: false,
                                self_head: false,
                                args: Vec::new(),
                            });
                            inner.push(sym("↦", Some("builtin#struct_agg")));
                            inner.extend(self.lower_expr(value));
                        }
                    }
                }
                let mut out = vec![DocNode::Fence {
                    left: "⟨".to_string(),
                    right: "⟩".to_string(),
                    target: Some("builtin#struct_agg"),
                    children: inner,
                }];
                if let Some(app) = opt_app {
                    let target = self.record_ref(self.syms.resolve_marker(&app.phrase.marker.0));
                    out.push(DocNode::Ref {
                        target,
                        kind: "struct",
                        label: Some(app.phrase.marker.0.clone()),
                        self_head: false,
                        children: vec![sym(format_pattern_fallback(&app.phrase.pattern.sg), None)],
                    });
                }
                out
            }
            Expr::StructReduct(_, app, base) => {
                let mut inner = self.lower_expr(base);
                inner.push(sym("↾", Some("builtin#struct_reduct")));
                let target = self.record_ref(self.syms.resolve_marker(&app.phrase.marker.0));
                inner.push(DocNode::Ref {
                    target,
                    kind: "struct",
                    label: Some(app.phrase.marker.0.clone()),
                    self_head: false,
                    children: vec![sym(format_pattern_fallback(&app.phrase.pattern.sg), None)],
                });
                vec![DocNode::Grp(inner)]
            }
            Expr::StructReconstruction(_, app, base, entries) => {
                let mut inner = self.lower_expr(base);
                inner.push(sym("with", Some("builtin#struct_agg")));
                for (i, entry) in entries.iter().enumerate() {
                    if i > 0 {
                        inner.push(sym(",", None));
                    }
                    match entry {
                        StructAggregateEntry::Positional(e) => inner.extend(self.lower_expr(e)),
                        StructAggregateEntry::Named { symbol, value, .. } => {
                            let f_target = self.record_ref(self.syms.resolve_struct_op(&symbol.0));
                            inner.push(DocNode::MathHint {
                                kind: MathHintKind::StructOp,
                                marker: symbol.0.clone(),
                                fallback: symbol.0.clone(),
                                target: f_target,
                                neg: false,
                                self_head: false,
                                args: Vec::new(),
                            });
                            inner.push(sym("↦", Some("builtin#struct_agg")));
                            inner.extend(self.lower_expr(value));
                        }
                    }
                }
                let target = self.record_ref(self.syms.resolve_marker(&app.phrase.marker.0));
                let mut out = vec![DocNode::Fence {
                    left: "⟨".to_string(),
                    right: "⟩".to_string(),
                    target: Some("builtin#struct_agg"),
                    children: inner,
                }];
                out.push(DocNode::Ref {
                    target,
                    kind: "struct",
                    label: Some(app.phrase.marker.0.clone()),
                    self_head: false,
                    children: vec![sym(format_pattern_fallback(&app.phrase.pattern.sg), None)],
                });
                out
            }
        }
    }

    /// Recover the source slots from the checked lowering shape. Render ordinary
    /// arguments outside the index scope, even when they follow its name.
    fn lower_binding(
        &mut self,
        spec: &felix_syntax::abstract_ast::BindingNotation,
        mut head: &TypedExpression,
        last: &TypedExpression,
    ) -> Option<DocNode> {
        let TypedExpression::Expr(lambda) = last else {
            return None;
        };
        let Expr::Lambda(_, vars, _, body) = lambda.as_ref() else {
            return None;
        };
        let [index] = vars.as_slice() else {
            return None;
        };
        let mut outer = Vec::new();
        let token = loop {
            let TypedExpression::Expr(e) = head else {
                return None;
            };
            match e.as_ref() {
                Expr::HigherApply(_, f, arg, None) => {
                    outer.push(arg);
                    head = f;
                }
                Expr::TypedConstant(_, token, _) => break token,
                _ => return None,
            }
        };
        if outer.len() + 2 != spec.arity || !(1..spec.arity).contains(&spec.slot) {
            return None;
        }
        let target = self.record_ref(self.syms.resolve_typed_const(token));
        let mut args: Vec<_> = outer
            .into_iter()
            .rev()
            .map(|a| self.lower_typed_expr_math(a))
            .collect();
        self.vars.push_scope();
        let var = self.bind_var_node(index, "Bound index", Vec::new());
        args.insert(spec.slot - 1, vec![var]);
        args.push(self.lower_typed_expr_math(body));
        self.vars.pop_scope();
        Some(DocNode::MathHint {
            kind: MathHintKind::Operator,
            marker: spec.marker.0.clone(),
            fallback: spec.command.clone(),
            target,
            neg: false,
            self_head: false,
            args,
        })
    }

    pub(super) fn lower_typed_expr_math(&mut self, te: &TypedExpression) -> Vec<DocNode> {
        match te {
            TypedExpression::Expr(e) => self.lower_expr(e),
            TypedExpression::Formula(f) => self.lower_formula_math(f),
        }
    }

    fn lower_expr_list(&mut self, exprs: &[Expr]) -> Vec<DocNode> {
        let mut out = Vec::new();
        for (i, e) in exprs.iter().enumerate() {
            if i > 0 {
                out.push(sym(",", None));
            }
            out.extend(self.lower_expr(e));
        }
        out
    }

    fn resolve_relation_target(&mut self, marker: &str, neg: bool) -> Option<String> {
        if let Some(found) = self.syms.resolve_marker(marker) {
            return self.record_ref(Some(found));
        }
        let builtin = match (marker, neg) {
            ("elem", false) | ("notelem", true) => Some("builtin#elem"),
            ("elem", true) | ("notelem", false) => Some("builtin#notin"),
            ("eq", false) => Some("builtin#eq"),
            ("eq", true) | ("neq", false) => Some("builtin#neq"),
            ("neq", true) => Some("builtin#eq"),
            _ => None,
        };
        builtin.map(ToString::to_string)
    }

    pub(super) fn lower_relation(&mut self, rel: &Relation, sign: Sign) -> DocNode {
        let neg = sign == Sign::Negative;
        match rel {
            Relation::Symbol(_, rel_sym, params) => {
                let target = self.resolve_relation_target(&rel_sym.marker.0, neg);
                let args: Vec<Vec<DocNode>> = params.iter().map(|p| self.lower_expr(p)).collect();
                DocNode::MathHint {
                    kind: MathHintKind::Relation,
                    marker: rel_sym.marker.0.clone(),
                    fallback: format_math_token(&rel_sym.token),
                    target,
                    neg,
                    self_head: false,
                    args,
                }
            }
            Relation::Expr(_, e) => {
                let mut inner = Vec::new();
                if neg {
                    inner.push(sym("¬", Some("builtin#not")));
                }
                inner.extend(self.lower_expr(e));
                DocNode::Grp(inner)
            }
        }
    }

    fn lower_chain_math(&mut self, mut chain: &Chain) -> Vec<DocNode> {
        let mut out = Vec::new();
        loop {
            match chain {
                Chain::Base {
                    lhs,
                    sign,
                    relation,
                    rhs,
                } => {
                    out.extend(self.lower_expr_list(lhs));
                    out.push(self.lower_relation(relation, *sign));
                    out.extend(self.lower_expr_list(rhs));
                    return out;
                }
                Chain::Cons {
                    lhs,
                    sign,
                    relation,
                    rest,
                } => {
                    out.extend(self.lower_expr_list(lhs));
                    out.push(self.lower_relation(relation, *sign));
                    chain = rest;
                }
            }
        }
    }

    pub(super) fn lower_bound_math(&mut self, bound: &Bound) -> Vec<DocNode> {
        match bound {
            Bound::Unbounded => Vec::new(),
            Bound::Bounded {
                sign,
                relation,
                target,
                ..
            } => {
                let mut out = vec![self.lower_relation(relation, *sign)];
                out.extend(self.lower_expr(target));
                out
            }
        }
    }

    pub(super) fn lower_formula_math(&mut self, formula: &Formula) -> Vec<DocNode> {
        self.nested(|ctx| ctx.lower_formula_inner(formula))
    }

    // A field signature already has its projection as the subject. Avoid
    // exporting the anonymous parser placeholder as a second variable.
    pub(super) fn lower_map_type(
        &mut self,
        marker: Option<&Marker>,
        a: &Expr,
        b: &Expr,
    ) -> Vec<DocNode> {
        let funs_ref = self
            .record_ref(marker.and_then(|m| self.syms.resolve_marker(&m.0)))
            .unwrap_or_else(|| "builtin#arrow".to_string());
        let mut out = vec![sym(":", Some("builtin#type_ann"))];
        out.extend(self.lower_expr(a));
        out.push(DocNode::Ref {
            target: Some(funs_ref),
            kind: "const",
            label: Some("funs".to_string()),
            self_head: false,
            children: vec![sym("→", None)],
        });
        out.extend(self.lower_expr(b));
        out
    }

    fn lower_formula_inner(&mut self, formula: &Formula) -> Vec<DocNode> {
        match formula {
            Formula::Chain(c) => self.lower_chain_math(c),
            Formula::SetMap(_, marker, f, a, b) => {
                let mut out = self.lower_expr(f);
                out.extend(self.lower_map_type(marker.as_ref(), a, b));
                out
            }
            Formula::Expression(e) => self.lower_expr(e),
            Formula::Predicate(_, pred, marker, args) => {
                let target = self.record_ref(self.syms.resolve_marker(&marker.0));
                let lowered_args: Vec<Vec<DocNode>> =
                    args.iter().map(|a| self.lower_expr(a)).collect();
                vec![DocNode::MathHint {
                    kind: MathHintKind::Predicate,
                    marker: marker.0.clone(),
                    fallback: pred.command.clone(),
                    target,
                    neg: false,
                    self_head: false,
                    args: lowered_args,
                }]
            }
            Formula::Connected(_, conn, l, r) => {
                let mut out = wrap_if_connected(l, self.lower_formula_math(l));
                out.push(sym(connective_sym(*conn), Some(connective_builtin(*conn))));
                out.extend(wrap_if_connected(r, self.lower_formula_math(r)));
                out
            }
            Formula::Neg(_, inner) => {
                let mut body = self.lower_formula_math(inner);
                // Only a single directly negated symbolic predicate can use
                // predicate_neg. Keep outer and compound negations explicit.
                if let [DocNode::MathHint {
                    kind: MathHintKind::Predicate,
                    neg,
                    ..
                }] = body.as_mut_slice()
                {
                    if !*neg {
                        *neg = true;
                        return body;
                    }
                }
                let mut out = vec![sym("¬", Some("builtin#not"))];
                out.extend(wrap_if_connected(inner, body));
                out
            }
            Formula::Quantified(_, q, vars, bound, body) => {
                self.vars.push_scope();
                let mut out = vec![sym(quantifier_sym(*q), Some(quantifier_builtin(*q)))];
                out.extend(self.bind_vars_with_bound(vars, bound, quantifier_var_role(*q)));
                out.push(sym(".", None));
                out.extend(self.lower_formula_math(body));
                self.vars.pop_scope();
                out
            }
            Formula::TypedQuantified(_, q, vars, ty, body) => {
                self.vars.push_scope();
                let mut out = vec![sym(quantifier_sym(*q), Some(quantifier_builtin(*q)))];
                out.extend(self.bind_vars_with_type(vars, ty, quantifier_var_role(*q)));
                out.push(sym(".", None));
                out.extend(self.lower_formula_math(body));
                self.vars.pop_scope();
                out
            }
            Formula::Constant(_, c) => match c {
                PropositionalConstant::Bottom => vec![sym("⊥", Some("builtin#bot"))],
                PropositionalConstant::Top => vec![sym("⊤", Some("builtin#top"))],
            },
        }
    }
}
