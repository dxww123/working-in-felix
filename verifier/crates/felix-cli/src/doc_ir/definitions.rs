use super::*;

impl LowerCtx<'_> {
    pub(super) fn bind_param_node(&mut self, v: &VarSymbol) -> DocNode {
        self.bind_var_node(
            v,
            "Definition parameter",
            vec![DocNode::Math(vec![
                plain_var_node(v, None),
                sym(":", Some("builtin#type_ann")),
                DocNode::Type("Set".to_string()),
            ])],
        )
    }

    pub(super) fn lower_symbol_pattern_head(
        &mut self,
        pat: &felix_syntax::SymbolPattern,
    ) -> DocNode {
        let args: Vec<Vec<DocNode>> = pat
            .vars
            .iter()
            .map(|v| vec![self.bind_param_node(v)])
            .collect();
        DocNode::MathHint {
            kind: MathHintKind::Operator,
            marker: pat.symbol.marker.0.clone(),
            fallback: format_pattern_fallback(&pat.symbol.pattern),
            target: Some(self.self_id.to_string()),
            neg: false,
            self_head: true,
            args,
        }
    }

    pub(super) fn lower_adj_head(&mut self, subject: &VarSymbol, adj: &Adj<VarSymbol>) -> DocNode {
        let marker = self.syms.resolve_adj_marker(&adj.item).unwrap_or_else(|| {
            self.self_id
                .rsplit_once('#')
                .map(|(_, m)| m.to_owned())
                .unwrap_or_default()
        });
        self.lower_english_head(
            PhraseKind::Adj,
            subject,
            adj_pattern(&adj.item),
            &adj.args,
            marker,
        )
    }

    fn lower_english_head(
        &mut self,
        kind: PhraseKind,
        subject: &VarSymbol,
        pattern: &Pattern,
        args: &[VarSymbol],
        marker: String,
    ) -> DocNode {
        let target = Some(self.self_id.to_owned());
        let mut children = vec![
            DocNode::Math(vec![self.bind_param_node(subject)]),
            DocNode::Txt(" ".into()),
        ];
        let words = self.lower_pattern_phrase(
            pattern,
            args,
            target.clone(),
            kind.name(),
            Some(marker.clone()),
            true,
            |ctx, var| vec![DocNode::Math(vec![ctx.bind_param_node(var)])],
        );
        if kind != PhraseKind::Verb {
            children.push(kw("is", "builtin#pred"));
            children.push(DocNode::Txt(" ".into()));
        }
        if kind == PhraseKind::Noun {
            children.push(kw(article_for_nodes(&words), "builtin#pred"));
            children.push(DocNode::Txt(" ".into()));
        }
        children.extend(words);
        DocNode::Phrase {
            kind,
            marker,
            children,
            target,
            neg: false,
            self_head: true,
            plural: false,
        }
    }

    pub(super) fn lower_defn(&mut self, defn: &Defn, is_abbrev: bool) -> Vec<DocNode> {
        let (link_kw, link_ref) = if is_abbrev {
            ("stands for", "builtin#stands_for")
        } else {
            ("iff", "builtin#iff")
        };
        let self_target = Some(self.self_id.to_string());
        match defn {
            Defn::Predicate {
                assumptions,
                head,
                body,
            } => {
                let mut out = self.lower_assumptions(assumptions, None, None);
                match head {
                    DefnHead::Adj(var, adj) => out.push(self.lower_adj_head(var, adj)),
                    DefnHead::Verb(var, verb) => out.push(self.lower_english_head(
                        PhraseKind::Verb,
                        var,
                        &verb.item.sg,
                        &verb.args,
                        verb.item.marker.0.clone(),
                    )),
                    DefnHead::Noun(var, noun) => out.push(self.lower_english_head(
                        PhraseKind::Noun,
                        var,
                        &noun.item.pattern.sg,
                        &noun.args,
                        noun.item.marker.0.clone(),
                    )),
                    DefnHead::SymbolicPredicate(pred, marker, vars) => {
                        let args: Vec<Vec<DocNode>> =
                            vars.iter().map(|v| vec![self.bind_param_node(v)]).collect();
                        out.push(DocNode::Math(vec![DocNode::MathHint {
                            kind: MathHintKind::Predicate,
                            marker: marker.0.clone(),
                            fallback: pred.command.clone(),
                            target: self_target,
                            neg: false,
                            self_head: true,
                            args,
                        }]));
                    }
                    DefnHead::Rel(lhs, rel, params, rhs) => {
                        let lv = self.bind_param_node(lhs);
                        let p_args: Vec<Vec<DocNode>> = params
                            .iter()
                            .map(|v| vec![self.bind_param_node(v)])
                            .collect();
                        let rv = self.bind_param_node(rhs);
                        out.push(DocNode::Math(vec![
                            lv,
                            DocNode::MathHint {
                                kind: MathHintKind::Relation,
                                marker: rel.marker.0.clone(),
                                fallback: format_math_token(&rel.token),
                                target: self_target,
                                neg: false,
                                self_head: true,
                                args: p_args,
                            },
                            rv,
                        ]));
                    }
                }
                out.push(DocNode::Txt(" ".to_string()));
                out.push(kw(link_kw, link_ref));
                out.push(DocNode::Txt(" ".to_string()));
                out.extend(self.lower_stmt(body));
                out.push(DocNode::Txt(".".to_string()));
                out
            }
            Defn::Fun {
                assumptions,
                head,
                symbolic_equiv,
                body,
                result_phrase,
            } => {
                let mut out = self.lower_assumptions(assumptions, None, None);
                out.extend(self.lower_fun_head(head));
                if let Some(eq_t) = symbolic_equiv {
                    out.push(DocNode::Txt(" (".to_string()));
                    out.extend(self.lower_term(eq_t));
                    out.push(DocNode::Txt(")".to_string()));
                }
                out.push(DocNode::Txt(" ".to_string()));
                out.push(kw(
                    if is_abbrev { "stands for" } else { "is" },
                    if is_abbrev {
                        "builtin#stands_for"
                    } else {
                        "builtin#eq"
                    },
                ));
                out.push(DocNode::Txt(" ".to_string()));
                out.extend(self.lower_term(body));
                if let Some(rp) = result_phrase {
                    out.push(DocNode::Txt(" (".to_string()));
                    out.extend(self.lower_noun_phrase(rp, false, true));
                    out.push(DocNode::Txt(")".to_string()));
                }
                out.push(DocNode::Txt(".".to_string()));
                out
            }
            Defn::Op {
                assumptions,
                head,
                body,
                result_phrase,
            } => {
                let mut out = self.lower_assumptions(assumptions, None, None);
                let mut m = vec![
                    self.lower_symbol_pattern_head(head),
                    if is_abbrev {
                        sym("≔", Some("builtin#stands_for"))
                    } else {
                        sym("=", Some("builtin#eq"))
                    },
                ];
                m.extend(self.lower_expr(body));
                out.push(DocNode::Math(m));
                if let Some(rp) = result_phrase {
                    out.push(DocNode::Txt(" (".to_string()));
                    out.extend(self.lower_noun_phrase(rp, false, true));
                    out.push(DocNode::Txt(")".to_string()));
                }
                out.push(DocNode::Txt(".".to_string()));
                out
            }
            Defn::TypedConstant {
                token,
                core_type,
                binding,
                body,
                ..
            } => {
                let label = format_math_token(token);
                let mut m = vec![
                    DocNode::MathHint {
                        kind: if binding.is_some() {
                            MathHintKind::Operator
                        } else {
                            MathHintKind::Const
                        },
                        marker: binding
                            .as_ref()
                            .map_or_else(|| label.clone(), |b| b.marker.0.clone()),
                        fallback: binding.as_ref().map_or(label, |b| b.command.clone()),
                        target: self_target,
                        neg: false,
                        self_head: true,
                        args: binding.as_ref().map_or_else(Vec::new, |b| {
                            (1..=b.arity)
                                .map(|i| vec![DocNode::Txt(format!("#{i}"))])
                                .collect()
                        }),
                    },
                    sym(":", Some("builtin#type_ann")),
                    DocNode::Type(Self::format_type(core_type)),
                    sym("≔", Some("builtin#stands_for")),
                ];
                m.extend(self.lower_typed_expr_math(body));
                vec![DocNode::Math(m), DocNode::Txt(".".to_string())]
            }
        }
    }
}
