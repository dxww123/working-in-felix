use super::*;

impl LowerCtx<'_> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_pattern_phrase<A>(
        &mut self,
        pattern: &Pattern,
        args: &[A],
        target: Option<String>,
        kind: &'static str,
        label: Option<String>,
        self_head: bool,
        mut render_arg: impl FnMut(&mut Self, &A) -> Vec<DocNode>,
    ) -> Vec<DocNode> {
        let mut out: Vec<DocNode> = Vec::new();
        let mut lit_buf: Vec<String> = Vec::new();
        let mut arg_idx = 0usize;

        let flush_lit = |buf: &mut Vec<String>, out: &mut Vec<DocNode>| {
            if buf.is_empty() {
                return;
            }
            let text = join_prose_words(buf);
            buf.clear();
            if text.is_empty() {
                return;
            }
            if !out.is_empty() && !starts_with_punct(&text) {
                out.push(DocNode::Txt(" ".to_string()));
            }
            if let Some(ref t) = target {
                out.push(DocNode::Ref {
                    target: Some(t.clone()),
                    kind,
                    label: label.clone(),
                    self_head,
                    children: vec![DocNode::Txt(text)],
                });
            } else {
                out.push(DocNode::Txt(text));
            }
        };

        for part in &pattern.0 {
            match part {
                Some(tok) => {
                    let s = match tok {
                        Token::Word(word) => self.spellings.get(word).unwrap_or(word).clone(),
                        _ => format_prose_token(tok),
                    };
                    if !s.is_empty() {
                        lit_buf.push(s);
                    }
                }
                None => {
                    flush_lit(&mut lit_buf, &mut out);
                    if let Some(arg) = args.get(arg_idx) {
                        arg_idx += 1;
                        if !out.is_empty() {
                            out.push(DocNode::Txt(" ".to_string()));
                        }
                        out.extend(render_arg(self, arg));
                    }
                }
            }
        }
        flush_lit(&mut lit_buf, &mut out);
        out
    }

    pub(super) fn lower_term(&mut self, term: &Term) -> Vec<DocNode> {
        self.nested(|ctx| ctx.lower_term_inner(term))
    }

    fn lower_term_inner(&mut self, term: &Term) -> Vec<DocNode> {
        match term {
            Term::Expr(e) => vec![DocNode::Math(self.lower_expr(e))],
            Term::Fun(fun) => self.lower_fun_term(fun),
            Term::Iota(_, var, body) => {
                self.vars.push_scope();
                let v = self.bind_var_math(
                    var,
                    "Definite description variable",
                    vec![DocNode::Math(vec![
                        plain_var_node(var, None),
                        sym(":", Some("builtin#type_ann")),
                        DocNode::Type("Set".to_string()),
                    ])],
                );
                let mut out = vec![
                    kw("the unique", "builtin#iota"),
                    DocNode::Txt(" ".to_string()),
                    v,
                    DocNode::Txt(" ".to_string()),
                    kw("such that", "builtin#such_that"),
                    DocNode::Txt(" ".to_string()),
                ];
                out.extend(self.lower_stmt(body));
                self.vars.pop_scope();
                out
            }
            Term::Quantified(q, _, np) => {
                self.vars.push_scope();
                let mut out = vec![
                    kw(quantifier_word(*q), quantifier_builtin(*q)),
                    DocNode::Txt(" ".to_string()),
                ];
                out.extend(self.lower_noun_phrase_binding(
                    np,
                    false,
                    false,
                    Some(quantifier_var_role(*q)),
                ));
                self.vars.pop_scope();
                out
            }
        }
    }

    pub(super) fn lower_terms_list(&mut self, terms: &[Term]) -> Vec<DocNode> {
        let mut out = Vec::new();
        for (i, t) in terms.iter().enumerate() {
            if i > 0 {
                if i + 1 == terms.len() {
                    out.push(DocNode::Txt(" ".to_string()));
                    out.push(kw("and", "builtin#and"));
                    out.push(DocNode::Txt(" ".to_string()));
                } else {
                    out.push(DocNode::Txt(", ".to_string()));
                }
            }
            out.extend(self.lower_term(t));
        }
        out
    }

    pub(super) fn lower_fun_term(&mut self, fun: &Fun) -> Vec<DocNode> {
        self.lower_definite(fun, false, |ctx, t| ctx.lower_term(t))
    }

    pub(super) fn lower_fun_head(&mut self, fun: &Fun<VarSymbol>) -> Vec<DocNode> {
        self.lower_definite(fun, true, |ctx, v| {
            vec![DocNode::Math(vec![ctx.bind_param_node(v)])]
        })
    }

    fn lower_definite<A>(
        &mut self,
        fun: &Fun<A>,
        self_head: bool,
        render_arg: impl FnMut(&mut Self, &A) -> Vec<DocNode>,
    ) -> Vec<DocNode> {
        let marker = fun.phrase.marker.0.clone();
        let target = if self_head {
            Some(self.self_id.to_owned())
        } else {
            self.record_ref(self.syms.resolve_marker(&marker))
        };
        let mut children = vec![kw("the", "builtin#iota"), DocNode::Txt(" ".into())];
        children.extend(self.lower_pattern_phrase(
            &fun.phrase.pattern.sg,
            &fun.args,
            target.clone(),
            "fun",
            Some(marker.clone()),
            self_head,
            render_arg,
        ));
        vec![DocNode::Phrase {
            kind: PhraseKind::Noun,
            marker,
            children,
            target,
            neg: false,
            self_head,
            plural: false,
        }]
    }

    fn lower_adjective(
        &mut self,
        item: &AdjectiveLexicalItem,
        args: &[Term],
        mut children: Vec<DocNode>,
        neg: bool,
        plural: bool,
    ) -> Vec<DocNode> {
        let target = self.record_ref(self.syms.resolve_adj(item));
        let marker = self.syms.resolve_adj_marker(item);
        children.extend(self.lower_pattern_phrase(
            adj_pattern(item),
            args,
            target.clone(),
            "adj",
            marker.clone(),
            false,
            |ctx, t| ctx.lower_term(t),
        ));
        if let Some(marker) = marker {
            vec![DocNode::Phrase {
                kind: PhraseKind::Adj,
                marker,
                children,
                target,
                neg,
                self_head: false,
                plural,
            }]
        } else {
            children
        }
    }

    fn lower_adj_l_term(&mut self, adj: &AdjL) -> Vec<DocNode> {
        self.lower_adjective(&adj.item, &adj.args, Vec::new(), false, false)
    }

    fn lower_adj_r_term(&mut self, adj: &AdjR) -> Vec<DocNode> {
        match adj {
            AdjR::Adj { item, args, .. } => {
                self.lower_adjective(item, args, Vec::new(), false, false)
            }
            AdjR::AttrThat(vp) => {
                let mut out = vec![
                    kw("that", "builtin#such_that"),
                    DocNode::Txt(" ".to_string()),
                ];
                out.extend(self.lower_verb_phrase(vp, false, Vec::new()));
                out
            }
        }
    }

    /// A simple predicate owns its subject exactly once. Coordinated
    /// adjectives share a subject and copula outside their individual phrases.
    pub(super) fn lower_verb_phrase(
        &mut self,
        vp: &VerbPhrase,
        plural: bool,
        mut children: Vec<DocNode>,
    ) -> Vec<DocNode> {
        match vp {
            VerbPhrase::Verb(v) | VerbPhrase::VerbNot(v) => {
                let neg = matches!(vp, VerbPhrase::VerbNot(_));
                let marker = v.item.marker.0.clone();
                let target = self.record_ref(self.syms.resolve_marker(&marker));
                if neg {
                    children.push(kw(
                        if plural { "do not" } else { "does not" },
                        "builtin#not",
                    ));
                    children.push(DocNode::Txt(" ".into()));
                }
                let pat = if plural || neg {
                    &v.item.pl
                } else {
                    &v.item.sg
                };
                children.extend(self.lower_pattern_phrase(
                    pat,
                    &v.args,
                    target.clone(),
                    "verb",
                    Some(marker.clone()),
                    false,
                    |ctx, t| ctx.lower_term(t),
                ));
                vec![DocNode::Phrase {
                    kind: PhraseKind::Verb,
                    marker,
                    children,
                    target,
                    neg,
                    self_head: false,
                    plural,
                }]
            }
            VerbPhrase::Adj(adjs) | VerbPhrase::AdjNot(adjs) => {
                let neg = matches!(vp, VerbPhrase::AdjNot(_));
                children.push(kw(if plural { "are" } else { "is" }, "builtin#pred"));
                children.push(DocNode::Txt(" ".into()));
                if neg {
                    children.push(kw("not", "builtin#not"));
                    children.push(DocNode::Txt(" ".into()));
                }
                if let [a] = adjs.as_slice() {
                    return self.lower_adjective(&a.item, &a.args, children, neg, plural);
                }
                for (i, a) in adjs.iter().enumerate() {
                    if i > 0 {
                        children.push(DocNode::Txt(" ".into()));
                        children.push(kw("and", "builtin#and"));
                        children.push(DocNode::Txt(" ".into()));
                    }
                    children.extend(self.lower_adjective(
                        &a.item,
                        &a.args,
                        Vec::new(),
                        false,
                        plural,
                    ));
                }
                children
            }
        }
    }

    pub(super) fn resolve_noun_target(&mut self, marker: &str) -> Option<String> {
        if let Some(found) = self.syms.resolve_marker(marker) {
            return self.record_ref(Some(found));
        }
        match marker {
            "element" => Some("builtin#elem".to_string()),
            "set" | "object" => Some("builtin#set".to_string()),
            _ => None,
        }
    }

    pub(super) fn lower_noun_core(
        &mut self,
        np: &NounPhrase,
        plural: bool,
        neg: bool,
        mut children: Vec<DocNode>,
        with_article: bool,
    ) -> DocNode {
        let marker = np.noun.item.marker.0.clone();
        let target = self.resolve_noun_target(&marker);
        let pat = if plural {
            &np.noun.item.pattern.pl
        } else {
            &np.noun.item.pattern.sg
        };
        let words = self.lower_pattern_phrase(
            pat,
            &np.noun.args,
            target.clone(),
            "noun",
            Some(marker.clone()),
            false,
            |ctx, t| ctx.lower_term(t),
        );
        if with_article {
            children.push(kw(article_for_nodes(&words), "builtin#pred"));
            children.push(DocNode::Txt(" ".into()));
        }
        children.extend(words);
        DocNode::Phrase {
            kind: PhraseKind::Noun,
            marker,
            children,
            target,
            neg,
            self_head: false,
            plural,
        }
    }

    pub(super) fn lower_noun_phrase(
        &mut self,
        np: &NounPhrase,
        plural: bool,
        with_article: bool,
    ) -> Vec<DocNode> {
        self.lower_noun_phrase_binding(np, plural, with_article, None)
    }

    pub(super) fn lower_noun_phrase_binding(
        &mut self,
        np: &NounPhrase,
        plural: bool,
        with_article: bool,
        bind_role: Option<&'static str>,
    ) -> Vec<DocNode> {
        let mut core: Vec<DocNode> = Vec::new();
        for la in &np.left_adjs {
            if !core.is_empty() {
                core.push(DocNode::Txt(" ".to_string()));
            }
            core.extend(self.lower_adj_l_term(la));
        }
        if !core.is_empty() {
            core.push(DocNode::Txt(" ".to_string()));
        }
        core.push(self.lower_noun_core(np, plural, false, Vec::new(), false));

        let mut out = Vec::new();
        if with_article && !plural {
            let art = article_for_nodes(&core);
            out.push(kw(art, "builtin#pred"));
            out.push(DocNode::Txt(" ".to_string()));
        }
        out.extend(core.clone());

        let bound_nodes = self.lower_bound_math(&np.bound);
        if !np.names.is_empty() {
            out.push(DocNode::Txt(" ".to_string()));
            let mut m = Vec::new();
            for (i, v) in np.names.iter().enumerate() {
                if i > 0 {
                    m.push(sym(",", None));
                }
                if let Some(role) = bind_role {
                    let mut desc = vec![
                        DocNode::Math(vec![plain_var_node(v, None)]),
                        DocNode::Txt(" is a ".to_string()),
                    ];
                    desc.extend(core.clone());
                    m.push(self.bind_var_node(v, role, desc));
                } else {
                    m.push(self.var_ref_node(v));
                }
            }
            out.push(DocNode::Math(m));
        }
        if !bound_nodes.is_empty() {
            out.push(DocNode::Txt(" ".to_string()));
            out.push(DocNode::Math(bound_nodes));
        }
        for ra in &np.right_adjs {
            out.push(DocNode::Txt(" ".to_string()));
            out.extend(self.lower_adj_r_term(ra));
        }
        if let Some(st) = &np.such_that {
            out.push(DocNode::Txt(" ".to_string()));
            out.push(kw("such that", "builtin#such_that"));
            out.push(DocNode::Txt(" ".to_string()));
            out.extend(self.lower_stmt(st));
        }
        out
    }

    pub(super) fn lower_struct_app(
        &mut self,
        app: &StructApplication<Term>,
        plural: bool,
    ) -> Vec<DocNode> {
        let target = self.record_ref(self.syms.resolve_marker(&app.phrase.marker.0));
        let pat = if plural {
            &app.phrase.pattern.pl
        } else {
            &app.phrase.pattern.sg
        };
        self.lower_pattern_phrase(
            pat,
            &app.arguments,
            target,
            "struct",
            Some(app.phrase.marker.0.clone()),
            false,
            |ctx, t| ctx.lower_term(t),
        )
    }

    pub(super) fn lower_struct_np(
        &mut self,
        snp: &StructNounPhrase,
        plural: bool,
        with_article: bool,
    ) -> Vec<DocNode> {
        let mut core = Vec::new();
        for la in &snp.left_modifiers {
            if !core.is_empty() {
                core.push(DocNode::Txt(" ".to_string()));
            }
            core.extend(self.lower_adj_l_term(la));
        }
        let app_nodes = self.lower_struct_app(&snp.core, plural);
        if !core.is_empty() && !app_nodes.is_empty() {
            core.push(DocNode::Txt(" ".to_string()));
        }
        core.extend(app_nodes);
        let mut out = Vec::new();
        if with_article && !plural {
            let art = article_for_nodes(&core);
            out.push(kw(art, "builtin#pred"));
            out.push(DocNode::Txt(" ".to_string()));
        }
        out.extend(core);
        for ra in &snp.right_modifiers {
            out.push(DocNode::Txt(" ".to_string()));
            out.extend(self.lower_adj_r_term(ra));
        }
        if let Some(res) = &snp.residual {
            out.push(DocNode::Txt(" ".to_string()));
            out.push(kw("such that", "builtin#such_that"));
            out.push(DocNode::Txt(" ".to_string()));
            out.extend(self.lower_stmt(res));
        }
        out
    }
}
