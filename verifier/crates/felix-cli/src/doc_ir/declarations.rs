use super::statements::stmt_line;
use super::*;
use felix_syntax::abstract_ast::{
    ConstructionDecl, DatatypeDecl, InductiveDecl, InstanceDecl, RecursiveDecl, SignatureDecl,
    StructDecl,
};

fn header(block: &Block) -> (&Marker, &'static str, &Option<Vec<Token>>) {
    match block {
        Block::Axiom { marker, title, .. } => (marker, "Axiom", title),
        Block::Claim {
            kind,
            marker,
            title,
            ..
        } => (marker, claim_kind_label(*kind), title),
        Block::Defn { marker, title, .. } => (marker, "Definition", title),
        Block::Abbreviation { marker, title, .. } => (marker, "Abbreviation", title),
        Block::Signature { marker, title, .. } => (marker, "Signature", title),
        Block::Struct { marker, title, .. } => (marker, "Structure", title),
        Block::Construction { marker, title, .. } => (marker, "Construction", title),
        Block::Instance { marker, title, .. } => (marker, "Instance", title),
        Block::Inductive { marker, title, .. } => (marker, "Inductive", title),
        Block::Datatype { marker, title, .. } => (marker, "Datatype", title),
        Block::RecursiveDefinition { marker, title, .. } => (marker, "Recursive definition", title),
        Block::Proof { .. } => unreachable!("proofs are lowered separately"),
    }
}

// Skip the opening environment token and the optional bracketed title.
pub(super) fn body_start(block: &Block) -> usize {
    if matches!(block, Block::Proof { .. }) {
        return 1;
    }
    header(block)
        .2
        .as_ref()
        .map_or(1, |tokens| 3 + tokens.len())
}

/// The grammar keeps every token inside the optional title, including
/// grouped brackets. Use the two scanned delimiters to retain the author's
/// case, control words and spacing instead of printing normalized tokens.
pub(super) fn source_title(block: &Block, source: &str, starts: &[usize]) -> Option<String> {
    if matches!(block, Block::Proof { .. }) {
        return None;
    }
    let tokens = header(block).2.as_ref()?;
    let start = *starts.get(1)?;
    let end = *starts.get(2 + tokens.len())?;
    let raw = source
        .get(start..=end)?
        .strip_prefix('[')?
        .strip_suffix(']')?;
    let title = raw
        .lines()
        .map(source::strip_line_comment)
        .map(str::trim)
        .filter(|line| !line.is_empty())
        .collect::<Vec<_>>()
        .join(" ");
    (!title.is_empty()).then_some(title)
}

pub(super) fn lower_declaration_block(
    mod_id: &str,
    source: &SourceBlock,
    syms: &ModuleSymbols,
    source_tex: &str,
) -> Result<(DeclIr, VarTracker), ExportError> {
    let block = &source.block;
    let (marker, kind, _) = header(block);
    let id = format!("{mod_id}#{}", marker.0);
    let mut stmt_refs = BTreeSet::new();
    let mut sub_decls = Vec::new();
    let mut vars = VarTracker::new();
    let statement = LowerCtx::run(
        syms,
        &id,
        &mut stmt_refs,
        &mut vars,
        source,
        |ctx| match block {
            Block::Axiom { axiom, .. } => ctx.lower_assertion(
                &axiom.assumptions,
                &axiom.statement,
                Some((source_tex, block.location().line)),
            ),
            Block::Claim { claim, .. } => ctx.lower_assertion(
                &claim.assumptions,
                &claim.statement,
                Some((source_tex, block.location().line)),
            ),
            Block::Defn { defn, .. } => ctx.lower_defn(defn, false),
            Block::Abbreviation { defn, .. } => ctx.lower_defn(defn, true),
            Block::Signature { signature, .. } => ctx.lower_signature(signature),
            Block::Struct { struct_decl, .. } => {
                ctx.lower_struct_decl(struct_decl, mod_id, &mut sub_decls)
            }
            Block::Construction { construction, .. } => ctx.lower_construction(construction),
            Block::Instance { instance, .. } => ctx.lower_instance(instance),
            Block::Inductive { inductive, .. } => ctx.lower_inductive(inductive),
            Block::Datatype { datatype, .. } => ctx.lower_datatype(datatype),
            Block::RecursiveDefinition { recursive, .. } => ctx.lower_recursive(recursive),
            Block::Proof { .. } => unreachable!(),
        },
    )?;

    Ok((
        DeclIr {
            id,
            heads: notation::heads(block),
            marker: marker.0.clone(),
            kind,
            title: source.title.clone(),
            line: block.location().line,
            statement,
            proof: Vec::new(),
            has_proof: false,
            statement_refs: stmt_refs,
            proof_refs: BTreeSet::new(),
            source_tex: source_tex.to_owned(),
            proof_source_tex: None,
            sub_decls,
            vars: Vec::new(),
        },
        vars,
    ))
}

// These declarations require an enumerate environment in the grammar.
// Keep even a single field numbered and retain the inline separators for
// v2 readers that ignore list annotations. Constructors are alternatives.
fn declaration_list<T>(
    items: &[T],
    separator: &str,
    mut lower: impl FnMut(&T) -> Vec<DocNode>,
) -> DocNode {
    let mut children = Vec::new();
    for item in items {
        if !children.is_empty() {
            children.push(DocNode::Txt(separator.to_owned()));
        }
        children.push(DocNode::Grp(lower(item)));
    }
    DocNode::DeclarationList(children)
}

impl LowerCtx<'_> {
    fn lower_assertion(
        &mut self,
        assumptions: &[Asm],
        statement: &Stmt,
        source: Option<(&str, usize)>,
    ) -> Vec<DocNode> {
        let follow_line = stmt_line(statement);
        let mut out = self.lower_assumptions(assumptions, source, follow_line);
        if !assumptions.is_empty() {
            out.push(kw("Then", "builtin#implies"));
            out.push(DocNode::Txt(" ".to_string()));
        }
        out.extend(self.lower_stmt(statement));
        out.push(DocNode::Txt(".".to_string()));
        out
    }

    fn lower_signature(&mut self, signature: &SignatureDecl) -> Vec<DocNode> {
        let mut out = self.lower_assumptions(&signature.assumptions, None, None);
        let self_target = Some(self.self_id.to_string());
        match &signature.head {
            SignatureHead::TypedConstant {
                token, core_type, ..
            } => {
                let label = format_math_token(token);
                out.push(DocNode::Math(vec![
                    DocNode::MathHint {
                        kind: MathHintKind::Const,
                        marker: label.clone(),
                        fallback: label,
                        target: self_target,
                        neg: false,
                        self_head: true,
                        args: Vec::new(),
                    },
                    sym(":", Some("builtin#type_ann")),
                    DocNode::Type(LowerCtx::format_type(core_type)),
                ]));
            }
            SignatureHead::Adj(var, adj) => out.push(self.lower_adj_head(var, adj)),
            SignatureHead::Symbolic(pat, np) => {
                out.push(DocNode::Math(vec![self.lower_symbol_pattern_head(pat)]));
                out.push(DocNode::Txt(" ".to_string()));
                out.push(kw("is", "builtin#pred"));
                out.push(DocNode::Txt(" ".to_string()));
                out.extend(self.lower_noun_phrase(np, false, true));
            }
        }
        out.push(DocNode::Txt(".".to_string()));
        out
    }

    fn lower_struct_decl(
        &mut self,
        struct_decl: &StructDecl,
        mod_id: &str,
        sub_decls: &mut Vec<SubDeclIr>,
    ) -> Vec<DocNode> {
        let mut out = self.lower_assumptions(&struct_decl.assumptions, None, None);
        let self_target = Some(self.self_id.to_string());
        let subj_node = DocNode::Math(vec![self.bind_var_node(
            &struct_decl.subject,
            "Structure receiver",
            vec![DocNode::Txt(format!(
                "Receiver variable of structure {}.",
                struct_decl.name.marker.0
            ))],
        )]);
        let phrase = self.lower_pattern_phrase(
            &struct_decl.name.pattern.sg,
            &struct_decl.params,
            self_target,
            "struct",
            Some(struct_decl.name.marker.0.clone()),
            true,
            |c, v| vec![DocNode::Math(vec![c.bind_param_node(v)])],
        );
        let art = article_for_nodes(&phrase);
        out.push(subj_node);
        out.push(DocNode::Txt(" ".to_string()));
        out.push(kw(format!("is {art}"), "builtin#pred"));
        out.push(DocNode::Txt(" ".to_string()));
        out.extend(phrase);
        if !struct_decl.parents.is_empty() {
            out.push(DocNode::Txt(" ".to_string()));
            out.push(kw("extending", "builtin#extending"));
            out.push(DocNode::Txt(" ".to_string()));
            for (i, (parent, _)) in struct_decl.parents.iter().enumerate() {
                if i > 0 {
                    out.push(DocNode::Txt(", ".to_string()));
                }
                out.extend(self.lower_struct_app(parent, false));
            }
        }
        if !struct_decl.fields.is_empty() {
            out.push(DocNode::Txt(" ".to_string()));
            out.push(kw("with fields", "builtin#extending"));
            out.push(DocNode::Txt(" ".to_string()));
            out.push(declaration_list(&struct_decl.fields, "; ", |f| {
                let f_ref = f
                    .label
                    .as_ref()
                    .map(|l| format!("{mod_id}#{}", l.0))
                    .or_else(|| Some(self.self_id.to_owned()));
                let mut field = vec![DocNode::MathHint {
                    kind: MathHintKind::StructOp,
                    marker: f.symbol.0.clone(),
                    fallback: f.symbol.0.clone(),
                    target: f_ref,
                    neg: false,
                    self_head: f.label.is_none(),
                    args: f
                        .owner
                        .as_ref()
                        .map(|o| vec![self.lower_expr(o)])
                        .unwrap_or_default(),
                }];
                match &f.spec {
                    Some(Formula::SetMap(_, marker, _, a, b)) => {
                        field.extend(self.lower_map_type(marker.as_ref(), a, b));
                    }
                    Some(spec) => field.extend(self.lower_formula_math(spec)),
                    None => {}
                }
                let f_nodes = vec![DocNode::Math(field)];
                if let Some(lbl) = &f.label {
                    sub_decls.push(SubDeclIr {
                        id: format!("{mod_id}#{}", lbl.0),
                        marker: lbl.0.clone(),
                        kind: "Field",
                        statement: f_nodes.clone(),
                    });
                }
                f_nodes
            }));
        }
        if !struct_decl.axioms.is_empty() {
            out.push(DocNode::Txt(" ".to_string()));
            out.push(kw("satisfying", "builtin#extending"));
            out.push(DocNode::Txt(" ".to_string()));
            out.push(declaration_list(
                &struct_decl.axioms,
                "; ",
                |(ax_m, ax_s)| {
                    let ax_nodes = self.lower_stmt(ax_s);
                    let ax_id = format!("{mod_id}#{}", ax_m.0);
                    sub_decls.push(SubDeclIr {
                        id: ax_id.clone(),
                        marker: ax_m.0.clone(),
                        kind: "Structure axiom",
                        statement: ax_nodes.clone(),
                    });
                    let mut item = vec![
                        DocNode::Cite {
                            label: ax_m.0.clone(),
                            target: Some(ax_id),
                        },
                        DocNode::Txt(" ".to_string()),
                    ];
                    item.extend(ax_nodes);
                    item
                },
            ));
        }
        out.push(DocNode::Txt(".".to_string()));
        out
    }

    fn lower_construction(&mut self, construction: &ConstructionDecl) -> Vec<DocNode> {
        let mut out = self.lower_assumptions(&construction.assumptions, None, None);
        let mut m = vec![
            self.lower_symbol_pattern_head(&construction.head),
            sym("=", Some("builtin#eq")),
        ];
        m.extend(self.lower_expr(&construction.body));
        out.push(DocNode::Math(m));
        out.push(DocNode::Txt(" ".to_string()));
        out.push(kw("constructs a", "builtin#struct_agg"));
        out.push(DocNode::Txt(" ".to_string()));
        out.extend(self.lower_struct_app(&construction.struct_app, false));
        out.push(DocNode::Txt(".".to_string()));
        out
    }

    fn lower_instance(&mut self, instance: &InstanceDecl) -> Vec<DocNode> {
        let label = format_math_token(&instance.token);
        let mut m = vec![
            DocNode::MathHint {
                kind: MathHintKind::Const,
                marker: label.clone(),
                fallback: label,
                target: Some(self.self_id.to_owned()),
                neg: false,
                self_head: true,
                args: Vec::new(),
            },
            sym("=", Some("builtin#eq")),
        ];
        m.extend(self.lower_expr(&instance.body));
        let mut out = vec![
            DocNode::Math(m),
            DocNode::Txt(" ".to_string()),
            kw("is an instance of", "builtin#struct_agg"),
            DocNode::Txt(" ".to_string()),
        ];
        out.extend(self.lower_struct_app(&instance.struct_app, false));
        out.push(DocNode::Txt(".".to_string()));
        out
    }

    fn lower_inductive(&mut self, inductive: &InductiveDecl) -> Vec<DocNode> {
        let subset_ref = self
            .record_ref(self.syms.resolve_marker("subseteq"))
            .unwrap_or_else(|| "builtin#inductive_gen".to_string());
        let mut out = vec![DocNode::Math({
            let mut m = vec![
                self.lower_symbol_pattern_head(&inductive.head),
                DocNode::MathHint {
                    kind: MathHintKind::Relation,
                    marker: "subseteq".to_string(),
                    fallback: "⊆".to_string(),
                    target: Some(subset_ref),
                    neg: false,
                    self_head: false,
                    args: Vec::new(),
                },
            ];
            m.extend(self.lower_expr(&inductive.carrier));
            m
        })];
        if !inductive.intros.is_empty() {
            out.push(DocNode::Txt(" ".to_string()));
            out.push(kw("generated by", "builtin#inductive_gen"));
            out.push(DocNode::Txt(" ".to_string()));
            out.push(declaration_list(&inductive.intros, "; ", |intro| {
                let mut out = Vec::new();
                if !intro.premises.is_empty() {
                    out.push(kw("if", "builtin#implies"));
                    out.push(DocNode::Txt(" ".to_string()));
                    for (j, p) in intro.premises.iter().enumerate() {
                        if j > 0 {
                            out.push(DocNode::Txt(", ".to_string()));
                        }
                        out.push(DocNode::Math(self.lower_formula_math(p)));
                    }
                    out.push(DocNode::Txt(" ".to_string()));
                    out.push(kw("then", "builtin#implies"));
                    out.push(DocNode::Txt(" ".to_string()));
                }
                out.push(DocNode::Math(self.lower_formula_math(&intro.conclusion)));
                out
            }));
        }
        out.push(DocNode::Txt(".".to_string()));
        out
    }

    fn lower_datatype(&mut self, datatype: &DatatypeDecl) -> Vec<DocNode> {
        let mut head_nodes = self.lower_expr(&datatype.head);
        if let [DocNode::MathHint { self_head, .. }] = head_nodes.as_mut_slice() {
            *self_head = true;
        }
        let mut out = vec![DocNode::Math(head_nodes)];
        if !datatype.clauses.is_empty() {
            out.push(DocNode::Txt(" ".to_string()));
            out.push(kw("with constructors", "builtin#datatype_ctor"));
            out.push(DocNode::Txt(" ".to_string()));
            out.push(declaration_list(&datatype.clauses, " | ", |cl| {
                self.vars.push_scope();
                let mut bounds = Vec::new();
                for (var, dom) in &cl.bounds {
                    if !bounds.is_empty() {
                        bounds.extend([
                            DocNode::Txt(" ".into()),
                            kw("and", "builtin#and"),
                            DocNode::Txt(" ".into()),
                        ]);
                    }
                    let mut bound = vec![plain_var_node(var, None), sym("∈", Some("builtin#elem"))];
                    bound.extend(self.lower_expr(dom));
                    bound[0] = self.bind_var_node(
                        var,
                        "Constructor parameter",
                        vec![DocNode::Math(bound.clone())],
                    );
                    bounds.push(DocNode::Math(bound));
                }
                let mut m = self.lower_expr(&cl.element);
                if let [DocNode::MathHint { self_head, .. }] = m.as_mut_slice() {
                    *self_head = true;
                }
                m.push(sym("∈", Some("builtin#elem")));
                m.extend(self.lower_expr(&cl.target));
                let mut item = vec![DocNode::Math(m)];
                if !bounds.is_empty() {
                    item.push(DocNode::Txt(" for ".into()));
                    item.extend(bounds);
                }
                self.vars.pop_scope();
                item
            }));
        }
        out.push(DocNode::Txt(".".to_string()));
        out
    }

    fn lower_recursive(&mut self, recursive: &RecursiveDecl) -> Vec<DocNode> {
        let mut out = self.lower_assumptions(&recursive.assumptions, None, None);
        match &recursive.head {
            RecursiveHead::Function(pat) => {
                out.push(DocNode::Math(vec![self.lower_symbol_pattern_head(pat)]));
            }
            RecursiveHead::Predicate(pred, m, pvars) => {
                let args: Vec<Vec<DocNode>> = pvars
                    .iter()
                    .map(|v| vec![self.bind_param_node(v)])
                    .collect();
                out.push(DocNode::Math(vec![DocNode::MathHint {
                    kind: MathHintKind::Predicate,
                    marker: m.0.clone(),
                    fallback: pred.command.clone(),
                    target: Some(self.self_id.to_owned()),
                    neg: false,
                    self_head: true,
                    args,
                }]));
            }
        }
        let dom_nodes = self.lower_expr(&recursive.domain);
        let mut d_desc = vec![
            plain_var_node(&recursive.domain_var, None),
            sym("∈", Some("builtin#elem")),
        ];
        d_desc.extend(dom_nodes.clone());
        let dv = self.bind_var_node(
            &recursive.domain_var,
            "Recursion parameter",
            vec![DocNode::Math(d_desc)],
        );
        let mut dm = vec![dv, sym("∈", Some("builtin#elem"))];
        dm.extend(dom_nodes);
        out.push(DocNode::Txt(" ".to_string()));
        out.push(kw("on", "builtin#inductive_gen"));
        out.push(DocNode::Txt(" ".to_string()));
        out.push(DocNode::Math(dm));
        if !recursive.clauses.is_empty() {
            out.push(DocNode::Txt(": ".to_string()));
            out.push(declaration_list(&recursive.clauses, "; ", |cl| {
                let mut out = Vec::new();
                match cl {
                    RecursiveClause::Equation { lhs, rhs, .. } => {
                        let mut m = self.lower_expr(lhs);
                        m.push(sym("=", Some("builtin#eq")));
                        m.extend(self.lower_expr(rhs));
                        out.push(DocNode::Math(m));
                    }
                    RecursiveClause::Equivalence { lhs, rhs, .. } => {
                        out.push(DocNode::Math(self.lower_formula_math(lhs)));
                        out.push(DocNode::Txt(" ".to_string()));
                        out.push(kw("iff", "builtin#iff"));
                        out.push(DocNode::Txt(" ".to_string()));
                        out.extend(self.lower_stmt(rhs));
                    }
                }
                out
            }));
        }
        out.push(DocNode::Txt(".".to_string()));
        out
    }
}
