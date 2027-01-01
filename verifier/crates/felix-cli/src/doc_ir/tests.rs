use super::json::write_nodes;
use super::*;

#[test]
fn type_formatting_groups_domains_without_recursing_down_arrows() {
    let arrow = |a, b| ConcreteType::Arrow(Box::new(a), Box::new(b));
    use ConcreteType::{Prop, Set};
    let ty = arrow(arrow(Prop, Set), arrow(Set, Prop));
    assert_eq!(LowerCtx::format_type(&ty), "(Prop → Set) → Set → Prop");
    let deep = (0..4096).fold(Prop, |ty, _| arrow(Set, ty));
    assert_eq!(LowerCtx::format_type(&deep), "Set → ".repeat(4096) + "Prop");
}

#[test]
fn doc_ir_plans_portable_module_ids_before_writing() {
    let plan = |paths: &[&str]| module_rel_paths(paths.iter().map(Path::new), Path::new("lib"));
    assert_eq!(
        plan(&["lib/sub/foo.TeX"]).unwrap(),
        [("sub/foo".into(), "sub/foo.TeX".into())]
    );
    for alias in ["lib/sub/foo.TEX", "lib/sub/foo.TeX", "lib/Sub/Foo.tex"] {
        let error = plan(&["lib/sub/foo.tex", alias]).unwrap_err();
        assert!(
            error.contains("duplicate doc-ir module identity"),
            "{error}"
        );
    }
    for invalid in ["lib/.tex", "lib/...tex", "elsewhere/a.tex", "lib/../x.tex"] {
        assert!(plan(&[invalid]).is_err(), "{invalid}");
    }
}
use felix_syntax::{scan_complete_verification_text, FelixParser, Lexicon, SourceDescriptor};

fn parse_source(src: &str) -> Vec<SourceBlock> {
    let scan = scan_complete_verification_text(SourceDescriptor::new("test.tex"), src)
        .expect("scan test tex");
    let mut lexicon = Lexicon::builtins();
    let mut parser: Option<FelixParser> = None;
    let mut blocks = Vec::with_capacity(scan.chunks.len());
    for (idx, chunk) in scan.chunks.iter().enumerate() {
        let fixity = scan.chunk_fixities.get(idx).copied().flatten();
        if felix_syntax::adapt::adapt_lexicon_for_chunk_with_fixity(&mut lexicon, chunk, fixity)
            .expect("adapt test lexicon")
        {
            parser = None;
        }
        let active = parser.get_or_insert_with(|| FelixParser::from_lexicon(&lexicon));
        blocks.push(active.parse_block(chunk).expect("parse test chunk"));
    }
    source::locate_blocks(src, &scan, blocks).expect("locate parsed chunks")
}

#[test]
fn heading_ids_reserve_explicit_labels_and_avoid_generated_suffixes() {
    let text = "\\section{A}\n\\section{A}\n\\section{A 2}\n\
                \\section{Other}\n\\label{a-3}\n\\section{A}\n\\section{Last}\\label{last}\n";
    let (items, _) = lower_module("m", false, text, &[], &mut ModuleSymbols::default()).unwrap();
    let headings: Vec<_> = items
        .iter()
        .map(|item| match item {
            ModuleItemIr::Heading { id, line, .. } => (id.as_str(), *line),
            _ => panic!("unexpected item {item:?}"),
        })
        .collect();
    assert_eq!(
        headings,
        [
            ("a", 1),
            ("a-2", 2),
            ("a-2-2", 3),
            ("a-3", 4),
            ("a-4", 6),
            ("last", 7)
        ]
    );
}

#[test]
fn explicit_heading_ids_take_priority_even_when_declared_after_a_formal_block() {
    let text =
        "\\section{Topic}\n\\begin{lemma}\\label{t} For all $x$ we have $x=x$. \\end{lemma}\n\
                \\section{Pinned}\n\\label{topic}\n";
    let blocks = parse_source(text);
    let (items, _) =
        lower_module("m", false, text, &blocks, &mut ModuleSymbols::default()).unwrap();
    assert!(matches!(&items[0], ModuleItemIr::Heading { id, .. } if id == "topic-2"));
    assert!(matches!(&items[2], ModuleItemIr::Heading { id, .. } if id == "topic"));
}

#[test]
fn same_line_declarations_and_proofs_keep_individual_source_and_prose_order() {
    let first = r"\begin{theorem}\label{first} For all $x$ we have $x=x$. \end{theorem}";
    let first_proof = r"\begin{proof} Follows. \end{proof}";
    let second = r"\begin{lemma}\label{second} For all $y$ we have $y=y$. \end{lemma}";
    let second_proof = r"\begin{proof} Follows by \obv{first}. \end{proof}";
    let source = format!("\u{FEFF}开头🔎 {first}{first_proof} 过渡 {second} {second_proof} 尾声");
    let blocks = parse_source(&source);
    let (items, count) =
        lower_module("m", false, &source, &blocks, &mut ModuleSymbols::default()).unwrap();
    assert_eq!(count, 2);
    let [ModuleItemIr::Narrative { text: intro, .. }, ModuleItemIr::Decl(a), ModuleItemIr::Narrative { text: bridge, .. }, ModuleItemIr::Decl(b), ModuleItemIr::Narrative { text: end, .. }] =
        items.as_slice()
    else {
        panic!("wrong document order: {items:?}")
    };
    assert_eq!(
        [intro, bridge, end].map(String::as_str),
        ["开头🔎", "过渡", "尾声"]
    );
    assert_eq!(a.source_tex, first);
    assert_eq!(a.proof_source_tex.as_deref(), Some(first_proof));
    assert_eq!(b.source_tex, second);
    assert_eq!(b.proof_source_tex.as_deref(), Some(second_proof));
    assert_eq!((a.line, b.line), (1, 1));
}

#[test]
fn source_ranges_preserve_crlf_ignore_commented_delimiters_and_escape_json() {
    let theorem = concat!(
        "\\begin{theorem}\\label{a}\r\n",
        " % 注释 \\end{theorem}\r\n",
        " For all $x$ we have $x=x$.\r\n",
        "\\end{theorem}",
    );
    let proof = "\\begin{proof}\r\n Follows.\r\n\\end{proof}";
    let source = format!("% \\begin{{proof}}\r\n\t{theorem}{proof}\r\n% \\end{{proof}}\r\n");
    let blocks = parse_source(&source);
    let (items, count) =
        lower_module("m", false, &source, &blocks, &mut ModuleSymbols::default()).unwrap();
    assert_eq!(count, 1);
    let [ModuleItemIr::Decl(decl)] = items.as_slice() else {
        panic!("unexpected items")
    };
    assert_eq!(decl.line, 2);
    assert_eq!(decl.source_tex, theorem);
    assert_eq!(decl.proof_source_tex.as_deref(), Some(proof));
    let mut buf = Vec::new();
    write_module_item(&mut JsonWriter::new(&mut buf), &items[0]).unwrap();
    let json = String::from_utf8(buf).unwrap();
    assert!(json.contains(&format!("\"source_tex\":{}", quoted(theorem))));
    assert!(json.contains(&format!("\"proof_source_tex\":{}", quoted(proof))));
}

#[test]
fn standalone_boundary_comments_keep_the_proof_on_its_own_declaration() {
    let first = r"\begin{lemma}\label{first} $x=x$. \end{lemma}";
    let second = "\\begin\r\n  % π\r\n  {theorem}\\label{second} $y=y$. \\end{theorem}";
    let proof = "\\begin\n% proof\n{proof} Follows by \\auto. \\end\n  % end\n  {proof}";
    let source = format!("{first}\n{second}\n{proof}");
    let blocks = parse_source(&source);
    let (items, count) =
        lower_module("m", false, &source, &blocks, &mut ModuleSymbols::default()).unwrap();
    assert_eq!(count, 2);
    let [ModuleItemIr::Decl(a), ModuleItemIr::Decl(b)] = items.as_slice() else {
        panic!("unexpected items: {items:?}")
    };
    assert_eq!(a.source_tex, first);
    assert!(a.proof_source_tex.is_none());
    assert_eq!(b.source_tex, second);
    assert_eq!(b.proof_source_tex.as_deref(), Some(proof));
    assert_eq!((a.line, b.line), (1, 2));
}

#[test]
fn title_source_retains_tex_case_and_braced_closing_brackets() {
    let source = concat!(
        "\u{feff}\\section{一}\r\n",
        "\\begin{lemma}\r\n% before [title]\r\n",
        "[Bounds on {$[0,1]$} for\r\n% omitted ]\r\n $\\alpha_1$ and $\\beta$]",
        "\\label{bounds} $x=x$. \\end{lemma}",
        "\\begin{theorem}\\label{untitled} $y=y$. \\end{theorem}",
    );
    let (decls, _) = lower_tex_module("m", source);
    assert_eq!(
        decls[0].title.as_deref(),
        Some(r"Bounds on {$[0,1]$} for $\alpha_1$ and $\beta$")
    );
    assert_eq!(decls[1].title, None);
}

#[test]
fn adjacent_same_kind_declarations_do_not_share_a_line_slice() {
    let one = r"\begin{axiom}\label{ax_a} For all $x$ we have $x=x$. \end{axiom}";
    let two = r"\begin{axiom}\label{ax_b} For all $y$ we have $y=y$. \end{axiom}";
    let source = format!("\\section{{小节}} {one}{two}");
    let blocks = parse_source(&source);
    let (items, _) =
        lower_module("m", false, &source, &blocks, &mut ModuleSymbols::default()).unwrap();
    let [ModuleItemIr::Heading { .. }, ModuleItemIr::Decl(a), ModuleItemIr::Decl(b)] =
        items.as_slice()
    else {
        panic!("unexpected items")
    };
    assert_eq!(a.source_tex, one);
    assert_eq!(b.source_tex, two);
    assert!(a.proof_source_tex.is_none() && b.proof_source_tex.is_none());
}

fn lower_tex_module(mod_id: &str, src: &str) -> (Vec<DeclIr>, Vec<String>) {
    let blocks = parse_source(src);
    let mut syms = ModuleSymbols::default();
    let mut decls = Vec::new();
    let mut jsons = Vec::new();
    for source in &blocks {
        let SourceBlock { block, span, .. } = source;
        if matches!(block, Block::Proof { .. }) {
            continue;
        }
        register_block_symbols(mod_id, block, &mut syms);
        let (mut decl, tracker) =
            lower_declaration_block(mod_id, source, &syms, &src[span.clone()]).unwrap();
        decl.vars = tracker.entries;
        let mut buf = Vec::new();
        {
            let mut w = JsonWriter::new(&mut buf);
            write_nodes(&mut w, &decl.statement).expect("serialize statement");
            w.flush().expect("flush json");
        }
        jsons.push(String::from_utf8(buf).expect("utf8 json"));
        decls.push(decl);
    }
    (decls, jsons)
}

fn find_node<'a>(nodes: &'a [DocNode], cat: &str, marker: &str) -> Option<&'a DocNode> {
    let find = |children: &'a Vec<DocNode>| find_node(children, cat, marker);
    nodes.iter().find_map(|n| match n {
        DocNode::MathHint {
            kind,
            marker: m,
            args,
            ..
        } => {
            if kind.name() == cat && m == marker {
                Some(n)
            } else {
                args.iter().find_map(find)
            }
        }
        DocNode::Phrase {
            kind,
            marker: m,
            children,
            ..
        } => {
            if kind.name() == cat && m == marker {
                Some(n)
            } else {
                find(children)
            }
        }
        DocNode::Math(c)
        | DocNode::ConjunctionList { children: c, .. }
        | DocNode::DeclarationList(c)
        | DocNode::Grp(c)
        | DocNode::Fence { children: c, .. }
        | DocNode::Ref { children: c, .. } => find(c),
        DocNode::SetComp { lhs, rhs, .. } => find(lhs).or_else(|| find(rhs)),
        _ => None,
    })
}

// Return the sole English tree. Arguments appear in reading order, each
// carrying the same binding as its occurrence in the rest of the statement.
fn phrase<'a>(
    decl: &'a DeclIr,
    cat: &str,
    marker: &str,
    head: bool,
    neg: bool,
    plural: bool,
) -> &'a [DocNode] {
    let Some(DocNode::Phrase {
        children,
        target,
        self_head,
        neg: negative,
        plural: multiple,
        ..
    }) = find_node(&decl.statement, cat, marker)
    else {
        panic!("missing {cat} {marker} in {decl:?}")
    };
    assert_eq!((*self_head, *negative, *multiple), (head, neg, plural));
    assert_eq!(
        target.as_deref().unwrap().split_once('#').unwrap().1,
        marker
    );
    assert!(!children.is_empty());
    children
}

fn variables(nodes: &[DocNode]) -> Vec<&str> {
    nodes
        .iter()
        .filter_map(|n| match n {
            DocNode::Math(c) => match c.as_slice() {
                [DocNode::Var {
                    base, vid: Some(_), ..
                }] => Some(base.as_str()),
                _ => panic!("expected one bound variable in {c:?}"),
            },
            _ => None,
        })
        .collect()
}

fn contains_word(nodes: &[DocNode], word: &str) -> bool {
    nodes
        .iter()
        .any(|n| matches!(n, DocNode::Kw {text, ..} if text == word))
}

#[test]
fn prose_connectives_preserve_the_checked_grouping() {
    fn fallback(nodes: &[DocNode]) -> String {
        let mut text = String::new();
        for node in nodes {
            match node {
                DocNode::Math(_) => text.push('M'),
                DocNode::Phrase { .. } => text.push('P'),
                DocNode::Kw { text: word, .. } | DocNode::Txt(word) => text.push_str(word),
                DocNode::Grp(c) | DocNode::ConjunctionList { children: c, .. } => {
                    text.push_str(&fallback(c))
                }
                _ => panic!("unexpected node: {node:?}"),
            }
        }
        text
    }
    let lower = |statement: &str| {
        let source = format!(r"\begin{{theorem}}\label{{scope}} {statement}. \end{{theorem}}");
        let (decls, _) = lower_tex_module("m", &source);
        fallback(&decls[0].statement)
    };
    assert_eq!(lower(r"($x=y$ iff $x=z$) or $y\neq z$"), "(M iff M) or M.");
    assert_eq!(lower(r"$x=y$ iff ($x=z$ or $y\neq z$)"), "M iff (M or M).");
    assert_eq!(lower(r"$x=y$ iff $x=z$ or $y\neq z$"), "M iff (M or M).");
    let list = r"\begin{itemize}\item $x=y$ or $x=z$ \item $y\neq z$\end{itemize}";
    assert_eq!(lower(list), "(M or M) and M.");
    assert_eq!(
        lower(&format!("\nSuppose {list}. Then $x=x$")),
        "Suppose (M or M) and M. Then M."
    );

    assert_eq!(
        lower(
            r"
Suppose \begin{enumerate}
    \item there exists a set $x$ such that $x=y$
    \item $y=z$
\end{enumerate}.
Then $y=z$"
        ),
        "Suppose (there exists a P M such that M) and M.\nThen M."
    );
    for subject in [
        r"$x$ equals every set $y$ such that $y=x$",
        r"$x$ equals the $y$ such that $y=x$",
    ] {
        let list = format!(r"\begin{{itemize}}\item {subject} \item $x\neq x$\end{{itemize}}");
        assert_eq!(lower(&list), "(P) and M.");
    }
}

#[test]
fn conjunction_lists_preserve_item_boundaries_and_nested_scopes() {
    let list = r"\begin{enumerate}
        \item $a=b$ and $b=c$
        \item \begin{itemize}\item $x=y$ or $x=z$ \item $a=c$ and $b=b$\end{itemize}
        \item for all $x$ we have $x=x$
    \end{enumerate}";
    for sentence in [
        list.to_string(),
        format!("Suppose {list}. Then $a=c$"),
        format!("there exists a set $y$ such that {list}"),
    ] {
        let source = format!(r"\begin{{lemma}}\label{{items}} {sentence}. \end{{lemma}}");
        let (decls, serialized) = lower_tex_module("m", &source);
        let json = &serialized[0];
        assert_eq!(json.matches(r#""list":"enumerate""#).count(), 1, "{json}");
        assert_eq!(json.matches(r#""list":"itemize""#).count(), 1);
        assert_eq!(json.matches("builtin#and").count(), 5);
        assert_eq!(json.matches("builtin#or").count(), 1);
        let list_node = decls[0]
            .statement
            .iter()
            .find_map(|n| match n {
                DocNode::ConjunctionList {
                    ordered: true,
                    children,
                } => Some(children),
                _ => None,
            })
            .unwrap();
        assert_eq!(list_node.len(), 9);
        assert!(list_node
            .iter()
            .step_by(4)
            .all(|n| matches!(n, DocNode::Grp(_))));
    }
    let plain = r"\begin{lemma}\label{plain}
        % \begin{enumerate}\item \item \end{enumerate}
        $a=b$ and $b=c$.
    \end{lemma}";
    let (_, serialized) = lower_tex_module("m", plain);
    assert!(!serialized[0].contains(r#""list":"#));
}

#[test]
fn proof_assumption_lists_do_not_swallow_neighbouring_steps() {
    let src = r"\begin{lemma}\label{steps} $x=x$. \end{lemma}
        \begin{proof}
            Assume \begin{itemize}\item $a=b$ \item $b=c$\end{itemize}.
            Assume $x=y$.
            Follows.
        \end{proof}";
    let (items, _) = lower_module(
        "m",
        false,
        src,
        &parse_source(src),
        &mut ModuleSymbols::default(),
    )
    .unwrap();
    let ModuleItemIr::Decl(decl) = &items[0] else {
        panic!()
    };
    assert_eq!(decl.proof.len(), 3);
    let ProofStepIr::Para(line) = &decl.proof[0] else {
        panic!()
    };
    assert!(matches!(
        &line[2],
        DocNode::ConjunctionList { ordered: false, .. }
    ));
}

#[test]
fn declaration_lists_keep_single_fields_law_references_and_nested_conjunctions() {
    let src = r"\begin{struct}\label{demo}
        A widget $X$ is a onesorted structure equipped with
        \begin{enumerate}
            \item\label{widget_map} a map $\widgetMap[X]:\carrier[X]\to\carrier[X]$;
        \end{enumerate}
        such that
        \begin{enumerate}
            \item\label{widget_first} for all $x$ we have $x=x$.
            \item\label{widget_second} for all $y$ we have
                \begin{itemize}\item $y=y$ \item $y=y$\end{itemize}.
        \end{enumerate}
    \end{struct}";
    let (decls, jsons) = lower_tex_module("m", src);
    assert_eq!(decls[0].sub_decls.len(), 3);
    let json = &jsons[0];
    assert_eq!(
        json.matches(r#""list_kind":"declaration""#).count(),
        2,
        "{json}"
    );
    assert_eq!(json.matches(r#""list":"itemize""#).count(), 1);
    assert!(json.contains("m#widget_second") && json.contains("m#widget_map"));
    assert_eq!(json.matches("builtin#type_ann").count(), 1);
    assert!(!json.contains(r#""v":"_""#));
}

#[test]
fn datatype_templates_use_the_selected_constructor_pattern_and_slots() {
    let src = r"\begin{datatype}\label{expressions}
        % @render \mathrm{Expr}
        % @render[operator/0:leaf] ⊥
        % @render[operator/1:branch] b_{#1}
        % @render[operator/2:joinTrees] (#1→#2)
        %! infixr 0
        Define $\expressions$ inductively as follows.
        \begin{enumerate}
            \item $\leaf\in\expressions$.
            \item $\branch{x}\in\expressions$ for $x\in\expressions$.
            \item $(p\joinTrees q)\in\expressions$ for $p\in\expressions$ and $q\in\expressions$.
        \end{enumerate}
    \end{datatype}";
    let blocks = parse_source(src);
    let heads = notation::heads(&blocks[0].block);
    assert_eq!(heads.len(), 4);
    assert_eq!(heads[2].params, [Some("x".to_owned())]);
    let rules = display::local("m", src, &blocks);
    assert_eq!(rules.len(), 4);
    for (rule, name) in rules.iter().zip(["expressions", "leaf", "branch"]) {
        assert_eq!(rule.command.as_deref(), Some(name));
        assert_eq!(rule.infix, None);
    }
    assert_eq!(rules[3].command, None);
    assert_eq!(rules[3].infix.as_deref(), Some("joinTrees"));
    assert_eq!(
        rules[3].template,
        "<mo>(</mo><x1/><mo>→</mo><x2/><mo>)</mo>"
    );
    let (_, jsons) = lower_tex_module("m", src);
    assert_eq!(jsons[0].matches(r#""head":true"#).count(), 4);
    assert!(jsons[0].contains(r#""ref":"m#expressions""#));
    let scan = scan_complete_verification_text(SourceDescriptor::new("test.tex"), src).unwrap();
    let ast = blocks.into_iter().map(|b| b.block).collect::<Vec<_>>();
    assert!(notation::lint(src, &scan, &ast).is_empty());
    let invalid = src.replace("operator/0:leaf", "operator/0:fake");
    let errors = notation::lint(&invalid, &scan, &ast);
    assert_eq!(errors.len(), 1);
    assert_eq!(errors[0].code, "NOTATION_BAD_SELECTOR");
}

#[test]
fn constructor_bounds_remain_in_their_own_enumerated_item() {
    let src = r"\begin{datatype}\label{trees}
        Define $\trees$ inductively as follows.
        \begin{enumerate}
            \item $\leaf \in \trees$.
            \item $\branch{x}\in\trees$ for $x\in\trees$.
        \end{enumerate}
    \end{datatype}";
    let (_, jsons) = lower_tex_module("m", src);
    let json = &jsons[0];
    assert!(json.contains(r#""list_kind":"declaration""#));
    assert!(json.contains(r#""v":" | ""#) && json.contains(r#""v":" for ""#));
    assert_eq!(json.matches("builtin#elem").count(), 3);
    assert_eq!(json.matches(r#""v":"x""#).count(), 2);
}

#[test]
fn typed_constant_instance_and_usage_emit_const_hint() {
    let src = r#"
\begin{instance}\label{real_field_inst}
The onesorted structure $\RealField = \structure{\carrier = \emptyset}$.
\end{instance}

\begin{proposition}\label{use_real_field}
$\carrier[\RealField] = \emptyset$.
\end{proposition}
"#;
    let (decls, jsons) = lower_tex_module("test/const", src);
    assert_eq!(decls.len(), 2);

    // Instance head has self_head: true, cat: "const", marker: "RealField"
    let head = find_node(&decls[0].statement, "const", "RealField")
        .expect("instance head should emit const hint");
    match head {
        DocNode::MathHint {
            kind,
            marker,
            fallback,
            target,
            neg,
            self_head,
            args,
        } => {
            assert_eq!(*kind, MathHintKind::Const);
            assert_eq!(marker, "RealField");
            assert_eq!(fallback, "RealField");
            assert_eq!(target.as_deref(), Some("test/const#real_field_inst"));
            assert!(!*neg);
            assert!(*self_head);
            assert!(args.is_empty());
        }
        _ => unreachable!(),
    }
    assert!(jsons[0].contains("\"cat\":\"const\",\"m\":\"RealField\""));
    assert!(jsons[0].contains("\"head\":true"));
    assert!(!jsons[0].contains("\"prose\":true"));

    // Usage has self_head: false and resolves target to real_field_inst
    let usage = find_node(&decls[1].statement, "const", "RealField")
        .expect("TypedConstant usage should emit const hint");
    match usage {
        DocNode::MathHint {
            target,
            self_head,
            neg,
            args,
            ..
        } => {
            assert_eq!(target.as_deref(), Some("test/const#real_field_inst"));
            assert!(!*self_head);
            assert!(!*neg);
            assert!(args.is_empty());
        }
        _ => unreachable!(),
    }

    // Builtin `carrier` structop resolves to builtin#struct_agg
    let carrier = find_node(&decls[1].statement, "structop", "carrier")
        .expect("carrier structop should emit hint");
    match carrier {
        DocNode::MathHint { target, args, .. } => {
            assert_eq!(target.as_deref(), Some("builtin#struct_agg"));
            assert_eq!(args.len(), 1);
        }
        _ => unreachable!(),
    }
}

#[test]
fn phrase_case_is_local_to_the_checked_body() {
    let src = r"
\begin{abbreviation}[The stvk System]\label{motion}
$u$ solves the StVK system with initial displacement $f$ iff $u=f$.
\end{abbreviation}

\begin{lemma}[STVK]\label{pair}
% stvk SYSTEM
Suppose $u$ and $v$ solve the StVK system with initial displacement $f$.
Then $u$ solves the StVK system with initial displacement $f$.
\end{lemma}
\begin{proof}
    Assume $u$ solves the STVK system with initial displacement $f$.
    Follows.
\end{proof}

\begin{lemma}\label{mixed}
Suppose $u$ solves the STVK system with initial displacement $f$.
Then $u$ solves the StVK system with initial displacement $f$.
\end{lemma}";
    let blocks = parse_source(src);
    let (_, jsons) = lower_tex_module("test/case", src);
    assert!(jsons[0].contains("solves the StVK system"));
    assert!(jsons[1].contains("solve the StVK system"));
    assert!(jsons[1].contains("solves the StVK system"));
    assert!(jsons[2].contains("solves the stvk system"));
    assert_eq!(blocks[2].spellings["stvk"], "STVK");
    assert!(!blocks[3].spellings.contains_key("stvk"));
    let (items, _) = lower_module("m", false, src, &blocks, &mut ModuleSymbols::default()).unwrap();
    let ModuleItemIr::Decl(decl) = &items[1] else {
        panic!()
    };
    let ProofStepIr::Para(line) = &decl.proof[0] else {
        panic!()
    };
    let mut bytes = Vec::new();
    write_nodes(&mut JsonWriter::new(&mut bytes), line).unwrap();
    assert!(String::from_utf8(bytes)
        .unwrap()
        .contains("solves the STVK system"));
}

#[test]
fn verb_phrase_positive_negated_plural_and_self_head() {
    let src = r#"
\begin{definition}\label{complex_has_circle_integral}
$f$ has integral $z$ around the circle centered at $a$ with radius $s$ iff $f = z$ and $a = s$.
\end{definition}

\begin{proposition}\label{pos_verb}
For all $f, z, a, s$ we have $f$ has integral $z$ around the circle centered at $a$ with radius $s$.
\end{proposition}

\begin{proposition}\label{neg_verb}
For all $f, z, a, s$ we have $f$ does not have integral $z$ around the circle centered at $a$ with radius $s$.
\end{proposition}

\begin{proposition}\label{plural_verb}
For all $f, g, z, a, s$ we have $f$ and $g$ have integral $z$ around the circle centered at $a$ with radius $s$.
\end{proposition}
"#;
    let (decls, jsons) = lower_tex_module("test/verb", src);
    assert_eq!(decls.len(), 4);

    let marker = "complex_has_circle_integral";
    let vars = ["f", "z", "a", "s"];
    assert_eq!(decls[0].vars.len(), vars.len());
    assert_eq!(
        decls[0].heads[0]
            .params
            .iter()
            .map(|p| p.as_deref().unwrap())
            .collect::<Vec<_>>(),
        vars
    );
    for (i, d) in decls.iter().enumerate() {
        let children = phrase(d, "verb", marker, i == 0, i == 2, i == 3);
        if i == 3 {
            assert_eq!(variables(children), ["f", "g", "z", "a", "s"]);
        } else {
            assert_eq!(variables(children), vars);
        }
        assert_eq!(contains_word(children, "and"), i == 3);
        assert_eq!(contains_word(children, "does not"), i == 2);
        assert_eq!(jsons[i].matches(r#""t":"phrase""#).count(), 1);
        assert_eq!(jsons[i].contains(r#""head":true"#), i == 0);
        assert_eq!(jsons[i].contains(r#""neg":true"#), i == 2);
        assert_eq!(jsons[i].contains(r#""plural":true"#), i == 3);
        assert!(jsons[i].contains("test/verb#complex_has_circle_integral"));
        let mut bytes = Vec::new();
        let pred = find_node(&d.statement, "verb", marker).unwrap();
        write_nodes(&mut JsonWriter::new(&mut bytes), std::slice::from_ref(pred)).unwrap();
        let json = String::from_utf8(bytes).unwrap();
        for key in [r#""prose":"#, r#""fb":"#, r#""fallback":"#, r#""a":"#] {
            assert!(!json.contains(key), "{key} in {json}");
        }
    }
}

#[test]
fn adj_noun_and_attributive_phrases() {
    let src = r#"
\begin{definition}\label{teezero}
$X$ is \teezero\ iff $X = \emptyset$.
\end{definition}

\begin{abbreviation}\label{teezero_space}
$X$ is a \teezero-space iff $X$ is \teezero.
\end{abbreviation}

\begin{proposition}\label{use_teezero}
For all $X, Y$ we have if $X$ is not \teezero, then $X$ and $Y$ are \teezero-spaces.
\end{proposition}

\begin{proposition}\label{use_left_adj_teezero}
For every \teezero\ set $X$ we have $X = \emptyset$.
\end{proposition}
"#;
    let (decls, jsons) = lower_tex_module("test/topo", src);
    assert_eq!(decls.len(), 4);

    for (index, cat, marker) in [(0, "adj", "teezero"), (1, "noun", "teezero_space")] {
        let d = &decls[index];
        assert_eq!(d.vars.len(), 1);
        let words = phrase(d, cat, marker, true, false, false);
        assert_eq!(variables(words), ["X"]);
        assert!(contains_word(words, "is"));
        assert!(find_node(words, cat, marker).is_none(), "duplicate phrase");
        assert_eq!(d.heads[0].params, [Some("X".to_owned())]);
    }
    let neg = phrase(&decls[2], "adj", "teezero", false, true, false);
    assert!(contains_word(neg, "not"));
    assert_eq!(variables(neg), ["X"]);
    let plural = phrase(&decls[2], "noun", "teezero_space", false, false, true);
    assert_eq!(variables(plural), ["X", "Y"]);
    assert!(contains_word(plural, "are"));
    assert!(jsons[2].contains(r#""plural":true"#));
    assert!(jsons[2].contains(r#""neg":true"#));
    let attr = phrase(&decls[3], "adj", "teezero", false, false, false);
    assert!(variables(attr).is_empty());
}

#[test]
fn fun_phrase_and_typed_constant_defn_signature_heads() {
    let src = r#"
\begin{definition}\label{singleton_closure}
The singleton closure of $x$ is $\{x\}$.
\end{definition}

\begin{proposition}\label{use_fun_phrase}
For all $x$ we have the singleton closure of $x$ equals $\{x\}$.
\end{proposition}

\begin{signature}\label{sig_const}
$\MySigConst : \Set$.
\end{signature}

\begin{definition}\label{def_const}
$\MyDefConst : \Set = \MySigConst$.
\end{definition}

\begin{signature}\label{sig_adj}
$x$ can be nice.
\end{signature}
"#;
    let (decls, jsons) = lower_tex_module("test/fun", src);
    assert_eq!(decls.len(), 5);

    assert_eq!(decls[0].vars.len(), 1);
    for (i, d) in decls[..2].iter().enumerate() {
        let words = phrase(d, "noun", "singleton_closure", i == 0, false, false);
        assert!(matches!(words.first(), Some(DocNode::Kw { text, .. }) if text == "the"));
        assert_eq!(variables(words), ["x"]);
        assert!(jsons[i].contains("test/fun#singleton_closure"));
    }

    // 2. SignatureHead::TypedConstant
    let sig_c = find_node(&decls[2].statement, "const", "MySigConst")
        .expect("SignatureHead::TypedConstant should emit const hint");
    match sig_c {
        DocNode::MathHint { self_head, .. } => {
            assert!(*self_head);
        }
        _ => unreachable!(),
    }

    // 3. Defn::TypedConstant head + usage of MySigConst
    let def_c = find_node(&decls[3].statement, "const", "MyDefConst")
        .expect("Defn::TypedConstant should emit const hint");
    match def_c {
        DocNode::MathHint { self_head, .. } => {
            assert!(*self_head);
        }
        _ => unreachable!(),
    }
    let use_sig_c = find_node(&decls[3].statement, "const", "MySigConst")
        .expect("MySigConst usage should resolve to signature");
    match use_sig_c {
        DocNode::MathHint {
            target, self_head, ..
        } => {
            assert_eq!(target.as_deref(), Some("test/fun#sig_const"));
            assert!(!*self_head);
        }
        _ => unreachable!(),
    }

    // 4. SignatureHead::Adj
    let adj = phrase(&decls[4], "adj", "sig_adj", true, false, false);
    assert_eq!(variables(adj), ["x"]);
    assert!(jsons[4].contains("\"head\":true"));
}

#[test]
fn declaration_heads_classify_syntax_not_template_spelling() {
    let source = r"
\begin{definition}\label{comparable}
    $x$ is comparable with $y$ iff $x=y$.
\end{definition}
\begin{abbreviation}\label{same}
    $x\sameAs y$ iff $x=y$.
\end{abbreviation}
\begin{definition}\label{pred}
    $\BothSame{x}{y}$ iff $x=y$.
\end{definition}
\begin{definition}\label{pair}
    $\MakePair{x}{y}=\{x,y\}$.
\end{definition}
\begin{definition}\label{closure}
    The singleton closure of $x$ is $\{x\}$.
\end{definition}
";
    let blocks = parse_source(source);
    let heads: Vec<_> = blocks
        .iter()
        .flat_map(|b| crate::notation::heads(&b.block))
        .collect();
    let keys: Vec<_> = heads
        .iter()
        .map(|h| (h.kind.name(), h.marker.as_str(), h.params.len()))
        .collect();
    assert_eq!(
        keys,
        [
            ("adj", "comparable", 2),
            ("relation", "same", 0),
            ("predicate", "pred", 2),
            ("operator", "pair", 2),
            ("noun", "closure", 1)
        ]
    );
    assert_eq!(heads[0].params[1].as_deref(), Some("y"));
    assert_eq!(heads[0].location.line, 3);
}

#[test]
fn negative_symbolic_predicate_has_one_sign_and_retains_outer_negations() {
    let src = r"
\begin{definition}\label{same}
    % @render[predicate/2] #1=#2
    % @render[predicate_neg/2] #1≠#2
    $\BothSame{x}{y}$ iff $x=y$.
\end{definition}
\begin{definition}\label{apart}
    $\Distinct{x}{y}$ iff $\lnot \BothSame{x}{y}$.
\end{definition}
\begin{definition}\label{together}
    $\Together{x}{y}$ iff $\lnot (\lnot \BothSame{x}{y})$.
\end{definition}";
    let (decls, jsons) = lower_tex_module("negative", src);
    for d in &decls[1..] {
        assert!(matches!(
            find_node(&d.statement, "predicate", "same"),
            Some(DocNode::MathHint {
                kind: MathHintKind::Predicate,
                neg: true,
                self_head: false,
                ..
            })
        ));
    }
    assert!(!jsons[1].contains("builtin#not"));
    assert_eq!(jsons[2].matches("builtin#not").count(), 1);
    assert_eq!(jsons[2].matches(r#""neg":true"#).count(), 1);
}
