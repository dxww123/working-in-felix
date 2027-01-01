//! Resolve presentation comments against the actual syntax heads. These
//! optional hints never enter the checker, cache keys or source authority.
use super::*;
use notation::{Head, HeadKind};

#[derive(Clone, Debug, PartialEq)]
pub(super) struct Rule {
    pub owner: String,
    pub category: String,
    pub marker: String,
    pub arity: usize,
    pub template: String,
    pub command: Option<String>,
    pub infix: Option<String>,
    pub indexed: Option<String>,
}

pub(super) fn directives(source: &str) -> impl Iterator<Item = (usize, &str)> {
    source
        .strip_prefix('\u{feff}')
        .unwrap_or(source)
        .lines()
        .enumerate()
        .filter_map(|(i, s)| {
            let d = s
                .trim_start_matches([' ', '\t'])
                .strip_prefix('%')?
                .trim_start_matches([' ', '\t']);
            ["@render", "@hide"]
                .iter()
                .any(|key| {
                    d.strip_prefix(key).is_some_and(|rest| {
                        !rest.starts_with(|c: char| c == '_' || c.is_alphanumeric())
                    })
                })
                .then_some((i + 1, d))
        })
}

// A selector belongs to @render only when the bracket is adjacent.
// Resolve the declaration before inspecting its slots or hiding parameters.
fn select<'a, 'b>(heads: &'a [Head], tail: &'b str) -> Option<(&'a Head, &'b str, String)> {
    let mut category = None;
    let mut arity = None;
    let mut marker = None;
    let mut template = tail;
    if let Some(rest) = tail.strip_prefix('[') {
        let (selector, after) = rest.split_once(']')?;
        template = after;
        let mut spec = selector;
        if let Some((prefix, m)) = spec.split_once(':') {
            if m.is_empty() || !m.chars().all(|c| c == '_' || c.is_alphanumeric()) {
                return None;
            }
            marker = Some(m);
            spec = prefix;
        }
        if let Some((prefix, n)) = spec.split_once('/') {
            if !n.bytes().all(|b| b.is_ascii_digit()) {
                return None;
            }
            arity = Some(n.parse::<usize>().ok()?);
            spec = prefix;
        }
        category = Some(spec);
    }
    if !template.starts_with(char::is_whitespace) || template.trim().is_empty() {
        return None;
    }
    let mut matches = heads.iter().filter(|head| {
        let HeadKind::Math(kind) = head.kind else {
            return false;
        };
        category.is_none_or(|cat| {
            cat == kind.name()
                || matches!(
                    (kind, cat),
                    (MathHintKind::Relation, "relation_neg")
                        | (MathHintKind::Predicate, "predicate_neg")
                )
        }) && arity.is_none_or(|n| n == head.params.len())
            && marker.is_none_or(|m| m == head.marker)
    });
    let h = matches.next()?;
    matches.next().is_none().then(|| {
        (
            h,
            template.trim(),
            category.unwrap_or(h.kind.name()).to_string(),
        )
    })
}

fn hidden_slots(head: &Head, lines: &[&str]) -> Option<BTreeSet<usize>> {
    let mut slots = BTreeSet::new();
    for line in lines {
        let names = line.strip_prefix("@hide")?;
        if names.trim().is_empty() || !names.starts_with(char::is_whitespace) {
            return None;
        }
        for name in names.split_whitespace() {
            let slot = if let Some(digits) = name.strip_prefix('#') {
                if digits.starts_with('0') || !digits.bytes().all(|b| b.is_ascii_digit()) {
                    return None;
                }
                digits.parse().ok()?
            } else {
                let mut selected = head
                    .params
                    .iter()
                    .enumerate()
                    .filter(|(_, n)| n.as_deref() == Some(name));
                let index = selected.next()?.0;
                if selected.next().is_some() {
                    return None;
                }
                index + 1
            };
            if !slots.insert(slot) {
                return None;
            }
        }
    }
    Some(slots)
}

fn operator_pattern<'a>(block: &'a Block, head: &Head) -> Option<&'a Pattern> {
    match block {
        Block::Defn {
            defn: Defn::Op { head, .. },
            ..
        }
        | Block::Abbreviation {
            defn: Defn::Op { head, .. },
            ..
        } => Some(&head.symbol.pattern),
        Block::Signature { signature, .. } => match &signature.head {
            SignatureHead::Symbolic(p, _) => Some(&p.symbol.pattern),
            _ => None,
        },
        Block::Construction { construction, .. } => Some(&construction.head.symbol.pattern),
        Block::Inductive { inductive, .. } => Some(&inductive.head.symbol.pattern),
        Block::Datatype { datatype, .. } => std::iter::once(&datatype.head)
            .chain(datatype.clauses.iter().map(|cl| &cl.element))
            .find_map(|expr| match expr {
                Expr::Op(_, item, args)
                    if item.marker.0 == head.marker && args.len() == head.params.len() =>
                {
                    Some(&item.pattern)
                }
                _ => None,
            }),
        Block::RecursiveDefinition { recursive, .. } => match &recursive.head {
            RecursiveHead::Function(p) => Some(&p.symbol.pattern),
            _ => None,
        },
        _ => None,
    }
}

fn control_word(name: &str) -> Option<String> {
    (!name.is_empty() && name.bytes().all(|b| b.is_ascii_alphabetic())).then(|| name.to_owned())
}

// Only export an infix spelling for a binary operator with two bare holes.
// Never infer its spelling or argument order from its presentation template.
fn infix(block: &Block, head: &Head) -> Option<String> {
    match operator_pattern(block, head)?.0.as_slice() {
        [None, Some(Token::Command(name)), None] => control_word(name),
        _ => None,
    }
}

// An indexed operator supplies its owner in brackets and, when present,
// its operands in parentheses. Export only the complete patterns the
// readers understand. A decorated infix or a prefix is a different head.
fn indexed(block: &Block, head: &Head) -> Option<String> {
    use Token::{BracketL, BracketR, Command, ParenL, ParenR, Symbol};
    let [Some(Command(name)), Some(BracketL), None, Some(BracketR), args @ ..] =
        operator_pattern(block, head)?.0.as_slice()
    else {
        return None;
    };
    match args {
        [] | [Some(ParenL), None, Some(ParenR)] => control_word(name),
        [Some(ParenL), None, Some(Symbol(sep)), None, Some(ParenR)] if sep == "," => {
            control_word(name)
        }
        _ => None,
    }
}

// Prose has no resolved reference. Offer a spelling only for simple
// controls. An infix operator or a mixfix pattern cannot be read as a
// prefix command with the same arity.
fn command(block: &Block, head: &Head) -> Option<String> {
    fn token(t: &Token) -> Option<&str> {
        match t {
            Token::Command(s) => Some(s),
            _ => None,
        }
    }
    fn prefix(p: &Pattern) -> Option<&str> {
        let (first, tail) = p.0.split_first()?;
        if tail
            .iter()
            .flatten()
            .any(|t| !matches!(t, Token::InvisibleBraceL | Token::InvisibleBraceR))
        {
            return None;
        }
        token(first.as_ref()?)
    }
    if let Some(p) = operator_pattern(block, head) {
        return control_word(prefix(p)?);
    }
    let name = match block {
        Block::Defn { defn, .. } | Block::Abbreviation { defn, .. } => match defn {
            Defn::Predicate {
                head: DefnHead::SymbolicPredicate(pred, ..),
                ..
            } => Some(pred.command.as_str()),
            Defn::Predicate {
                head: DefnHead::Rel(_, rel, ..),
                ..
            } => token(&rel.token),
            // A fixed-slot binder has one braced argument for each source slot,
            // including the bound index and the body. Its bare constant still
            // has arity zero and cannot match the binder's display template.
            Defn::TypedConstant { token: t, .. } => token(t),
            _ => None,
        },
        Block::Signature { signature, .. } => match &signature.head {
            SignatureHead::TypedConstant { token: t, .. } => token(t),
            _ => None,
        },
        Block::Struct { .. } => Some(head.marker.as_str()),
        Block::Instance { instance, .. } => token(&instance.token),
        Block::Datatype { datatype, .. } => match &datatype.head {
            Expr::TypedConstant(_, t, _) => token(t),
            _ => None,
        },
        Block::RecursiveDefinition { recursive, .. } => match &recursive.head {
            RecursiveHead::Function(_) => None,
            RecursiveHead::Predicate(pred, ..) => Some(pred.command.as_str()),
        },
        _ => None,
    }?;
    control_word(name)
}

pub(super) fn collect(owner: &str, block: &Block, lines: &[&str], output: &mut Vec<Rule>) {
    let heads = notation::heads(block);
    let mut i = 0;
    while i < lines.len() {
        let line = lines[i];
        i += 1;
        let start = i;
        while i < lines.len() && lines[i].starts_with("@hide") {
            i += 1;
        }
        let Some((head, src, category)) = line
            .strip_prefix("@render")
            .and_then(|tail| select(notation::render_targets(Some(block), &heads, tail), tail))
        else {
            continue;
        };
        let Some(hidden) = hidden_slots(head, &lines[start..i]) else {
            continue;
        };
        let arity = head.params.len();
        if let Some(template) = template::compile(src, arity, &hidden) {
            output.push(Rule {
                owner: owner.to_owned(),
                category,
                marker: head.marker.clone(),
                arity,
                template,
                command: command(block, head),
                infix: infix(block, head),
                indexed: indexed(block, head),
            });
        }
    }
}

pub(super) fn local(owner: &str, source: &str, blocks: &[SourceBlock]) -> Vec<Rule> {
    let mut result = Vec::new();
    if !source.contains("@render") {
        return result;
    }
    for item in blocks {
        let body = &source[item.span.clone()];
        if matches!(item.block, Block::Proof { .. }) || !body.contains("@render") {
            continue;
        }
        let lines = directives(body).map(|(_, d)| d).collect::<Vec<_>>();
        collect(owner, &item.block, &lines, &mut result);
    }
    result
}

// Built-in syntax has no ordinary definition block. Resolve the same
// @render selectors against the language's lexicon, including arities.
// Never infer a rule from the spelling of an application in a library.
pub(super) fn primitives(prelude: Option<(&str, &ModuleSymbols)>) -> Vec<Rule> {
    let lex = felix_syntax::Lexicon::builtins();
    let mut heads = vec![];
    let mut add = |kind, marker: &str, arity| {
        heads.push(Head {
            kind: HeadKind::Math(kind),
            marker: marker.to_owned(),
            params: vec![None; arity],
            location: felix_syntax::Location::anonymous(1, 1),
        });
    };
    for op in lex.mixfix_table.iter().flat_map(|level| level.values()) {
        add(MathHintKind::Operator, &op.marker.0, op.pattern.arity());
    }
    for rel in &lex.relation_symbols {
        add(MathHintKind::Relation, &rel.marker.0, rel.parameter_arity);
    }
    for field in &lex.struct_funs {
        add(MathHintKind::StructOp, &field.0, 0);
        add(MathHintKind::StructOp, &field.0, 1);
    }

    // Reserved forms in the typed grammar are parsed directly, outside
    // the mixfix table. Narrative formulas still need their source slots.
    for ty in ["Set", "Prop"] {
        add(MathHintKind::Const, ty, 0);
    }
    for form in ["fun", "Apply"] {
        add(MathHintKind::Operator, form, 2);
    }

    directives(include_str!("primitives.tex"))
        .filter_map(|(_, d)| {
            let (head, src, category) = select(&heads, d.strip_prefix("@render")?)?;
            let marker = &head.marker;
            let alias = PRELUDE_ALIASES.iter().find(|(op, _)| op == marker);
            let owner = match (alias, prelude) {
                (Some((_, label)), Some((id, syms)))
                    if syms.resolve_marker(marker)? == format!("{id}#{label}") =>
                {
                    id
                }
                (None, None) => "builtin",
                _ => return None,
            };
            let command = if head.kind == HeadKind::Math(MathHintKind::Relation) {
                lex.relation_symbols
                    .iter()
                    .find_map(|rel| match &rel.token {
                        Token::Command(c) if rel.marker.0 == *marker => Some(c.clone()),
                        _ => None,
                    })
            } else {
                Some(marker.clone())
            };
            let arity = head.params.len();
            Some(Rule {
                owner: owner.to_owned(),
                category,
                marker: marker.clone(),
                arity,
                template: template::compile(src, arity, &BTreeSet::new())?,
                command,
                infix: None,
                indexed: None,
            })
        })
        .collect()
}

pub(super) fn write(w: &mut JsonWriter<impl Write>, rules: &[Rule]) -> io::Result<()> {
    w.raw(",\"render_templates\":[")?;
    for (index, rule) in rules.iter().enumerate() {
        if index > 0 {
            w.raw(",")?;
        }
        w.raw("{")?;
        w.kv_str("module", &rule.owner, true)?;
        w.kv_str("cat", &rule.category, false)?;
        w.kv_str("m", &rule.marker, false)?;
        w.kv_usize("arity", rule.arity, false)?;
        w.kv_str("template", &rule.template, false)?;
        if let Some(command) = &rule.command {
            w.kv_str("command", command, false)?;
        }
        if let Some(infix) = &rule.infix {
            w.kv_str("infix", infix, false)?;
        }
        if let Some(indexed) = &rule.indexed {
            w.kv_str("indexed", indexed, false)?;
        }
        w.raw("}")?;
    }
    w.raw("]")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn typed_grammar_commands_export_prose_slots() {
        let rules = primitives(None);
        for (name, category, template) in [
            ("Set", "const", r#"<mi mathvariant="normal">Set</mi>"#),
            ("Prop", "const", r#"<mi mathvariant="normal">Prop</mi>"#),
            ("fun", "operator", "<mo>λ</mo><x1/><mo>.</mo><x2/>"),
            ("Apply", "operator", "<x1/><mo>(</mo><x2/><mo>)</mo>"),
        ] {
            let rule = rules.iter().find(|r| r.marker == name).unwrap();
            assert_eq!(rule.category, category);
            assert_eq!(rule.command.as_deref(), Some(name));
            assert_eq!(rule.template, template);
        }
    }

    #[test]
    fn intrinsic_selectors_cover_only_real_heads_and_resolved_aliases() {
        let builtin = primitives(None);
        let mut syms = ModuleSymbols::default();
        assert!(primitives(Some(("P", &syms))).is_empty());
        for (_, label) in PRELUDE_ALIASES {
            register_marker("P", label, &mut syms);
        }
        register_prelude_builtin_aliases("P", &mut syms);
        let local = primitives(Some(("P", &syms)));
        assert_eq!(local.len(), PRELUDE_ALIASES.len());
        let rules: BTreeSet<_> = builtin
            .iter()
            .chain(&local)
            .map(|r| (&r.owner, &r.category, &r.marker, r.arity))
            .collect();
        assert_eq!(
            rules.len(),
            directives(include_str!("primitives.tex")).count()
        );
        let pair = local.iter().find(|r| r.marker == "pair").unwrap();
        assert_eq!(pair.template, "<mo>(</mo><x1/><mo>,</mo><x2/><mo>)</mo>");
        assert_eq!(pair.owner, "P");
        assert!(builtin
            .iter()
            .all(|r| r.owner == "builtin" && r.marker != "pair"));
        let notin = builtin
            .iter()
            .find(|r| r.marker == "elem" && r.category == "relation_neg")
            .unwrap();
        assert_eq!(notin.command.as_deref(), Some("in"));
        assert_eq!(notin.template, "<mo>∉</mo>");
        register_marker("P", "pair", &mut syms);
        assert!(!primitives(Some(("P", &syms)))
            .iter()
            .any(|r| r.marker == "pair"));
    }
}
