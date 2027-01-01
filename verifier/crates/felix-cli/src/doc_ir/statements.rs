use super::*;

impl LowerCtx<'_> {
    pub(super) fn lower_stmt(&mut self, stmt: &Stmt) -> Vec<DocNode> {
        self.nested(|ctx| ctx.lower_stmt_inner(stmt))
    }

    pub(super) fn lower_stmt_operand(&mut self, stmt: &Stmt) -> Vec<DocNode> {
        group_operand(stmt, self.lower_stmt(stmt))
    }

    fn lower_stmt_inner(&mut self, stmt: &Stmt) -> Vec<DocNode> {
        match stmt {
            Stmt::Formula(f) => vec![DocNode::Math(self.lower_formula_math(f))],
            Stmt::VerbPhrase { args, verb } => {
                let mut subject = self.lower_terms_list(args);
                subject.push(DocNode::Txt(" ".into()));
                self.lower_verb_phrase(verb, args.len() > 1, subject)
            }
            Stmt::Noun {
                polarity,
                args,
                noun,
            } => {
                let plural = args.len() > 1;
                let neg = *polarity == Sign::Negative;
                let mut out = self.lower_terms_list(args);
                out.push(DocNode::Txt(" ".into()));
                out.push(kw(if plural { "are" } else { "is" }, "builtin#pred"));
                out.push(DocNode::Txt(" ".into()));
                if neg {
                    out.push(kw("not", "builtin#not"));
                    out.push(DocNode::Txt(" ".into()));
                }
                if noun.left_adjs.is_empty()
                    && noun.right_adjs.is_empty()
                    && noun.names.is_empty()
                    && matches!(noun.bound, Bound::Unbounded)
                    && noun.such_that.is_none()
                {
                    vec![self.lower_noun_core(noun, plural, neg, out, !plural)]
                } else {
                    out.extend(self.lower_noun_phrase(noun, plural, !plural));
                    out
                }
            }
            Stmt::Struct(subj, snp) => {
                let mut out = self.lower_term(subj);
                out.push(DocNode::Txt(" ".to_string()));
                out.push(kw("is", "builtin#pred"));
                out.push(DocNode::Txt(" ".to_string()));
                out.extend(self.lower_struct_np(snp, false, true));
                out
            }
            Stmt::ExactStruct(subj, app) => {
                let mut out = self.lower_term(subj);
                out.push(DocNode::Txt(" ".to_string()));
                out.push(kw("is an", "builtin#pred"));
                out.push(DocNode::Txt(" ".to_string()));
                out.push(kw("exact", "builtin#extending"));
                out.push(DocNode::Txt(" ".to_string()));
                out.extend(self.lower_struct_app(app, false));
                out
            }
            Stmt::Neg(_, inner) => {
                let mut out = vec![
                    kw("it is not the case that", "builtin#not"),
                    DocNode::Txt(" ".to_string()),
                ];
                out.extend(self.lower_stmt_operand(inner));
                out
            }
            Stmt::Exists(_, np) => {
                self.vars.push_scope();
                let mut out = vec![
                    kw("there exists", "builtin#exists"),
                    DocNode::Txt(" ".to_string()),
                ];
                out.extend(self.lower_noun_phrase_binding(
                    np,
                    false,
                    true,
                    Some("Existential variable (∃)"),
                ));
                self.vars.pop_scope();
                out
            }
            Stmt::Connected {
                connective,
                left,
                right,
                ..
            } => {
                if *connective == Connective::Conjunction {
                    if let Some(list) = self.lower_list(stmt) {
                        return vec![list];
                    }
                }
                let mut out = self.lower_stmt_operand(left);
                out.push(DocNode::Txt(" ".to_string()));
                out.push(kw(
                    connective_word(*connective),
                    connective_builtin(*connective),
                ));
                out.push(DocNode::Txt(" ".to_string()));
                out.extend(self.lower_stmt_operand(right));
                out
            }
            Stmt::QuantPhrase { phrase, body, .. } => {
                self.vars.push_scope();
                let q = phrase.quantifier;
                let mut out = vec![
                    kw(quantifier_prefix(q), quantifier_builtin(q)),
                    DocNode::Txt(" ".to_string()),
                ];
                out.extend(self.lower_noun_phrase_binding(
                    &phrase.noun_phrase,
                    false,
                    false,
                    Some(quantifier_var_role(q)),
                ));
                out.push(DocNode::Txt(" ".to_string()));
                out.push(kw(quantifier_sep(q), "builtin#such_that"));
                out.push(DocNode::Txt(" ".to_string()));
                out.extend(self.lower_stmt(body));
                self.vars.pop_scope();
                out
            }
            Stmt::SymbolicQuantified {
                quantifier,
                vars,
                bound,
                such_that,
                body,
                ..
            } => {
                self.vars.push_scope();
                let q = *quantifier;
                let mut out = vec![
                    kw(quantifier_prefix(q), quantifier_builtin(q)),
                    DocNode::Txt(" ".to_string()),
                ];
                let header = self.bind_vars_with_bound(vars, bound, quantifier_var_role(q));
                out.push(DocNode::Math(header));
                if let Some(st) = such_that {
                    out.push(DocNode::Txt(" ".to_string()));
                    out.push(kw("such that", "builtin#such_that"));
                    out.push(DocNode::Txt(" ".to_string()));
                    out.extend(self.lower_stmt(st));
                }
                out.push(DocNode::Txt(" ".to_string()));
                out.push(kw(quantifier_sep(q), "builtin#such_that"));
                out.push(DocNode::Txt(" ".to_string()));
                out.extend(self.lower_stmt(body));
                self.vars.pop_scope();
                out
            }
        }
    }

    pub(super) fn record_suppose_var_hint(&mut self, stmt: &Stmt, lowered: &[DocNode]) {
        let subj_var = match stmt {
            Stmt::Noun { args, .. } | Stmt::VerbPhrase { args, .. } => match args.first() {
                Some(Term::Expr(Expr::Var(v))) => Some(v.name_key()),
                _ => None,
            },
            Stmt::Struct(subj, _) | Stmt::ExactStruct(subj, _) => match subj.as_ref() {
                Term::Expr(Expr::Var(v)) => Some(v.name_key()),
                _ => None,
            },
            Stmt::Formula(Formula::Chain(Chain::Base { lhs, .. })) => match lhs.first() {
                Some(Expr::Var(v)) => Some(v.name_key()),
                _ => None,
            },
            _ => None,
        };
        if let Some(key) = subj_var {
            let mut note = vec![DocNode::Txt("Assumed: ".to_string())];
            note.extend(lowered.iter().cloned());
            note.push(DocNode::Txt(".".to_string()));
            self.vars.append_assumption_note(&key, note);
        }
    }

    pub(super) fn lower_assumptions(
        &mut self,
        asms: &[Asm],
        source: Option<(&str, usize)>,
        follow_line: Option<usize>,
    ) -> Vec<DocNode> {
        let restored = restore_list_assumptions(self.lists, asms);
        let asms = restored.as_deref().unwrap_or(asms);
        let keywords = source.map(|(tex, _line)| {
            (
                count_assumption_keyword(tex, &["Let"]),
                count_assumption_keyword(tex, &["Suppose", "Assume"]),
            )
        });
        let mut out = Vec::new();
        let mut segment_starts = Vec::new();
        for asm in asms {
            segment_starts.push(out.len());
            match asm {
                Asm::Suppose(s) => {
                    let s_nodes = self.lower_stmt(s);
                    self.record_suppose_var_hint(s, &s_nodes);
                    out.push(kw("Suppose", "builtin#implies"));
                    out.push(DocNode::Txt(" ".to_string()));
                    out.extend(s_nodes);
                    out.push(DocNode::Txt(". ".to_string()));
                }
                Asm::LetNoun(vars, np) => {
                    let plural = vars.len() > 1;
                    let np_nodes = self.lower_noun_phrase(np, plural, !plural);
                    out.push(kw("Let", "builtin#let"));
                    out.push(DocNode::Txt(" ".to_string()));
                    let mut m = Vec::new();
                    for (i, v) in vars.iter().enumerate() {
                        if i > 0 {
                            m.push(sym(",", None));
                        }
                        let mut desc = vec![
                            DocNode::Math(vec![plain_var_node(v, None)]),
                            DocNode::Txt(" is ".to_string()),
                        ];
                        desc.extend(np_nodes.clone());
                        m.push(self.bind_var_node(v, "Hypothesis variable", desc));
                    }
                    out.push(DocNode::Math(m));
                    out.push(DocNode::Txt(" ".to_string()));
                    out.push(kw("be", "builtin#pred"));
                    out.push(DocNode::Txt(" ".to_string()));
                    out.extend(np_nodes);
                    out.push(DocNode::Txt(". ".to_string()));
                }
                Asm::LetIn(vars, dom) => {
                    let dom_nodes = self.lower_expr(dom);
                    out.push(kw("Let", "builtin#let"));
                    out.push(DocNode::Txt(" ".to_string()));
                    let mut m = Vec::new();
                    for (i, v) in vars.iter().enumerate() {
                        if i > 0 {
                            m.push(sym(",", None));
                        }
                        let mut d = vec![plain_var_node(v, None), sym("∈", Some("builtin#elem"))];
                        d.extend(dom_nodes.clone());
                        m.push(self.bind_var_node(
                            v,
                            "Hypothesis variable",
                            vec![DocNode::Math(d)],
                        ));
                    }
                    m.push(sym("∈", Some("builtin#elem")));
                    m.extend(dom_nodes);
                    out.push(DocNode::Math(m));
                    out.push(DocNode::Txt(". ".to_string()));
                }
                Asm::LetThe(var, fun) => {
                    let fun_nodes = self.lower_fun_term(fun);
                    let mut desc = vec![
                        DocNode::Math(vec![plain_var_node(var, None)]),
                        DocNode::Txt(" is ".to_string()),
                    ];
                    desc.extend(fun_nodes.clone());
                    let v = self.bind_var_math(var, "Local abbreviation", desc);
                    out.push(kw("Let", "builtin#let"));
                    out.push(DocNode::Txt(" ".to_string()));
                    out.push(v);
                    out.push(DocNode::Txt(" ".to_string()));
                    out.push(kw("be", "builtin#pred"));
                    out.push(DocNode::Txt(" ".to_string()));
                    out.extend(fun_nodes);
                    out.push(DocNode::Txt(". ".to_string()));
                }
                Asm::LetEq(var, expr) => {
                    let e_nodes = self.lower_expr(expr);
                    let mut d = vec![plain_var_node(var, None), sym("=", Some("builtin#eq"))];
                    d.extend(e_nodes.clone());
                    let v = self.bind_var_node(var, "Local definition", vec![DocNode::Math(d)]);
                    let mut m = vec![v, sym("=", Some("builtin#eq"))];
                    m.extend(e_nodes);
                    out.push(kw("Let", "builtin#let"));
                    out.push(DocNode::Txt(" ".to_string()));
                    out.push(DocNode::Math(m));
                    out.push(DocNode::Txt(". ".to_string()));
                }
                Asm::LetStruct(vars, snp) => {
                    let plural = vars.len() > 1;
                    let snp_nodes = self.lower_struct_np(snp, plural, !plural);
                    out.push(kw("Let", "builtin#let"));
                    out.push(DocNode::Txt(" ".to_string()));
                    let mut m = Vec::new();
                    for (i, v) in vars.iter().enumerate() {
                        if i > 0 {
                            m.push(sym(",", None));
                        }
                        let mut desc = vec![
                            DocNode::Math(vec![plain_var_node(v, None)]),
                            DocNode::Txt(" is ".to_string()),
                        ];
                        desc.extend(snp_nodes.clone());
                        m.push(self.bind_var_node(v, "Structure variable", desc));
                    }
                    out.push(DocNode::Math(m));
                    out.push(DocNode::Txt(" ".to_string()));
                    out.push(kw("be", "builtin#pred"));
                    out.push(DocNode::Txt(" ".to_string()));
                    out.extend(snp_nodes);
                    out.push(DocNode::Txt(". ".to_string()));
                }
                Asm::LetRelation(vars, rel, rhs) => {
                    let rel_node = self.lower_relation(rel, Sign::Positive);
                    let rhs_nodes = self.lower_expr(rhs);
                    out.push(kw("Let", "builtin#let"));
                    out.push(DocNode::Txt(" ".to_string()));
                    let mut m = Vec::new();
                    for (i, v) in vars.iter().enumerate() {
                        if i > 0 {
                            m.push(sym(",", None));
                        }
                        let mut d = vec![plain_var_node(v, None), rel_node.clone()];
                        d.extend(rhs_nodes.clone());
                        m.push(self.bind_var_node(
                            v,
                            "Hypothesis variable",
                            vec![DocNode::Math(d)],
                        ));
                    }
                    m.push(rel_node);
                    m.extend(rhs_nodes);
                    out.push(DocNode::Math(m));
                    out.push(DocNode::Txt(". ".to_string()));
                }
            }
        }
        match keywords {
            Some((lets, supposes)) => {
                let before = out.len();
                out = merge_assumption_segments(
                    out,
                    &segment_starts,
                    asms,
                    lets,
                    supposes,
                    follow_line,
                );
                if out.len() == before {
                    if let Some((tex, _line)) = source {
                        let lines = assumption_keyword_lines(tex);
                        if lines.len() == segment_starts.len() {
                            out = sentence_breaks(out, &segment_starts, &lines);
                        }
                    }
                }
            }
            None => {
                if let (Some(next), Some(last)) = (follow_line, asms.last().and_then(asm_line)) {
                    if next > last {
                        mark_break(&mut out);
                    }
                }
            }
        }
        out
    }
}

fn restore_list_assumptions(lists: &[lists::List], asms: &[Asm]) -> Option<Vec<Asm>> {
    if lists.is_empty() {
        return None;
    }
    let mut out: Option<Vec<Asm>> = None;
    let mut i = 0;
    while i < asms.len() {
        let stmts = asms[i..].iter().map_while(|a| match a {
            Asm::Suppose(stmt) => Some(stmt),
            _ => None,
        });
        if let Some((stmt, n)) = lists::rejoin(lists, stmts) {
            out.get_or_insert_with(|| asms[..i].to_vec())
                .push(Asm::Suppose(stmt));
            i += n;
        } else {
            if let Some(v) = &mut out {
                v.push(asms[i].clone());
            }
            i += 1;
        }
    }
    out
}

/// Line numbers (1-based in `tex`) of the keywords that start a sentence.
fn assumption_keyword_lines(tex: &str) -> Vec<usize> {
    let mut lines = Vec::new();
    for (index, line) in tex.lines().enumerate() {
        let line = line.trim_start();
        let is_keyword = ["Suppose", "Assume", "Let"].iter().any(|word| {
            line.strip_prefix(word).is_some_and(|rest| {
                rest.is_empty()
                    || rest.starts_with(' ')
                    || rest.starts_with('$')
                    || rest.starts_with('\\')
            })
        });
        if is_keyword {
            lines.push(index + 1);
        }
    }
    lines
}

/// Start a new line after a sentence whose successor starts on a later source line.
fn sentence_breaks(out: Vec<DocNode>, starts: &[usize], lines: &[usize]) -> Vec<DocNode> {
    let mut out = out;
    for index in 0..starts.len().saturating_sub(1) {
        if lines.get(index + 1).copied().unwrap_or(0) > lines.get(index).copied().unwrap_or(0) {
            let end = starts[index + 1];
            if end > 0 {
                if let DocNode::Txt(text) = &mut out[end - 1] {
                    if text == ". " {
                        *text = ".\n".to_string();
                    }
                }
            }
        }
    }
    out
}

/// Number of `words` keywords that start a line of `tex`.
fn count_assumption_keyword(tex: &str, words: &[&str]) -> usize {
    tex.lines()
        .filter(|line| {
            let line = line.trim_start();
            words.iter().any(|word| {
                line.strip_prefix(word).is_some_and(|rest| {
                    rest.is_empty()
                        || rest.starts_with(' ')
                        || rest.starts_with('$')
                        || rest.starts_with('\\')
                })
            })
        })
        .count()
}

/// Turn the trailing sentence space of `out` into a line break.
fn mark_break(out: &mut [DocNode]) {
    if let Some(DocNode::Txt(text)) = out.last_mut() {
        if text == ". " {
            *text = ".\n".to_string();
        }
    }
}

fn asm_is_let(asm: &Asm) -> bool {
    !matches!(asm, Asm::Suppose(_))
}

// A residual clause can be inside a noun, verb argument or description.
// Follow prose phrases only: a math run already delimits its own scope.
fn contains_such_that(nodes: &[DocNode]) -> bool {
    nodes.iter().any(|node| match node {
        DocNode::Kw {
            target: Some("builtin#such_that"),
            ..
        } => true,
        DocNode::Phrase { children, .. } => contains_such_that(children),
        _ => false,
    })
}

// Group operands identically in a statement and in rejoined assumptions.
fn group_operand(stmt: &Stmt, mut nodes: Vec<DocNode>) -> Vec<DocNode> {
    if matches!(
        stmt,
        Stmt::Connected { .. }
            | Stmt::QuantPhrase { .. }
            | Stmt::SymbolicQuantified { .. }
            | Stmt::Exists(..)
            | Stmt::Neg(..)
    ) || contains_such_that(&nodes)
    {
        nodes.insert(0, DocNode::Txt("(".into()));
        nodes.push(DocNode::Txt(")".into()));
    }
    nodes
}

/// Join per-assumption segments into one sentence when the source spells the
/// keyword once: drop the repeated keyword and replace the sentence break with
/// `and`. Segments are `[kw, " ", body.., ". "]`.
fn merge_assumption_segments(
    out: Vec<DocNode>,
    starts: &[usize],
    asms: &[Asm],
    lets: usize,
    supposes: usize,
    follow_line: Option<usize>,
) -> Vec<DocNode> {
    let total = out.len();
    let mut merged: Vec<DocNode> = Vec::new();
    let mut index = 0;
    while index < starts.len() {
        let is_let = asm_is_let(&asms[index]);
        let available = if is_let { lets } else { supposes };
        let mut end_index = index + 1;
        while end_index < starts.len() && asm_is_let(&asms[end_index]) == is_let {
            end_index += 1;
        }
        if end_index - index > 1 && available == 1 {
            for (offset, &segment_start) in starts[index..end_index].iter().enumerate() {
                let segment_end = starts.get(index + offset + 1).copied().unwrap_or(total);
                let segment = &out[segment_start..segment_end];
                if segment.len() > 3 {
                    if offset == 0 {
                        merged.extend_from_slice(&segment[..2]);
                    } else {
                        let previous = asm_line(&asms[index + offset - 1]);
                        let current = asm_line(&asms[index + offset]);
                        let broken = matches!(
                            (previous, current),
                            (Some(before), Some(after)) if after > before
                        );
                        merged.push(DocNode::Txt(
                            if broken { " and\n" } else { " and " }.to_string(),
                        ));
                    }
                    let body = &segment[2..segment.len() - 1];
                    match &asms[index + offset] {
                        Asm::Suppose(stmt) => merged.extend(group_operand(stmt, body.to_vec())),
                        _ => merged.extend_from_slice(body),
                    }
                } else {
                    merged.extend_from_slice(segment);
                }
            }
            merged.push(DocNode::Txt(". ".to_string()));
        } else {
            let start = starts[index];
            let end = starts.get(end_index).copied().unwrap_or(total);
            merged.extend_from_slice(&out[start..end]);
        }
        let this_line = asm_line(&asms[index]);
        let next_line = asms.get(end_index).and_then(asm_line).or(follow_line);
        if matches!((this_line, next_line), (Some(before), Some(after)) if after > before) {
            mark_break(&mut merged);
        }
        index = end_index;
    }
    merged
}
fn var_line(var: &VarSymbol) -> Option<usize> {
    match var {
        VarSymbol::Named { location, .. } | VarSymbol::Fresh { location, .. } => {
            Some(location.line)
        }
    }
}

fn expr_line(expr: &Expr) -> Option<usize> {
    match expr {
        Expr::Var(var) => var_line(var),
        Expr::NaturalNumeral(location, _)
        | Expr::OpaqueInteger(location, _)
        | Expr::TypedConstant(location, _, _)
        | Expr::HigherApply(location, ..)
        | Expr::Lambda(location, ..)
        | Expr::Select(location, ..)
        | Expr::Op(location, ..)
        | Expr::StructOp(location, ..)
        | Expr::FiniteSet(location, ..)
        | Expr::Sep(location, ..)
        | Expr::Replace(location, ..)
        | Expr::ReplacePred(location, ..)
        | Expr::StructAggregate(location, ..)
        | Expr::StructReduct(location, ..)
        | Expr::StructReconstruction(location, ..) => Some(location.line),
    }
}

fn chain_line(chain: &Chain) -> Option<usize> {
    match chain {
        Chain::Base { lhs, .. } | Chain::Cons { lhs, .. } => lhs.first().and_then(expr_line),
    }
}

fn formula_line(formula: &Formula) -> Option<usize> {
    match formula {
        Formula::Chain(chain) => chain_line(chain),
        Formula::Expression(expr) => expr_line(expr),
        Formula::SetMap(location, ..)
        | Formula::Predicate(location, ..)
        | Formula::Connected(location, ..)
        | Formula::Neg(location, ..)
        | Formula::Quantified(location, ..)
        | Formula::TypedQuantified(location, ..)
        | Formula::Constant(location, _) => Some(location.line),
    }
}

fn term_line(term: &Term) -> Option<usize> {
    match term {
        Term::Expr(expr) => expr_line(expr),
        Term::Fun(fun) => Some(fun.location.line),
        Term::Iota(location, _, _) => Some(location.line),
        Term::Quantified(_, location, _) => Some(location.line),
    }
}

fn verb_phrase_line(verb: &VerbPhrase) -> Option<usize> {
    match verb {
        VerbPhrase::Verb(inner) | VerbPhrase::VerbNot(inner) => Some(inner.location.line),
        VerbPhrase::Adj(adjectives) | VerbPhrase::AdjNot(adjectives) => {
            adjectives.first().map(|adjective| adjective.location.line)
        }
    }
}

fn noun_phrase_line(phrase: &NounPhrase) -> Option<usize> {
    phrase
        .left_adjs
        .first()
        .map(|adjective| adjective.location.line)
        .or(Some(phrase.noun.location.line))
}

pub(super) fn stmt_line(stmt: &Stmt) -> Option<usize> {
    match stmt {
        Stmt::Formula(formula) => formula_line(formula),
        Stmt::VerbPhrase { args, verb } => args
            .first()
            .and_then(term_line)
            .or_else(|| verb_phrase_line(verb)),
        Stmt::Noun { args, noun, .. } => args
            .first()
            .and_then(term_line)
            .or_else(|| noun_phrase_line(noun)),
        Stmt::Struct(term, _) | Stmt::ExactStruct(term, _) => term_line(term),
        Stmt::Neg(_, inner) => stmt_line(inner),
        Stmt::Exists(location, _) => Some(location.line),
        Stmt::Connected { left, .. } => stmt_line(left),
        Stmt::QuantPhrase { location, .. } | Stmt::SymbolicQuantified { location, .. } => {
            Some(location.line)
        }
    }
}

/// Source line of the declaration keyword that introduces this assumption.
fn asm_line(asm: &Asm) -> Option<usize> {
    match asm {
        Asm::Suppose(stmt) => stmt_line(stmt),
        Asm::LetNoun(vars, phrase) => vars
            .first()
            .and_then(var_line)
            .or_else(|| noun_phrase_line(phrase)),
        Asm::LetIn(vars, domain) => vars
            .first()
            .and_then(var_line)
            .or_else(|| expr_line(domain)),
        Asm::LetThe(var, _) => var_line(var),
        Asm::LetEq(var, expr) => var_line(var).or_else(|| expr_line(expr)),
        Asm::LetStruct(vars, _) => vars.first().and_then(var_line),
        Asm::LetRelation(vars, _, rhs) => {
            vars.first().and_then(var_line).or_else(|| expr_line(rhs))
        }
    }
}
