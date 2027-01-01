//! Renders Felix Doc IR v2 and legacy v1 `DocNode` and `ProofStep` JSON trees into clean
//! semantic HTML5 + native MathML Core where every formal word, symbol,
//! primitive, connective, quantifier, proof rule, and bound/free variable is
//! interactively hoverable.

use std::collections::HashMap;

use crate::json::JsonValue;
use crate::lexicon::{node_tag, RenderLexicon};

pub fn escape_html(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&#39;"),
            _ => out.push(ch),
        }
    }
    out
}

pub fn escape_attr(s: &str) -> String {
    escape_html(s)
}

#[derive(Clone, Copy)]
struct RenderOpts<'a> {
    lexicon: &'a RenderLexicon,
    decl_id: Option<&'a str>,
    in_math: bool,
    block_lists: bool,
    derived_cites: Option<&'a HashMap<String, String>>,
}

pub fn render_nodes(
    nodes: &[JsonValue],
    lexicon: &RenderLexicon,
    decl_id: Option<&str>,
    in_math: bool,
    derived_cites: Option<&HashMap<String, String>>,
) -> String {
    let mut out = String::new();
    let opts = RenderOpts {
        lexicon,
        decl_id,
        in_math,
        block_lists: true,
        derived_cites,
    };
    render_slice(nodes, opts, &mut out);
    if out.contains("data-self-head=") {
        append_implicit_parameters(nodes, opts, &mut out);
    }
    out
}

/// Retain the actual checked hypotheses, witnesses and conclusion. Only join
/// adjacent atomic math assumptions, never a phrase, implication or binder.
pub fn render_assertion(
    nodes: &[JsonValue],
    lexicon: &RenderLexicon,
    id: &str,
    derived_cites: &HashMap<String, String>,
) -> String {
    let opts = RenderOpts {
        lexicon,
        decl_id: Some(id),
        in_math: false,
        block_lists: true,
        derived_cites: Some(derived_cites),
    };
    let mut out = String::new();
    let keyword = |n: &JsonValue, v: &str| {
        node_tag(n) == "kw" && n.get_str("v") == Some(v)
            && n.get_str("ref") == Some("builtin#implies")
    };
    let Some(then) = nodes.iter().position(|n| keyword(n, "Then")) else {
        return render_nodes(nodes, lexicon, Some(id), false, Some(derived_cites));
    };
    let mut start = 0;
    let atomic = |i: usize| {
        i + 3 < then && keyword(&nodes[i], "Suppose")
            && nodes[i + 1].get_str("v") == Some(" ")
            && node_tag(&nodes[i + 2]) == "math"
            && node_tag(&nodes[i + 3]) == "txt"
            && nodes[i + 3].get_str("v").is_some_and(|s| s.trim() == ".")
    };
    let mut i = 0;
    while i < then {
        if atomic(i) && atomic(i + 4) && (i == 0
            || nodes[i - 1].get_str("v").is_some_and(|s| s.trim() == "."))
        {
            let mut end = i + 4;
            while atomic(end) { end += 4; }
            render_slice(&nodes[start..i + 3], opts, &mut out);
            for j in (i + 4..end).step_by(4) {
                if j + 4 < end { out.push_str(", "); }
                else { out.push_str(" and "); }
                render_node(&nodes[j + 2], opts, &mut out);
            }
            start = end - 1;
            i = end;
        } else {
            i += 1;
        }
    }
    render_slice(&nodes[start..then], opts, &mut out);
    let separate = then > 0 && (then >= 24 || nodes.len() >= 52);
    if separate { out.push_str(r#"<div class="flx-conclusion">"#); }
    render_slice(&nodes[then..], opts, &mut out);
    if separate { out.push_str("</div>"); }
    out
}

// A head uses the same notation as a later occurrence. Its ambient parameters
// remain visible, individually linked, and outside the defining equation.
fn append_implicit_parameters(nodes: &[JsonValue], opts: RenderOpts<'_>, out: &mut String) {
    let mut args = Vec::new();
    let mut pending: Vec<_> = nodes.iter().rev().collect();
    while let Some(node) = pending.pop() {
        if node_tag(node) == "math_hint" && node.get_bool("head") == Some(true) {
            let raw = node.get_array("a").unwrap_or(&[]);
            let cat = node.get_str("cat").unwrap_or("operator");
            let marker = node.get_str("m").unwrap_or("");
            if let Some(tpl) = opts.lexicon.lookup_for(cat, marker, raw.len(), node.get_str("ref")) {
                if !tpl.uses_all_slots(raw.len()) {
                    for (idx, arg) in raw.iter().enumerate() {
                        if !tpl.uses_slot(idx) && !args.contains(&arg) {
                            args.push(arg);
                        }
                    }
                }
            }
        }
        if let Some(children) = node.get_array("c") {
            pending.extend(children.iter().rev());
        }
    }
    if args.is_empty() {
        return;
    }
    let label = if args.len() == 1 { "Implicit parameter" } else { "Implicit parameters" };
    if opts.in_math {
        out.push_str(&format!("<mspace width=\"1em\"/><mtext>{label} </mtext>"));
    } else {
        out.push_str(&format!("<span class=\"flx-implicit-parameters\">{label} <math>"));
    }
    for (i, arg) in args.iter().enumerate() {
        if i != 0 {
            out.push_str("<mo>,</mo>");
        }
        render_slice(arg.as_array().unwrap_or(&[]), RenderOpts { in_math: true, ..opts }, out);
    }
    if !opts.in_math {
        out.push_str("</math></span>");
    }
}

fn is_struct_agg(node: &JsonValue) -> bool {
    node.get_str("t") == Some("fence") && node.get_str("ref") == Some("builtin#struct_agg")
}

fn is_struct_type_ref(node: &JsonValue) -> bool {
    node.get_str("t") == Some("ref") && node.get_str("kind") == Some("struct")
}

// Break only between complete clauses. The connective itself still comes
// from the checked IR and stays in the same MathML run as its right operand.
fn is_logic_link(node: &JsonValue) -> bool {
    node_tag(node) == "sym"
        && matches!(
            node.get_str("ref"),
            Some("builtin#and" | "builtin#or" | "builtin#implies" | "builtin#iff")
        )
}

fn contains_top_break(nodes: &[JsonValue]) -> bool {
    for n in nodes {
        match n.get_str("t").unwrap_or("") {
            "sym" if is_logic_link(n) => return true,
            "setcomp" => return true,
            "fence" if is_struct_agg(n) => return true,
            "grp" | "math" => {
                if let Some(c) = n.get_array("c") {
                    if contains_top_break(c) {
                        return true;
                    }
                }
            }
            _ => {}
        }
    }
    false
}

/// Resolves Felix compiler-generated proof citation names (e.g.
/// `pseudometric_spaceaggregateprojection_carrier`, `groupaggregateexact`,
/// `equipprojection_atlas`, `ringshape`, `propform_propbot_intro`) back to
/// their originating declaration ID and a clean human-readable suffix label.
fn resolve_derived_cite<'a>(
    label: &'a str,
    derived_cites: &'a HashMap<String, String>,
) -> Option<(&'a str, &'a str, String)> {
    const EXACT_SUFFIXES: [(&str, &str); 4] = [
        ("aggregateexact", "·exact"),
        ("reductexact", "·reduct-exact"),
        ("reductidentity", "·reduct-id"),
        ("shape", "·shape"),
    ];
    for (suf, disp) in EXACT_SUFFIXES {
        if let Some(base) = label.strip_suffix(suf) {
            if let Some(target) = derived_cites.get(base) {
                return Some((target.as_str(), base, disp.to_string()));
            }
        }
    }

    const FIELD_SEPS: [(&str, &str); 3] = [
        ("aggregateprojection_", "proj"),
        ("reductprojection_", "reduct"),
        ("projection_", "proj"),
    ];
    for (sep, short) in FIELD_SEPS {
        if let Some(idx) = label.rfind(sep) {
            let base = &label[..idx];
            let field = &label[idx + sep.len()..];
            if !field.is_empty() {
                if let Some(target) = derived_cites.get(base) {
                    return Some((target.as_str(), base, format!("·{short}({field})")));
                }
            }
        }
    }

    if let Some(stem) = label.strip_suffix("_intro") {
        let mut search_end = stem.len();
        while let Some(pos) = stem[..search_end].rfind('_') {
            let base = &stem[..pos];
            if let Some(target) = derived_cites.get(base) {
                return Some((target.as_str(), base, String::new()));
            }
            search_end = pos;
        }
    }

    None
}

// The IR uses singular quantifiers even for grouped binders. Only inspect
// the start of the next formula, never commas in a domain or a function call.
fn prose_keyword<'a>(node: &'a JsonValue, rest: &[JsonValue], initial: bool) -> &'a str {
    let word = match (initial, node.get_str("ref"), node.get_str("v").unwrap_or("")) {
        (true, Some("builtin#exists"), "there exists") => "There exists",
        (true, Some("builtin#forall"), "for every") => "For every",
        (_, _, word) => word,
    };
    // An initial "u" in these mathematical terms is pronounced /juː/.
    if word == "an" && node.get_str("ref") == Some("builtin#pred") {
        let next = rest.iter().find(|n| node_tag(n) != "txt" || !n.get_str("v").unwrap_or("").trim().is_empty());
        // A noun with a complement can wrap the linked head in a phrase.
        let next = next.and_then(|n| {
            if node_tag(n) == "phrase" {
                n.get_array("c")?.first()
            } else {
                Some(n)
            }
        });
        let first = next.and_then(|n| n.get_array("c"))
            .and_then(|ns| ns.first())
            .and_then(|n| n.get_str("v"))
            .and_then(|s| s.split_whitespace().next());
        if matches!(first, Some("unit" | "unital" | "unitary" | "uniform" | "uniformly" | "unique" | "universal" | "union")) {
            return "a";
        }
    }
    let plural = match (node.get_str("ref"), word) {
        (Some("builtin#exists"), "there exists") => "there exist",
        (Some("builtin#exists"), "There exists") => "There exist",
        (Some("builtin#forall"), "for every") => "for all",
        (Some("builtin#forall"), "For every") => "For all",
        _ => return word,
    };
    let binder = rest
        .iter()
        .find(|n| n.get_str("t") != Some("txt") || !n.get_str("v").unwrap_or("").trim().is_empty())
        .filter(|n| n.get_str("t") == Some("math"))
        .and_then(|n| n.get_array("c"));
    match binder {
        Some([first, comma, second, ..])
            if first.get_str("t") == Some("var")
                && comma.get_str("t") == Some("sym")
                && comma.get_str("v") == Some(",")
                && second.get_str("t") == Some("var") =>
        {
            plural
        }
        _ => word,
    }
}

fn render_keyword(word: &str, target: Option<&str>, in_math: bool, out: &mut String) {
    let tag = if in_math { "mtext" } else { "span" };
    out.push('<');
    out.push_str(tag);
    if let Some(t) = target {
        out.push_str(" class=\"flx-ref flx-kw\" data-ref=\"");
        out.push_str(&escape_attr(t));
        out.push_str("\" data-ref-kind=\"kw\" tabindex=\"0\">");
    } else {
        out.push_str(" class=\"flx-kw\">");
    }
    out.push_str(&escape_html(word));
    out.push_str("</");
    out.push_str(tag);
    out.push('>');
}

// The exporter writes a binary tree as prose, e.g. (((A and B) and C) and D).
// Parentheses are removable only at a join of the same associative connective.
// In particular, leave the scope of quantifiers and negations intact.
fn associative_fences(nodes: &[JsonValue]) -> Vec<bool> {
    if !nodes.iter().any(|n| n.get_str("v") == Some("(")) {
        return Vec::new();
    }
    let mut hide = vec![false; nodes.len()];
    let mut stack: Vec<(usize, Option<&str>, bool)> = Vec::new();
    let blank = |n: &&JsonValue| n.get_str("t") == Some("txt")
        && n.get_str("v").is_some_and(|v| v.trim().is_empty());
    for (i, n) in nodes.iter().enumerate() {
        match (n.get_str("t"), n.get_str("v")) {
            (Some("txt"), Some("(")) => stack.push((i, None, false)),
            (Some("txt"), Some(")")) => {
                let Some((open, connective, blocked)) = stack.pop() else { return Vec::new() };
                let Some(op) = connective else { continue };
                if blocked { continue; }
                let left = nodes[..open].iter().rev().find(|p| !blank(p));
                let right = nodes[i + 1..].iter().find(|p| !blank(p));
                let same = |node: &JsonValue| node.get_str("t") == Some("kw")
                    && node.get_str("ref") == Some(op);
                let starts_clause = left.is_none_or(|p| {
                    p.get_str("v") == Some("(") || p.get_str("ref") == Some("builtin#such_that")
                });
                let ends_clause = right.is_none_or(|p| matches!(p.get_str("v"), Some(")" | "." | ". " | ".\n")));
                if (right.is_some_and(same) && (starts_clause || left.is_some_and(same)))
                    || (left.is_some_and(same) && ends_clause)
                {
                    hide[open] = true;
                    hide[i] = true;
                }
            }
            (Some("kw"), _) => {
                if let Some((_, op, blocked)) = stack.last_mut() {
                    match n.get_str("ref") {
                        Some(r @ ("builtin#and" | "builtin#or")) => {
                            *blocked |= op.is_some_and(|other| other != r);
                            *op = Some(r);
                        }
                        Some("builtin#pred") => {}
                        _ => *blocked = true,
                    }
                }
            }
            _ => {}
        }
    }
    if stack.is_empty() { hide } else { Vec::new() }
}

// Check the complete inline fallback before replacing separators with
// list markers. In particular, a constructor list is not a conjunction.
struct BlockList<'a> {
    tag: &'static str,
    children: &'a [JsonValue],
    declaration: bool,
}

fn block_list(node: &JsonValue) -> Option<BlockList<'_>> {
    let tag = match node.get_str("list")? {
        "enumerate" => "ol",
        "itemize" => "ul",
        _ => return None,
    };
    let c = node.get_array("c")?;
    if node_tag(node) != "grp" || c.is_empty() {
        return None;
    }
    let group = |n: &JsonValue| node_tag(n) == "grp" && n.get("list").is_none()
        && n.get_array("c").is_some_and(|v| !v.is_empty());
    if let Some(kind) = node.get("list_kind") {
        if kind.as_str() != Some("declaration") || tag != "ol" || c.len() % 2 != 1 {
            return None;
        }
        let separator = c.get(1).and_then(|n| n.get_str("v"));
        for (i, n) in c.iter().enumerate() {
            if i % 2 == 0 {
                if !group(n) { return None; }
            } else if node_tag(n) != "txt" || !matches!(separator, Some("; " | " | "))
                || n.get_str("v") != separator {
                return None;
            }
        }
        return Some(BlockList { tag, children: c, declaration: true });
    }
    if c.len() < 5 || c.len() % 4 != 1 { return None; }
    for (i, n) in c.iter().enumerate() {
        let valid = match i % 4 {
            0 => group(n),
            2 => node_tag(n) == "kw" && n.get_str("ref") == Some("builtin#and")
                && n.get_str("v") == Some("and"),
            _ => node_tag(n) == "txt" && n.get_str("v") == Some(" "),
        };
        if !valid { return None; }
    }
    Some(BlockList { tag, children: c, declaration: false })
}

// An implication or quantifier can put one more pair around a complete
// conjunction for inline readers. The block itself delimits that operand.
// Never hide a fence around a larger expression or an invalid list.
fn leading_list(nodes: &[JsonValue]) -> Option<(BlockList<'_>, usize)> {
    let first = nodes.first()?;
    if node_tag(first) == "txt" && first.get_str("v") == Some("(") {
        let close = nodes.get(2)?;
        if node_tag(close) != "txt" || close.get_str("v") != Some(")") {
            return None;
        }
        let list = block_list(&nodes[1])?;
        return (!list.declaration).then_some((list, 3));
    }
    block_list(first).map(|list| (list, 1))
}

// A list item already delimits its own scope. Remove just the single outer
// pair inserted for inline fallback, keeping fences within the operand.
fn list_operand(nodes: &[JsonValue]) -> &[JsonValue] {
    let mut depth = 0usize;
    for (i, n) in nodes.iter().enumerate() {
        match (node_tag(n), n.get_str("v")) {
            ("txt", Some("(")) => depth += 1,
            ("txt", Some(")")) if depth > 0 => depth -= 1,
            _ => {}
        }
        if depth == 0 {
            return if i > 0 && i + 1 == nodes.len() { &nodes[1..i] } else { nodes };
        }
    }
    nodes
}

fn render_list(
    list: BlockList<'_>, opts: RenderOpts<'_>, out: &mut String, period: bool,
) {
    let BlockList { tag, children, declaration } = list;
    let (stride, label) = if declaration { (2, "Declaration items") } else { (4, "All of the following") };
    out.push_str(&format!(r#"<{tag} class="flx-conjuncts" aria-label="{label}">"#));
    for (i, item) in children.iter().enumerate().step_by(stride) {
        out.push_str("<li>");
        let body = item.get_array("c").unwrap_or(&[]);
        let body = if declaration { body } else { list_operand(body) };
        render_prose_slice(body, opts, out, period && i + 1 == children.len());
        out.push_str("</li>");
    }
    out.push_str(&format!("</{tag}>"));
}

fn render_prose_slice(nodes: &[JsonValue], opts: RenderOpts<'_>, out: &mut String, mut period: bool) {
    let hide = associative_fences(nodes);
    let mut resume = 0;
    for (i, node) in nodes.iter().enumerate() {
        if i < resume || hide.get(i) == Some(&true) {
            continue;
        }
        if opts.block_lists {
            if let Some((list, width)) = leading_list(&nodes[i..]) {
                resume = i + width;
                // Place the full stop on the final item, even when that item
                // is itself a list. A bare stop below a list is hard to read.
                let stop = nodes.get(resume).filter(|n| node_tag(n) == "txt")
                    .and_then(|n| n.get_str("v")).is_some_and(|s| matches!(s, "." | ". " | ".\n"));
                let terminal = resume == nodes.len() && period;
                render_list(list, opts, out, stop || terminal);
                if stop { resume += 1; }
                if terminal { period = false; }
                continue;
            }
        }
        // Structure fields already have a name to the left of the colon.
        // Drop only the anonymous binder in the IR type signature.
        if i >= 2
            && node_tag(node) == "math"
            && node_tag(&nodes[i - 1]) == "txt"
            && nodes[i - 1].get_str("v").is_some_and(|s| s.trim() == ":")
            && nodes[i - 2].get_array("c").is_some_and(|c| {
                matches!(c, [field] if field.get_str("cat") == Some("structop"))
            })
        {
            let ty = node.get_array("c").unwrap_or(&[]);
            if ty.len() > 2
                && node_tag(&ty[0]) == "var"
                && ty[0].get_str("v") == Some("_")
                && ty[1].get_str("ref") == Some("builtin#type_ann")
            {
                out.push_str("<math>");
                render_slice(&ty[2..], RenderOpts { in_math: true, ..opts }, out);
                out.push_str("</math>");
                continue;
            }
        }
        if node.get_str("t") == Some("kw") {
            let word = prose_keyword(node, &nodes[i + 1..], i == 0 && out.is_empty());
            render_keyword(word, node.get_str("ref"), false, out);
        } else {
            render_node(node, opts, out);
        }
    }
    if period { out.push('.'); }
}

fn render_slice(nodes: &[JsonValue], opts: RenderOpts<'_>, out: &mut String) {
    if !opts.in_math {
        render_prose_slice(nodes, opts, out, false);
        return;
    }
    let mut i = 0usize;
    while i < nodes.len() {
        // Inside MathML, move trailing structure type label in front of ⟨...⟩.
        if is_struct_agg(&nodes[i])
            && nodes.get(i + 1).is_some_and(is_struct_type_ref)
        {
            out.push_str("<mrow>");
            render_node(&nodes[i + 1], opts, out);
            out.push_str("<mspace width=\"0.24em\"/>");
            render_node(&nodes[i], opts, out);
            out.push_str("</mrow>");
            i += 2;
            continue;
        }

        render_node(&nodes[i], opts, out);
        i += 1;
    }
}

fn tighten_mathml_parens(mml: &str) -> String {
    if !mml.contains("<mo>(") && !mml.contains("<mo>)") && !mml.contains("<mo>,") {
        return mml.to_string();
    }
    mml.replace("<mo>(</mo>", "<mo lspace=\"0\" rspace=\"0\" stretchy=\"false\">(</mo>")
        .replace("<mo>)</mo>", "<mo lspace=\"0\" rspace=\"0\" stretchy=\"false\">)</mo>")
        .replace("<mo>,</mo>", "<mo lspace=\"0\" rspace=\"0.18em\">,</mo>")
}

fn render_var(node: &JsonValue, decl_id: Option<&str>) -> String {
    let base = node.get_str("v").unwrap_or("?");
    let sub = node.get_str("sub");
    let primes = node.get_usize("p").unwrap_or(0);
    let vid = node.get_str("vid");
    let base_el = format!("<mi>{}</mi>", escape_html(base));
    let prime_str = "′".repeat(primes);
    let inner = match (sub, primes > 0) {
        (None, false) => base_el,
        (Some(s), false) => format!("<msub>{base_el}<mi>{}</mi></msub>", escape_html(s)),
        (None, true) => format!("<msup>{base_el}<mo>{prime_str}</mo></msup>"),
        (Some(s), true) => format!(
            "<msubsup>{base_el}<mi>{}</mi><mo>{prime_str}</mo></msubsup>",
            escape_html(s)
        ),
    };
    match (decl_id, vid) {
        (Some(did), Some(v)) => format!(
            "<mrow class=\"flx-ref flx-var\" data-var=\"{}::{}\" tabindex=\"0\">{}</mrow>",
            escape_attr(did),
            escape_attr(v),
            inner
        ),
        _ => inner,
    }
}

fn type_builtin_ref(ty: &str) -> &'static str {
    if ty.contains('→') {
        "builtin#arrow"
    } else if ty == "Prop" {
        "builtin#prop"
    } else {
        "builtin#set"
    }
}

fn fallback_hint_mathml(cat: &str, marker: &str, fallback: &str, args: &[String]) -> String {
    if cat == "relation" {
        let sym = if fallback.is_empty() { marker } else { fallback };
        if args.is_empty() {
            return format!("<mo>{}</mo>", escape_html(sym));
        }
        return format!(
            "<msub><mo>{}</mo><mrow>{}</mrow></msub>",
            escape_html(sym),
            args.join("<mo lspace=\"0\" rspace=\"0.18em\">,</mo>")
        );
    }
    let sym = if fallback.is_empty() { marker } else { fallback };
    // A short name or punctuation says nothing about operand order.
    // Only the declaration template can make this an infix expression.
    if args.is_empty() {
        if sym.chars().count() == 1 && !sym.chars().all(|c| c.is_ascii_alphabetic()) {
            return format!("<mi>{}</mi>", escape_html(sym));
        }
        return format!("<mi mathvariant=\"normal\">{}</mi>", escape_html(sym));
    }
    format!(
        "<mi mathvariant=\"normal\">{}</mi><mo lspace=\"0\" rspace=\"0\" stretchy=\"false\">(</mo>{}<mo lspace=\"0\" rspace=\"0\" stretchy=\"false\">)</mo>",
        escape_html(sym),
        args.join("<mo lspace=\"0\" rspace=\"0.18em\">,</mo>")
    )
}

fn is_builtin_ref(target: &str) -> bool {
    target.starts_with("builtin#")
}

/// Serialize the unabridged arguments from Doc IR, before applying any display
/// templates. This is a structural reading, never presented as original TeX.
fn argument_text(nodes: &[JsonValue], out: &mut String) {
    for node in nodes {
        if let Some(tex) = node.get_str("source_tex") {
            out.push_str(tex);
            continue;
        }
        let children = |name| node.get_array(name).unwrap_or(&[]);
        match node_tag(node) {
            "var" => {
                out.push_str(node.get_str("v").unwrap_or("?"));
                if let Some(sub) = node.get_str("sub") {
                    out.push_str(&format!("_{{{sub}}}"));
                }
                out.push_str(&"'".repeat(node.get_usize("p").unwrap_or(0).min(1024)));
            }
            "legacy_phrase" => argument_text(children("fb"), out),
            "phrase" => argument_text(children("c"), out),
            "math_hint" => {
                if node.get_bool("neg") == Some(true) {
                    out.push('¬');
                }
                if node.get_str("fallback") == Some("( )") && children("a").len() == 2 {
                    argument_text(children("a")[0].as_array().unwrap_or(&[]), out);
                    out.push('(');
                    argument_text(children("a")[1].as_array().unwrap_or(&[]), out);
                    out.push(')');
                    continue;
                }
                out.push_str(node.get_str("m").unwrap_or("?"));
                for arg in children("a") {
                    out.push('{');
                    argument_text(arg.as_array().unwrap_or(&[]), out);
                    out.push('}');
                }
            }
            "fence" | "grp" => {
                out.push_str(node.get_str("l").unwrap_or("("));
                argument_text(children("c"), out);
                out.push_str(node.get_str("r").unwrap_or(")"));
            }
            "setcomp" => {
                out.push('{');
                argument_text(children("lhs"), out);
                out.push_str(" | ");
                argument_text(children("rhs"), out);
                out.push('}');
            }
            "ref" | "math" | "mtext" => argument_text(children("c"), out),
            _ => out.push_str(node.get_str("v").or_else(|| node.get_str("label")).unwrap_or("?")),
        }
    }
}

fn call_attributes(node: &JsonValue, args: &[JsonValue]) -> String {
    let mut attrs = String::new();
    if let Some(tex) = node.get_str("source_tex") {
        attrs.push_str(&format!(" data-call-source=\"{}\"", escape_attr(tex)));
    }
    if !args.is_empty() {
        let mut actual = String::new();
        for (index, arg) in args.iter().enumerate() {
            if index > 0 {
                actual.push('\n');
            }
            actual.push_str(&format!("#{}  ", index + 1));
            argument_text(arg.as_array().unwrap_or(&[]), &mut actual);
        }
        attrs.push_str(&format!(" data-actual=\"{}\"", escape_attr(&actual)));
        if matches!(node.get_str("cat"), Some("operator" | "predicate")) {
            if let Some(cmd) = node.get_str("fallback").filter(|s| {
                !s.is_empty() && s.bytes().all(|ch| ch.is_ascii_alphanumeric())
            }) {
                attrs.push_str(&format!(" data-call-name=\"{cmd}\""));
            }
        }
    }
    attrs
}

fn render_hint_args(raw_args: &[JsonValue], opts: RenderOpts<'_>) -> Vec<String> {
    let arg_opts = RenderOpts {
        in_math: true,
        ..opts
    };
    raw_args
        .iter()
        .map(|a| {
            let mut buf = String::new();
            render_slice(a.as_array().unwrap_or(&[]), arg_opts, &mut buf);
            format!("<mrow>{buf}</mrow>")
        })
        .collect()
}

fn render_node(node: &JsonValue, opts: RenderOpts<'_>, out: &mut String) {
    let tag = node_tag(node);
    match tag {
        "txt" => {
            let v = node.get_str("v").unwrap_or("");
            if opts.in_math {
                if v == " " {
                    out.push_str("<mspace width=\"0.24em\"/>");
                } else {
                    let lead = v.starts_with(' ');
                    let trail = v.ends_with(' ');
                    let core = v.trim();
                    if lead {
                        out.push_str("<mspace width=\"0.24em\"/>");
                    }
                    if !core.is_empty() {
                        out.push_str("<mtext>");
                        out.push_str(&escape_html(core));
                        out.push_str("</mtext>");
                    }
                    if trail && !core.is_empty() {
                        out.push_str("<mspace width=\"0.24em\"/>");
                    }
                }
            } else {
                out.push_str(&escape_html(v).replace('\n', "<br>"));
            }
        }
        "kw" => render_keyword(
            node.get_str("v").unwrap_or(""),
            node.get_str("ref"),
            opts.in_math,
            out,
        ),
        "var" => {
            let v_html = render_var(node, opts.decl_id);
            if opts.in_math {
                out.push_str(&v_html);
            } else {
                out.push_str("<math>");
                out.push_str(&v_html);
                out.push_str("</math>");
            }
        }
        "num" => {
            let v = escape_html(node.get_str("v").unwrap_or("0"));
            let mn = format!(
                "<mn class=\"flx-ref flx-num\" data-ref=\"builtin#set\" data-ref-kind=\"num\" tabindex=\"0\">{v}</mn>"
            );
            if opts.in_math {
                out.push_str(&mn);
            } else {
                out.push_str("<math>");
                out.push_str(&mn);
                out.push_str("</math>");
            }
        }
        "sym" => {
            let raw = node.get_str("v").unwrap_or("");
            let v = escape_html(raw);
            let target = node.get_str("ref");
            let spacing = if raw == "," {
                " lspace=\"0\" rspace=\"0.18em\""
            } else if raw == "." {
                " lspace=\"0\" rspace=\"0.22em\""
            } else {
                ""
            };
            let mo = match target {
                Some(t) => format!(
                    "<mo class=\"flx-ref flx-sym\" data-ref=\"{}\" data-ref-kind=\"sym\"{spacing} tabindex=\"0\">{v}</mo>",
                    escape_attr(t)
                ),
                None => format!("<mo{spacing}>{v}</mo>"),
            };
            if opts.in_math {
                out.push_str(&mo);
            } else {
                out.push_str("<math>");
                out.push_str(&mo);
                out.push_str("</math>");
            }
        }
        "type" => {
            let raw = node.get_str("v").unwrap_or("");
            let v = escape_html(raw);
            let tref = type_builtin_ref(raw);
            if opts.in_math {
                out.push_str(&format!(
                    "<mi mathvariant=\"sans-serif\" class=\"flx-ref flx-type\" data-ref=\"{tref}\" data-ref-kind=\"type\" tabindex=\"0\">{v}</mi>"
                ));
            } else {
                out.push_str(&format!(
                    "<span class=\"flx-ref flx-type\" data-ref=\"{tref}\" data-ref-kind=\"type\" tabindex=\"0\">{v}</span>"
                ));
            }
        }
        "math" => {
            let children = node.get_array("c").unwrap_or(&[]);
            if opts.in_math {
                out.push_str("<mrow>");
                render_slice(children, opts, out);
                out.push_str("</mrow>");
            } else if contains_top_break(children) {
                // Only transparent groups can expose a break. Fences, scripts
                // and template arguments always stay in one MathML tree.
                let mut math_buf = String::new();
                render_top_math_slice(children, opts, &mut math_buf, out);
                flush_math_buf(&mut math_buf, out);
            } else {
                out.push_str("<math>");
                let child_opts = RenderOpts {
                    in_math: true,
                    ..opts
                };
                render_slice(children, child_opts, out);
                out.push_str("</math>");
            }
        }
        "grp" => {
            let children = node.get_array("c").unwrap_or(&[]);
            if opts.in_math {
                out.push_str("<mrow>");
                render_slice(children, opts, out);
                out.push_str("</mrow>");
            } else {
                render_slice(children, opts, out);
            }
        }
        "fence" => {
            let l = escape_html(node.get_str("l").unwrap_or("("));
            let r = escape_html(node.get_str("r").unwrap_or(")"));
            let target = node.get_str("ref");
            let children = node.get_array("c").unwrap_or(&[]);
            if opts.in_math {
                let (open_mo, close_mo) = match target {
                    Some(t) => {
                        let ta = escape_attr(t);
                        (
                            format!(
                                "<mo class=\"flx-ref flx-sym\" data-ref=\"{ta}\" data-ref-kind=\"sym\" lspace=\"0\" rspace=\"0.06em\" stretchy=\"false\" tabindex=\"0\">{l}</mo>"
                            ),
                            format!(
                                "<mo class=\"flx-ref flx-sym\" data-ref=\"{ta}\" data-ref-kind=\"sym\" lspace=\"0.06em\" rspace=\"0\" stretchy=\"false\" tabindex=\"0\">{r}</mo>"
                            ),
                        )
                    }
                    None => (
                        format!("<mo lspace=\"0\" rspace=\"0\" stretchy=\"false\">{l}</mo>"),
                        format!("<mo lspace=\"0\" rspace=\"0\" stretchy=\"false\">{r}</mo>"),
                    ),
                };
                out.push_str("<mrow>");
                out.push_str(&open_mo);
                render_slice(children, opts, out);
                out.push_str(&close_mo);
                out.push_str("</mrow>");
            } else {
                out.push_str(&l);
                render_slice(children, opts, out);
                out.push_str(&r);
            }
        }
        "setcomp" => {
            if !opts.in_math {
                render_setcomp_inline_html(node, opts, out);
            } else {
                // Nested inside another MathML operator/subscript: emit 100% flat valid MathML
                // (never nest `<math>` or HTML `<span>` inside `<mtext>`!) with non-stretching braces.
                let target = escape_attr(node.get_str("ref").unwrap_or("builtin#sep"));
                let lhs = node.get_array("lhs").unwrap_or(&[]);
                let rhs = node.get_array("rhs").unwrap_or(&[]);
                let math_opts = RenderOpts {
                    in_math: true,
                    ..opts
                };
                out.push_str("<mrow>");
                out.push_str(&format!(
                    "<mo class=\"flx-ref flx-sym\" data-ref=\"{target}\" data-ref-kind=\"sym\" stretchy=\"false\" rspace=\"0.12em\" tabindex=\"0\">{{</mo>"
                ));
                render_slice(lhs, math_opts, out);
                out.push_str(&format!(
                    "<mo class=\"flx-ref flx-sym\" data-ref=\"{target}\" data-ref-kind=\"sym\" stretchy=\"false\" lspace=\"0.28em\" rspace=\"0.28em\" tabindex=\"0\">∣</mo>"
                ));
                render_slice(rhs, math_opts, out);
                out.push_str(&format!(
                    "<mo class=\"flx-ref flx-sym\" data-ref=\"{target}\" data-ref-kind=\"sym\" stretchy=\"false\" lspace=\"0.12em\" tabindex=\"0\">}}</mo>"
                ));
                out.push_str("</mrow>");
            }
        }
        // Backwards compatibility with any earlier `mtext` nodes
        "mtext" => {
            let children = node.get_array("c").unwrap_or(&[]);
            if opts.in_math {
                out.push_str("<mrow>");
                out.push_str("<mspace width=\"0.2em\"/>");
                render_slice(children, opts, out);
                out.push_str("<mspace width=\"0.2em\"/>");
                out.push_str("</mrow>");
            } else {
                render_slice(children, opts, out);
            }
        }
        "phrase" | "legacy_phrase" => {
            // Each word span already carries its own target. Reusing the
            // surrounding context also keeps MathML free of nested <math>.
            let key = if tag == "phrase" { "c" } else { "fb" };
            if let Some(words) = node.get_array(key).filter(|c| !c.is_empty()) {
                render_slice(words, opts, out);
            } else if opts.in_math {
                out.push_str("<mtext>[missing English phrase]</mtext>");
            } else {
                out.push_str("[missing English phrase]");
            }
        }
        "math_hint" => {
            let cat = node.get_str("cat").unwrap_or("operator");
            let marker = node.get_str("m").unwrap_or("");
            let fallback = node.get_str("fallback").unwrap_or(marker);
            let target = node.get_str("ref");
            let neg = node.get_bool("neg").unwrap_or(false);
            let self_head = node.get_bool("head").unwrap_or(false);
            let raw_args = node.get_array("a").unwrap_or(&[]);
            let args = render_hint_args(raw_args, opts);
            let render = |category: &str| {
                let tpl = opts.lexicon.lookup_for(category, marker, args.len(), target)?;
                tpl.render(&args).map(|s| tighten_mathml_parens(&s)).or_else(|| {
                    eprintln!("Display limit for {category} {marker}. Showing all arguments.");
                    None
                })
            };
            let positive = || {
                render(cat).unwrap_or_else(|| fallback_hint_mathml(cat, marker, fallback, &args))
            };
            let body = if neg {
                render(&format!("{cat}_neg")).unwrap_or_else(|| {
                    format!("<mrow><mo>¬</mo><mrow>{}</mrow></mrow>", positive())
                })
            } else {
                positive()
            };
            let call = call_attributes(node, raw_args);
            let wrapped = match target {
                Some(t) => {
                    let cls = if self_head {
                        "flx-ref flx-self-head"
                    } else if is_builtin_ref(t) {
                        "flx-ref flx-sym"
                    } else {
                        "flx-ref flx-ref-math"
                    };
                    let head_attr = if self_head {
                        " data-self-head=\"true\""
                    } else {
                        ""
                    };
                    format!(
                        "<mrow class=\"{cls}\" data-ref=\"{}\" data-ref-kind=\"{}\"{head_attr}{call} tabindex=\"0\">{body}</mrow>",
                        escape_attr(t),
                        escape_attr(cat),
                    )
                }
                None if !call.is_empty() => format!("<mrow{call} tabindex=\"0\">{body}</mrow>"),
                None => format!("<mrow>{body}</mrow>"),
            };
            if opts.in_math {
                out.push_str(&wrapped);
            } else {
                out.push_str("<math>");
                out.push_str(&wrapped);
                out.push_str("</math>");
            }
        }
        "ref" => {
            let kind = node.get_str("kind").unwrap_or("ref");
            let target = node.get_str("ref");
            let self_head = node.get_bool("head").unwrap_or(false);
            let children = node.get_array("c").unwrap_or(&[]);
            let mut inner = String::new();
            render_slice(children, RenderOpts { block_lists: false, ..opts }, &mut inner);
            match (target, opts.in_math) {
                (Some(t), true) => {
                    let cls = if self_head {
                        "flx-ref flx-self-head"
                    } else if is_builtin_ref(t) {
                        "flx-ref flx-sym"
                    } else {
                        "flx-ref flx-ref-math"
                    };
                    let head_attr = if self_head { " data-self-head=\"true\"" } else { "" };
                    out.push_str(&format!(
                        "<mrow class=\"{cls}\" data-ref=\"{}\" data-ref-kind=\"{}\"{head_attr} tabindex=\"0\">{inner}</mrow>",
                        escape_attr(t),
                        escape_attr(kind)
                    ));
                }
                (Some(t), false) => {
                    let cls = if self_head {
                        "flx-ref flx-self-head"
                    } else if is_builtin_ref(t) {
                        "flx-ref flx-kw"
                    } else {
                        "flx-ref flx-ref-phrase"
                    };
                    let head_attr = if self_head { " data-self-head=\"true\"" } else { "" };
                    out.push_str(&format!(
                        "<span class=\"{cls}\" data-ref=\"{}\" data-ref-kind=\"{}\"{head_attr} tabindex=\"0\">{inner}</span>",
                        escape_attr(t),
                        escape_attr(kind)
                    ));
                }
                (None, _) => out.push_str(&inner),
            }
        }
        "cite" => {
            let label = node.get_str("label").unwrap_or("");
            let target = node.get_str("ref");
            match target {
                Some(t) => {
                    out.push_str("<span class=\"flx-ref flx-cite\" data-ref=\"");
                    out.push_str(&escape_attr(t));
                    out.push_str("\" data-ref-kind=\"cite\" tabindex=\"0\"><code>");
                    out.push_str(&escape_html(label));
                    out.push_str("</code></span>");
                }
                None => {
                    if let Some((resolved, base_marker, suffix_disp)) = opts
                        .derived_cites
                        .and_then(|map| resolve_derived_cite(label, map))
                    {
                        if suffix_disp.is_empty() {
                            out.push_str("<span class=\"flx-ref flx-cite\" data-ref=\"");
                            out.push_str(&escape_attr(resolved));
                            out.push_str("\" data-ref-kind=\"cite\" tabindex=\"0\"><code>");
                            out.push_str(&escape_html(label));
                            out.push_str("</code></span>");
                        } else {
                            out.push_str("<span class=\"flx-ref flx-cite flx-cite-derived\" data-ref=\"");
                            out.push_str(&escape_attr(resolved));
                            out.push_str("\" data-ref-kind=\"cite\" title=\"");
                            out.push_str(&escape_attr(label));
                            out.push_str("\" tabindex=\"0\"><code>");
                            out.push_str(&escape_html(base_marker));
                            out.push_str("</code><span class=\"flx-cite-sub\">");
                            out.push_str(&escape_html(&suffix_disp));
                            out.push_str("</span></span>");
                        }
                    } else {
                        out.push_str("<span class=\"flx-cite flx-cite-unresolved\"><code>");
                        out.push_str(&escape_html(label));
                        out.push_str("</code></span>");
                    }
                }
            }
        }
        _ => {}
    }
}

fn flush_math_buf(buf: &mut String, out: &mut String) {
    if !buf.is_empty() {
        out.push_str("<math>");
        out.push_str(buf);
        out.push_str("</math>");
        buf.clear();
    }
}

fn render_top_math_slice(
    nodes: &[JsonValue],
    opts: RenderOpts<'_>,
    math_buf: &mut String,
    out: &mut String,
) {
    let break_opts = RenderOpts {
        in_math: true,
        ..opts
    };
    let mut i = 0usize;
    let mut run_start = 0usize;
    while i < nodes.len() {
        let c = &nodes[i];
        let link = is_logic_link(c);
        let is_break = link || node_tag(c) == "setcomp" || is_struct_agg(c)
            || (matches!(node_tag(c), "grp" | "math")
                && c.get_array("c").is_some_and(contains_top_break));
        if !is_break {
            i += 1;
            continue;
        }
        if run_start < i {
            render_slice(&nodes[run_start..i], break_opts, math_buf);
        }
        if link {
            if !math_buf.is_empty() {
                flush_math_buf(math_buf, out);
                out.push_str("<wbr>");
                math_buf.push_str("<mspace width=\"0.25em\"/>");
            }
            render_node(c, break_opts, math_buf);
            i += 1;
        } else if node_tag(c) == "setcomp" {
            flush_math_buf(math_buf, out);
            render_setcomp_inline_html(c, opts, out);
            i += 1;
        } else if is_struct_agg(c) {
            flush_math_buf(math_buf, out);
            let struct_ref = nodes.get(i + 1).filter(|n| is_struct_type_ref(n));
            render_struct_agg_html(c, struct_ref, opts, out);
            i += if struct_ref.is_some() { 2 } else { 1 };
        } else {
            let sub = c.get_array("c").unwrap_or(&[]);
            render_top_math_slice(sub, opts, math_buf, out);
            i += 1;
        }
        run_start = i;
    }
    if run_start < nodes.len() {
        render_slice(&nodes[run_start..], break_opts, math_buf);
    }
}

fn extract_plain_label(node: &JsonValue) -> String {
    let mut out = String::new();
    if let Some(children) = node.get_array("c") {
        for ch in children {
            if let Some(v) = ch.get_str("v") {
                out.push_str(v);
            } else {
                out.push_str(&extract_plain_label(ch));
            }
        }
    }
    if out.is_empty() {
        if let Some(lbl) = node.get_str("label") {
            out.push_str(lbl);
        }
    }
    out
}

fn render_struct_type_badge(struct_ref: &JsonValue, out: &mut String) {
    let text = extract_plain_label(struct_ref);
    let target = struct_ref.get_str("ref");
    match target {
        Some(t) => {
            out.push_str("<span class=\"flx-ref flx-ref-phrase flx-struct-lit-type\" data-ref=\"");
            out.push_str(&escape_attr(t));
            out.push_str("\" data-ref-kind=\"struct\" tabindex=\"0\">");
            out.push_str(&escape_html(&text));
            out.push_str("</span>");
        }
        None => {
            out.push_str("<span class=\"flx-struct-lit-type\">");
            out.push_str(&escape_html(&text));
            out.push_str("</span>");
        }
    }
}

/// Renders a top-level `\structure[...]{...}` (`builtin#struct_agg`) as either a clean
/// structured record box (for named `field ↦ value` fields) or a prefix-labelled tuple
/// (`lattice ⟨...⟩` for positional aggregates), using only phrasing-valid `<span>` elements
/// so it stays valid HTML5 inside both declaration statements and `<p>` proof steps.
fn render_struct_agg_html(
    agg_node: &JsonValue,
    struct_ref: Option<&JsonValue>,
    opts: RenderOpts<'_>,
    out: &mut String,
) {
    let children = agg_node.get_array("c").unwrap_or(&[]);
    let mut entries: Vec<&[JsonValue]> = Vec::new();
    let mut start = 0usize;
    for (idx, ch) in children.iter().enumerate() {
        if ch.get_str("t") == Some("sym") && ch.get_str("v") == Some(",") {
            entries.push(&children[start..idx]);
            start = idx + 1;
        }
    }
    if start < children.len() {
        entries.push(&children[start..]);
    }

    let has_named = entries.iter().any(|e| {
        e.iter()
            .any(|n| n.get_str("t") == Some("sym") && n.get_str("v") == Some("↦"))
    });

    let math_opts = RenderOpts {
        in_math: true,
        ..opts
    };

    if !has_named {
        out.push_str("<span class=\"flx-struct-tuple\">");
        if let Some(sr) = struct_ref {
            render_struct_type_badge(sr, out);
        }
        out.push_str("<math>");
        render_node(agg_node, math_opts, out);
        out.push_str("</math></span>");
        return;
    }

    let struct_target = struct_ref.and_then(|sr| sr.get_str("ref"));
    out.push_str("<span class=\"flx-struct-lit\"><span class=\"flx-struct-lit-head\">");
    out.push_str("<span class=\"flx-ref flx-struct-lit-badge\" data-ref=\"builtin#struct_agg\" data-ref-kind=\"sym\" tabindex=\"0\">structure</span>");
    if let Some(sr) = struct_ref {
        render_struct_type_badge(sr, out);
    }
    out.push_str("</span><span class=\"flx-struct-fields\">");

    for entry in entries {
        if entry.is_empty() {
            continue;
        }
        out.push_str("<span class=\"flx-struct-field-row\">");
        if let Some(pos) = entry
            .iter()
            .position(|n| n.get_str("t") == Some("sym") && n.get_str("v") == Some("↦"))
        {
            let key_nodes = &entry[..pos];
            let val_nodes = &entry[pos + 1..];
            out.push_str("<span class=\"flx-struct-field-key\">");
            if key_nodes.len() == 1
                && node_tag(&key_nodes[0]) == "math_hint"
                && key_nodes[0].get_str("cat") == Some("structop")
                && key_nodes[0]
                    .get_array("a")
                    .is_none_or(|a| a.is_empty())
            {
                let kn = &key_nodes[0];
                let key_ref = kn
                    .get_str("ref")
                    .or(struct_target)
                    .unwrap_or("builtin#struct_agg");
                let key_name = kn
                    .get_str("fallback")
                    .filter(|s| !s.is_empty())
                    .or_else(|| kn.get_str("m"))
                    .unwrap_or("field");
                out.push_str("<span class=\"flx-ref flx-struct-field-name\" data-ref=\"");
                out.push_str(&escape_attr(key_ref));
                out.push_str("\" data-ref-kind=\"structop\" tabindex=\"0\">");
                let marker = kn.get_str("m").unwrap_or(key_name);
                let field = opts.lexicon.lookup_for("structop", marker, 0, Some(key_ref))
                    .and_then(|tpl| tpl.render(&[]))
                    .or_else(|| {
                        let tpl = opts.lexicon.lookup_for("structop", marker, 1, Some(key_ref))?;
                        tpl.render(&["<mo>·</mo>".to_owned()])
                    });
                if let Some(mml) = field {
                    out.push_str("<math>");
                    out.push_str(&tighten_mathml_parens(&mml));
                    out.push_str("</math>");
                } else {
                    out.push_str(&escape_html(key_name));
                }
                out.push_str("</span>");
            } else {
                out.push_str("<math>");
                render_slice(key_nodes, math_opts, out);
                out.push_str("</math>");
            }
            out.push_str("</span>");
            out.push_str("<span class=\"flx-ref flx-struct-field-eq\" data-ref=\"builtin#struct_agg\" data-ref-kind=\"sym\" tabindex=\"0\">=</span>");
            out.push_str("<span class=\"flx-struct-field-val\">");
            if contains_top_break(val_nodes) {
                let mut val_math_buf = String::new();
                render_top_math_slice(val_nodes, opts, &mut val_math_buf, out);
                flush_math_buf(&mut val_math_buf, out);
            } else {
                out.push_str("<math>");
                render_slice(val_nodes, math_opts, out);
                out.push_str("</math>");
            }
            out.push_str("</span>");
        } else {
            out.push_str("<span class=\"flx-struct-field-val\"><math>");
            render_slice(entry, math_opts, out);
            out.push_str("</math></span>");
        }
        out.push_str("</span>");
    }

    out.push_str("</span></span>");
}

/// Renders a top-level set comprehension `{ lhs ∣ rhs }` as natural inline HTML + MathML flow
/// so long English predicates wrap seamlessly across the full card/popover width with normal braces.
fn render_setcomp_inline_html(node: &JsonValue, opts: RenderOpts<'_>, out: &mut String) {
    let target = escape_attr(node.get_str("ref").unwrap_or("builtin#sep"));
    let lhs = node.get_array("lhs").unwrap_or(&[]);
    let rhs = node.get_array("rhs").unwrap_or(&[]);
    let lhs_opts = RenderOpts {
        in_math: true,
        ..opts
    };
    let rhs_opts = RenderOpts {
        in_math: false,
        block_lists: false,
        ..opts
    };
    let mut lhs_html = String::new();
    render_slice(lhs, lhs_opts, &mut lhs_html);
    let mut rhs_html = String::new();
    render_slice(rhs, rhs_opts, &mut rhs_html);
    out.push_str("<span class=\"flx-setcomp\">");
    out.push_str(&format!(
        "<span class=\"flx-ref flx-setcomp-brace\" data-ref=\"{target}\" data-ref-kind=\"sym\" tabindex=\"0\">{{</span>"
    ));
    out.push_str("<math>");
    out.push_str(&lhs_html);
    out.push_str("</math>");
    out.push_str(&format!(
        "<span class=\"flx-ref flx-setcomp-bar\" data-ref=\"{target}\" data-ref-kind=\"sym\" tabindex=\"0\">∣</span>"
    ));
    out.push_str("<span class=\"flx-setcomp-pred\">");
    out.push_str(&rhs_html);
    out.push_str("</span>");
    out.push_str(&format!(
        "<span class=\"flx-ref flx-setcomp-brace\" data-ref=\"{target}\" data-ref-kind=\"sym\" tabindex=\"0\">}}</span>"
    ));
    out.push_str("</span>");
}

pub fn render_proof_steps(
    steps: &[JsonValue],
    lexicon: &RenderLexicon,
    decl_id: Option<&str>,
    derived_cites: Option<&HashMap<String, String>>,
) -> String {
    let mut out = String::new();
    for step in steps {
        match step.get_str("k").unwrap_or("") {
            "p" => {
                let c = step.get_array("c").unwrap_or(&[]);
                out.push_str("<div class=\"flx-proof-step\">");
                out.push_str(&render_nodes(c, lexicon, decl_id, false, derived_cites));
                out.push_str("</div>");
            }
            "sub" => {
                let head = step.get_array("head").unwrap_or(&[]);
                let inner = step.get_array("steps").unwrap_or(&[]);
                let open_attr = if inner.len() <= 6 { " open" } else { "" };
                out.push_str(&format!("<details class=\"flx-subproof\"{open_attr}><summary>"));
                let opts = RenderOpts {
                    lexicon, decl_id, derived_cites,
                    in_math: false, block_lists: false,
                };
                render_slice(head, opts, &mut out);
                out.push_str("</summary><div class=\"flx-subproof-body\">");
                out.push_str(&render_proof_steps(inner, lexicon, decl_id, derived_cites));
                out.push_str("</div></details>");
            }
            "calc" => {
                let head = step.get_array("head").unwrap_or(&[]);
                let rows = step.get_array("rows").unwrap_or(&[]);
                out.push_str("<div class=\"flx-calc\"><div class=\"flx-calc-head\">");
                out.push_str(&render_nodes(head, lexicon, decl_id, false, derived_cites));
                out.push_str("</div><table class=\"flx-calc-table\"><tbody>");
                for row in rows {
                    let lhs = row.get_array("lhs").unwrap_or(&[]);
                    let rel = row.get_array("rel").unwrap_or(&[]);
                    let rhs = row.get_array("rhs").unwrap_or(&[]);
                    let just = row.get_array("just").unwrap_or(&[]);
                    let opts = RenderOpts {
                        lexicon,
                        decl_id,
                        in_math: false,
                        block_lists: true,
                        derived_cites,
                    };
                    out.push_str("<tr><td class=\"calc-lhs\">");
                    render_slice(lhs, opts, &mut out);
                    out.push_str("</td><td class=\"calc-rel\">");
                    render_slice(rel, opts, &mut out);
                    out.push_str("</td><td class=\"calc-rhs\">");
                    render_slice(rhs, opts, &mut out);
                    out.push_str("</td><td class=\"calc-just\">");
                    out.push_str(&render_nodes(just, lexicon, decl_id, false, derived_cites));
                    out.push_str("</td></tr>");
                }
                out.push_str("</tbody></table></div>");
            }
            "omitted" => {
                out.push_str(
                    "<p class=\"flx-proof-omitted\">Proof omitted (explicit proof gap).</p>",
                );
            }
            _ => {}
        }
    }
    out
}

/// Narrative paragraphs are plain text in Doc IR, including their math delimiters.
pub fn render_narrative_text(raw: &str, lexicon: &RenderLexicon) -> String {
    render_prose(raw, lexicon, 0)
}

fn prose_escape(c: char) -> bool {
    matches!(c, '%' | '_' | '&' | '#' | '$' | '{' | '}')
}

/// Keep examples in \texttt literal, while still decoding TeX punctuation
/// escapes such as the underscores in a declaration label.
fn render_monospace(arg: &str) -> String {
    let mut literal = String::new();
    let mut chars = arg.chars().peekable();
    while let Some(c) = chars.next() {
        if c == '\\' {
            if let Some(escaped) = chars.next_if(|&ch| prose_escape(ch)) {
                literal.push(escaped);
                continue;
            }
        }
        literal.push(c);
    }
    escape_html(&literal)
}

fn render_prose(raw: &str, lexicon: &RenderLexicon, depth: usize) -> String {
    if depth >= 32 {
        return escape_html(raw);
    }
    let mut out = String::with_capacity(raw.len());
    let chars: Vec<char> = raw.chars().collect();
    let n = chars.len();
    let mut i = 0usize;

    while i < n {
        if let Some((formula, next)) = crate::prose_math::delimited(&chars, i, lexicon) {
            out.push_str(&formula);
            i = next;
            continue;
        }
        if chars[i] == '\\' && i + 1 < n {
            if chars[i + 1] == '\\' {
                // Neither backslash of a literal pair may start a delimiter.
                out.push_str("\\\\");
                i += 2;
                continue;
            }
            if prose_escape(chars[i + 1]) {
                out.push_str(&escape_html(&chars[i + 1].to_string()));
                i += 2;
                continue;
            }
            let cmd_start = i + 1;
            let mut j = cmd_start;
            while j < n && chars[j].is_ascii_alphabetic() {
                j += 1;
            }
            let cmd: String = chars[cmd_start..j].iter().collect();
            if cmd == "verb" {
                let marker = j + usize::from(chars.get(j) == Some(&'*'));
                if let Some(delimiter) = chars.get(marker).filter(|c| !c.is_whitespace()) {
                    let body = &chars[marker + 1..];
                    if let Some(end) = body.iter().position(|c| c == delimiter) {
                        out.push_str("<code>");
                        out.push_str(&escape_html(&body[..end].iter().collect::<String>()));
                        out.push_str("</code>");
                        i = marker + end + 2;
                        continue;
                    }
                }
            }
            if matches!(
                cmd.as_str(),
                "emph" | "textit" | "textbf" | "texttt" | "text" | "mathrm" | "mathsf"
            ) && chars.get(j) == Some(&'{')
            {
                if let Some((arg, next_i)) = read_braced_chars(&chars, j) {
                    let (open, close) = match cmd.as_str() {
                        "emph" | "textit" => ("<em>", "</em>"),
                        "textbf" => ("<strong>", "</strong>"),
                        "texttt" => ("<code>", "</code>"),
                        _ => ("", ""),
                    };
                    out.push_str(open);
                    if cmd == "texttt" {
                        out.push_str(&render_monospace(&arg));
                    } else {
                        out.push_str(&render_prose(&arg, lexicon, depth + 1));
                    }
                    out.push_str(close);
                    i = next_i;
                    continue;
                }
            }
            if cmd == "ref" && chars.get(j) == Some(&'{') {
                if let Some((arg, next_i)) = read_braced_chars(&chars, j) {
                    out.push('[');
                    for (index, marker) in arg.split(',').map(str::trim).enumerate() {
                        if index > 0 {
                            out.push_str(", ");
                        }
                        if let Some((id, title)) = lexicon.prose_ref(marker) {
                            out.push_str("<span class=\"flx-ref flx-cite\" data-ref=\"");
                            out.push_str(&escape_attr(id));
                            out.push_str("\" data-ref-kind=\"cite\" tabindex=\"0\">");
                            out.push_str(&escape_html(title));
                            out.push_str("</span>");
                        } else {
                            out.push_str("<code>");
                            out.push_str(&escape_html(marker));
                            out.push_str("</code>");
                        }
                    }
                    out.push(']');
                    i = next_i;
                    continue;
                }
            }
        }
        if i + 2 < n && chars[i] == '-' && chars[i + 1] == '-' && chars[i + 2] == '-' {
            out.push('—');
            i += 3;
            continue;
        }
        if i + 1 < n && chars[i] == '-' && chars[i + 1] == '-' {
            out.push('–');
            i += 2;
            continue;
        }
        if i + 1 < n && chars[i] == '`' && chars[i + 1] == '`' {
            out.push('“');
            i += 2;
            continue;
        }
        if i + 1 < n && chars[i] == '\'' && chars[i + 1] == '\'' {
            out.push('”');
            i += 2;
            continue;
        }
        match chars[i] {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '~' => out.push('\u{00A0}'),
            c => out.push(c),
        }
        i += 1;
    }
    out
}

fn read_braced_chars(chars: &[char], open_idx: usize) -> Option<(String, usize)> {
    let mut i = open_idx + 1;
    let mut depth = 1usize;
    let mut buf = String::new();
    while i < chars.len() {
        let c = chars[i];
        if c == '\\' && i + 1 < chars.len() {
            buf.push(c);
            buf.push(chars[i + 1]);
            i += 2;
            continue;
        }
        if c == '{' {
            depth += 1;
            buf.push(c);
        } else if c == '}' {
            depth -= 1;
            if depth == 0 {
                return Some((buf, i + 1));
            }
            buf.push(c);
        } else {
            buf.push(c);
        }
        i += 1;
    }
    None
}

pub fn kind_slug(kind: &str) -> &'static str {
    match kind {
        "Definition" | "Recursive definition" | "Connective" | "Quantifier" => "definition",
        "Abbreviation" => "abbreviation",
        "Theorem" => "theorem",
        "Proposition" => "proposition",
        "Lemma" => "lemma",
        "Corollary" => "corollary",
        "Claim" => "claim",
        "Classification" | "Composition" | "Proof step" | "Proof rule" => "classification",
        "Structure" | "Field" | "Structure axiom" | "Core type" => "structure",
        "Datatype" | "Inductive" => "inductive",
        "Construction" | "Instance" => "construction",
        "Axiom" | "Signature" | "Primitive" | "Constant" => "axiom",
        _ => "other",
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::json::parse_json;

    fn parse_nodes(json: &str) -> Vec<JsonValue> {
        match parse_json(json).expect("valid test JSON") {
            JsonValue::Array(arr) => arr,
            other => panic!("expected array, got {other:?}"),
        }
    }

    #[test]
    fn calculations_keep_four_cells_when_an_operand_or_reason_is_implicit() {
        let steps = parse_nodes(
            r#"[{"k":"calc","rows":[
                {"lhs":[{"t":"txt","v":"x"}],"rel":[{"t":"txt","v":"="}],"rhs":[{"t":"txt","v":"y"}]},
                {"rel":[{"t":"txt","v":"="}],"rhs":[{"t":"txt","v":"z"}],"just":[{"t":"txt","v":"reason"}]}
            ]}]"#,
        );
        let html = render_proof_steps(&steps, &RenderLexicon::default(), None, None);
        assert_eq!(html.matches("<tr>").count(), 2);
        assert_eq!(html.matches("<td ").count(), 8);
        assert!(html.contains(r#"<td class="calc-just"></td></tr><tr><td class="calc-lhs"></td>"#));
        assert!(html.contains(r#"<td class="calc-just">reason</td>"#));
    }

    #[test]
    fn scoped_rules_win_over_contextual_abbreviations() {
        let lex = RenderLexicon::parse(concat!(
            "# @module nat\noperator\tnum_addition_is_set\t2\t<x1/><mo>+</mo><x2/>\n",
            "# @module function\noperator\tfuns\t2\t<mi>Fun</mi><mo>(</mo><x1/><mo>,</mo><x2/><mo>)</mo>\n",
        ));
        let nodes = parse_nodes(r#"[{"t":"math","c":[
            {"t":"math_hint","cat":"operator","m":"funs","ref":"function#funs","a":[
                [{"t":"num","v":"3"}],[{"t":"math_hint","cat":"operator","ref":"real/carrier#surreal_reals","m":"surreal_reals","a":[]}]]},
            {"t":"math_hint","cat":"relation","m":"nat_lt","ref":"nat#nat_lt","a":[]},
            {"t":"math_hint","cat":"operator","m":"num_addition_is_set","ref":"nat#num_addition_is_set",
                "a":[[{"t":"var","v":"d"}],[{"t":"var","v":"d"}]]}
        ]}]"#);
        let html = render_nodes(&nodes, &lex, Some("analysis/T#bound"), false, None);
        assert!(html.contains("<mi>Fun</mi>") && html.contains("<mo>+</mo>"), "{html}");
        assert!(!html.contains("<msup>") && !html.contains("<mn>2</mn>"), "{html}");
    }

    #[test]
    fn declaration_lists_keep_single_fields_and_constructor_alternatives() {
        let lex = RenderLexicon::parse("");
        let render = |items: &str| {
            let s = format!(r#"[{{"t":"grp","list":"enumerate","list_kind":"declaration","c":[{items}]}},{{"t":"txt","v":"."}}]"#);
            render_nodes(&parse_nodes(&s), &lex, Some("m#s"), false, None)
        };
        let item = r#"{"t":"grp","c":[{"t":"txt","v":"("},{"t":"txt","v":"x"},{"t":"txt","v":")"}]}"#;
        assert!(render(item).ends_with("<li>(x).</li></ol>"));
        for sep in ["; ", " | ", " or "] {
            let html = render(&format!(r#"{item},{{"t":"txt","v":"{sep}"}},{item}"#));
            if sep == " or " {
                assert_eq!(html, "(x) or (x).");
            } else {
                assert!(html.ends_with("<li>(x)</li><li>(x).</li></ol>"), "{html}");
                assert!(!html.contains("All of the following"));
            }
        }
    }

    #[test]
    fn nested_conjunctions_keep_order_links_and_final_punctuation() {
        let lex = RenderLexicon::parse("");
        let join = r#"{"t":"txt","v":" "},{"t":"kw","ref":"builtin#and","v":"and"},{"t":"txt","v":" "}"#;
        let grouped = |x: &str| format!(r#"{{"t":"grp","c":[{x}]}}"#);
        let a = grouped(r#"{"t":"txt","v":"("},{"t":"kw","v":"for every","ref":"builtin#forall"},{"t":"txt","v":")"}"#);
        let b = grouped(r#"{"t":"math","c":[{"t":"var","v":"x","vid":"v0"}]}"#);
        let inner = grouped(&format!(r#"{{"t":"grp","list":"itemize","c":[{a},{join},{b}]}}"#));
        let json = format!(r#"[{{"t":"grp","list":"enumerate","c":[{a},{join},{inner}]}},{{"t":"txt","v":"."}}]"#);
        let nodes = parse_nodes(&json);
        let html = render_nodes(&nodes, &lex, Some("m#statement"), false, None);
        assert!(html.starts_with("<ol "), "{html}");
        assert!(html.contains("<li><ul "));
        assert!(html.contains("builtin#forall") && html.contains("m#statement::v0"));
        assert_eq!(html.matches("<li>").count(), 4);
        assert!(html.ends_with("</math>.</li></ul></li></ol>"), "{html}");
        assert!(!html.contains('('));
        let math = render_nodes(&nodes, &lex, Some("m#statement"), true, None);
        assert!(!math.contains("<ul") && !math.contains("<ol"));
        assert!(math.contains("builtin#and"));
        for other in [json.replace("builtin#and", "builtin#or"), json.replace("enumerate", "unknown")] {
            let fallback = render_nodes(&parse_nodes(&other), &lex, Some("m#statement"), false, None);
            assert!(!fallback.starts_with("<ol"));
            assert!(fallback.contains("and") && fallback.contains("m#statement::v0"));
        }
    }

    #[test]
    fn implication_scopes_a_block_without_stranding_parentheses_or_periods() {
        let lex = RenderLexicon::parse("");
        let json = r#"[{"t":"txt","v":"condition implies "},{"t":"txt","v":"("},
            {"t":"grp","list":"itemize","c":[
              {"t":"grp","c":[{"t":"txt","v":"A"}]},
              {"t":"txt","v":" "},{"t":"kw","ref":"builtin#and","v":"and"},{"t":"txt","v":" "},
              {"t":"grp","c":[{"t":"txt","v":"B"}]}]},
            {"t":"txt","v":")"},{"t":"txt","v":"."}]"#;
        let render = |s: &str| render_nodes(&parse_nodes(s), &lex, None, false, None);
        let html = render(json);
        assert!(html.starts_with("condition implies <ul "), "{html}");
        assert!(html.ends_with("<li>A</li><li>B.</li></ul>"), "{html}");
        let rejected = render(&json.replace("itemize", "unknown"));
        assert!(rejected.contains("(A") && rejected.ends_with("B)."), "{rejected}");
        let more = render(&json.replace(r#"{"t":"txt","v":")"}"#,
            r#"{"t":"txt","v":" or C"},{"t":"txt","v":")"}"#));
        assert!(more.contains("(<ul ") && more.ends_with("</ul> or C)."), "{more}");
    }

    #[test]
    fn top_level_connectives_wrap_but_their_operands_stay_intact() {
        let lex = RenderLexicon::parse("operator\ttest\t1\t<msup><mi>Z</mi><x1/></msup>\n");
        let clause = r##"[{"t":"var","v":"P"},{"t":"sym","v":"⟹","ref":"builtin#implies"},{"t":"var","v":"Q"}]"##;
        let render = |s: &str| render_nodes(&parse_nodes(s), &lex, None, false, None);
        for link in ["implies", "and", "or", "iff"] {
            let nodes = clause.replace("implies", link);
            let html = render(&format!(r#"[{{"t":"math","c":[{{"t":"grp","c":{nodes}}}]}}]"#));
            assert_eq!(html.matches("</math><wbr><math>").count(), 1, "{html}");
            assert!(html.contains(&format!("data-ref=\"builtin#{link}\"")), "{html}");
            assert_eq!(html.matches("⟹").count(), 1);
        }
        for node in [
            format!(r#"{{"t":"fence","c":{clause}}}"#),
            format!(r#"{{"t":"math_hint","cat":"operator","m":"test","a":[{clause}]}}"#),
        ] {
            let html = render(&format!(r#"[{{"t":"math","c":[{node}]}}]"#));
            assert_eq!(html.matches("<math>").count(), 1, "{html}");
            assert!(!html.contains("<wbr>") && html.contains("⟹"), "{html}");
        }
        let other = clause.replace("builtin#implies", "custom#arrow");
        assert!(!render(&format!(r#"[{{"t":"math","c":{other}}}]"#)).contains("<wbr>"));
    }

    #[test]
    fn numeric_templates_are_independent_of_nearby_numerals() {
        let lex = RenderLexicon::parse(concat!(
            "operator\tpair\t2\t<mo>(</mo><x1/><mo>,</mo><x2/><mo>)</mo>\n",
            "operator\treal_one\t0\t<mn>1</mn>\n",
            "operator\textended_nonnegative_real_zero\t0\t<mn>0</mn>\n",
            "operator\tcustom<&\t0\t<mn>1</mn>\n",
        ));
        let nodes = parse_nodes(
            r#"[{"t":"math","c":[
          {"t":"hint","cat":"operator","m":"pair","a":[[{"t":"hint","cat":"operator","m":"real_one","a":[]}],[{"t":"num","v":"0"}]]},
          {"t":"sym","v":"≠"},
          {"t":"hint","cat":"operator","m":"pair","a":[[{"t":"num","v":"1"}],[{"t":"hint","cat":"operator","m":"extended_nonnegative_real_zero","a":[]}]]}
        ]}]"#,
        );
        let html = render_nodes(&nodes, &lex, None, false, None);
        assert!(!html.contains("<msub>"), "{html}");
        assert!(html.contains("<mn>0</mn>") && html.contains("<mn>1</mn>"));
        let mut ones = parse_nodes(
            r#"[{"t":"hint","cat":"operator","m":"real_one"},{"t":"hint","cat":"operator","m":"real_one"},{"t":"num","v":"0"}]"#,
        );
        assert!(!render_nodes(&ones, &lex, None, false, None).contains("<msub>"));
        ones.push(parse_json(r#"{"t":"hint","cat":"operator","m":"custom<&"}"#).unwrap());
        assert!(!render_nodes(&ones, &lex, None, false, None).contains("<msub>"));
        let steps = parse_nodes(
            r#"[{"k":"calc","rows":[{"lhs":[{"t":"hint","cat":"operator","m":"real_one"}],"rhs":[{"t":"num","v":"1"}]}]}]"#,
        );
        assert!(!render_proof_steps(&steps, &lex, None, None).contains("<msub>"));
    }

    #[test]
    fn quantifiers_agree_with_grouped_binders_in_statements_and_proofs() {
        let lex = RenderLexicon::parse("");
        let nodes = parse_nodes(
            r##"[
            {"t":"kw","v":"there exists","ref":"builtin#exists"},{"t":"txt","v":" "},
            {"t":"math","c":[{"t":"var","v":"x"},{"t":"sym","v":","},{"t":"var","v":"y","sub":"0"}]}
        ]"##,
        );
        let html = render_nodes(&nodes, &lex, None, false, None);
        assert!(html.contains(">There exist</span>"));
        assert!(html.contains("data-ref=\"builtin#exists\""));
        let steps = parse_nodes(
            r##"[{"k":"p","c":[
            {"t":"kw","v":"For every","ref":"builtin#forall"},
            {"t":"math","c":[{"t":"var","v":"x"},{"t":"sym","v":","},{"t":"var","v":"y"}]}
        ]}]"##,
        );
        assert!(render_proof_steps(&steps, &lex, None, None).contains(">For all</span>"));
    }

    #[test]
    fn quantifiers_ignore_commas_after_the_binder_and_intervening_words() {
        let lex = RenderLexicon::parse("");
        let nodes = parse_nodes(
            r##"[
            {"t":"kw","v":"there exists","ref":"builtin#exists"},
            {"t":"math","c":[{"t":"var","v":"x"},{"t":"sym","v":"∈"},{"t":"fence","l":"(","r":")",
                "c":[{"t":"var","v":"a"},{"t":"sym","v":","},{"t":"var","v":"b"}]}]},
            {"t":"kw","v":"for every","ref":"builtin#forall"},{"t":"txt","v":" pair "},
            {"t":"math","c":[{"t":"var","v":"a"},{"t":"sym","v":","},{"t":"var","v":"b"}]}
        ]"##,
        );
        let html = render_nodes(&nodes, &lex, None, false, None);
        assert!(html.contains(">There exists</span>"));
        assert!(html.contains(">for every</span>"));
    }

    #[test]
    fn nested_quantifiers_keep_their_lowercase_initials() {
        let lex = RenderLexicon::parse("");
        let nodes = parse_nodes(
            r##"[
            {"t":"kw","v":"Then","ref":"builtin#implies"},{"t":"txt","v":" "},
            {"t":"kw","v":"there exists","ref":"builtin#exists"},
            {"t":"math","c":[{"t":"var","v":"x"},{"t":"sym","v":","},{"t":"var","v":"y"}]},
            {"t":"kw","v":"such that","ref":"builtin#such_that"},
            {"t":"kw","v":"for every","ref":"builtin#forall"},
            {"t":"math","c":[{"t":"var","v":"a"},{"t":"sym","v":","},{"t":"var","v":"b"}]}
        ]"##,
        );
        let html = render_nodes(&nodes, &lex, None, false, None);
        assert!(html.contains(">there exist</span>"));
        assert!(html.contains(">for all</span>"));
    }

    #[test]
    fn abridged_calls_keep_each_actual_argument_and_optional_source() {
        let lex = RenderLexicon::parse("operator\tsum\t3\t<msub><mo>∑</mo><x1/></msub><x3/>\n");
        let nodes = parse_nodes(r#"[
            {"t":"hint","cat":"operator","m":"sum","ref":"m#sum","source_tex":"\\S{I}{D_1}{F}","a":[[{"t":"var","v":"I"}],[{"t":"var","v":"D","sub":"1"}],[{"t":"var","v":"F"}]]},
            {"t":"hint","cat":"operator","m":"sum","ref":"m#sum","a":[[{"t":"var","v":"I"}],[{"t":"hint","m":"X<&","a":[[{"t":"num","v":"2"}]]}],[{"t":"var","v":"F"}]]}
        ]"#);
        let html = render_nodes(&nodes, &lex, Some("m#use"), false, None);
        assert_eq!(html.matches("<mo>∑</mo>").count(), 2);
        assert!(html.contains("data-call-source=\"\\S{I}{D_1}{F}\""));
        assert!(html.contains("data-actual=\"#1  I\n#2  D_{1}\n#3  F\""));
        assert!(html.contains("data-actual=\"#1  I\n#2  X&lt;&amp;{2}\n#3  F\""));
    }

    #[test]
    fn keeps_each_curried_application_in_the_ir() {
        let nodes = parse_nodes(
            r#"[
              {"t":"math","c":[
                {"t":"var","v":"F","vid":"v1"},
                {"t":"fence","l":"(","r":")","c":[{"t":"var","v":"a","vid":"v2"}]},
                {"t":"fence","l":"(","r":")","c":[{"t":"var","v":"b","vid":"v3"}]},
                {"t":"fence","l":"(","r":")","c":[{"t":"var","v":"c","vid":"v4"}]}
              ]}
            ]"#,
        );
        let html = render_nodes(&nodes, &RenderLexicon::default(), Some("m#d"), false, None);
        assert!(html.contains("<mi>F</mi>"));
        assert_eq!(html.matches(">(<").count(), 3, "{html}");
        assert!(!html.contains(">,<"), "{html}");
    }

    #[test]
    fn preserves_lambda_arguments_and_hover_refs_without_inventing_notation() {
        let nodes = parse_nodes(
            r#"[
              {"t":"math","c":[
                {"t":"ref","kind":"const","ref":"set/logical-graph#logical_binary_graph_on","label":"binaryGraphOnOp","c":[{"t":"sym","v":"binaryGraphOnOp"}]},
                {"t":"fence","l":"(","r":")","c":[{"t":"var","v":"X","vid":"v1"}]},
                {"t":"fence","l":"(","r":")","c":[{"t":"var","v":"R","vid":"v2"}]},
                {"t":"fence","l":"(","r":")","c":[
                  {"t":"sym","v":"λ","ref":"builtin#lambda"},
                  {"t":"var","v":"x","vid":"v3"},
                  {"t":"sym","v":","},
                  {"t":"var","v":"y","vid":"v4"},
                  {"t":"sym","v":":","ref":"builtin#type_ann"},
                  {"t":"type","v":"Set"},
                  {"t":"sym","v":"."},
                  {"t":"var","v":"x","vid":"v3"}
                ]}
              ]}
            ]"#,
        );
        let html = render_nodes(&nodes, &RenderLexicon::default(), Some("m#d"), false, None);
        assert!(html.contains("binaryGraphOnOp"), "{html}");
        assert!(html.contains("data-ref=\"set/logical-graph#logical_binary_graph_on\""));
        assert!(html.contains(">λ<") && !html.contains(">↦<"));
        assert!(html.contains("data-var=\"m#d::v3\""));
        assert!(html.contains("data-var=\"m#d::v4\""));
    }

    #[test]
    fn higher_order_calls_keep_their_names_and_arguments() {
        let nodes = parse_nodes(
            r#"[
              {"t":"math","c":[
                {"t":"ref","kind":"const","ref":"set/logical-graph#logical_relation_on","c":[{"t":"sym","v":"relationOnOp"}]},
                {"t":"fence","l":"(","r":")","c":[{"t":"var","v":"A","vid":"v1"}]},
                {"t":"fence","l":"(","r":")","c":[
                  {"t":"sym","v":"λ","ref":"builtin#lambda"},
                  {"t":"var","v":"x","vid":"v2"},
                  {"t":"sym","v":":"},
                  {"t":"type","v":"Set"},
                  {"t":"sym","v":"."},
                  {"t":"sym","v":"λ","ref":"builtin#lambda"},
                  {"t":"var","v":"y","vid":"v3"},
                  {"t":"sym","v":":"},
                  {"t":"type","v":"Set"},
                  {"t":"sym","v":"."},
                  {"t":"var","v":"x","vid":"v2"}
                ]}
              ]}
            ]"#,
        );
        let html = render_nodes(&nodes, &RenderLexicon::default(), Some("m#r"), false, None);
        assert!(html.contains("data-ref=\"set/logical-graph#logical_relation_on\""));
        assert!(html.contains("relationOnOp") && !html.contains(">∣<"));
        assert!(html.contains("data-var=\"m#r::v2\""));
        assert!(html.contains("data-var=\"m#r::v3\""));

        let non_lam = parse_nodes(
            r#"[
              {"t":"math","c":[
                {"t":"ref","kind":"const","ref":"set/logical-graph#logical_graph_on","c":[{"t":"sym","v":"graphOnOp"}]},
                {"t":"fence","l":"(","r":")","c":[{"t":"var","v":"A"}]},
                {"t":"fence","l":"(","r":")","c":[{"t":"var","v":"B"}]},
                {"t":"fence","l":"(","r":")","c":[{"t":"var","v":"F"}]}
              ]}
            ]"#,
        );
        let html2 = render_nodes(&non_lam, &RenderLexicon::default(), None, false, None);
        assert!(html2.contains(">graphOnOp<"));
        assert!(html2.contains("data-ref=\"set/logical-graph#logical_graph_on\""));
        assert_eq!(html2.matches(">(<").count(), 3);
    }

    #[test]
    fn narrative_references_are_resolved_individually() {
        let mut lex = RenderLexicon::default();
        lex.index_prose_ref("x", "a#x", Some("A < B"));
        lex.index_prose_ref("q", "a#q", None);
        lex.index_prose_ref("q", "b#q", None);
        let html = super::render_narrative_text(r"\ref{x, q, other}", &lex);
        assert!(html.contains("data-ref=\"a#x\""));
        assert!(html.contains("A &lt; B"));
        assert!(html.contains("<code>q</code>, <code>other</code>"));
        assert!(!html.contains("#q"));
    }

    #[test]
    fn displayed_hypotheses_keep_each_formula_and_the_full_conclusion() {
        let ns = parse_nodes(r##"[
            {"t":"kw","v":"Suppose","ref":"builtin#implies"},{"t":"txt","v":" "},
            {"t":"math","c":[{"t":"var","v":"P"}]},{"t":"txt","v":". "},
            {"t":"kw","v":"Suppose","ref":"builtin#implies"},{"t":"txt","v":" "},
            {"t":"math","c":[{"t":"var","v":"Q"}]},{"t":"txt","v":". "},
            {"t":"kw","v":"Then","ref":"builtin#implies"},{"t":"txt","v":" "},
            {"t":"math","c":[{"t":"var","v":"R"}]},{"t":"txt","v":"."}
        ]"##);
        let html = render_assertion(&ns, &RenderLexicon::default(), "m#t", &HashMap::new());
        assert_eq!(html.matches("Suppose").count(), 1);
        for word in ["P", "Q", "R", "Then"] {
            assert!(html.contains(&format!(">{word}<")), "{html}");
        }
        assert!(html.contains(" and "));
    }

    #[test]
    fn a_unit_cutoff_but_an_unbounded_domain() {
        let input = r##"[{"t":"kw","v":"an","ref":"builtin#pred"},{"t":"txt","v":" "},
            {"t":"ref","ref":"analysis/elementary/unit-cutoff#real_unit_cutoff","kind":"noun",
            "c":[{"t":"txt","v":"unit cutoff with derivative"}]}]"##;
        let lex = RenderLexicon::parse("");
        let render = |s: &str| render_nodes(&parse_nodes(s), &lex, None, false, None);
        assert!(render(input).contains(">a</span>"));
        let noun = input.replace(r#"{"t":"ref""#, r#"{"t":"phrase","c":[{"t":"ref""#)
            .replace("}]}]", "}]}]}]");
        assert!(render(&noun).contains(">a</span>"));
        assert!(render(&input.replace("unit cutoff with derivative", "unbounded domain")).contains(">an</span>"));
    }

    #[test]
    fn a_short_spelling_needs_a_template_to_display_infix() {
        let nodes = parse_nodes(r#"[{"t":"math_hint","cat":"operator","ref":"m#op",
            "m":"op","fallback":"*","a":[[{"t":"num","v":"5"}],[{"t":"num","v":"7"}]]}]"#);
        let render = |lex: &RenderLexicon| render_nodes(&nodes, lex, None, true, None);
        let plain = render(&RenderLexicon::default());
        assert!(plain.contains(">*</mi>") && !plain.contains("<mo>*</mo>"), "{plain}");
        let (before, after) = plain.split_once(">5</mn>").expect("first argument");
        assert!(before.contains(">*</mi>") && after.contains(">7</mn>"), "{plain}");
        let lex = RenderLexicon::parse("# @module m\noperator\top\t2\t<x2/><mo>⋆</mo><x1/>\n");
        let styled = render(&lex);
        let (before, after) = styled.split_once("<mo>⋆</mo>").expect("infix template");
        assert!(before.contains(">7</mn>") && after.contains(">5</mn>"), "{styled}");
    }

    #[test]
    fn same_label_in_a_different_module_uses_its_own_spelling_and_arguments() {
        let lex = RenderLexicon::parse(concat!(
            "# @module algebra/complex/basic\n",
            "operator\tcomplex_one\t0\t<mn>1</mn>\n",
            "operator\tcomplex_add\t2\t<x1/><mo>+</mo><x2/>\n",
        ));
        let source = r#"[{"t":"math_hint","cat":"operator","m":"complex_add","ref":"local#complex_add",
            "fallback":"localPair","a":[
                [{"t":"math_hint","cat":"operator","m":"complex_one","ref":"local#complex_one","fallback":"localZero","a":[]}],
                [{"t":"num","v":"0"}]
            ]}]"#;
        let local = render_nodes(&parse_nodes(source), &lex, None, true, None);
        assert!(local.contains(">localZero<") && local.contains(">localPair<"), "{local}");
        assert!(!local.contains("<mn>1</mn>") && !local.contains("<mo>+</mo>"));
        let qualified = source.replace("local#", "algebra/complex/basic#");
        let public = render_nodes(&parse_nodes(&qualified), &lex, None, true, None);
        assert!(public.contains("<mn>1</mn>") && public.contains("<mo>+</mo>"), "{public}");
    }

    #[test]
    fn keep_real_valued_functions_on_euclidean_domains_readable() {
        let ns = parse_nodes(r##"[{"t":"math_hint","cat":"operator","m":"funs","ref":"function#funs","a":[
            [{"t":"math_hint","ref":"euclidean/real-coordinate-space#real_vectors","m":"realVectors","a":[[{"t":"num","v":"3"}]]}],
            [{"t":"math_hint","ref":"surreal/real#surreal_reals","m":"reals","a":[]}]]}]"##);
        let lex = RenderLexicon::parse("operator\tfuns\t2\t<mi>Fun</mi><mo>(</mo><x1/><mo>,</mo><x2/><mo>)</mo>\n");
        let s = render_nodes(&ns, &lex, None, true, None);
        assert!(s.contains("<mi>Fun</mi>"), "{s}");
    }

    #[test]
    fn a_carrier_reference_does_not_change_the_enclosing_template() {
        let lex = RenderLexicon::parse("operator\tfuns\t2\t<mi>Fun</mi><x1/><x2/>\n");
        let term = r#"[{"t":"math_hint","cat":"operator","m":"funs","ref":"function#funs","a":[
            [{"t":"num","v":"3"}],[{"t":"math_hint","m":"reals","ref":"real/carrier#surreal_reals","a":[]}]
        ]}]"#;
        for prefix in ["", "library/"] {
            let input = term.replace(r#""ref":""#, &format!(r#""ref":"{prefix}"#));
            let nodes = parse_nodes(&input);
            assert!(render_nodes(&nodes, &lex, None, true, None).contains("<mi>Fun</mi>"));
        }
        let unrelated = parse_nodes(&term.replace("real/carrier#", "local#"));
        assert!(render_nodes(&unrelated, &lex, None, true, None).contains("<mi>Fun</mi>"));
    }

    #[test]
    fn no_contextual_rewrite_of_functions_or_repeated_addends() {
        let nodes = parse_nodes(r#"[
          {"t":"math_hint","cat":"operator","m":"funs","ref":"function#funs","a":[
            [{"t":"var","v":"I"}],[{"t":"math_hint","cat":"operator","m":"reals","ref":"surreal/real#surreal_reals","a":[]}]
          ]},
          {"t":"math_hint","cat":"relation","m":"nat_lt","ref":"nat#nat_lt","a":[]},
          {"t":"math_hint","cat":"operator","m":"add","ref":"nat#num_addition_is_set","a":[
            [{"t":"var","v":"d"}],[{"t":"var","v":"d"}]
          ]}
        ]"#);
        let lex = RenderLexicon::parse("operator\tadd\t2\t<x1/><mo>+</mo><x2/>\n");
        let render = |ns| render_nodes(ns, &lex, None, true, None);
        let s = render(&nodes);
        assert!(!s.contains("<msup>") && s.contains("surreal/real#surreal_reals"));
        assert!(!s.contains("<mn>2</mn>") && s.contains("<mo>+</mo>"), "{s}");
        assert!(s.contains("nat#num_addition_is_set"));
        assert!(render(&nodes[2..]).contains("<mo>+</mo>"));
    }

    #[test]
    fn anonymous_field_type_omits_just_the_dummy_binder() {
        let nodes = parse_nodes(r#"[
          {"t":"math","c":[{"t":"math_hint","cat":"structop","m":"norm","a":[]}]},
          {"t":"txt","v":": "},
          {"t":"math","c":[{"t":"var","v":"_"},{"t":"sym","v":":","ref":"builtin#type_ann"},{"t":"var","v":"X"}]}
        ]"#);
        let render = |ns| render_nodes(ns, &RenderLexicon::default(), None, false, None);
        assert!(!render(&nodes).contains("builtin#type_ann"));
        assert!(render(&nodes).contains(">X<"));
        assert!(render(&nodes[2..]).contains("builtin#type_ann"));
    }

    #[test]
    fn renders_named_and_positional_struct_aggregates() {
        let named = parse_nodes(
            r#"[
              {"t":"math","c":[
                {"t":"var","v":"M"},
                {"t":"sym","v":"=","ref":"builtin#eq"},
                {"t":"fence","l":"⟨","r":"⟩","ref":"builtin#struct_agg","c":[
                  {"t":"hint","cat":"structop","m":"carrier","fallback":"carrier","a":[]},
                  {"t":"sym","v":"↦","ref":"builtin#struct_agg"},
                  {"t":"var","v":"X"},
                  {"t":"sym","v":","},
                  {"t":"hint","cat":"structop","m":"metricDistance","fallback":"metricDistance","ref":"topology/pseudometric#pseudometric_distance","a":[]},
                  {"t":"sym","v":"↦","ref":"builtin#struct_agg"},
                  {"t":"var","v":"d"}
                ]},
                {"t":"ref","kind":"struct","ref":"topology/pseudometric#pseudometric_space","c":[{"t":"sym","v":"pseudometric space"}]}
              ]}
            ]"#,
        );
        let html = render_nodes(&named, &RenderLexicon::default(), None, false, None);
        assert!(html.contains("class=\"flx-struct-lit\""));
        assert!(html.contains("data-ref=\"topology/pseudometric#pseudometric_space\""));
        assert!(html.contains(">pseudometric space<"));
        assert!(html.contains(">carrier<"));
        assert!(html.contains("data-ref=\"topology/pseudometric#pseudometric_distance\""));
        assert!(!html.contains("<div"), "must use phrasing-valid span elements: {html}");

        let lex = RenderLexicon::parse(
            "structop\tcarrier\t0\t<mi>U</mi>\nstructop\tmetricDistance\t1\t<msub><mi>d</mi><x1/></msub>\n",
        );
        let typed = render_nodes(&named, &lex, None, false, None);
        assert!(typed.contains("<math><mi>U</mi></math>"));
        assert!(typed.contains("<msub><mi>d</mi><mo>·</mo></msub>"));
        assert!(!typed.contains(">metricDistance<"));

        let pos = parse_nodes(
            r#"[
              {"t":"math","c":[
                {"t":"fence","l":"⟨","r":"⟩","ref":"builtin#struct_agg","c":[
                  {"t":"var","v":"X"},
                  {"t":"sym","v":","},
                  {"t":"var","v":"R"}
                ]},
                {"t":"ref","kind":"struct","ref":"order/lattice#lattice","c":[{"t":"sym","v":"lattice"}]}
              ]}
            ]"#,
        );
        let html_pos = render_nodes(&pos, &RenderLexicon::default(), None, false, None);
        assert!(html_pos.contains("class=\"flx-struct-tuple\""));
        let idx_type = html_pos.find(">lattice<").unwrap();
        let idx_angle = html_pos.find(">⟨<").unwrap();
        assert!(idx_type < idx_angle, "struct type should precede angle brackets: {html_pos}");
    }

    #[test]
    fn resolves_derived_struct_and_datatype_citations() {
        let mut map = HashMap::new();
        map.insert(
            "pseudometric_space".to_string(),
            "topology/pseudometric#pseudometric_space".to_string(),
        );
        map.insert("group".to_string(), "algebra/group#group".to_string());
        map.insert(
            "propform".to_string(),
            "logic/propositional#propform".to_string(),
        );

        let nodes = parse_nodes(
            r#"[
              {"t":"cite","label":"pseudometric_spaceaggregateprojection_carrier"},
              {"t":"cite","label":"groupaggregateexact"},
              {"t":"cite","label":"groupshape"},
              {"t":"cite","label":"propform_propbot_intro"},
              {"t":"cite","label":"totally_unknown_ref"}
            ]"#,
        );
        let html = render_nodes(&nodes, &RenderLexicon::default(), None, false, Some(&map));
        assert!(html.contains("data-ref=\"topology/pseudometric#pseudometric_space\""));
        assert!(html.contains("·proj(carrier)"));
        assert!(html.contains("data-ref=\"algebra/group#group\""));
        assert!(html.contains("·exact"));
        assert!(html.contains("·shape"));
        assert!(html.contains("data-ref=\"logic/propositional#propform\""));
        assert!(html.contains("flx-cite-unresolved"));
    }

    #[test]
    fn renders_const_template_and_self_head_without_changing_other_calls() {
        let lex = RenderLexicon::parse("const\tRealField\t0\t<mi>ℝ</mi>\n");
        let usage = parse_nodes(
            r#"[
              {"t":"math","c":[
                {"t":"hint","cat":"const","m":"RealField","fallback":"RealField","ref":"real/field#real_field","a":[]}
              ]}
            ]"#,
        );
        let html = render_nodes(&usage, &lex, Some("m#d"), false, None);
        assert!(html.contains("<mi>ℝ</mi>"), "expected RealField template: {html}");
        assert!(html.contains("data-ref=\"real/field#real_field\""));
        assert!(html.contains("data-ref-kind=\"const\""));
        assert!(!html.contains("data-self-head"));

        let def_head = parse_nodes(
            r#"[
              {"t":"math","c":[
                {"t":"hint","cat":"const","m":"RealField","fallback":"RealField","ref":"real/field#real_field","head":true,"a":[]}
              ]}
            ]"#,
        );
        let head_html = render_nodes(&def_head, &lex, Some("real/field#real_field"), false, None);
        assert!(head_html.contains("<mi>ℝ</mi>"));
        assert!(head_html.contains("flx-self-head"));
        assert!(head_html.contains("data-self-head=\"true\""));

        // The same rule applies to a constant in function position.
        let graphifier = parse_nodes(
            r#"[
              {"t":"math","c":[
                {"t":"hint","cat":"const","m":"binaryGraphOnOp","fallback":"binaryGraphOnOp","ref":"set/logical-graph#logical_binary_graph_on","a":[]},
                {"t":"fence","l":"(","r":")","c":[{"t":"var","v":"X","vid":"v1"}]},
                {"t":"fence","l":"(","r":")","c":[{"t":"var","v":"R","vid":"v2"}]},
                {"t":"fence","l":"(","r":")","c":[
                  {"t":"sym","v":"λ","ref":"builtin#lambda"},
                  {"t":"var","v":"x","vid":"v3"},
                  {"t":"sym","v":","},
                  {"t":"var","v":"y","vid":"v4"},
                  {"t":"sym","v":":","ref":"builtin#type_ann"},
                  {"t":"type","v":"Set"},
                  {"t":"sym","v":"."},
                  {"t":"var","v":"x","vid":"v3"}
                ]}
              ]}
            ]"#,
        );
        let g_html = render_nodes(&graphifier, &lex, Some("m#g"), false, None);
        assert!(g_html.contains("binaryGraphOnOp"));
        assert!(g_html.contains("data-ref=\"set/logical-graph#logical_binary_graph_on\""));
        assert!(g_html.contains(">λ<") && !g_html.contains(">↦<"));
        assert!(g_html.contains("data-var=\"m#g::v3\""));
    }

    #[test]
    fn v2_english_preserves_word_links_and_nested_mathematics() {
        let lex = RenderLexicon::parse(
            "adj\tcomparable\t2\t<x1/><mo>∈</mo><x2/>\n\
             operator\tcomparable\t0\t<mi>WRONG</mi>\n\
             operator\tpair\t2\t<mo>⟨</mo><x1/><mo>,</mo><x2/><mo>⟩</mo>\n",
        );
        let nodes = parse_nodes(r##"[
            {"t":"phrase","cat":"adj","m":"comparable","ref":"m#comparable","head":true,"c":[
                {"t":"math","c":[{"t":"var","v":"x","vid":"v1"}]},
                {"t":"txt","v":" is "},
                {"t":"ref","kind":"adj","ref":"m#comparable","head":true,
                 "c":[{"t":"txt","v":"comparable with"}]},
                {"t":"math","c":[{"t":"math_hint","cat":"operator","m":"pair","ref":"m#pair",
                 "a":[[{"t":"var","v":"x","vid":"v1"}],[{"t":"var","v":"y","vid":"v2"}]]}]}
            ]}
        ]"##);
        let html = render_nodes(&nodes, &lex, Some("m#comparable"), false, None);
        assert!(html.contains("comparable with") && html.contains("⟨"), "{html}");
        assert!(!html.contains("WRONG") && !html.contains("∈"));
        assert!(html.contains("data-ref=\"m#comparable\""));
        assert!(html.contains("data-self-head=\"true\""));
        assert!(html.contains("data-ref=\"m#pair\""));
        assert_eq!(html.matches("data-var=\"m#comparable::v1\"").count(), 2);
        assert_eq!(html.matches("data-var=\"m#comparable::v2\"").count(), 1);
    }

    #[test]
    fn literal_membership_is_independent_of_the_module_path() {
        let lex = RenderLexicon::parse("");
        let input = r##"[{"t":"var","v":"i"},{"t":"sym","ref":"builtin#elem","v":"∈"},{"t":"num","v":"3"}]"##;
        let show = |s: &str, id| render_nodes(&parse_nodes(s), &lex, Some(id), true, None);
        let html = show(input, "analysis/test#t");
        assert!(html.contains(">3</mn>") && !html.contains("<mo>{</mo>"), "{html}");
        assert_eq!(html, show(input, "papers/test#t"));
        assert!(!show(input, "set/example#t").contains("<mo>{</mo>"));
        let longer = input.replace(']', r#", {"t":"sym","v":"×"},{"t":"num","v":"3"}]"#);
        assert!(!show(&longer, "analysis/test#t").contains("<mo>{</mo>"));
    }

    #[test]
    fn explicit_domains_are_kept_even_when_both_sides_match() {
        let lex = RenderLexicon::parse("operator\treal_vectors\t1\t<msup><mi>ℝ</mi><x1/></msup>\noperator\ttest_domain\t2\t<x2/><mo>⊆</mo><msup><mi>ℝ</mi><x1/></msup>\n");
        let input = r##"[{"t":"math_hint","cat":"operator","m":"test_domain","ref":"analysis/example#test_domain","a":[
            [{"t":"num","v":"3"}],[{"t":"math_hint","cat":"operator","m":"real_vectors","ref":"euclidean/real-coordinate-space#real_vectors","a":[[{"t":"num","v":"3"}]]}]
        ]}]"##;
        let show = |s: &str| render_nodes(&parse_nodes(s), &lex, Some("analysis/example#t"), true, None);
        let html = show(input);
        assert_eq!(html.matches("<mi>ℝ</mi>").count(), 2, "{html}");
        assert!(html.contains('⊆'));
        assert!(show(&input.replacen("\"3\"", "\"2\"", 1)).contains('⊆'));
        assert!(html.contains("data-ref=\"euclidean/real-coordinate-space#real_vectors\""));
    }

    #[test]
    fn partial_derivative_distinguishes_the_axis_from_the_space() {
        let input = r##"[{"t":"phrase","ref":"analysis/multivariable/partial-derivative#has_partial_derivative","c":[
            {"t":"ref","kind":"verb","ref":"analysis/multivariable/partial-derivative#has_partial_derivative","c":[{"t":"txt","v":"in coordinate"}]},
            {"t":"txt","v":" "},{"t":"math","c":[{"t":"num","v":"3"}]},{"t":"txt","v":" "},
            {"t":"ref","kind":"verb","ref":"analysis/multivariable/partial-derivative#has_partial_derivative","c":[{"t":"txt","v":"of"}]},
            {"t":"txt","v":" "},{"t":"math","c":[{"t":"num","v":"4"}]}
        ]}]"##;
        let html = render_nodes(&parse_nodes(input), &RenderLexicon::default(), None, false, None);
        assert!(html.contains("in coordinate</span>") && html.contains("of</span>"), "{html}");
        assert!(html.contains(">3</mn>") && html.contains(">4</mn>"), "{html}");
        assert!(!html.contains("<msub>") && !html.contains("ℝ"));
    }

    #[test]
    fn phrases_keep_words_and_links_without_an_inferred_ambient_space() {
        let lex = RenderLexicon::parse("");
        let input = r##"[{"t":"phrase","ref":"analysis/pde/orthogonal-symmetry#real_field_spherical_symmetry","c":[
            {"t":"ref","kind":"adj","ref":"analysis/pde/orthogonal-symmetry#real_field_spherical_symmetry",
             "c":[{"t":"txt","v":"spherically symmetric in coordinates"}]},
            {"t":"txt","v":" "},{"t":"math","c":[{"t":"var","v":"I","vid":"v1"}]}
        ]}]"##;
        let show = |s: &str| render_nodes(&parse_nodes(s), &lex, Some("m#sym"), false, None);
        let html = show(input);
        assert!(html.contains("spherically symmetric in coordinates</span>"), "{html}");
        assert!(html.contains("data-var=\"m#sym::v1\"") && html.contains("data-ref-kind=\"adj\""));
        let other = show(&input.replace("real_field_spherical_symmetry", "other"));
        assert!(other.contains("in coordinates") && !other.contains('ℝ'));
        assert!(show(&input.replace("in coordinates", "in coordinate")).contains("in coordinate"));
        let math = render_nodes(&parse_nodes(input), &lex, Some("m#sym"), true, None);
        assert!(!math.contains("<math>") && math.contains("in coordinates"), "{math}");
    }

    #[test]
    fn spatial_evolution_keeps_conjunctions_between_coefficients() {
        let lex = RenderLexicon::parse("");
        let input = r##"[{"t":"phrase","ref":"analysis/pde/evolution#sh_spatial_evolution","c":[
            {"t":"math","c":[{"t":"var","v":"A","vid":"v1"}]},
            {"t":"txt","v":" "},{"t":"ref","ref":"analysis/pde/evolution#sh_spatial_evolution","c":[{"t":"txt","v":"and"}]},
            {"t":"txt","v":" "},{"t":"math","c":[{"t":"var","v":"F","vid":"v2"}]},
            {"t":"txt","v":" "},{"t":"ref","ref":"analysis/pde/evolution#sh_spatial_evolution","c":[{"t":"txt","v":"in coordinates"}]},
            {"t":"txt","v":" "},{"t":"math","c":[{"t":"var","v":"I","vid":"v3"}]},
            {"t":"txt","v":" "},{"t":"ref","ref":"analysis/pde/evolution#sh_spatial_evolution","c":[{"t":"txt","v":"and"}]},
            {"t":"txt","v":" "},{"t":"math","c":[{"t":"var","v":"J","vid":"v4"}]}
        ]}]"##;
        let html = render_nodes(&parse_nodes(input), &lex, Some("m#law"), false, None);
        assert_eq!(html.matches("in coordinates").count(), 1, "{html}");
        assert_eq!(html.matches(">and</span>").count(), 2, "{html}");
    }

    #[test]
    fn repeated_domains_and_time_indices_keep_their_original_words() {
        let lex = RenderLexicon::parse("");
        let input = r##"[{"t":"phrase","ref":"analysis/pde/conservation-law#classical_scalar_conservation_law","c":[
            {"t":"math","c":[{"t":"math_hint","ref":"function#funs","a":[
                [{"t":"var","v":"I","vid":"v1","role":"bound"}],
                [{"t":"math_hint","ref":"surreal/real#surreal_reals","fallback":"real"}]]}]},
            {"t":"txt","v":" "},{"t":"ref","ref":"analysis/pde/conservation-law#classical_scalar_conservation_law","c":[{"t":"txt","v":"in coordinates"}]},
            {"t":"txt","v":" "},{"t":"math","c":[{"t":"var","v":"I","vid":"v1"}]},
            {"t":"txt","v":" "},{"t":"ref","ref":"analysis/pde/conservation-law#classical_scalar_conservation_law","c":[{"t":"txt","v":"with time"}]},
            {"t":"txt","v":" "},{"t":"math","c":[{"t":"var","v":"k","vid":"v2"}]}
        ]}]"##;
        let show = |s: &str| render_nodes(&parse_nodes(s), &lex, Some("m#law"), false, None);
        let html = show(input);
        assert!(html.contains("with time") && html.contains("in coordinates"), "{html}");
        assert_eq!(html.matches("m#law::v1").count(), 2, "{html}");
        assert!(html.contains("m#law::v2") && !html.contains("<msup>"));
    }

    #[test]
    fn support_is_a_joint_assertion_and_negation_keeps_its_scope() {
        let lex = RenderLexicon::parse("");
        let input = r##"[{"t":"phrase","ref":"analysis/pde/field-ball-support#real_fields_supported_in_ball","neg":false,"c":[
            {"t":"ref","ref":"analysis/pde/field-ball-support#real_fields_supported_in_ball","c":[{"t":"txt","v":"vanishes with"}]},
            {"t":"txt","v":" "},{"t":"math","c":[{"t":"var","v":"v"}]},{"t":"txt","v":" "},
            {"t":"ref","ref":"analysis/pde/field-ball-support#real_fields_supported_in_ball","c":[{"t":"txt","v":"outside the closed ball of radius"}]},
            {"t":"txt","v":" "},{"t":"math","c":[{"t":"var","v":"r"}]},{"t":"txt","v":" "},
            {"t":"ref","ref":"analysis/pde/field-ball-support#real_fields_supported_in_ball","c":[{"t":"txt","v":"in coordinates"}]},
            {"t":"txt","v":" "},{"t":"math","c":[{"t":"num","v":"3"}]}
        ]}]"##;
        let show = |s: &str| render_nodes(&parse_nodes(s), &lex, None, false, None);
        let html = show(input);
        assert!(html.contains("vanishes with") && html.contains("in coordinates"), "{html}");
        assert!(!show(&input.replace("false", "true")).contains("both vanish"));
    }

    #[test]
    fn v2_negated_predicate_never_loses_its_sign() {
        let nodes = parse_nodes(r#"[{"t":"math_hint","cat":"predicate","m":"same","neg":true,
            "a":[[{"t":"var","v":"x"}],[{"t":"var","v":"y"}]]}]"#);
        let tpl = "predicate\tsame\t2\t<x1/><mo>=</mo><x2/>\n";
        for rules in ["", tpl] {
            let html = render_nodes(&nodes, &RenderLexicon::parse(rules), None, false, None);
            assert_eq!(html.matches("<mo>¬</mo>").count(), 1, "{html}");
        }
        let neg = RenderLexicon::parse("predicate_neg\tsame\t2\t<x1/><mo>≠</mo><x2/>\n");
        let html = render_nodes(&nodes, &neg, None, false, None);
        assert!(html.contains('≠') && !html.contains('¬'));
    }

    #[test]
    fn renders_verb_positive_negated_fallback_explicit_neg_and_plural() {
        let lex = RenderLexicon::parse(
            "verb\tcomplex_has_circle_integral\t4\t<msub><mo>∮</mo><mrow><mo>|</mo><mi>ζ</mi><mo>-</mo><x3/><mo>|</mo><mo>=</mo><x4/></mrow></msub><x1/><mo>=</mo><x2/>\n\
             verb_neg\tdivides\t2\t<x1/><mo>∤</mo><x2/>\n",
        );

        // Legacy verbs retain English even with a matching complete template.
        let pos = parse_nodes(
            r#"[
              {"t":"hint","cat":"verb","m":"complex_has_circle_integral","fallback":"","prose":true,
               "ref":"analysis/complex#complex_has_circle_integral",
               "a":[[{"t":"var","v":"f","vid":"v1"}],[{"t":"var","v":"z","vid":"v2"}],[{"t":"var","v":"a","vid":"v3"}],[{"t":"var","v":"s","vid":"v4"}]],
               "fb":[{"t":"math","c":[{"t":"var","v":"f","vid":"v1"}]},{"t":"txt","v":" has integral "},{"t":"math","c":[{"t":"var","v":"z","vid":"v2"}]}]}
            ]"#,
        );
        let pos_html = render_nodes(&pos, &lex, Some("m#thm"), false, None);
        assert!(pos_html.contains("has integral"));
        assert!(!pos_html.contains("∮"));
        assert!(pos_html.contains("data-var=\"m#thm::v1\""));
        assert!(pos_html.contains("data-var=\"m#thm::v2\""));

        // Negated verb WITHOUT verb_neg -> MUST fall back to natural English, NEVER "does not ∮"
        let neg_fb = parse_nodes(
            r#"[
              {"t":"hint","cat":"verb","m":"complex_has_circle_integral","fallback":"","prose":true,"neg":true,
               "ref":"analysis/complex#complex_has_circle_integral",
               "a":[[{"t":"var","v":"f","vid":"v1"}],[{"t":"var","v":"z","vid":"v2"}],[{"t":"var","v":"a","vid":"v3"}],[{"t":"var","v":"s","vid":"v4"}]],
               "fb":[
                 {"t":"math","c":[{"t":"var","v":"f","vid":"v1"}]},
                 {"t":"txt","v":" does not "},
                 {"t":"ref","kind":"verb","ref":"analysis/complex#complex_has_circle_integral","c":[{"t":"txt","v":"have integral"}]}
               ]}
            ]"#,
        );
        let neg_fb_html = render_nodes(&neg_fb, &lex, Some("m#thm"), false, None);
        assert!(!neg_fb_html.contains("∮"), "negated verb without verb_neg must not use positive template: {neg_fb_html}");
        assert!(!neg_fb_html.starts_with("<math class=\"flx-math\">"), "prose fallback must not be wrapped in math: {neg_fb_html}");
        assert!(neg_fb_html.contains("does not"));
        assert!(neg_fb_html.contains("have integral"));
        assert!(neg_fb_html.contains("data-var=\"m#thm::v1\""));

        // Negative templates cannot replace English either.
        let neg_tpl = parse_nodes(
            r#"[
              {"t":"hint","cat":"verb","m":"divides","fallback":"","prose":true,"neg":true,
               "ref":"int/div#divides",
               "a":[[{"t":"var","v":"a","vid":"v1"}],[{"t":"var","v":"b","vid":"v2"}]],
               "fb":[{"t":"txt","v":"a does not divide b"}]}
            ]"#,
        );
        let neg_tpl_html = render_nodes(&neg_tpl, &lex, Some("m#div"), false, None);
        assert_eq!(neg_tpl_html, "a does not divide b");

        // Plural verb -> MUST fall back to natural English
        let plural = parse_nodes(
            r#"[
              {"t":"hint","cat":"verb","m":"complex_has_circle_integral","fallback":"","prose":true,"plural":true,
               "ref":"analysis/complex#complex_has_circle_integral",
               "a":[[{"t":"var","v":"f","vid":"v1"}],[{"t":"var","v":"z","vid":"v2"}],[{"t":"var","v":"a","vid":"v3"}],[{"t":"var","v":"s","vid":"v4"}]],
               "fb":[{"t":"math","c":[{"t":"var","v":"f","vid":"v1"}]},{"t":"txt","v":", "},{"t":"math","c":[{"t":"var","v":"g","vid":"v5"}]},{"t":"txt","v":" have integral"}]}
            ]"#,
        );
        let plural_html = render_nodes(&plural, &lex, Some("m#pl"), false, None);
        assert!(!plural_html.contains("∮"), "plural must fall back to English: {plural_html}");
        assert!(plural_html.contains("have integral"));
        assert!(plural_html.contains("data-var=\"m#pl::v5\""));
    }

    #[test]
    fn legacy_nested_phrase_ignores_zero_arg_aliases() {
        let lex = RenderLexicon::parse("phrase\tteezero\t0\t<msub><mi>T</mi><mn>0</mn></msub>\n");

        // `$X$ is \teezero` (outer 1-arg adj falls back to fb containing 0-arg adj -> phrase)
        let pos = parse_nodes(
            r#"[
              {"t":"hint","cat":"adj","m":"teezero","fallback":"","prose":true,"ref":"topology/sep#teezero",
               "a":[[{"t":"var","v":"X","vid":"v1"}]],
               "fb":[
                 {"t":"math","c":[{"t":"var","v":"X","vid":"v1"}]},
                 {"t":"txt","v":" is "},
                 {"t":"hint","cat":"adj","m":"teezero","fallback":"","prose":true,"ref":"topology/sep#teezero","a":[],
                  "fb":[{"t":"ref","kind":"adj","ref":"topology/sep#teezero","c":[{"t":"txt","v":"T0"}]}]}
               ]}
            ]"#,
        );
        let pos_html = render_nodes(&pos, &lex, Some("m#t0"), false, None);
        assert!(pos_html.contains("T0"), "{pos_html}");
        assert!(!pos_html.contains("<msub>"));
        assert!(pos_html.contains("data-ref=\"topology/sep#teezero\""));
        assert!(pos_html.contains("data-var=\"m#t0::v1\""));

        // Direct negated 0-arg adj MUST NOT match positive `phrase`
        let direct_neg = parse_nodes(
            r#"[
              {"t":"hint","cat":"adj","m":"teezero","fallback":"","prose":true,"neg":true,"ref":"topology/sep#teezero","a":[],
               "fb":[{"t":"txt","v":"not T0"}]}
            ]"#,
        );
        let direct_neg_html = render_nodes(&direct_neg, &lex, Some("m#t0"), false, None);
        assert!(!direct_neg_html.contains("<msub>"));
        assert_eq!(direct_neg_html, "not T0");
    }

    #[test]
    fn associative_prose_preserves_mixed_and_quantified_scopes() {
        let make = |op: &str, before: &str| parse_nodes(&format!(r#"[
            {{"t":"txt","v":"("}}, {before}
            {{"t":"txt","v":"A"}}, {{"t":"kw","ref":"builtin#and","v":"and"}},
            {{"t":"txt","v":"B"}}, {{"t":"txt","v":")"}}, {{"t":"txt","v":" "}},
            {{"t":"kw","ref":"builtin#{op}","v":"{op}"}}, {{"t":"txt","v":"C"}}
        ]"#));
        assert_eq!(associative_fences(&make("and", "")).iter().filter(|b| **b).count(), 2);
        assert!(!associative_fences(&make("or", "")).contains(&true));
        let quantified = make("and", r#"{"t":"kw","v":"for all","ref":"builtin#forall"},"#);
        assert!(!associative_fences(&quantified).contains(&true));
        let mut neg = make("and", "");
        neg.insert(0, parse_json(r#"{"t":"kw","v":"not","ref":"builtin#not"}"#).unwrap());
        assert!(!associative_fences(&neg).contains(&true));
    }

    #[test]
    fn definition_uses_standard_notation_and_discloses_implicit_parameters() {
        let lex = RenderLexicon::parse(
            "operator\tslot_omitting\t3\t<mo>⟨</mo><x2/><mo>,</mo><x3/><mo>⟩</mo>\n\
             verb\tcomplete_verb\t2\t<x1/><mo>⋈</mo><x2/>\n\
             verb\tincomplete_verb\t3\t<x2/><mo>⋈</mo><x3/>\n",
        );

        // Usage site (head=false) MAY use slot-omitting template
        let op_use = parse_nodes(
            r#"[
              {"t":"math","c":[
                {"t":"hint","cat":"operator","m":"slot_omitting","fallback":"Pair","ref":"m#pair",
                 "a":[[{"t":"var","v":"I","vid":"v1"}],[{"t":"var","v":"g","vid":"v2"}],[{"t":"var","v":"x","vid":"v3"}]]}
              ]}
            ]"#,
        );
        let use_html = render_nodes(&op_use, &lex, Some("m#u"), false, None);
        assert!(use_html.contains("⟨"), "{use_html}");
        assert!(!use_html.contains("m#u::v1"), "usage omits index slot as intended");

        // The formula is unchanged and the hidden index is printed after it.
        let op_head = parse_nodes(
            r#"[
              {"t":"math","c":[
                {"t":"hint","cat":"operator","m":"slot_omitting","fallback":"Pair","ref":"m#pair","head":true,
                 "a":[[{"t":"var","v":"I","vid":"v1"}],[{"t":"var","v":"g","vid":"v2"}],[{"t":"var","v":"x","vid":"v3"}]]}
              ]}
            ]"#,
        );
        let op_head_html = render_nodes(&op_head, &lex, Some("m#pair"), false, None);
        assert!(op_head_html.contains("⟨"), "{op_head_html}");
        assert!(!op_head_html.contains(">Pair<"));
        assert!(op_head_html.contains("Implicit parameter <math>"));
        assert!(!use_html.contains("Implicit parameter"));
        assert!(op_head_html.find("⟩").unwrap() < op_head_html.find("m#pair::v1").unwrap());
        assert!(op_head_html.contains("data-var=\"m#pair::v1\""));
        assert!(op_head_html.contains("data-var=\"m#pair::v2\""));
        assert!(op_head_html.contains("data-var=\"m#pair::v3\""));
        assert!(op_head_html.contains("data-self-head=\"true\""));

        // Even a complete verb template must leave the wording alone.
        let verb_complete = parse_nodes(
            r#"[
              {"t":"hint","cat":"verb","m":"complete_verb","fallback":"","prose":true,"head":true,"ref":"m#v",
               "a":[[{"t":"var","v":"x","vid":"v1"}],[{"t":"var","v":"y","vid":"v2"}]],
               "fb":[{"t":"txt","v":"x meets y"}]}
            ]"#,
        );
        let vc_html = render_nodes(&verb_complete, &lex, Some("m#v"), false, None);
        assert_eq!(vc_html, "x meets y");

        // Definiendum head with slot-omitting verb template -> falls back to prose fb so all vars appear
        let verb_incomplete = parse_nodes(
            r#"[
              {"t":"hint","cat":"verb","m":"incomplete_verb","fallback":"","prose":true,"head":true,"ref":"m#vi",
               "a":[[{"t":"var","v":"I","vid":"v1"}],[{"t":"var","v":"x","vid":"v2"}],[{"t":"var","v":"y","vid":"v3"}]],
               "fb":[{"t":"math","c":[{"t":"var","v":"x","vid":"v2"}]},{"t":"txt","v":" meets "},{"t":"math","c":[{"t":"var","v":"y","vid":"v3"}]},{"t":"txt","v":" over "},{"t":"math","c":[{"t":"var","v":"I","vid":"v1"}]}]}
            ]"#,
        );
        let vi_html = render_nodes(&verb_incomplete, &lex, Some("m#vi"), false, None);
        assert!(!vi_html.contains("<mo>⋈</mo>"), "incomplete head template must fall back: {vi_html}");
        assert!(vi_html.contains("data-var=\"m#vi::v1\""));
        assert!(vi_html.contains("meets"));
    }

    #[test]
    fn preserves_negated_relations_and_flat_math_nesting() {
        let lex = RenderLexicon::parse("relation\tsubseteq\t0\t<mo>⊆</mo>\n");
        let neg_rel = parse_nodes(
            r#"[
              {"t":"math","c":[
                {"t":"var","v":"A","vid":"v1"},
                {"t":"hint","cat":"relation","m":"subseteq","fallback":"⊆","ref":"set#subseteq","neg":true,"a":[]},
                {"t":"var","v":"B","vid":"v2"}
              ]}
            ]"#,
        );
        let rel_html = render_nodes(&neg_rel, &lex, Some("m#r"), false, None);
        assert!(rel_html.contains("<mo>¬</mo>") && rel_html.contains("<mo>⊆</mo>"), "{rel_html}");
        let explicit = RenderLexicon::parse("relation_neg\tsubseteq\t0\t<mo>⊈</mo>\n");
        let explicit_html = render_nodes(&neg_rel, &explicit, Some("m#r"), false, None);
        assert!(explicit_html.contains("<mo>⊈</mo>") && !explicit_html.contains('¬'));
        assert!(rel_html.contains("data-ref=\"set#subseteq\""));

        // A prose Hint nested inside a math context must NOT emit nested <math> or <span>
        let nested = parse_nodes(
            r#"[
              {"t":"math","c":[
                {"t":"hint","cat":"noun","m":"unmatched_fun","fallback":"","prose":true,"ref":"m#f","a":[],
                 "fb":[{"t":"ref","kind":"fun","ref":"m#f","c":[{"t":"txt","v":"the limit"}]}]}
              ]}
            ]"#,
        );
        let nested_html = render_nodes(&nested, &lex, Some("m#n"), false, None);
        assert_eq!(nested_html.matches("<math").count(), 1, "must not nest <math>: {nested_html}");
        assert!(!nested_html.contains("<span"), "must not emit HTML span inside math: {nested_html}");
        assert!(nested_html.contains("<mtext>the limit</mtext>"));
    }
}
