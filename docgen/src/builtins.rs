//! Built-in reference cards (`builtin#*`) for HOTG primitives, logical
//! connectives, quantifiers, types, set-builder syntax, and ForTheL proof rules
//! so every formal word and symbol can be hovered and recursively inspected.

use std::collections::HashSet;

#[derive(Debug, Clone)]
pub struct BuiltinEntry {
    pub id: &'static str,
    pub marker: &'static str,
    pub kind: &'static str,
    pub slug: &'static str,
    pub title: &'static str,
    pub stmt_html: String,
    pub refs: Vec<String>,
}

fn opt_chip(present: &HashSet<String>, id: &str, label: &str) -> String {
    if present.contains(id) {
        format!(
            "<span class=\"flx-ref flx-cite\" data-ref=\"{id}\" data-ref-kind=\"cite\" tabindex=\"0\"><code>{label}</code></span>"
        )
    } else {
        format!("<code>{label}</code>")
    }
}

fn collect_present(present: &HashSet<String>, candidates: &[&str]) -> Vec<String> {
    candidates
        .iter()
        .filter(|id| present.contains(**id) || id.starts_with("builtin#"))
        .map(|s| (*s).to_string())
        .collect()
}

pub fn build_builtin_entries(present_decls: &HashSet<String>) -> Vec<BuiltinEntry> {
    let setext = opt_chip(present_decls, "prelude#setext", "setext");
    let emptyset = opt_chip(present_decls, "prelude#emptyset", "emptyset");
    let pow_iff = opt_chip(present_decls, "prelude#pow_iff", "pow_iff");
    let unions_iff = opt_chip(present_decls, "prelude#unions_iff", "unions_iff");
    let choice_member = opt_chip(present_decls, "prelude#choice_member", "choice_member");
    let repl_closed = opt_chip(
        present_decls,
        "prelude#universe_replacement_closed",
        "universe_replacement_closed",
    );
    let univ_contains = opt_chip(
        present_decls,
        "prelude#universe_contains",
        "universe_contains",
    );
    let lfp_fixed = opt_chip(present_decls, "prelude#lfp_fixed", "lfp_fixed");
    let lfp_induct = opt_chip(present_decls, "prelude#lfp_induct", "lfp_induct");
    let cons_ref = opt_chip(present_decls, "set#cons", "cons");

    let bref = |id: &str, text: &str| {
        format!(
            "<span class=\"flx-ref flx-ref-phrase\" data-ref=\"{id}\" data-ref-kind=\"builtin\" tabindex=\"0\">{text}</span>"
        )
    };

    vec![
        BuiltinEntry {
            id: "builtin#elem",
            marker: "∈",
            kind: "Primitive",
            slug: "axiom",
            title: "Set membership",
            stmt_html: format!(
                "Primitive binary relation <math><mi>x</mi><mo>∈</mo><mi>A</mi></math> of Higher-Order Tarski–Grothendieck (HOTG) set theory (“<math><mi>x</mi></math> is an element of <math><mi>A</mi></math>”). Governed by {setext}, {emptyset}, {pow_iff}, {unions_iff}, and {}.",
                bref("builtin#sep", "separation")
            ),
            refs: collect_present(
                present_decls,
                &[
                    "prelude#setext",
                    "prelude#emptyset",
                    "prelude#pow_iff",
                    "prelude#unions_iff",
                    "builtin#sep",
                ],
            ),
        },
        BuiltinEntry {
            id: "builtin#notin",
            marker: "∉",
            kind: "Primitive",
            slug: "axiom",
            title: "Non-membership",
            stmt_html: format!(
                "<math><mi>x</mi><mo>∉</mo><mi>A</mi></math> stands for {} <math><mo>(</mo><mi>x</mi></math> {} <math><mi>A</mi><mo>)</mo></math>.",
                bref("builtin#not", "¬"),
                bref("builtin#elem", "∈")
            ),
            refs: vec!["builtin#not".into(), "builtin#elem".into()],
        },
        BuiltinEntry {
            id: "builtin#eq",
            marker: "=",
            kind: "Primitive",
            slug: "axiom",
            title: "Equality",
            stmt_html: format!(
                "Logical equality <math><mi>a</mi><mo>=</mo><mi>b</mi></math> (reflexive, symmetric, transitive, Leibniz substitutive). For {}, equality is characterized by {setext}: two sets are equal {} they have the same elements.",
                bref("builtin#set", "sets"),
                bref("builtin#iff", "iff")
            ),
            refs: collect_present(present_decls, &["prelude#setext", "builtin#set", "builtin#iff"]),
        },
        BuiltinEntry {
            id: "builtin#neq",
            marker: "≠",
            kind: "Primitive",
            slug: "axiom",
            title: "Disequality",
            stmt_html: format!(
                "<math><mi>a</mi><mo>≠</mo><mi>b</mi></math> stands for {} <math><mo>(</mo><mi>a</mi></math> {} <math><mi>b</mi><mo>)</mo></math>.",
                bref("builtin#not", "¬"),
                bref("builtin#eq", "=")
            ),
            refs: vec!["builtin#not".into(), "builtin#eq".into()],
        },
        BuiltinEntry {
            id: "builtin#set",
            marker: "Set",
            kind: "Core type",
            slug: "structure",
            title: "Universe of sets",
            stmt_html: format!(
                "The primitive first-order type of sets in HOTG. Every ordinary mathematical individual is a term of type <code>Set</code>, related by {} and {} ({setext}, {univ_contains}).",
                bref("builtin#elem", "membership (∈)"),
                bref("builtin#eq", "equality (=)")
            ),
            refs: collect_present(
                present_decls,
                &["builtin#elem", "builtin#eq", "prelude#setext", "prelude#universe_contains"],
            ),
        },
        BuiltinEntry {
            id: "builtin#prop",
            marker: "Prop",
            kind: "Core type",
            slug: "structure",
            title: "Type of propositions",
            stmt_html: format!(
                "The primitive type of classical logical propositions, closed under {}, {}, {}, {}, {}, {}, and {}.",
                bref("builtin#and", "∧"),
                bref("builtin#or", "∨"),
                bref("builtin#implies", "⇒"),
                bref("builtin#iff", "⇔"),
                bref("builtin#not", "¬"),
                bref("builtin#forall", "∀"),
                bref("builtin#exists", "∃"),
            ),
            refs: vec![
                "builtin#and".into(),
                "builtin#or".into(),
                "builtin#implies".into(),
                "builtin#iff".into(),
                "builtin#not".into(),
                "builtin#forall".into(),
                "builtin#exists".into(),
            ],
        },
        BuiltinEntry {
            id: "builtin#arrow",
            marker: "→",
            kind: "Core type",
            slug: "structure",
            title: "Function type",
            stmt_html: format!(
                "Higher-order arrow type <math><mi>A</mi><mo>→</mo><mi>B</mi></math> mapping terms of type <math><mi>A</mi></math> to terms of type <math><mi>B</mi></math> (distinct from first-order set-theoretic function graphs in {}).",
                bref("builtin#set", "Set")
            ),
            refs: vec!["builtin#set".into(), "builtin#lambda".into()],
        },
        BuiltinEntry {
            id: "builtin#type_ann",
            marker: ":",
            kind: "Syntax",
            slug: "other",
            title: "Type / domain annotation",
            stmt_html: format!(
                "Asserts the core type of a binder or constant (such as {} or {}), or denotes set-theoretic map typing <math><mi>f</mi><mo>:</mo><mi>A</mi><mo>→</mo><mi>B</mi></math>.",
                bref("builtin#set", "Set"),
                bref("builtin#prop", "Prop")
            ),
            refs: vec!["builtin#set".into(), "builtin#prop".into(), "builtin#arrow".into()],
        },
        BuiltinEntry {
            id: "builtin#pred",
            marker: "is",
            kind: "Syntax",
            slug: "other",
            title: "ForTheL predication copula",
            stmt_html: "ForTheL copula applying a predicate, noun, adjective, or structure classifier to its subject argument(s).".to_string(),
            refs: vec![],
        },
        BuiltinEntry {
            id: "builtin#const",
            marker: "const",
            kind: "Constant",
            slug: "axiom",
            title: "Typed constant",
            stmt_html: "Declared typed constant symbol in the active module scope.".to_string(),
            refs: vec![],
        },
        BuiltinEntry {
            id: "builtin#and",
            marker: "∧",
            kind: "Connective",
            slug: "definition",
            title: "Logical conjunction (and)",
            stmt_html: format!(
                "<math><mi>P</mi><mo>∧</mo><mi>Q</mi></math> holds in {} when both <math><mi>P</mi></math> and <math><mi>Q</mi></math> hold.",
                bref("builtin#prop", "Prop")
            ),
            refs: vec!["builtin#prop".into()],
        },
        BuiltinEntry {
            id: "builtin#or",
            marker: "∨",
            kind: "Connective",
            slug: "definition",
            title: "Logical disjunction (or)",
            stmt_html: format!(
                "<math><mi>P</mi><mo>∨</mo><mi>Q</mi></math> holds in {} when at least one of <math><mi>P</mi></math> or <math><mi>Q</mi></math> holds (inclusive disjunction).",
                bref("builtin#prop", "Prop")
            ),
            refs: vec!["builtin#prop".into()],
        },
        BuiltinEntry {
            id: "builtin#implies",
            marker: "⇒",
            kind: "Connective",
            slug: "definition",
            title: "Logical implication (if … then / Suppose … Then)",
            stmt_html: format!(
                "<math><mi>P</mi><mo>⇒</mo><mi>Q</mi></math> holds in {} when <math><mi>Q</mi></math> follows under the hypothesis <math><mi>P</mi></math>. In ForTheL declarations, <code>Suppose P. Then Q.</code> elaborates to implication.",
                bref("builtin#prop", "Prop")
            ),
            refs: vec!["builtin#prop".into(), "builtin#assume".into()],
        },
        BuiltinEntry {
            id: "builtin#iff",
            marker: "⇔",
            kind: "Connective",
            slug: "definition",
            title: "Biconditional (if and only if)",
            stmt_html: format!(
                "<math><mi>P</mi><mo>⇔</mo><mi>Q</mi></math> stands for <math><mo>(</mo><mi>P</mi></math> {} <math><mi>Q</mi><mo>)</mo></math> {} <math><mo>(</mo><mi>Q</mi></math> {} <math><mi>P</mi><mo>)</mo></math>. In definitions, introduces the defining equivalence.",
                bref("builtin#implies", "⇒"),
                bref("builtin#and", "∧"),
                bref("builtin#implies", "⇒"),
            ),
            refs: vec!["builtin#implies".into(), "builtin#and".into()],
        },
        BuiltinEntry {
            id: "builtin#stands_for",
            marker: "≔",
            kind: "Syntax",
            slug: "abbreviation",
            title: "Transparent abbreviation (stands for)",
            stmt_html: "Marks a transparent ForTheL abbreviation: unlike an opaque definition, the checker expands the notation directly to its body during elaboration without introducing a new global object.".to_string(),
            refs: vec!["builtin#iff".into()],
        },
        BuiltinEntry {
            id: "builtin#not",
            marker: "¬",
            kind: "Connective",
            slug: "definition",
            title: "Logical negation (not)",
            stmt_html: format!(
                "<math><mo>¬</mo><mi>P</mi></math> stands for <math><mi>P</mi></math> {} {} (classical negation: <math><mo>¬</mo><mo>¬</mo><mi>P</mi></math> {} <math><mi>P</mi></math>).",
                bref("builtin#implies", "⇒"),
                bref("builtin#bot", "⊥"),
                bref("builtin#iff", "⇔")
            ),
            refs: vec!["builtin#implies".into(), "builtin#bot".into(), "builtin#iff".into()],
        },
        BuiltinEntry {
            id: "builtin#xor",
            marker: "⊕",
            kind: "Connective",
            slug: "definition",
            title: "Exclusive disjunction (xor)",
            stmt_html: format!(
                "<math><mi>P</mi><mo>⊕</mo><mi>Q</mi></math> holds when exactly one of <math><mi>P</mi></math>, <math><mi>Q</mi></math> holds: {} <math><mo>(</mo><mi>P</mi></math> {} <math><mi>Q</mi><mo>)</mo></math>.",
                bref("builtin#not", "¬"),
                bref("builtin#iff", "⇔")
            ),
            refs: vec!["builtin#not".into(), "builtin#iff".into()],
        },
        BuiltinEntry {
            id: "builtin#nor",
            marker: "↓",
            kind: "Connective",
            slug: "definition",
            title: "Negated disjunction (nor)",
            stmt_html: format!(
                "<math><mi>P</mi><mo>↓</mo><mi>Q</mi></math> stands for {} <math><mo>(</mo><mi>P</mi></math> {} <math><mi>Q</mi><mo>)</mo></math>.",
                bref("builtin#not", "¬"),
                bref("builtin#or", "∨")
            ),
            refs: vec!["builtin#not".into(), "builtin#or".into()],
        },
        BuiltinEntry {
            id: "builtin#bot",
            marker: "⊥",
            kind: "Constant",
            slug: "axiom",
            title: "Falsum (contradiction)",
            stmt_html: format!(
                "The universally false proposition in {}. Proving <math><mo>⊥</mo></math> closes a branch by {} (ex falso quodlibet).",
                bref("builtin#prop", "Prop"),
                bref("builtin#contradiction", "contradiction")
            ),
            refs: vec!["builtin#prop".into(), "builtin#contradiction".into()],
        },
        BuiltinEntry {
            id: "builtin#top",
            marker: "⊤",
            kind: "Constant",
            slug: "axiom",
            title: "Verum (truth)",
            stmt_html: format!(
                "The trivially true proposition in {} (equivalent to {} {}).",
                bref("builtin#prop", "Prop"),
                bref("builtin#not", "¬"),
                bref("builtin#bot", "⊥")
            ),
            refs: vec!["builtin#prop".into(), "builtin#not".into(), "builtin#bot".into()],
        },
        BuiltinEntry {
            id: "builtin#forall",
            marker: "∀",
            kind: "Quantifier",
            slug: "definition",
            title: "Universal quantifier (for every / all)",
            stmt_html: format!(
                "<math><mo>∀</mo><mi>x</mi><mo>.</mo><mspace width=\"0.2em\"/><mi>P</mi><mo>(</mo><mi>x</mi><mo>)</mo></math> asserts that <math><mi>P</mi><mo>(</mo><mi>x</mi><mo>)</mo></math> holds for every <math><mi>x</mi></math> (by default ranging over {}). A bounded form <math><mo>∀</mo><mi>x</mi></math> {} <math><mi>A</mi><mo>.</mo><mi>P</mi><mo>(</mo><mi>x</mi><mo>)</mo></math> stands for <math><mo>∀</mo><mi>x</mi><mo>.</mo><mspace width=\"0.2em\"/><mo>(</mo><mi>x</mi><mo>∈</mo><mi>A</mi></math> {} <math><mi>P</mi><mo>(</mo><mi>x</mi><mo>)</mo><mo>)</mo></math>. Introduced in proofs by {}.",
                bref("builtin#set", "Set"),
                bref("builtin#elem", "∈"),
                bref("builtin#implies", "⇒"),
                bref("builtin#fix", "Fix")
            ),
            refs: vec!["builtin#set".into(), "builtin#elem".into(), "builtin#implies".into(), "builtin#fix".into()],
        },
        BuiltinEntry {
            id: "builtin#exists",
            marker: "∃",
            kind: "Quantifier",
            slug: "definition",
            title: "Existential quantifier (there exists / some)",
            stmt_html: format!(
                "<math><mo>∃</mo><mi>x</mi><mo>.</mo><mspace width=\"0.2em\"/><mi>P</mi><mo>(</mo><mi>x</mi><mo>)</mo></math> asserts that there is at least one <math><mi>x</mi></math> satisfying <math><mi>P</mi><mo>(</mo><mi>x</mi><mo>)</mo></math>. A bounded form <math><mo>∃</mo><mi>x</mi></math> {} <math><mi>A</mi><mo>.</mo><mi>P</mi><mo>(</mo><mi>x</mi><mo>)</mo></math> stands for <math><mo>∃</mo><mi>x</mi><mo>.</mo><mspace width=\"0.2em\"/><mo>(</mo><mi>x</mi><mo>∈</mo><mi>A</mi></math> {} <math><mi>P</mi><mo>(</mo><mi>x</mi><mo>)</mo><mo>)</mo></math>. Eliminated in proofs with {} and introduced via {}.",
                bref("builtin#elem", "∈"),
                bref("builtin#and", "∧"),
                bref("builtin#take", "Take"),
                bref("builtin#witness", "Witness")
            ),
            refs: vec!["builtin#elem".into(), "builtin#and".into(), "builtin#take".into(), "builtin#witness".into()],
        },
        BuiltinEntry {
            id: "builtin#nexists",
            marker: "∄",
            kind: "Quantifier",
            slug: "definition",
            title: "Negated existential (there exists no)",
            stmt_html: format!(
                "<math><mo>∄</mo><mi>x</mi><mo>.</mo><mspace width=\"0.2em\"/><mi>P</mi><mo>(</mo><mi>x</mi><mo>)</mo></math> stands for {} ({} <math><mi>x</mi><mo>.</mo><mspace width=\"0.2em\"/><mi>P</mi><mo>(</mo><mi>x</mi><mo>)</mo></math>).",
                bref("builtin#not", "¬"),
                bref("builtin#exists", "∃")
            ),
            refs: vec!["builtin#not".into(), "builtin#exists".into()],
        },
        BuiltinEntry {
            id: "builtin#such_that",
            marker: "such that",
            kind: "Syntax",
            slug: "other",
            title: "Quantifier guard / body separator",
            stmt_html: format!(
                "ForTheL delimiter separating a bound variable declaration from its restricting condition or quantified body (used with {} and {}).",
                bref("builtin#forall", "for every … we have"),
                bref("builtin#exists", "there exists … such that")
            ),
            refs: vec!["builtin#forall".into(), "builtin#exists".into()],
        },
        BuiltinEntry {
            id: "builtin#iota",
            marker: "the",
            kind: "Syntax",
            slug: "definition",
            title: "Definite description / function article",
            stmt_html: format!(
                "Applies a named functional phrase (“the <em>f</em> of <em>x</em>”) or forms the unique element satisfying a predicate (resolved via {}).",
                bref("builtin#select", "logical choice")
            ),
            refs: vec!["builtin#select".into()],
        },
        BuiltinEntry {
            id: "builtin#lambda",
            marker: "λ",
            kind: "Syntax",
            slug: "definition",
            title: "Lambda abstraction",
            stmt_html: format!(
                "Constructs a higher-order function term <math><mo>λ</mo><mi>x</mi><mo>:</mo><mi>A</mi><mo>.</mo><mspace width=\"0.2em\"/><mi>t</mi></math> of arrow type {}, subject to β/η conversion inside <code>felix-kernel</code>.",
                bref("builtin#arrow", "A → B")
            ),
            refs: vec!["builtin#arrow".into()],
        },
        BuiltinEntry {
            id: "builtin#select",
            marker: "ε",
            kind: "Primitive",
            slug: "axiom",
            title: "Logical / global choice selector",
            stmt_html: format!(
                "Global choice operator selecting a witness whenever the predicate/set is inhabited; cf. {choice_member}."
            ),
            refs: collect_present(present_decls, &["prelude#choice_member"]),
        },
        BuiltinEntry {
            id: "builtin#sep",
            marker: "{x ∈ A | P}",
            kind: "Primitive",
            slug: "axiom",
            title: "Set comprehension (separation)",
            stmt_html: format!(
                "Bounded separation <math><mo>{{</mo><mi>x</mi></math> {} <math><mi>A</mi><mo>∣</mo><mi>P</mi><mo>(</mo><mi>x</mi><mo>)</mo><mo>}}</mo></math>: the unique subset of <math><mi>A</mi></math> whose elements are precisely those <math><mi>x</mi><mo>∈</mo><mi>A</mi></math> satisfying <math><mi>P</mi><mo>(</mo><mi>x</mi><mo>)</mo></math> (uniqueness by {setext}).",
                bref("builtin#elem", "∈")
            ),
            refs: collect_present(present_decls, &["builtin#elem", "prelude#setext"]),
        },
        BuiltinEntry {
            id: "builtin#repl",
            marker: "{t | x ∈ A}",
            kind: "Primitive",
            slug: "axiom",
            title: "Set replacement",
            stmt_html: format!(
                "Image of a set <math><mi>A</mi></math> under a functional or relational expression (universe closure given by {repl_closed})."
            ),
            refs: collect_present(present_decls, &["prelude#universe_replacement_closed", "builtin#elem"]),
        },
        BuiltinEntry {
            id: "builtin#finiteset",
            marker: "{a, b, …}",
            kind: "Syntax",
            slug: "definition",
            title: "Finite set literal",
            stmt_html: format!(
                "Desugared deterministically to iterated set adjunction ({cons_ref}) starting from the empty set ({emptyset})."
            ),
            refs: collect_present(present_decls, &["set#cons", "prelude#emptyset"]),
        },
        BuiltinEntry {
            id: "builtin#struct_agg",
            marker: "⟨…⟩",
            kind: "Syntax",
            slug: "structure",
            title: "Extensional structure record",
            stmt_html: "Constructs an extensional tagged record pairing structure field selectors with values. Verified via kernel-replayed record calculus laws.".to_string(),
            refs: vec!["builtin#by_structext".into()],
        },
        BuiltinEntry {
            id: "builtin#struct_reduct",
            marker: "↾",
            kind: "Syntax",
            slug: "structure",
            title: "Structure reduct",
            stmt_html: "Projects a richer structure onto the fields of an inherited parent structure schema.".to_string(),
            refs: vec!["builtin#extending".into(), "builtin#struct_agg".into()],
        },
        BuiltinEntry {
            id: "builtin#extending",
            marker: "struct clause",
            kind: "Syntax",
            slug: "structure",
            title: "Structure inheritance & specification",
            stmt_html: "Declares parent schemas (<code>extending</code>), record projections (<code>with fields</code>), and structure axioms (<code>satisfying</code>), automatically generating inheritance and extensionality theorems replayed in <code>felix-kernel</code>.".to_string(),
            refs: vec!["builtin#struct_agg".into(), "builtin#by_structext".into()],
        },
        BuiltinEntry {
            id: "builtin#inductive_gen",
            marker: "inductive",
            kind: "Syntax",
            slug: "inductive",
            title: "Bounded least-fixed-point generation",
            stmt_html: format!(
                "Defines a set inductively inside an ambient carrier as a guarded least fixed point, deriving <code>_dom_subset</code>, <code>_fixed</code>, <code>_intro_i</code>, <code>_cases</code>, and <code>_induct</code> via {lfp_fixed} and {lfp_induct}."
            ),
            refs: collect_present(present_decls, &["prelude#lfp_fixed", "prelude#lfp_induct"]),
        },
        BuiltinEntry {
            id: "builtin#datatype_ctor",
            marker: "datatype",
            kind: "Syntax",
            slug: "inductive",
            title: "Algebraic datatype constructors",
            stmt_html: format!(
                "Defines a universe-bounded inductive datatype with Kuratowski-tagged disjoint constructors, deriving intro, injectivity, disjointness, cases, and induction laws via {lfp_induct}."
            ),
            refs: collect_present(present_decls, &["prelude#lfp_induct", "builtin#inductive_gen"]),
        },
        BuiltinEntry {
            id: "builtin#assume",
            marker: "Assume",
            kind: "Proof step",
            slug: "classification",
            title: "Hypothesis introduction",
            stmt_html: format!(
                "Assumes the antecedent of the current {} goal (or a local hypothesis inside a subproof), introducing it into the active proof context.",
                bref("builtin#implies", "implication")
            ),
            refs: vec!["builtin#implies".into()],
        },
        BuiltinEntry {
            id: "builtin#fix",
            marker: "Fix",
            kind: "Proof step",
            slug: "classification",
            title: "Universal variable introduction",
            stmt_html: format!(
                "Fixes arbitrary fresh variable(s) (with optional bound or type) to prove a {} goal.",
                bref("builtin#forall", "universal (∀)")
            ),
            refs: vec!["builtin#forall".into()],
        },
        BuiltinEntry {
            id: "builtin#let",
            marker: "Let",
            kind: "Proof step",
            slug: "classification",
            title: "Local naming / hypothesis binder",
            stmt_html: "Introduces a named variable, assumption, or local definitional alias (<code>Let x = e</code>) into the current scope.".to_string(),
            refs: vec!["builtin#eq".into()],
        },
        BuiltinEntry {
            id: "builtin#take",
            marker: "Take",
            kind: "Proof step",
            slug: "classification",
            title: "Existential elimination",
            stmt_html: format!(
                "Extracts a witness variable satisfying a stated property from a proved or cited {} statement.",
                bref("builtin#exists", "existential (∃)")
            ),
            refs: vec!["builtin#exists".into()],
        },
        BuiltinEntry {
            id: "builtin#show",
            marker: "Show",
            kind: "Proof step",
            slug: "classification",
            title: "Subclaim / intermediate goal",
            stmt_html: "Opens a nested subproof for an intermediate assertion; once closed, the proved assertion is added to the enclosing proof context.".to_string(),
            refs: vec![],
        },
        BuiltinEntry {
            id: "builtin#follows",
            marker: "Follows",
            kind: "Proof step",
            slug: "classification",
            title: "Conclude current goal",
            stmt_html: "Discharges the remaining proof obligation using the stated justification (internal kernel prover, extensionality, or Vampire ATP).".to_string(),
            refs: vec!["builtin#by_obvious".into(), "builtin#by_auto".into()],
        },
        BuiltinEntry {
            id: "builtin#witness",
            marker: "Witness",
            kind: "Proof step",
            slug: "classification",
            title: "Existential witness",
            stmt_html: format!(
                "Concludes an {} goal by supplying explicit witness term(s).",
                bref("builtin#exists", "existential (∃)")
            ),
            refs: vec!["builtin#exists".into()],
        },
        BuiltinEntry {
            id: "builtin#since",
            marker: "Since",
            kind: "Proof step",
            slug: "classification",
            title: "Chained assertion step",
            stmt_html: "Establishes a premise and immediately uses it to derive the following conclusion in one structured step.".to_string(),
            refs: vec![],
        },
        BuiltinEntry {
            id: "builtin#suffices",
            marker: "Suffices",
            kind: "Proof step",
            slug: "classification",
            title: "Backward goal reduction",
            stmt_html: "Reduces the current goal to a simpler sufficient condition after verifying that the condition implies the current goal.".to_string(),
            refs: vec!["builtin#implies".into()],
        },
        BuiltinEntry {
            id: "builtin#case",
            marker: "Case",
            kind: "Proof step",
            slug: "classification",
            title: "Case split branch",
            stmt_html: "One branch of a proof by cases (or structural induction); exhaustiveness of all cases is verified by the checker.".to_string(),
            refs: vec!["builtin#or".into()],
        },
        BuiltinEntry {
            id: "builtin#contradiction",
            marker: "Contradiction",
            kind: "Proof step",
            slug: "classification",
            title: "Proof by contradiction",
            stmt_html: format!(
                "Assumes the {} of the current goal and derives {} (classical reductio ad absurdum).",
                bref("builtin#not", "negation"),
                bref("builtin#bot", "falsum (⊥)")
            ),
            refs: vec!["builtin#not".into(), "builtin#bot".into()],
        },
        BuiltinEntry {
            id: "builtin#define",
            marker: "Define",
            kind: "Proof step",
            slug: "classification",
            title: "Local function construction",
            stmt_html: "Constructs a local function (possibly piecewise) on an explicit set domain inside a proof.".to_string(),
            refs: vec!["builtin#eq".into()],
        },
        BuiltinEntry {
            id: "builtin#calc",
            marker: "Calculation",
            kind: "Proof step",
            slug: "classification",
            title: "Equational / relational calculation chain",
            stmt_html: "Checks each step of a multi-line relational or biconditional chain and combines them via registered transitivity / composition laws.".to_string(),
            refs: vec!["builtin#eq".into(), "builtin#iff".into()],
        },
        BuiltinEntry {
            id: "builtin#by_obvious",
            marker: "by obvious",
            kind: "Proof rule",
            slug: "classification",
            title: "Internal kernel-replayed prover (\\obv)",
            stmt_html: "Discharges the step using Felix's built-in <code>Obvious</code> reasoner and replays the entire resulting natural-deduction derivation inside <code>felix-kernel</code> (no external ATP call).".to_string(),
            refs: vec!["builtin#by_auto".into()],
        },
        BuiltinEntry {
            id: "builtin#by_auto",
            marker: "by auto",
            kind: "Proof rule",
            slug: "classification",
            title: "External ATP discharge via Vampire (\\auto)",
            stmt_html: "Emits a strictly scoped TPTP problem (FOF or TH0) containing only active local hypotheses, explicitly cited declarations, and needed foundation axioms, then supervises Vampire to prove the obligation.".to_string(),
            refs: vec!["builtin#by_obvious".into()],
        },
        BuiltinEntry {
            id: "builtin#by_assumption",
            marker: "by assumption",
            kind: "Proof rule",
            slug: "classification",
            title: "Direct hypothesis rule",
            stmt_html: "Closes the goal directly from a matching hypothesis already active in the local context (kernel-replayed).".to_string(),
            refs: vec!["builtin#assume".into()],
        },
        BuiltinEntry {
            id: "builtin#by_definition",
            marker: "by definition",
            kind: "Proof rule",
            slug: "classification",
            title: "Definitional unfolding",
            stmt_html: "Unfolds canonical defining equations within the bounded conversion pool and replays the proof inside <code>felix-kernel</code>.".to_string(),
            refs: vec!["builtin#iff".into()],
        },
        BuiltinEntry {
            id: "builtin#by_notion",
            marker: "by notion",
            kind: "Proof rule",
            slug: "classification",
            title: "Classification / formation prover",
            stmt_html: "Applies registered <code>classification</code> and typing formation rules in scope, replaying the derivation in <code>felix-kernel</code>.".to_string(),
            refs: vec![],
        },
        BuiltinEntry {
            id: "builtin#by_setext",
            marker: "by set extensionality",
            kind: "Proof rule",
            slug: "classification",
            title: "Set extensionality rule",
            stmt_html: format!(
                "Proves <math><mi>A</mi><mo>=</mo><mi>B</mi></math> in <code>felix-kernel</code> from mutual inclusion / pointwise membership equivalence using {setext}."
            ),
            refs: collect_present(present_decls, &["prelude#setext", "builtin#eq"]),
        },
        BuiltinEntry {
            id: "builtin#by_structext",
            marker: "by structure extensionality",
            kind: "Proof rule",
            slug: "classification",
            title: "Structure extensionality rule",
            stmt_html: "Proves equality of two structures sharing a verified record schema by checking equality of every field projection in <code>felix-kernel</code>.".to_string(),
            refs: vec!["builtin#struct_agg".into(), "builtin#eq".into()],
        },
        BuiltinEntry {
            id: "builtin#by_ext",
            marker: "by extensionality",
            kind: "Proof rule",
            slug: "classification",
            title: "Extensionality rule",
            stmt_html: format!(
                "Dispatches to {} when both sides carry verified structure evidence, and otherwise to {}.",
                bref("builtin#by_structext", "structure extensionality"),
                bref("builtin#by_setext", "set extensionality")
            ),
            refs: vec!["builtin#by_structext".into(), "builtin#by_setext".into()],
        },
        BuiltinEntry {
            id: "builtin#by_set_ind",
            marker: "∈-induction",
            kind: "Proof rule",
            slug: "inductive",
            title: "Well-founded set membership induction",
            stmt_html: format!(
                "Proves <math><mi>P</mi><mo>(</mo><mi>x</mi><mo>)</mo></math> assuming <math><mo>∀</mo><mi>y</mi></math> {} <math><mi>x</mi><mo>.</mo><mspace width=\"0.2em\"/><mi>P</mi><mo>(</mo><mi>y</mi><mo>)</mo></math>.",
                bref("builtin#elem", "∈")
            ),
            refs: vec!["builtin#elem".into(), "builtin#forall".into()],
        },
        BuiltinEntry {
            id: "builtin#by_ord_ind",
            marker: "ordinal induction",
            kind: "Proof rule",
            slug: "inductive",
            title: "Transfinite ordinal induction",
            stmt_html: "Proves a property for all ordinals by assuming it holds for all strictly smaller ordinals.".to_string(),
            refs: vec!["builtin#by_set_ind".into()],
        },
        BuiltinEntry {
            id: "builtin#by_struct_ind",
            marker: "structural induction",
            kind: "Proof rule",
            slug: "inductive",
            title: "Structural induction over a datatype",
            stmt_html: format!(
                "Splits a proof over each constructor clause of an algebraic {} with induction hypotheses on recursive subterms.",
                bref("builtin#datatype_ctor", "datatype")
            ),
            refs: vec!["builtin#datatype_ctor".into()],
        },
    ]
}
