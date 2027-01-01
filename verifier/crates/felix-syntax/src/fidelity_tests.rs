//! Exercise both the filtered grammar and its public incremental entry point.
use super::*;

const FAMILY: &str = r"\begin{definition}\label{fam}
    $\Bind{2}{\FamilyOver}:\Set\to(\Set\to\Set)\to\Set =
      \fun{A:\Set}{\fun{F:\Set\to\Set}{A}}$.
    \end{definition}";

fn scan(text: &str) -> VerificationScan {
    scan_complete_verification_text(SourceDescriptor::anonymous(), text).unwrap()
}

fn declaration(src: &str) -> Lexicon {
    let mut delta = Lexicon::empty();
    assert!(adapt_lexicon_for_chunk(&mut delta, &scan(src).chunks[0]).unwrap());
    delta
}

#[test]
fn double_dollar_displays_match_brackets_in_declarations_and_claims() {
    let bracketed = FAMILY.replacen('$', r"\[", 1).replace('$', r"\]")
        + r"
\begin{proposition}\label{display}
    For all $A$ we have \[
        \FamilyOver{A}{i}{i} = \FamilyOver{A}{i}{i}
    \].
\end{proposition}";
    let dollars = bracketed.replace(r"\[", "$$").replace(r"\]", "$$");
    let scanned = scan(&dollars);
    // Both spellings occupy two columns, so even the token locations agree.
    assert_eq!(scanned, scan(&bracketed));
    let deltas = [(0, declaration(&dollars))];
    let blocks =
        parse_module_chunks_with_deltas(&scanned.chunks, &Lexicon::builtins(), &deltas).unwrap();
    assert_eq!(blocks.len(), 2);
}

#[test]
fn adjacent_math_delimiters_preserve_each_formula() {
    let tokens = |body: &str| {
        scan(&format!(r"\begin{{lemma}} {body}. \end{{lemma}}"))
            .chunks
            .into_iter()
            .flatten()
            .map(|token| token.value)
            .collect::<Vec<_>>()
    };
    let expected = tokens("$x$ $y$");
    for body in [
        "$x$$y$",
        r"\(x\)\[y\]",
        "$$x$$$$y$$",
        "$x$$$y$$",
        "$$x$$$y$",
    ] {
        assert_eq!(tokens(body), expected, "{body}");
    }
}

#[test]
fn double_dollar_displays_require_a_matching_closer() {
    for tail in ["", "$", r"\end{lemma}", r"\begin{proof}"] {
        let text = format!("\\begin{{lemma}}\n  $$x=x{tail}");
        let err =
            scan_complete_verification_text(SourceDescriptor::anonymous(), &text).unwrap_err();
        assert!(err.message.contains("displayed math opened at 2:3"));
        assert!(err.message.contains("expected '$$'"));
    }
    for body in [r"$$x=x\]", r"\[x=x$$", "$x=x$$"] {
        let text = format!(r"\begin{{lemma}} {body} \end{{lemma}}");
        assert!(scan_complete_verification_text(SourceDescriptor::anonymous(), &text).is_err());
    }
}

#[test]
fn fixed_binding_slots_are_checked_at_the_surface() {
    let mut imports = Lexicon::builtins();
    let family = declaration(FAMILY);
    imports.merge_from(&family).unwrap();
    let call = |expr: &str| {
        let text = format!(r"\begin{{axiom}}\label{{use}} ${expr}=\emptyset$. \end{{axiom}}");
        parse_module_chunks_with_deltas(&scan(&text).chunks, &imports, &[])
    };
    call(r"\FamilyOver{A}{i}{i}").unwrap();
    call(r"\Apply{\FamilyOver}{A,\fun{i:\Set}{i}}").unwrap();
    for expr in [
        r"\FamilyOver",
        r"\FamilyOver{A}{i}",
        r"\FamilyOver{A}{i}{i}{i}",
        r"\FamilyOver{A}{\emptyset}{i}",
        r"\FamilyOver{A}{i,j}{i}",
    ] {
        assert!(call(expr).is_err(), "{expr}");
    }
    for wrong in [
        FAMILY.replace("{2}", "{0}"),
        FAMILY.replace("{2}", "{3}"),
        FAMILY.replace(r"(\Set\to\Set)", r"(\Prop\to\Set)"),
        FAMILY.replace(r"\FamilyOver", r"\Apply"),
    ] {
        let mut lex = Lexicon::builtins();
        let chunks = scan(&wrong).chunks;
        assert!(
            adapt_lexicon_for_chunk(&mut lex, &chunks[0]).is_err()
                || parse_module_chunks_with_deltas(&chunks, &lex, &[]).is_err(),
            "{wrong}"
        );
    }
}

#[test]
fn validate_even_unused_syntax_in_order_before_filtering() {
    let chunks = scan(
        r"\begin{axiom}\label{one} $x=x$. \end{axiom}
         \begin{axiom}\label{two} $y=y$. \end{axiom}
         \begin{axiom}\label{three} $z=z$. \end{axiom}",
    )
    .chunks;
    let a = declaration(FAMILY);
    let b = declaration(&FAMILY.replace("{2}", "{1}"));
    let c = declaration(&FAMILY.replace("{fam}", "{other}"));
    let lex = Lexicon::builtins();
    let parse = |deltas: &[_]| parse_module_chunks_with_deltas(&chunks, &lex, deltas);
    parse(&[(0, a.clone()), (1, a.clone())]).unwrap();
    for (first, second) in [(&a, &b), (&b, &a), (&a, &c), (&c, &a)] {
        assert!(matches!(
            parse(&[
                (0, first.clone()),
                (1, second.clone()),
                (2, Lexicon::empty())
            ]),
            Err((1, ParseChunkError::InvalidSyntax(_)))
        ));
    }
    assert!(matches!(
        parse(&[(2, a.clone()), (0, a)]),
        Err((0, ParseChunkError::InvalidSyntax(_)))
    ));
}

#[test]
fn spaced_environments_keep_positions_and_skip_commented_examples() {
    let chunks = scan(
        r"% \begin {axiom} ignored \end {axiom}
\begin
  {theorem}\label{visible}
  $x=x$.
\end  {theorem}
\begin {proof} Omitted. \end
{proof}",
    )
    .chunks;
    assert_eq!(chunks.len(), 2);
    assert_eq!(chunks[0][0].location, Location::anonymous(2, 1));
    assert_eq!(
        chunks[0].last().unwrap().location,
        Location::anonymous(5, 1)
    );
    assert_eq!(
        parse_module_chunks_with_deltas(&chunks, &Lexicon::builtins(), &[])
            .unwrap()
            .len(),
        2
    );
}

#[test]
fn conjunction_lists_keep_the_joining_item_locations() {
    let text = r"\begin{lemma}\label{three}
\begin{enumerate}
    \item $x=y$
    \item $y=z$
    \item $x=z$
\end{enumerate}.
\end{lemma}";
    let blocks =
        parse_module_chunks_with_deltas(&scan(text).chunks, &Lexicon::builtins(), &[]).unwrap();
    let Block::Claim { claim, .. } = &blocks[0] else {
        panic!("expected a claim")
    };
    fn left_at(stmt: &Stmt, line: usize) -> &Stmt {
        let Stmt::Connected {
            connective: Connective::Conjunction,
            left,
            location,
            ..
        } = stmt
        else {
            panic!("expected a conjunction")
        };
        assert_eq!(*location, Some(Location::anonymous(line, 5)));
        left
    }
    let first_two = left_at(&claim.statement, 5);
    left_at(first_two, 4);
}

#[test]
fn conjunction_lists_require_two_or_more_bare_statements() {
    for items in [
        "",
        r"\item $x=x$",
        r"\item \item $x=x$",
        r"\item $x=x$ \item",
        r"\item $x=x$. \item $y=y$.",
        r"\item[left] $x=x$ \item $y=y$",
        r"\item $x=x$ \item\label{right} $y=y$",
    ] {
        let text = format!(
            r"\begin{{lemma}}\label{{bad}} \begin{{itemize}}{items}\end{{itemize}}. \end{{lemma}}"
        );
        assert!(
            parse_module_chunks_with_deltas(&scan(&text).chunks, &Lexicon::builtins(), &[])
                .is_err(),
            "{items}"
        );
    }
    let mismatch =
        r"\begin{lemma}\begin{itemize}\item $x=x$ \item $y=y$\end{enumerate}.\end{lemma}";
    assert!(scan_complete_verification_text(SourceDescriptor::anonymous(), mismatch).is_err());
}

#[test]
fn scoped_quantifiers_consume_for_only_once() {
    for q in ["all sets $x,y$", "every set $x$"] {
        let statement = |prefix: &str| {
            let text = format!(
                r"\begin{{axiom}}\label{{test}} For {prefix}{q} we have $x=x$. \end{{axiom}}"
            );
            parse_module_chunks_with_deltas(&scan(&text).chunks, &Lexicon::builtins(), &[])
        };
        statement("").unwrap();
        assert!(statement("for ").is_err(), "{q}");
    }
}
