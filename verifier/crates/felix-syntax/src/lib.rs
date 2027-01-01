//! Felix LaTeX source scanner, dynamic lexicon/mixfix grammar, custom Earley
//! parser engine, and concrete-to-abstract syntax adaptation.

pub mod abstract_ast;
pub mod adapt;
mod ast_iter;
pub mod concrete;
mod declaration;
pub mod earley;
pub mod lexicon;
pub mod limits;
pub mod location;
pub mod scan;
pub mod source_graph;
pub mod token;

pub use adapt::{adapt_lexicon_for_chunk, SyntaxAdaptError};
pub use concrete::{FelixParser, ParseChunkError, ParseVal};
pub use declaration::declaration_ranges;

pub use abstract_ast::{
    Adj, AdjL, AdjR, AdjectiveLexicalIdentity, AdjectiveLexicalItem, AdjectiveSide, Asm,
    Associativity, AxiomDecl, Block, Bound, Calc, CalcQuantifier, CalcRelationLink, Case, Chain,
    ClaimDecl, ClaimKind, ConcreteType, Connective, Defn, DefnHead, Expr, FixBinder, Formula, Fun,
    FunctionSymbol, Justification, LexicalItemSgPl, Marker, MixfixItem, NamedCase, Noun,
    NounPhrase, Pattern, PrefixPredicate, Proof, ProofEnd, PropositionalConstant, QuantPhrase,
    Quantifier, Relation, RelationSymbol, SgPl, Sign, Stmt, StructAggregateEntry,
    StructApplication, StructNounPhrase, StructSymbol, SymbolPattern, Term, TypedExpression,
    VarSymbol, Verb, VerbLexicalItem, VerbPhrase,
};
pub use earley::{ChildValue, CompiledGrammar, EarleyReport, GrammarBuilder, NonTerminal, Symbol};
pub use lexicon::{ConnectiveSyntax, Lexicon, LexiconMergeError};
pub use location::{Located, Location, SourceDescriptor};
pub use scan::{
    scan_complete_verification_text, ScanError, VerificationScan, SUB_ENVIRONMENTS,
    TOP_LEVEL_ENVIRONMENTS,
};
pub use source_graph::{
    parse_module_chunks_with_deltas, plan_graph_lexicons, resolve_graph_lexicons,
    resolve_source_graph, resolve_source_graph_with_limits,
    resolve_source_graph_with_root_and_limits, GraphLexiconError, LexiconConflictProvenance,
    LexiconConflictSource, PlannedModuleLexicon, ResolvedModule, ResolvedModuleLexicon,
    ResolvedSourceGraph, SourceGraphError, SourceGraphLimits,
};
pub use token::{
    canonical_variable_control_word, display_variable, render_variable_text, TokStream, Token,
    VariableDisplay, VariableSuffix,
};

#[cfg(test)]
#[path = "../../test_support.rs"]
mod test_support;

#[cfg(test)]
mod fidelity_tests;

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Debug)]
    pub(crate) struct TempRoot(pub(crate) std::path::PathBuf);

    impl Drop for TempRoot {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    // The resolver stops at the system temp directory. Fixtures below the
    // checkout would otherwise inherit the bundled library's prelude.
    pub(crate) fn temp_root() -> TempRoot {
        use std::sync::atomic::{AtomicUsize, Ordering};
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let stamp = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let root =
            std::env::temp_dir().join(format!("felix-syntax-{}-{stamp}-{id}", std::process::id()));
        std::fs::create_dir(&root).unwrap();
        TempRoot(root)
    }

    #[test]
    fn earley_handles_left_recursion_and_precedence() {
        // E -> E '+' T | T
        // T -> T '*' F | F
        // F -> num | '(' E ')'
        let mut g = GrammarBuilder::<char, i64>::new();
        let e = g.new_nonterminal("E");
        let t = g.new_nonterminal("T");
        let f = g.new_nonterminal("F");

        let plus = GrammarBuilder::<char, i64>::terminal("+", |c| *c == '+');
        let star = GrammarBuilder::<char, i64>::terminal("*", |c| *c == '*');
        let lp = GrammarBuilder::<char, i64>::terminal("(", |c| *c == '(');
        let rp = GrammarBuilder::<char, i64>::terminal(")", |c| *c == ')');
        let digit = GrammarBuilder::<char, i64>::terminal("digit", |c| c.is_ascii_digit());

        g.add_production(
            e,
            vec![Symbol::NonTerminal(e), plus, Symbol::NonTerminal(t)],
            |cs| cs[0].as_value() + cs[2].as_value(),
        );
        g.add_production(e, vec![Symbol::NonTerminal(t)], |cs| *cs[0].as_value());
        g.add_production(
            t,
            vec![Symbol::NonTerminal(t), star, Symbol::NonTerminal(f)],
            |cs| cs[0].as_value() * cs[2].as_value(),
        );
        g.add_production(t, vec![Symbol::NonTerminal(f)], |cs| *cs[0].as_value());
        g.add_production(f, vec![digit], |cs| (*cs[0].as_token() as u8 - b'0') as i64);
        g.add_production(f, vec![lp, Symbol::NonTerminal(e), rp], |cs| {
            *cs[1].as_value()
        });

        let compiled = g.compile(e);
        let input: Vec<char> = "2+3*4+(5+1)*2".chars().collect();
        let (vals, report) = compiled.full_parses(&input, 16);
        assert_eq!(report.position, input.len());
        assert_eq!(vals.len(), 1);
        assert_eq!(*vals[0], 26);
    }

    #[test]
    fn earley_handles_ambiguous_grammar_and_nullable_rules() {
        // S -> A S | eps
        // A -> 'a' | eps  (wait: test unambiguous nullable + genuine ambiguity)
        // E -> E '+' E | '1'  -> Catalan(2) = 2 parses for "1+1+1"
        let mut g = GrammarBuilder::<char, String>::new();
        let e = g.new_nonterminal("E");
        let opt_s = g.new_nonterminal("OptS");
        let root = g.new_nonterminal("Root");

        let plus = GrammarBuilder::<char, String>::terminal("+", |c| *c == '+');
        let one = GrammarBuilder::<char, String>::terminal("1", |c| *c == '1');
        let semi = GrammarBuilder::<char, String>::terminal(";", |c| *c == ';');

        g.add_production(
            root,
            vec![Symbol::NonTerminal(e), Symbol::NonTerminal(opt_s)],
            |cs| format!("{}{}", cs[0].as_value(), cs[1].as_value()),
        );
        g.add_production(opt_s, vec![], |_| "".to_string());
        g.add_production(opt_s, vec![semi], |_| ";".to_string());
        g.add_production(
            e,
            vec![Symbol::NonTerminal(e), plus, Symbol::NonTerminal(e)],
            |cs| format!("({}+{})", cs[0].as_value(), cs[2].as_value()),
        );
        g.add_production(e, vec![one], |_| "1".to_string());

        let compiled = g.compile(root);
        assert!(compiled.is_nullable(opt_s));
        let input: Vec<char> = "1+1+1".chars().collect();
        let (vals, _) = compiled.full_parses(&input, 16);
        assert_eq!(vals.len(), 2);
        let strs: Vec<&str> = vals.iter().map(|v| v.as_str()).collect();
        assert!(strs.contains(&"((1+1)+1)"));
        assert!(strs.contains(&"(1+(1+1))"));
    }

    #[test]
    fn variable_display_matches_haskell_token_rules() {
        assert_eq!(render_variable_text("alpha"), "α");
        assert_eq!(render_variable_text("alpha_"), "α'");
        assert_eq!(render_variable_text("alpha__"), "α''");
        assert_eq!(render_variable_text("x1"), "x_1");
        assert_eq!(render_variable_text("x12"), "x_{12}");
        assert_eq!(render_variable_text("bbR"), "bbR");
        assert_eq!(canonical_variable_control_word("Omega"), Some("Omega"));
        assert_eq!(canonical_variable_control_word("foo"), None);
    }

    #[test]
    fn scan_real_felix_library_corpus() {
        let lib_root = crate::test_support::library_root();
        // The red-team suite intentionally contains rejected sources. This
        // positive corpus check is separate from import resolution below.
        let negative_fixtures = lib_root.join("red-team");
        let mut stack = vec![lib_root];
        let mut file_count = 0usize;
        let mut chunk_count = 0usize;
        let mut token_count = 0usize;
        let mut failures = Vec::new();
        while let Some(dir) = stack.pop() {
            for entry in std::fs::read_dir(&dir).unwrap() {
                let path = entry.unwrap().path();
                if path == negative_fixtures {
                    continue;
                }
                if path.is_dir() {
                    stack.push(path);
                } else if path.extension().and_then(|e| e.to_str()) == Some("tex") {
                    file_count += 1;
                    let text = std::fs::read_to_string(&path).unwrap();
                    let desc = SourceDescriptor::new(path.to_string_lossy().to_string());
                    match scan_complete_verification_text(desc, &text) {
                        Ok(scan) => {
                            chunk_count += scan.chunks.len();
                            token_count += scan.chunks.iter().map(|c| c.len()).sum::<usize>();
                        }
                        Err(e) => {
                            failures.push(format!(
                                "{}: {} at {}",
                                path.display(),
                                e.message,
                                e.location
                            ));
                        }
                    }
                }
            }
        }
        assert!(file_count > 0, "expected .tex files in felix/library");
        assert!(
            failures.is_empty(),
            "Scanner failed on {} / {} library files (first 10):\n{}",
            failures.len(),
            file_count,
            failures
                .iter()
                .take(10)
                .cloned()
                .collect::<Vec<_>>()
                .join("\n")
        );
        assert!(chunk_count > 0 && token_count > 0);
    }

    #[test]
    fn resolve_real_felix_library_everything_graph() {
        let everything = crate::test_support::library_root().join("everything.tex");
        let graph = resolve_source_graph(&everything)
            .expect("felix/library/everything.tex source graph must resolve cleanly");
        assert!(
            graph.modules.len() > 10,
            "expected full library module graph"
        );
    }

    #[test]
    fn parse_real_prelude_blocks_with_earley() {
        let prelude_path = crate::test_support::library_root().join("prelude.tex");
        let text = std::fs::read_to_string(&prelude_path).unwrap();
        let scan =
            scan_complete_verification_text(SourceDescriptor::new("library/prelude.tex"), &text)
                .unwrap();
        let parser = FelixParser::from_lexicon(&Lexicon::builtins());
        // Parse the first 12 chunks (universe principles + lfp principles + choice_member)
        let mut parsed = 0usize;
        for (i, chunk) in scan.chunks.iter().take(12).enumerate() {
            match parser.parse_block(chunk) {
                Ok(_blk) => parsed += 1,
                Err(e) => panic!("Failed to parse prelude chunk #{i}: {e:?}\ntokens: {chunk:?}"),
            }
        }
        assert_eq!(parsed, 12);
    }

    #[test]
    fn parse_quantified_align_calc_block() {
        let src = r#"
\begin{proof}
    For all $x, y \in A$ such that $x = y$, we have
    \begin{align*}
        x &= y \\
          &= y
    \end{align*}
    Follows.
\end{proof}
"#;
        let scan = scan_complete_verification_text(SourceDescriptor::new("inline.tex"), src)
            .expect("scan quantified calc proof");
        let parser = FelixParser::from_lexicon(&Lexicon::builtins());
        let block = parser
            .parse_block(&scan.chunks[0])
            .expect("parse quantified calc proof");
        match &block {
            Block::Proof { proof, .. } => match proof {
                Proof::Calc(_, Some(q), _, _) => {
                    assert_eq!(q.vars.len(), 2);
                    assert!(matches!(q.bound, Bound::Bounded { .. }));
                    assert!(q.such_that.is_some());
                }
                other => panic!("expected Proof::Calc with Some(CalcQuantifier), got {other:?}"),
            },
            other => panic!("expected Block::Proof, got {other:?}"),
        }

        // Without `such that`, no bare comma is accepted (matching Haskell `Concrete.hs:1402-1408`),
        // while `For all $x \in A$ \begin{align*}` parses cleanly.
        let src_no_st = r#"
\begin{proof}
    For all $x \in A$
    \begin{align*}
        x &= x
    \end{align*}
    Follows.
\end{proof}
"#;
        let scan_ok = scan_complete_verification_text(SourceDescriptor::new("ok.tex"), src_no_st)
            .expect("scan ok");
        assert!(parser.parse_block(&scan_ok.chunks[0]).is_ok());

        let src_bare_comma = r#"
\begin{proof}
    For all $x \in A$,
    \begin{align*}
        x &= x
    \end{align*}
    Follows.
\end{proof}
"#;
        let scan_bad =
            scan_complete_verification_text(SourceDescriptor::new("bad.tex"), src_bare_comma)
                .expect("scan bad");
        assert!(
            parser.parse_block(&scan_bad.chunks[0]).is_err(),
            "bare comma without `such that` must be rejected to match Haskell Concrete.hs"
        );
    }

    #[test]
    fn fixity_pragmas_inside_formal_environments_govern_precedence_and_assoc() {
        use crate::adapt::{adapt_lexicon_for_chunk_with_fixity, SourceFixity};

        let src = r#"
\begin{definition}\label{symdiff}
    %! infixl 1
    $x\symdiff y = (x\setminus y)\union (y\setminus x)$.
\end{definition}

\begin{proposition}\label{p_prec}
    $x \symdiff y \inter z = x \symdiff y \symdiff z$.
\end{proposition}
"#;
        let scan = scan_complete_verification_text(SourceDescriptor::new("symdiff.tex"), src)
            .expect("scan symdiff with %! infixl 1");
        assert_eq!(
            scan.chunk_fixities[0],
            Some(SourceFixity {
                assoc: Associativity::LeftAssoc,
                level: 1,
            })
        );
        assert_eq!(scan.chunk_fixities[1], None);

        let mut lex = Lexicon::builtins();
        assert!(adapt_lexicon_for_chunk_with_fixity(
            &mut lex,
            &scan.chunks[0],
            scan.chunk_fixities[0]
        )
        .unwrap());
        let parser = FelixParser::from_lexicon(&lex);
        let blk = parser
            .parse_block(&scan.chunks[1])
            .expect("parse proposition using symdiff and inter");
        // Verify LHS `x \symdiff y \inter z` parses as `symdiff(x, inter(y, z))`
        // and RHS `x \symdiff y \symdiff z` parses left-associatively as `symdiff(symdiff(x, y), z)`.
        let Block::Claim {
            claim:
                ClaimDecl {
                    statement:
                        Stmt::Formula(Formula::Chain(Chain::Base {
                            lhs: lhs_vec,
                            rhs: rhs_vec,
                            ..
                        })),
                    ..
                },
            ..
        } = &blk
        else {
            panic!("expected atomic equality claim");
        };
        let lhs = &lhs_vec[0];
        let rhs = &rhs_vec[0];
        match lhs {
            Expr::Op(_, item, args) => {
                assert_eq!(item.marker.0, "symdiff");
                assert_eq!(args.len(), 2);
                assert!(matches!(args[0], Expr::Var(_)));
                assert!(
                    matches!(&args[1], Expr::Op(_, inner, _) if inner.marker.0 == "inter"),
                    "expected x symdiff (y inter z), got rhs={:?}",
                    args[1]
                );
            }
            other => panic!("expected symdiff at root of LHS, got {other:?}"),
        }
        match rhs {
            Expr::Op(_, item, args) => {
                assert_eq!(item.marker.0, "symdiff");
                assert_eq!(args.len(), 2);
                assert!(
                    matches!(&args[0], Expr::Op(_, inner, _) if inner.marker.0 == "symdiff"),
                    "expected (x symdiff y) symdiff z, got lhs={:?}",
                    args[0]
                );
                assert!(matches!(args[1], Expr::Var(_)));
            }
            other => panic!("expected symdiff at root of RHS, got {other:?}"),
        }

        // Verify `%! infixr 0` inside `\begin{datatype}` applies to infix constructor `p \propto q`
        // while keeping `\propform`, `\propbot`, `\propvar{n}` at atomic precedence.
        let dt_src = r#"
\begin{datatype}\label{propform}
    %! infixr 0
    Define $\propform$ inductively as follows.
    \begin{enumerate}
        \item $\propbot \in \propform$.
        \item $\propvar{n} \in \propform$ for $n \in \naturals$.
        \item $(p \propto q) \in \propform$ for $p \in \propform$ and $q \in \propform$.
    \end{enumerate}
\end{datatype}

\begin{proposition}\label{p_imp}
    $p \propto q \propto r = p$.
\end{proposition}
"#;
        let dt_scan = scan_complete_verification_text(SourceDescriptor::new("prop.tex"), dt_src)
            .expect("scan datatype with %! infixr 0");
        assert_eq!(
            dt_scan.chunk_fixities[0],
            Some(SourceFixity {
                assoc: Associativity::RightAssoc,
                level: 0,
            })
        );
        let mut dt_lex = Lexicon::builtins();
        assert!(adapt_lexicon_for_chunk_with_fixity(
            &mut dt_lex,
            &dt_scan.chunks[0],
            dt_scan.chunk_fixities[0]
        )
        .unwrap());
        let dt_parser = FelixParser::from_lexicon(&dt_lex);
        let dt_blk = dt_parser
            .parse_block(&dt_scan.chunks[1])
            .expect("parse right-associative propto chain");
        let Block::Claim {
            claim:
                ClaimDecl {
                    statement:
                        Stmt::Formula(Formula::Chain(Chain::Base {
                            lhs: dt_lhs_vec, ..
                        })),
                    ..
                },
            ..
        } = &dt_blk
        else {
            panic!("expected atomic equality claim");
        };
        match &dt_lhs_vec[0] {
            Expr::Op(_, item, args) => {
                assert_eq!(item.marker.0, "propto");
                assert!(matches!(args[0], Expr::Var(_)));
                assert!(
                    matches!(&args[1], Expr::Op(_, inner, _) if inner.marker.0 == "propto"),
                    "expected p propto (q propto r), got {:?}",
                    args[1]
                );
            }
            other => panic!("expected propto at root, got {other:?}"),
        }

        // Verify `%! infix 2` is genuinely non-associative.
        let na_src = r#"
\begin{definition}\label{naop}
    %! infix 2
    $x \naop y = x$.
\end{definition}

\begin{proposition}\label{p_na}
    $x \naop y \naop z = x$.
\end{proposition}
"#;
        let na_scan = scan_complete_verification_text(SourceDescriptor::new("na.tex"), na_src)
            .expect("scan non-assoc");
        let mut na_lex = Lexicon::builtins();
        adapt_lexicon_for_chunk_with_fixity(
            &mut na_lex,
            &na_scan.chunks[0],
            na_scan.chunk_fixities[0],
        )
        .unwrap();
        let na_parser = FelixParser::from_lexicon(&na_lex);
        assert!(
            na_parser.parse_block(&na_scan.chunks[1]).is_err(),
            "non-associative infix operator must reject unparenthesized chaining"
        );

        // Verify invalid pragmas & pragma outside declaration are rejected.
        assert!(
            scan_complete_verification_text(
                SourceDescriptor::new("bad1.tex"),
                "%! infixl 1\n\\begin{definition}\n$x \\foo y = x$.\n\\end{definition}\n"
            )
            .is_err(),
            "pragma outside formal declaration must be rejected"
        );
        assert!(
            scan_complete_verification_text(
                SourceDescriptor::new("bad2.tex"),
                "\\begin{definition}\n    %! infixl 9\n    $x \\foo y = x$.\n\\end{definition}\n"
            )
            .is_err(),
            "out-of-range pragma level must be rejected"
        );
        assert!(
            scan_complete_verification_text(
                SourceDescriptor::new("bad3.tex"),
                "\\begin{theorem}\n    %! infixl 1\n    $x = x$.\n\\end{theorem}\n"
            )
            .is_err(),
            "pragma inside non-syntax-producing theorem must be rejected"
        );
    }

    fn operator_lexicon(marker: &str, pragma: &str) -> Lexicon {
        let source = format!(
            "\\begin{{definition}}\\label{{{marker}}}\n%! {pragma}\n$x\\diamond y=x$.\n\\end{{definition}}"
        );
        let scan = scan_complete_verification_text(SourceDescriptor::new("operator.tex"), &source)
            .unwrap();
        let mut lexicon = Lexicon::builtins();
        adapt::adapt_lexicon_for_chunk_with_fixity(
            &mut lexicon,
            &scan.chunks[0],
            scan.chunk_fixities[0],
        )
        .unwrap();
        lexicon
    }

    #[test]
    fn imported_syntax_conflicts_are_order_independent_and_atomic() {
        let first = operator_lexicon("leftop", "infixl 1");
        for conflicting in [
            operator_lexicon("rightop", "infixl 1"),
            operator_lexicon("leftop", "infixl 7"),
            operator_lexicon("leftop", "infixr 1"),
        ] {
            for (before, incoming) in [(&first, &conflicting), (&conflicting, &first)] {
                let mut merged = before.clone();
                // This harmless entry precedes the collision in the incoming
                // table. A failed merge must not publish it either.
                let mut incoming = incoming.clone();
                let pattern = Pattern(vec![Some(Token::Command("newconstant".into()))]);
                incoming.mixfix_table[0].insert(
                    pattern.clone(),
                    MixfixItem {
                        pattern,
                        marker: Marker::from("newconstant"),
                        assoc: Associativity::NonAssoc,
                    },
                );
                let error = merged.merge_from(&incoming).unwrap_err();
                assert!(error.to_string().contains("conflicting syntax"));
                assert_eq!(
                    &merged, before,
                    "failed merge must leave no partial changes"
                );
            }
        }
        let mut repeated = Lexicon::builtins();
        repeated.merge_from(&first).unwrap();
        repeated.merge_from(&first).unwrap();
        assert_eq!(
            repeated, first,
            "the same imported entry remains idempotent"
        );
    }

    #[test]
    fn imported_phrase_and_constant_conflicts_are_rejected() {
        let noun = |singular: &str, plural: &str, marker: &str| LexicalItemSgPl {
            pattern: SgPl {
                sg: Pattern(vec![Some(Token::Word(singular.into()))]),
                pl: Pattern(vec![Some(Token::Word(plural.into()))]),
            },
            marker: Marker::from(marker),
        };
        let mut first = Lexicon::builtins();
        first.nouns.push(noun("widget", "widgets", "first_widget"));
        let mut second = Lexicon::builtins();
        second
            .nouns
            .push(noun("widgets", "widgets", "second_widget"));
        assert!(first.clone().merge_from(&second).is_err());
        assert!(second.merge_from(&first).is_err());

        let token = Token::Command("testconstant".into());
        let mut sets = Lexicon::builtins();
        sets.typed_constants
            .push((token.clone(), ConcreteType::Set, Marker::from("tc_s")));
        let mut props = Lexicon::builtins();
        props
            .typed_constants
            .push((token, ConcreteType::Prop, Marker::from("tc_p")));
        assert!(sets.clone().merge_from(&props).is_err());
        assert!(props.merge_from(&sets).is_err());
    }

    #[test]
    fn fixity_validation_preserves_existing_syntax_on_error() {
        let mut lexicon = operator_lexicon("leftop", "infixl 1");
        let original = lexicon.clone();
        for (source, expected) in [
            (
                "\\begin{definition}\\label{union}\n%! infixl 7\n$x\\union y=x$.\n\\end{definition}",
                "existing",
            ),
            (
                "\\begin{definition}\\label{leftop}\n%! infixr 7\n$x\\diamond y=x$.\n\\end{definition}",
                "existing",
            ),
            (
                "\\begin{definition}\\label{prefix}\n%! infixl 1\n$\\prefix{x}=x$.\n\\end{definition}",
                "irrelevant",
            ),
            (
                "\\begin{datatype}\\label{tree}\n%! infixl 1\nDefine $\\tree$ inductively as follows.\n\\begin{enumerate}\n\\item $(x\\branch y)\\in\\tree$ for $x\\in\\tree$ and $y\\in\\tree$.\n\\item $(x\\fork y)\\in\\tree$ for $x\\in\\tree$ and $y\\in\\tree$.\n\\end{enumerate}\n\\end{datatype}",
                "ambiguous",
            ),
        ] {
            let scan = scan_complete_verification_text(SourceDescriptor::new("bad_fixity.tex"), source)
                .unwrap();
            let error = adapt::adapt_lexicon_for_chunk_with_fixity(
                &mut lexicon,
                &scan.chunks[0],
                scan.chunk_fixities[0],
            )
            .unwrap_err();
            assert!(matches!(
                (expected, error),
                ("existing", SyntaxAdaptError::FixityOnExistingSyntax { .. })
                    | ("irrelevant", SyntaxAdaptError::IrrelevantFixity)
                    | ("ambiguous", SyntaxAdaptError::AmbiguousFixity { .. })
            ));
            assert_eq!(lexicon, original);
        }
    }

    #[test]
    fn variable_subscripts_reject_missing_content_and_accept_text_spelling() {
        for variable in ["x_", "x_{}", "x_\\text{}", "x_\\text", "x_{a b}", "x_{a+b}"] {
            let source =
                format!("\\begin{{proposition}}\\label{{p}}${variable}=x$.\\end{{proposition}}");
            assert!(
                scan_complete_verification_text(
                    SourceDescriptor::new("bad_subscript.tex"),
                    &source
                )
                .is_err(),
                "malformed subscript must not be silently removed: {variable}"
            );
        }
        let source = r"\begin{proposition}\label{p}$x_\text{foo'}=x_{foo'}$.\end{proposition}";
        let scan =
            scan_complete_verification_text(SourceDescriptor::new("text_subscript.tex"), source)
                .unwrap();
        let variables: Vec<&str> = scan.chunks[0]
            .iter()
            .filter_map(|token| match &token.value {
                Token::Variable(name) => Some(name.as_str()),
                _ => None,
            })
            .collect();
        assert_eq!(variables, ["x_{foo'}", "x_{foo'}"]);
        FelixParser::from_lexicon(&Lexicon::builtins())
            .parse_block(&scan.chunks[0])
            .unwrap();
    }

    #[test]
    fn variable_identity_preserves_base_subscript_and_prime_boundaries() {
        let source = r"\begin{proposition}\label{p}
            $a_{lpha}=\alpha$ and $b_{bR}=\mathbb{R}$ and $x_{1'}=x'$ and $x_1=x_{1}$.
        \end{proposition}";
        let scan =
            scan_complete_verification_text(SourceDescriptor::new("var_boundary.tex"), source)
                .unwrap();
        let vars: Vec<&str> = scan.chunks[0]
            .iter()
            .filter_map(|tok| match &tok.value {
                Token::Variable(name) => Some(name.as_str()),
                _ => None,
            })
            .collect();
        assert_eq!(
            vars,
            ["a_{lpha}", "alpha", "b_{bR}", "bbR", "x_{1'}", "x'", "x_{1}", "x_{1}"]
        );
        assert_ne!(
            vars[0], vars[1],
            "$a_{{lpha}}$ must not collide with $\\alpha$"
        );
        assert_ne!(
            vars[2], vars[3],
            "$b_{{bR}}$ must not collide with $\\mathbb{{R}}$"
        );
        assert_ne!(vars[4], vars[5], "$x_{{1'}}$ must not collide with $x'$");
        assert_eq!(
            vars[6], vars[7],
            "$x_1$ and $x_{{1}}$ must denote the same variable"
        );
        assert_eq!(render_variable_text("a_{lpha}"), "a_{lpha}");
        assert_eq!(render_variable_text("alpha"), "α");
        assert_eq!(render_variable_text("x_{1'}"), "x_{1'}");
        assert_eq!(render_variable_text("x'"), "x'");
        // Haskell `Scan.hs:2060-2072` (`R12-G6-20`): trailing ticks after subscript are rejected.
        assert!(
            scan_complete_verification_text(
                SourceDescriptor::new("var_sub_prime.tex"),
                r"\begin{proposition}\label{p} $x_1' = x_1$. \end{proposition}",
            )
            .is_err(),
            "trailing prime after subscript ($x_1'$) must be rejected per Haskell Scan.hs"
        );
        FelixParser::from_lexicon(&Lexicon::builtins())
            .parse_block(&scan.chunks[0])
            .unwrap();
    }

    #[test]
    fn heading_titles_consume_balanced_groups_and_do_not_leak_formal_envs() {
        let source = r#"
\section{Example {\begin{axiom}\label{phantom_before} $\bot$. \end{axiom}}}
\import{foo.tex}
\subsection{Title with {\begin{axiom}\label{phantom_after} $\bot$. \end{axiom}}}
\begin{theorem}\label{real_thm}
  For all $x$ we have $x = x$.
\end{theorem}
"#;
        let scan =
            scan_complete_verification_text(SourceDescriptor::new("heading_leak.tex"), source)
                .unwrap();
        assert_eq!(scan.imports.len(), 1);
        assert_eq!(scan.imports[0].value, "foo.tex");
        assert_eq!(
            scan.chunks.len(),
            1,
            "formal environments inside section headings must not leak"
        );
        let parsed = FelixParser::from_lexicon(&Lexicon::builtins())
            .parse_block(&scan.chunks[0])
            .unwrap();
        assert!(matches!(
            parsed,
            Block::Claim { ref marker, .. } if marker.0 == "real_thm"
        ));
    }

    #[test]
    fn inline_paren_math_delimiters_opaque_i128_min_and_reserved_command() {
        // 1. Standard inline math delimiters `\(...\)` scan & parse like `$...$`.
        let paren_src = r"\begin{proposition}\label{paren_math}
            For all \(x\) we have \(x = x\).
        \end{proposition}";
        let scan_paren =
            scan_complete_verification_text(SourceDescriptor::new("paren_math.tex"), paren_src)
                .unwrap();
        FelixParser::from_lexicon(&Lexicon::builtins())
            .parse_block(&scan_paren.chunks[0])
            .expect("\\(...\\) inline math delimiters must parse cleanly");

        // 2. Opaque integer literals accept full i128 range including -2^127 (`i128::MIN`)
        //    and reject +2^127 and -(2^127 + 1).
        let ok_bounds = r"\begin{proposition}\label{opaque_bounds}
            $\opaqueInteger{-170141183460469231731687303715884105728} = \opaqueInteger{170141183460469231731687303715884105727}$.
        \end{proposition}";
        let scan_ok =
            scan_complete_verification_text(SourceDescriptor::new("opaque_ok.tex"), ok_bounds)
                .unwrap();
        let blk = FelixParser::from_lexicon(&Lexicon::builtins())
            .parse_block(&scan_ok.chunks[0])
            .expect("i128::MIN and i128::MAX opaque integer literals must parse");
        let rendered = format!("{blk:?}");
        assert!(rendered.contains(&i128::MIN.to_string()));
        assert!(rendered.contains(&i128::MAX.to_string()));

        for bad_lit in [
            r"\begin{proposition}\label{p} $\opaqueInteger{170141183460469231731687303715884105728} = \emptyset$. \end{proposition}",
            r"\begin{proposition}\label{p} $\opaqueInteger{-170141183460469231731687303715884105729} = \emptyset$. \end{proposition}",
        ] {
            let scan_bad =
                scan_complete_verification_text(SourceDescriptor::new("opaque_bad.tex"), bad_lit)
                    .unwrap();
            assert!(
                FelixParser::from_lexicon(&Lexicon::builtins())
                    .parse_block(&scan_bad.chunks[0])
                    .is_err(),
                "out-of-range opaque integer literal must fail to parse: {bad_lit}"
            );
        }

        // 3. Typed constant declarations cannot claim reserved command `\opaqueInteger`.
        for reserved_src in [
            r"\begin{signature}\label{bad_sig} $\opaqueInteger : \Set$. \end{signature}",
            r"\begin{definition}\label{bad_def} $\opaqueInteger : \Set = \emptyset$. \end{definition}",
        ] {
            let scan_res = scan_complete_verification_text(
                SourceDescriptor::new("reserved_opaque.tex"),
                reserved_src,
            )
            .unwrap();
            let mut lex = Lexicon::builtins();
            let _ = adapt::adapt_lexicon_for_chunk_with_fixity(&mut lex, &scan_res.chunks[0], None);
            assert!(
                !lex.typed_constants
                    .iter()
                    .any(|(t, _, _)| matches!(t, Token::Command(c) if c == "opaqueInteger")),
                "reserved \\opaqueInteger must never be registered as a typed constant"
            );
            assert!(
                FelixParser::from_lexicon(&lex)
                    .parse_block(&scan_res.chunks[0])
                    .is_err(),
                "typed constant declaration claiming \\opaqueInteger must be rejected: {reserved_src}"
            );
        }

        // Even if manually injected into a Lexicon, `\opaqueInteger{7}` still parses
        // unambiguously as `Expr::OpaqueInteger(7)` and cannot be shadowed.
        let mut injected = Lexicon::builtins();
        injected.typed_constants.push((
            Token::Command("opaqueInteger".into()),
            ConcreteType::Set,
            Marker::from("opaque_inj"),
        ));
        let use_src = r"\begin{proposition}\label{u} $\opaqueInteger{7} = \opaqueInteger{7}$. \end{proposition}";
        let scan_use =
            scan_complete_verification_text(SourceDescriptor::new("use_opaque.tex"), use_src)
                .unwrap();
        FelixParser::from_lexicon(&injected)
            .parse_block(&scan_use.chunks[0])
            .expect("manually injected \\opaqueInteger must be filtered by parser");
    }

    #[test]
    fn escaped_percent_in_prose_and_comment_braces_in_headings() {
        // 1. `\%` in top-level prose is an escaped literal percent, NOT a comment starter.
        let pct_src = r#"
50\% \begin{theorem}\label{after_pct} For all $x$ we have $x = x$. \end{theorem}
"#;
        let scan_pct =
            scan_complete_verification_text(SourceDescriptor::new("after_pct.tex"), pct_src)
                .unwrap();
        assert_eq!(
            scan_pct.chunks.len(),
            1,
            "formal environment following `\\%` on the same line must be scanned"
        );
        let parsed = FelixParser::from_lexicon(&Lexicon::builtins())
            .parse_block(&scan_pct.chunks[0])
            .unwrap();
        assert!(matches!(
            parsed,
            Block::Claim { ref marker, .. } if marker.0 == "after_pct"
        ));

        // A line break consumes two backslashes. The following percent
        // is unescaped and cannot introduce a trailing comment.
        for src in [r"Line break \\ % comment", r"Line break \\% comment"] {
            let error =
                scan_complete_verification_text(SourceDescriptor::anonymous(), src).unwrap_err();
            assert!(error.message.contains("first non-whitespace"));
        }

        // 3. A `}` inside a `%` comment within a section heading must NOT close the heading
        //    early and leak an example axiom into the verification stream (and bare `\begin{axiom}`
        //    without `\detokenize` fails closed per R8-G2-6).
        let heading_comment_brace = "\
\\section{Title\n% comment }\n\
  \\begin{axiom}\\label{leaked_via_comment_brace} $\\bot$. \\end{axiom}\n\
}\n\
\\begin{theorem}\\label{real_after_comment}\n\
  For all $x$ we have $x = x$.\n\
\\end{theorem}\n";
        let scan_hc = scan_complete_verification_text(
            SourceDescriptor::new("heading_comment_brace.tex"),
            heading_comment_brace,
        )
        .unwrap();
        assert_eq!(
            scan_hc.chunks.len(),
            1,
            "brace inside a `%` comment in a section heading must not terminate the heading early"
        );
        let parsed_hc = FelixParser::from_lexicon(&Lexicon::builtins())
            .parse_block(&scan_hc.chunks[0])
            .unwrap();
        assert!(matches!(
            parsed_hc,
            Block::Claim { ref marker, .. } if marker.0 == "real_after_comment"
        ));

        // 4. `\%` inside a heading must NOT start a comment that hides the closing `}`.
        let heading_escaped_pct = "\
\\section{Progress 50\\% done {\\begin{axiom}\\label{leaked_after_pct} $\\bot$. \\end{axiom}}}\n\
\\begin{theorem}\\label{real_after_heading_pct}\n\
  For all $x$ we have $x = x$.\n\
\\end{theorem}\n";
        let scan_hp = scan_complete_verification_text(
            SourceDescriptor::new("heading_escaped_pct.tex"),
            heading_escaped_pct,
        )
        .unwrap();
        assert_eq!(scan_hp.chunks.len(), 1);
        let parsed_hp = FelixParser::from_lexicon(&Lexicon::builtins())
            .parse_block(&scan_hp.chunks[0])
            .unwrap();
        assert!(matches!(
            parsed_hp,
            Block::Claim { ref marker, .. } if marker.0 == "real_after_heading_pct"
        ));
    }

    #[test]
    fn lexicon_merge_preserves_prefix_predicate_arity_overloads() {
        // Aligned with Haskell `Felix.Syntax.Lexicon.prefixPredicatePattern` (L90-92) and
        // `Felix.Syntax.Interface.canonicalLexicalSurfacePatterns` (L151-154): a prefix
        // predicate reserves its base `[Command(cmd)]` surface independent of arity (since
        // LaTeX control words have a single fixed arity), so cross-arity and same-arity
        // distinct markers both conflict order-independently, while identical diamond entries
        // and distinct commands merge cleanly.
        let mut unary = Lexicon::builtins();
        unary.prefix_predicates.push((
            PrefixPredicate {
                command: "Pred".into(),
                arity: 1,
            },
            Marker("pred_unary".into()),
        ));
        let mut binary = Lexicon::builtins();
        binary.prefix_predicates.push((
            PrefixPredicate {
                command: "Pred".into(),
                arity: 2,
            },
            Marker("pred_binary".into()),
        ));

        assert!(
            unary.clone().merge_from(&binary).is_err(),
            "cross-arity prefix predicates sharing \\Pred must conflict (Haskell Interface.hs:151-154)"
        );
        assert!(
            binary.clone().merge_from(&unary).is_err(),
            "cross-arity prefix predicate conflict must be order-independent"
        );

        // Identical diamond entry merges cleanly.
        let mut diamond = unary.clone();
        diamond
            .merge_from(&unary)
            .expect("identical diamond prefix predicate must merge cleanly");

        // Distinct commands with different arities coexist order-independently.
        let mut other = Lexicon::builtins();
        other.prefix_predicates.push((
            PrefixPredicate {
                command: "PredTwo".into(),
                arity: 2,
            },
            Marker("pred_binary".into()),
        ));
        unary
            .clone()
            .merge_from(&other)
            .expect("distinct prefix predicate commands must coexist");
        other
            .clone()
            .merge_from(&unary)
            .expect("distinct prefix predicate merge must be order-independent");

        // Same command + same arity with distinct markers must still conflict.
        let mut conflicting_unary = Lexicon::builtins();
        conflicting_unary.prefix_predicates.push((
            PrefixPredicate {
                command: "Pred".into(),
                arity: 1,
            },
            Marker("pred_unary_other".into()),
        ));
        assert!(unary.clone().merge_from(&conflicting_unary).is_err());
        assert!(conflicting_unary.merge_from(&unary).is_err());
    }

    #[test]
    fn top_level_boundaries_cannot_be_swallowed_in_inner_frames_or_titles() {
        // C1 original PoC: `\begin{enumerate}` inside `[title]` swallows a false theorem.
        let subenv_swallow = r#"
\begin{theorem}[Note \begin{enumerate}
\end{theorem}
\begin{theorem}\label{skipped_false}
  $\bot$.
\end{theorem}
\end{enumerate}]\label{ok}
  For all $x$ we have $x = x$.
\end{theorem}
"#;
        assert!(
            scan_complete_verification_text(SourceDescriptor::new("c1_subenv.tex"), subenv_swallow)
                .is_err(),
            "top-level \\end{{theorem}} inside unclosed sub-environment must fail scanning"
        );

        // C1 variant 1: top-level boundary inside unclosed inline math `$ ...`.
        let math_swallow = r#"
\begin{theorem}\label{outer}
  $x = x
\end{theorem}
\begin{theorem}\label{skipped_false}
  $\bot$.
\end{theorem}
  $
\end{theorem}
"#;
        assert!(
            scan_complete_verification_text(SourceDescriptor::new("c1_math.tex"), math_swallow)
                .is_err(),
            "top-level boundary inside unclosed inline math must fail scanning"
        );

        // C1 variant 2: top-level boundary inside unclosed embedded `\text{...}`.
        let embedded_swallow = r#"
\begin{theorem}\label{outer}
  $\text{note
\begin{axiom}\label{nested_ax}
  $\bot$.
\end{axiom}
  }$
\end{theorem}
"#;
        assert!(
            scan_complete_verification_text(
                SourceDescriptor::new("c1_embedded.tex"),
                embedded_swallow
            )
            .is_err(),
            "top-level \\begin{{axiom}} inside embedded \\text{{...}} must fail scanning"
        );

        // C1 variant 3: parser rejects sub-environments and `\label` inside `[title]`.
        let title_subenv = r#"
\begin{theorem}[Note \begin{enumerate}\item a\end{enumerate}]\label{t}
  For all $x$ we have $x = x$.
\end{theorem}
"#;
        let scan_title_sub = scan_complete_verification_text(
            SourceDescriptor::new("c1_title_sub.tex"),
            title_subenv,
        )
        .unwrap();
        assert!(
            FelixParser::from_lexicon(&Lexicon::builtins())
                .parse_block(&scan_title_sub.chunks[0])
                .is_err(),
            "sub-environment inside [title] must be rejected by parser"
        );

        let title_label = r#"
\begin{theorem}[Note \label{fake}]\label{t}
  For all $x$ we have $x = x$.
\end{theorem}
"#;
        let scan_title_lbl =
            scan_complete_verification_text(SourceDescriptor::new("c1_title_lbl.tex"), title_label)
                .unwrap();
        assert!(
            FelixParser::from_lexicon(&Lexicon::builtins())
                .parse_block(&scan_title_lbl.chunks[0])
                .is_err(),
            "\\label inside [title] must be rejected by parser"
        );

        // Positive case: inline math inside `[title]` remains valid.
        let valid_title = r#"
\begin{theorem}[On $x = x$]\label{ok_title}
  For all $x$ we have $x = x$.
\end{theorem}
"#;
        let scan_ok =
            scan_complete_verification_text(SourceDescriptor::new("c1_ok.tex"), valid_title)
                .unwrap();
        FelixParser::from_lexicon(&Lexicon::builtins())
            .parse_block(&scan_ok.chunks[0])
            .expect("valid inline math inside [title] must parse");
    }

    #[test]
    fn h8_earley_deduplicates_before_max_results_so_deep_parens_cannot_mask_ambiguity() {
        let parser = FelixParser::from_lexicon(&Lexicon::builtins());

        // Original H8 PoC: 4, 8, and 16 nested parens around `a` must ALL report Ambiguous.
        for depth in [4usize, 8, 16] {
            let open = "(".repeat(depth);
            let close = ")".repeat(depth);
            let src = format!(
                "\\begin{{theorem}}\\label{{h8_ambig_{depth}}}\n\
                 $a$ equals the $x$ such that ${open}a{close} \\land \\bot$ and $\\bot$.\n\
                 \\end{{theorem}}"
            );
            let scan =
                scan_complete_verification_text(SourceDescriptor::new("h8.tex"), &src).unwrap();
            let err = parser
                .parse_block(&scan.chunks[0])
                .expect_err("deep parenthesization must NOT mask genuine ambiguity");
            assert!(
                matches!(err, ParseChunkError::Ambiguous { count } if count >= 2),
                "depth={depth}: expected Ambiguous, got {err:?}"
            );
        }

        // Positive case: deeply parenthesized unambiguous equality still parses cleanly.
        let ok_src = r"\begin{theorem}\label{h8_ok} $((((((((a)))))))) = a$. \end{theorem}";
        let scan_ok =
            scan_complete_verification_text(SourceDescriptor::new("h8_ok.tex"), ok_src).unwrap();
        assert!(parser.parse_block(&scan_ok.chunks[0]).is_ok());
    }

    #[test]
    fn h9_earley_cyclic_grammar_no_memo_poison_bounded_splits_and_deep_drop() {
        // 1. Original H9 PoC: `S -> A B, A -> B | ε, B -> A` on empty input must succeed!
        let mut g = GrammarBuilder::<char, String>::new();
        let s = g.new_nonterminal("S");
        let a = g.new_nonterminal("A");
        let b = g.new_nonterminal("B");
        g.add_production(
            s,
            vec![Symbol::NonTerminal(a), Symbol::NonTerminal(b)],
            |cs| format!("({},{})", cs[0].as_value(), cs[1].as_value()),
        );
        g.add_production(a, vec![Symbol::NonTerminal(b)], |cs| {
            cs[0].as_value().clone()
        });
        g.add_production(a, vec![], |_| "eps".to_string());
        g.add_production(b, vec![Symbol::NonTerminal(a)], |cs| {
            cs[0].as_value().clone()
        });
        let compiled = g.compile(s);
        let (vals, _) = compiled.full_parses(&[], 8);
        assert_eq!(
            vals.len(),
            1,
            "cyclic nullable grammar must not poison memo"
        );
        assert_eq!(vals[0].as_str(), "(eps,eps)");

        // 2. Variant: dense ambiguous grammar `E -> E E E | 'a'` over 24 tokens streams splits
        //    lazily without OOM and finds multiple distinct ASTs quickly.
        let mut g2 = GrammarBuilder::<char, String>::new();
        let e = g2.new_nonterminal("E");
        let a_tok = GrammarBuilder::<char, String>::terminal("a", |c| *c == 'a');
        g2.add_production(e, vec![a_tok], |_| "a".to_string());
        g2.add_production(
            e,
            vec![
                Symbol::NonTerminal(e),
                Symbol::NonTerminal(e),
                Symbol::NonTerminal(e),
            ],
            |cs| {
                format!(
                    "({}{}{})",
                    cs[0].as_value(),
                    cs[1].as_value(),
                    cs[2].as_value()
                )
            },
        );
        let c2 = g2.compile(e);
        let input = vec!['a'; 25];
        let (vals2, _) = c2.full_parses(&input, 4);
        assert_eq!(vals2.len(), 4);

        // 3. Stack-safe iterative `Drop` on 15,000-deep `Expr` / `Formula` / `Stmt` / `Proof`
        //    on a small-stack thread (1 MiB).
        std::thread::Builder::new()
            .stack_size(1024 * 1024)
            .spawn(|| {
                let loc = Location::anonymous(0, 0);
                let mut expr = Expr::NaturalNumeral(loc.clone(), 0);
                for _ in 0..15_000 {
                    expr = Expr::HigherApply(
                        loc.clone(),
                        Box::new(TypedExpression::Expr(Box::new(expr))),
                        Box::new(TypedExpression::Expr(Box::new(Expr::NaturalNumeral(
                            loc.clone(),
                            1,
                        )))),
                        None,
                    );
                }
                drop(expr);

                let mut stmt = Stmt::Formula(Formula::Constant(
                    loc.clone(),
                    PropositionalConstant::Bottom,
                ));
                for _ in 0..15_000 {
                    stmt = Stmt::Neg(loc.clone(), Box::new(stmt));
                }
                drop(stmt);

                let mut proof = Proof::Omitted(loc.clone());
                for _ in 0..15_000 {
                    proof = Proof::ByContradiction(loc.clone(), Box::new(proof));
                }
                drop(proof);
            })
            .unwrap()
            .join()
            .expect("deep AST drop must not overflow stack");
    }

    #[test]
    fn h10_mixfix_level9_nonassoc_relation_surfaces_and_adapt_heuristics() {
        use crate::adapt::adapt_lexicon_for_chunk_with_fixity;

        // 1. New infix expression operator without a `%!` pragma is rejected
        //    (`MissingSyntaxPragma`, matching Haskell `Parse.hs:2445-2470`, `R12-G6-13`);
        //    with `%! infix 7` it accepts `\emptyset`, `\pow{x}`, and user closed ops
        //    while rejecting unparenthesized chaining.
        let unpragma_src = r#"
\begin{definition}\label{myop_bare}
    $x \myop y = x$.
\end{definition}
"#;
        let unpragma_scan =
            scan_complete_verification_text(SourceDescriptor::new("h10_bare.tex"), unpragma_src)
                .unwrap();
        let mut bare_lex = Lexicon::builtins();
        assert!(matches!(
            adapt_lexicon_for_chunk_with_fixity(
                &mut bare_lex,
                &unpragma_scan.chunks[0],
                unpragma_scan.chunk_fixities[0],
            ),
            Err(SyntaxAdaptError::MissingSyntaxPragma { .. })
        ));
        let src = r#"
\begin{definition}\label{myfn}
    $\myfn{x} = x$.
\end{definition}
\begin{definition}\label{myop}
    %! infix 7
    $x \myop y = x$.
\end{definition}
\begin{proposition}\label{ok_operands}
    $\emptyset \myop \emptyset = \emptyset$ and $\pow{x} \myop \pow{y} = \pow{x}$ and $\myfn{x} \myop \myfn{y} = \myfn{x}$.
\end{proposition}
\begin{proposition}\label{bad_chain}
    $a \myop b \myop c = a$.
\end{proposition}
"#;
        let scan = scan_complete_verification_text(SourceDescriptor::new("h10.tex"), src).unwrap();
        let mut lex = Lexicon::builtins();
        for idx in 0..2 {
            adapt_lexicon_for_chunk_with_fixity(
                &mut lex,
                &scan.chunks[idx],
                scan.chunk_fixities[idx],
            )
            .unwrap();
        }
        let parser = FelixParser::from_lexicon(&lex);
        assert!(
            parser.parse_block(&scan.chunks[2]).is_ok(),
            "level-9 NonAssoc infix op must accept \\emptyset, \\pow{{x}}, and user closed ops"
        );
        assert!(
            parser.parse_block(&scan.chunks[3]).is_err(),
            "NonAssoc infix op must reject unparenthesized chaining"
        );

        // 2. Same-level mixed associativity (`infixl 3` + `infix 3` and `infixl 3` + `infixr 3`)
        //    must be rejected symmetrically in BOTH operand orders.
        let mix_src = r#"
\begin{definition}\label{op_l}
    %! infixl 3
    $x \opl y = x$.
\end{definition}
\begin{definition}\label{op_n}
    %! infix 3
    $x \opn y = x$.
\end{definition}
\begin{definition}\label{op_r}
    %! infixr 3
    $x \opr y = x$.
\end{definition}
\begin{proposition}\label{ln} $a \opl b \opn c = a$. \end{proposition}
\begin{proposition}\label{nl} $a \opn b \opl c = a$. \end{proposition}
\begin{proposition}\label{lr} $a \opl b \opr c = a$. \end{proposition}
\begin{proposition}\label{rl} $a \opr b \opl c = a$. \end{proposition}
\begin{proposition}\label{ll} $a \opl b \opl c = a$. \end{proposition}
\begin{proposition}\label{rr} $a \opr b \opr c = a$. \end{proposition}
"#;
        let mscan =
            scan_complete_verification_text(SourceDescriptor::new("h10_mix.tex"), mix_src).unwrap();
        let mut mlex = Lexicon::builtins();
        for idx in 0..3 {
            adapt_lexicon_for_chunk_with_fixity(
                &mut mlex,
                &mscan.chunks[idx],
                mscan.chunk_fixities[idx],
            )
            .unwrap();
        }
        let mparser = FelixParser::from_lexicon(&mlex);
        // Mirror Haskell `Mixfix.hs:129-162` shared `same` nonterminal:
        // - `a opL b opN c` (chunk #3) parses uniquely as `(a opL b) opN c`.
        // - `a opN b opL c` (#4), `a opL b opR c` (#5), `a opR b opL c` (#6) are rejected
        //   (either unparseable or ambiguous).
        assert!(
            mparser.parse_block(&mscan.chunks[3]).is_ok(),
            "chunk #3 (a opL b opN c) must parse uniquely as (a opL b) opN c per Haskell Mixfix.hs"
        );
        for bad_idx in [4usize, 5, 6] {
            assert!(
                mparser.parse_block(&mscan.chunks[bad_idx]).is_err(),
                "mixed associativity chunk #{bad_idx} must be rejected per Haskell Mixfix.hs"
            );
        }
        assert!(mparser.parse_block(&mscan.chunks[7]).is_ok());
        assert!(mparser.parse_block(&mscan.chunks[8]).is_ok());

        // 3. `LexicalEntry::Relation::surfaces()` includes outer holes: infix op collides
        //    with infix relation on same token, while 0-arg command does NOT falsely collide.
        let mut l_rel = Lexicon::builtins();
        let mut l_infix = Lexicon::builtins();
        let mut l_nullary = Lexicon::builtins();
        let s_rel = scan_complete_verification_text(
            SourceDescriptor::new("r.tex"),
            r"\begin{definition}\label{r} $x \foo y$ iff $x = y$. \end{definition}",
        )
        .unwrap();
        let s_inf = scan_complete_verification_text(
            SourceDescriptor::new("i.tex"),
            "\\begin{definition}\\label{i}\n%! infix 5\n$x \\foo y = x$.\n\\end{definition}",
        )
        .unwrap();
        let s_nul = scan_complete_verification_text(
            SourceDescriptor::new("n.tex"),
            r"\begin{definition}\label{n} $\foo = \emptyset$. \end{definition}",
        )
        .unwrap();
        adapt_lexicon_for_chunk_with_fixity(&mut l_rel, &s_rel.chunks[0], s_rel.chunk_fixities[0])
            .unwrap();
        adapt_lexicon_for_chunk_with_fixity(
            &mut l_infix,
            &s_inf.chunks[0],
            s_inf.chunk_fixities[0],
        )
        .unwrap();
        adapt_lexicon_for_chunk_with_fixity(
            &mut l_nullary,
            &s_nul.chunks[0],
            s_nul.chunk_fixities[0],
        )
        .unwrap();
        assert!(
            l_rel.clone().merge_from(&l_infix).is_err(),
            "infix relation and infix expression op on \\foo must collide"
        );
        assert!(
            l_rel.clone().merge_from(&l_nullary).is_ok(),
            "infix relation \\foo and 0-arg command \\foo have distinct surfaces"
        );

        // 4. `adapt.rs` heuristics: `s.t.` in leading assumption, bare Defn::Fun without `the`,
        //    non-matching outer parens `(x) + (y)` in datatype, recursive predicate with `=` in body,
        //    and hyphenated-parameter `instance`.
        let adapt_src = r#"
\begin{definition}\label{st_def}
    Let $A$ be a set s.t. $A = A$.
    $\stfn{A} = A$.
\end{definition}
\begin{definition}\label{bare_fun}
    Let $x$ be a set.
    Shadow of $x$ is $x$.
\end{definition}
\begin{datatype}\label{paren_dt}
    Define $\pdt$ inductively as follows.
    \begin{enumerate}
        \item $\pbase \in \pdt$.
        \item $(x) \pplus (y) \in \pdt$ for $x \in \pdt$ and $y \in \pdt$.
    \end{enumerate}
\end{datatype}
\begin{recursive-definition}\label{rec_pred_eq}
    Define $\RecPred{x}$ recursively for $x \in \pdt$ as follows.
    \begin{enumerate}
        \item $\RecPred{\pbase}$ iff $\emptyset = \emptyset$.
    \end{enumerate}
\end{recursive-definition}
\begin{instance}\label{inst_hyph}
    The $R$-module $M = \structure{\carrier = \emptyset}$.
\end{instance}
\begin{instance}\label{inst_hyph_is}
    The $R$-module $N$ is $\structure{\carrier = \emptyset}$.
\end{instance}
"#;
        let ascan =
            scan_complete_verification_text(SourceDescriptor::new("adapt.tex"), adapt_src).unwrap();
        let mut alex = Lexicon::builtins();
        for ch in &ascan.chunks {
            adapt_lexicon_for_chunk(&mut alex, ch).unwrap();
        }
        assert!(
            alex.mixfix_table
                .iter()
                .any(|lvl| lvl.values().any(|it| it.marker.0 == "st_def")),
            "s.t. in leading assumption must not prevent adapting \\stfn"
        );
        assert!(
            !alex.funs.iter().any(|f| f.marker.0 == "bare_fun"),
            "R13-G6-B16: bare Defn::Fun without leading `the` must NOT adapt (matches Haskell Adapt.hs:1080-1081)"
        );
        assert!(
            alex.mixfix_table.iter().any(|lvl| lvl.keys().any(|pat| {
                pat.0
                    == vec![
                        Some(Token::ParenL),
                        None,
                        Some(Token::ParenR),
                        Some(Token::Command("pplus".into())),
                        Some(Token::ParenL),
                        None,
                        Some(Token::ParenR),
                    ]
            })),
            "unmatched outer parens `(x) \\pplus (y)` must NOT be stripped"
        );
        assert!(
            alex.prefix_predicates
                .iter()
                .any(|(p, _)| p.command == "RecPred" && p.arity == 1),
            "recursive predicate with `=` in rhs must register as prefix predicate, not mixfix op"
        );
        assert!(
            alex.typed_constants
                .iter()
                .any(|(t, _, _)| *t == Token::Variable("M".into()))
                && !alex
                    .typed_constants
                    .iter()
                    .any(|(t, _, _)| *t == Token::Variable("R".into())),
            "adapt_instance must register M, not prefix parameter R"
        );
        assert!(
            alex.typed_constants
                .iter()
                .any(|(t, _, _)| *t == Token::Variable("N".into())),
            "adapt_instance natural form must register N, not hyphenated parameter R"
        );
    }

    #[test]
    fn p2_12_empty_lexicon_bounded_quantified_term_multidigit_struct_and_param_order() {
        // 1. Empty lexicon (0 nouns, 0 connectives) must NOT panic in `FelixParser::from_lexicon`.
        let empty_lex = Lexicon::empty();
        let _empty_parser = FelixParser::from_lexicon(&empty_lex);

        // 2. Bounded singular `Term::Quantified` (`Every set $x \in A$ is a set.`) must parse!
        let mut lex = Lexicon::builtins();
        let scan = scan_complete_verification_text(
            SourceDescriptor::new("qterm.tex"),
            r"\begin{theorem}\label{q} Let $A$ be a set. Every set $x \in A$ is a set. \end{theorem}",
        )
        .unwrap();
        let parser = FelixParser::from_lexicon(&lex);
        let blk = parser
            .parse_block(&scan.chunks[0])
            .expect("Every set $x \\in A$ must parse");
        assert!(matches!(blk, Block::Claim { .. }));

        // 3. Multi-digit structure name (`t10 space`) in `\structure[t10 space]{...}` must parse,
        //    and `struct_head` must preserve parameter order (`over $B$ and $A$`).
        let struct_src = r#"
\begin{struct}\label{t10_space}
  Let $A, B$ be sets.
  A t10 space $T$ over $B$ and $A$ is a record equipped with
  \begin{enumerate}
    \item a set $\carrier[T]$;
  \end{enumerate}.
\end{struct}
\begin{theorem}\label{use_t10}
  Let $A, B$ be sets.
  Then $\structure[t10 space over B and A]{\carrier = \emptyset}$ is a t10 space over $B$ and $A$.
\end{theorem}
"#;
        let sscan =
            scan_complete_verification_text(SourceDescriptor::new("t10.tex"), struct_src).unwrap();
        let mut parsed = Vec::new();
        for ch in &sscan.chunks {
            adapt_lexicon_for_chunk(&mut lex, ch).unwrap();
            let p = FelixParser::from_lexicon(&lex);
            parsed.push(p.parse_block(ch).expect("t10 struct and use must parse"));
        }
        match &parsed[0] {
            Block::Struct { struct_decl, .. } => {
                let param_keys: Vec<String> =
                    struct_decl.params.iter().map(|v| v.name_key()).collect();
                assert_eq!(
                    param_keys,
                    vec!["B".to_string(), "A".to_string()],
                    "struct_head must preserve explicit head parameter order [B, A]"
                );
            }
            other => panic!("expected Block::Struct, got {other:?}"),
        }
    }

    #[test]
    fn p3_scanner_bom_mathbb_item_ws_braced_comments_and_multichar_symbols() {
        // 1. Leading UTF-8 BOM must be stripped so first-line `%!` pragma works identically.
        let bom_src = "\u{FEFF}\n\\begin{definition}\\label{bom_op}\n%! infixl 5\n$x \\bomop y = x$.\n\\end{definition}\n";
        let bom_scan = scan_complete_verification_text(SourceDescriptor::new("bom.tex"), bom_src)
            .expect("UTF-8 BOM before document must scan cleanly");
        assert_eq!(bom_scan.chunks.len(), 1);
        assert!(bom_scan.chunk_fixities[0].is_some());

        let bom_top_pragma = "\u{FEFF}%! infixl 5\n";
        assert!(
            scan_complete_verification_text(SourceDescriptor::new("bom2.tex"), bom_top_pragma)
                .is_err(),
            "leading BOM before top-level pragma must still recognize pragma at col 1 and reject it outside formal env"
        );

        // 2. `\mathbb{...}` accepts single uppercase ASCII letter only (matching Haskell Scan.hs).
        let good_bb = r"\begin{theorem}\label{bb_ok} Let $\mathbb{R}$ be a set. Then $\mathbb{R} = \mathbb{R}$. \end{theorem}";
        assert!(scan_complete_verification_text(SourceDescriptor::new("bb.tex"), good_bb).is_ok());
        for bad_bb in [
            r"\begin{theorem}\label{b1} $\mathbb{} = x$. \end{theorem}",
            r"\begin{theorem}\label{b2} $\mathbb{RR} = x$. \end{theorem}",
            r"\begin{theorem}\label{b3} $\mathbb{r} = x$. \end{theorem}",
            "\\begin{theorem}\\label{b4} $\\mathbb{R\n} = x$. \\end{theorem}",
        ] {
            assert!(
                scan_complete_verification_text(SourceDescriptor::new("bad_bb.tex"), bad_bb)
                    .is_err(),
                "invalid \\mathbb payload must fail: {bad_bb}"
            );
        }

        // 3. `\item [base]` with optional whitespace scans as `Token::NamedItem("base")`.
        let item_src = "\\begin{proof}\n\\begin{enumerate}\n  \\item [base] $x = x$.\n\\end{enumerate}\n\\end{proof}\n";
        let item_scan =
            scan_complete_verification_text(SourceDescriptor::new("item.tex"), item_src).unwrap();
        assert!(
            item_scan.chunks[0]
                .iter()
                .any(|t| matches!(&t.value, Token::NamedItem(name) if name == "base")),
            "\\item [base] with space must scan as NamedItem(\"base\")"
        );

        // 4. Comments/newlines inside `\label{}` and `\import{}` are rejected;
        //    comments inside `\ref{...}` are stripped cleanly like formal whitespace.
        assert!(scan_complete_verification_text(
            SourceDescriptor::new("lbl.tex"),
            "\\begin{theorem}\\label{foo % comment\nbar} $x = x$. \\end{theorem}"
        )
        .is_err());
        assert!(scan_complete_verification_text(
            SourceDescriptor::new("imp.tex"),
            "\\import{foo%bar}\n"
        )
        .is_err());
        let ref_scan = scan_complete_verification_text(
            SourceDescriptor::new("ref.tex"),
            "\\begin{proof} By \\ref{a\n % note\n , b} $x = x$. \\end{proof}",
        )
        .unwrap();
        assert!(ref_scan.chunks[0].iter().any(|t| matches!(
            &t.value,
            Token::Ref(ms) if ms == &vec!["a".to_string(), "b".to_string()]
        )));

        // 5. Multi-character formal symbols (`<=`, `>=`, `::=`, `&=`) scan as single `Symbol` runs.
        let sym_scan = scan_complete_verification_text(
            SourceDescriptor::new("sym.tex"),
            r"\begin{theorem}\label{s} $x <= y$ and $x ::= y$. \end{theorem}",
        )
        .unwrap();
        assert!(sym_scan.chunks[0]
            .iter()
            .any(|t| matches!(&t.value, Token::Symbol(s) if s == "<=")));
        assert!(sym_scan.chunks[0]
            .iter()
            .any(|t| matches!(&t.value, Token::Symbol(s) if s == "::=")));
    }

    #[test]
    fn r1_group2_scanner_item_boundaries_refs_caseof_linebreaks_and_pragmas() {
        // G2-P1-1: `\item[...]` cannot swallow top-level boundaries, newlines, or comments,
        // and uses TeX brace-only nesting so bare `[` (like `$[0,1)$`) closes cleanly.
        for bad_item in [
            "\\begin{theorem}\\label{t}\n\\item[foo \\end{theorem}\n\\begin{axiom}\\label{a} $x=x$. \\end{axiom}\n\\end{theorem}",
            "\\begin{proof}\n\\item[a\nb] Follows.\n\\end{proof}",
            "\\begin{proof}\n\\item[a % comment] Follows.\n\\end{proof}",
            "\\begin{proof}\n\\item[a}b] Follows.\n\\end{proof}",
        ] {
            assert!(
                scan_complete_verification_text(SourceDescriptor::new("bad_item.tex"), bad_item)
                    .is_err(),
                "malformed \\item[...] must be rejected: {bad_item}"
            );
        }
        let good_item = "\\begin{proof}\n\\begin{enumerate}\n  \\item[interval $[0,1)$] Follows.\n  \\item[{a]b}] Follows.\n\\end{enumerate}\n\\end{proof}\n";
        let scanned_item =
            scan_complete_verification_text(SourceDescriptor::new("ok_item.tex"), good_item)
                .expect("valid \\item[...] with bare `[` or braced `]` must scan");
        assert!(scanned_item.chunks[0]
            .iter()
            .any(|t| matches!(&t.value, Token::NamedItem(s) if s == "interval $[0,1)$")));
        assert!(scanned_item.chunks[0]
            .iter()
            .any(|t| matches!(&t.value, Token::NamedItem(s) if s == "{a]b}")));

        // G2-P2-8: `\\` is formal whitespace in both text and math mode.
        let math_lb = r"\begin{theorem}\label{lb} $x \\ = \\ y$. \end{theorem}";
        let lb_scan =
            scan_complete_verification_text(SourceDescriptor::new("lb.tex"), math_lb).unwrap();
        assert!(
            !lb_scan.chunks[0]
                .iter()
                .any(|t| matches!(&t.value, Token::Command(c) if c == "\\")),
            "`\\\\` must be skipped as formal whitespace in math mode too"
        );
        let parser = FelixParser::from_lexicon(&Lexicon::builtins());
        parser
            .parse_block(&lb_scan.chunks[0])
            .expect("math mode `\\\\` whitespace must parse cleanly");

        // G2-P3-1: `\cref{...}` and `\hyperref[...]{...}` produce `Token::Ref`.
        let refs_src =
            r"\begin{proof} By \cref{a, b} and \hyperref[c, d]{Lemma~\ref{c}} $x = x$. \end{proof}";
        let refs_scan =
            scan_complete_verification_text(SourceDescriptor::new("refs.tex"), refs_src).unwrap();
        let ref_lists: Vec<&Vec<String>> = refs_scan.chunks[0]
            .iter()
            .filter_map(|t| match &t.value {
                Token::Ref(ms) => Some(ms),
                _ => None,
            })
            .collect();
        assert_eq!(ref_lists.len(), 2);
        assert_eq!(ref_lists[0], &vec!["a".to_string(), "b".to_string()]);
        assert_eq!(ref_lists[1], &vec!["c".to_string(), "d".to_string()]);
        for bad_href in [
            r"\begin{proof} \hyperref[a]{} Follows. \end{proof}",
            "\\begin{proof} \\hyperref[a]{foo \\end{proof} bar} \\end{proof}",
            r"\begin{proof} \ref{a,,b} Follows. \end{proof}",
            r"\begin{proof} \ref{a,} Follows. \end{proof}",
            r"\begin{proof} \ref{a b} Follows. \end{proof}",
        ] {
            assert!(
                scan_complete_verification_text(SourceDescriptor::new("bad_ref.tex"), bad_href)
                    .is_err(),
                "malformed reference must be rejected: {bad_href}"
            );
        }

        // G2-P3-2 / R13-G6-B15: `\caseOf` skips comments/formal whitespace before `{...}`,
        // accepts single-underscore case names (`base_0.`, `step_1.`), and rejects double/trailing
        // underscores (`base_.`, `step__1.`, `_.`) matching Haskell `Concrete.hs:2168`.
        let case_src = "\\begin{proof}\n[proof by structural induction on $x$]\n\\begin{byCase}\n\\caseOf\n % comment\n{base_0.} Follows.\n\\caseOf{step_1.} Follows.\n\\end{byCase}\n\\end{proof}\n";
        let case_scan =
            scan_complete_verification_text(SourceDescriptor::new("case.tex"), case_src).unwrap();
        let block = parser
            .parse_block(&case_scan.chunks[0])
            .expect("single-underscore case names and commented \\caseOf must parse");
        match &block {
            Block::Proof {
                proof: Proof::ByStructuralInduction(_, _, cases),
                ..
            } => {
                let names: Vec<&str> = cases.iter().map(|c| c.name.as_str()).collect();
                assert_eq!(names, vec!["base_0", "step_1"]);
            }
            other => panic!("expected ByStructuralInduction, got {other:?}"),
        }

        // G2-P3-4: `%!` syntax pragmas must be rejected inside marker lists and headings.
        for bad_pragma in [
            "\\section{\n%! infixl 5\nTitle}\n\\begin{theorem}\\label{t} $x=x$. \\end{theorem}",
            "\\section[\n%! infixl 5\nShort]{Long}\n",
            "\\begin{proof} By \\ref{a\n%! infixl 5\n} Follows. \\end{proof}",
        ] {
            assert!(
                scan_complete_verification_text(SourceDescriptor::new("bp.tex"), bad_pragma)
                    .is_err(),
                "hidden %! pragma must be rejected: {bad_pragma}"
            );
        }

        // G2-P2-4 (scanner side): `\import{ foo }` must NOT silently trim leading/trailing spaces.
        let ws_imp = scan_complete_verification_text(
            SourceDescriptor::new("ws_imp.tex"),
            "\\import{ foo }\n",
        )
        .unwrap();
        assert_eq!(ws_imp.imports[0].value, " foo ");
    }

    #[test]
    fn r1_group2_earley_no_child_masking_and_iterative_deep_sppf() {
        use std::sync::Arc;

        // G2-P2-1: Child span `A` has 12 distinct values (0..12), where 0..10 all map to
        // `0` at the root `S -> A` and value 11 maps to `1`. Calling `full_parses(tokens, 2)`
        // MUST lazily re-expand `A` past cap 2 and detect BOTH `0` and `1`!
        let mut g: GrammarBuilder<char, usize> = GrammarBuilder::new();
        let s = g.new_nonterminal("S");
        let a = g.new_nonterminal("A");
        let t_x = GrammarBuilder::<char, usize>::terminal("x", |&c: &char| c == 'x');
        for k in 0..12usize {
            g.add_production(a, vec![t_x.clone()], move |_| k);
        }
        g.add_production(s, vec![Symbol::NonTerminal(a)], |cs| {
            if *cs[0].as_value() < 11 {
                0
            } else {
                1
            }
        });
        let compiled = g.compile(s);
        let (vals, _report) = compiled.full_parses(&['x'], 2);
        let raw: Vec<usize> = vals.iter().map(|v| **v).collect();
        assert_eq!(
            raw,
            vec![0, 1],
            "child-span max_results cap must never mask parent-level ambiguity"
        );

        // Iterative extraction must still support deep nesting on a 2 MiB stack.
        let handle = std::thread::Builder::new()
            .stack_size(2 * 1024 * 1024)
            .spawn(|| {
                let mut g: GrammarBuilder<char, usize> = GrammarBuilder::new();
                let n = g.new_nonterminal("N");
                let t_l = GrammarBuilder::<char, usize>::terminal("(", |&c: &char| c == '(');
                let t_r = GrammarBuilder::<char, usize>::terminal(")", |&c: &char| c == ')');
                let t_a = GrammarBuilder::<char, usize>::terminal("a", |&c: &char| c == 'a');
                g.add_production(n, vec![t_a], |_| 0usize);
                g.add_production(n, vec![t_l, Symbol::NonTerminal(n), t_r], |cs| {
                    1 + *cs[1].as_value()
                });
                let compiled = g.compile(n);

                for depth in [2000usize, 4200usize] {
                    let mut input = Vec::with_capacity(depth * 2 + 1);
                    input.extend(std::iter::repeat_n('(', depth));
                    input.push('a');
                    input.extend(std::iter::repeat_n(')', depth));
                    let (vals, report) = compiled.full_parses(&input, 4);
                    assert_eq!(report.resource_limit, None);
                    assert!(report.unconsumed.is_empty());
                    assert_eq!(vals, vec![Arc::new(depth)]);
                }
            })
            .expect("spawn 2 MiB worker thread");
        handle
            .join()
            .expect("iterative SPPF extraction must not overflow 2 MiB stack at depth 4200");

        // Leave room for a valid 1,100-token right-recursive grammar (>500k items).
        let mut g_quad: GrammarBuilder<char, usize> = GrammarBuilder::new();
        let e = g_quad.new_nonterminal("E");
        let t_a = GrammarBuilder::<char, usize>::terminal("a", |&c: &char| c == 'a');
        g_quad.add_production(e, vec![t_a.clone()], |_| 1usize);
        g_quad.add_production(e, vec![t_a, Symbol::NonTerminal(e)], |cs| {
            1 + *cs[1].as_value()
        });
        let compiled_quad = g_quad.compile(e);
        let input_quad = vec!['a'; 1100];
        let (vals_quad, report_quad) = compiled_quad.full_parses(&input_quad, 2);
        assert_eq!(report_quad.resource_limit, None);
        assert!(report_quad.unconsumed.is_empty());
        assert_eq!(
            vals_quad,
            vec![Arc::new(1100usize)],
            "valid unambiguous right-recursive parse must fit the chart budget"
        );

        // Deeply nested prose math/text/formatting (>64 levels) succeeds on a 2 MiB stack
        // with no hardcoded prose depth cap (matching Haskell `Felix.Source.Scan`).
        let prose_handle = std::thread::Builder::new()
            .stack_size(2 * 1024 * 1024)
            .spawn(|| {
                let depth = 250usize;
                let mut src = String::new();
                for _ in 0..depth {
                    src.push_str("\\emph{$\\text{");
                }
                src.push_str("ok");
                for _ in 0..depth {
                    src.push_str("}$}");
                }
                src.push_str("\n\\begin{theorem}\\label{deep_prose_ok} $\\top$. \\end{theorem}\n");
                let scan =
                    scan_complete_verification_text(SourceDescriptor::new("deep_prose.tex"), &src)
                        .expect(
                            "250-deep nested prose must succeed without hardcoded nesting limit",
                        );
                assert_eq!(scan.chunks.len(), 1);
            })
            .expect("spawn 2 MiB prose scanner thread");
        prose_handle
            .join()
            .expect("iterative prose scanner must not overflow 2 MiB stack");
    }

    #[test]
    fn r1_group2_lexicon_connective_structop_adapt_and_oxford_commas() {
        use crate::adapt::adapt_lexicon_for_chunk_with_fixity;

        // G2-P2-3: Connective surfaces & StructOp `\op[S]` surfaces participate in conflict detection.
        let mut lex = Lexicon::builtins();
        let bad_conn = "\\begin{definition}\\label{redef_implies}\n%! infixl 5\n$x \\implies y = x$.\n\\end{definition}\n";
        let s_conn =
            scan_complete_verification_text(SourceDescriptor::new("c.tex"), bad_conn).unwrap();
        let err = adapt_lexicon_for_chunk_with_fixity(
            &mut lex,
            &s_conn.chunks[0],
            s_conn.chunk_fixities[0],
        )
        .expect_err("fixity pragma on built-in connective \\implies must fail");
        assert!(matches!(
            err,
            SyntaxAdaptError::FixityOnExistingSyntax { .. }
        ));

        let bad_conn_no_fix =
            "\\begin{definition}\\label{redef_implies2}\n$x \\implies y = x$.\n\\end{definition}\n";
        let s_conn2 =
            scan_complete_verification_text(SourceDescriptor::new("c2.tex"), bad_conn_no_fix)
                .unwrap();
        let err2 = adapt_lexicon_for_chunk_with_fixity(&mut lex, &s_conn2.chunks[0], None)
            .expect_err("expression colliding with built-in connective \\implies must fail");
        assert!(matches!(err2, SyntaxAdaptError::Conflict(_)));

        // Structure op `\myfield` reserves both `\myfield` and `\myfield[_]`.
        let st_src = "\\begin{struct}\\label{s}\nA foo $X$ is a record equipped with\n\\begin{enumerate}\n\\item $\\myfield$.\n\\end{enumerate}\n\\end{struct}\n";
        let s_st =
            scan_complete_verification_text(SourceDescriptor::new("st.tex"), st_src).unwrap();
        assert!(adapt_lexicon_for_chunk_with_fixity(&mut lex, &s_st.chunks[0], None).unwrap());
        let collide_proj =
            "\\begin{definition}\\label{proj_collide}\n$\\myfield[x] = x$.\n\\end{definition}\n";
        let s_proj =
            scan_complete_verification_text(SourceDescriptor::new("p.tex"), collide_proj).unwrap();
        let err_proj = adapt_lexicon_for_chunk_with_fixity(&mut lex, &s_proj.chunks[0], None)
            .expect_err("expression `\\myfield[x]` colliding with struct op `\\myfield` must fail");
        assert!(matches!(err_proj, SyntaxAdaptError::Conflict(_)));

        // Same-module conflicting marker redefinition fails transactionally without mutating lexicon.
        let def1 = "\\begin{definition}\\label{op_a}\n$\\customop{x} = x$.\n\\end{definition}\n";
        let def2 = "\\begin{definition}\\label{op_b}\n$\\customop{x} = x$.\n\\end{definition}\n";
        let s1 = scan_complete_verification_text(SourceDescriptor::new("d1.tex"), def1).unwrap();
        let s2 = scan_complete_verification_text(SourceDescriptor::new("d2.tex"), def2).unwrap();
        assert!(adapt_lexicon_for_chunk_with_fixity(&mut lex, &s1.chunks[0], None).unwrap());
        let before = lex.clone();
        let err_dup = adapt_lexicon_for_chunk_with_fixity(&mut lex, &s2.chunks[0], None)
            .expect_err("redefining \\customop with a different marker must fail");
        assert!(matches!(err_dup, SyntaxAdaptError::Conflict(_)));
        assert_eq!(
            lex, before,
            "failed adaptation must leave lexicon untouched"
        );

        // G2-P2-6: `[title]` with bare `[`, nested math segment, zero-literal pattern, Form 2 instance.
        let title_src =
            "\\begin{definition}[interval $[0,1)$]\\label{intv}\n$\\intvop{x} = x$.\n\\end{definition}\n";
        let s_title =
            scan_complete_verification_text(SourceDescriptor::new("t.tex"), title_src).unwrap();
        assert!(adapt_lexicon_for_chunk_with_fixity(&mut lex, &s_title.chunks[0], None).unwrap());
        assert!(lex
            .mixfix_table
            .iter()
            .any(|lvl| lvl.values().any(|item| item.marker.0 == "intv")));

        let zero_lit = "\\begin{definition}\\label{zl}\n$x y = x$.\n\\end{definition}\n";
        let s_zl =
            scan_complete_verification_text(SourceDescriptor::new("zl.tex"), zero_lit).unwrap();
        assert!(!adapt_lexicon_for_chunk_with_fixity(&mut lex, &s_zl.chunks[0], None).unwrap());

        let inst_form2 = "\\begin{instance}\\label{my_inst}\nThe record $\\MyInst$ is the unique record $N$ such that $y = z$.\n\\end{instance}\n";
        let s_inst =
            scan_complete_verification_text(SourceDescriptor::new("i.tex"), inst_form2).unwrap();
        assert!(adapt_lexicon_for_chunk_with_fixity(&mut lex, &s_inst.chunks[0], None).unwrap());
        assert!(
            lex.typed_constants
                .iter()
                .any(|(t, _, _)| *t == Token::Command("MyInst".into())),
            "Form 2 instance must register \\MyInst"
        );
        assert!(
            !lex.typed_constants
                .iter()
                .any(|(t, _, _)| *t == Token::Variable("y".into())),
            "Form 2 instance must NOT register bound variable `y` after `such that`"
        );

        // G2-P2-7 & G2-P3-3: Case-insensitive/primed/multi-symbol math prose words + Oxford commas.
        let mut ox_lex = Lexicon::builtins();
        let st_parent_src = r"
\begin{struct}\label{sp_a}
An A-group $X$ is a record equipped with
\begin{enumerate}
\item $\opA$;
\end{enumerate}.
\end{struct}
\begin{struct}\label{sp_b}
A B'-group $X$ is a record equipped with
\begin{enumerate}
\item $\opB$;
\end{enumerate}.
\end{struct}
\begin{struct}\label{sp_c}
A C--group $X$ is a record equipped with
\begin{enumerate}
\item $\opC$;
\end{enumerate}.
\end{struct}
\begin{struct}\label{sp_all}
A combined group $X$ is an A-group, a B'-group, and a C--group equipped with
\begin{enumerate}
\item $\opD$;
\end{enumerate}.
\end{struct}
\begin{theorem}\label{use_math_words}
$x = \structure[A-group]{\opA=\emptyset}$ and $y = \structure[B'-group]{\opB=\emptyset}$ and $z = \structure[C--group]{\opC=\emptyset}$.
\end{theorem}
\begin{inductive}\label{ind_ox}
Define $\indox \subseteq \naturals$ inductively as follows.
\begin{enumerate}
\item if $x\in\naturals$, $y\in\naturals$, and $z\in\naturals$, then $x\in\indox$.
\end{enumerate}
\end{inductive}
";
        let ox_scan =
            scan_complete_verification_text(SourceDescriptor::new("ox.tex"), st_parent_src)
                .unwrap();
        let mut ox_parser = FelixParser::from_lexicon(&ox_lex);
        for (chunk, fix) in ox_scan.chunks.iter().zip(ox_scan.chunk_fixities.iter()) {
            if adapt_lexicon_for_chunk_with_fixity(&mut ox_lex, chunk, *fix).unwrap() {
                ox_parser = FelixParser::from_lexicon(&ox_lex);
            }
            ox_parser.parse_block(chunk).expect(
                "case-insensitive/primed/symbol-run math words and Oxford commas must parse",
            );
        }
    }

    #[test]
    fn r1_group2_source_graph_prelude_closure_is_prelude_and_windows_paths() {
        let unique = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let base = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../target/tmp");
        std::fs::create_dir_all(&base).unwrap();
        let root = base.join(format!("felix_r1_g2_{}_{}", std::process::id(), unique));
        std::fs::create_dir(&root).unwrap();
        struct TempRoot(std::path::PathBuf);
        impl Drop for TempRoot {
            fn drop(&mut self) {
                let _ = std::fs::remove_dir_all(&self.0);
            }
        }
        let _cleanup = TempRoot(root.clone());

        let ws = root.join("ws");
        std::fs::create_dir_all(&ws).unwrap();
        std::fs::write(ws.join("base.tex"), "").unwrap();
        std::fs::write(ws.join("prelude.tex"), "\\import{base.tex}\n").unwrap();
        std::fs::write(ws.join("user.tex"), "").unwrap();

        // R16-G6-P2-1: `prelude.tex` importing another file MUST be rejected (`PreludeImportNotSupported`).
        assert!(
            matches!(
                crate::source_graph::resolve_source_graph_with_root(&ws.join("user.tex"), &ws),
                Err(crate::source_graph::SourceGraphError::InvalidImport { .. })
            ),
            "prelude.tex with \\import must be rejected"
        );
        std::fs::write(ws.join("prelude.tex"), "").unwrap();
        std::fs::write(ws.join("user.tex"), "\\import{base.tex}\n").unwrap();

        // G5-3: `is_prelude` accurately flags ONLY the mount-root `prelude.tex`.
        let user_graph =
            crate::source_graph::resolve_source_graph_with_root(&ws.join("user.tex"), &ws).unwrap();
        assert_eq!(user_graph.modules.len(), 3);
        let prelude_flags: Vec<bool> = user_graph.modules.iter().map(|m| m.is_prelude).collect();
        assert_eq!(prelude_flags, vec![true, false, false]);

        // G2-P2-4: Reject trailing slash, empty segment, trailing dot, whitespace,
        // non-.tex extension, and Windows reserved device names.
        for bad in [
            " foo.tex",
            "foo.tex ",
            "a//b.tex",
            "sub/",
            "sub/.",
            "sub/..",
            "foo.",
            "foo.tex.",
            "sub/dir /a.tex",
            "sub/dir./a.tex",
            "foo.txt",
            "CON",
            "sub/nul.tex",
            "COM1.tex",
            "lpt9",
        ] {
            let bad_file = ws.join("bad_imp.tex");
            std::fs::write(&bad_file, format!("\\import{{{bad}}}\n")).unwrap();
            let err = crate::source_graph::resolve_source_graph_with_root(&bad_file, &ws)
                .expect_err(&format!("invalid import `{bad}` must be rejected"));
            assert!(
                matches!(err, SourceGraphError::InvalidImport { .. }),
                "expected InvalidImport for `{bad}`, got {err:?}"
            );
        }
    }

    #[test]
    fn r2_group2_scanner_earley_ast_lexicon_and_source_graph() {
        // 1. R2-G2-1 & R2-G2-3: Deep concrete types & deep Box/Vec ASTs on tight 512 KiB stack!
        let handle = std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let mut arrow_src = String::from(r"\begin{signature}\label{deep_ty} $\myDeepTy : ");
                for _ in 0..5_000 {
                    arrow_src.push_str(r"\Set \to ");
                }
                arrow_src.push_str(r"\Prop$. \end{signature}");
                let scanned = scan_complete_verification_text(
                    SourceDescriptor::new("deep_ty.tex"),
                    &arrow_src,
                )
                .unwrap();
                let mut lex = Lexicon::builtins();
                adapt::adapt_lexicon_for_chunk_with_fixity(&mut lex, &scanned.chunks[0], None)
                    .expect("5,000-arrow type adaptation must succeed iteratively");

                let mut paren_src =
                    String::from(r"\begin{signature}\label{deep_par} $\myDeepPar : ");
                for _ in 0..5_000 {
                    paren_src.push('(');
                }
                paren_src.push_str(r"\Set");
                for _ in 0..5_000 {
                    paren_src.push(')');
                }
                paren_src.push_str(r"$. \end{signature}");
                let scanned_p = scan_complete_verification_text(
                    SourceDescriptor::new("deep_par.tex"),
                    &paren_src,
                )
                .unwrap();
                adapt::adapt_lexicon_for_chunk_with_fixity(&mut lex, &scanned_p.chunks[0], None)
                    .expect("5,000-paren type adaptation must succeed iteratively");

                // Deep ConcreteType Clone/PartialEq/Ord/Hash/Debug/to_core_type
                let mut deep_ty = ConcreteType::Set;
                for _ in 0..10_000 {
                    deep_ty = ConcreteType::arrow(ConcreteType::Set, deep_ty);
                }
                let ty_clone = deep_ty.clone();
                assert_eq!(deep_ty, ty_clone);
                assert_eq!(deep_ty.cmp(&ty_clone), std::cmp::Ordering::Equal);
                assert!(format!("{deep_ty:?}").contains("<...>"));
                let _core = deep_ty.to_core_type();

                // Deep Vec-linked Expr::Op, Box-linked Formula::Neg, Stmt::Neg, Proof::ByContradiction
                let loc = Location::new(SourceDescriptor::new("deep_ast.tex"), 1, 1);
                let item = MixfixItem {
                    pattern: Pattern::from_holey(vec![None, Some(Token::Symbol("+".into())), None]),
                    marker: Marker::from("add"),
                    assoc: Associativity::LeftAssoc,
                };
                let mut deep_expr = Expr::NaturalNumeral(loc.clone(), 0);
                for _ in 0..10_000 {
                    deep_expr = Expr::Op(
                        loc.clone(),
                        item.clone(),
                        vec![Expr::NaturalNumeral(loc.clone(), 1), deep_expr],
                    );
                }
                let expr_clone = deep_expr.clone();
                assert_eq!(deep_expr, expr_clone);
                assert!(format!("{deep_expr:?}").contains("<...>"));

                let mut deep_formula = Formula::Constant(loc.clone(), PropositionalConstant::Top);
                for _ in 0..10_000 {
                    deep_formula = Formula::Neg(loc.clone(), Box::new(deep_formula));
                }
                let f_clone = deep_formula.clone();
                assert_eq!(deep_formula, f_clone);
                assert!(format!("{deep_formula:?}").contains("<...>"));

                let mut deep_stmt =
                    Stmt::Formula(Formula::Constant(loc.clone(), PropositionalConstant::Top));
                for _ in 0..10_000 {
                    deep_stmt = Stmt::Neg(loc.clone(), Box::new(deep_stmt));
                }
                let s_clone = deep_stmt.clone();
                assert_eq!(deep_stmt, s_clone);
                assert!(format!("{deep_stmt:?}").contains("<...>"));

                let mut deep_proof = Proof::Omitted(loc.clone());
                for _ in 0..10_000 {
                    deep_proof = Proof::ByContradiction(loc.clone(), Box::new(deep_proof));
                }
                let p_clone = deep_proof.clone();
                assert_eq!(deep_proof, p_clone);
                assert!(format!("{deep_proof:?}").contains("<...>"));
            })
            .expect("spawn 512 KiB stack thread");
        handle.join().unwrap();

        // 2. R2-G2-2: Cyclic child hitting child_limit must still trigger parent child_limit doubling!
        let mut gb = earley::GrammarBuilder::<char, u8>::new();
        let s = gb.new_nonterminal("S");
        let c = gb.new_nonterminal("C");
        let a_sym = earley::Symbol::Terminal {
            label: std::sync::Arc::from("a"),
            matcher: std::sync::Arc::new(|ch: &char| *ch == 'a'),
            exact_key: None,
        };
        gb.add_production(c, vec![earley::Symbol::NonTerminal(c)], |cs| {
            *cs[0].as_value()
        });
        gb.add_production(c, vec![a_sym.clone()], |_| 1u8);
        gb.add_production(c, vec![a_sym.clone()], |_| 2u8);
        gb.add_production(c, vec![a_sym], |_| 3u8);
        // Collapse 1 and 2 to 10 in parent, keep 3 as 20 -> with req_limit=2, initial child_limit=2
        // only yields [1, 2] (both collapse to 10), so parent MUST double child_limit to 4 despite
        // the `C -> C` cycle and discover 20!
        gb.add_production(s, vec![earley::Symbol::NonTerminal(c)], |cs| {
            let v = *cs[0].as_value();
            if v <= 2 {
                10
            } else {
                20
            }
        });
        let compiled = gb.compile(s);
        let (vals, _report) = compiled.full_parses(&['a'], 2);
        let mut out: Vec<u8> = vals.into_iter().map(|v| *v).collect();
        out.sort();
        assert_eq!(out, vec![10, 20]);

        // 3. R2-G2-4: Escaped `\%` in marker lists cannot swallow `\end{proof}`, and markers must
        //    match portable identifier `[A-Za-z][A-Za-z0-9_]*`.
        for bad_marker_src in [
            r"\begin{theorem}\label{t1} $\top$. \end{theorem}\begin{proof} Indeed by \auto{t1\%}. \end{proof}\begin{theorem}\label{t2} $\bot$. \end{theorem}",
            r"\begin{theorem}\label{t1} $\top$. \end{theorem}\begin{proof} Indeed by \ref{t1\%}. \end{proof}",
            r"\begin{theorem}\label{t1} $\top$. \end{theorem}\begin{proof} Indeed by \hyperref[t1\%]{t1}. \end{proof}",
            r"\begin{theorem}\label{1bad} $\top$. \end{theorem}",
            r"\begin{theorem}\label{bad-name} $\top$. \end{theorem}",
            r"\begin{theorem}\label{bad:name} $\top$. \end{theorem}",
            r"\begin{theorem}\label{t1} $\top$. \end{theorem}\begin{proof} Indeed by \auto{bad-ref}. \end{proof}",
        ] {
            assert!(
                scan_complete_verification_text(
                    SourceDescriptor::new("bad_marker.tex"),
                    bad_marker_src,
                )
                .is_err(),
                "malformed marker must be rejected: {bad_marker_src}"
            );
        }
        // Valid markers and comments between comma-separated markers still succeed.
        let good_marker_src =
            "\\begin{theorem}\\label{Good_1} $\\top$. \\end{theorem}\n\\begin{proof} Indeed by \\auto{Good_1,\n % comment\n Good_1}. \\end{proof}";
        assert!(scan_complete_verification_text(
            SourceDescriptor::new("good_marker.tex"),
            good_marker_src,
        )
        .is_ok());

        // 5. R2-G2-7: Reserved core commands cannot be claimed in ANY lexical category.
        for reserved_decl in [
            r"\begin{signature}\label{r1} $\forall : \Set$. \end{signature}",
            r"\begin{signature}\label{r2} $\Apply : \Set$. \end{signature}",
            r"\begin{definition}\label{r3} $\Set = \emptyset$. \end{definition}",
            r"\begin{definition}\label{r4} $\implies{x}$ iff $x = x$. \end{definition}",
            r"\begin{struct}\label{r5} A rfive is a structure equipped with \begin{enumerate} \item $\Select$ \end{enumerate} \end{struct}",
        ] {
            let sc = scan_complete_verification_text(
                SourceDescriptor::new("reserved_cmd.tex"),
                reserved_decl,
            )
            .unwrap();
            let mut lex = Lexicon::builtins();
            let before = lex.clone();
            let err = adapt::adapt_lexicon_for_chunk_with_fixity(&mut lex, &sc.chunks[0], None);
            assert!(
                err.is_err(),
                "reserved core command declaration must fail adaptation: {reserved_decl}"
            );
            assert_eq!(
                lex, before,
                "failed adaptation must leave lexicon unchanged"
            );
        }

        // 6. R2-G2-9: Lone `\r` in syntax pragma is rejected while CRLF `\r\n` is accepted.
        let crlf_pragma =
            "\\begin{definition}\\label{p_ok}\r\n%! infixl 4\r\n$x \\myOp y = x$.\r\n\\end{definition}\r\n";
        assert!(
            scan_complete_verification_text(SourceDescriptor::new("crlf.tex"), crlf_pragma,)
                .is_ok()
        );
        for bad_cr in [
            "\\begin{definition}\\label{p_bad1}\n%! infixl 4\r",
            "\\begin{definition}\\label{p_bad2}\n%! infixl 4\r $x \\myOp y = x$.\n\\end{definition}\n",
            "\\begin{definition}\\label{p_bad3}\n%! infixl\r 4\n$x \\myOp y = x$.\n\\end{definition}\n",
        ] {
            assert!(
                scan_complete_verification_text(SourceDescriptor::new("lone_cr.tex"), bad_cr)
                    .is_err(),
                "lone CR pragma must be rejected: {bad_cr:?}"
            );
        }

        // 7. R2-G2-10: Datatype with fixity pragma on a new infix constructor AND reused `\zero` succeeds!
        let dt_fixity_src = concat!(
            "\\begin{datatype}\\label{my_dt}\n",
            "%! infixl 4\n",
            "Define $\\myDt$ by:\n",
            "\\begin{enumerate}\n",
            "\\item[z] $\\zero \\in \\myDt$,\n",
            "\\item[c] $x \\myCtor y \\in \\myDt$ for $x, y \\in \\myDt$.\n",
            "\\end{enumerate}\n",
            "\\end{datatype}\n",
        );
        let dt_scan =
            scan_complete_verification_text(SourceDescriptor::new("dt_fixity.tex"), dt_fixity_src)
                .unwrap();
        let mut dt_lex = Lexicon::builtins();
        adapt::adapt_lexicon_for_chunk_with_fixity(
            &mut dt_lex,
            &dt_scan.chunks[0],
            dt_scan.chunk_fixities[0],
        )
        .expect("datatype with fixity pragma and reused builtin constructor must succeed");

        // 8. R2-G2-5 & R2-G2-8: Outermost prelude root, `<root>/library/prelude.tex` probe,
        //    and Windows reserved device names with trailing space / CONIN$ / CONOUT$ / empty stem `.tex`.
        let root = temp_root();
        let repo = root.0.join("repo");
        let lib_dir = repo.join("library");
        let nested_dir = lib_dir.join("nested");
        let test_dir = repo.join("test");
        std::fs::create_dir_all(&nested_dir).unwrap();
        std::fs::create_dir_all(&test_dir).unwrap();
        std::fs::write(lib_dir.join("prelude.tex"), "").unwrap();
        std::fs::write(nested_dir.join("prelude.tex"), "").unwrap();
        std::fs::write(nested_dir.join("nested_user.tex"), "").unwrap();
        std::fs::write(test_dir.join("test_user.tex"), "").unwrap();

        // Nested decoy `library/nested/prelude.tex` MUST NOT hijack `is_prelude`!
        let nested_graph = resolve_source_graph(&nested_dir.join("nested_user.tex")).unwrap();
        let real_prelude = std::fs::canonicalize(lib_dir.join("prelude.tex")).unwrap();
        let decoy_prelude = std::fs::canonicalize(nested_dir.join("prelude.tex")).unwrap();
        assert!(nested_graph
            .modules
            .iter()
            .any(|m| m.is_prelude && m.canonical_path == real_prelude));
        assert!(!nested_graph
            .modules
            .iter()
            .any(|m| m.is_prelude && m.canonical_path == decoy_prelude));

        // Passing enclosing `repo` root to `resolve_source_graph_with_root` finds `library/prelude.tex`!
        let test_graph = crate::source_graph::resolve_source_graph_with_root(
            &test_dir.join("test_user.tex"),
            &repo,
        )
        .unwrap();
        assert!(test_graph
            .modules
            .iter()
            .any(|m| m.is_prelude && m.canonical_path == real_prelude));

        // Windows device names with trailing space before `.`, CONIN$, CONOUT$, empty stem `.tex`
        for bad in [
            "CON .tex",
            "sub/PRN  .tex",
            "CONIN$.tex",
            "CONOUT$",
            ".tex",
            "sub/.tex",
        ] {
            let bad_file = test_dir.join("bad_r2_imp.tex");
            std::fs::write(&bad_file, format!("\\import{{{bad}}}\n")).unwrap();
            let err = crate::source_graph::resolve_source_graph_with_root(&bad_file, &repo)
                .expect_err(&format!("invalid import `{bad}` must be rejected"));
            assert!(
                matches!(err, SourceGraphError::InvalidImport { .. }),
                "expected InvalidImport for `{bad}`, got {err:?}"
            );
        }
    }

    #[test]
    fn r3_group2_syntax_earley_adapt_lexicon_and_source_graph() {
        use crate::adapt::{adapt_lexicon_for_chunk_with_fixity, SourceFixity};

        // 2. Ambiguous Earley grammar (`S -> S S | a`) parses cleanly without any hardcoded
        //    backpointer/step cap (matching Haskell `Text.Earley`) and reports distinct trees.
        {
            let mut g = crate::earley::GrammarBuilder::new();
            let s = g.new_nonterminal("S");
            g.add_production(
                s,
                vec![crate::earley::Symbol::Terminal {
                    label: "a".into(),
                    matcher: std::sync::Arc::new(|t: &u8| *t == b'a'),
                    exact_key: None,
                }],
                |_| "a".to_string(),
            );
            g.add_production(
                s,
                vec![
                    crate::earley::Symbol::NonTerminal(s),
                    crate::earley::Symbol::NonTerminal(s),
                ],
                |cs| format!("({}{})", cs[0].as_value(), cs[1].as_value()),
            );
            let compiled = g.compile(s);
            let input = vec![b'a'; 60];
            let (vals, report) = compiled.full_parses(&input, 2);
            assert!(report.unconsumed.is_empty());
            assert_eq!(
                vals.len(),
                2,
                "ambiguous grammar must return distinct parses without artificial backpointer truncation"
            );
            assert_ne!(vals[0], vals[1]);
        }

        // 3. R3-G2-4: Fixity level > 7 rejected; duplicate infix patterns in a datatype
        //    report `AmbiguousFixity` with fixity and `Conflict` without fixity!
        {
            let src_op =
                r#"\begin{definition}\label{r3_op} $x \rthreeop y = \emptyset$. \end{definition}"#;
            let sc =
                scan_complete_verification_text(SourceDescriptor::new("f.tex"), src_op).unwrap();
            let mut lex = Lexicon::builtins();
            let err = adapt_lexicon_for_chunk_with_fixity(
                &mut lex,
                &sc.chunks[0],
                Some(SourceFixity {
                    assoc: Associativity::LeftAssoc,
                    level: 8,
                }),
            )
            .expect_err("R3-G2-4: fixity level 8 (> 7) must be rejected");
            assert_eq!(err, SyntaxAdaptError::InvalidFixityLevel { level: 8 });

            let dup_dt = r#"
\begin{datatype}\label{r3_dup_dt}
  Define $x \rthreedup y$ inductively as follows.
  \begin{enumerate}
    \item $x \rthreedup y \in x \rthreedup y$.
  \end{enumerate}
\end{datatype}
"#;
            let dup_sc =
                scan_complete_verification_text(SourceDescriptor::new("d.tex"), dup_dt).unwrap();
            let mut lex2 = Lexicon::builtins();
            let err_fix = adapt_lexicon_for_chunk_with_fixity(
                &mut lex2,
                &dup_sc.chunks[0],
                Some(SourceFixity {
                    assoc: Associativity::LeftAssoc,
                    level: 5,
                }),
            )
            .expect_err(
                "R3-G2-4: duplicate infix pattern under fixity pragma must be AmbiguousFixity",
            );
            assert!(matches!(err_fix, SyntaxAdaptError::AmbiguousFixity { .. }));
            let mut lex3 = Lexicon::builtins();
            let err_dup = adapt_lexicon_for_chunk_with_fixity(&mut lex3, &dup_sc.chunks[0], None)
                .expect_err(
                    "R3-G2-4: duplicate pattern in same chunk without fixity must be Conflict",
                );
            assert!(matches!(err_dup, SyntaxAdaptError::Conflict(_)));
        }

        // 4. R3-G2-5: Reserved core surfaces `(x)`, `(x,y,z)`, `\{x\}`, `f(x,y)`, structural
        //    relation `,`, and `\obv` / `\caseOf` MUST fail with `Conflict`, while `(x, y)`
        //    normalizes to built-in `\pair` (never registering a rogue `( _ , _ )` mixfix rule)!
        {
            let pair_sc = scan_complete_verification_text(
                SourceDescriptor::new("r3g2_pair.tex"),
                r"\begin{definition}\label{bad_pair_hijack} $(x, y) = \emptyset$. \end{definition}",
            )
            .unwrap();
            let mut lex = Lexicon::builtins();
            let changed = adapt_lexicon_for_chunk_with_fixity(&mut lex, &pair_sc.chunks[0], None)
                .expect("R3-G2-5: (x, y) normalizes to built-in \\pair without adding syntax");
            assert!(
                !changed,
                "R3-G2-5: (x, y) must NOT register a custom tuple mixfix rule"
            );
            let tuple_pat = Pattern::from_holey(vec![
                Some(Token::ParenL),
                None,
                Some(Token::Symbol(",".into())),
                None,
                Some(Token::ParenR),
            ]);
            assert!(!lex.has_surface(&tuple_pat));
        }
        for bad_def in [
            r"\begin{definition}\label{bad_paren} $(x) = \emptyset$. \end{definition}",
            r"\begin{definition}\label{bad_triple} $(x, y, z) = \emptyset$. \end{definition}",
            r"\begin{definition}\label{bad_fset} $\{x\} = \emptyset$. \end{definition}",
            r"\begin{definition}\label{bad_app2} $f(x, y) = \emptyset$. \end{definition}",
            r"\begin{definition}\label{bad_comma_rel} $x , y$ iff $x = y$. \end{definition}",
            r"\begin{definition}\label{bad_obv} $\obv{x} = x$. \end{definition}",
            r"\begin{definition}\label{bad_caseof} $\caseOf{x} = x$. \end{definition}",
        ] {
            let sc =
                scan_complete_verification_text(SourceDescriptor::new("r3g2_res.tex"), bad_def)
                    .unwrap();
            let mut lex = Lexicon::builtins();
            let res = adapt_lexicon_for_chunk_with_fixity(&mut lex, &sc.chunks[0], None);
            assert!(
                matches!(res, Err(SyntaxAdaptError::Conflict(_))),
                "R3-G2-5: reserved core surface `{bad_def}` must fail with Conflict, got {res:?}"
            );
        }

        // 5. R3-G2-6: Prefix/postfix operators chain with themselves (`\pre \pre x`, `x \post \post`)
        //    but MUST NOT mix unparenthesized with same-level infix (`\pre x \inf y`)!
        {
            let mut lex = Lexicon::builtins();
            // Insert prefix `\rpre _`, postfix `_ \rpost`, and infix `_ \rinf _` at level 9.
            lex.mixfix_table[9].insert(
                Pattern::from_holey(vec![Some(Token::Command("rpre".into())), None]),
                MixfixItem {
                    pattern: Pattern::from_holey(vec![Some(Token::Command("rpre".into())), None]),
                    marker: Marker("rpre".into()),
                    assoc: Associativity::NonAssoc,
                },
            );
            lex.mixfix_table[9].insert(
                Pattern::from_holey(vec![None, Some(Token::Command("rpost".into()))]),
                MixfixItem {
                    pattern: Pattern::from_holey(vec![None, Some(Token::Command("rpost".into()))]),
                    marker: Marker("rpost".into()),
                    assoc: Associativity::NonAssoc,
                },
            );
            lex.mixfix_table[9].insert(
                Pattern::from_holey(vec![None, Some(Token::Command("rinf".into())), None]),
                MixfixItem {
                    pattern: Pattern::from_holey(vec![
                        None,
                        Some(Token::Command("rinf".into())),
                        None,
                    ]),
                    marker: Marker("rinf".into()),
                    assoc: Associativity::NonAssoc,
                },
            );
            let parser = FelixParser::from_lexicon(&lex);
            let ok_pre = r"\begin{proposition}\label{ok1} $\rpre \rpre \emptyset = \emptyset$. \end{proposition}";
            let ok_post = r"\begin{proposition}\label{ok2} $\emptyset \rpost \rpost = \emptyset$. \end{proposition}";
            let ok_paren = r"\begin{proposition}\label{ok3} $(\rpre \emptyset) \rinf \emptyset = \emptyset$. \end{proposition}";
            for ok in [ok_pre, ok_post, ok_paren] {
                let sc =
                    scan_complete_verification_text(SourceDescriptor::new("ok.tex"), ok).unwrap();
                parser
                    .parse_block(&sc.chunks[0])
                    .expect("R3-G2-6 positive: unary chaining and parenthesized mix must parse");
            }
            for bad in [
                r"\begin{proposition}\label{b1} $\rpre \emptyset \rinf \emptyset = \emptyset$. \end{proposition}",
                r"\begin{proposition}\label{b2} $\emptyset \rinf \emptyset \rpost = \emptyset$. \end{proposition}",
                r"\begin{proposition}\label{b3} $\rpre \emptyset \rpost = \emptyset$. \end{proposition}",
            ] {
                let sc =
                    scan_complete_verification_text(SourceDescriptor::new("bad.tex"), bad).unwrap();
                assert!(
                    parser.parse_block(&sc.chunks[0]).is_err(),
                    "R3-G2-6 negative: unparenthesized mixed prefix/postfix/infix `{bad}` must fail"
                );
            }
        }

        // 6. R3-G2-8: `adapt_construction` skips hyphenated prefix param and nested `=`,
        //    and `adapt_inductive` anchors on `Define`!
        {
            let cons_src = r#"
\begin{construction}\label{r3_cons}
  Let $R$ be a set.
  The $R$-module $\RThreeMod{R} = \structure{\carrier = \emptyset}$.
\end{construction}
\begin{inductive}\label{r3_ind}
  Suppose $A \subseteq B$.
  Define $\RThreeInd{A} \subseteq \cumul{A}$ inductively as follows.
  \begin{enumerate}
    \item $A \in \RThreeInd{A}$.
  \end{enumerate}
\end{inductive}
"#;
            let sc =
                scan_complete_verification_text(SourceDescriptor::new("c.tex"), cons_src).unwrap();
            let mut lex = Lexicon::builtins();
            adapt_lexicon_for_chunk_with_fixity(&mut lex, &sc.chunks[0], None).unwrap();
            adapt_lexicon_for_chunk_with_fixity(&mut lex, &sc.chunks[1], None).unwrap();
            assert!(
                lex.mixfix_table
                    .iter()
                    .any(|lvl| lvl.values().any(|it| it.marker.0 == "r3_cons")),
                "R3-G2-8: construction with hyphenated prefix `$R$-module` must adapt \\RThreeMod"
            );
            assert!(
                lex.mixfix_table
                    .iter()
                    .any(|lvl| lvl.values().any(|it| it.marker.0 == "r3_ind")),
                "R3-G2-8: inductive with leading `Suppose A \\subseteq B` must adapt \\RThreeInd"
            );
        }

        // 7. R3-G2-1, R3-G2-7, R3-G2-9: Confined `library/` mount root does NOT widen to parent;
        //    lexical pre-filter blocks `../probe.tex` before disk access; `COM¹.tex` and
        //    control / forbidden Windows filename chars are rejected!
        {
            let tmp_root =
                std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../target/tmp");
            std::fs::create_dir_all(&tmp_root).unwrap();
            let base = tmp_root.join(format!(
                "felix_r3_g2_{}_{}",
                std::process::id(),
                std::time::SystemTime::now()
                    .duration_since(std::time::UNIX_EPOCH)
                    .unwrap()
                    .as_nanos()
            ));
            let lib_dir = base.join("library");
            std::fs::create_dir_all(&lib_dir).unwrap();
            std::fs::write(base.join("outside_secret.tex"), "").unwrap();
            std::fs::write(lib_dir.join("prelude.tex"), "").unwrap();
            let main_f = lib_dir.join("main.tex");
            // Explicit confined `lib_dir` mount MUST reject `../outside_secret.tex`!
            std::fs::write(&main_f, "\\import{../outside_secret.tex}\n").unwrap();
            let err_parent = crate::source_graph::resolve_source_graph_with_root(&main_f, &lib_dir)
                .expect_err("R3-G2-1: confined library mount must NOT widen to parent dir");
            assert!(matches!(err_parent, SourceGraphError::InvalidImport { .. }));

            // Missing `../nonexistent_probe.tex` MUST return InvalidImport (NOT Io oracle)!
            std::fs::write(&main_f, "\\import{../nonexistent_probe.tex}\n").unwrap();
            let err_probe = crate::source_graph::resolve_source_graph_with_root(&main_f, &lib_dir)
                .expect_err("R3-G2-7: missing escaping import must return InvalidImport, not Io");
            assert!(matches!(err_probe, SourceGraphError::InvalidImport { .. }));

            // R3-G2-9: superscript Windows device names, control chars, forbidden chars
            for bad in [
                "COM\u{00B9}.tex",
                "LPT\u{00B2}.tex",
                "bad<file>.tex",
                "bad|file.tex",
                "bad?file.tex",
                "bad*file.tex",
                "bad\"file.tex",
                "bad\tfile.tex",
            ] {
                std::fs::write(&main_f, format!("\\import{{{bad}}}\n")).unwrap();
                let err = crate::source_graph::resolve_source_graph_with_root(&main_f, &lib_dir)
                    .expect_err(&format!("R3-G2-9: invalid import `{bad}` must be rejected"));
                assert!(matches!(err, SourceGraphError::InvalidImport { .. }));
            }
            let _ = std::fs::remove_dir_all(&base);
        }
    }

    #[test]
    fn r4_to_r11_syntax_lexicon_titles_nul_and_source_graph_invariants() {
        // R4-G2-5: Reserved structural punctuation in mixfix expression patterns is rejected,
        // and `adapt_datatype` does not strip parens from tuple constructors `(x, y)` / `(x, y, z)`.
        for bad_expr in [
            "\\begin{definition}\\label{bad_comma}\n  $x , y = \\emptyset$.\n\\end{definition}\n",
            "\\begin{definition}\\label{bad_pipe}\n  $x | y = \\emptyset$.\n\\end{definition}\n",
            "\\begin{definition}\\label{bad_amp}\n  $x & y = \\emptyset$.\n\\end{definition}\n",
            "\\begin{definition}\\label{bad_ampeq}\n  $x &= y = \\emptyset$.\n\\end{definition}\n",
            "\\begin{definition}\\label{bad_coloneq}\n  $x := y = \\emptyset$.\n\\end{definition}\n",
            "\\begin{definition}\\label{bad_semi}\n  $x ; y = \\emptyset$.\n\\end{definition}\n",
            "\\begin{definition}\\label{bad_setpipe}\n  $\\{ x | y \\} = \\emptyset$.\n\\end{definition}\n",
        ] {
            let scan =
                scan_complete_verification_text(SourceDescriptor::new("r4_res.tex"), bad_expr)
                    .unwrap();
            let mut lex = Lexicon::builtins();
            assert!(
                crate::adapt::adapt_lexicon_for_chunk_with_fixity(&mut lex, &scan.chunks[0], None)
                    .is_err(),
                "R4-G2-5: reserved structural punctuation must be rejected: {bad_expr}"
            );
        }
        let dt_triple = r#"
\begin{datatype}\label{bad_dt_triple}
  Define $\badDtTriple$ inductively as follows.
  \begin{enumerate}
    \item $(x, y, z) \in \badDtTriple$ for $x \in \naturals$ and $y \in \naturals$ and $z \in \naturals$.
  \end{enumerate}
\end{datatype}
"#;
        let scan_dt3 =
            scan_complete_verification_text(SourceDescriptor::new("r4_dt3.tex"), dt_triple)
                .unwrap();
        let mut lex_dt3 = Lexicon::builtins();
        assert!(crate::adapt::adapt_lexicon_for_chunk_with_fixity(
            &mut lex_dt3,
            &scan_dt3.chunks[0],
            None
        )
        .is_err());

        // R5-G2-5 & R6-G2-6: Win32 device-namespace & GLOBALROOT paths rejected.
        for bad_path in [
            r"\\.\C:\nonexistent\evil.tex",
            "//./C:/nonexistent/evil.tex",
            r"\/./C:/nonexistent/evil.tex",
            r"/\./C:/nonexistent/evil.tex",
            "//?/C:/nonexistent/evil.tex",
            r"\\?\GLOBALROOT\Device\HarddiskVolume1\evil.tex",
        ] {
            let err = crate::source_graph::resolve_source_graph(std::path::Path::new(bad_path))
                .expect_err(&format!("{bad_path} must be rejected"));
            assert!(matches!(err, SourceGraphError::InvalidImport { .. }));
        }

        // R6-G2-5: Zero-literal lexical phrases rejected by both adapt.rs and lexicon.rs.
        let mut bad_delta = Lexicon::empty();
        bad_delta.funs.push(crate::abstract_ast::LexicalItemSgPl {
            pattern: crate::abstract_ast::SgPl {
                sg: crate::abstract_ast::Pattern(vec![None]),
                pl: crate::abstract_ast::Pattern(vec![None]),
            },
            marker: crate::abstract_ast::Marker::from("bad_id"),
        });
        assert!(Lexicon::builtins().merge_from(&bad_delta).is_err());

        // R7-G2-7: Non-ASCII UTF-8 paths never panic on byte-index slicing in `source_graph.rs`.
        for utf8_path in ["中文中文.tex", "a中文中文中.tex", "αβγδεζηθικλμ.tex"]
        {
            let res = crate::source_graph::resolve_source_graph(std::path::Path::new(utf8_path));
            assert!(matches!(res, Err(SourceGraphError::Io { .. })));
        }

        // R7-G2-9: Deep acyclic import chain resolves iteratively without stack overflow or depth cap.
        let handle = std::thread::Builder::new()
            .name("r7-g2-9-deep-import-chain".into())
            .stack_size(2 * 1024 * 1024)
            .spawn(|| {
                let root = temp_root();
                let dir = &root.0;
                let depth = 520usize;
                for i in 0..=depth {
                    let body = if i < depth {
                        format!("\\import{{m{}.tex}}\n", i + 1)
                    } else {
                        "\\begin{theorem}\\label{leaf} $\\top$. \\end{theorem}\n".to_string()
                    };
                    std::fs::write(dir.join(format!("m{i}.tex")), body).unwrap();
                }
                let graph = crate::source_graph::resolve_source_graph(&dir.join("m0.tex"))
                    .expect("520-deep acyclic import chain must resolve cleanly");
                assert_eq!(graph.modules.len(), depth + 1);
            })
            .expect("spawn 2 MiB thread");
        handle.join().unwrap();

        // R8-G2-7: `prune_reused_for_adaptation` checks exact `level` and `assoc`.
        let dt_src = "\\begin{datatype}\\label{dt1}\n\
            %! infixl 3\n\
            Define $\\DtOne$ inductively as follows.\n\
            \\begin{enumerate}\n\
            \\item $x \\star y \\in \\DtOne$ for $x \\in \\naturals$ and $y \\in \\naturals$.\n\
            \\end{enumerate}\n\
            \\end{datatype}\n";
        let def_src = "\\begin{definition}\\label{star}\n  %! infix 7\n  $x \\star y = x$.\n\\end{definition}\n";
        let sc_dt =
            scan_complete_verification_text(SourceDescriptor::new("dt.tex"), dt_src).unwrap();
        let sc_def =
            scan_complete_verification_text(SourceDescriptor::new("def.tex"), def_src).unwrap();
        let mut lex_a = Lexicon::builtins();
        adapt::adapt_lexicon_for_chunk_with_fixity(
            &mut lex_a,
            &sc_dt.chunks[0],
            sc_dt.chunk_fixities[0],
        )
        .unwrap();
        assert!(adapt::adapt_lexicon_for_chunk_with_fixity(
            &mut lex_a,
            &sc_def.chunks[0],
            sc_def.chunk_fixities[0]
        )
        .is_err());

        // R9-G2-2: Global ASCII NUL (0x00) rejection.
        assert!(scan_complete_verification_text(
            SourceDescriptor::new("nul.tex"),
            "\\begin\0{theorem}\\label{t} $\\bot$. \\end\0{theorem}\n",
        )
        .is_err());

        // R9-G2-8 & R10-G2-7: Braced `]` and `$\text{...}$` inside formal `[title]` parse cleanly.
        for title_src in [
            "\\begin{definition}[{Closed interval $[0, 1]$}]\\label{r9_braced_title}\n  Let $x$ be a set. $x$ is \\emph{r9titled} if $x = x$.\n\\end{definition}\n",
            "\\begin{definition}[$\\text{Closed $[0, 1]$}$]\\label{r10_text_title}\n  Let $x$ be a set. $x$ is \\emph{rtentitled} if $x = x$.\n\\end{definition}\n",
        ] {
            let sc = scan_complete_verification_text(SourceDescriptor::new("title.tex"), title_src).unwrap();
            let mut lex = Lexicon::builtins();
            assert!(adapt::adapt_lexicon_for_chunk_with_fixity(&mut lex, &sc.chunks[0], None).unwrap());
            FelixParser::from_lexicon(&lex).parse_block(&sc.chunks[0]).unwrap();
        }

        // R11-G2-7: Cross-arity `PrefixPredicate` collision & invalid `derive_verb_surfaces`.
        let mut lex_pp = Lexicon::builtins();
        let pp1 = scan_complete_verification_text(
            SourceDescriptor::new("pp1.tex"),
            "\\begin{definition}\\label{my_pred_1} Let $x$ be a set. $\\MyPred{x}$ iff $x = x$. \\end{definition}\n",
        ).unwrap();
        assert!(
            adapt::adapt_lexicon_for_chunk_with_fixity(&mut lex_pp, &pp1.chunks[0], None).unwrap()
        );
        let pp2 = scan_complete_verification_text(
            SourceDescriptor::new("pp2.tex"),
            "\\begin{definition}\\label{my_pred_2} Let $x, y$ be sets. $\\MyPred{x}{y}$ iff $x = y$. \\end{definition}\n",
        ).unwrap();
        assert!(
            adapt::adapt_lexicon_for_chunk_with_fixity(&mut lex_pp, &pp2.chunks[0], None).is_err()
        );
        assert_eq!(
            lexicon::derive_verb_surfaces(None, &[Some(Token::Word("s".to_string()))]),
            None
        );
        assert_eq!(
            lexicon::derive_verb_surfaces(Some(""), &[Some(Token::Word("divides".to_string()))]),
            None
        );

        // R4-G2-3 & R11-G2-8: Escaping symlink fails closed with InvalidImport.
        let unique = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let sg_root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../target/tmp")
            .join(format!("r11_g2_8_sg_{}_{unique}", std::process::id()));
        let mount = sg_root.join("mount");
        let sub = mount.join("sub");
        let outside = sg_root.join("outside");
        let _ = std::fs::remove_dir_all(&sg_root);
        std::fs::create_dir_all(&sub).unwrap();
        std::fs::create_dir_all(&outside).unwrap();
        let outside_file = outside.join("secret.tex");
        std::fs::write(
            &outside_file,
            "\\begin{axiom}\\label{sec} $\\bot$. \\end{axiom}\n",
        )
        .unwrap();
        std::fs::write(
            sub.join("dep.tex"),
            "\\begin{theorem}\\label{local_dep} $\\top$. \\end{theorem}\n",
        )
        .unwrap();
        let root_tex = sub.join("main.tex");
        std::fs::write(
            &root_tex,
            "\\import{dep.tex}\n\\begin{theorem}\\label{m} $\\top$. \\end{theorem}\n",
        )
        .unwrap();
        let link_path = mount.join("dep.tex");
        if create_file_link(&outside_file, &link_path) {
            let err = source_graph::resolve_source_graph_with_root(&root_tex, &mount).unwrap_err();
            assert!(matches!(
                err,
                source_graph::SourceGraphError::InvalidImport { .. }
            ));
        }
        let _ = std::fs::remove_dir_all(&sg_root);
    }

    fn create_file_link(target: &std::path::Path, link: &std::path::Path) -> bool {
        #[cfg(unix)]
        use std::os::unix::fs::symlink as symlink_file;
        #[cfg(windows)]
        use std::os::windows::fs::symlink_file;
        match symlink_file(target, link) {
            Ok(()) => true,
            #[cfg(windows)]
            Err(error) if error.raw_os_error() == Some(1314) => {
                eprintln!(
                    "file symlink checks require Windows Developer Mode or symlink privilege"
                );
                false
            }
            Err(error) => panic!("cannot create test link {}: {error}", link.display()),
        }
    }

    #[test]
    fn r12_group2_source_graph_confinement_and_win32_device_paths() {
        // R12-G2-6: Non-disk, non-UNC Win32 verbatim device namespaces rejected.
        #[cfg(windows)]
        {
            for bad_path in [
                r"\\?\Volume{00000000-0000-0000-0000-000000000000}\a.tex",
                r"\\?\GLOBAL\C:\a.tex",
                r"\\?\PIPE\felix",
                r"\\?\HarddiskVolume1\a.tex",
            ] {
                assert!(
                    source_graph::resolve_source_graph(std::path::Path::new(bad_path)).is_err(),
                    "R12-G2-6: must reject `{bad_path}`"
                );
            }
        }

        // R12-G2-5 & R12-G2-8: Ancestor symlink alias confinement & dangling symlink no-fallthrough.
        let unique = format!(
            "felix_r12_g2_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        );
        let base = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../target/tmp")
            .join(unique);
        let real_mount = base.join("real").join("mount");
        let outside = base.join("outside");
        let sub = real_mount.join("sub");
        std::fs::create_dir_all(&sub).unwrap();
        std::fs::create_dir_all(&outside).unwrap();
        std::fs::write(
            outside.join("entry.tex"),
            "\\begin{theorem}\\label{e} $\\top$. \\end{theorem}\n",
        )
        .unwrap();
        std::fs::write(
            sub.join("dep.tex"),
            "\\begin{theorem}\\label{local} $\\top$. \\end{theorem}\n",
        )
        .unwrap();
        let main_tex = sub.join("main.tex");
        std::fs::write(
            &main_tex,
            "\\import{dep.tex}\n\\begin{theorem}\\label{m} $\\top$. \\end{theorem}\n",
        )
        .unwrap();
        let dangling_target = outside.join("nonexistent_target.tex");
        let dangling_link = real_mount.join("dep.tex");
        if create_file_link(&dangling_target, &dangling_link) {
            assert!(
                source_graph::resolve_source_graph_with_root(&main_tex, &real_mount).is_err(),
                "R12-G2-8: dangling higher-precedence symlink must fail closed, not fall through"
            );
            std::fs::remove_file(&dangling_link).unwrap();
        }
        let alias_dir = base.join("alias");
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink(base.join("real"), &alias_dir).unwrap();
            std::os::unix::fs::symlink(&outside, real_mount.join("link_dir")).unwrap();
        }
        #[cfg(windows)]
        for (target, link) in [("real", "alias"), ("outside", r"real\mount\link_dir")] {
            // A directory junction works on Windows without symlink privileges.
            if let Err(error) =
                std::os::windows::fs::symlink_dir(base.join(target), base.join(link))
            {
                assert_eq!(error.raw_os_error(), Some(1314), "{error}");
                let result = std::process::Command::new("cmd")
                    .current_dir(&base)
                    .args(["/D", "/C", "mklink", "/J", link, target])
                    .output()
                    .unwrap();
                assert!(result.status.success(), "{result:?}");
            }
        }
        let aliased_root = alias_dir.join("mount").join("link_dir").join("entry.tex");
        assert_eq!(
            std::fs::canonicalize(&aliased_root).unwrap(),
            std::fs::canonicalize(outside.join("entry.tex")).unwrap()
        );
        assert!(
            source_graph::resolve_source_graph_with_root(&aliased_root, &real_mount).is_err(),
            "R12-G2-5: aliased ancestor path into escaping symlink must not bypass confinement"
        );
        let _ = std::fs::remove_dir_all(&base);
    }

    #[test]
    fn r13_group2_syntax_haskell_parity() {
        // R13-G2-F1: Structural Felix commands (`\begin`, `\end`, `\import`) rejected in formal definitions.
        for bad in [
            "\\begin{definition}\\label{d1}\nLet $x$ be a set. $x$ is \\begin{comment} iff $x = x$.\n\\end{definition}\n",
            "\\begin{definition}\\label{d2}\nLet $x$ be a set. $x$ is \\end{document} iff $x = x$.\n\\end{definition}\n",
            "\\begin{definition}\\label{d3}\nLet $x$ be a set. $x$ is \\import{a} iff $x = x$.\n\\end{definition}\n",
        ] {
            assert!(
                scan_complete_verification_text(SourceDescriptor::new("f1.tex"), bad).is_err(),
                "R13-G2-F1: must reject `{bad}`"
            );
        }
        // Direct Lexicon API guard on Adjective with reserved structural command `\begin`.
        let mut bad_lex = Lexicon::empty();
        bad_lex.adj_ls.push(AdjectiveLexicalItem {
            side: AdjectiveSide::Left,
            identity: AdjectiveLexicalIdentity::User(Pattern(vec![
                Some(Token::Command("begin".into())),
                Some(Token::InvisibleBraceL),
                Some(Token::Word("comment".into())),
                Some(Token::InvisibleBraceR),
            ])),
        });
        assert!(Lexicon::builtins().merge_from(&bad_lex).is_err());

        // R13-G2-F6: `\\?\UNC\.\...` and `\\?\UNC\?\GLOBALROOT\...` rejected.
        for bad_path in [
            r"\\?\UNC\.\pipe\test\main.tex",
            r"\\?\UNC\?\GLOBALROOT\Device\HarddiskVolume1\main.tex",
            r"\\?\UNC\\server\share\main.tex",
        ] {
            assert!(
                source_graph::resolve_source_graph(std::path::Path::new(bad_path)).is_err(),
                "R13-G2-F6: must reject `{bad_path}`"
            );
        }

        // R13-G6-B1: `\begin{document} ... \end{document}` accepted in prose.
        let doc_src = "\\begin{document}\n\\begin{theorem}\\label{t} $\\emptyset = \\emptyset$. \\end{theorem}\n\\end{document}\n";
        assert!(scan_complete_verification_text(SourceDescriptor::new("b1.tex"), doc_src).is_ok());

        // R13-G6-B2/B6/B7/B8/B10: `%!` in prose, `\#`, bare `\left`, formal `\t`, `\label` in `\text`.
        assert!(scan_complete_verification_text(
            SourceDescriptor::new("b2.tex"),
            "\\iffalse\n%! invalid pragma\n\\fi\n"
        )
        .is_err());
        assert!(scan_complete_verification_text(
            SourceDescriptor::new("b6.tex"),
            "\\begin{definition}\\label{h} $\\# = \\emptyset$. \\end{definition}\n"
        )
        .is_err());
        let b7_scan = scan_complete_verification_text(
            SourceDescriptor::new("b7.tex"),
            "\\begin{theorem}\\label{t} $\\left \\emptyset \\right = \\emptyset$. \\end{theorem}\n",
        )
        .unwrap();
        assert!(FelixParser::from_lexicon(&Lexicon::builtins())
            .parse_block(&b7_scan.chunks[0])
            .is_err());
        assert!(scan_complete_verification_text(
            SourceDescriptor::new("b8.tex"),
            "\\begin{theorem}\\label{t} $\\emptyset\t=\\emptyset$. \\end{theorem}\n"
        )
        .is_err());
        assert!(scan_complete_verification_text(
            SourceDescriptor::new("b10.tex"),
            "\\begin{theorem}\\label{t} $\\text{\\label{x} hi}$. \\end{theorem}\n"
        )
        .is_err());

        // R13-G6-B13: `\verbbase` rejected on theorems, accepted on verb definitions.
        let b13_bad = scan_complete_verification_text(
            SourceDescriptor::new("b13.tex"),
            "\\begin{theorem}\\label{t}\\verbbase{foo} $\\emptyset = \\emptyset$. \\end{theorem}\n",
        )
        .unwrap();
        assert!(FelixParser::from_lexicon(&Lexicon::builtins())
            .parse_block(&b13_bad.chunks[0])
            .is_err());

        // R13-G6-B14: Spaced `\structure[r e c o r d]{}` rejected; contiguous `\structure[record]{}` accepted.
        let b14_bad = scan_complete_verification_text(
            SourceDescriptor::new("b14_b.tex"),
            "\\begin{theorem}\\label{t} $\\structure[r e c o r d]{} = \\emptyset$. \\end{theorem}\n",
        )
        .unwrap();
        assert!(FelixParser::from_lexicon(&Lexicon::builtins())
            .parse_block(&b14_bad.chunks[0])
            .is_err());
        let b14_ok = scan_complete_verification_text(
            SourceDescriptor::new("b14_o.tex"),
            "\\begin{theorem}\\label{t} $\\structure[record]{} = \\emptyset$. \\end{theorem}\n",
        )
        .unwrap();
        assert!(FelixParser::from_lexicon(&Lexicon::builtins())
            .parse_block(&b14_ok.chunks[0])
            .is_ok());

        // R13-G6-B15/B16/B17: `\caseOf` missing `.`, `abbreviation` with `We say that`,
        // empty `struct` laws (`such that \begin{enumerate}\end{enumerate}`).
        let b15_bad = scan_complete_verification_text(
            SourceDescriptor::new("b15.tex"),
            "\\begin{proof} \\begin{byCase} \\caseOf{$\\top$} Follows. \\end{byCase} \\end{proof}\n",
        )
        .unwrap();
        assert!(FelixParser::from_lexicon(&Lexicon::builtins())
            .parse_block(&b15_bad.chunks[0])
            .is_err());
        let b16_bad = scan_complete_verification_text(
            SourceDescriptor::new("b16.tex"),
            "\\begin{abbreviation}\\label{p} We say that $x$ is \\emph{tiny} iff $x = \\emptyset$. \\end{abbreviation}\n",
        )
        .unwrap();
        let mut b16_lex = Lexicon::builtins();
        adapt::adapt_lexicon_for_chunk_with_fixity(&mut b16_lex, &b16_bad.chunks[0], None).unwrap();
        assert!(FelixParser::from_lexicon(&b16_lex)
            .parse_block(&b16_bad.chunks[0])
            .is_err());
        let b17_empty = scan_complete_verification_text(
            SourceDescriptor::new("b17.tex"),
            "\\begin{struct}\\label{s}\nA emptyfoo $S$ consists of a record such that \\begin{enumerate}\\end{enumerate}\n\\end{struct}\n",
        )
        .unwrap();
        let mut b17_lex = Lexicon::builtins();
        adapt::adapt_lexicon_for_chunk_with_fixity(&mut b17_lex, &b17_empty.chunks[0], None)
            .unwrap();
        // Haskell `Concrete.hs:1282, 1688-1692` (`enumeratedMarked1` / `many1`) rejects an empty
        // `such that \begin{enumerate}\end{enumerate}` clause.
        assert!(FelixParser::from_lexicon(&b17_lex)
            .parse_block(&b17_empty.chunks[0])
            .is_err());

        // R13-G6-B19/B20/B21: Imported infix reuse, intrinsic `equal to _`, typed constant marker collision.
        let mut b19_lex = operator_lexicon("star", "infixl 5");
        let b19_redecl = scan_complete_verification_text(
            SourceDescriptor::new("b19.tex"),
            "\\begin{definition}\\label{star}\n$x \\diamond y = x$.\n\\end{definition}\n",
        )
        .unwrap();
        assert!(adapt::adapt_lexicon_for_chunk_with_fixity(
            &mut b19_lex,
            &b19_redecl.chunks[0],
            None
        )
        .is_ok());
        let b20_sc = scan_complete_verification_text(
            SourceDescriptor::new("b20.tex"),
            "\\begin{definition}\\label{eq}\n$x$ is equal to $y$ iff $x = y$.\n\\end{definition}\n",
        )
        .unwrap();
        let mut b20_lex = Lexicon::builtins();
        assert!(
            adapt::adapt_lexicon_for_chunk_with_fixity(&mut b20_lex, &b20_sc.chunks[0], None)
                .is_ok()
        );
        let mut c1 = Lexicon::builtins();
        c1.typed_constants.push((
            Token::Command("myconst".into()),
            ConcreteType::Set,
            Marker::from("c1"),
        ));
        let mut c2 = Lexicon::builtins();
        c2.typed_constants.push((
            Token::Command("myconst".into()),
            ConcreteType::Set,
            Marker::from("c2"),
        ));
        assert!(c1.merge_from(&c2).is_err());
    }

    #[test]
    fn r14_syntax_andlist_and_cow_adapt_regressions() {
        // 1. G6-P3-1: `andList1` rejects 3+ bare-`and` items and missing Oxford comma in `struct` parents,
        //    while accepting 2-item `A and B` and 3-item Oxford `A, B, and C`.
        let parent_defs = "\
\\begin{struct}\\label{pa} A pa $S$ is a record. \\end{struct}\n\
\\begin{struct}\\label{pb} A pb $S$ is a record. \\end{struct}\n\
\\begin{struct}\\label{pc} A pc $S$ is a record. \\end{struct}\n";
        let parse_all = |src: &str| -> Result<Vec<Block>, String> {
            let sc = scan_complete_verification_text(SourceDescriptor::new("al.tex"), src)
                .map_err(|e| e.message)?;
            let mut lex = Lexicon::builtins();
            let mut out = Vec::new();
            for ch in &sc.chunks {
                adapt_lexicon_for_chunk(&mut lex, ch).map_err(|e| e.to_string())?;
                let blk = FelixParser::from_lexicon(&lex)
                    .parse_block(ch)
                    .map_err(|e| format!("{e:?}"))?;
                out.push(blk);
            }
            Ok(out)
        };
        assert!(
            parse_all(&format!(
                "{parent_defs}\\begin{{struct}}\\label{{p2}} A ptwo $S$ is a pa and a pb. \\end{{struct}}\n"
            ))
            .is_ok(),
            "2-item `A and B` struct parents must parse"
        );
        assert!(
            parse_all(&format!(
                "{parent_defs}\\begin{{struct}}\\label{{p3}} A pthree $S$ is a pa, a pb, and a pc. \\end{{struct}}\n"
            ))
            .is_ok(),
            "3-item Oxford `A, B, and C` struct parents must parse"
        );
        assert!(
            parse_all(&format!(
                "{parent_defs}\\begin{{struct}}\\label{{p3bad}} A pthreebad $S$ is a pa and a pb and a pc. \\end{{struct}}\n"
            ))
            .is_err(),
            "3-item bare-`and` struct parents must be rejected (`G6-P3-1`)"
        );
        assert!(
            parse_all(&format!(
                "{parent_defs}\\begin{{struct}}\\label{{p3noox}} A pthreenoox $S$ is a pa, a pb and a pc. \\end{{struct}}\n"
            ))
            .is_err(),
            "3-item missing-Oxford-comma struct parents must be rejected (`G6-P3-1`)"
        );

        // 2. G7-P3-18 & G7-P1-5: `adapt_lexicon_for_chunk` surfaces errors as `Result`,
        //    and `adapt_lexicon_cow_with_fixity` avoids cloning on unchanged chunks and matches eager adapt.
        let bad_infix = scan_complete_verification_text(
            SourceDescriptor::new("bad_infix.tex"),
            "\\begin{definition}\\label{bi} $x \\myinfixop y = x$. \\end{definition}\n",
        )
        .unwrap();
        let mut lex_err = Lexicon::builtins();
        assert!(
            adapt_lexicon_for_chunk(&mut lex_err, &bad_infix.chunks[0]).is_err(),
            "missing fixity pragma must return Err instead of swallowing"
        );

        let no_change = scan_complete_verification_text(
            SourceDescriptor::new("nc.tex"),
            "\\begin{proposition}\\label{nc} $\\emptyset = \\emptyset$. \\end{proposition}\n",
        )
        .unwrap();
        let base = Lexicon::builtins();
        let mut owned: Option<Lexicon> = None;
        let changed =
            adapt::adapt_lexicon_cow_with_fixity(&base, &mut owned, &no_change.chunks[0], None)
                .unwrap();
        assert!(!changed);
        assert!(
            owned.is_none(),
            "CoW adapt must not clone when chunk adds no syntax"
        );

        let add_sig = scan_complete_verification_text(
            SourceDescriptor::new("sig.tex"),
            "\\begin{signature}\\label{r14s} $x$ can be rfourteencow. \\end{signature}\n",
        )
        .unwrap();
        let changed2 =
            adapt::adapt_lexicon_cow_with_fixity(&base, &mut owned, &add_sig.chunks[0], None)
                .unwrap();
        assert!(changed2);
        assert!(owned.is_some());
        let mut eager = Lexicon::builtins();
        assert!(
            adapt::adapt_lexicon_for_chunk_with_fixity(&mut eager, &add_sig.chunks[0], None)
                .unwrap()
        );
        assert_eq!(owned.unwrap(), eager);
    }

    #[test]
    fn r19_r21_g2_g6_haskell_syntax_parity() {
        // 1. R19-G6-P2-4: Haskell `Mixfix.hs:129-162` shared `same` nonterminal parity:
        //    `a opL b opN c` and `a opN b opR c` parse uniquely;
        //    `a opN b opN c`, `a opN b opL c`, `a opR b opN c`, `a opL b opR c`, `a opR b opL c` fail.
        let mix_src = r#"
\begin{definition}\label{r19_l}
    %! infixl 4
    $x \rml y = x$.
\end{definition}
\begin{definition}\label{r19_n}
    %! infix 4
    $x \rmn y = x$.
\end{definition}
\begin{definition}\label{r19_r}
    %! infixr 4
    $x \rmr y = x$.
\end{definition}
\begin{proposition}\label{p_ln} $a \rml b \rmn c = a$. \end{proposition}
\begin{proposition}\label{p_nr} $a \rmn b \rmr c = a$. \end{proposition}
\begin{proposition}\label{p_nn} $a \rmn b \rmn c = a$. \end{proposition}
\begin{proposition}\label{p_nl} $a \rmn b \rml c = a$. \end{proposition}
\begin{proposition}\label{p_rn} $a \rmr b \rmn c = a$. \end{proposition}
\begin{proposition}\label{p_lr} $a \rml b \rmr c = a$. \end{proposition}
\begin{proposition}\label{p_rl} $a \rmr b \rml c = a$. \end{proposition}
"#;
        let ms =
            scan_complete_verification_text(SourceDescriptor::new("r19_mix.tex"), mix_src).unwrap();
        let mut lex = Lexicon::builtins();
        for idx in 0..3 {
            adapt::adapt_lexicon_for_chunk_with_fixity(
                &mut lex,
                &ms.chunks[idx],
                ms.chunk_fixities[idx],
            )
            .unwrap();
        }
        let parser = FelixParser::from_lexicon(&lex);
        assert!(parser.parse_block(&ms.chunks[3]).is_ok(), "a opL b opN c");
        assert!(parser.parse_block(&ms.chunks[4]).is_ok(), "a opN b opR c");
        for bad_idx in [5usize, 6, 7, 8, 9] {
            assert!(
                parser.parse_block(&ms.chunks[bad_idx]).is_err(),
                "R19-G6-P2-4: chunk #{bad_idx} must be rejected per Haskell Mixfix.hs"
            );
        }

        // 2. R21 Haskell `Scan.hs` / `Adapt.hs` parity:
        //    - Ordinary LaTeX prose (`\overset`, `\underset`, `\emph`, `\footnote`, `\cite`, etc.)
        //      outside formal environments is cleanly ignored, matching `Scan.hs:672-711`.
        //    - Symbolic commands with grouping braces in lexical phrases (`$x$ is \Ttwo{} iff ...`)
        //      are accepted and parsed, matching `Adapt.hs:1230-1240`.
        let parity_src = r#"
In prose we may write $\overset{?}{=}$, $\underset{i}{\sum}$, \emph{remarks}, \footnote{note}, and \cite{ref}.
\begin{definition}\label{ttwo}
Let $x$ be a set. $x$ is \Ttwo{} iff $x = \emptyset$.
\end{definition}
\begin{proposition}\label{use_ttwo}
$\emptyset$ is \Ttwo{}.
\end{proposition}
"#;
        let ps =
            scan_complete_verification_text(SourceDescriptor::new("r21_parity.tex"), parity_src)
                .expect("Haskell-valid prose and \\Ttwo{} definition must scan cleanly");
        assert_eq!(ps.chunks.len(), 2);
        let mut plex = Lexicon::builtins();
        adapt_lexicon_for_chunk(&mut plex, &ps.chunks[0]).expect("\\Ttwo{} adjective adapts");
        let pparser = FelixParser::from_lexicon(&plex);
        assert!(pparser.parse_block(&ps.chunks[0]).is_ok());
        assert!(pparser.parse_block(&ps.chunks[1]).is_ok());
    }
}
