//! All 12 top-level Felix block environments (`Felix.Syntax.Concrete` Section 1.12).

use crate::abstract_ast::{
    AxiomDecl, Block, Chain, ClaimDecl, ClaimKind, ConstructionDecl, DatatypeClause, DatatypeDecl,
    Defn, DefnHead, Expr, Formula, InductiveDecl, InductiveIntro, InstanceDecl, RecursiveClause,
    RecursiveDecl, RelationSymbol, SignatureDecl, SignatureHead, StructDecl, StructField,
    StructSymbol,
};
use crate::concrete::{
    any_cmd_tok, begin_env, cmd, end_env, item_or_named_item_tok, sym, tok_eq, word, GBuilder,
    ParseVal, SharedNts,
};
use crate::earley::Symbol;
use crate::lexicon::{split_on_variable_slot, Lexicon};
use crate::location::Location;
use crate::token::Token;

pub(crate) fn build(g: &mut GBuilder, lexicon: &Lexicon, nts: SharedNts) {
    // --- 1. Axiom ---
    g.add_production(
        nts.block,
        vec![
            begin_env("axiom"),
            Symbol::NonTerminal(nts.opt_title),
            Symbol::NonTerminal(nts.req_label),
            Symbol::NonTerminal(nts.asms),
            Symbol::NonTerminal(nts.opt_then),
            Symbol::NonTerminal(nts.stmt),
            sym("."),
            end_env("axiom"),
        ],
        |cs| {
            ParseVal::Block(Block::Axiom {
                location: cs[0].as_token().location.clone(),
                title: cs[1].as_value().as_opt_title(),
                marker: cs[2].as_value().as_marker(),
                axiom: AxiomDecl {
                    assumptions: cs[3].as_value().as_asms(),
                    statement: cs[5].as_value().as_stmt(),
                },
            })
        },
    );

    // --- 2. Claims (all 7 environments) ---
    for (env, kind) in [
        ("proposition", ClaimKind::Proposition),
        ("theorem", ClaimKind::Theorem),
        ("lemma", ClaimKind::Lemma),
        ("corollary", ClaimKind::Corollary),
        ("composition", ClaimKind::Composition),
        ("claim", ClaimKind::PlainClaim),
        ("classification", ClaimKind::Classification),
    ] {
        g.add_production(
            nts.block,
            vec![
                begin_env(env),
                Symbol::NonTerminal(nts.opt_title),
                Symbol::NonTerminal(nts.req_label),
                Symbol::NonTerminal(nts.asms),
                Symbol::NonTerminal(nts.opt_then),
                Symbol::NonTerminal(nts.stmt),
                sym("."),
                end_env(env),
            ],
            move |cs| {
                ParseVal::Block(Block::Claim {
                    kind,
                    location: cs[0].as_token().location.clone(),
                    title: cs[1].as_value().as_opt_title(),
                    marker: cs[2].as_value().as_marker(),
                    claim: ClaimDecl {
                        assumptions: cs[3].as_value().as_asms(),
                        statement: cs[5].as_value().as_stmt(),
                    },
                })
            },
        );
    }

    // --- 12. Proof ---
    g.add_production(
        nts.block,
        vec![
            begin_env("proof"),
            Symbol::NonTerminal(nts.opt_label),
            Symbol::NonTerminal(nts.proof),
            end_env("proof"),
        ],
        |cs| {
            ParseVal::Block(Block::Proof {
                start: cs[0].as_token().location.clone(),
                proof: cs[2].as_value().as_proof(),
                end: cs[3].as_token().location.clone(),
            })
        },
    );

    // --- Shared definition helpers ---
    let iff_or_if = g.new_nonterminal("IffOrIf");
    g.add_production(iff_or_if, vec![Symbol::NonTerminal(nts.iff_kw)], |cs| {
        cs[0].as_value().clone()
    });
    g.add_production(iff_or_if, vec![word("if")], |cs| {
        ParseVal::Loc(cs[0].as_token().location.clone())
    });

    let opt_which_is = g.new_nonterminal("OptWhichIs");
    g.add_production(opt_which_is, vec![], |_| ParseVal::OptNounPhrase(None));
    g.add_production(
        opt_which_is,
        vec![
            sym(","),
            word("which"),
            word("is"),
            Symbol::NonTerminal(nts.an_kw),
            Symbol::NonTerminal(nts.noun_phrase_nameless),
        ],
        |cs| ParseVal::OptNounPhrase(Some(cs[4].as_value().as_noun_phrase())),
    );

    let typed_const_tok = g.new_nonterminal("TypedConstTok");
    for (tok, _, _) in &lexicon.typed_constants {
        if matches!(tok, Token::Command(c) if crate::lexicon::is_reserved_core_command(c)) {
            continue;
        }
        g.add_production(typed_const_tok, vec![tok_eq(tok.clone())], |cs| {
            ParseVal::Tok(cs[0].as_token().clone())
        });
    }

    // DefnHead: verb-only head (for `\verbbase` validation, `R13-G6-B13`),
    // abbreviation-allowed head (no `SymbolicPredicate`, `R13-G6-B16`), and full `DefnHead`.
    let defn_head = g.new_nonterminal("DefnHead");
    let abbr_head = g.new_nonterminal("AbbrHead");
    let defn_verb_head = g.new_nonterminal("DefnVerbHead");
    // 1. `$x$ is adjVar`
    g.add_production(
        abbr_head,
        vec![
            Symbol::NonTerminal(nts.math_var),
            word("is"),
            Symbol::NonTerminal(nts.adj_var),
        ],
        |cs| {
            ParseVal::DefnHead(DefnHead::Adj(
                cs[0].as_value().as_var(),
                cs[2].as_value().as_adj_var(),
            ))
        },
    );
    // 2. `$x$ verbVar`
    g.add_production(
        defn_verb_head,
        vec![
            Symbol::NonTerminal(nts.math_var),
            Symbol::NonTerminal(nts.verb_var),
        ],
        |cs| {
            ParseVal::DefnHead(DefnHead::Verb(
                cs[0].as_value().as_var(),
                cs[1].as_value().as_verb_var(),
            ))
        },
    );
    g.add_passthrough(abbr_head, vec![Symbol::NonTerminal(defn_verb_head)], 0);
    // 3. `$x$ is a(n) nounVar`
    g.add_production(
        abbr_head,
        vec![
            Symbol::NonTerminal(nts.math_var),
            word("is"),
            Symbol::NonTerminal(nts.an_kw),
            Symbol::NonTerminal(nts.noun_var),
        ],
        |cs| {
            ParseVal::DefnHead(DefnHead::Noun(
                cs[0].as_value().as_var(),
                cs[3].as_value().as_noun_var(),
            ))
        },
    );
    // 4. `$x \rel {p1}... y$`
    for rel in &lexicon.relation_symbols {
        let mut rhs = vec![
            begin_env("math"),
            Symbol::NonTerminal(nts.var_sym),
            tok_eq(rel.token.clone()),
        ];
        let mut param_indices = Vec::new();
        for _ in 0..rel.parameter_arity {
            rhs.push(tok_eq(Token::InvisibleBraceL));
            param_indices.push(rhs.len());
            rhs.push(Symbol::NonTerminal(nts.var_sym));
            rhs.push(tok_eq(Token::InvisibleBraceR));
        }
        let rhs_var_idx = rhs.len();
        rhs.push(Symbol::NonTerminal(nts.var_sym));
        rhs.push(end_env("math"));
        let rel_c = rel.clone();
        g.add_production(abbr_head, rhs, move |cs| {
            let params = param_indices
                .iter()
                .map(|&idx| cs[idx].as_value().as_var())
                .collect();
            ParseVal::DefnHead(DefnHead::Rel(
                cs[1].as_value().as_var(),
                rel_c.clone(),
                params,
                cs[rhs_var_idx].as_value().as_var(),
            ))
        });
    }
    g.add_passthrough(defn_head, vec![Symbol::NonTerminal(abbr_head)], 0);
    // 5. Prefix predicate: `$\Pred {v1}...$`
    let defn_sym_pred = g.new_nonterminal("DefnSymPred");
    for (pred, marker) in &lexicon.prefix_predicates {
        if crate::lexicon::is_reserved_core_command(&pred.command) {
            continue;
        }
        let mut rhs = vec![
            begin_env("math"),
            tok_eq(Token::Command(pred.command.clone())),
        ];
        let mut arg_indices = Vec::new();
        for _ in 0..pred.arity {
            rhs.push(tok_eq(Token::InvisibleBraceL));
            arg_indices.push(rhs.len());
            rhs.push(Symbol::NonTerminal(nts.var_sym));
            rhs.push(tok_eq(Token::InvisibleBraceR));
        }
        rhs.push(end_env("math"));
        let pred_c = pred.clone();
        let marker_c = marker.clone();
        g.add_production(defn_sym_pred, rhs, move |cs| {
            let vars = arg_indices
                .iter()
                .map(|&idx| cs[idx].as_value().as_var())
                .collect();
            ParseVal::DefnHead(DefnHead::SymbolicPredicate(
                pred_c.clone(),
                marker_c.clone(),
                vars,
            ))
        });
    }
    g.add_production(defn_head, vec![Symbol::NonTerminal(defn_sym_pred)], |cs| {
        cs[0].as_value().clone()
    });

    // --- 3. Definition (4 forms) ---
    let defn_body = g.new_nonterminal("DefnBody");
    // 3a. TypedConstant: `$ c : T = e $ .`
    g.add_production(
        defn_body,
        vec![
            begin_env("math"),
            Symbol::NonTerminal(typed_const_tok),
            sym(":"),
            Symbol::NonTerminal(nts.concrete_type),
            sym("="),
            Symbol::NonTerminal(nts.typed_expr),
            end_env("math"),
            sym("."),
        ],
        |cs| {
            let lt = cs[1].as_value().as_tok();
            ParseVal::Defn(Defn::TypedConstant {
                location: lt.location,
                token: lt.value,
                core_type: cs[3].as_value().as_type(),
                binding: None,
                body: cs[5].as_value().as_typed_expr(),
            })
        },
    );
    // A binding command has an ordinary typed definition with an explicit
    // one-based index slot. Its public syntax comes from this same declaration.
    for (binding, _) in &lexicon.bindings {
        let spec = binding.clone();
        g.add_production(
            defn_body,
            vec![
                begin_env("math"),
                cmd("Bind"),
                tok_eq(Token::InvisibleBraceL),
                tok_eq(Token::Integer(spec.slot as u128)),
                tok_eq(Token::InvisibleBraceR),
                tok_eq(Token::InvisibleBraceL),
                tok_eq(Token::Command(spec.command.clone())),
                tok_eq(Token::InvisibleBraceR),
                sym(":"),
                Symbol::NonTerminal(nts.concrete_type),
                sym("="),
                Symbol::NonTerminal(nts.typed_expr),
                end_env("math"),
                sym("."),
            ],
            move |cs| {
                let lt = cs[6].as_token();
                ParseVal::Defn(Defn::TypedConstant {
                    location: lt.location.clone(),
                    token: lt.value.clone(),
                    binding: Some(Box::new(spec.clone())),
                    core_type: cs[9].as_value().as_type(),
                    body: cs[11].as_value().as_typed_expr(),
                })
            },
        );
    }
    // 3b. Predicate: `asms [_write] defnHead (_iff | if) stmt .`
    g.add_production(
        defn_body,
        vec![
            Symbol::NonTerminal(nts.asms),
            Symbol::NonTerminal(nts.opt_write),
            Symbol::NonTerminal(defn_head),
            Symbol::NonTerminal(iff_or_if),
            Symbol::NonTerminal(nts.stmt),
            sym("."),
        ],
        |cs| {
            ParseVal::Defn(Defn::Predicate {
                assumptions: cs[0].as_value().as_asms(),
                head: cs[2].as_value().as_defn_head(),
                body: cs[4].as_value().as_stmt(),
            })
        },
    );
    // 3c. Fun: `asms ["the"] funVar [, term ,] is term [, which is a(n) npNameless] .`
    let opt_the = g.new_nonterminal("OptThe");
    g.add_production(opt_the, vec![], |_| ParseVal::Unit);
    g.add_production(opt_the, vec![word("the")], |_| ParseVal::Unit);
    let opt_sym_equiv = g.new_nonterminal("OptSymEquiv");
    g.add_production(opt_sym_equiv, vec![], |_| ParseVal::OptTerm(None));
    // Match Haskell `Concrete.hs:1149`: `Defn::Fun` symbolic equivalent is a math expression.
    g.add_production(
        opt_sym_equiv,
        vec![
            sym(","),
            begin_env("math"),
            Symbol::NonTerminal(nts.expr),
            end_env("math"),
            sym(","),
        ],
        |cs| {
            ParseVal::OptTerm(Some(crate::abstract_ast::Term::Expr(
                cs[2].as_value().as_expr(),
            )))
        },
    );
    g.add_production(
        defn_body,
        vec![
            Symbol::NonTerminal(nts.asms),
            Symbol::NonTerminal(opt_the),
            Symbol::NonTerminal(nts.fun_var),
            Symbol::NonTerminal(opt_sym_equiv),
            word("is"),
            Symbol::NonTerminal(nts.term),
            Symbol::NonTerminal(opt_which_is),
            sym("."),
        ],
        |cs| {
            ParseVal::Defn(Defn::Fun {
                assumptions: cs[0].as_value().as_asms(),
                head: cs[2].as_value().as_fun_var(),
                symbolic_equiv: cs[3].as_value().as_opt_term(),
                body: cs[5].as_value().as_term(),
                result_phrase: cs[6].as_value().as_opt_noun_phrase(),
            })
        },
    );
    // 3d. Op: `asms $ symbol_pattern = expr $ [, which is a(n) npNameless] .`
    g.add_production(
        defn_body,
        vec![
            Symbol::NonTerminal(nts.asms),
            begin_env("math"),
            Symbol::NonTerminal(nts.symbol_pattern),
            sym("="),
            Symbol::NonTerminal(nts.expr),
            end_env("math"),
            Symbol::NonTerminal(opt_which_is),
            sym("."),
        ],
        |cs| {
            ParseVal::Defn(Defn::Op {
                assumptions: cs[0].as_value().as_asms(),
                head: cs[2].as_value().as_symbol_pattern(),
                body: cs[4].as_value().as_expr(),
                result_phrase: cs[6].as_value().as_opt_noun_phrase(),
            })
        },
    );

    // `\verbbase{word}` is allowed strictly once after `\label{...}` of a verb-headed
    // `definition` or `abbreviation` (`Adapt.hs:110-160`, `R13-G6-B13`).
    let any_vb_word = GBuilder::terminal("<word>", |lt| matches!(lt.value, Token::Word(_)));
    let req_verbbase = g.new_nonterminal("ReqVerbBase");
    g.add_production(
        req_verbbase,
        vec![
            cmd("verbbase"),
            tok_eq(Token::InvisibleBraceL),
            any_vb_word,
            tok_eq(Token::InvisibleBraceR),
        ],
        |_| ParseVal::Unit,
    );
    g.add_production(
        nts.block,
        vec![
            begin_env("definition"),
            Symbol::NonTerminal(nts.opt_title),
            Symbol::NonTerminal(nts.req_label),
            Symbol::NonTerminal(req_verbbase),
            Symbol::NonTerminal(nts.asms),
            Symbol::NonTerminal(nts.opt_write),
            Symbol::NonTerminal(defn_verb_head),
            Symbol::NonTerminal(iff_or_if),
            Symbol::NonTerminal(nts.stmt),
            sym("."),
            end_env("definition"),
        ],
        |cs| {
            ParseVal::Block(Block::Defn {
                location: cs[0].as_token().location.clone(),
                title: cs[1].as_value().as_opt_title(),
                marker: cs[2].as_value().as_marker(),
                defn: Defn::Predicate {
                    assumptions: cs[4].as_value().as_asms(),
                    head: cs[6].as_value().as_defn_head(),
                    body: cs[8].as_value().as_stmt(),
                },
            })
        },
    );
    g.add_production(
        nts.block,
        vec![
            begin_env("definition"),
            Symbol::NonTerminal(nts.opt_title),
            Symbol::NonTerminal(nts.req_label),
            Symbol::NonTerminal(defn_body),
            end_env("definition"),
        ],
        |cs| {
            let ParseVal::Defn(defn) = cs[3].as_value() else {
                unreachable!()
            };
            ParseVal::Block(Block::Defn {
                location: cs[0].as_token().location.clone(),
                title: cs[1].as_value().as_opt_title(),
                marker: cs[2].as_value().as_marker(),
                defn: defn.clone(),
            })
        },
    );

    // --- 4. Abbreviation (no `We say that` and no `SymbolicPredicate`, `Concrete.hs:1188-1194`, `R13-G6-B16`) ---
    let abbr_body = g.new_nonterminal("AbbrBody");
    g.add_production(
        abbr_body,
        vec![
            Symbol::NonTerminal(abbr_head),
            Symbol::NonTerminal(iff_or_if),
            Symbol::NonTerminal(nts.stmt),
            sym("."),
        ],
        |cs| {
            ParseVal::Defn(Defn::Predicate {
                assumptions: Vec::new(),
                head: cs[0].as_value().as_defn_head(),
                body: cs[2].as_value().as_stmt(),
            })
        },
    );
    g.add_production(
        nts.block,
        vec![
            begin_env("abbreviation"),
            Symbol::NonTerminal(nts.opt_title),
            Symbol::NonTerminal(nts.req_label),
            Symbol::NonTerminal(req_verbbase),
            Symbol::NonTerminal(defn_verb_head),
            Symbol::NonTerminal(iff_or_if),
            Symbol::NonTerminal(nts.stmt),
            sym("."),
            end_env("abbreviation"),
        ],
        |cs| {
            ParseVal::Block(Block::Abbreviation {
                location: cs[0].as_token().location.clone(),
                title: cs[1].as_value().as_opt_title(),
                marker: cs[2].as_value().as_marker(),
                defn: Defn::Predicate {
                    assumptions: Vec::new(),
                    head: cs[4].as_value().as_defn_head(),
                    body: cs[6].as_value().as_stmt(),
                },
            })
        },
    );
    let is_or_denotes = g.new_nonterminal("IsOrDenotes");
    g.add_production(is_or_denotes, vec![word("is")], |_| ParseVal::Unit);
    g.add_production(is_or_denotes, vec![word("denotes")], |_| ParseVal::Unit);
    g.add_production(
        abbr_body,
        vec![
            word("the"),
            Symbol::NonTerminal(nts.fun_var),
            Symbol::NonTerminal(is_or_denotes),
            Symbol::NonTerminal(nts.term),
            sym("."),
        ],
        |cs| {
            ParseVal::Defn(Defn::Fun {
                assumptions: Vec::new(),
                head: cs[1].as_value().as_fun_var(),
                symbolic_equiv: None,
                body: cs[3].as_value().as_term(),
                result_phrase: None,
            })
        },
    );
    g.add_production(
        abbr_body,
        vec![
            begin_env("math"),
            Symbol::NonTerminal(nts.symbol_pattern),
            sym("="),
            Symbol::NonTerminal(nts.expr),
            end_env("math"),
            sym("."),
        ],
        |cs| {
            ParseVal::Defn(Defn::Op {
                assumptions: Vec::new(),
                head: cs[1].as_value().as_symbol_pattern(),
                body: cs[3].as_value().as_expr(),
                result_phrase: None,
            })
        },
    );
    g.add_production(
        nts.block,
        vec![
            begin_env("abbreviation"),
            Symbol::NonTerminal(nts.opt_title),
            Symbol::NonTerminal(nts.req_label),
            Symbol::NonTerminal(abbr_body),
            end_env("abbreviation"),
        ],
        |cs| {
            let ParseVal::Defn(defn) = cs[3].as_value() else {
                unreachable!()
            };
            ParseVal::Block(Block::Abbreviation {
                location: cs[0].as_token().location.clone(),
                title: cs[1].as_value().as_opt_title(),
                marker: cs[2].as_value().as_marker(),
                defn: defn.clone(),
            })
        },
    );

    // --- 8. Signature ---
    let sig_head = g.new_nonterminal("SigHead");
    g.add_production(
        sig_head,
        vec![
            begin_env("math"),
            Symbol::NonTerminal(typed_const_tok),
            sym(":"),
            Symbol::NonTerminal(nts.concrete_type),
            end_env("math"),
        ],
        |cs| {
            let lt = cs[1].as_value().as_tok();
            ParseVal::SignatureHead(SignatureHead::TypedConstant {
                location: lt.location,
                token: lt.value,
                core_type: cs[3].as_value().as_type(),
            })
        },
    );
    g.add_production(
        sig_head,
        vec![
            Symbol::NonTerminal(nts.math_var),
            word("can"),
            word("be"),
            Symbol::NonTerminal(nts.adj_var),
        ],
        |cs| {
            ParseVal::SignatureHead(SignatureHead::Adj(
                cs[0].as_value().as_var(),
                cs[3].as_value().as_adj_var(),
            ))
        },
    );
    g.add_production(
        sig_head,
        vec![
            begin_env("math"),
            Symbol::NonTerminal(nts.symbol_pattern),
            end_env("math"),
            word("is"),
            Symbol::NonTerminal(nts.an_kw),
            Symbol::NonTerminal(nts.noun_phrase),
        ],
        |cs| {
            ParseVal::SignatureHead(SignatureHead::Symbolic(
                cs[1].as_value().as_symbol_pattern(),
                cs[5].as_value().as_noun_phrase(),
            ))
        },
    );
    g.add_production(
        nts.block,
        vec![
            begin_env("signature"),
            Symbol::NonTerminal(nts.opt_title),
            Symbol::NonTerminal(nts.req_label),
            Symbol::NonTerminal(nts.asms),
            Symbol::NonTerminal(nts.opt_then),
            Symbol::NonTerminal(sig_head),
            sym("."),
            end_env("signature"),
        ],
        |cs| {
            let ParseVal::SignatureHead(head) = cs[5].as_value() else {
                unreachable!()
            };
            ParseVal::Block(Block::Signature {
                location: cs[0].as_token().location.clone(),
                title: cs[1].as_value().as_opt_title(),
                marker: cs[2].as_value().as_marker(),
                signature: SignatureDecl {
                    assumptions: cs[3].as_value().as_asms(),
                    head: head.clone(),
                },
            })
        },
    );

    // --- 9. Struct ---
    let extends_kw = g.new_nonterminal("ExtendsKw");
    g.add_production(extends_kw, vec![word("is")], |_| ParseVal::Unit);
    g.add_production(extends_kw, vec![word("consists"), word("of")], |_| {
        ParseVal::Unit
    });

    let struct_head = g.new_nonterminal("StructHead");
    for item in &lexicon.struct_nouns {
        let (prefix, suffix) = split_on_variable_slot(&item.pattern.sg.0);
        let mut rhs = Vec::new();
        let mut param_indices = Vec::new();
        for part in prefix {
            match part {
                Some(tok) => rhs.push(tok_eq(tok.clone())),
                None => {
                    param_indices.push(rhs.len());
                    rhs.push(Symbol::NonTerminal(nts.math_var));
                }
            }
        }
        let var_idx = rhs.len();
        rhs.push(Symbol::NonTerminal(nts.math_var));
        for part in suffix {
            match part {
                Some(tok) => rhs.push(tok_eq(tok.clone())),
                None => {
                    param_indices.push(rhs.len());
                    rhs.push(Symbol::NonTerminal(nts.math_var));
                }
            }
        }
        let it = item.clone();
        g.add_production(struct_head, rhs, move |cs| {
            let mut vars = Vec::with_capacity(1 + param_indices.len());
            vars.push(cs[var_idx].as_value().as_var());
            for &pi in &param_indices {
                vars.push(cs[pi].as_value().as_var());
            }
            ParseVal::NounWithNames(
                crate::abstract_ast::Noun {
                    location: Location::anonymous(0, 0),
                    item: it.clone(),
                    args: Vec::new(),
                },
                vars,
                crate::abstract_ast::Bound::Unbounded,
            )
        });
    }

    let struct_parent = g.new_nonterminal("StructParent");
    g.add_production(
        struct_parent,
        vec![
            Symbol::NonTerminal(nts.an_kw),
            Symbol::NonTerminal(nts.struct_noun_nameless),
            Symbol::NonTerminal(nts.opt_label),
        ],
        |cs| {
            ParseVal::StructAppWithMarker(
                cs[1].as_value().as_struct_app(),
                cs[2].as_value().as_opt_marker(),
            )
        },
    );
    let struct_parents = g.new_nonterminal("StructParents");
    g.add_production(
        struct_parents,
        vec![Symbol::NonTerminal(struct_parent)],
        |cs| {
            let ParseVal::StructAppWithMarker(s, m) = cs[0].as_value() else {
                unreachable!()
            };
            ParseVal::StructParents(vec![(s.clone(), m.clone())])
        },
    );
    let struct_parents_comma = g.new_nonterminal("StructParentsComma");
    g.add_production(
        struct_parents_comma,
        vec![Symbol::NonTerminal(struct_parent)],
        |cs| {
            let ParseVal::StructAppWithMarker(s, m) = cs[0].as_value() else {
                unreachable!()
            };
            ParseVal::StructParents(vec![(s.clone(), m.clone())])
        },
    );
    g.add_production(
        struct_parents_comma,
        vec![
            Symbol::NonTerminal(struct_parents_comma),
            sym(","),
            Symbol::NonTerminal(struct_parent),
        ],
        |cs| {
            let ParseVal::StructParents(mut v) = cs[0].as_value().clone() else {
                unreachable!()
            };
            let ParseVal::StructAppWithMarker(s, m) = cs[2].as_value() else {
                unreachable!()
            };
            v.push((s.clone(), m.clone()));
            ParseVal::StructParents(v)
        },
    );
    g.add_production(
        struct_parents_comma,
        vec![
            Symbol::NonTerminal(struct_parents_comma),
            sym(","),
            word("and"),
            Symbol::NonTerminal(struct_parent),
        ],
        |cs| {
            let ParseVal::StructParents(mut v) = cs[0].as_value().clone() else {
                unreachable!()
            };
            let ParseVal::StructAppWithMarker(s, m) = cs[3].as_value() else {
                unreachable!()
            };
            v.push((s.clone(), m.clone()));
            ParseVal::StructParents(v)
        },
    );
    g.add_production(
        struct_parents,
        vec![
            Symbol::NonTerminal(struct_parent),
            word("and"),
            Symbol::NonTerminal(struct_parent),
        ],
        |cs| {
            let ParseVal::StructAppWithMarker(s1, m1) = cs[0].as_value() else {
                unreachable!()
            };
            let ParseVal::StructAppWithMarker(s2, m2) = cs[2].as_value() else {
                unreachable!()
            };
            ParseVal::StructParents(vec![(s1.clone(), m1.clone()), (s2.clone(), m2.clone())])
        },
    );
    g.add_production(
        struct_parents,
        vec![
            Symbol::NonTerminal(struct_parents_comma),
            sym(","),
            Symbol::NonTerminal(struct_parent),
        ],
        |cs| {
            let ParseVal::StructParents(mut v) = cs[0].as_value().clone() else {
                unreachable!()
            };
            let ParseVal::StructAppWithMarker(s, m) = cs[2].as_value() else {
                unreachable!()
            };
            v.push((s.clone(), m.clone()));
            ParseVal::StructParents(v)
        },
    );
    g.add_production(
        struct_parents,
        vec![
            Symbol::NonTerminal(struct_parents_comma),
            sym(","),
            word("and"),
            Symbol::NonTerminal(struct_parent),
        ],
        |cs| {
            let ParseVal::StructParents(mut v) = cs[0].as_value().clone() else {
                unreachable!()
            };
            let ParseVal::StructAppWithMarker(s, m) = cs[3].as_value() else {
                unreachable!()
            };
            v.push((s.clone(), m.clone()));
            ParseVal::StructParents(v)
        },
    );

    // Struct field: `\item [label] Word* $\cmd [ "[" expr "]" ] [spec]$ ;`
    let any_word = GBuilder::terminal("<word>", |lt| matches!(lt.value, Token::Word(_)));
    let words0 = g.new_nonterminal("Words0");
    g.add_production(words0, vec![], |_| ParseVal::Unit);
    g.add_production(words0, vec![Symbol::NonTerminal(words0), any_word], |_| {
        ParseVal::Unit
    });
    let opt_owner = g.new_nonterminal("OptFieldOwner");
    g.add_production(opt_owner, vec![], |_| ParseVal::OptExpr(None));
    g.add_production(
        opt_owner,
        vec![
            tok_eq(Token::BracketL),
            Symbol::NonTerminal(nts.expr),
            tok_eq(Token::BracketR),
        ],
        |cs| ParseVal::OptExpr(Some(cs[1].as_value().as_expr())),
    );
    let opt_field_spec = g.new_nonterminal("OptFieldSpec");
    g.add_production(opt_field_spec, vec![], |_| ParseVal::OptStmt(None));
    let funs = lexicon.binary_command_marker("funs");
    g.add_production(
        opt_field_spec,
        vec![
            sym(":"),
            Symbol::NonTerminal(nts.expr),
            cmd("to"),
            Symbol::NonTerminal(nts.expr),
        ],
        move |cs| {
            let loc = cs[0].as_token().location.clone();
            ParseVal::OptStmt(Some(crate::abstract_ast::Stmt::Formula(Formula::SetMap(
                loc.clone(),
                funs.clone(),
                Box::new(Expr::Var(crate::abstract_ast::VarSymbol::named(loc, "_"))),
                Box::new(cs[1].as_value().as_expr()),
                Box::new(cs[3].as_value().as_expr()),
            ))))
        },
    );
    g.add_production(
        opt_field_spec,
        vec![
            Symbol::NonTerminal(nts.signed_rel),
            Symbol::NonTerminal(nts.exprs),
        ],
        |cs| {
            let (sign, relation) = cs[0].as_value().as_rel();
            ParseVal::OptStmt(Some(crate::abstract_ast::Stmt::Formula(Formula::Chain(
                Chain::Base {
                    lhs: Vec::new(),
                    sign,
                    relation,
                    rhs: cs[1].as_value().as_exprs(),
                },
            ))))
        },
    );

    let struct_field = g.new_nonterminal("StructField");
    g.add_guarded_production(
        struct_field,
        vec![
            cmd("item"),
            Symbol::NonTerminal(nts.opt_label),
            Symbol::NonTerminal(words0),
            begin_env("math"),
            any_cmd_tok(),
            Symbol::NonTerminal(opt_owner),
            Symbol::NonTerminal(opt_field_spec),
            end_env("math"),
            sym(";"),
        ],
        |cs| {
            let lt = cs[4].as_token();
            let Token::Command(name) = &lt.value else {
                unreachable!()
            };
            let owner = cs[5].as_value().as_opt_expr();
            let spec = cs[6].as_value().as_opt_stmt().and_then(|s| match &s {
                crate::abstract_ast::Stmt::Formula(f) => Some(f.clone()),
                _ => None,
            });
            // Match Haskell `FieldEnvelope.hs:68-69`: a field specification requires an explicit owner.
            if spec.is_some() && owner.is_none() {
                return None;
            }
            Some(ParseVal::StructField(StructField {
                location: lt.location.clone(),
                label: cs[1].as_value().as_opt_marker(),
                symbol: StructSymbol(name.clone()),
                owner,
                spec,
            }))
        },
    );
    let struct_fields = g.new_nonterminal("StructFields");
    g.add_production(
        struct_fields,
        vec![Symbol::NonTerminal(struct_field)],
        |cs| {
            let ParseVal::StructField(f) = cs[0].as_value() else {
                unreachable!()
            };
            ParseVal::StructFields(vec![f.clone()])
        },
    );
    g.add_production(
        struct_fields,
        vec![
            Symbol::NonTerminal(struct_fields),
            Symbol::NonTerminal(struct_field),
        ],
        |cs| {
            let ParseVal::StructFields(mut v) = cs[0].as_value().clone() else {
                unreachable!()
            };
            let ParseVal::StructField(f) = cs[1].as_value() else {
                unreachable!()
            };
            v.push(f.clone());
            ParseVal::StructFields(v)
        },
    );

    let opt_equipped = g.new_nonterminal("OptEquipped");
    g.add_production(opt_equipped, vec![], |_| ParseVal::StructFields(Vec::new()));
    for w in ["equipped", "together"] {
        g.add_production(
            opt_equipped,
            vec![
                word(w),
                word("with"),
                begin_env("enumerate"),
                Symbol::NonTerminal(struct_fields),
                end_env("enumerate"),
            ],
            |cs| cs[3].as_value().clone(),
        );
    }

    let marked_stmt = g.new_nonterminal("MarkedStmt");
    let marked_stmts = g.new_nonterminal("MarkedStmts");
    g.add_production(
        marked_stmt,
        vec![
            cmd("item"),
            Symbol::NonTerminal(nts.req_label),
            Symbol::NonTerminal(nts.stmt),
            sym("."),
        ],
        |cs| ParseVal::MarkedStmt(cs[1].as_value().as_marker(), cs[2].as_value().as_stmt()),
    );
    g.add_production(marked_stmts, vec![Symbol::NonTerminal(marked_stmt)], |cs| {
        let ParseVal::MarkedStmt(m, s) = cs[0].as_value() else {
            unreachable!()
        };
        ParseVal::MarkedStmts(vec![(m.clone(), s.clone())])
    });
    g.add_production(
        marked_stmts,
        vec![
            Symbol::NonTerminal(marked_stmts),
            Symbol::NonTerminal(marked_stmt),
        ],
        |cs| {
            let ParseVal::MarkedStmts(mut v) = cs[0].as_value().clone() else {
                unreachable!()
            };
            let ParseVal::MarkedStmt(m, s) = cs[1].as_value() else {
                unreachable!()
            };
            v.push((m.clone(), s.clone()));
            ParseVal::MarkedStmts(v)
        },
    );

    let struct_tail = g.new_nonterminal("StructTail");
    g.add_production(struct_tail, vec![sym(".")], |_| {
        ParseVal::MarkedStmts(Vec::new())
    });
    // Match Haskell `Concrete.hs:1282, 1688-1692` (`enumeratedMarked` = `many1`):
    // `such that \begin{enumerate}...\end{enumerate}` requires at least one labeled axiom.
    g.add_production(
        struct_tail,
        vec![
            Symbol::NonTerminal(nts.such_that_kw),
            begin_env("enumerate"),
            Symbol::NonTerminal(marked_stmts),
            end_env("enumerate"),
        ],
        |cs| cs[2].as_value().clone(),
    );

    g.add_production(
        nts.block,
        vec![
            begin_env("struct"),
            Symbol::NonTerminal(nts.opt_title),
            Symbol::NonTerminal(nts.req_label),
            Symbol::NonTerminal(nts.asms),
            Symbol::NonTerminal(nts.an_kw),
            Symbol::NonTerminal(struct_head),
            Symbol::NonTerminal(extends_kw),
            Symbol::NonTerminal(struct_parents),
            Symbol::NonTerminal(opt_equipped),
            Symbol::NonTerminal(struct_tail),
            end_env("struct"),
        ],
        |cs| {
            let (noun, vars, _) = cs[5].as_value().as_noun_with_names();
            let ParseVal::StructParents(parents) = cs[7].as_value().clone() else {
                unreachable!()
            };
            let ParseVal::StructFields(fields) = cs[8].as_value().clone() else {
                unreachable!()
            };
            let ParseVal::MarkedStmts(axioms) = cs[9].as_value().clone() else {
                unreachable!()
            };
            ParseVal::Block(Block::Struct {
                location: cs[0].as_token().location.clone(),
                title: cs[1].as_value().as_opt_title(),
                marker: cs[2].as_value().as_marker(),
                struct_decl: StructDecl {
                    assumptions: cs[3].as_value().as_asms(),
                    name: noun.item,
                    subject: vars[0].clone(),
                    params: vars[1..].to_vec(),
                    parents,
                    fields,
                    axioms,
                },
            })
        },
    );

    // --- 10. Construction & 11. Instance ---
    for item in &lexicon.struct_nouns {
        let (prefix, suffix) = split_on_variable_slot(&item.pattern.sg.0);
        // Construction: `asms "the" <prefix> $ sym_pat = expr $ <suffix> .`
        {
            let mut rhs = vec![
                begin_env("construction"),
                Symbol::NonTerminal(nts.opt_title),
                Symbol::NonTerminal(nts.req_label),
                Symbol::NonTerminal(nts.asms),
                word("the"),
            ];
            let mut arg_indices = Vec::new();
            for part in prefix {
                match part {
                    Some(tok) => rhs.push(tok_eq(tok.clone())),
                    None => {
                        arg_indices.push(rhs.len());
                        rhs.push(Symbol::NonTerminal(nts.term));
                    }
                }
            }
            rhs.push(begin_env("math"));
            let pat_idx = rhs.len();
            rhs.push(Symbol::NonTerminal(nts.symbol_pattern));
            rhs.push(sym("="));
            let body_idx = rhs.len();
            rhs.push(Symbol::NonTerminal(nts.expr));
            rhs.push(end_env("math"));
            for part in suffix {
                match part {
                    Some(tok) => rhs.push(tok_eq(tok.clone())),
                    None => {
                        arg_indices.push(rhs.len());
                        rhs.push(Symbol::NonTerminal(nts.term));
                    }
                }
            }
            rhs.push(sym("."));
            rhs.push(end_env("construction"));
            let it = item.clone();
            g.add_production(nts.block, rhs, move |cs| {
                let args = arg_indices
                    .iter()
                    .map(|&i| cs[i].as_value().as_term())
                    .collect();
                ParseVal::Block(Block::Construction {
                    location: cs[0].as_token().location.clone(),
                    title: cs[1].as_value().as_opt_title(),
                    marker: cs[2].as_value().as_marker(),
                    construction: ConstructionDecl {
                        assumptions: cs[3].as_value().as_asms(),
                        struct_app: crate::abstract_ast::StructApplication {
                            phrase: it.clone(),
                            arguments: args,
                        },
                        head: cs[pat_idx].as_value().as_symbol_pattern(),
                        body: cs[body_idx].as_value().as_expr(),
                    },
                })
            });
        }
        // Instance (equation & natural forms)
        {
            let mut rhs = vec![
                begin_env("instance"),
                Symbol::NonTerminal(nts.opt_title),
                Symbol::NonTerminal(nts.req_label),
                word("the"),
            ];
            let mut arg_indices = Vec::new();
            for part in prefix {
                match part {
                    Some(tok) => rhs.push(tok_eq(tok.clone())),
                    None => {
                        arg_indices.push(rhs.len());
                        rhs.push(Symbol::NonTerminal(nts.term));
                    }
                }
            }
            rhs.push(begin_env("math"));
            let tok_idx = rhs.len();
            rhs.push(Symbol::NonTerminal(typed_const_tok));
            rhs.push(sym("="));
            let body_idx = rhs.len();
            rhs.push(Symbol::NonTerminal(nts.expr));
            rhs.push(end_env("math"));
            for part in suffix {
                match part {
                    Some(tok) => rhs.push(tok_eq(tok.clone())),
                    None => {
                        arg_indices.push(rhs.len());
                        rhs.push(Symbol::NonTerminal(nts.term));
                    }
                }
            }
            rhs.push(sym("."));
            rhs.push(end_env("instance"));
            let it = item.clone();
            g.add_production(nts.block, rhs, move |cs| {
                let args = arg_indices
                    .iter()
                    .map(|&i| cs[i].as_value().as_term())
                    .collect();
                ParseVal::Block(Block::Instance {
                    location: cs[0].as_token().location.clone(),
                    title: cs[1].as_value().as_opt_title(),
                    marker: cs[2].as_value().as_marker(),
                    instance: InstanceDecl {
                        struct_app: crate::abstract_ast::StructApplication {
                            phrase: it.clone(),
                            arguments: args,
                        },
                        token: cs[tok_idx].as_value().as_tok().value,
                        body: cs[body_idx].as_value().as_expr(),
                    },
                })
            });
        }
        {
            let mut rhs = vec![
                begin_env("instance"),
                Symbol::NonTerminal(nts.opt_title),
                Symbol::NonTerminal(nts.req_label),
                word("the"),
            ];
            let mut arg_indices = Vec::new();
            for part in prefix {
                match part {
                    Some(tok) => rhs.push(tok_eq(tok.clone())),
                    None => {
                        arg_indices.push(rhs.len());
                        rhs.push(Symbol::NonTerminal(nts.term));
                    }
                }
            }
            rhs.push(begin_env("math"));
            let tok_idx = rhs.len();
            rhs.push(Symbol::NonTerminal(typed_const_tok));
            rhs.push(end_env("math"));
            for part in suffix {
                match part {
                    Some(tok) => rhs.push(tok_eq(tok.clone())),
                    None => {
                        arg_indices.push(rhs.len());
                        rhs.push(Symbol::NonTerminal(nts.term));
                    }
                }
            }
            rhs.push(word("is"));
            rhs.push(begin_env("math"));
            let body_idx = rhs.len();
            rhs.push(Symbol::NonTerminal(nts.expr));
            rhs.push(end_env("math"));
            rhs.push(sym("."));
            rhs.push(end_env("instance"));
            let it = item.clone();
            g.add_production(nts.block, rhs, move |cs| {
                let args = arg_indices
                    .iter()
                    .map(|&i| cs[i].as_value().as_term())
                    .collect();
                ParseVal::Block(Block::Instance {
                    location: cs[0].as_token().location.clone(),
                    title: cs[1].as_value().as_opt_title(),
                    marker: cs[2].as_value().as_marker(),
                    instance: InstanceDecl {
                        struct_app: crate::abstract_ast::StructApplication {
                            phrase: it.clone(),
                            arguments: args,
                        },
                        token: cs[tok_idx].as_value().as_tok().value,
                        body: cs[body_idx].as_value().as_expr(),
                    },
                })
            });
        }
    }

    // --- 5, 6, 7. Datatype, Recursive-Definition, Inductive ---
    let opt_inductively = g.new_nonterminal("OptInductively");
    g.add_production(opt_inductively, vec![], |_| ParseVal::Unit);
    g.add_production(opt_inductively, vec![word("inductively")], |_| {
        ParseVal::Unit
    });
    let opt_as_follows = g.new_nonterminal("OptAsFollows");
    g.add_production(opt_as_follows, vec![], |_| ParseVal::Unit);
    g.add_production(opt_as_follows, vec![word("as"), word("follows")], |_| {
        ParseVal::Unit
    });

    // 7. Inductive
    let math_formula = g.new_nonterminal("MathFormula");
    g.add_production(
        math_formula,
        vec![
            begin_env("math"),
            Symbol::NonTerminal(nts.formula),
            end_env("math"),
        ],
        |cs| cs[1].as_value().clone(),
    );
    let math_formulas = g.new_nonterminal("MathFormulas");
    g.add_production(
        math_formulas,
        vec![Symbol::NonTerminal(math_formula)],
        |cs| ParseVal::Formulas(vec![cs[0].as_value().as_formula()]),
    );
    let math_formulas_comma = g.new_nonterminal("MathFormulasComma");
    g.add_production(
        math_formulas_comma,
        vec![Symbol::NonTerminal(math_formula)],
        |cs| ParseVal::Formulas(vec![cs[0].as_value().as_formula()]),
    );
    g.add_production(
        math_formulas_comma,
        vec![
            Symbol::NonTerminal(math_formulas_comma),
            sym(","),
            Symbol::NonTerminal(math_formula),
        ],
        |cs| {
            let mut v = cs[0].as_value().as_formulas();
            v.push(cs[2].as_value().as_formula());
            ParseVal::Formulas(v)
        },
    );
    g.add_production(
        math_formulas_comma,
        vec![
            Symbol::NonTerminal(math_formulas_comma),
            sym(","),
            word("and"),
            Symbol::NonTerminal(math_formula),
        ],
        |cs| {
            let mut v = cs[0].as_value().as_formulas();
            v.push(cs[3].as_value().as_formula());
            ParseVal::Formulas(v)
        },
    );
    g.add_production(
        math_formulas,
        vec![
            Symbol::NonTerminal(math_formula),
            word("and"),
            Symbol::NonTerminal(math_formula),
        ],
        |cs| {
            ParseVal::Formulas(vec![
                cs[0].as_value().as_formula(),
                cs[2].as_value().as_formula(),
            ])
        },
    );
    g.add_production(
        math_formulas,
        vec![
            Symbol::NonTerminal(math_formulas_comma),
            sym(","),
            Symbol::NonTerminal(math_formula),
        ],
        |cs| {
            let mut v = cs[0].as_value().as_formulas();
            v.push(cs[2].as_value().as_formula());
            ParseVal::Formulas(v)
        },
    );
    g.add_production(
        math_formulas,
        vec![
            Symbol::NonTerminal(math_formulas_comma),
            sym(","),
            word("and"),
            Symbol::NonTerminal(math_formula),
        ],
        |cs| {
            let mut v = cs[0].as_value().as_formulas();
            v.push(cs[3].as_value().as_formula());
            ParseVal::Formulas(v)
        },
    );

    let ind_intro = g.new_nonterminal("IndIntro");
    let ind_intros = g.new_nonterminal("IndIntros");
    g.add_production(
        ind_intro,
        vec![cmd("item"), Symbol::NonTerminal(math_formula), sym(".")],
        |cs| {
            ParseVal::InductiveIntro(InductiveIntro {
                premises: Vec::new(),
                conclusion: cs[1].as_value().as_formula(),
            })
        },
    );
    g.add_production(
        ind_intro,
        vec![
            cmd("item"),
            word("if"),
            Symbol::NonTerminal(math_formulas),
            sym(","),
            word("then"),
            Symbol::NonTerminal(math_formula),
            sym("."),
        ],
        |cs| {
            ParseVal::InductiveIntro(InductiveIntro {
                premises: cs[2].as_value().as_formulas(),
                conclusion: cs[5].as_value().as_formula(),
            })
        },
    );
    g.add_production(ind_intros, vec![Symbol::NonTerminal(ind_intro)], |cs| {
        let ParseVal::InductiveIntro(i) = cs[0].as_value() else {
            unreachable!()
        };
        ParseVal::InductiveIntros(vec![i.clone()])
    });
    g.add_production(
        ind_intros,
        vec![
            Symbol::NonTerminal(ind_intros),
            Symbol::NonTerminal(ind_intro),
        ],
        |cs| {
            let ParseVal::InductiveIntros(mut v) = cs[0].as_value().clone() else {
                unreachable!()
            };
            let ParseVal::InductiveIntro(i) = cs[1].as_value() else {
                unreachable!()
            };
            v.push(i.clone());
            ParseVal::InductiveIntros(v)
        },
    );
    g.add_production(
        nts.block,
        vec![
            begin_env("inductive"),
            Symbol::NonTerminal(nts.opt_title),
            Symbol::NonTerminal(nts.req_label),
            word("define"),
            begin_env("math"),
            Symbol::NonTerminal(nts.symbol_pattern),
            cmd("subseteq"),
            Symbol::NonTerminal(nts.expr),
            end_env("math"),
            Symbol::NonTerminal(opt_inductively),
            Symbol::NonTerminal(opt_as_follows),
            sym("."),
            begin_env("enumerate"),
            Symbol::NonTerminal(ind_intros),
            end_env("enumerate"),
            end_env("inductive"),
        ],
        |cs| {
            let ParseVal::InductiveIntros(intros) = cs[13].as_value().clone() else {
                unreachable!()
            };
            ParseVal::Block(Block::Inductive {
                location: cs[0].as_token().location.clone(),
                title: cs[1].as_value().as_opt_title(),
                marker: cs[2].as_value().as_marker(),
                inductive: InductiveDecl {
                    head: cs[5].as_value().as_symbol_pattern(),
                    carrier: cs[7].as_value().as_expr(),
                    intros,
                },
            })
        },
    );

    // 5. Datatype
    let dt_bound = g.new_nonterminal("DtBound");
    let dt_bounds = g.new_nonterminal("DtBounds");
    g.add_production(
        dt_bound,
        vec![
            begin_env("math"),
            Symbol::NonTerminal(nts.var_sym),
            cmd("in"),
            Symbol::NonTerminal(nts.expr),
            end_env("math"),
        ],
        |cs| {
            ParseVal::ReplaceBounds(vec![(
                cs[1].as_value().as_var(),
                cs[3].as_value().as_expr(),
            )])
        },
    );
    g.add_production(dt_bounds, vec![Symbol::NonTerminal(dt_bound)], |cs| {
        cs[0].as_value().clone()
    });
    let dt_bounds_comma = g.new_nonterminal("DtBoundsComma");
    g.add_production(dt_bounds_comma, vec![Symbol::NonTerminal(dt_bound)], |cs| {
        cs[0].as_value().clone()
    });
    g.add_production(
        dt_bounds_comma,
        vec![
            Symbol::NonTerminal(dt_bounds_comma),
            sym(","),
            Symbol::NonTerminal(dt_bound),
        ],
        |cs| {
            let mut v = cs[0].as_value().as_replace_bounds();
            v.extend(cs[2].as_value().as_replace_bounds());
            ParseVal::ReplaceBounds(v)
        },
    );
    g.add_production(
        dt_bounds_comma,
        vec![
            Symbol::NonTerminal(dt_bounds_comma),
            sym(","),
            word("and"),
            Symbol::NonTerminal(dt_bound),
        ],
        |cs| {
            let mut v = cs[0].as_value().as_replace_bounds();
            v.extend(cs[3].as_value().as_replace_bounds());
            ParseVal::ReplaceBounds(v)
        },
    );
    g.add_production(
        dt_bounds,
        vec![
            Symbol::NonTerminal(dt_bound),
            word("and"),
            Symbol::NonTerminal(dt_bound),
        ],
        |cs| {
            let mut v = cs[0].as_value().as_replace_bounds();
            v.extend(cs[2].as_value().as_replace_bounds());
            ParseVal::ReplaceBounds(v)
        },
    );
    g.add_production(
        dt_bounds,
        vec![
            Symbol::NonTerminal(dt_bounds_comma),
            sym(","),
            Symbol::NonTerminal(dt_bound),
        ],
        |cs| {
            let mut v = cs[0].as_value().as_replace_bounds();
            v.extend(cs[2].as_value().as_replace_bounds());
            ParseVal::ReplaceBounds(v)
        },
    );
    g.add_production(
        dt_bounds,
        vec![
            Symbol::NonTerminal(dt_bounds_comma),
            sym(","),
            word("and"),
            Symbol::NonTerminal(dt_bound),
        ],
        |cs| {
            let mut v = cs[0].as_value().as_replace_bounds();
            v.extend(cs[3].as_value().as_replace_bounds());
            ParseVal::ReplaceBounds(v)
        },
    );

    let dt_clause = g.new_nonterminal("DtClause");
    let dt_clauses = g.new_nonterminal("DtClauses");
    g.add_production(
        dt_clause,
        vec![
            item_or_named_item_tok(),
            begin_env("math"),
            Symbol::NonTerminal(nts.expr),
            cmd("in"),
            Symbol::NonTerminal(nts.expr),
            end_env("math"),
            sym("."),
        ],
        |cs| {
            let name = match &cs[0].as_token().value {
                Token::NamedItem(s) => Some(s.clone()),
                _ => None,
            };
            ParseVal::DatatypeClause(DatatypeClause {
                name,
                element: cs[2].as_value().as_expr(),
                target: cs[4].as_value().as_expr(),
                bounds: Vec::new(),
            })
        },
    );
    g.add_production(
        dt_clause,
        vec![
            item_or_named_item_tok(),
            begin_env("math"),
            Symbol::NonTerminal(nts.expr),
            cmd("in"),
            Symbol::NonTerminal(nts.expr),
            end_env("math"),
            word("for"),
            Symbol::NonTerminal(dt_bounds),
            sym("."),
        ],
        |cs| {
            let name = match &cs[0].as_token().value {
                Token::NamedItem(s) => Some(s.clone()),
                _ => None,
            };
            ParseVal::DatatypeClause(DatatypeClause {
                name,
                element: cs[2].as_value().as_expr(),
                target: cs[4].as_value().as_expr(),
                bounds: cs[7].as_value().as_replace_bounds(),
            })
        },
    );
    g.add_production(dt_clauses, vec![Symbol::NonTerminal(dt_clause)], |cs| {
        let ParseVal::DatatypeClause(c) = cs[0].as_value() else {
            unreachable!()
        };
        ParseVal::DatatypeClauses(vec![c.clone()])
    });
    g.add_production(
        dt_clauses,
        vec![
            Symbol::NonTerminal(dt_clauses),
            Symbol::NonTerminal(dt_clause),
        ],
        |cs| {
            let ParseVal::DatatypeClauses(mut v) = cs[0].as_value().clone() else {
                unreachable!()
            };
            let ParseVal::DatatypeClause(c) = cs[1].as_value() else {
                unreachable!()
            };
            v.push(c.clone());
            ParseVal::DatatypeClauses(v)
        },
    );
    g.add_production(
        nts.block,
        vec![
            begin_env("datatype"),
            Symbol::NonTerminal(nts.opt_title),
            Symbol::NonTerminal(nts.req_label),
            word("define"),
            begin_env("math"),
            Symbol::NonTerminal(nts.expr),
            end_env("math"),
            Symbol::NonTerminal(opt_inductively),
            Symbol::NonTerminal(opt_as_follows),
            sym("."),
            begin_env("enumerate"),
            Symbol::NonTerminal(dt_clauses),
            end_env("enumerate"),
            end_env("datatype"),
        ],
        |cs| {
            let ParseVal::DatatypeClauses(clauses) = cs[11].as_value().clone() else {
                unreachable!()
            };
            ParseVal::Block(Block::Datatype {
                location: cs[0].as_token().location.clone(),
                title: cs[1].as_value().as_opt_title(),
                marker: cs[2].as_value().as_marker(),
                datatype: DatatypeDecl {
                    head: cs[5].as_value().as_expr(),
                    clauses,
                },
            })
        },
    );

    // 6. Recursive-definition
    let rec_head = g.new_nonterminal("RecHead");
    g.add_production(
        rec_head,
        vec![
            begin_env("math"),
            Symbol::NonTerminal(nts.symbol_pattern),
            end_env("math"),
        ],
        |cs| {
            let ParseVal::SymbolPattern(sp) = cs[1].as_value() else {
                unreachable!()
            };
            ParseVal::RecursiveHead(crate::abstract_ast::RecursiveHead::Function(sp.clone()))
        },
    );
    g.add_production(rec_head, vec![Symbol::NonTerminal(defn_sym_pred)], |cs| {
        let ParseVal::DefnHead(DefnHead::SymbolicPredicate(pred, m, vars)) = cs[0].as_value()
        else {
            unreachable!()
        };
        ParseVal::RecursiveHead(crate::abstract_ast::RecursiveHead::Predicate(
            pred.clone(),
            m.clone(),
            vars.clone(),
        ))
    });

    let rec_clause = g.new_nonterminal("RecClause");
    let rec_clauses = g.new_nonterminal("RecClauses");
    g.add_production(
        rec_clause,
        vec![
            item_or_named_item_tok(),
            begin_env("math"),
            Symbol::NonTerminal(nts.expr),
            sym("="),
            Symbol::NonTerminal(nts.expr),
            end_env("math"),
            sym("."),
        ],
        |cs| {
            let name = match &cs[0].as_token().value {
                Token::NamedItem(s) => Some(s.clone()),
                _ => None,
            };
            ParseVal::RecursiveClause(RecursiveClause::Equation {
                name,
                lhs: cs[2].as_value().as_expr(),
                rhs: cs[4].as_value().as_expr(),
            })
        },
    );
    g.add_production(
        rec_clause,
        vec![
            item_or_named_item_tok(),
            Symbol::NonTerminal(math_formula),
            Symbol::NonTerminal(nts.iff_kw),
            Symbol::NonTerminal(nts.stmt),
            sym("."),
        ],
        |cs| {
            let name = match &cs[0].as_token().value {
                Token::NamedItem(s) => Some(s.clone()),
                _ => None,
            };
            ParseVal::RecursiveClause(RecursiveClause::Equivalence {
                name,
                lhs: cs[1].as_value().as_formula(),
                rhs: cs[3].as_value().as_stmt(),
            })
        },
    );
    g.add_production(rec_clauses, vec![Symbol::NonTerminal(rec_clause)], |cs| {
        let ParseVal::RecursiveClause(c) = cs[0].as_value() else {
            unreachable!()
        };
        ParseVal::RecursiveClauses(vec![c.clone()])
    });
    g.add_production(
        rec_clauses,
        vec![
            Symbol::NonTerminal(rec_clauses),
            Symbol::NonTerminal(rec_clause),
        ],
        |cs| {
            let ParseVal::RecursiveClauses(mut v) = cs[0].as_value().clone() else {
                unreachable!()
            };
            let ParseVal::RecursiveClause(c) = cs[1].as_value() else {
                unreachable!()
            };
            v.push(c.clone());
            ParseVal::RecursiveClauses(v)
        },
    );
    g.add_production(
        nts.block,
        vec![
            begin_env("recursive-definition"),
            Symbol::NonTerminal(nts.opt_title),
            Symbol::NonTerminal(nts.req_label),
            Symbol::NonTerminal(nts.asms),
            word("define"),
            Symbol::NonTerminal(rec_head),
            word("recursively"),
            word("for"),
            begin_env("math"),
            Symbol::NonTerminal(nts.var_sym),
            cmd("in"),
            Symbol::NonTerminal(nts.expr),
            end_env("math"),
            word("as"),
            word("follows"),
            sym("."),
            begin_env("enumerate"),
            Symbol::NonTerminal(rec_clauses),
            end_env("enumerate"),
            end_env("recursive-definition"),
        ],
        |cs| {
            let ParseVal::RecursiveHead(head) = cs[5].as_value().clone() else {
                unreachable!()
            };
            let ParseVal::RecursiveClauses(clauses) = cs[17].as_value().clone() else {
                unreachable!()
            };
            ParseVal::Block(Block::RecursiveDefinition {
                location: cs[0].as_token().location.clone(),
                title: cs[1].as_value().as_opt_title(),
                marker: cs[2].as_value().as_marker(),
                recursive: RecursiveDecl {
                    assumptions: cs[3].as_value().as_asms(),
                    head,
                    domain_var: cs[9].as_value().as_var(),
                    domain: cs[11].as_value().as_expr(),
                    clauses,
                },
            })
        },
    );

    let _ = std::marker::PhantomData::<RelationSymbol>;
}
