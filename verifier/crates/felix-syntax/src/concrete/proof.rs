//! Justifications, calculations, and all 17 proof steps (`Felix.Syntax.Concrete`
//! Section 1.12 item 12).

use crate::abstract_ast::{
    Calc, CalcQuantifier, CalcRelationLink, Case, FixBinder, Justification, Marker, NamedCase,
    Proof, ProofEnd, Relation, RelationSymbol, Sign,
};
use crate::concrete::{
    begin_env, case_heading_tok, cmd, cmd_ref, end_env, split_outer_textual_conjunction, sym,
    tok_eq, word, DefineItem, GBuilder, ParseVal, SharedNts,
};
use crate::earley::Symbol;
use crate::token::Token;

fn fold_define_items(items: Vec<DefineItem>, cont: Proof) -> Proof {
    items.into_iter().rev().fold(cont, |acc, item| match item {
        DefineItem::Untyped(loc, v, e) => Proof::Define(loc, v, e, Box::new(acc)),
        DefineItem::Typed(loc, v, ty, te) => Proof::DefineTyped(loc, v, ty, te, Box::new(acc)),
    })
}

pub(crate) fn build(g: &mut GBuilder, nts: SharedNts) {
    // --- All 9 Justifications ---
    g.add_production(nts.just, vec![], |_| {
        ParseVal::Just(Justification::Implicit)
    });
    g.add_production(
        nts.just,
        vec![word("by"), word("set"), word("extensionality")],
        |_| ParseVal::Just(Justification::SetExt),
    );
    g.add_production(
        nts.just,
        vec![word("by"), word("structure"), word("extensionality")],
        |_| ParseVal::Just(Justification::StructureExt),
    );
    g.add_production(nts.just, vec![word("by"), word("extensionality")], |_| {
        ParseVal::Just(Justification::Extensionality)
    });
    g.add_production(nts.just, vec![word("by"), cmd("auto")], |_| {
        ParseVal::Just(Justification::Auto(None))
    });
    g.add_production(nts.just, vec![word("by"), cmd_ref("auto")], |cs| {
        let Token::CommandReference(_, ms) = &cs[1].as_token().value else {
            unreachable!()
        };
        ParseVal::Just(Justification::Auto(Some(
            ms.iter().cloned().map(Marker).collect(),
        )))
    });
    g.add_production(nts.just, vec![word("by"), cmd_ref("obv")], |cs| {
        let Token::CommandReference(_, ms) = &cs[1].as_token().value else {
            unreachable!()
        };
        ParseVal::Just(Justification::ObviousReferences(
            ms.iter().cloned().map(Marker).collect(),
        ))
    });
    g.add_production(nts.just, vec![word("by"), word("assumption")], |_| {
        ParseVal::Just(Justification::Assumption)
    });
    g.add_production(nts.just, vec![word("by"), word("definition")], |_| {
        ParseVal::Just(Justification::Definition)
    });
    g.add_production(nts.just, vec![word("by"), word("notion")], |_| {
        ParseVal::Just(Justification::Notion)
    });

    // --- Shared proof keywords ---
    let now_kw = g.new_nonterminal("NowKw");
    for w in [
        "then",
        "next",
        "now",
        "first",
        "finally",
        "subsequently",
        "ultimately",
    ] {
        g.add_production(now_kw, vec![word(w)], |cs| {
            ParseVal::Loc(cs[0].as_token().location.clone())
        });
    }
    let opt_now = g.new_nonterminal("OptNow");
    g.add_production(opt_now, vec![], |_| ParseVal::Unit);
    g.add_production(opt_now, vec![Symbol::NonTerminal(now_kw)], |_| {
        ParseVal::Unit
    });

    let suppose_kw = g.new_nonterminal("ProofSupposeKw");
    for seq in [
        vec![word("suppose")],
        vec![word("suppose"), word("that")],
        vec![word("assume")],
        vec![word("assume"), word("that")],
    ] {
        g.add_production(suppose_kw, seq, |cs| {
            ParseVal::Loc(cs[0].as_token().location.clone())
        });
    }

    let show_kw = g.new_nonterminal("ShowKw");
    for seq in [
        vec![Symbol::NonTerminal(opt_now), word("show")],
        vec![Symbol::NonTerminal(opt_now), word("show"), word("that")],
        vec![Symbol::NonTerminal(opt_now), word("we"), word("show")],
        vec![
            Symbol::NonTerminal(opt_now),
            word("we"),
            word("show"),
            word("that"),
        ],
    ] {
        g.add_production(show_kw, seq, |_| ParseVal::Unit);
    }

    let take_kw = g.new_nonterminal("TakeKw");
    for w in ["take", "consider"] {
        g.add_production(take_kw, vec![Symbol::NonTerminal(opt_now), word(w)], |cs| {
            ParseVal::Loc(cs[1].as_token().location.clone())
        });
    }

    let since_kw = g.new_nonterminal("SinceKw");
    for w in ["since", "because"] {
        g.add_production(since_kw, vec![word(w)], |cs| {
            ParseVal::Loc(cs[0].as_token().location.clone())
        });
    }

    let have_kw = g.new_nonterminal("HaveKw");
    g.add_production(have_kw, vec![word("we"), word("have")], |cs| {
        ParseVal::Loc(cs[0].as_token().location.clone())
    });
    g.add_production(
        have_kw,
        vec![word("we"), word("have"), word("that")],
        |cs| ParseVal::Loc(cs[0].as_token().location.clone()),
    );

    let have_intro = g.new_nonterminal("HaveIntro");
    for w in [
        "thus",
        "hence",
        "then",
        "next",
        "now",
        "first",
        "finally",
        "subsequently",
        "ultimately",
        "therefore",
    ] {
        g.add_production(have_intro, vec![word(w)], |cs| {
            ParseVal::Loc(cs[0].as_token().location.clone())
        });
    }
    g.add_production(have_intro, vec![word("particularly"), sym(",")], |cs| {
        ParseVal::Loc(cs[0].as_token().location.clone())
    });
    g.add_production(
        have_intro,
        vec![word("in"), word("particular"), sym(",")],
        |cs| ParseVal::Loc(cs[0].as_token().location.clone()),
    );
    g.add_production(have_intro, vec![Symbol::NonTerminal(have_kw)], |cs| {
        cs[0].as_value().clone()
    });

    // --- 17. QedEnd / Omitted / Contradiction ---
    g.add_production(nts.proof, vec![], |_| {
        ParseVal::Proof(Proof::QedEnd(
            ProofEnd::Ordinary(None),
            Justification::Implicit,
        ))
    });
    g.add_production(nts.proof, vec![word("omitted"), sym(".")], |cs| {
        ParseVal::Proof(Proof::Omitted(cs[0].as_token().location.clone()))
    });
    g.add_production(
        nts.proof,
        vec![word("follows"), Symbol::NonTerminal(nts.just), sym(".")],
        |cs| {
            ParseVal::Proof(Proof::QedEnd(
                ProofEnd::Ordinary(Some(cs[0].as_token().location.clone())),
                cs[1].as_value().as_just(),
            ))
        },
    );
    for witness_w in ["witness", "witnesses"] {
        g.add_production(
            nts.proof,
            vec![
                word("follows"),
                word("with"),
                word(witness_w),
                begin_env("math"),
                Symbol::NonTerminal(nts.higher_app_args),
                end_env("math"),
                Symbol::NonTerminal(nts.just),
                sym("."),
            ],
            |cs| {
                ParseVal::Proof(Proof::QedEnd(
                    ProofEnd::Witness(
                        cs[0].as_token().location.clone(),
                        cs[4].as_value().as_typed_exprs(),
                    ),
                    cs[6].as_value().as_just(),
                ))
            },
        );
    }

    // 16. Contradiction: `[a] contradiction just .`
    g.add_production(
        nts.proof,
        vec![
            word("contradiction"),
            Symbol::NonTerminal(nts.just),
            sym("."),
        ],
        |cs| {
            ParseVal::Proof(Proof::Contradiction(
                cs[0].as_token().location.clone(),
                cs[1].as_value().as_just(),
            ))
        },
    );
    g.add_production(
        nts.proof,
        vec![
            word("a"),
            word("contradiction"),
            Symbol::NonTerminal(nts.just),
            sym("."),
        ],
        |cs| {
            ParseVal::Proof(Proof::Contradiction(
                cs[0].as_token().location.clone(),
                cs[2].as_value().as_just(),
            ))
        },
    );

    // 1. ByContradiction: `(suppose|assume) [that] not . proof`
    g.add_production(
        nts.proof,
        vec![
            Symbol::NonTerminal(suppose_kw),
            word("not"),
            sym("."),
            Symbol::NonTerminal(nts.proof),
        ],
        |cs| {
            ParseVal::Proof(Proof::ByContradiction(
                cs[0].as_value().as_loc(),
                Box::new(cs[3].as_value().as_proof()),
            ))
        },
    );

    // 2. ByCases: `\begin{byCase} [label] (\caseOf{stmt "."} proof)+ \end{byCase}`
    let case_nt = g.new_nonterminal("Case");
    let cases_nt = g.new_nonterminal("Cases");
    g.add_production(
        case_nt,
        vec![
            cmd("caseOf"),
            tok_eq(Token::InvisibleBraceL),
            Symbol::NonTerminal(nts.stmt),
            sym("."),
            tok_eq(Token::InvisibleBraceR),
            Symbol::NonTerminal(nts.proof),
        ],
        |cs| {
            ParseVal::Case(Case {
                case_of: cs[2].as_value().as_stmt(),
                proof: cs[5].as_value().as_proof(),
            })
        },
    );
    g.add_production(cases_nt, vec![Symbol::NonTerminal(case_nt)], |cs| {
        ParseVal::Cases(vec![cs[0].as_value().as_case()])
    });
    g.add_production(
        cases_nt,
        vec![Symbol::NonTerminal(cases_nt), Symbol::NonTerminal(case_nt)],
        |cs| {
            let mut v = cs[0].as_value().as_cases();
            v.push(cs[1].as_value().as_case());
            ParseVal::Cases(v)
        },
    );
    g.add_production(
        nts.proof,
        vec![
            begin_env("byCase"),
            Symbol::NonTerminal(nts.opt_label),
            Symbol::NonTerminal(cases_nt),
            end_env("byCase"),
        ],
        |cs| {
            ParseVal::Proof(Proof::ByCase(
                cs[0].as_token().location.clone(),
                cs[2].as_value().as_cases(),
            ))
        },
    );

    // 3, 4, 5. Inductions (`[Proof by ...]` LaTeX proof header)
    // BySetInduction: `[ proof by \in -induction [on term] ] proof`
    g.add_production(
        nts.proof,
        vec![
            tok_eq(Token::BracketL),
            word("proof"),
            word("by"),
            cmd("in"),
            word("-induction"),
            tok_eq(Token::BracketR),
            Symbol::NonTerminal(nts.proof),
        ],
        |cs| {
            ParseVal::Proof(Proof::BySetInduction(
                cs[0].as_token().location.clone(),
                None,
                Box::new(cs[6].as_value().as_proof()),
            ))
        },
    );
    g.add_production(
        nts.proof,
        vec![
            tok_eq(Token::BracketL),
            word("proof"),
            word("by"),
            cmd("in"),
            word("-induction"),
            word("on"),
            Symbol::NonTerminal(nts.term),
            tok_eq(Token::BracketR),
            Symbol::NonTerminal(nts.proof),
        ],
        |cs| {
            ParseVal::Proof(Proof::BySetInduction(
                cs[0].as_token().location.clone(),
                Some(cs[6].as_value().as_term()),
                Box::new(cs[8].as_value().as_proof()),
            ))
        },
    );
    // ByOrdInduction: `[ proof by transfinite induction ] proof`
    g.add_production(
        nts.proof,
        vec![
            tok_eq(Token::BracketL),
            word("proof"),
            word("by"),
            word("transfinite"),
            word("induction"),
            tok_eq(Token::BracketR),
            Symbol::NonTerminal(nts.proof),
        ],
        |cs| {
            ParseVal::Proof(Proof::ByOrdInduction(
                cs[0].as_token().location.clone(),
                Box::new(cs[6].as_value().as_proof()),
            ))
        },
    );
    // ByStructuralInduction: `[ proof by structural induction on $x$ ] \begin{byCase} ... \end{byCase}`
    // Match Haskell `Concrete.hs:2168`: allow only single `Symbol("_")` separators (`R13-G6-B15`).
    let case_name_part = GBuilder::terminal("<case-name-part>", |lt| {
        matches!(&lt.value, Token::Word(_) | Token::Integer(_))
            || matches!(&lt.value, Token::Symbol(s) if s == "_")
    });
    let underscore_dot = GBuilder::terminal("<underscore-dot>", |_| false);
    let case_name_parts = g.new_nonterminal("CaseNameParts");
    g.add_production(case_name_parts, vec![case_name_part.clone()], |_| {
        ParseVal::Unit
    });
    g.add_production(
        case_name_parts,
        vec![Symbol::NonTerminal(case_name_parts), case_name_part],
        |_| ParseVal::Unit,
    );
    let named_case = g.new_nonterminal("NamedCase");
    let named_cases = g.new_nonterminal("NamedCases");
    g.add_production(
        named_case,
        vec![
            case_heading_tok(),
            tok_eq(Token::InvisibleBraceL),
            Symbol::NonTerminal(case_name_parts),
            sym("."),
            tok_eq(Token::InvisibleBraceR),
            Symbol::NonTerminal(nts.proof),
        ],
        |cs| {
            let lt = cs[0].as_token();
            let Token::CaseHeading(name) = &lt.value else {
                unreachable!()
            };
            ParseVal::NamedCase(NamedCase {
                location: lt.location.clone(),
                name: name.clone(),
                proof: cs[5].as_value().as_proof(),
            })
        },
    );
    g.add_production(
        named_case,
        vec![
            case_heading_tok(),
            tok_eq(Token::InvisibleBraceL),
            Symbol::NonTerminal(case_name_parts),
            underscore_dot.clone(),
            tok_eq(Token::InvisibleBraceR),
            Symbol::NonTerminal(nts.proof),
        ],
        |cs| {
            let lt = cs[0].as_token();
            let Token::CaseHeading(name) = &lt.value else {
                unreachable!()
            };
            ParseVal::NamedCase(NamedCase {
                location: lt.location.clone(),
                name: name.clone(),
                proof: cs[5].as_value().as_proof(),
            })
        },
    );
    g.add_production(
        named_case,
        vec![
            case_heading_tok(),
            tok_eq(Token::InvisibleBraceL),
            underscore_dot,
            tok_eq(Token::InvisibleBraceR),
            Symbol::NonTerminal(nts.proof),
        ],
        |cs| {
            let lt = cs[0].as_token();
            let Token::CaseHeading(name) = &lt.value else {
                unreachable!()
            };
            ParseVal::NamedCase(NamedCase {
                location: lt.location.clone(),
                name: name.clone(),
                proof: cs[4].as_value().as_proof(),
            })
        },
    );
    g.add_production(named_cases, vec![Symbol::NonTerminal(named_case)], |cs| {
        ParseVal::NamedCases(vec![cs[0].as_value().as_named_case()])
    });
    g.add_production(
        named_cases,
        vec![
            Symbol::NonTerminal(named_cases),
            Symbol::NonTerminal(named_case),
        ],
        |cs| {
            let mut v = cs[0].as_value().as_named_cases();
            v.push(cs[1].as_value().as_named_case());
            ParseVal::NamedCases(v)
        },
    );
    g.add_production(
        nts.proof,
        vec![
            tok_eq(Token::BracketL),
            word("proof"),
            word("by"),
            word("structural"),
            word("induction"),
            word("on"),
            Symbol::NonTerminal(nts.math_var),
            tok_eq(Token::BracketR),
            begin_env("byCase"),
            Symbol::NonTerminal(named_cases),
            end_env("byCase"),
        ],
        |cs| {
            ParseVal::Proof(Proof::ByStructuralInduction(
                cs[0].as_token().location.clone(),
                cs[6].as_value().as_var(),
                cs[9].as_value().as_named_cases(),
            ))
        },
    );

    // 6. Calc (`\begin{align*} (relationCalculations | biconditionals) \end{align*} proof`)
    let calc_expl = g.new_nonterminal("CalcExpl");
    g.add_production(calc_expl, vec![], |_| {
        ParseVal::Just(Justification::Implicit)
    });
    g.add_production(
        calc_expl,
        vec![
            begin_env("text"),
            Symbol::NonTerminal(nts.just),
            end_env("text"),
        ],
        |cs| cs[1].as_value().clone(),
    );
    // `\\` is skipped as formal whitespace in the scanner (matching Haskell `Scan.hs`).
    let opt_linebreak = g.new_nonterminal("OptLinebreak");
    g.add_production(opt_linebreak, vec![], |_| ParseVal::Unit);
    let opt_dot = g.new_nonterminal("OptDot");
    g.add_production(opt_dot, vec![], |_| ParseVal::Unit);
    g.add_production(opt_dot, vec![sym(".")], |_| ParseVal::Unit);

    let calc_link = g.new_nonterminal("CalcLink");
    let calc_links = g.new_nonterminal("CalcLinks");
    g.add_production(
        calc_link,
        vec![
            sym("&="),
            Symbol::NonTerminal(nts.expr),
            Symbol::NonTerminal(calc_expl),
            Symbol::NonTerminal(opt_linebreak),
        ],
        |cs| {
            let loc = cs[0].as_token().location.clone();
            let relation = Relation::Symbol(
                loc,
                RelationSymbol {
                    token: Token::Symbol("=".into()),
                    parameter_arity: 0,
                    marker: Marker::from("eq"),
                },
                Vec::new(),
            );
            ParseVal::CalcLink(CalcRelationLink {
                sign: Sign::Positive,
                relation,
                rhs: cs[1].as_value().as_expr(),
                justification: cs[2].as_value().as_just(),
            })
        },
    );
    g.add_production(
        calc_link,
        vec![
            sym("&"),
            Symbol::NonTerminal(nts.signed_rel),
            Symbol::NonTerminal(nts.expr),
            Symbol::NonTerminal(calc_expl),
            Symbol::NonTerminal(opt_linebreak),
        ],
        |cs| {
            let (sign, relation) = cs[1].as_value().as_rel();
            ParseVal::CalcLink(CalcRelationLink {
                sign,
                relation,
                rhs: cs[2].as_value().as_expr(),
                justification: cs[3].as_value().as_just(),
            })
        },
    );
    g.add_production(calc_links, vec![Symbol::NonTerminal(calc_link)], |cs| {
        ParseVal::CalcLinks(vec![cs[0].as_value().as_calc_link()])
    });
    g.add_production(
        calc_links,
        vec![
            Symbol::NonTerminal(calc_links),
            Symbol::NonTerminal(calc_link),
        ],
        |cs| {
            let mut v = cs[0].as_value().as_calc_links();
            v.push(cs[1].as_value().as_calc_link());
            ParseVal::CalcLinks(v)
        },
    );

    let calc_bicon = g.new_nonterminal("CalcBicon");
    let calc_bicons = g.new_nonterminal("CalcBicons");
    g.add_production(
        calc_bicon,
        vec![
            sym("&"),
            cmd("iff"),
            Symbol::NonTerminal(nts.formula),
            Symbol::NonTerminal(calc_expl),
            Symbol::NonTerminal(opt_linebreak),
        ],
        |cs| ParseVal::CalcBicon((cs[2].as_value().as_formula(), cs[3].as_value().as_just())),
    );
    g.add_production(calc_bicons, vec![Symbol::NonTerminal(calc_bicon)], |cs| {
        ParseVal::CalcBicons(vec![cs[0].as_value().as_calc_bicon()])
    });
    g.add_production(
        calc_bicons,
        vec![
            Symbol::NonTerminal(calc_bicons),
            Symbol::NonTerminal(calc_bicon),
        ],
        |cs| {
            let mut v = cs[0].as_value().as_calc_bicons();
            v.push(cs[1].as_value().as_calc_bicon());
            ParseVal::CalcBicons(v)
        },
    );

    let calc_body = g.new_nonterminal("CalcBody");
    // Match Haskell `Concrete.hs:1394-1399`: no trailing `.` on `RelationCalculation`
    // (only biconditionals permit optional `.`, `R13-G6-B15`).
    g.add_production(
        calc_body,
        vec![
            Symbol::NonTerminal(nts.expr),
            Symbol::NonTerminal(opt_linebreak),
            Symbol::NonTerminal(calc_links),
        ],
        |cs| {
            ParseVal::Calc(Calc::RelationCalculation(
                cs[0].as_value().as_expr(),
                cs[2].as_value().as_calc_links(),
            ))
        },
    );
    g.add_production(
        calc_body,
        vec![
            Symbol::NonTerminal(nts.formula),
            Symbol::NonTerminal(opt_linebreak),
            Symbol::NonTerminal(calc_bicons),
            Symbol::NonTerminal(opt_dot),
        ],
        |cs| {
            ParseVal::Calc(Calc::Biconditionals(
                cs[0].as_value().as_formula(),
                cs[2].as_value().as_calc_bicons(),
            ))
        },
    );

    g.add_production(
        nts.proof,
        vec![
            begin_env("align*"),
            Symbol::NonTerminal(calc_body),
            end_env("align*"),
            Symbol::NonTerminal(nts.proof),
        ],
        |cs| {
            ParseVal::Proof(Proof::Calc(
                cs[0].as_token().location.clone(),
                None,
                cs[1].as_value().as_calc(),
                Box::new(cs[3].as_value().as_proof()),
            ))
        },
    );
    // Quantified calc (`Concrete.hs:1402-1416`):
    // `(for all | all | for every | every) $vars [bound]$ [such that stmt [,]] [we have [that]] \begin{align*} ... \end{align*} proof`
    let calc_opt_such_stmt = g.new_nonterminal("CalcOptSuchStmt");
    g.add_production(calc_opt_such_stmt, vec![], |_| ParseVal::OptStmt(None));
    g.add_production(
        calc_opt_such_stmt,
        vec![
            Symbol::NonTerminal(nts.such_that_kw),
            Symbol::NonTerminal(nts.stmt),
        ],
        |cs| ParseVal::OptStmt(Some(cs[1].as_value().as_stmt())),
    );
    g.add_production(
        calc_opt_such_stmt,
        vec![
            Symbol::NonTerminal(nts.such_that_kw),
            Symbol::NonTerminal(nts.stmt),
            sym(","),
        ],
        |cs| ParseVal::OptStmt(Some(cs[1].as_value().as_stmt())),
    );
    g.add_production(
        nts.proof,
        vec![
            Symbol::NonTerminal(nts.for_all_kw),
            begin_env("math"),
            Symbol::NonTerminal(nts.var_list),
            Symbol::NonTerminal(nts.bound),
            end_env("math"),
            Symbol::NonTerminal(calc_opt_such_stmt),
            Symbol::NonTerminal(nts.opt_we_have),
            begin_env("align*"),
            Symbol::NonTerminal(calc_body),
            end_env("align*"),
            Symbol::NonTerminal(nts.proof),
        ],
        |cs| {
            let loc = cs[0].as_value().as_loc();
            let quant = CalcQuantifier {
                vars: cs[2].as_value().as_vars(),
                bound: cs[3].as_value().as_bound(),
                such_that: cs[5].as_value().as_opt_stmt().map(Box::new),
            };
            ParseVal::Proof(Proof::Calc(
                loc,
                Some(quant),
                cs[8].as_value().as_calc(),
                Box::new(cs[10].as_value().as_proof()),
            ))
        },
    );

    // 7. Subclaim: `_show stmt "." \begin{subproof} [label] proof \end{subproof} proof`
    g.add_production(
        nts.proof,
        vec![
            Symbol::NonTerminal(show_kw),
            Symbol::NonTerminal(nts.stmt),
            sym("."),
            begin_env("subproof"),
            Symbol::NonTerminal(nts.opt_label),
            Symbol::NonTerminal(nts.proof),
            end_env("subproof"),
            Symbol::NonTerminal(nts.proof),
        ],
        |cs| {
            ParseVal::Proof(Proof::Subclaim(
                cs[2].as_token().location.clone(),
                cs[1].as_value().as_stmt(),
                Box::new(cs[5].as_value().as_proof()),
                Box::new(cs[7].as_value().as_proof()),
            ))
        },
    );

    // 8. Assume: `(suppose|assume) [that] stmt . proof`
    g.add_production(
        nts.proof,
        vec![
            Symbol::NonTerminal(suppose_kw),
            Symbol::NonTerminal(nts.stmt),
            sym("."),
            Symbol::NonTerminal(nts.proof),
        ],
        |cs| {
            let loc = cs[0].as_value().as_loc();
            let stmts = split_outer_textual_conjunction(cs[1].as_value().as_stmt());
            let cont = cs[3].as_value().as_proof();
            let folded = stmts
                .into_iter()
                .rev()
                .fold(cont, |acc, s| Proof::Assume(loc.clone(), s, Box::new(acc)));
            ParseVal::Proof(folded)
        },
    );

    // 9. Fix: `fix andList1 (typed | bounded) [such that stmt] . proof`
    let fix_binder = g.new_nonterminal("FixBinder");
    let fix_binders = g.new_nonterminal("FixBinders");
    let fix_binders_tail = g.new_nonterminal("FixBindersTail");
    g.add_production(
        fix_binder,
        vec![
            begin_env("math"),
            Symbol::NonTerminal(nts.var_list),
            sym(":"),
            Symbol::NonTerminal(nts.concrete_type),
            end_env("math"),
        ],
        |cs| {
            ParseVal::FixBinder(FixBinder::Typed(
                cs[1].as_value().as_vars(),
                cs[3].as_value().as_type(),
            ))
        },
    );
    g.add_production(
        fix_binder,
        vec![
            begin_env("math"),
            Symbol::NonTerminal(nts.var_list),
            Symbol::NonTerminal(nts.bound),
            end_env("math"),
        ],
        |cs| {
            ParseVal::FixBinder(FixBinder::Symbolic(
                cs[1].as_value().as_vars(),
                cs[2].as_value().as_bound(),
            ))
        },
    );
    g.add_production(fix_binders, vec![Symbol::NonTerminal(fix_binder)], |cs| {
        ParseVal::FixBinders(vec![cs[0].as_value().as_fix_binder()])
    });
    g.add_production(
        fix_binders,
        vec![
            Symbol::NonTerminal(fix_binder),
            word("and"),
            Symbol::NonTerminal(fix_binder),
        ],
        |cs| {
            ParseVal::FixBinders(vec![
                cs[0].as_value().as_fix_binder(),
                cs[2].as_value().as_fix_binder(),
            ])
        },
    );
    g.add_production(
        fix_binders_tail,
        vec![sym(","), Symbol::NonTerminal(fix_binder)],
        |cs| ParseVal::FixBinders(vec![cs[1].as_value().as_fix_binder()]),
    );
    g.add_production(
        fix_binders_tail,
        vec![sym(","), word("and"), Symbol::NonTerminal(fix_binder)],
        |cs| ParseVal::FixBinders(vec![cs[2].as_value().as_fix_binder()]),
    );
    g.add_production(
        fix_binders_tail,
        vec![
            sym(","),
            Symbol::NonTerminal(fix_binder),
            Symbol::NonTerminal(fix_binders_tail),
        ],
        |cs| {
            let mut v = vec![cs[1].as_value().as_fix_binder()];
            v.extend(cs[2].as_value().as_fix_binders());
            ParseVal::FixBinders(v)
        },
    );
    g.add_production(
        fix_binders_tail,
        vec![
            sym(","),
            word("and"),
            Symbol::NonTerminal(fix_binder),
            Symbol::NonTerminal(fix_binders_tail),
        ],
        |cs| {
            let mut v = vec![cs[2].as_value().as_fix_binder()];
            v.extend(cs[3].as_value().as_fix_binders());
            ParseVal::FixBinders(v)
        },
    );
    g.add_production(
        fix_binders,
        vec![
            Symbol::NonTerminal(fix_binder),
            Symbol::NonTerminal(fix_binders_tail),
        ],
        |cs| {
            let mut v = vec![cs[0].as_value().as_fix_binder()];
            v.extend(cs[1].as_value().as_fix_binders());
            ParseVal::FixBinders(v)
        },
    );

    g.add_production(
        nts.proof,
        vec![
            word("fix"),
            Symbol::NonTerminal(fix_binders),
            sym("."),
            Symbol::NonTerminal(nts.proof),
        ],
        |cs| {
            ParseVal::Proof(Proof::Fix(
                cs[0].as_token().location.clone(),
                cs[1].as_value().as_fix_binders(),
                None,
                Box::new(cs[3].as_value().as_proof()),
            ))
        },
    );
    g.add_production(
        nts.proof,
        vec![
            word("fix"),
            Symbol::NonTerminal(fix_binders),
            Symbol::NonTerminal(nts.such_that_kw),
            Symbol::NonTerminal(nts.stmt),
            sym("."),
            Symbol::NonTerminal(nts.proof),
        ],
        |cs| {
            ParseVal::Proof(Proof::Fix(
                cs[0].as_token().location.clone(),
                cs[1].as_value().as_fix_binders(),
                Some(cs[3].as_value().as_stmt()),
                Box::new(cs[5].as_value().as_proof()),
            ))
        },
    );

    // 10. Take (3 forms)
    g.add_production(
        nts.proof,
        vec![
            Symbol::NonTerminal(take_kw),
            begin_env("math"),
            Symbol::NonTerminal(nts.var_list),
            sym(":"),
            Symbol::NonTerminal(nts.concrete_type),
            end_env("math"),
            Symbol::NonTerminal(nts.such_that_kw),
            Symbol::NonTerminal(nts.stmt),
            Symbol::NonTerminal(nts.just),
            sym("."),
            Symbol::NonTerminal(nts.proof),
        ],
        |cs| {
            ParseVal::Proof(Proof::TakeTyped(
                cs[0].as_value().as_loc(),
                cs[2].as_value().as_vars(),
                cs[4].as_value().as_type(),
                cs[7].as_value().as_stmt(),
                cs[8].as_value().as_just(),
                Box::new(cs[10].as_value().as_proof()),
            ))
        },
    );
    g.add_production(
        nts.proof,
        vec![
            Symbol::NonTerminal(take_kw),
            begin_env("math"),
            Symbol::NonTerminal(nts.var_list),
            Symbol::NonTerminal(nts.bound),
            end_env("math"),
            Symbol::NonTerminal(nts.such_that_kw),
            Symbol::NonTerminal(nts.stmt),
            Symbol::NonTerminal(nts.just),
            sym("."),
            Symbol::NonTerminal(nts.proof),
        ],
        |cs| {
            ParseVal::Proof(Proof::TakeVar(
                cs[0].as_value().as_loc(),
                cs[2].as_value().as_vars(),
                cs[3].as_value().as_bound(),
                cs[6].as_value().as_stmt(),
                cs[7].as_value().as_just(),
                Box::new(cs[9].as_value().as_proof()),
            ))
        },
    );
    g.add_production(
        nts.proof,
        vec![
            Symbol::NonTerminal(take_kw),
            Symbol::NonTerminal(nts.an_kw),
            Symbol::NonTerminal(nts.noun_phrase_prime),
            Symbol::NonTerminal(nts.just),
            sym("."),
            Symbol::NonTerminal(nts.proof),
        ],
        |cs| {
            ParseVal::Proof(Proof::TakeNoun(
                cs[0].as_value().as_loc(),
                cs[2].as_value().as_noun_phrase(),
                cs[3].as_value().as_just(),
                Box::new(cs[5].as_value().as_proof()),
            ))
        },
    );
    g.add_production(
        nts.proof,
        vec![
            Symbol::NonTerminal(take_kw),
            Symbol::NonTerminal(nts.an_kw),
            Symbol::NonTerminal(nts.noun_phrase_pl),
            Symbol::NonTerminal(nts.just),
            sym("."),
            Symbol::NonTerminal(nts.proof),
        ],
        |cs| {
            ParseVal::Proof(Proof::TakeNoun(
                cs[0].as_value().as_loc(),
                cs[2].as_value().as_noun_phrase(),
                cs[3].as_value().as_just(),
                Box::new(cs[5].as_value().as_proof()),
            ))
        },
    );

    // 11. Since
    g.add_production(
        nts.proof,
        vec![
            Symbol::NonTerminal(since_kw),
            Symbol::NonTerminal(nts.stmt),
            Symbol::NonTerminal(nts.just),
            sym(","),
            Symbol::NonTerminal(have_kw),
            Symbol::NonTerminal(nts.stmt),
            Symbol::NonTerminal(nts.just),
            sym("."),
            Symbol::NonTerminal(nts.proof),
        ],
        |cs| {
            ParseVal::Proof(Proof::Since(
                cs[0].as_value().as_loc(),
                cs[1].as_value().as_stmt(),
                cs[2].as_value().as_just(),
                cs[4].as_value().as_loc(),
                cs[5].as_value().as_stmt(),
                cs[6].as_value().as_just(),
                Box::new(cs[8].as_value().as_proof()),
            ))
        },
    );

    // 12. Have (with optional have_intro)
    g.add_production(
        nts.proof,
        vec![
            Symbol::NonTerminal(nts.stmt),
            Symbol::NonTerminal(nts.just),
            sym("."),
            Symbol::NonTerminal(nts.proof),
        ],
        |cs| {
            ParseVal::Proof(Proof::Have(
                cs[2].as_token().location.clone(),
                cs[0].as_value().as_stmt(),
                cs[1].as_value().as_just(),
                Box::new(cs[3].as_value().as_proof()),
            ))
        },
    );
    g.add_production(
        nts.proof,
        vec![
            Symbol::NonTerminal(have_intro),
            Symbol::NonTerminal(nts.stmt),
            Symbol::NonTerminal(nts.just),
            sym("."),
            Symbol::NonTerminal(nts.proof),
        ],
        |cs| {
            ParseVal::Proof(Proof::Have(
                cs[0].as_value().as_loc(),
                cs[1].as_value().as_stmt(),
                cs[2].as_value().as_just(),
                Box::new(cs[4].as_value().as_proof()),
            ))
        },
    );

    // 13. Suffices: `it suffices to show that stmt just . proof`
    g.add_production(
        nts.proof,
        vec![
            word("it"),
            word("suffices"),
            word("to"),
            word("show"),
            word("that"),
            Symbol::NonTerminal(nts.stmt),
            Symbol::NonTerminal(nts.just),
            sym("."),
            Symbol::NonTerminal(nts.proof),
        ],
        |cs| {
            ParseVal::Proof(Proof::Suffices(
                cs[0].as_token().location.clone(),
                cs[5].as_value().as_stmt(),
                cs[6].as_value().as_just(),
                Box::new(cs[8].as_value().as_proof()),
            ))
        },
    );

    // 14. DefineGroup: `let andList1 (x : T = e | x = e) . proof`
    let def_item = g.new_nonterminal("ProofDefItem");
    let def_items = g.new_nonterminal("ProofDefItems");
    let def_items_tail = g.new_nonterminal("ProofDefItemsTail");
    g.add_production(
        def_item,
        vec![
            begin_env("math"),
            Symbol::NonTerminal(nts.var_sym),
            sym(":"),
            Symbol::NonTerminal(nts.concrete_type),
            sym("="),
            Symbol::NonTerminal(nts.typed_expr),
            end_env("math"),
        ],
        |cs| {
            ParseVal::DefineItem(DefineItem::Typed(
                cs[0].as_token().location.clone(),
                cs[1].as_value().as_var(),
                cs[3].as_value().as_type(),
                cs[5].as_value().as_typed_expr(),
            ))
        },
    );
    g.add_production(
        def_item,
        vec![
            begin_env("math"),
            Symbol::NonTerminal(nts.var_sym),
            sym("="),
            Symbol::NonTerminal(nts.expr),
            end_env("math"),
        ],
        |cs| {
            ParseVal::DefineItem(DefineItem::Untyped(
                cs[0].as_token().location.clone(),
                cs[1].as_value().as_var(),
                cs[3].as_value().as_expr(),
            ))
        },
    );
    g.add_production(
        def_items,
        vec![Symbol::NonTerminal(def_item)],
        |cs| match cs[0].as_value() {
            ParseVal::DefineItem(d) => ParseVal::DefineItems(vec![d.clone()]),
            _ => unreachable!(),
        },
    );
    g.add_production(
        def_items,
        vec![
            Symbol::NonTerminal(def_item),
            word("and"),
            Symbol::NonTerminal(def_item),
        ],
        |cs| match (cs[0].as_value(), cs[2].as_value()) {
            (ParseVal::DefineItem(a), ParseVal::DefineItem(b)) => {
                ParseVal::DefineItems(vec![a.clone(), b.clone()])
            }
            _ => unreachable!(),
        },
    );
    g.add_production(
        def_items_tail,
        vec![sym(","), Symbol::NonTerminal(def_item)],
        |cs| match cs[1].as_value() {
            ParseVal::DefineItem(d) => ParseVal::DefineItems(vec![d.clone()]),
            _ => unreachable!(),
        },
    );
    g.add_production(
        def_items_tail,
        vec![sym(","), word("and"), Symbol::NonTerminal(def_item)],
        |cs| match cs[2].as_value() {
            ParseVal::DefineItem(d) => ParseVal::DefineItems(vec![d.clone()]),
            _ => unreachable!(),
        },
    );
    g.add_production(
        def_items_tail,
        vec![
            sym(","),
            Symbol::NonTerminal(def_item),
            Symbol::NonTerminal(def_items_tail),
        ],
        |cs| {
            let mut v = match cs[1].as_value() {
                ParseVal::DefineItem(d) => vec![d.clone()],
                _ => unreachable!(),
            };
            v.extend(cs[2].as_value().as_define_items());
            ParseVal::DefineItems(v)
        },
    );
    g.add_production(
        def_items_tail,
        vec![
            sym(","),
            word("and"),
            Symbol::NonTerminal(def_item),
            Symbol::NonTerminal(def_items_tail),
        ],
        |cs| {
            let mut v = match cs[2].as_value() {
                ParseVal::DefineItem(d) => vec![d.clone()],
                _ => unreachable!(),
            };
            v.extend(cs[3].as_value().as_define_items());
            ParseVal::DefineItems(v)
        },
    );
    g.add_production(
        def_items,
        vec![
            Symbol::NonTerminal(def_item),
            Symbol::NonTerminal(def_items_tail),
        ],
        |cs| {
            let mut v = match cs[0].as_value() {
                ParseVal::DefineItem(d) => vec![d.clone()],
                _ => unreachable!(),
            };
            v.extend(cs[1].as_value().as_define_items());
            ParseVal::DefineItems(v)
        },
    );
    g.add_production(
        nts.proof,
        vec![
            word("let"),
            Symbol::NonTerminal(def_items),
            sym("."),
            Symbol::NonTerminal(nts.proof),
        ],
        |cs| {
            ParseVal::Proof(fold_define_items(
                cs[1].as_value().as_define_items(),
                cs[3].as_value().as_proof(),
            ))
        },
    );

    // 15. DefineFunction: `let $f(x) = e$ for $x \in A$ . proof`
    g.add_production(
        nts.proof,
        vec![
            word("let"),
            begin_env("math"),
            Symbol::NonTerminal(nts.var_sym),
            tok_eq(Token::ParenL),
            Symbol::NonTerminal(nts.var_sym),
            tok_eq(Token::ParenR),
            sym("="),
            Symbol::NonTerminal(nts.expr),
            end_env("math"),
            word("for"),
            begin_env("math"),
            Symbol::NonTerminal(nts.var_sym),
            cmd("in"),
            Symbol::NonTerminal(nts.expr),
            end_env("math"),
            sym("."),
            Symbol::NonTerminal(nts.proof),
        ],
        |cs| {
            ParseVal::Proof(Proof::DefineFunction(
                cs[0].as_token().location.clone(),
                cs[2].as_value().as_var(),
                cs[4].as_value().as_var(),
                cs[7].as_value().as_expr(),
                cs[11].as_value().as_var(),
                cs[13].as_value().as_expr(),
                Box::new(cs[16].as_value().as_proof()),
            ))
        },
    );

    // Suppress unused imports warning if Relation/RelationSymbol/Sign not referenced directly
    let _ = (
        std::marker::PhantomData::<Relation>,
        std::marker::PhantomData::<RelationSymbol>,
        std::marker::PhantomData::<Sign>,
    );
}
