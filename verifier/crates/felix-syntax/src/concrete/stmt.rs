//! Lexicon-driven phrases, verb/noun phrases, terms, plain/scoped statements,
//! and assumptions (`Felix.Syntax.Concrete` Sections 1.8–1.11).

use crate::abstract_ast::{
    Adj, AdjL, AdjR, AdjectiveLexicalIdentity, Asm, Bound, Connective, Formula, Fun,
    LexicalItemSgPl, Noun, NounPhrase, PropositionalConstant, QuantPhrase, Quantifier, Sign, Stmt,
    StructApplication, StructNounPhrase, Term, Verb, VerbPhrase,
};
use crate::concrete::{
    begin_env, cmd, end_env, first_loc, split_outer_textual_conjunction, sym, tok_eq, word,
    GBuilder, ParseVal, SharedNts,
};
use crate::earley::{ChildValue, NonTerminal, Symbol};
use crate::lexicon::{split_on_variable_slot, Lexicon};
use crate::location::{Located, Location};
use crate::token::Token;

fn adj_pattern(item: &crate::abstract_ast::AdjectiveLexicalItem) -> &crate::abstract_ast::Pattern {
    match &item.identity {
        AdjectiveLexicalIdentity::User(p) => p,
        AdjectiveLexicalIdentity::Intrinsic { pattern, .. } => pattern,
    }
}

/// Add a noun production with `split_on_variable_slot` variable placement.
fn add_noun_variant(
    g: &mut GBuilder,
    nt: NonTerminal,
    item: &LexicalItemSgPl,
    plural: bool,
    arg_nt: NonTerminal,
    name_slot: Option<NonTerminal>,
) {
    let pat = if plural {
        &item.pattern.pl.0
    } else {
        &item.pattern.sg.0
    };
    let (prefix, suffix) = split_on_variable_slot(pat);
    let mut rhs = Vec::new();
    let mut hole_indices = Vec::new();
    for part in prefix {
        match part {
            Some(tok) => rhs.push(tok_eq(tok.clone())),
            None => {
                hole_indices.push(rhs.len());
                rhs.push(Symbol::NonTerminal(arg_nt));
            }
        }
    }
    let name_idx = name_slot.map(|n_nt| {
        let idx = rhs.len();
        rhs.push(Symbol::NonTerminal(n_nt));
        idx
    });
    for part in suffix {
        match part {
            Some(tok) => rhs.push(tok_eq(tok.clone())),
            None => {
                hole_indices.push(rhs.len());
                rhs.push(Symbol::NonTerminal(arg_nt));
            }
        }
    }
    let item_c = item.clone();
    g.add_production(nt, rhs, move |cs| {
        let loc = first_loc(cs);
        let args: Vec<Term> = hole_indices
            .iter()
            .map(|&idx| cs[idx].as_value().as_term())
            .collect();
        let (names, bound) = match name_idx {
            Some(idx) => match cs[idx].as_value() {
                ParseVal::NounWithNames(_, vs, b) => (vs.clone(), b.clone()),
                ParseVal::Vars(vs) => (vs.clone(), Bound::Unbounded),
                _ => (Vec::new(), Bound::Unbounded),
            },
            None => (Vec::new(), Bound::Unbounded),
        };
        ParseVal::NounWithNames(
            Noun {
                location: loc,
                item: item_c.clone(),
                args,
            },
            names,
            bound,
        )
    });
}

fn build_and_list2_terms(g: &mut GBuilder, term_nt: NonTerminal) -> NonTerminal {
    let and_list2 = g.new_nonterminal("AndList2Term");
    let comma_tail = g.new_nonterminal("CommaAndTermTail");

    // `t1 and t2`
    g.add_production(
        and_list2,
        vec![
            Symbol::NonTerminal(term_nt),
            word("and"),
            Symbol::NonTerminal(term_nt),
        ],
        |cs| ParseVal::Terms(vec![cs[0].as_value().as_term(), cs[2].as_value().as_term()]),
    );
    // `t1 , [and] t2 ...`
    g.add_production(
        comma_tail,
        vec![sym(","), Symbol::NonTerminal(term_nt)],
        |cs| ParseVal::Terms(vec![cs[1].as_value().as_term()]),
    );
    g.add_production(
        comma_tail,
        vec![sym(","), word("and"), Symbol::NonTerminal(term_nt)],
        |cs| ParseVal::Terms(vec![cs[2].as_value().as_term()]),
    );
    g.add_production(
        comma_tail,
        vec![
            sym(","),
            Symbol::NonTerminal(term_nt),
            Symbol::NonTerminal(comma_tail),
        ],
        |cs| {
            let mut ts = vec![cs[1].as_value().as_term()];
            ts.extend(cs[2].as_value().as_terms());
            ParseVal::Terms(ts)
        },
    );
    g.add_production(
        comma_tail,
        vec![
            sym(","),
            word("and"),
            Symbol::NonTerminal(term_nt),
            Symbol::NonTerminal(comma_tail),
        ],
        |cs| {
            let mut ts = vec![cs[2].as_value().as_term()];
            ts.extend(cs[3].as_value().as_terms());
            ParseVal::Terms(ts)
        },
    );
    g.add_production(
        and_list2,
        vec![
            Symbol::NonTerminal(term_nt),
            Symbol::NonTerminal(comma_tail),
        ],
        |cs| {
            let mut ts = vec![cs[0].as_value().as_term()];
            ts.extend(cs[1].as_value().as_terms());
            ParseVal::Terms(ts)
        },
    );
    and_list2
}

/// Both prose and lists join two statements at the separator's source position.
fn conjoin(cs: &[ChildValue<Located<Token>, ParseVal>]) -> ParseVal {
    ParseVal::Stmt(Stmt::Connected {
        connective: Connective::Conjunction,
        location: Some(cs[1].as_token().location.clone()),
        left: Box::new(cs[0].as_value().as_stmt()),
        right: Box::new(cs[2].as_value().as_stmt()),
    })
}

pub(crate) fn build(g: &mut GBuilder, lexicon: &Lexicon, nts: SharedNts) {
    // --- 1.9 Lexicon-driven phrases ---
    let adj_l = g.new_nonterminal("AdjL");
    let adj_ls = g.new_nonterminal("AdjLs");
    let adj_r = g.new_nonterminal("AdjR");
    let adj = g.new_nonterminal("Adj");
    let verb_sg = g.new_nonterminal("VerbSg");
    let verb_pl = g.new_nonterminal("VerbPl");
    let fun = g.new_nonterminal("Fun");

    // AdjL
    for item in &lexicon.adj_ls {
        let pat = adj_pattern(item);
        let mut rhs = Vec::new();
        let mut holes = Vec::new();
        for part in &pat.0 {
            match part {
                Some(tok) => rhs.push(tok_eq(tok.clone())),
                None => {
                    holes.push(rhs.len());
                    rhs.push(Symbol::NonTerminal(nts.term));
                }
            }
        }
        let item_c = item.clone();
        g.add_production(adj_l, rhs, move |cs| {
            let args = holes.iter().map(|&i| cs[i].as_value().as_term()).collect();
            ParseVal::AdjL(AdjL {
                location: first_loc(cs),
                item: item_c.clone(),
                args,
            })
        });
    }
    g.add_production(adj_ls, vec![], |_| ParseVal::AdjLs(Vec::new()));
    g.add_production(
        adj_ls,
        vec![Symbol::NonTerminal(adj_l), Symbol::NonTerminal(adj_ls)],
        |cs| {
            let mut v = vec![cs[0].as_value().as_adj_l()];
            v.extend(cs[1].as_value().as_adj_ls());
            ParseVal::AdjLs(v)
        },
    );

    // AdjR
    for item in &lexicon.adj_rs {
        let pat = adj_pattern(item);
        let mut rhs = Vec::new();
        let mut holes = Vec::new();
        for part in &pat.0 {
            match part {
                Some(tok) => rhs.push(tok_eq(tok.clone())),
                None => {
                    holes.push(rhs.len());
                    rhs.push(Symbol::NonTerminal(nts.term));
                }
            }
        }
        let item_c = item.clone();
        g.add_production(adj_r, rhs, move |cs| {
            let args = holes.iter().map(|&i| cs[i].as_value().as_term()).collect();
            ParseVal::AdjR(AdjR::Adj {
                location: first_loc(cs),
                item: item_c.clone(),
                args,
            })
        });
    }

    // Adj (union of adj_ls and adj_rs) + AdjVar
    for item in lexicon.adj_ls.iter().chain(lexicon.adj_rs.iter()) {
        let pat = adj_pattern(item);
        let mut rhs_term = Vec::new();
        let mut rhs_var = Vec::new();
        let mut holes = Vec::new();
        for part in &pat.0 {
            match part {
                Some(tok) => {
                    rhs_term.push(tok_eq(tok.clone()));
                    rhs_var.push(tok_eq(tok.clone()));
                }
                None => {
                    holes.push(rhs_term.len());
                    rhs_term.push(Symbol::NonTerminal(nts.term));
                    rhs_var.push(Symbol::NonTerminal(nts.math_var));
                }
            }
        }
        let item_c1 = item.clone();
        let holes_c1 = holes.clone();
        g.add_production(adj, rhs_term, move |cs| {
            let args = holes_c1
                .iter()
                .map(|&i| cs[i].as_value().as_term())
                .collect();
            ParseVal::Adj(Adj {
                location: first_loc(cs),
                item: item_c1.clone(),
                args,
            })
        });
        let item_c2 = item.clone();
        g.add_production(nts.adj_var, rhs_var, move |cs| {
            let args = holes.iter().map(|&i| cs[i].as_value().as_var()).collect();
            ParseVal::AdjVar(Adj {
                location: first_loc(cs),
                item: item_c2.clone(),
                args,
            })
        });
    }

    // Verbs (sg, pl, var)
    for item in &lexicon.verbs {
        // sg
        {
            let mut rhs_t = Vec::new();
            let mut rhs_v = Vec::new();
            let mut holes = Vec::new();
            for part in &item.sg.0 {
                match part {
                    Some(tok) => {
                        rhs_t.push(tok_eq(tok.clone()));
                        rhs_v.push(tok_eq(tok.clone()));
                    }
                    None => {
                        holes.push(rhs_t.len());
                        rhs_t.push(Symbol::NonTerminal(nts.term));
                        rhs_v.push(Symbol::NonTerminal(nts.math_var));
                    }
                }
            }
            let it1 = item.clone();
            let h1 = holes.clone();
            g.add_production(verb_sg, rhs_t, move |cs| {
                let args = h1.iter().map(|&i| cs[i].as_value().as_term()).collect();
                ParseVal::Verb(Verb {
                    location: first_loc(cs),
                    item: it1.clone(),
                    args,
                })
            });
            let it2 = item.clone();
            g.add_production(nts.verb_var, rhs_v, move |cs| {
                let args = holes.iter().map(|&i| cs[i].as_value().as_var()).collect();
                ParseVal::VerbVar(Verb {
                    location: first_loc(cs),
                    item: it2.clone(),
                    args,
                })
            });
        }
        // pl
        {
            let mut rhs = Vec::new();
            let mut holes = Vec::new();
            for part in &item.pl.0 {
                match part {
                    Some(tok) => rhs.push(tok_eq(tok.clone())),
                    None => {
                        holes.push(rhs.len());
                        rhs.push(Symbol::NonTerminal(nts.term));
                    }
                }
            }
            let it = item.clone();
            g.add_production(verb_pl, rhs, move |cs| {
                let args = holes.iter().map(|&i| cs[i].as_value().as_term()).collect();
                ParseVal::Verb(Verb {
                    location: first_loc(cs),
                    item: it.clone(),
                    args,
                })
            });
        }
    }

    // Functional nouns (`fun`, `fun_var`)
    for item in &lexicon.funs {
        let mut rhs_t = Vec::new();
        let mut rhs_v = Vec::new();
        let mut holes = Vec::new();
        for part in &item.pattern.sg.0 {
            match part {
                Some(tok) => {
                    rhs_t.push(tok_eq(tok.clone()));
                    rhs_v.push(tok_eq(tok.clone()));
                }
                None => {
                    holes.push(rhs_t.len());
                    rhs_t.push(Symbol::NonTerminal(nts.term));
                    rhs_v.push(Symbol::NonTerminal(nts.math_var));
                }
            }
        }
        let it1 = item.clone();
        let h1 = holes.clone();
        g.add_production(fun, rhs_t, move |cs| {
            let args = h1.iter().map(|&i| cs[i].as_value().as_term()).collect();
            ParseVal::Fun(Fun {
                location: first_loc(cs),
                phrase: it1.clone(),
                args,
            })
        });
        let it2 = item.clone();
        g.add_production(nts.fun_var, rhs_v, move |cs| {
            let args = holes.iter().map(|&i| cs[i].as_value().as_var()).collect();
            ParseVal::FunVar(Fun {
                location: first_loc(cs),
                phrase: it2.clone(),
                args,
            })
        });
    }

    // Verb phrases (sg & pl)
    let vp_sg = g.new_nonterminal("VerbPhraseSg");
    let vp_pl = g.new_nonterminal("VerbPhrasePl");
    g.add_production(vp_sg, vec![Symbol::NonTerminal(verb_sg)], |cs| {
        ParseVal::VerbPhrase(VerbPhrase::Verb(cs[0].as_value().as_verb()))
    });
    g.add_production(
        vp_sg,
        vec![word("does"), word("not"), Symbol::NonTerminal(verb_pl)],
        |cs| ParseVal::VerbPhrase(VerbPhrase::VerbNot(cs[2].as_value().as_verb())),
    );
    g.add_production(vp_sg, vec![word("is"), Symbol::NonTerminal(adj)], |cs| {
        ParseVal::VerbPhrase(VerbPhrase::Adj(vec![cs[1].as_value().as_adj()]))
    });
    g.add_production(
        vp_sg,
        vec![
            word("is"),
            Symbol::NonTerminal(adj),
            word("and"),
            Symbol::NonTerminal(adj),
        ],
        |cs| {
            ParseVal::VerbPhrase(VerbPhrase::Adj(vec![
                cs[1].as_value().as_adj(),
                cs[3].as_value().as_adj(),
            ]))
        },
    );
    g.add_production(
        vp_sg,
        vec![word("is"), word("not"), Symbol::NonTerminal(adj)],
        |cs| ParseVal::VerbPhrase(VerbPhrase::AdjNot(vec![cs[2].as_value().as_adj()])),
    );

    g.add_production(vp_pl, vec![Symbol::NonTerminal(verb_pl)], |cs| {
        ParseVal::VerbPhrase(VerbPhrase::Verb(cs[0].as_value().as_verb()))
    });
    g.add_production(
        vp_pl,
        vec![word("do"), word("not"), Symbol::NonTerminal(verb_pl)],
        |cs| ParseVal::VerbPhrase(VerbPhrase::VerbNot(cs[2].as_value().as_verb())),
    );
    g.add_production(vp_pl, vec![word("are"), Symbol::NonTerminal(adj)], |cs| {
        ParseVal::VerbPhrase(VerbPhrase::Adj(vec![cs[1].as_value().as_adj()]))
    });
    g.add_production(
        vp_pl,
        vec![
            word("are"),
            Symbol::NonTerminal(adj),
            word("and"),
            Symbol::NonTerminal(adj),
        ],
        |cs| {
            ParseVal::VerbPhrase(VerbPhrase::Adj(vec![
                cs[1].as_value().as_adj(),
                cs[3].as_value().as_adj(),
            ]))
        },
    );
    g.add_production(
        vp_pl,
        vec![word("are"), word("not"), Symbol::NonTerminal(adj)],
        |cs| ParseVal::VerbPhrase(VerbPhrase::AdjNot(vec![cs[2].as_value().as_adj()])),
    );

    // Right attributes: `attrRs attrRThats(Sg|Pl)` (0, 1, or 2 each)
    let attr_rs = g.new_nonterminal("AttrRs");
    g.add_production(attr_rs, vec![], |_| ParseVal::AdjRs(Vec::new()));
    g.add_production(attr_rs, vec![Symbol::NonTerminal(adj_r)], |cs| {
        ParseVal::AdjRs(vec![cs[0].as_value().as_adj_r()])
    });
    g.add_production(
        attr_rs,
        vec![
            Symbol::NonTerminal(adj_r),
            word("and"),
            Symbol::NonTerminal(adj_r),
        ],
        |cs| {
            ParseVal::AdjRs(vec![
                cs[0].as_value().as_adj_r(),
                cs[2].as_value().as_adj_r(),
            ])
        },
    );

    let attr_right_sg = g.new_nonterminal("AttrRightSg");
    let attr_right_pl = g.new_nonterminal("AttrRightPl");
    for (attr_right, vp) in [(attr_right_sg, vp_sg), (attr_right_pl, vp_pl)] {
        let that_nt = g.new_nonterminal("AttrThat");
        g.add_production(that_nt, vec![word("that"), Symbol::NonTerminal(vp)], |cs| {
            ParseVal::AdjR(AdjR::AttrThat(Box::new(cs[1].as_value().as_verb_phrase())))
        });
        let thats_nt = g.new_nonterminal("AttrThats");
        g.add_production(thats_nt, vec![], |_| ParseVal::AdjRs(Vec::new()));
        g.add_production(thats_nt, vec![Symbol::NonTerminal(that_nt)], |cs| {
            ParseVal::AdjRs(vec![cs[0].as_value().as_adj_r()])
        });
        g.add_production(
            thats_nt,
            vec![
                Symbol::NonTerminal(that_nt),
                word("and"),
                Symbol::NonTerminal(that_nt),
            ],
            |cs| {
                ParseVal::AdjRs(vec![
                    cs[0].as_value().as_adj_r(),
                    cs[2].as_value().as_adj_r(),
                ])
            },
        );
        g.add_production(
            attr_right,
            vec![Symbol::NonTerminal(attr_rs), Symbol::NonTerminal(thats_nt)],
            |cs| {
                let mut v = cs[0].as_value().as_adj_rs();
                v.extend(cs[1].as_value().as_adj_rs());
                ParseVal::AdjRs(v)
            },
        );
    }

    // Optional `such that stmt [,]`
    let such_stmt = g.new_nonterminal("SuchStmt");
    let opt_such_stmt = g.new_nonterminal("OptSuchStmt");
    g.add_production(
        such_stmt,
        vec![
            Symbol::NonTerminal(nts.such_that_kw),
            Symbol::NonTerminal(nts.stmt),
        ],
        |cs| cs[1].as_value().clone(),
    );
    g.add_production(
        such_stmt,
        vec![
            Symbol::NonTerminal(nts.such_that_kw),
            Symbol::NonTerminal(nts.stmt),
            sym(","),
        ],
        |cs| cs[1].as_value().clone(),
    );
    g.add_production(opt_such_stmt, vec![], |_| ParseVal::OptStmt(None));
    g.add_production(opt_such_stmt, vec![Symbol::NonTerminal(such_stmt)], |cs| {
        ParseVal::OptStmt(Some(cs[0].as_value().as_stmt()))
    });

    // Noun name slots
    let opt_name = g.new_nonterminal("NounOptName");
    g.add_production(opt_name, vec![], |_| ParseVal::Vars(Vec::new()));
    g.add_production(opt_name, vec![Symbol::NonTerminal(nts.math_var)], |cs| {
        ParseVal::Vars(vec![cs[0].as_value().as_var()])
    });

    let opt_name_bounded = g.new_nonterminal("NounOptNameBounded");
    let opt_names_bounded = g.new_nonterminal("NounOptNamesBounded");
    if let Some(dummy_noun) = lexicon.nouns.first() {
        let dummy_single_empty = dummy_noun.clone();
        let dummy_single_bounded = dummy_noun.clone();
        g.add_production(opt_name_bounded, vec![], move |_| {
            ParseVal::NounWithNames(
                Noun {
                    location: Location::anonymous(0, 0),
                    item: dummy_single_empty.clone(),
                    args: Vec::new(),
                },
                Vec::new(),
                Bound::Unbounded,
            )
        });
        g.add_production(
            opt_name_bounded,
            vec![
                begin_env("math"),
                Symbol::NonTerminal(nts.var_sym),
                Symbol::NonTerminal(nts.bound),
                end_env("math"),
            ],
            move |cs| {
                ParseVal::NounWithNames(
                    Noun {
                        location: cs[0].as_token().location.clone(),
                        item: dummy_single_bounded.clone(),
                        args: Vec::new(),
                    },
                    vec![cs[1].as_value().as_var()],
                    cs[2].as_value().as_bound(),
                )
            },
        );

        let dummy_noun_item1 = dummy_noun.clone();
        let dummy_noun_item2 = dummy_noun.clone();
        g.add_production(opt_names_bounded, vec![], move |_| {
            ParseVal::NounWithNames(
                Noun {
                    location: Location::anonymous(0, 0),
                    item: dummy_noun_item1.clone(),
                    args: Vec::new(),
                },
                Vec::new(),
                Bound::Unbounded,
            )
        });
        g.add_production(
            opt_names_bounded,
            vec![
                begin_env("math"),
                Symbol::NonTerminal(nts.var_list),
                Symbol::NonTerminal(nts.bound),
                end_env("math"),
            ],
            move |cs| {
                ParseVal::NounWithNames(
                    Noun {
                        location: cs[0].as_token().location.clone(),
                        item: dummy_noun_item2.clone(),
                        args: Vec::new(),
                    },
                    cs[1].as_value().as_vars(),
                    cs[2].as_value().as_bound(),
                )
            },
        );
    }

    let noun_sg_opt = g.new_nonterminal("NounSgOpt");
    let noun_sg_may = g.new_nonterminal("NounSgMay");
    let noun_sg_list = g.new_nonterminal("NounSgList");
    let noun_sg_nameless = g.new_nonterminal("NounSgNameless");
    let noun_pl_list = g.new_nonterminal("NounPlList");
    let noun_pl_may = g.new_nonterminal("NounPlMay");

    for item in &lexicon.nouns {
        add_noun_variant(g, noun_sg_opt, item, false, nts.term, Some(opt_name));
        add_noun_variant(
            g,
            noun_sg_may,
            item,
            false,
            nts.term,
            Some(opt_name_bounded),
        );
        add_noun_variant(
            g,
            noun_sg_list,
            item,
            false,
            nts.term,
            Some(opt_names_bounded),
        );
        add_noun_variant(g, noun_sg_nameless, item, false, nts.term, None);
        add_noun_variant(
            g,
            noun_pl_list,
            item,
            true,
            nts.term,
            Some(opt_names_bounded),
        );
        add_noun_variant(g, noun_pl_may, item, true, nts.term, Some(opt_name));

        // noun_var (for definitions: sg, var args, nameless)
        let mut rhs = Vec::new();
        let mut holes = Vec::new();
        for part in &item.pattern.sg.0 {
            match part {
                Some(tok) => rhs.push(tok_eq(tok.clone())),
                None => {
                    holes.push(rhs.len());
                    rhs.push(Symbol::NonTerminal(nts.math_var));
                }
            }
        }
        let it = item.clone();
        g.add_production(nts.noun_var, rhs, move |cs| {
            let args = holes.iter().map(|&i| cs[i].as_value().as_var()).collect();
            ParseVal::NounVar(Noun {
                location: first_loc(cs),
                item: it.clone(),
                args,
            })
        });
    }

    // Build NounPhrase variants: `adj_ls <noun> attr_right opt_such_stmt`
    let np_pl_may = g.new_nonterminal("NounPhrasePlMay");
    let np_may = g.new_nonterminal("NounPhraseMay");
    for (np_nt, noun_nt, ar_nt) in [
        (nts.noun_phrase, noun_sg_opt, attr_right_sg),
        (nts.noun_phrase_prime, noun_sg_list, attr_right_sg),
        (nts.noun_phrase_pl, noun_pl_list, attr_right_pl),
        (np_pl_may, noun_pl_may, attr_right_pl),
        (np_may, noun_sg_may, attr_right_sg),
        (nts.noun_phrase_nameless, noun_sg_nameless, attr_right_sg),
    ] {
        g.add_production(
            np_nt,
            vec![
                Symbol::NonTerminal(adj_ls),
                Symbol::NonTerminal(noun_nt),
                Symbol::NonTerminal(ar_nt),
                Symbol::NonTerminal(opt_such_stmt),
            ],
            |cs| {
                let (noun, names, bound) = cs[1].as_value().as_noun_with_names();
                ParseVal::NounPhrase(NounPhrase {
                    left_adjs: cs[0].as_value().as_adj_ls(),
                    noun,
                    names,
                    bound,
                    right_adjs: cs[2].as_value().as_adj_rs(),
                    such_that: cs[3].as_value().as_opt_stmt().map(Box::new),
                })
            },
        );
    }

    // Structure nouns (nameless sg & pl)
    let struct_noun_nameless_pl = g.new_nonterminal("StructNounNamelessPl");
    for item in &lexicon.struct_nouns {
        for (nt, pat) in [
            (nts.struct_noun_nameless, &item.pattern.sg.0),
            (struct_noun_nameless_pl, &item.pattern.pl.0),
        ] {
            let mut rhs = Vec::new();
            let mut holes = Vec::new();
            for part in pat {
                match part {
                    Some(tok) => rhs.push(tok_eq(tok.clone())),
                    None => {
                        holes.push(rhs.len());
                        rhs.push(Symbol::NonTerminal(nts.term));
                    }
                }
            }
            let it = item.clone();
            g.add_production(nt, rhs, move |cs| {
                let args = holes.iter().map(|&i| cs[i].as_value().as_term()).collect();
                ParseVal::StructApp(StructApplication {
                    phrase: it.clone(),
                    arguments: args,
                })
            });
        }
    }

    let struct_np = g.new_nonterminal("StructNounPhrase");
    let struct_np_pl = g.new_nonterminal("StructNounPhrasePl");
    for (snp_nt, sn_nt, ar_nt) in [
        (struct_np, nts.struct_noun_nameless, attr_right_sg),
        (struct_np_pl, struct_noun_nameless_pl, attr_right_pl),
    ] {
        g.add_production(
            snp_nt,
            vec![
                Symbol::NonTerminal(adj_ls),
                Symbol::NonTerminal(sn_nt),
                Symbol::NonTerminal(ar_nt),
                Symbol::NonTerminal(opt_such_stmt),
            ],
            |cs| {
                ParseVal::StructNounPhrase(StructNounPhrase {
                    left_modifiers: cs[0].as_value().as_adj_ls(),
                    core: cs[1].as_value().as_struct_app(),
                    right_modifiers: cs[2].as_value().as_adj_rs(),
                    residual: cs[3].as_value().as_opt_stmt().map(Box::new),
                })
            },
        );
    }

    // Quantifiers
    // The enclosing scoped statement already consumes the single "for".
    let quant = g.new_nonterminal("Quant");
    g.add_production(
        quant,
        vec![word("every"), Symbol::NonTerminal(nts.noun_phrase_prime)],
        |cs| {
            ParseVal::QuantPhrase(QuantPhrase {
                quantifier: Quantifier::Universally,
                noun_phrase: cs[1].as_value().as_noun_phrase(),
            })
        },
    );
    g.add_production(
        quant,
        vec![word("all"), Symbol::NonTerminal(nts.noun_phrase_pl)],
        |cs| {
            ParseVal::QuantPhrase(QuantPhrase {
                quantifier: Quantifier::Universally,
                noun_phrase: cs[1].as_value().as_noun_phrase(),
            })
        },
    );
    for (kw, q) in [
        ("some", Quantifier::Existentially),
        ("no", Quantifier::Nonexistentially),
    ] {
        g.add_production(
            quant,
            vec![word(kw), Symbol::NonTerminal(nts.noun_phrase_prime)],
            move |cs| {
                ParseVal::QuantPhrase(QuantPhrase {
                    quantifier: q,
                    noun_phrase: cs[1].as_value().as_noun_phrase(),
                })
            },
        );
        g.add_production(
            quant,
            vec![word(kw), Symbol::NonTerminal(nts.noun_phrase_pl)],
            move |cs| {
                ParseVal::QuantPhrase(QuantPhrase {
                    quantifier: q,
                    noun_phrase: cs[1].as_value().as_noun_phrase(),
                })
            },
        );
    }

    // Terms
    g.add_production(
        nts.term,
        vec![
            begin_env("math"),
            Symbol::NonTerminal(nts.expr),
            end_env("math"),
        ],
        |cs| ParseVal::Term(Term::Expr(cs[1].as_value().as_expr())),
    );
    g.add_production(nts.term, vec![Symbol::NonTerminal(fun)], |cs| {
        ParseVal::Term(Term::Fun(cs[0].as_value().as_fun()))
    });
    g.add_production(
        nts.term,
        vec![word("the"), Symbol::NonTerminal(fun)],
        |cs| ParseVal::Term(Term::Fun(cs[1].as_value().as_fun())),
    );
    for (kw, q) in [
        ("every", Quantifier::Universally),
        ("some", Quantifier::Existentially),
        ("no", Quantifier::Nonexistentially),
    ] {
        g.add_production(
            nts.term,
            vec![word(kw), Symbol::NonTerminal(np_may)],
            move |cs| {
                ParseVal::Term(Term::Quantified(
                    q,
                    cs[0].as_token().location.clone(),
                    Box::new(cs[1].as_value().as_noun_phrase()),
                ))
            },
        );
    }
    g.add_production(
        nts.term,
        vec![
            word("the"),
            Symbol::NonTerminal(nts.math_var),
            Symbol::NonTerminal(nts.such_that_kw),
            Symbol::NonTerminal(nts.stmt),
        ],
        |cs| {
            ParseVal::Term(Term::Iota(
                cs[0].as_token().location.clone(),
                cs[1].as_value().as_var(),
                Box::new(cs[3].as_value().as_stmt()),
            ))
        },
    );

    let and_list2_term = build_and_list2_terms(g, nts.term);

    // --- 1.10 Statements (Exact Plain / Scoped Hierarchy) ---
    let opt_not = g.new_nonterminal("OptNot");
    g.add_production(opt_not, vec![], |_| ParseVal::Sign(Sign::Positive));
    g.add_production(opt_not, vec![word("not")], |_| {
        ParseVal::Sign(Sign::Negative)
    });

    // stmtAtom
    // 1. stmtVerb (sg & pl)
    g.add_production(
        nts.stmt_atom,
        vec![Symbol::NonTerminal(nts.term), Symbol::NonTerminal(vp_sg)],
        |cs| {
            ParseVal::Stmt(Stmt::VerbPhrase {
                args: vec![cs[0].as_value().as_term()],
                verb: cs[1].as_value().as_verb_phrase(),
            })
        },
    );
    g.add_production(
        nts.stmt_atom,
        vec![
            Symbol::NonTerminal(and_list2_term),
            Symbol::NonTerminal(vp_pl),
        ],
        |cs| {
            ParseVal::Stmt(Stmt::VerbPhrase {
                args: cs[0].as_value().as_terms(),
                verb: cs[1].as_value().as_verb_phrase(),
            })
        },
    );
    // 2. stmtNoun (sg & pl)
    g.add_production(
        nts.stmt_atom,
        vec![
            Symbol::NonTerminal(nts.term),
            word("is"),
            Symbol::NonTerminal(opt_not),
            Symbol::NonTerminal(nts.an_kw),
            Symbol::NonTerminal(nts.noun_phrase),
        ],
        |cs| {
            ParseVal::Stmt(Stmt::Noun {
                polarity: cs[2].as_value().as_sign(),
                args: vec![cs[0].as_value().as_term()],
                noun: Box::new(cs[4].as_value().as_noun_phrase()),
            })
        },
    );
    g.add_production(
        nts.stmt_atom,
        vec![
            Symbol::NonTerminal(and_list2_term),
            word("are"),
            Symbol::NonTerminal(opt_not),
            Symbol::NonTerminal(np_pl_may),
        ],
        |cs| {
            ParseVal::Stmt(Stmt::Noun {
                polarity: cs[2].as_value().as_sign(),
                args: cs[0].as_value().as_terms(),
                noun: Box::new(cs[3].as_value().as_noun_phrase()),
            })
        },
    );
    // 3 & 4. stmtExactStruct & stmtStruct
    g.add_production(
        nts.stmt_atom,
        vec![
            Symbol::NonTerminal(nts.term),
            word("is"),
            Symbol::NonTerminal(nts.an_kw),
            word("exact"),
            Symbol::NonTerminal(nts.struct_noun_nameless),
        ],
        |cs| {
            ParseVal::Stmt(Stmt::ExactStruct(
                Box::new(cs[0].as_value().as_term()),
                cs[4].as_value().as_struct_app(),
            ))
        },
    );
    g.add_production(
        nts.stmt_atom,
        vec![
            Symbol::NonTerminal(nts.term),
            word("is"),
            Symbol::NonTerminal(nts.an_kw),
            Symbol::NonTerminal(struct_np),
        ],
        |cs| {
            ParseVal::Stmt(Stmt::Struct(
                Box::new(cs[0].as_value().as_term()),
                cs[3].as_value().as_struct_noun_phrase(),
            ))
        },
    );
    // 5. stmtFormula (`math formulaStatement`)
    g.add_production(
        nts.stmt_atom,
        vec![
            begin_env("math"),
            Symbol::NonTerminal(nts.formula_statement),
            end_env("math"),
        ],
        |cs| ParseVal::Stmt(Stmt::Formula(cs[1].as_value().as_formula())),
    );
    // 6. stmtFormulaNeg (`not math formula`)
    g.add_production(
        nts.stmt_atom,
        vec![
            word("not"),
            begin_env("math"),
            Symbol::NonTerminal(nts.formula),
            end_env("math"),
        ],
        |cs| {
            ParseVal::Stmt(Stmt::Neg(
                cs[0].as_token().location.clone(),
                Box::new(Stmt::Formula(cs[2].as_value().as_formula())),
            ))
        },
    );
    // 7. symbolicExistsBare (`there exist(s) $vars [bound]$`)
    let there_exists_any = g.new_nonterminal("ThereExistsAny");
    g.add_production(
        there_exists_any,
        vec![word("there"), word("exists")],
        |cs| ParseVal::Loc(cs[0].as_token().location.clone()),
    );
    g.add_production(there_exists_any, vec![word("there"), word("exist")], |cs| {
        ParseVal::Loc(cs[0].as_token().location.clone())
    });
    g.add_production(
        nts.stmt_atom,
        vec![
            Symbol::NonTerminal(there_exists_any),
            begin_env("math"),
            Symbol::NonTerminal(nts.var_list),
            Symbol::NonTerminal(nts.bound),
            end_env("math"),
        ],
        |cs| {
            let loc = cs[0].as_value().as_loc();
            ParseVal::Stmt(Stmt::SymbolicQuantified {
                location: loc.clone(),
                quantifier: Quantifier::Existentially,
                vars: cs[2].as_value().as_vars(),
                bound: cs[3].as_value().as_bound(),
                such_that: None,
                body: Box::new(Stmt::Formula(Formula::Constant(
                    loc,
                    PropositionalConstant::Top,
                ))),
            })
        },
    );
    // 8. `( stmt )`
    g.add_passthrough(
        nts.stmt_atom,
        vec![
            tok_eq(Token::ParenL),
            Symbol::NonTerminal(nts.stmt),
            tok_eq(Token::ParenR),
        ],
        1,
    );

    // 9. The first \item opens the list. Each subsequent \item joins
    // complete statements, so a quantifier cannot capture the next item.
    // Starting with two statements enforces the minimum arity in the grammar.
    let items = g.new_nonterminal("Conjuncts");
    for left in [nts.stmt, items] {
        g.add_production(
            items,
            vec![
                Symbol::NonTerminal(left),
                cmd("item"),
                Symbol::NonTerminal(nts.stmt),
            ],
            conjoin,
        );
    }
    for env in ["enumerate", "itemize"] {
        g.add_passthrough(
            nts.stmt_atom,
            vec![
                begin_env(env),
                cmd("item"),
                Symbol::NonTerminal(items),
                end_env(env),
            ],
            2,
        );
    }

    // Scoped prefix statements (`stmt_scoped`)
    let stmt_scoped = g.new_nonterminal("StmtScoped");
    let stmt_or = g.new_nonterminal("StmtOr");
    let stmt_if_ant = g.new_nonterminal("StmtIfAnt");
    g.add_production(stmt_if_ant, vec![Symbol::NonTerminal(stmt_scoped)], |cs| {
        cs[0].as_value().clone()
    });
    g.add_production(stmt_if_ant, vec![Symbol::NonTerminal(stmt_or)], |cs| {
        cs[0].as_value().clone()
    });

    let opt_comma = g.new_nonterminal("OptComma");
    g.add_production(opt_comma, vec![], |_| ParseVal::Unit);
    g.add_production(opt_comma, vec![sym(",")], |_| ParseVal::Unit);

    // 1. if ... [,] then ...
    g.add_production(
        stmt_scoped,
        vec![
            word("if"),
            Symbol::NonTerminal(stmt_if_ant),
            Symbol::NonTerminal(opt_comma),
            word("then"),
            Symbol::NonTerminal(nts.stmt),
        ],
        |cs| {
            ParseVal::Stmt(Stmt::Connected {
                connective: Connective::Implication,
                location: Some(cs[0].as_token().location.clone()),
                left: Box::new(cs[1].as_value().as_stmt()),
                right: Box::new(cs[4].as_value().as_stmt()),
            })
        },
    );
    // 2. it is (not the case | wrong) that ...
    g.add_production(
        stmt_scoped,
        vec![
            word("it"),
            word("is"),
            word("not"),
            word("the"),
            word("case"),
            word("that"),
            Symbol::NonTerminal(nts.stmt),
        ],
        |cs| {
            ParseVal::Stmt(Stmt::Neg(
                cs[0].as_token().location.clone(),
                Box::new(cs[6].as_value().as_stmt()),
            ))
        },
    );
    g.add_production(
        stmt_scoped,
        vec![
            word("it"),
            word("is"),
            word("wrong"),
            word("that"),
            Symbol::NonTerminal(nts.stmt),
        ],
        |cs| {
            ParseVal::Stmt(Stmt::Neg(
                cs[0].as_token().location.clone(),
                Box::new(cs[4].as_value().as_stmt()),
            ))
        },
    );
    // 3, 4, 5. there exists a/an np' | there exist npPl | there exists no np'
    g.add_production(
        stmt_scoped,
        vec![
            word("there"),
            word("exists"),
            Symbol::NonTerminal(nts.an_kw),
            Symbol::NonTerminal(nts.noun_phrase_prime),
        ],
        |cs| {
            ParseVal::Stmt(Stmt::Exists(
                cs[0].as_token().location.clone(),
                Box::new(cs[3].as_value().as_noun_phrase()),
            ))
        },
    );
    g.add_production(
        stmt_scoped,
        vec![
            word("there"),
            word("exist"),
            Symbol::NonTerminal(nts.noun_phrase_pl),
        ],
        |cs| {
            ParseVal::Stmt(Stmt::Exists(
                cs[0].as_token().location.clone(),
                Box::new(cs[2].as_value().as_noun_phrase()),
            ))
        },
    );
    g.add_production(
        stmt_scoped,
        vec![
            word("there"),
            word("exists"),
            word("no"),
            Symbol::NonTerminal(nts.noun_phrase_prime),
        ],
        |cs| {
            let loc = cs[0].as_token().location.clone();
            ParseVal::Stmt(Stmt::Neg(
                loc.clone(),
                Box::new(Stmt::Exists(
                    loc,
                    Box::new(cs[3].as_value().as_noun_phrase()),
                )),
            ))
        },
    );
    // 6. for quant [,] [we have] stmt
    g.add_production(
        stmt_scoped,
        vec![
            word("for"),
            Symbol::NonTerminal(quant),
            Symbol::NonTerminal(opt_comma),
            Symbol::NonTerminal(nts.opt_we_have),
            Symbol::NonTerminal(nts.stmt),
        ],
        |cs| {
            ParseVal::Stmt(Stmt::QuantPhrase {
                location: cs[0].as_token().location.clone(),
                phrase: cs[1].as_value().as_quant_phrase(),
                body: Box::new(cs[4].as_value().as_stmt()),
            })
        },
    );
    // 7. symbolicForall: `(for all | all | for every | every) $vars [bound]$ [suchStmt] [opt_we_have] stmt`
    g.add_production(
        stmt_scoped,
        vec![
            Symbol::NonTerminal(nts.for_all_kw),
            begin_env("math"),
            Symbol::NonTerminal(nts.var_list),
            Symbol::NonTerminal(nts.bound),
            end_env("math"),
            Symbol::NonTerminal(opt_such_stmt),
            Symbol::NonTerminal(nts.opt_we_have),
            Symbol::NonTerminal(nts.stmt),
        ],
        |cs| {
            ParseVal::Stmt(Stmt::SymbolicQuantified {
                location: cs[0].as_value().as_loc(),
                quantifier: Quantifier::Universally,
                vars: cs[2].as_value().as_vars(),
                bound: cs[3].as_value().as_bound(),
                such_that: cs[5].as_value().as_opt_stmt().map(Box::new),
                body: Box::new(cs[7].as_value().as_stmt()),
            })
        },
    );
    // 8. symbolicExistsScoped: `there exist(s) $vars [bound]$ such that stmt`
    g.add_production(
        stmt_scoped,
        vec![
            Symbol::NonTerminal(there_exists_any),
            begin_env("math"),
            Symbol::NonTerminal(nts.var_list),
            Symbol::NonTerminal(nts.bound),
            end_env("math"),
            Symbol::NonTerminal(nts.such_that_kw),
            Symbol::NonTerminal(nts.stmt),
        ],
        |cs| {
            ParseVal::Stmt(Stmt::SymbolicQuantified {
                location: cs[0].as_value().as_loc(),
                quantifier: Quantifier::Existentially,
                vars: cs[2].as_value().as_vars(),
                bound: cs[3].as_value().as_bound(),
                such_that: None,
                body: Box::new(cs[6].as_value().as_stmt()),
            })
        },
    );
    // 9. symbolicNotExists: `there exists no $vars [bound]$ such that stmt`
    g.add_production(
        stmt_scoped,
        vec![
            word("there"),
            word("exists"),
            word("no"),
            begin_env("math"),
            Symbol::NonTerminal(nts.var_list),
            Symbol::NonTerminal(nts.bound),
            end_env("math"),
            Symbol::NonTerminal(nts.such_that_kw),
            Symbol::NonTerminal(nts.stmt),
        ],
        |cs| {
            let loc = cs[0].as_token().location.clone();
            ParseVal::Stmt(Stmt::Neg(
                loc.clone(),
                Box::new(Stmt::SymbolicQuantified {
                    location: loc,
                    quantifier: Quantifier::Existentially,
                    vars: cs[4].as_value().as_vars(),
                    bound: cs[5].as_value().as_bound(),
                    such_that: None,
                    body: Box::new(cs[8].as_value().as_stmt()),
                }),
            ))
        },
    );

    // Plain / Scoped Connective Hierarchy
    let stmt_nor_plain = g.new_nonterminal("StmtNorPlain");
    let stmt_nor_scoped = g.new_nonterminal("StmtNorScoped");
    let stmt_and_factor = g.new_nonterminal("StmtAndFactor");
    let stmt_and_plain = g.new_nonterminal("StmtAndPlain");
    let stmt_and_scoped = g.new_nonterminal("StmtAndScoped");
    let stmt_and = g.new_nonterminal("StmtAnd");
    let stmt_xor_plain = g.new_nonterminal("StmtXorPlain");
    let stmt_xor_scoped = g.new_nonterminal("StmtXorScoped");
    let stmt_or_base_plain = g.new_nonterminal("StmtOrBasePlain");
    let stmt_or_base_scoped = g.new_nonterminal("StmtOrBaseScoped");
    let stmt_or_plain = g.new_nonterminal("StmtOrPlain");
    let stmt_or_scoped = g.new_nonterminal("StmtOrScoped");
    let stmt_iff_plain = g.new_nonterminal("StmtIffPlain");
    let stmt_iff_scoped = g.new_nonterminal("StmtIffScoped");

    // 1. neither ... nor ...
    g.add_production(
        stmt_nor_plain,
        vec![
            word("neither"),
            Symbol::NonTerminal(stmt_and),
            word("nor"),
            Symbol::NonTerminal(nts.stmt_atom),
        ],
        |cs| {
            ParseVal::Stmt(Stmt::Connected {
                connective: Connective::NegatedDisjunction,
                location: Some(cs[0].as_token().location.clone()),
                left: Box::new(cs[1].as_value().as_stmt()),
                right: Box::new(cs[3].as_value().as_stmt()),
            })
        },
    );
    g.add_production(
        stmt_nor_scoped,
        vec![
            word("neither"),
            Symbol::NonTerminal(stmt_and),
            word("nor"),
            Symbol::NonTerminal(stmt_scoped),
        ],
        |cs| {
            ParseVal::Stmt(Stmt::Connected {
                connective: Connective::NegatedDisjunction,
                location: Some(cs[0].as_token().location.clone()),
                left: Box::new(cs[1].as_value().as_stmt()),
                right: Box::new(cs[3].as_value().as_stmt()),
            })
        },
    );

    // 2. and (left-associative)
    g.add_production(
        stmt_and_factor,
        vec![Symbol::NonTerminal(stmt_nor_plain)],
        |cs| cs[0].as_value().clone(),
    );
    g.add_production(
        stmt_and_factor,
        vec![Symbol::NonTerminal(nts.stmt_atom)],
        |cs| cs[0].as_value().clone(),
    );
    g.add_production(
        stmt_and_plain,
        vec![Symbol::NonTerminal(stmt_and_factor)],
        |cs| cs[0].as_value().clone(),
    );
    g.add_production(
        stmt_and_plain,
        vec![
            Symbol::NonTerminal(stmt_and_plain),
            word("and"),
            Symbol::NonTerminal(stmt_and_factor),
        ],
        conjoin,
    );
    g.add_production(
        stmt_and_scoped,
        vec![Symbol::NonTerminal(stmt_nor_scoped)],
        |cs| cs[0].as_value().clone(),
    );
    g.add_production(
        stmt_and_scoped,
        vec![
            Symbol::NonTerminal(stmt_and_plain),
            word("and"),
            Symbol::NonTerminal(stmt_nor_scoped),
        ],
        conjoin,
    );
    g.add_production(
        stmt_and_scoped,
        vec![
            Symbol::NonTerminal(stmt_and_plain),
            word("and"),
            Symbol::NonTerminal(stmt_scoped),
        ],
        conjoin,
    );
    g.add_production(stmt_and, vec![Symbol::NonTerminal(stmt_and_scoped)], |cs| {
        cs[0].as_value().clone()
    });
    g.add_production(stmt_and, vec![Symbol::NonTerminal(stmt_and_plain)], |cs| {
        cs[0].as_value().clone()
    });

    // 3. either ... or ...
    g.add_production(
        stmt_xor_plain,
        vec![
            word("either"),
            Symbol::NonTerminal(stmt_and),
            word("or"),
            Symbol::NonTerminal(stmt_and_plain),
        ],
        |cs| {
            ParseVal::Stmt(Stmt::Connected {
                connective: Connective::ExclusiveOr,
                location: Some(cs[0].as_token().location.clone()),
                left: Box::new(cs[1].as_value().as_stmt()),
                right: Box::new(cs[3].as_value().as_stmt()),
            })
        },
    );
    g.add_production(
        stmt_xor_scoped,
        vec![
            word("either"),
            Symbol::NonTerminal(stmt_and),
            word("or"),
            Symbol::NonTerminal(stmt_and_scoped),
        ],
        |cs| {
            ParseVal::Stmt(Stmt::Connected {
                connective: Connective::ExclusiveOr,
                location: Some(cs[0].as_token().location.clone()),
                left: Box::new(cs[1].as_value().as_stmt()),
                right: Box::new(cs[3].as_value().as_stmt()),
            })
        },
    );

    // 4. or (left-associative)
    g.add_production(
        stmt_or_base_plain,
        vec![Symbol::NonTerminal(stmt_xor_plain)],
        |cs| cs[0].as_value().clone(),
    );
    g.add_production(
        stmt_or_base_plain,
        vec![Symbol::NonTerminal(stmt_and_plain)],
        |cs| cs[0].as_value().clone(),
    );
    g.add_production(
        stmt_or_base_scoped,
        vec![Symbol::NonTerminal(stmt_xor_scoped)],
        |cs| cs[0].as_value().clone(),
    );
    g.add_production(
        stmt_or_base_scoped,
        vec![Symbol::NonTerminal(stmt_and_scoped)],
        |cs| cs[0].as_value().clone(),
    );

    g.add_production(
        stmt_or_plain,
        vec![Symbol::NonTerminal(stmt_or_base_plain)],
        |cs| cs[0].as_value().clone(),
    );
    g.add_production(
        stmt_or_plain,
        vec![
            Symbol::NonTerminal(stmt_or_plain),
            word("or"),
            Symbol::NonTerminal(stmt_or_base_plain),
        ],
        |cs| {
            ParseVal::Stmt(Stmt::Connected {
                connective: Connective::Disjunction,
                location: Some(cs[1].as_token().location.clone()),
                left: Box::new(cs[0].as_value().as_stmt()),
                right: Box::new(cs[2].as_value().as_stmt()),
            })
        },
    );
    g.add_production(
        stmt_or_scoped,
        vec![Symbol::NonTerminal(stmt_or_base_scoped)],
        |cs| cs[0].as_value().clone(),
    );
    g.add_production(
        stmt_or_scoped,
        vec![
            Symbol::NonTerminal(stmt_or_plain),
            word("or"),
            Symbol::NonTerminal(stmt_or_base_scoped),
        ],
        |cs| {
            ParseVal::Stmt(Stmt::Connected {
                connective: Connective::Disjunction,
                location: Some(cs[1].as_token().location.clone()),
                left: Box::new(cs[0].as_value().as_stmt()),
                right: Box::new(cs[2].as_value().as_stmt()),
            })
        },
    );
    g.add_production(
        stmt_or_scoped,
        vec![
            Symbol::NonTerminal(stmt_or_plain),
            word("or"),
            Symbol::NonTerminal(stmt_scoped),
        ],
        |cs| {
            ParseVal::Stmt(Stmt::Connected {
                connective: Connective::Disjunction,
                location: Some(cs[1].as_token().location.clone()),
                left: Box::new(cs[0].as_value().as_stmt()),
                right: Box::new(cs[2].as_value().as_stmt()),
            })
        },
    );
    g.add_production(stmt_or, vec![Symbol::NonTerminal(stmt_or_scoped)], |cs| {
        cs[0].as_value().clone()
    });
    g.add_production(stmt_or, vec![Symbol::NonTerminal(stmt_or_plain)], |cs| {
        cs[0].as_value().clone()
    });

    // 5. iff (non-associative)
    g.add_production(
        stmt_iff_plain,
        vec![Symbol::NonTerminal(stmt_or_plain)],
        |cs| cs[0].as_value().clone(),
    );
    g.add_production(
        stmt_iff_plain,
        vec![
            Symbol::NonTerminal(stmt_or_plain),
            Symbol::NonTerminal(nts.iff_kw),
            Symbol::NonTerminal(stmt_or_plain),
        ],
        |cs| {
            ParseVal::Stmt(Stmt::Connected {
                connective: Connective::Equivalence,
                location: Some(cs[1].as_value().as_loc()),
                left: Box::new(cs[0].as_value().as_stmt()),
                right: Box::new(cs[2].as_value().as_stmt()),
            })
        },
    );
    g.add_production(
        stmt_iff_scoped,
        vec![Symbol::NonTerminal(stmt_or_scoped)],
        |cs| cs[0].as_value().clone(),
    );
    g.add_production(
        stmt_iff_scoped,
        vec![
            Symbol::NonTerminal(stmt_or_plain),
            Symbol::NonTerminal(nts.iff_kw),
            Symbol::NonTerminal(stmt_scoped),
        ],
        |cs| {
            ParseVal::Stmt(Stmt::Connected {
                connective: Connective::Equivalence,
                location: Some(cs[1].as_value().as_loc()),
                left: Box::new(cs[0].as_value().as_stmt()),
                right: Box::new(cs[2].as_value().as_stmt()),
            })
        },
    );
    g.add_production(
        stmt_iff_scoped,
        vec![
            Symbol::NonTerminal(stmt_or_plain),
            Symbol::NonTerminal(nts.iff_kw),
            Symbol::NonTerminal(stmt_or_scoped),
        ],
        |cs| {
            ParseVal::Stmt(Stmt::Connected {
                connective: Connective::Equivalence,
                location: Some(cs[1].as_value().as_loc()),
                left: Box::new(cs[0].as_value().as_stmt()),
                right: Box::new(cs[2].as_value().as_stmt()),
            })
        },
    );

    // 6. Top-level stmt
    g.add_production(nts.stmt, vec![Symbol::NonTerminal(stmt_scoped)], |cs| {
        cs[0].as_value().clone()
    });
    g.add_production(nts.stmt, vec![Symbol::NonTerminal(stmt_iff_scoped)], |cs| {
        cs[0].as_value().clone()
    });
    g.add_production(nts.stmt, vec![Symbol::NonTerminal(stmt_iff_plain)], |cs| {
        cs[0].as_value().clone()
    });
    g.add_production(
        nts.stmt,
        vec![
            begin_env("math"),
            Symbol::NonTerminal(nts.expr),
            end_env("math"),
        ],
        |cs| {
            ParseVal::Stmt(Stmt::Formula(Formula::Expression(Box::new(
                cs[1].as_value().as_expr(),
            ))))
        },
    );

    // --- 1.11 Assumptions (`asm`, `asms`) ---
    let be_or_denote = g.new_nonterminal("BeOrDenote");
    g.add_production(be_or_denote, vec![word("be")], |_| ParseVal::Unit);
    g.add_production(be_or_denote, vec![word("denote")], |_| ParseVal::Unit);
    g.add_production(be_or_denote, vec![word("stand"), word("for")], |_| {
        ParseVal::Unit
    });

    let asm_let_ord = g.new_nonterminal("AsmLetOrd");
    g.add_production(
        asm_let_ord,
        vec![
            Symbol::NonTerminal(nts.math_var),
            Symbol::NonTerminal(be_or_denote),
            Symbol::NonTerminal(nts.an_kw),
            Symbol::NonTerminal(nts.noun_phrase),
        ],
        |cs| {
            ParseVal::Asm(Asm::LetNoun(
                vec![cs[0].as_value().as_var()],
                cs[3].as_value().as_noun_phrase(),
            ))
        },
    );
    g.add_production(
        asm_let_ord,
        vec![
            Symbol::NonTerminal(nts.math_vars),
            Symbol::NonTerminal(be_or_denote),
            Symbol::NonTerminal(np_pl_may),
        ],
        |cs| {
            ParseVal::Asm(Asm::LetNoun(
                cs[0].as_value().as_vars(),
                cs[2].as_value().as_noun_phrase(),
            ))
        },
    );
    // math typing: `$x, y \in A$` or `$x, y : A$`
    for op in [cmd("in"), sym(":")] {
        g.add_production(
            asm_let_ord,
            vec![
                begin_env("math"),
                Symbol::NonTerminal(nts.var_list),
                op,
                Symbol::NonTerminal(nts.expr),
                end_env("math"),
            ],
            |cs| {
                ParseVal::Asm(Asm::LetIn(
                    cs[1].as_value().as_vars(),
                    cs[3].as_value().as_expr(),
                ))
            },
        );
    }
    // math assignment: `$x = e$` or `$x := e$`
    for op in [sym("="), sym(":=")] {
        g.add_production(
            asm_let_ord,
            vec![
                begin_env("math"),
                Symbol::NonTerminal(nts.var_sym),
                op,
                Symbol::NonTerminal(nts.expr),
                end_env("math"),
            ],
            |cs| {
                ParseVal::Asm(Asm::LetEq(
                    cs[1].as_value().as_var(),
                    cs[3].as_value().as_expr(),
                ))
            },
        );
    }
    // `$x$ be the <fun>`
    g.add_production(
        asm_let_ord,
        vec![
            Symbol::NonTerminal(nts.math_var),
            word("be"),
            word("the"),
            Symbol::NonTerminal(fun),
        ],
        |cs| {
            ParseVal::Asm(Asm::LetThe(
                cs[0].as_value().as_var(),
                cs[3].as_value().as_fun(),
            ))
        },
    );
    // `$x$ be a(n) <structNounPhrase>`
    g.add_production(
        asm_let_ord,
        vec![
            Symbol::NonTerminal(nts.math_var),
            word("be"),
            Symbol::NonTerminal(nts.an_kw),
            Symbol::NonTerminal(struct_np),
        ],
        |cs| {
            ParseVal::Asm(Asm::LetStruct(
                vec![cs[0].as_value().as_var()],
                cs[3].as_value().as_struct_noun_phrase(),
            ))
        },
    );
    // `$x, y$ be <structNounPhrasePl>`
    g.add_production(
        asm_let_ord,
        vec![
            begin_env("math"),
            Symbol::NonTerminal(nts.var_list2),
            end_env("math"),
            word("be"),
            Symbol::NonTerminal(struct_np_pl),
        ],
        |cs| {
            ParseVal::Asm(Asm::LetStruct(
                cs[1].as_value().as_vars(),
                cs[4].as_value().as_struct_noun_phrase(),
            ))
        },
    );

    // andList1 asm_let_ord
    let asm_let_ords = g.new_nonterminal("AsmLetOrds");
    let asm_let_ords_tail = g.new_nonterminal("AsmLetOrdsTail");
    g.add_production(asm_let_ords, vec![Symbol::NonTerminal(asm_let_ord)], |cs| {
        ParseVal::Asms(vec![cs[0].as_value().as_asm()])
    });
    g.add_production(
        asm_let_ords,
        vec![
            Symbol::NonTerminal(asm_let_ord),
            word("and"),
            Symbol::NonTerminal(asm_let_ord),
        ],
        |cs| ParseVal::Asms(vec![cs[0].as_value().as_asm(), cs[2].as_value().as_asm()]),
    );
    g.add_production(
        asm_let_ords_tail,
        vec![sym(","), Symbol::NonTerminal(asm_let_ord)],
        |cs| ParseVal::Asms(vec![cs[1].as_value().as_asm()]),
    );
    g.add_production(
        asm_let_ords_tail,
        vec![sym(","), word("and"), Symbol::NonTerminal(asm_let_ord)],
        |cs| ParseVal::Asms(vec![cs[2].as_value().as_asm()]),
    );
    g.add_production(
        asm_let_ords_tail,
        vec![
            sym(","),
            Symbol::NonTerminal(asm_let_ord),
            Symbol::NonTerminal(asm_let_ords_tail),
        ],
        |cs| {
            let mut v = vec![cs[1].as_value().as_asm()];
            v.extend(cs[2].as_value().as_asms());
            ParseVal::Asms(v)
        },
    );
    g.add_production(
        asm_let_ords_tail,
        vec![
            sym(","),
            word("and"),
            Symbol::NonTerminal(asm_let_ord),
            Symbol::NonTerminal(asm_let_ords_tail),
        ],
        |cs| {
            let mut v = vec![cs[2].as_value().as_asm()];
            v.extend(cs[3].as_value().as_asms());
            ParseVal::Asms(v)
        },
    );
    g.add_production(
        asm_let_ords,
        vec![
            Symbol::NonTerminal(asm_let_ord),
            Symbol::NonTerminal(asm_let_ords_tail),
        ],
        |cs| {
            let mut v = vec![cs[0].as_value().as_asm()];
            v.extend(cs[1].as_value().as_asms());
            ParseVal::Asms(v)
        },
    );

    let asm_let_rel = g.new_nonterminal("AsmLetRel");
    g.add_production(
        asm_let_rel,
        vec![
            begin_env("math"),
            Symbol::NonTerminal(nts.var_list),
            Symbol::NonTerminal(nts.let_named_relation),
            Symbol::NonTerminal(nts.expr),
            end_env("math"),
        ],
        |cs| {
            ParseVal::Asm(Asm::LetRelation(
                cs[1].as_value().as_vars(),
                cs[2].as_value().as_rel_only(),
                cs[3].as_value().as_expr(),
            ))
        },
    );
    g.add_production(
        asm_let_rel,
        vec![
            begin_env("math"),
            Symbol::NonTerminal(nts.var_list2),
            sym("="),
            Symbol::NonTerminal(nts.expr),
            end_env("math"),
        ],
        |cs| {
            let loc = cs[2].as_token().location.clone();
            ParseVal::Asm(Asm::LetRelation(
                cs[1].as_value().as_vars(),
                crate::abstract_ast::Relation::Symbol(
                    loc,
                    crate::abstract_ast::RelationSymbol {
                        token: Token::Symbol("=".into()),
                        parameter_arity: 0,
                        marker: crate::abstract_ast::Marker::from("eq"),
                    },
                    Vec::new(),
                ),
                cs[3].as_value().as_expr(),
            ))
        },
    );

    let suppose_kw = g.new_nonterminal("SupposeAsmKw");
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

    let asm_group = g.new_nonterminal("AsmGroup");
    g.add_production(
        asm_group,
        vec![word("let"), Symbol::NonTerminal(asm_let_rel), sym(".")],
        |cs| ParseVal::Asms(vec![cs[1].as_value().as_asm()]),
    );
    g.add_production(
        asm_group,
        vec![word("let"), Symbol::NonTerminal(asm_let_ords), sym(".")],
        |cs| cs[1].as_value().clone(),
    );
    g.add_production(
        asm_group,
        vec![
            Symbol::NonTerminal(suppose_kw),
            Symbol::NonTerminal(nts.stmt),
            sym("."),
        ],
        |cs| {
            let stmts = split_outer_textual_conjunction(cs[1].as_value().as_stmt());
            ParseVal::Asms(stmts.into_iter().map(Asm::Suppose).collect())
        },
    );

    g.add_production(nts.asms, vec![], |_| ParseVal::Asms(Vec::new()));
    g.add_production(
        nts.asms,
        vec![
            Symbol::NonTerminal(nts.asms),
            Symbol::NonTerminal(asm_group),
        ],
        |cs| {
            let mut v = cs[0].as_value().as_asms();
            v.extend(cs[1].as_value().as_asms());
            ParseVal::Asms(v)
        },
    );
}
