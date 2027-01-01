//! Types, expressions, mixfix table, chains, formulas, and higher-application
//! arguments (`Felix.Syntax.Concrete` Sections 1.4–1.7).

use felix_core::OpaqueInt;

use crate::abstract_ast::{
    Associativity, Bound, Chain, ConcreteType, Expr, Formula, Marker, MixfixItem, Pattern,
    PropositionalConstant, Quantifier, Relation, Sign, Stmt, StructAggregateEntry,
    StructApplication, StructSymbol, SymbolPattern, TypedExpression,
};
use crate::concrete::{
    any_cmd_tok, begin_env, cmd, end_env, first_loc, int_tok, opaque_i128_neg_mag_tok,
    opaque_i128_nonneg_tok, sym, tok_eq, word, GBuilder, ParseVal, SharedNts,
};
use crate::earley::{ChildValue, NonTerminal, Symbol};
use crate::lexicon::{
    is_reserved_core_command, is_reserved_mixfix_pattern, ConnectiveSyntax, Lexicon,
};
use crate::location::{Located, Location};
use crate::token::Token;

fn make_pair_expr(loc: Location, a: Expr, b: Expr) -> Expr {
    Expr::Op(
        loc,
        MixfixItem {
            pattern: Pattern::from_holey(vec![
                Some(Token::Command("pair".into())),
                Some(Token::InvisibleBraceL),
                None,
                Some(Token::InvisibleBraceR),
                Some(Token::InvisibleBraceL),
                None,
                Some(Token::InvisibleBraceR),
            ]),
            marker: Marker::from("pair"),
            assoc: Associativity::NonAssoc,
        },
        vec![a, b],
    )
}

fn make_tuple(loc: Location, mut elems: Vec<Expr>) -> Expr {
    assert!(elems.len() >= 2);
    let last = elems.pop().unwrap();
    elems
        .into_iter()
        .rev()
        .fold(last, |acc, e| make_pair_expr(loc.clone(), e, acc))
}

fn make_apply_expr(loc: Location, marker: &Option<Marker>, f: Expr, arg: Expr) -> Expr {
    Expr::Op(
        loc,
        MixfixItem {
            pattern: Pattern::from_holey(vec![
                None,
                Some(Token::ParenL),
                None,
                Some(Token::ParenR),
            ]),
            marker: marker.clone().unwrap_or_else(|| Marker(String::new())),
            assoc: Associativity::NonAssoc,
        },
        vec![f, arg],
    )
}

fn lower_higher_application(
    loc: Location,
    head: TypedExpression,
    args: Vec<TypedExpression>,
) -> Expr {
    let mut it = args.into_iter();
    let first = it.next().expect("higher apply has >= 1 arg");
    let mut acc = Expr::HigherApply(loc.clone(), Box::new(head), Box::new(first), None);
    for arg in it {
        acc = Expr::HigherApply(
            loc.clone(),
            Box::new(TypedExpression::Expr(Box::new(acc))),
            Box::new(arg),
            None,
        );
    }
    acc
}

fn formula_to_typed_expr(mut f: Formula) -> TypedExpression {
    if let Formula::Expression(e) = &mut f {
        let taken = std::mem::replace(
            e.as_mut(),
            Expr::NaturalNumeral(Location::anonymous(0, 0), 0),
        );
        return TypedExpression::Expr(Box::new(taken));
    }
    TypedExpression::Formula(Box::new(f))
}

/// Verify that every letter/digit/symbol range produced by `push_math_prose_word`
/// has no intervening whitespace, using exact expected character widths (preserving
/// leading zeros on digit runs like `s01a`, `G2-P3-7`).
fn math_words_contiguous(
    cs: &[crate::earley::ChildValue<Located<Token>, ParseVal>],
    ranges: &[(std::ops::Range<usize>, Vec<usize>)],
) -> bool {
    for (r, widths) in ranges {
        for (wi, k) in (r.start..r.end).enumerate() {
            let a = cs[k].as_token();
            let w = widths.get(wi).copied().unwrap_or(1);
            if a.raw_width != 0 && a.raw_width != w {
                return false;
            }
            if k + 1 < r.end {
                let b = cs[k + 1].as_token();
                if a.location.line != b.location.line || b.location.column != a.location.column + w
                {
                    return false;
                }
            }
        }
    }
    // Separate adjacent prose words (`based on`, `onesorted structure`) must have whitespace between them.
    for pair in ranges.windows(2) {
        let (ref r0, ref w0) = pair[0];
        let (ref r1, _) = pair[1];
        if r0.end == r1.start && !r0.is_empty() && !r1.is_empty() {
            let a = cs[r0.end - 1].as_token();
            let b = cs[r1.start].as_token();
            let w = if a.raw_width != 0 {
                a.raw_width
            } else {
                w0.last().copied().unwrap_or(1)
            };
            if a.location.line == b.location.line && b.location.column == a.location.column + w {
                return false;
            }
        }
    }
    true
}

fn push_math_prose_word(
    rhs: &mut Vec<crate::concrete::Sym>,
    w: &str,
) -> (std::ops::Range<usize>, Vec<usize>) {
    let start = rhs.len();
    let mut widths = Vec::new();
    let mut chars = w.chars().peekable();
    while let Some(ch) = chars.next() {
        if ch.is_ascii_alphabetic() {
            let mut var = String::new();
            var.push(ch);
            while let Some(&'\'') = chars.peek() {
                var.push('\'');
                chars.next();
            }
            widths.push(var.chars().count());
            let expected = var.clone();
            let key = crate::concrete::token_match_key(&Token::Variable(expected.clone()));
            let label: std::sync::Arc<str> =
                std::sync::Arc::from(format!("math-word-char({expected})"));
            rhs.push(GBuilder::terminal_exact(label, key, move |lt| {
                matches!(&lt.value, Token::Variable(v) if v.eq_ignore_ascii_case(&expected))
            }));
        } else if ch.is_ascii_digit() {
            let mut digits = String::new();
            digits.push(ch);
            while let Some(&next) = chars.peek() {
                if next.is_ascii_digit() {
                    digits.push(next);
                    chars.next();
                } else {
                    break;
                }
            }
            let expected_width = digits.len();
            widths.push(expected_width);
            if let Ok(n) = digits.parse::<u128>() {
                let key = crate::concrete::token_match_key(&Token::Integer(n));
                let label: std::sync::Arc<str> =
                    std::sync::Arc::from(format!("math-word-int({digits})"));
                rhs.push(GBuilder::terminal_exact(label, key, move |lt| {
                    matches!(&lt.value, Token::Integer(v) if *v == n)
                        && (lt.raw_width == 0 || lt.raw_width == expected_width)
                }));
            } else {
                rhs.push(tok_eq(Token::Symbol(digits)));
            }
        } else {
            let mut sym_run = String::new();
            sym_run.push(ch);
            while let Some(&next) = chars.peek() {
                if !next.is_ascii_alphanumeric() && next != '\'' {
                    sym_run.push(next);
                    chars.next();
                } else {
                    break;
                }
            }
            widths.push(sym_run.chars().count());
            rhs.push(tok_eq(Token::Symbol(sym_run)));
        }
    }
    (start..rhs.len(), widths)
}

pub(crate) fn build(g: &mut GBuilder, lexicon: &Lexicon, nts: SharedNts) {
    // --- 1.4 Concrete Types ---
    let type_atom = g.new_nonterminal("ConcreteTypeAtom");
    g.add_production(type_atom, vec![cmd("Set")], |_| {
        ParseVal::Type(ConcreteType::Set)
    });
    g.add_production(type_atom, vec![cmd("Prop")], |_| {
        ParseVal::Type(ConcreteType::Prop)
    });
    g.add_production(
        type_atom,
        vec![
            tok_eq(Token::ParenL),
            Symbol::NonTerminal(nts.concrete_type),
            tok_eq(Token::ParenR),
        ],
        |cs| cs[1].as_value().clone(),
    );
    g.add_production(
        nts.concrete_type,
        vec![Symbol::NonTerminal(type_atom)],
        |cs| cs[0].as_value().clone(),
    );
    g.add_production(
        nts.concrete_type,
        vec![
            Symbol::NonTerminal(type_atom),
            cmd("to"),
            Symbol::NonTerminal(nts.concrete_type),
        ],
        |cs| {
            ParseVal::Type(ConcreteType::Arrow(
                Box::new(cs[0].as_value().as_type()),
                Box::new(cs[2].as_value().as_type()),
            ))
        },
    );

    // --- Helper: pipe `|` / `\mid` / `\middle |` ---
    let pipe = g.new_nonterminal("Pipe");
    g.add_production(pipe, vec![sym("|")], |_| ParseVal::Unit);
    g.add_production(pipe, vec![cmd("mid")], |_| ParseVal::Unit);
    g.add_production(pipe, vec![cmd("middle"), sym("|")], |_| ParseVal::Unit);

    // --- Helper: `struct_app_expr` (schema in `\structure[schema]{...}` / `\reduct[schema]{...}` / reconstruction) ---
    for item in &lexicon.struct_nouns {
        let mut rhs = Vec::new();
        let mut hole_indices = Vec::new();
        let mut word_ranges = Vec::new();
        for part in &item.pattern.sg.0 {
            match part {
                Some(Token::Word(w)) => word_ranges.push(push_math_prose_word(&mut rhs, w)),
                Some(tok) => rhs.push(tok_eq(tok.clone())),
                None => {
                    hole_indices.push(rhs.len());
                    rhs.push(Symbol::NonTerminal(nts.expr));
                }
            }
        }
        let item_c = item.clone();
        g.add_guarded_production(nts.struct_app_expr, rhs, move |cs| {
            if !math_words_contiguous(cs, &word_ranges) {
                return None;
            }
            let args = hole_indices
                .iter()
                .map(|&idx| cs[idx].as_value().as_expr())
                .collect();
            Some(ParseVal::StructAppExpr(StructApplication {
                phrase: item_c.clone(),
                arguments: args,
            }))
        });
    }

    // --- 1.5 Expressions ---
    let expr_base = g.new_nonterminal("ExprBase");
    let expr_tuple = g.new_nonterminal("ExprTuple");
    let exprs2 = g.new_nonterminal("Exprs2");

    // exprs & exprs2
    g.add_production(nts.exprs, vec![Symbol::NonTerminal(nts.expr)], |cs| {
        ParseVal::Exprs(vec![cs[0].as_value().as_expr()])
    });
    g.add_production(
        nts.exprs,
        vec![
            Symbol::NonTerminal(nts.exprs),
            sym(","),
            Symbol::NonTerminal(nts.expr),
        ],
        |cs| {
            let mut es = cs[0].as_value().as_exprs();
            es.push(cs[2].as_value().as_expr());
            ParseVal::Exprs(es)
        },
    );
    g.add_production(
        exprs2,
        vec![
            Symbol::NonTerminal(nts.expr),
            sym(","),
            Symbol::NonTerminal(nts.exprs),
        ],
        |cs| {
            let mut es = vec![cs[0].as_value().as_expr()];
            es.extend(cs[2].as_value().as_exprs());
            ParseVal::Exprs(es)
        },
    );
    g.add_production(
        expr_tuple,
        vec![
            tok_eq(Token::ParenL),
            Symbol::NonTerminal(exprs2),
            tok_eq(Token::ParenR),
        ],
        |cs| {
            let loc = cs[0].as_token().location.clone();
            ParseVal::Expr(make_tuple(loc, cs[1].as_value().as_exprs()))
        },
    );

    // 1. Var
    g.add_production(expr_base, vec![Symbol::NonTerminal(nts.var_sym)], |cs| {
        ParseVal::Expr(Expr::Var(cs[0].as_value().as_var()))
    });

    // 2. NaturalNumeral
    g.add_production(expr_base, vec![int_tok()], |cs| {
        let lt = cs[0].as_token();
        let Token::Integer(n) = lt.value else {
            unreachable!()
        };
        ParseVal::Expr(Expr::NaturalNumeral(lt.location.clone(), n))
    });

    // 3. OpaqueInteger: `\opaqueInteger{[-]n}` covering full signed i128 [-2^127, 2^127-1].
    g.add_production(
        expr_base,
        vec![
            cmd("opaqueInteger"),
            tok_eq(Token::InvisibleBraceL),
            opaque_i128_nonneg_tok(),
            tok_eq(Token::InvisibleBraceR),
        ],
        |cs| {
            let loc = cs[0].as_token().location.clone();
            let Token::Integer(n) = cs[2].as_token().value else {
                unreachable!()
            };
            ParseVal::Expr(Expr::OpaqueInteger(loc, OpaqueInt(n as i128)))
        },
    );
    g.add_production(
        expr_base,
        vec![
            cmd("opaqueInteger"),
            tok_eq(Token::InvisibleBraceL),
            sym("-"),
            opaque_i128_neg_mag_tok(),
            tok_eq(Token::InvisibleBraceR),
        ],
        |cs| {
            let loc = cs[0].as_token().location.clone();
            let Token::Integer(n) = cs[3].as_token().value else {
                unreachable!()
            };
            let signed = if n == (1u128 << 127) {
                i128::MIN
            } else {
                -(n as i128)
            };
            ParseVal::Expr(Expr::OpaqueInteger(loc, OpaqueInt(signed)))
        },
    );

    // 4. TypedConstant (reserved core commands cannot be shadowed)
    for (tok, ty, _) in &lexicon.typed_constants {
        if matches!(tok, Token::Command(c) if is_reserved_core_command(c)) {
            continue;
        }
        let t_c = tok.clone();
        let ty_c = ty.clone();
        g.add_production(expr_base, vec![tok_eq(tok.clone())], move |cs| {
            ParseVal::Expr(Expr::TypedConstant(
                cs[0].as_token().location.clone(),
                t_c.clone(),
                ty_c.clone(),
            ))
        });
    }

    // The mathematical operator also remains explicitly accessible as the
    // head of \Apply, without accepting a bare binder in ordinary expressions.
    let apply_head = g.new_nonterminal("ApplyHead");
    g.add_passthrough(apply_head, vec![Symbol::NonTerminal(nts.typed_expr)], 0);

    // Lower at the grammar boundary. In particular no variable is in scope
    // while reading the domain, and no TeX/string substitution is involved.
    for (spec, ty) in &lexicon.bindings {
        if !spec.valid_for(ty) {
            continue;
        }
        let bare = Token::Command(spec.command.clone());
        let bare_ty = ty.clone();
        g.add_production(apply_head, vec![tok_eq(bare.clone())], move |cs| {
            ParseVal::TypedExpr(TypedExpression::Expr(Box::new(Expr::TypedConstant(
                cs[0].as_token().location.clone(),
                bare.clone(),
                bare_ty.clone(),
            ))))
        });
        let token = Token::Command(spec.command.clone());
        let mut rhs = vec![tok_eq(token.clone())];
        for slot in 1..=spec.arity {
            let nt = if slot == spec.slot {
                nts.var_sym
            } else if slot == spec.arity {
                nts.typed_expr
            } else {
                nts.expr
            };
            rhs.extend([
                tok_eq(Token::InvisibleBraceL),
                Symbol::NonTerminal(nt),
                tok_eq(Token::InvisibleBraceR),
            ]);
        }
        let spec = spec.clone();
        let ty = ty.clone();
        g.add_production(expr_base, rhs, move |cs| {
            let loc = cs[0].as_token().location.clone();
            let head = TypedExpression::Expr(Box::new(Expr::TypedConstant(
                loc.clone(),
                token.clone(),
                ty.clone(),
            )));
            let mut args = Vec::with_capacity(spec.arity - 1);
            for slot in 1..spec.arity {
                if slot != spec.slot {
                    args.push(TypedExpression::Expr(Box::new(
                        cs[3 * slot - 1].as_value().as_expr(),
                    )));
                }
            }
            let index = cs[3 * spec.slot - 1].as_value().as_var();
            let body = cs[3 * spec.arity - 1].as_value().as_typed_expr();
            args.push(TypedExpression::Expr(Box::new(Expr::Lambda(
                loc.clone(),
                vec![index],
                ConcreteType::Set,
                Box::new(body),
            ))));
            let mut call = lower_higher_application(loc, head, args);
            if let Expr::HigherApply(_, _, _, source) = &mut call {
                *source = Some(Box::new(spec.clone()));
            }
            ParseVal::Expr(call)
        });
    }

    // 5. HigherApply: `\Apply{typedExpr}{higher_app_args}`
    g.add_production(
        expr_base,
        vec![
            cmd("Apply"),
            tok_eq(Token::InvisibleBraceL),
            Symbol::NonTerminal(apply_head),
            tok_eq(Token::InvisibleBraceR),
            tok_eq(Token::InvisibleBraceL),
            Symbol::NonTerminal(nts.higher_app_args),
            tok_eq(Token::InvisibleBraceR),
        ],
        |cs| {
            let loc = cs[0].as_token().location.clone();
            let head = cs[2].as_value().as_typed_expr();
            let args = cs[5].as_value().as_typed_exprs();
            ParseVal::Expr(lower_higher_application(loc, head, args))
        },
    );

    // 6. Lambda: `\fun{var_list : concrete_type}{typed_expr}`
    g.add_production(
        expr_base,
        vec![
            cmd("fun"),
            tok_eq(Token::InvisibleBraceL),
            Symbol::NonTerminal(nts.var_list),
            sym(":"),
            Symbol::NonTerminal(nts.concrete_type),
            tok_eq(Token::InvisibleBraceR),
            tok_eq(Token::InvisibleBraceL),
            Symbol::NonTerminal(nts.typed_expr),
            tok_eq(Token::InvisibleBraceR),
        ],
        |cs| {
            ParseVal::Expr(Expr::Lambda(
                cs[0].as_token().location.clone(),
                cs[2].as_value().as_vars(),
                cs[4].as_value().as_type(),
                Box::new(cs[7].as_value().as_typed_expr()),
            ))
        },
    );

    // 7. Select: `\Select [ "[" concreteType "]" ] { typedExpr }`
    let opt_select_ty = g.new_nonterminal("OptSelectTy");
    g.add_production(opt_select_ty, vec![], |_| ParseVal::OptType(None));
    g.add_production(
        opt_select_ty,
        vec![
            tok_eq(Token::BracketL),
            Symbol::NonTerminal(nts.concrete_type),
            tok_eq(Token::BracketR),
        ],
        |cs| ParseVal::OptType(Some(cs[1].as_value().as_type())),
    );
    g.add_production(
        expr_base,
        vec![
            cmd("Select"),
            Symbol::NonTerminal(opt_select_ty),
            tok_eq(Token::InvisibleBraceL),
            Symbol::NonTerminal(nts.typed_expr),
            tok_eq(Token::InvisibleBraceR),
        ],
        |cs| {
            ParseVal::Expr(Expr::Select(
                cs[0].as_token().location.clone(),
                cs[1].as_value().as_opt_type(),
                Box::new(cs[3].as_value().as_typed_expr()),
            ))
        },
    );

    // 8. StructAggregate: `\structure [ "[" struct_app_expr "]" ] { entries }`
    let struct_entry = g.new_nonterminal("StructEntry");
    let struct_entries_ne = g.new_nonterminal("StructEntriesNe");
    let struct_entries = g.new_nonterminal("StructEntries");
    g.add_production(
        struct_entry,
        vec![any_cmd_tok(), sym("="), Symbol::NonTerminal(nts.expr)],
        |cs| {
            let lt = cs[0].as_token();
            let Token::Command(name) = &lt.value else {
                unreachable!()
            };
            ParseVal::StructEntry(StructAggregateEntry::Named {
                location: lt.location.clone(),
                symbol: StructSymbol(name.clone()),
                value: cs[2].as_value().as_expr(),
            })
        },
    );
    g.add_production(struct_entry, vec![Symbol::NonTerminal(nts.expr)], |cs| {
        ParseVal::StructEntry(StructAggregateEntry::Positional(cs[0].as_value().as_expr()))
    });
    g.add_production(
        struct_entries_ne,
        vec![Symbol::NonTerminal(struct_entry)],
        |cs| match cs[0].as_value() {
            ParseVal::StructEntry(e) => ParseVal::StructEntries(vec![e.clone()]),
            _ => unreachable!(),
        },
    );
    g.add_production(
        struct_entries_ne,
        vec![
            Symbol::NonTerminal(struct_entries_ne),
            sym(","),
            Symbol::NonTerminal(struct_entry),
        ],
        |cs| {
            let mut es = cs[0].as_value().as_struct_entries();
            if let ParseVal::StructEntry(e) = cs[2].as_value() {
                es.push(e.clone());
            }
            ParseVal::StructEntries(es)
        },
    );
    g.add_production(struct_entries, vec![], |_| {
        ParseVal::StructEntries(Vec::new())
    });
    g.add_production(
        struct_entries,
        vec![Symbol::NonTerminal(struct_entries_ne)],
        |cs| cs[0].as_value().clone(),
    );
    g.add_production(
        expr_base,
        vec![
            cmd("structure"),
            tok_eq(Token::InvisibleBraceL),
            Symbol::NonTerminal(struct_entries),
            tok_eq(Token::InvisibleBraceR),
        ],
        |cs| {
            ParseVal::Expr(Expr::StructAggregate(
                cs[0].as_token().location.clone(),
                None,
                cs[2].as_value().as_struct_entries(),
            ))
        },
    );
    g.add_production(
        expr_base,
        vec![
            cmd("structure"),
            tok_eq(Token::BracketL),
            Symbol::NonTerminal(nts.struct_app_expr),
            tok_eq(Token::BracketR),
            tok_eq(Token::InvisibleBraceL),
            Symbol::NonTerminal(struct_entries),
            tok_eq(Token::InvisibleBraceR),
        ],
        |cs| {
            ParseVal::Expr(Expr::StructAggregate(
                cs[0].as_token().location.clone(),
                Some(cs[2].as_value().as_struct_app_expr()),
                cs[5].as_value().as_struct_entries(),
            ))
        },
    );

    // 9. StructReduct: `\reduct "[" struct_app_expr "]" { expr }`
    g.add_production(
        expr_base,
        vec![
            cmd("reduct"),
            tok_eq(Token::BracketL),
            Symbol::NonTerminal(nts.struct_app_expr),
            tok_eq(Token::BracketR),
            tok_eq(Token::InvisibleBraceL),
            Symbol::NonTerminal(nts.expr),
            tok_eq(Token::InvisibleBraceR),
        ],
        |cs| {
            ParseVal::Expr(Expr::StructReduct(
                cs[0].as_token().location.clone(),
                cs[2].as_value().as_struct_app_expr(),
                Box::new(cs[5].as_value().as_expr()),
            ))
        },
    );

    // 10. StructOp: `\cmd [ "[" expr "]" ]`
    for sfun in &lexicon.struct_funs {
        if is_reserved_core_command(&sfun.0) {
            continue;
        }
        let sf1 = sfun.clone();
        g.add_production(
            expr_base,
            vec![tok_eq(Token::Command(sfun.0.clone()))],
            move |cs| {
                ParseVal::Expr(Expr::StructOp(
                    cs[0].as_token().location.clone(),
                    sf1.clone(),
                    None,
                ))
            },
        );
        let sf2 = sfun.clone();
        g.add_production(
            expr_base,
            vec![
                tok_eq(Token::Command(sfun.0.clone())),
                tok_eq(Token::BracketL),
                Symbol::NonTerminal(nts.expr),
                tok_eq(Token::BracketR),
            ],
            move |cs| {
                ParseVal::Expr(Expr::StructOp(
                    cs[0].as_token().location.clone(),
                    sf2.clone(),
                    Some(Box::new(cs[2].as_value().as_expr())),
                ))
            },
        );
    }

    // 11 & 12. Paren & Tuple
    g.add_production(
        expr_base,
        vec![
            tok_eq(Token::ParenL),
            Symbol::NonTerminal(nts.expr),
            tok_eq(Token::ParenR),
        ],
        |cs| cs[1].as_value().clone(),
    );
    g.add_production(expr_base, vec![Symbol::NonTerminal(expr_tuple)], |cs| {
        cs[0].as_value().clone()
    });

    // 13, 14, 15. Comprehension / Replacement / FiniteSet
    let compr_stmt = g.new_nonterminal("ComprStmt");
    g.add_production(compr_stmt, vec![Symbol::NonTerminal(nts.formula)], |cs| {
        ParseVal::Stmt(Stmt::Formula(cs[0].as_value().as_formula()))
    });
    g.add_production(
        compr_stmt,
        vec![
            begin_env("text"),
            Symbol::NonTerminal(nts.stmt),
            end_env("text"),
        ],
        |cs| cs[1].as_value().clone(),
    );

    // 13. Sep: `\{ var \in expr | compr_stmt \}`
    g.add_production(
        expr_base,
        vec![
            tok_eq(Token::VisibleBraceL),
            Symbol::NonTerminal(nts.var_sym),
            cmd("in"),
            Symbol::NonTerminal(nts.expr),
            Symbol::NonTerminal(pipe),
            Symbol::NonTerminal(compr_stmt),
            tok_eq(Token::VisibleBraceR),
        ],
        |cs| {
            ParseVal::Expr(Expr::Sep(
                cs[0].as_token().location.clone(),
                cs[1].as_value().as_var(),
                Box::new(cs[3].as_value().as_expr()),
                Box::new(cs[5].as_value().as_stmt()),
            ))
        },
    );

    // 14a. ReplaceFun: `\{ expr | replace_bounds [| compr_stmt] \}`
    let replace_bounds = g.new_nonterminal("ReplaceBounds");
    g.add_production(
        replace_bounds,
        vec![
            Symbol::NonTerminal(nts.var_sym),
            cmd("in"),
            Symbol::NonTerminal(nts.expr),
        ],
        |cs| {
            ParseVal::ReplaceBounds(vec![(
                cs[0].as_value().as_var(),
                cs[2].as_value().as_expr(),
            )])
        },
    );
    g.add_production(
        replace_bounds,
        vec![
            Symbol::NonTerminal(replace_bounds),
            sym(","),
            Symbol::NonTerminal(nts.var_sym),
            cmd("in"),
            Symbol::NonTerminal(nts.expr),
        ],
        |cs| {
            let mut bs = cs[0].as_value().as_replace_bounds();
            bs.push((cs[2].as_value().as_var(), cs[4].as_value().as_expr()));
            ParseVal::ReplaceBounds(bs)
        },
    );
    g.add_production(
        expr_base,
        vec![
            tok_eq(Token::VisibleBraceL),
            Symbol::NonTerminal(nts.expr),
            Symbol::NonTerminal(pipe),
            Symbol::NonTerminal(replace_bounds),
            tok_eq(Token::VisibleBraceR),
        ],
        |cs| {
            ParseVal::Expr(Expr::Replace(
                cs[0].as_token().location.clone(),
                Box::new(cs[1].as_value().as_expr()),
                cs[3].as_value().as_replace_bounds(),
                None,
            ))
        },
    );
    g.add_production(
        expr_base,
        vec![
            tok_eq(Token::VisibleBraceL),
            Symbol::NonTerminal(nts.expr),
            Symbol::NonTerminal(pipe),
            Symbol::NonTerminal(replace_bounds),
            Symbol::NonTerminal(pipe),
            Symbol::NonTerminal(compr_stmt),
            tok_eq(Token::VisibleBraceR),
        ],
        |cs| {
            ParseVal::Expr(Expr::Replace(
                cs[0].as_token().location.clone(),
                Box::new(cs[1].as_value().as_expr()),
                cs[3].as_value().as_replace_bounds(),
                Some(Box::new(cs[5].as_value().as_stmt())),
            ))
        },
    );

    // 14b. ReplacePred: `\{ y | \exists x \in E . F \}` or text variant
    g.add_production(
        expr_base,
        vec![
            tok_eq(Token::VisibleBraceL),
            Symbol::NonTerminal(nts.var_sym),
            Symbol::NonTerminal(pipe),
            cmd("exists"),
            Symbol::NonTerminal(nts.var_sym),
            cmd("in"),
            Symbol::NonTerminal(nts.expr),
            sym("."),
            Symbol::NonTerminal(nts.formula),
            tok_eq(Token::VisibleBraceR),
        ],
        |cs| {
            ParseVal::Expr(Expr::ReplacePred(
                cs[0].as_token().location.clone(),
                cs[1].as_value().as_var(),
                cs[4].as_value().as_var(),
                Box::new(cs[6].as_value().as_expr()),
                Box::new(Stmt::Formula(cs[8].as_value().as_formula())),
            ))
        },
    );
    g.add_production(
        expr_base,
        vec![
            tok_eq(Token::VisibleBraceL),
            Symbol::NonTerminal(nts.var_sym),
            Symbol::NonTerminal(pipe),
            begin_env("text"),
            word("there"),
            word("exists"),
            begin_env("math"),
            Symbol::NonTerminal(nts.var_sym),
            cmd("in"),
            Symbol::NonTerminal(nts.expr),
            end_env("math"),
            Symbol::NonTerminal(nts.such_that_kw),
            Symbol::NonTerminal(nts.stmt),
            end_env("text"),
            tok_eq(Token::VisibleBraceR),
        ],
        |cs| {
            ParseVal::Expr(Expr::ReplacePred(
                cs[0].as_token().location.clone(),
                cs[1].as_value().as_var(),
                cs[7].as_value().as_var(),
                Box::new(cs[9].as_value().as_expr()),
                Box::new(cs[12].as_value().as_stmt()),
            ))
        },
    );

    // 15. FiniteSet: `\{ exprs \}`
    g.add_production(
        expr_base,
        vec![
            tok_eq(Token::VisibleBraceL),
            Symbol::NonTerminal(nts.exprs),
            tok_eq(Token::VisibleBraceR),
        ],
        |cs| {
            ParseVal::Expr(Expr::FiniteSet(
                cs[0].as_token().location.clone(),
                cs[1].as_value().as_exprs(),
            ))
        },
    );

    // exprApp: `exprBase ( "(" expr ")" | exprTuple )`
    let expr_atom = g.new_nonterminal("ExprAtom");
    g.add_passthrough(expr_atom, vec![Symbol::NonTerminal(expr_base)], 0);
    let apply = lexicon.binary_command_marker("apply");
    g.add_production(
        expr_atom,
        vec![
            Symbol::NonTerminal(expr_base),
            tok_eq(Token::ParenL),
            Symbol::NonTerminal(nts.expr),
            tok_eq(Token::ParenR),
        ],
        move |cs| {
            let loc = cs[1].as_token().location.clone();
            ParseVal::Expr(make_apply_expr(
                loc,
                &apply,
                cs[0].as_value().as_expr(),
                cs[2].as_value().as_expr(),
            ))
        },
    );
    let apply = lexicon.binary_command_marker("apply");
    g.add_production(
        expr_atom,
        vec![
            Symbol::NonTerminal(expr_base),
            Symbol::NonTerminal(expr_tuple),
        ],
        move |cs| {
            let loc = first_loc(cs);
            ParseVal::Expr(make_apply_expr(
                loc,
                &apply,
                cs[0].as_value().as_expr(),
                cs[1].as_value().as_expr(),
            ))
        },
    );

    // Closed (delimiter-bounded) mixfix operators — e.g. `\emptyset`, `\pow{x}`,
    // and user braced commands — have neither a leading nor a trailing operand
    // hole, so they cannot conflict with infix/prefix/postfix associativity at
    // any level and are always valid operands of every precedence level
    // (including default level-9 `NonAssoc` infix operators).
    let closed_expr = g.new_nonterminal("ExprClosed");
    g.add_passthrough(closed_expr, vec![Symbol::NonTerminal(expr_atom)], 0);

    // Mixfix hierarchy (loosest 0 -> tightest 9 -> closed_expr -> expr_atom)
    let mut level_nts: Vec<NonTerminal> = Vec::with_capacity(lexicon.mixfix_table.len() + 1);
    for lvl in 0..lexicon.mixfix_table.len() {
        level_nts.push(g.new_nonterminal(format!("ExprLvl{lvl}")));
    }
    level_nts.push(closed_expr);

    let ordinary_expr = level_nts[0];
    for (lvl, table) in lexicon.mixfix_table.iter().enumerate() {
        let same = level_nts[lvl];
        let next = level_nts[lvl + 1];
        g.add_passthrough(same, vec![Symbol::NonTerminal(next)], 0);

        // Mirror Haskell `Felix/Syntax/Mixfix.hs:129-162`: all operators at precedence
        // level `lvl` share the single `same` nonterminal (`LeftAssoc`: `(same, next)`,
        // `RightAssoc`: `(next, same)`, `NonAssoc`: `(same, same)` so `a opN b opN c`
        // fails as ambiguous while `a opL b opN c` parses uniquely as `(a opL b) opN c`).
        for item in table.values() {
            if is_reserved_mixfix_pattern(&item.pattern) {
                continue;
            }
            let parts = &item.pattern.0;
            let starts_hole = parts.first() == Some(&None);
            let ends_hole = parts.last() == Some(&None);
            if !starts_hole && !ends_hole {
                add_mixfix_production(
                    g,
                    closed_expr,
                    closed_expr,
                    closed_expr,
                    ordinary_expr,
                    item,
                );
            } else {
                let left_nt = if item.assoc == Associativity::RightAssoc {
                    next
                } else {
                    same
                };
                let right_nt = if item.assoc == Associativity::LeftAssoc {
                    next
                } else {
                    same
                };
                add_mixfix_production(g, same, left_nt, right_nt, ordinary_expr, item);
            }
        }
    }

    // exprStructReconstruction: `schema based on ordinaryExpr [with \cmd = ordinaryExpr (and \cmd = ordinaryExpr)*]`
    let recon_entry = g.new_nonterminal("ReconEntry");
    let recon_entries = g.new_nonterminal("ReconEntries");
    g.add_production(
        recon_entry,
        vec![any_cmd_tok(), sym("="), Symbol::NonTerminal(ordinary_expr)],
        |cs| {
            let lt = cs[0].as_token();
            let Token::Command(name) = &lt.value else {
                unreachable!()
            };
            ParseVal::StructEntry(StructAggregateEntry::Named {
                location: lt.location.clone(),
                symbol: StructSymbol(name.clone()),
                value: cs[2].as_value().as_expr(),
            })
        },
    );
    g.add_production(
        recon_entries,
        vec![Symbol::NonTerminal(recon_entry)],
        |cs| match cs[0].as_value() {
            ParseVal::StructEntry(e) => ParseVal::StructEntries(vec![e.clone()]),
            _ => unreachable!(),
        },
    );
    {
        let mut rhs = vec![Symbol::NonTerminal(recon_entries)];
        let and_r = push_math_prose_word(&mut rhs, "and");
        rhs.push(Symbol::NonTerminal(recon_entry));
        let last_idx = rhs.len() - 1;
        g.add_guarded_production(recon_entries, rhs, move |cs| {
            if !math_words_contiguous(cs, std::slice::from_ref(&and_r)) {
                return None;
            }
            let mut es = cs[0].as_value().as_struct_entries();
            if let ParseVal::StructEntry(e) = cs[last_idx].as_value() {
                es.push(e.clone());
            }
            Some(ParseVal::StructEntries(es))
        });
    }
    {
        let mut rhs = vec![Symbol::NonTerminal(nts.struct_app_expr)];
        let r_based = push_math_prose_word(&mut rhs, "based");
        let r_on = push_math_prose_word(&mut rhs, "on");
        let base_idx = rhs.len();
        rhs.push(Symbol::NonTerminal(ordinary_expr));
        g.add_guarded_production(nts.expr, rhs, move |cs| {
            if !math_words_contiguous(cs, &[r_based.clone(), r_on.clone()]) {
                return None;
            }
            Some(ParseVal::Expr(Expr::StructReconstruction(
                first_loc(cs),
                cs[0].as_value().as_struct_app_expr(),
                Box::new(cs[base_idx].as_value().as_expr()),
                Vec::new(),
            )))
        });
    }
    {
        let mut rhs = vec![Symbol::NonTerminal(nts.struct_app_expr)];
        let r_based = push_math_prose_word(&mut rhs, "based");
        let r_on = push_math_prose_word(&mut rhs, "on");
        let base_idx = rhs.len();
        rhs.push(Symbol::NonTerminal(ordinary_expr));
        let r_with = push_math_prose_word(&mut rhs, "with");
        let entries_idx = rhs.len();
        rhs.push(Symbol::NonTerminal(recon_entries));
        g.add_guarded_production(nts.expr, rhs, move |cs| {
            if !math_words_contiguous(cs, &[r_based.clone(), r_on.clone(), r_with.clone()]) {
                return None;
            }
            Some(ParseVal::Expr(Expr::StructReconstruction(
                first_loc(cs),
                cs[0].as_value().as_struct_app_expr(),
                Box::new(cs[base_idx].as_value().as_expr()),
                cs[entries_idx].as_value().as_struct_entries(),
            )))
        });
    }
    g.add_passthrough(nts.expr, vec![Symbol::NonTerminal(ordinary_expr)], 0);

    // --- 1.6 Relations, Bounds, Chains ---
    g.add_production(nts.rel_sign, vec![], |_| ParseVal::Sign(Sign::Positive));
    g.add_production(nts.rel_sign, vec![cmd("not")], |_| {
        ParseVal::Sign(Sign::Negative)
    });

    for rel in &lexicon.relation_symbols {
        let mut rhs = vec![tok_eq(rel.token.clone())];
        let mut arg_indices = Vec::new();
        for _ in 0..rel.parameter_arity {
            rhs.push(tok_eq(Token::InvisibleBraceL));
            arg_indices.push(rhs.len());
            rhs.push(Symbol::NonTerminal(nts.expr));
            rhs.push(tok_eq(Token::InvisibleBraceR));
        }
        let rel_c = rel.clone();
        let arg_indices_c = arg_indices.clone();
        g.add_production(nts.named_relation, rhs.clone(), move |cs| {
            let loc = cs[0].as_token().location.clone();
            let args = arg_indices_c
                .iter()
                .map(|&idx| cs[idx].as_value().as_expr())
                .collect();
            ParseVal::RelOnly(Relation::Symbol(loc, rel_c.clone(), args))
        });

        let is_in_or_eq = matches!(&rel.token, Token::Command(c) if c == "in")
            || matches!(&rel.token, Token::Symbol(s) if s == "=");
        if !is_in_or_eq {
            let rel_c2 = rel.clone();
            g.add_production(nts.let_named_relation, rhs, move |cs| {
                let loc = cs[0].as_token().location.clone();
                let args = arg_indices
                    .iter()
                    .map(|&idx| cs[idx].as_value().as_expr())
                    .collect();
                ParseVal::RelOnly(Relation::Symbol(loc, rel_c2.clone(), args))
            });
        }
    }

    g.add_production(
        nts.relation,
        vec![Symbol::NonTerminal(nts.named_relation)],
        |cs| cs[0].as_value().clone(),
    );
    g.add_production(
        nts.relation,
        vec![
            cmd("mathrel"),
            tok_eq(Token::InvisibleBraceL),
            Symbol::NonTerminal(nts.expr),
            tok_eq(Token::InvisibleBraceR),
        ],
        |cs| {
            ParseVal::RelOnly(Relation::Expr(
                cs[0].as_token().location.clone(),
                Box::new(cs[2].as_value().as_expr()),
            ))
        },
    );

    g.add_production(
        nts.signed_rel,
        vec![
            Symbol::NonTerminal(nts.rel_sign),
            Symbol::NonTerminal(nts.relation),
        ],
        |cs| ParseVal::Rel(cs[0].as_value().as_sign(), cs[1].as_value().as_rel_only()),
    );

    // Bound
    g.add_production(nts.bound, vec![], |_| ParseVal::Bound(Bound::Unbounded));
    g.add_production(
        nts.bound,
        vec![
            Symbol::NonTerminal(nts.signed_rel),
            Symbol::NonTerminal(nts.expr),
        ],
        |cs| {
            let (sign, rel) = cs[0].as_value().as_rel();
            let loc = match &rel {
                Relation::Symbol(l, _, _) | Relation::Expr(l, _) => l.clone(),
            };
            ParseVal::Bound(Bound::Bounded {
                location: loc,
                sign,
                relation: rel,
                target: Box::new(cs[1].as_value().as_expr()),
            })
        },
    );

    // Chain (right-recursive)
    let chain = g.new_nonterminal("Chain");
    g.add_production(
        chain,
        vec![
            Symbol::NonTerminal(nts.exprs),
            Symbol::NonTerminal(nts.signed_rel),
            Symbol::NonTerminal(nts.exprs),
        ],
        |cs| {
            let (sign, relation) = cs[1].as_value().as_rel();
            ParseVal::Chain(Chain::Base {
                lhs: cs[0].as_value().as_exprs(),
                sign,
                relation,
                rhs: cs[2].as_value().as_exprs(),
            })
        },
    );
    g.add_production(
        chain,
        vec![
            Symbol::NonTerminal(nts.exprs),
            Symbol::NonTerminal(nts.signed_rel),
            Symbol::NonTerminal(chain),
        ],
        |cs| {
            let (sign, relation) = cs[1].as_value().as_rel();
            ParseVal::Chain(Chain::Cons {
                lhs: cs[0].as_value().as_exprs(),
                sign,
                relation,
                rest: Box::new(cs[2].as_value().as_chain()),
            })
        },
    );

    // --- 1.7 Formulas & FormulaStatement ---
    let formula_non_expr_base = g.new_nonterminal("FormulaNonExprBase");
    let formula_base = g.new_nonterminal("FormulaBase");
    let formula_quantified = g.new_nonterminal("FormulaQuantified");

    // Prefix predicates
    for (pred, marker) in &lexicon.prefix_predicates {
        if is_reserved_core_command(&pred.command) {
            continue;
        }
        let mut rhs = vec![tok_eq(Token::Command(pred.command.clone()))];
        let mut arg_indices = Vec::new();
        for _ in 0..pred.arity {
            rhs.push(tok_eq(Token::InvisibleBraceL));
            arg_indices.push(rhs.len());
            rhs.push(Symbol::NonTerminal(nts.expr));
            rhs.push(tok_eq(Token::InvisibleBraceR));
        }
        let pred_c = pred.clone();
        let marker_c = marker.clone();
        g.add_production(formula_non_expr_base, rhs, move |cs| {
            let loc = cs[0].as_token().location.clone();
            let args = arg_indices
                .iter()
                .map(|&idx| cs[idx].as_value().as_expr())
                .collect();
            ParseVal::Formula(Formula::Predicate(
                loc,
                pred_c.clone(),
                marker_c.clone(),
                args,
            ))
        });
    }

    // SetMap: `e : A \to B`
    let funs = lexicon.binary_command_marker("funs");
    g.add_production(
        formula_non_expr_base,
        vec![
            Symbol::NonTerminal(nts.expr),
            sym(":"),
            Symbol::NonTerminal(nts.expr),
            cmd("to"),
            Symbol::NonTerminal(nts.expr),
        ],
        move |cs| {
            ParseVal::Formula(Formula::SetMap(
                cs[1].as_token().location.clone(),
                funs.clone(),
                Box::new(cs[0].as_value().as_expr()),
                Box::new(cs[2].as_value().as_expr()),
                Box::new(cs[4].as_value().as_expr()),
            ))
        },
    );
    // Chain
    g.add_production(
        formula_non_expr_base,
        vec![Symbol::NonTerminal(chain)],
        |cs| ParseVal::Formula(Formula::Chain(cs[0].as_value().as_chain())),
    );
    // Bottom / Top / Paren
    g.add_production(formula_non_expr_base, vec![cmd("bot")], |cs| {
        ParseVal::Formula(Formula::Constant(
            cs[0].as_token().location.clone(),
            PropositionalConstant::Bottom,
        ))
    });
    g.add_production(formula_non_expr_base, vec![cmd("top")], |cs| {
        ParseVal::Formula(Formula::Constant(
            cs[0].as_token().location.clone(),
            PropositionalConstant::Top,
        ))
    });
    g.add_production(
        formula_non_expr_base,
        vec![
            tok_eq(Token::ParenL),
            Symbol::NonTerminal(nts.formula),
            tok_eq(Token::ParenR),
        ],
        |cs| cs[1].as_value().clone(),
    );

    // formula_base = formula_non_expr_base | expr
    g.add_production(
        formula_base,
        vec![Symbol::NonTerminal(formula_non_expr_base)],
        |cs| cs[0].as_value().clone(),
    );
    g.add_production(formula_base, vec![Symbol::NonTerminal(nts.expr)], |cs| {
        ParseVal::Formula(Formula::Expression(Box::new(cs[0].as_value().as_expr())))
    });

    // Quantifiers (outermost)
    for (q_cmd, quant) in [
        ("forall", Quantifier::Universally),
        ("exists", Quantifier::Existentially),
    ] {
        g.add_production(
            formula_quantified,
            vec![
                cmd(q_cmd),
                Symbol::NonTerminal(nts.var_list),
                sym(":"),
                Symbol::NonTerminal(nts.concrete_type),
                sym("."),
                Symbol::NonTerminal(nts.formula),
            ],
            move |cs| {
                ParseVal::Formula(Formula::TypedQuantified(
                    cs[0].as_token().location.clone(),
                    quant,
                    cs[1].as_value().as_vars(),
                    cs[3].as_value().as_type(),
                    Box::new(cs[5].as_value().as_formula()),
                ))
            },
        );
        g.add_production(
            formula_quantified,
            vec![
                cmd(q_cmd),
                Symbol::NonTerminal(nts.var_list),
                Symbol::NonTerminal(nts.bound),
                sym("."),
                Symbol::NonTerminal(nts.formula),
            ],
            move |cs| {
                ParseVal::Formula(Formula::Quantified(
                    cs[0].as_token().location.clone(),
                    quant,
                    cs[1].as_value().as_vars(),
                    cs[2].as_value().as_bound(),
                    Box::new(cs[4].as_value().as_formula()),
                ))
            },
        );
    }

    // Connectives: build BOTH `formula_conn` and `formula_connected` (has >= 1 connective)
    let (formula_conn, formula_connected) =
        build_connective_levels(g, lexicon, formula_base, "Formula");

    g.add_production(
        nts.formula,
        vec![Symbol::NonTerminal(formula_quantified)],
        |cs| cs[0].as_value().clone(),
    );
    g.add_production(nts.formula, vec![Symbol::NonTerminal(formula_conn)], |cs| {
        cs[0].as_value().clone()
    });

    // formula_statement excludes bare `Formula::Expression`!
    g.add_production(
        nts.formula_statement,
        vec![Symbol::NonTerminal(formula_quantified)],
        |cs| cs[0].as_value().clone(),
    );
    g.add_production(
        nts.formula_statement,
        vec![Symbol::NonTerminal(formula_connected)],
        |cs| cs[0].as_value().clone(),
    );
    g.add_production(
        nts.formula_statement,
        vec![Symbol::NonTerminal(formula_non_expr_base)],
        |cs| cs[0].as_value().clone(),
    );

    // typed_expr = formula (maps Formula::Expression to TypedExpression::Expr)
    g.add_production(
        nts.typed_expr,
        vec![Symbol::NonTerminal(nts.formula)],
        |cs| ParseVal::TypedExpr(formula_to_typed_expr(cs[0].as_value().as_formula())),
    );

    // --- Higher-application arguments (comma-free chains) ---
    let app_chain = g.new_nonterminal("AppChain");
    g.add_production(
        app_chain,
        vec![
            Symbol::NonTerminal(nts.expr),
            Symbol::NonTerminal(nts.signed_rel),
            Symbol::NonTerminal(nts.expr),
        ],
        |cs| {
            let (sign, relation) = cs[1].as_value().as_rel();
            ParseVal::Chain(Chain::Base {
                lhs: vec![cs[0].as_value().as_expr()],
                sign,
                relation,
                rhs: vec![cs[2].as_value().as_expr()],
            })
        },
    );
    g.add_production(
        app_chain,
        vec![
            Symbol::NonTerminal(nts.expr),
            Symbol::NonTerminal(nts.signed_rel),
            Symbol::NonTerminal(app_chain),
        ],
        |cs| {
            let (sign, relation) = cs[1].as_value().as_rel();
            ParseVal::Chain(Chain::Cons {
                lhs: vec![cs[0].as_value().as_expr()],
                sign,
                relation,
                rest: Box::new(cs[2].as_value().as_chain()),
            })
        },
    );

    let app_formula_base = g.new_nonterminal("AppFormulaBase");
    let app_formula = g.new_nonterminal("AppFormula");
    for (pred, marker) in &lexicon.prefix_predicates {
        if is_reserved_core_command(&pred.command) {
            continue;
        }
        let mut rhs = vec![tok_eq(Token::Command(pred.command.clone()))];
        let mut arg_indices = Vec::new();
        for _ in 0..pred.arity {
            rhs.push(tok_eq(Token::InvisibleBraceL));
            arg_indices.push(rhs.len());
            rhs.push(Symbol::NonTerminal(nts.expr));
            rhs.push(tok_eq(Token::InvisibleBraceR));
        }
        let pred_c = pred.clone();
        let marker_c = marker.clone();
        g.add_production(app_formula_base, rhs, move |cs| {
            let loc = cs[0].as_token().location.clone();
            let args = arg_indices
                .iter()
                .map(|&idx| cs[idx].as_value().as_expr())
                .collect();
            ParseVal::Formula(Formula::Predicate(
                loc,
                pred_c.clone(),
                marker_c.clone(),
                args,
            ))
        });
    }
    g.add_production(
        app_formula_base,
        vec![Symbol::NonTerminal(nts.expr)],
        |cs| ParseVal::Formula(Formula::Expression(Box::new(cs[0].as_value().as_expr()))),
    );
    g.add_production(
        app_formula_base,
        vec![Symbol::NonTerminal(app_chain)],
        |cs| ParseVal::Formula(Formula::Chain(cs[0].as_value().as_chain())),
    );
    let funs = lexicon.binary_command_marker("funs");
    g.add_production(
        app_formula_base,
        vec![
            Symbol::NonTerminal(nts.expr),
            sym(":"),
            Symbol::NonTerminal(nts.expr),
            cmd("to"),
            Symbol::NonTerminal(nts.expr),
        ],
        move |cs| {
            ParseVal::Formula(Formula::SetMap(
                cs[1].as_token().location.clone(),
                funs.clone(),
                Box::new(cs[0].as_value().as_expr()),
                Box::new(cs[2].as_value().as_expr()),
                Box::new(cs[4].as_value().as_expr()),
            ))
        },
    );
    g.add_production(app_formula_base, vec![cmd("bot")], |cs| {
        ParseVal::Formula(Formula::Constant(
            cs[0].as_token().location.clone(),
            PropositionalConstant::Bottom,
        ))
    });
    g.add_production(app_formula_base, vec![cmd("top")], |cs| {
        ParseVal::Formula(Formula::Constant(
            cs[0].as_token().location.clone(),
            PropositionalConstant::Top,
        ))
    });
    g.add_production(
        app_formula_base,
        vec![
            tok_eq(Token::ParenL),
            Symbol::NonTerminal(nts.formula),
            tok_eq(Token::ParenR),
        ],
        |cs| cs[1].as_value().clone(),
    );
    let (app_conn, _) = build_connective_levels(g, lexicon, app_formula_base, "AppFormula");
    g.add_production(app_formula, vec![Symbol::NonTerminal(app_conn)], |cs| {
        cs[0].as_value().clone()
    });
    for (q_cmd, quant) in [
        ("forall", Quantifier::Universally),
        ("exists", Quantifier::Existentially),
    ] {
        g.add_production(
            app_formula,
            vec![
                cmd(q_cmd),
                Symbol::NonTerminal(nts.var_list),
                sym(":"),
                Symbol::NonTerminal(nts.concrete_type),
                sym("."),
                Symbol::NonTerminal(app_formula),
            ],
            move |cs| {
                ParseVal::Formula(Formula::TypedQuantified(
                    cs[0].as_token().location.clone(),
                    quant,
                    cs[1].as_value().as_vars(),
                    cs[3].as_value().as_type(),
                    Box::new(cs[5].as_value().as_formula()),
                ))
            },
        );
        g.add_production(
            app_formula,
            vec![
                cmd(q_cmd),
                Symbol::NonTerminal(nts.var_list),
                Symbol::NonTerminal(nts.bound),
                sym("."),
                Symbol::NonTerminal(app_formula),
            ],
            move |cs| {
                ParseVal::Formula(Formula::Quantified(
                    cs[0].as_token().location.clone(),
                    quant,
                    cs[1].as_value().as_vars(),
                    cs[2].as_value().as_bound(),
                    Box::new(cs[4].as_value().as_formula()),
                ))
            },
        );
    }
    g.add_production(
        nts.higher_app_arg,
        vec![Symbol::NonTerminal(app_formula)],
        |cs| ParseVal::TypedExpr(formula_to_typed_expr(cs[0].as_value().as_formula())),
    );
    g.add_production(
        nts.higher_app_args,
        vec![Symbol::NonTerminal(nts.higher_app_arg)],
        |cs| ParseVal::TypedExprs(vec![cs[0].as_value().as_typed_expr()]),
    );
    g.add_production(
        nts.higher_app_args,
        vec![
            Symbol::NonTerminal(nts.higher_app_args),
            sym(","),
            Symbol::NonTerminal(nts.higher_app_arg),
        ],
        |cs| {
            let mut ts = cs[0].as_value().as_typed_exprs();
            ts.push(cs[2].as_value().as_typed_expr());
            ParseVal::TypedExprs(ts)
        },
    );

    // --- SymbolPattern (for op definitions, signatures, constructions, inductives) ---
    // `(x, y)` pair pattern
    g.add_production(
        nts.symbol_pattern,
        vec![
            tok_eq(Token::ParenL),
            Symbol::NonTerminal(nts.var_sym),
            sym(","),
            Symbol::NonTerminal(nts.var_sym),
            tok_eq(Token::ParenR),
        ],
        |cs| {
            ParseVal::SymbolPattern(SymbolPattern {
                symbol: MixfixItem {
                    pattern: Pattern::from_holey(vec![
                        Some(Token::Command("pair".into())),
                        Some(Token::InvisibleBraceL),
                        None,
                        Some(Token::InvisibleBraceR),
                        Some(Token::InvisibleBraceL),
                        None,
                        Some(Token::InvisibleBraceR),
                    ]),
                    marker: Marker::from("pair"),
                    assoc: Associativity::NonAssoc,
                },
                vars: vec![cs[1].as_value().as_var(), cs[3].as_value().as_var()],
            })
        },
    );
    for level in &lexicon.mixfix_table {
        for item in level.values() {
            if is_reserved_mixfix_pattern(&item.pattern) {
                continue;
            }
            let mut rhs = Vec::new();
            let mut hole_indices = Vec::new();
            for part in &item.pattern.0 {
                match part {
                    Some(tok) => rhs.push(tok_eq(tok.clone())),
                    None => {
                        hole_indices.push(rhs.len());
                        rhs.push(Symbol::NonTerminal(nts.var_sym));
                    }
                }
            }
            let item_c = item.clone();
            g.add_production(nts.symbol_pattern, rhs, move |cs| {
                let vars = hole_indices
                    .iter()
                    .map(|&idx| cs[idx].as_value().as_var())
                    .collect();
                ParseVal::SymbolPattern(SymbolPattern {
                    symbol: item_c.clone(),
                    vars,
                })
            });
        }
    }
}

fn build_connective_levels(
    g: &mut GBuilder,
    lexicon: &Lexicon,
    base: NonTerminal,
    prefix: &str,
) -> (NonTerminal, NonTerminal) {
    let n = lexicon.connectives.len();
    if n == 0 {
        let empty_op = g.new_nonterminal(format!("{prefix}EmptyOp"));
        return (base, empty_op);
    }
    let mut all_nts = Vec::with_capacity(n + 1);
    let mut op_nts = Vec::with_capacity(n);
    for i in 0..n {
        all_nts.push(g.new_nonterminal(format!("{prefix}Conn{i}")));
        op_nts.push(g.new_nonterminal(format!("{prefix}Op{i}")));
    }
    all_nts.push(base);

    for (lvl, ops) in lexicon.connectives.iter().enumerate() {
        let same = all_nts[lvl];
        let next = all_nts[lvl + 1];
        let op_same = op_nts[lvl];
        let op_here = g.new_nonterminal(format!("{prefix}OpHere{lvl}"));

        g.add_production(same, vec![Symbol::NonTerminal(next)], |cs| {
            cs[0].as_value().clone()
        });
        g.add_production(same, vec![Symbol::NonTerminal(op_here)], |cs| {
            cs[0].as_value().clone()
        });
        g.add_production(op_same, vec![Symbol::NonTerminal(op_here)], |cs| {
            cs[0].as_value().clone()
        });
        if lvl + 1 < n {
            g.add_production(op_same, vec![Symbol::NonTerminal(op_nts[lvl + 1])], |cs| {
                cs[0].as_value().clone()
            });
        }

        let mut left_nt: Option<(NonTerminal, NonTerminal)> = None;
        let mut right_nt: Option<(NonTerminal, NonTerminal)> = None;

        for op in ops {
            match op {
                ConnectiveSyntax::PrefixNegation(tok) => {
                    g.add_production(
                        op_here,
                        vec![tok_eq(tok.clone()), Symbol::NonTerminal(same)],
                        |cs| {
                            ParseVal::Formula(Formula::Neg(
                                cs[0].as_token().location.clone(),
                                Box::new(cs[1].as_value().as_formula()),
                            ))
                        },
                    );
                }
                ConnectiveSyntax::InfixConnective {
                    token,
                    assoc,
                    connective,
                } => {
                    let (target_nt, lhs_nt, rhs_nt) = match assoc {
                        Associativity::LeftAssoc => {
                            let (l_op, l_chain) = *left_nt.get_or_insert_with(|| {
                                let op = g.new_nonterminal(format!("{prefix}LeftOp{lvl}"));
                                let chain = g.new_nonterminal(format!("{prefix}Left{lvl}"));
                                g.add_production(chain, vec![Symbol::NonTerminal(next)], |cs| {
                                    cs[0].as_value().clone()
                                });
                                g.add_production(chain, vec![Symbol::NonTerminal(op)], |cs| {
                                    cs[0].as_value().clone()
                                });
                                g.add_production(op_here, vec![Symbol::NonTerminal(op)], |cs| {
                                    cs[0].as_value().clone()
                                });
                                (op, chain)
                            });
                            (l_op, l_chain, next)
                        }
                        Associativity::RightAssoc => {
                            let (r_op, r_chain) = *right_nt.get_or_insert_with(|| {
                                let op = g.new_nonterminal(format!("{prefix}RightOp{lvl}"));
                                let chain = g.new_nonterminal(format!("{prefix}Right{lvl}"));
                                g.add_production(chain, vec![Symbol::NonTerminal(next)], |cs| {
                                    cs[0].as_value().clone()
                                });
                                g.add_production(chain, vec![Symbol::NonTerminal(op)], |cs| {
                                    cs[0].as_value().clone()
                                });
                                g.add_production(op_here, vec![Symbol::NonTerminal(op)], |cs| {
                                    cs[0].as_value().clone()
                                });
                                (op, chain)
                            });
                            (r_op, next, r_chain)
                        }
                        Associativity::NonAssoc => (op_here, next, next),
                    };
                    let conn = *connective;
                    g.add_production(
                        target_nt,
                        vec![
                            Symbol::NonTerminal(lhs_nt),
                            tok_eq(token.clone()),
                            Symbol::NonTerminal(rhs_nt),
                        ],
                        move |cs| {
                            ParseVal::Formula(Formula::Connected(
                                cs[1].as_token().location.clone(),
                                conn,
                                Box::new(cs[0].as_value().as_formula()),
                                Box::new(cs[2].as_value().as_formula()),
                            ))
                        },
                    );
                }
            }
        }
    }

    (all_nts[0], op_nts[0])
}

fn add_mixfix_production(
    g: &mut GBuilder,
    lhs_nt: NonTerminal,
    leading_nt: NonTerminal,
    trailing_nt: NonTerminal,
    top_expr: NonTerminal,
    item: &MixfixItem,
) {
    let parts = &item.pattern.0;
    let total = parts.len();
    let leading_holes = parts.iter().take_while(|p| p.is_none()).count();
    let trailing_holes = parts.iter().rev().take_while(|p| p.is_none()).count();
    let mut rhs = Vec::with_capacity(total);
    let mut hole_indices = Vec::new();
    for (i, part) in parts.iter().enumerate() {
        match part {
            Some(tok) => rhs.push(tok_eq(tok.clone())),
            None => {
                hole_indices.push(i);
                let hole_nt = if i < leading_holes {
                    leading_nt
                } else if i >= total - trailing_holes {
                    trailing_nt
                } else {
                    top_expr
                };
                rhs.push(Symbol::NonTerminal(hole_nt));
            }
        }
    }
    let item_clone = item.clone();
    g.add_production(
        lhs_nt,
        rhs,
        move |cs: &[ChildValue<Located<Token>, ParseVal>]| {
            let loc = first_loc(cs);
            let args: Vec<Expr> = hole_indices
                .iter()
                .map(|&idx| cs[idx].as_value().as_expr())
                .collect();
            ParseVal::Expr(Expr::Op(loc, item_clone.clone(), args))
        },
    );
}
