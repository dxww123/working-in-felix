//! Felix concrete grammar compiled onto the custom Earley engine
//! (`Felix.Syntax.Concrete`), structured into modular sub-grammars:
//! - `expr`: types, expressions, mixfix table, chains, formulas, application formulas
//! - `stmt`: lexicon phrases, verb/noun phrases, terms, plain/scoped statements, assumptions
//! - `proof`: justifications, calculations, all 17 proof steps
//! - `block`: all 12 top-level block environments

mod block;
mod expr;
mod proof;
mod stmt;

use std::collections::BTreeSet;

use crate::abstract_ast::{
    Adj, AdjL, AdjR, Asm, Block, Bound, Calc, CalcRelationLink, Case, Chain, ClaimKind,
    ConcreteType, Connective, DatatypeClause, Defn, DefnHead, Expr, FixBinder, Formula, Fun,
    InductiveIntro, Justification, Marker, NamedCase, Noun, NounPhrase, Proof, ProofEnd,
    QuantPhrase, RecursiveClause, RecursiveHead, Relation, Sign, SignatureHead, Stmt,
    StructAggregateEntry, StructApplication, StructField, StructNounPhrase, SymbolPattern, Term,
    TypedExpression, VarSymbol, Verb, VerbPhrase,
};
use crate::earley::{
    ChildValue, CompiledGrammar, EarleyReport, GrammarBuilder, NonTerminal, Symbol,
};
use crate::lexicon::{Lexicon, SyntaxBudget};
use crate::limits::{Budget, ResourceLimit, BLOCK_TOKENS, MODULE_GRAMMAR, PARSE_WORK};
use crate::location::{Located, Location};
use crate::token::Token;

pub(crate) type GBuilder = GrammarBuilder<Located<Token>, ParseVal>;
pub(crate) type Sym = Symbol<Located<Token>>;

/// Unified semantic value carried by the Earley parser.
#[derive(Clone, Debug, PartialEq)]
#[allow(clippy::large_enum_variant)]
pub enum ParseVal {
    Unit,
    Loc(Location),
    Tok(Located<Token>),
    Toks(Vec<Token>),
    Var(VarSymbol),
    Vars(Vec<VarSymbol>),
    Type(ConcreteType),
    Expr(Expr),
    Exprs(Vec<Expr>),
    TypedExpr(TypedExpression),
    TypedExprs(Vec<TypedExpression>),
    Rel(Sign, Relation),
    RelOnly(Relation),
    Sign(Sign),
    Chain(Chain),
    Formula(Formula),
    Formulas(Vec<Formula>),
    Bound(Bound),
    Adj(Adj),
    Adjs(Vec<Adj>),
    AdjVar(Adj<VarSymbol>),
    AdjL(AdjL),
    AdjLs(Vec<AdjL>),
    AdjR(AdjR),
    AdjRs(Vec<AdjR>),
    Verb(Verb),
    VerbVar(Verb<VarSymbol>),
    VerbPhrase(VerbPhrase),
    Fun(Fun),
    FunVar(Fun<VarSymbol>),
    Noun(Noun),
    NounVar(Noun<VarSymbol>),
    NounWithNames(Noun, Vec<VarSymbol>, Bound),
    NounPhrase(NounPhrase),
    StructApp(StructApplication<Term>),
    StructAppExpr(StructApplication<Expr>),
    StructAppWithMarker(StructApplication<Term>, Option<Marker>),
    StructParents(Vec<(StructApplication<Term>, Option<Marker>)>),
    StructNounPhrase(StructNounPhrase),
    StructEntry(StructAggregateEntry),
    StructEntries(Vec<StructAggregateEntry>),
    StructField(StructField),
    StructFields(Vec<StructField>),
    MarkedStmt(Marker, Stmt),
    MarkedStmts(Vec<(Marker, Stmt)>),
    QuantPhrase(QuantPhrase),
    Term(Term),
    Terms(Vec<Term>),
    Stmt(Stmt),
    OptStmt(Option<Stmt>),
    Asm(Asm),
    Asms(Vec<Asm>),
    DefnHead(DefnHead),
    SymbolPattern(SymbolPattern),
    Defn(Defn),
    SignatureHead(SignatureHead),
    Just(Justification),
    FixBinder(FixBinder),
    FixBinders(Vec<FixBinder>),
    CalcLink(CalcRelationLink),
    CalcLinks(Vec<CalcRelationLink>),
    CalcBicon((Formula, Justification)),
    CalcBicons(Vec<(Formula, Justification)>),
    Calc(Calc),
    Case(Case),
    Cases(Vec<Case>),
    NamedCase(NamedCase),
    NamedCases(Vec<NamedCase>),
    ProofEnd(ProofEnd),
    Proof(Proof),
    ReplaceBounds(Vec<(VarSymbol, Expr)>),
    InductiveIntro(InductiveIntro),
    InductiveIntros(Vec<InductiveIntro>),
    DatatypeClause(DatatypeClause),
    DatatypeClauses(Vec<DatatypeClause>),
    RecursiveHead(RecursiveHead),
    RecursiveClause(RecursiveClause),
    RecursiveClauses(Vec<RecursiveClause>),
    Block(Block),
    ClaimKind(ClaimKind),
    OptTitle(Option<Vec<Token>>),
    Marker(Marker),
    OptMarker(Option<Marker>),
    OptExpr(Option<Expr>),
    OptTerm(Option<Term>),
    OptNounPhrase(Option<NounPhrase>),
    OptType(Option<ConcreteType>),
    DefineItem(DefineItem),
    DefineItems(Vec<DefineItem>),
}

#[derive(Clone, Debug, PartialEq)]
pub enum DefineItem {
    Untyped(Location, VarSymbol, Expr),
    Typed(Location, VarSymbol, ConcreteType, TypedExpression),
}

impl ParseVal {
    pub(crate) fn as_loc(&self) -> Location {
        match self {
            ParseVal::Loc(l) => l.clone(),
            other => panic!("expected Loc, got {other:?}"),
        }
    }
    pub(crate) fn as_tok(&self) -> Located<Token> {
        match self {
            ParseVal::Tok(t) => t.clone(),
            other => panic!("expected Tok, got {other:?}"),
        }
    }
    pub(crate) fn as_var(&self) -> VarSymbol {
        match self {
            ParseVal::Var(v) => v.clone(),
            other => panic!("expected Var, got {other:?}"),
        }
    }
    pub(crate) fn as_vars(&self) -> Vec<VarSymbol> {
        match self {
            ParseVal::Vars(v) => v.clone(),
            other => panic!("expected Vars, got {other:?}"),
        }
    }
    pub(crate) fn as_type(&self) -> ConcreteType {
        match self {
            ParseVal::Type(t) => t.clone(),
            other => panic!("expected Type, got {other:?}"),
        }
    }
    pub(crate) fn as_opt_type(&self) -> Option<ConcreteType> {
        match self {
            ParseVal::OptType(t) => t.clone(),
            other => panic!("expected OptType, got {other:?}"),
        }
    }
    pub(crate) fn as_expr(&self) -> Expr {
        match self {
            ParseVal::Expr(e) => e.clone(),
            other => panic!("expected Expr, got {other:?}"),
        }
    }
    pub(crate) fn as_opt_expr(&self) -> Option<Expr> {
        match self {
            ParseVal::OptExpr(e) => e.clone(),
            other => panic!("expected OptExpr, got {other:?}"),
        }
    }
    pub(crate) fn as_exprs(&self) -> Vec<Expr> {
        match self {
            ParseVal::Exprs(e) => e.clone(),
            other => panic!("expected Exprs, got {other:?}"),
        }
    }
    pub(crate) fn as_typed_expr(&self) -> TypedExpression {
        match self {
            ParseVal::TypedExpr(e) => e.clone(),
            other => panic!("expected TypedExpr, got {other:?}"),
        }
    }
    pub(crate) fn as_typed_exprs(&self) -> Vec<TypedExpression> {
        match self {
            ParseVal::TypedExprs(e) => e.clone(),
            other => panic!("expected TypedExprs, got {other:?}"),
        }
    }
    pub(crate) fn as_rel(&self) -> (Sign, Relation) {
        match self {
            ParseVal::Rel(s, r) => (*s, r.clone()),
            other => panic!("expected Rel, got {other:?}"),
        }
    }
    pub(crate) fn as_rel_only(&self) -> Relation {
        match self {
            ParseVal::RelOnly(r) => r.clone(),
            other => panic!("expected RelOnly, got {other:?}"),
        }
    }
    pub(crate) fn as_sign(&self) -> Sign {
        match self {
            ParseVal::Sign(s) => *s,
            other => panic!("expected Sign, got {other:?}"),
        }
    }
    pub(crate) fn as_chain(&self) -> Chain {
        match self {
            ParseVal::Chain(c) => c.clone(),
            other => panic!("expected Chain, got {other:?}"),
        }
    }
    pub(crate) fn as_formula(&self) -> Formula {
        match self {
            ParseVal::Formula(f) => f.clone(),
            other => panic!("expected Formula, got {other:?}"),
        }
    }
    pub(crate) fn as_formulas(&self) -> Vec<Formula> {
        match self {
            ParseVal::Formulas(f) => f.clone(),
            other => panic!("expected Formulas, got {other:?}"),
        }
    }
    pub(crate) fn as_bound(&self) -> Bound {
        match self {
            ParseVal::Bound(b) => b.clone(),
            other => panic!("expected Bound, got {other:?}"),
        }
    }
    pub(crate) fn as_adj(&self) -> Adj {
        match self {
            ParseVal::Adj(a) => a.clone(),
            other => panic!("expected Adj, got {other:?}"),
        }
    }
    pub(crate) fn as_adj_var(&self) -> Adj<VarSymbol> {
        match self {
            ParseVal::AdjVar(a) => a.clone(),
            other => panic!("expected AdjVar, got {other:?}"),
        }
    }
    pub(crate) fn as_adj_l(&self) -> AdjL {
        match self {
            ParseVal::AdjL(a) => a.clone(),
            other => panic!("expected AdjL, got {other:?}"),
        }
    }
    pub(crate) fn as_adj_ls(&self) -> Vec<AdjL> {
        match self {
            ParseVal::AdjLs(a) => a.clone(),
            other => panic!("expected AdjLs, got {other:?}"),
        }
    }
    pub(crate) fn as_adj_r(&self) -> AdjR {
        match self {
            ParseVal::AdjR(a) => a.clone(),
            other => panic!("expected AdjR, got {other:?}"),
        }
    }
    pub(crate) fn as_adj_rs(&self) -> Vec<AdjR> {
        match self {
            ParseVal::AdjRs(a) => a.clone(),
            other => panic!("expected AdjRs, got {other:?}"),
        }
    }
    pub(crate) fn as_verb(&self) -> Verb {
        match self {
            ParseVal::Verb(v) => v.clone(),
            other => panic!("expected Verb, got {other:?}"),
        }
    }
    pub(crate) fn as_verb_var(&self) -> Verb<VarSymbol> {
        match self {
            ParseVal::VerbVar(v) => v.clone(),
            other => panic!("expected VerbVar, got {other:?}"),
        }
    }
    pub(crate) fn as_verb_phrase(&self) -> VerbPhrase {
        match self {
            ParseVal::VerbPhrase(v) => v.clone(),
            other => panic!("expected VerbPhrase, got {other:?}"),
        }
    }
    pub(crate) fn as_fun(&self) -> Fun {
        match self {
            ParseVal::Fun(f) => f.clone(),
            other => panic!("expected Fun, got {other:?}"),
        }
    }
    pub(crate) fn as_fun_var(&self) -> Fun<VarSymbol> {
        match self {
            ParseVal::FunVar(f) => f.clone(),
            other => panic!("expected FunVar, got {other:?}"),
        }
    }
    pub(crate) fn as_noun_var(&self) -> Noun<VarSymbol> {
        match self {
            ParseVal::NounVar(n) => n.clone(),
            other => panic!("expected NounVar, got {other:?}"),
        }
    }
    pub(crate) fn as_noun_with_names(&self) -> (Noun, Vec<VarSymbol>, Bound) {
        match self {
            ParseVal::NounWithNames(n, vs, b) => (n.clone(), vs.clone(), b.clone()),
            other => panic!("expected NounWithNames, got {other:?}"),
        }
    }
    pub(crate) fn as_noun_phrase(&self) -> NounPhrase {
        match self {
            ParseVal::NounPhrase(np) => np.clone(),
            other => panic!("expected NounPhrase, got {other:?}"),
        }
    }
    pub(crate) fn as_opt_noun_phrase(&self) -> Option<NounPhrase> {
        match self {
            ParseVal::OptNounPhrase(np) => np.clone(),
            other => panic!("expected OptNounPhrase, got {other:?}"),
        }
    }
    pub(crate) fn as_struct_app(&self) -> StructApplication<Term> {
        match self {
            ParseVal::StructApp(s) => s.clone(),
            other => panic!("expected StructApp, got {other:?}"),
        }
    }
    pub(crate) fn as_struct_app_expr(&self) -> StructApplication<Expr> {
        match self {
            ParseVal::StructAppExpr(s) => s.clone(),
            other => panic!("expected StructAppExpr, got {other:?}"),
        }
    }
    pub(crate) fn as_struct_noun_phrase(&self) -> StructNounPhrase {
        match self {
            ParseVal::StructNounPhrase(s) => s.clone(),
            other => panic!("expected StructNounPhrase, got {other:?}"),
        }
    }
    pub(crate) fn as_struct_entries(&self) -> Vec<StructAggregateEntry> {
        match self {
            ParseVal::StructEntries(s) => s.clone(),
            other => panic!("expected StructEntries, got {other:?}"),
        }
    }
    pub(crate) fn as_quant_phrase(&self) -> QuantPhrase {
        match self {
            ParseVal::QuantPhrase(q) => q.clone(),
            other => panic!("expected QuantPhrase, got {other:?}"),
        }
    }
    pub(crate) fn as_term(&self) -> Term {
        match self {
            ParseVal::Term(t) => t.clone(),
            other => panic!("expected Term, got {other:?}"),
        }
    }
    pub(crate) fn as_opt_term(&self) -> Option<Term> {
        match self {
            ParseVal::OptTerm(t) => t.clone(),
            other => panic!("expected OptTerm, got {other:?}"),
        }
    }
    pub(crate) fn as_terms(&self) -> Vec<Term> {
        match self {
            ParseVal::Terms(t) => t.clone(),
            other => panic!("expected Terms, got {other:?}"),
        }
    }
    pub(crate) fn as_stmt(&self) -> Stmt {
        match self {
            ParseVal::Stmt(s) => s.clone(),
            other => panic!("expected Stmt, got {other:?}"),
        }
    }
    pub(crate) fn as_opt_stmt(&self) -> Option<Stmt> {
        match self {
            ParseVal::OptStmt(s) => s.clone(),
            other => panic!("expected OptStmt, got {other:?}"),
        }
    }
    pub(crate) fn as_asm(&self) -> Asm {
        match self {
            ParseVal::Asm(a) => a.clone(),
            other => panic!("expected Asm, got {other:?}"),
        }
    }
    pub(crate) fn as_asms(&self) -> Vec<Asm> {
        match self {
            ParseVal::Asms(a) => a.clone(),
            other => panic!("expected Asms, got {other:?}"),
        }
    }
    pub(crate) fn as_defn_head(&self) -> DefnHead {
        match self {
            ParseVal::DefnHead(h) => h.clone(),
            other => panic!("expected DefnHead, got {other:?}"),
        }
    }
    pub(crate) fn as_symbol_pattern(&self) -> SymbolPattern {
        match self {
            ParseVal::SymbolPattern(p) => p.clone(),
            other => panic!("expected SymbolPattern, got {other:?}"),
        }
    }
    pub(crate) fn as_just(&self) -> Justification {
        match self {
            ParseVal::Just(j) => j.clone(),
            other => panic!("expected Just, got {other:?}"),
        }
    }
    pub(crate) fn as_fix_binder(&self) -> FixBinder {
        match self {
            ParseVal::FixBinder(b) => b.clone(),
            other => panic!("expected FixBinder, got {other:?}"),
        }
    }
    pub(crate) fn as_fix_binders(&self) -> Vec<FixBinder> {
        match self {
            ParseVal::FixBinders(b) => b.clone(),
            other => panic!("expected FixBinders, got {other:?}"),
        }
    }
    pub(crate) fn as_calc_link(&self) -> CalcRelationLink {
        match self {
            ParseVal::CalcLink(l) => l.clone(),
            other => panic!("expected CalcLink, got {other:?}"),
        }
    }
    pub(crate) fn as_calc_links(&self) -> Vec<CalcRelationLink> {
        match self {
            ParseVal::CalcLinks(l) => l.clone(),
            other => panic!("expected CalcLinks, got {other:?}"),
        }
    }
    pub(crate) fn as_calc_bicon(&self) -> (Formula, Justification) {
        match self {
            ParseVal::CalcBicon(b) => b.clone(),
            other => panic!("expected CalcBicon, got {other:?}"),
        }
    }
    pub(crate) fn as_calc_bicons(&self) -> Vec<(Formula, Justification)> {
        match self {
            ParseVal::CalcBicons(b) => b.clone(),
            other => panic!("expected CalcBicons, got {other:?}"),
        }
    }
    pub(crate) fn as_calc(&self) -> Calc {
        match self {
            ParseVal::Calc(c) => c.clone(),
            other => panic!("expected Calc, got {other:?}"),
        }
    }
    pub(crate) fn as_case(&self) -> Case {
        match self {
            ParseVal::Case(c) => c.clone(),
            other => panic!("expected Case, got {other:?}"),
        }
    }
    pub(crate) fn as_cases(&self) -> Vec<Case> {
        match self {
            ParseVal::Cases(c) => c.clone(),
            other => panic!("expected Cases, got {other:?}"),
        }
    }
    pub(crate) fn as_named_case(&self) -> NamedCase {
        match self {
            ParseVal::NamedCase(c) => c.clone(),
            other => panic!("expected NamedCase, got {other:?}"),
        }
    }
    pub(crate) fn as_named_cases(&self) -> Vec<NamedCase> {
        match self {
            ParseVal::NamedCases(c) => c.clone(),
            other => panic!("expected NamedCases, got {other:?}"),
        }
    }
    pub(crate) fn as_proof(&self) -> Proof {
        match self {
            ParseVal::Proof(p) => p.clone(),
            other => panic!("expected Proof, got {other:?}"),
        }
    }
    pub(crate) fn as_replace_bounds(&self) -> Vec<(VarSymbol, Expr)> {
        match self {
            ParseVal::ReplaceBounds(b) => b.clone(),
            other => panic!("expected ReplaceBounds, got {other:?}"),
        }
    }
    pub(crate) fn as_opt_title(&self) -> Option<Vec<Token>> {
        match self {
            ParseVal::OptTitle(t) => t.clone(),
            other => panic!("expected OptTitle, got {other:?}"),
        }
    }
    pub(crate) fn as_marker(&self) -> Marker {
        match self {
            ParseVal::Marker(m) => m.clone(),
            other => panic!("expected Marker, got {other:?}"),
        }
    }
    pub(crate) fn as_opt_marker(&self) -> Option<Marker> {
        match self {
            ParseVal::OptMarker(m) => m.clone(),
            other => panic!("expected OptMarker, got {other:?}"),
        }
    }
    pub(crate) fn as_define_items(&self) -> Vec<DefineItem> {
        match self {
            ParseVal::DefineItems(d) => d.clone(),
            other => panic!("expected DefineItems, got {other:?}"),
        }
    }
}

/// Shared non-terminals passed across the 4 modular grammar builders.
#[derive(Clone, Copy)]
pub(crate) struct SharedNts {
    pub var_sym: NonTerminal,
    pub var_list: NonTerminal,
    pub var_list2: NonTerminal,
    pub math_var: NonTerminal,
    pub math_vars: NonTerminal,
    pub concrete_type: NonTerminal,
    pub expr: NonTerminal,
    pub exprs: NonTerminal,
    pub typed_expr: NonTerminal,
    pub higher_app_arg: NonTerminal,
    pub higher_app_args: NonTerminal,
    pub rel_sign: NonTerminal,
    pub named_relation: NonTerminal,
    pub let_named_relation: NonTerminal,
    pub relation: NonTerminal,
    pub signed_rel: NonTerminal,
    pub bound: NonTerminal,
    pub formula: NonTerminal,
    pub formula_statement: NonTerminal,
    pub stmt: NonTerminal,
    pub stmt_atom: NonTerminal,
    pub term: NonTerminal,
    pub adj_var: NonTerminal,
    pub verb_var: NonTerminal,
    pub noun_var: NonTerminal,
    pub fun_var: NonTerminal,
    pub noun_phrase: NonTerminal,
    pub noun_phrase_prime: NonTerminal,
    pub noun_phrase_pl: NonTerminal,
    pub noun_phrase_nameless: NonTerminal,
    pub struct_noun_nameless: NonTerminal,
    pub struct_app_expr: NonTerminal,
    pub asms: NonTerminal,
    pub just: NonTerminal,
    pub proof: NonTerminal,
    pub block: NonTerminal,
    pub opt_title: NonTerminal,
    pub opt_label: NonTerminal,
    pub req_label: NonTerminal,
    pub iff_kw: NonTerminal,
    pub an_kw: NonTerminal,
    pub for_all_kw: NonTerminal,
    pub such_that_kw: NonTerminal,
    pub opt_we_have: NonTerminal,
    pub opt_then: NonTerminal,
    pub opt_write: NonTerminal,
    pub symbol_pattern: NonTerminal,
}

// --- Terminal helpers ---

/// Fast deterministic FNV-1a key on `Token` for O(1) Earley first-terminal
/// prediction indexing (`R13-G7-P2-2`). Collisions are harmless because the
/// terminal matcher predicate is always checked after bucket lookup.
pub(crate) fn token_match_key(tok: &Token) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    let feed = |h: &mut u64, bytes: &[u8]| {
        for &b in bytes {
            *h ^= u64::from(b);
            *h = h.wrapping_mul(0x0100_0000_01b3);
        }
    };
    match tok {
        Token::Word(s) => {
            feed(&mut h, &[1]);
            feed(&mut h, s.as_bytes());
        }
        Token::Symbol(s) => {
            feed(&mut h, &[2]);
            feed(&mut h, s.as_bytes());
        }
        Token::Command(s) => {
            feed(&mut h, &[3]);
            feed(&mut h, s.as_bytes());
        }
        Token::Variable(s) => {
            feed(&mut h, &[4]);
            for &b in s.as_bytes() {
                feed(&mut h, &[b.to_ascii_lowercase()]);
            }
        }
        Token::Integer(n) => {
            feed(&mut h, &[5]);
            feed(&mut h, &n.to_le_bytes());
        }
        Token::BeginEnv(s) => {
            feed(&mut h, &[6]);
            feed(&mut h, s.as_bytes());
        }
        Token::EndEnv(s) => {
            feed(&mut h, &[7]);
            feed(&mut h, s.as_bytes());
        }
        Token::ParenL => feed(&mut h, &[8]),
        Token::ParenR => feed(&mut h, &[9]),
        Token::BracketL => feed(&mut h, &[10]),
        Token::BracketR => feed(&mut h, &[11]),
        Token::InvisibleBraceL => feed(&mut h, &[12]),
        Token::InvisibleBraceR => feed(&mut h, &[13]),
        Token::VisibleBraceL => feed(&mut h, &[14]),
        Token::VisibleBraceR => feed(&mut h, &[15]),
        Token::Label(_) => feed(&mut h, &[16]),
        Token::Ref(_) => feed(&mut h, &[17]),
        Token::CommandReference(c, _) => {
            feed(&mut h, &[18]);
            feed(&mut h, c.as_bytes());
        }
        Token::NamedItem(_) => feed(&mut h, &[19]),
        Token::CaseHeading(_) => feed(&mut h, &[20]),
    }
    h
}

pub(crate) fn tok_eq(expected: Token) -> Sym {
    let name = expected.to_display_text();
    let key = token_match_key(&expected);
    GBuilder::terminal_exact(name, key, move |lt| lt.value == expected)
}

pub(crate) fn word(w: &'static str) -> Sym {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in std::iter::once(&1u8).chain(w.as_bytes()) {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0100_0000_01b3);
    }
    GBuilder::terminal_exact(
        w,
        h,
        move |lt| matches!(&lt.value, Token::Word(x) if x == w),
    )
}

pub(crate) fn sym(s: &'static str) -> Sym {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in std::iter::once(&2u8).chain(s.as_bytes()) {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0100_0000_01b3);
    }
    GBuilder::terminal_exact(
        s,
        h,
        move |lt| matches!(&lt.value, Token::Symbol(x) if x == s),
    )
}

pub(crate) fn cmd(c: &'static str) -> Sym {
    if c == "caseOf" {
        return GBuilder::terminal("\\caseOf", |lt| {
            matches!(&lt.value, Token::Command(x) if x == "caseOf")
                || matches!(&lt.value, Token::CaseHeading(_))
        });
    }
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in std::iter::once(&3u8).chain(c.as_bytes()) {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0100_0000_01b3);
    }
    GBuilder::terminal_exact(
        format!("\\{c}"),
        h,
        move |lt| matches!(&lt.value, Token::Command(x) if x == c),
    )
}

pub(crate) fn cmd_ref(c: &'static str) -> Sym {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in std::iter::once(&18u8).chain(c.as_bytes()) {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0100_0000_01b3);
    }
    GBuilder::terminal_exact(
        format!("\\{c}{{...}}"),
        h,
        move |lt| matches!(&lt.value, Token::CommandReference(x, _) if x == c),
    )
}

pub(crate) fn begin_env(env: &'static str) -> Sym {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in std::iter::once(&6u8).chain(env.as_bytes()) {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0100_0000_01b3);
    }
    GBuilder::terminal_exact(
        format!("\\begin{{{env}}}"),
        h,
        move |lt| matches!(&lt.value, Token::BeginEnv(e) if e == env),
    )
}

pub(crate) fn end_env(env: &'static str) -> Sym {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in std::iter::once(&7u8).chain(env.as_bytes()) {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0100_0000_01b3);
    }
    GBuilder::terminal_exact(
        format!("\\end{{{env}}}"),
        h,
        move |lt| matches!(&lt.value, Token::EndEnv(e) if e == env),
    )
}

pub(crate) fn label_tok() -> Sym {
    GBuilder::terminal("\\label{...}", |lt| matches!(lt.value, Token::Label(_)))
}

pub(crate) fn int_tok() -> Sym {
    GBuilder::terminal("<integer>", |lt| matches!(lt.value, Token::Integer(_)))
}

pub(crate) fn opaque_i128_nonneg_tok() -> Sym {
    GBuilder::terminal(
        "<i128 nonnegative integer>",
        |lt| matches!(lt.value, Token::Integer(n) if n <= i128::MAX as u128),
    )
}

pub(crate) fn opaque_i128_neg_mag_tok() -> Sym {
    GBuilder::terminal(
        "<i128 negative magnitude>",
        |lt| matches!(lt.value, Token::Integer(n) if n <= (1u128 << 127)),
    )
}

pub(crate) fn any_cmd_tok() -> Sym {
    GBuilder::terminal("<command>", |lt| matches!(lt.value, Token::Command(_)))
}

pub(crate) fn case_heading_tok() -> Sym {
    GBuilder::terminal("\\caseOf{...}", |lt| {
        matches!(lt.value, Token::CaseHeading(_))
    })
}

pub(crate) fn item_or_named_item_tok() -> Sym {
    GBuilder::terminal("\\item", |lt| {
        matches!(&lt.value, Token::Command(c) if c == "item")
            || matches!(lt.value, Token::NamedItem(_))
    })
}

pub(crate) fn non_const_var_tok(typed_consts: &BTreeSet<Token>) -> Sym {
    let tc = typed_consts.clone();
    GBuilder::terminal("<var>", move |lt| {
        matches!(lt.value, Token::Variable(_)) && !tc.contains(&lt.value)
    })
}

pub(crate) fn split_outer_textual_conjunction(s: Stmt) -> Vec<Stmt> {
    let mut out = Vec::new();
    let mut stack = vec![s];
    let dummy = || {
        Stmt::Formula(Formula::Constant(
            Location::anonymous(0, 0),
            crate::abstract_ast::PropositionalConstant::Bottom,
        ))
    };
    while let Some(mut cur) = stack.pop() {
        if let Stmt::Connected {
            connective: Connective::Conjunction,
            left,
            right,
            ..
        } = &mut cur
        {
            let r = std::mem::replace(right.as_mut(), dummy());
            let l = std::mem::replace(left.as_mut(), dummy());
            stack.push(r);
            stack.push(l);
        } else {
            out.push(cur);
        }
    }
    out
}

pub(crate) fn first_loc(cs: &[ChildValue<Located<Token>, ParseVal>]) -> Location {
    cs.iter()
        .find_map(|c| match c {
            ChildValue::Token(lt) => Some(lt.location.clone()),
            ChildValue::Value(_) => None,
        })
        .unwrap_or_else(|| Location::anonymous(0, 0))
}

#[derive(Clone, Debug)]
pub enum ParseChunkError {
    InvalidSyntax(String),
    ResourceLimit(ResourceLimit),
    NoParse(EarleyReport<Located<Token>>),
    Ambiguous { count: usize },
}

/// Compiled Felix parser for a given `Lexicon`.
pub struct FelixParser {
    grammar: Result<CompiledGrammar<Located<Token>, ParseVal>, ResourceLimit>,
}

impl std::fmt::Debug for FelixParser {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("FelixParser").finish_non_exhaustive()
    }
}

impl FelixParser {
    /// Cached static core grammar template (`R20-G7-P1-3`): builds all lexicon-independent
    /// nonterminals, shared primitives, and `proof` productions once per process and clones
    /// the lightweight `Arc`-backed template before adding each module's lexicon rules.
    fn static_core_template() -> &'static (GBuilder, SharedNts) {
        static TEMPLATE: std::sync::OnceLock<(GBuilder, SharedNts)> = std::sync::OnceLock::new();
        TEMPLATE.get_or_init(|| {
            let mut g = GBuilder::new();
            let nts = SharedNts {
                var_sym: g.new_nonterminal("VarSym"),
                var_list: g.new_nonterminal("VarList"),
                var_list2: g.new_nonterminal("VarList2"),
                math_var: g.new_nonterminal("MathVar"),
                math_vars: g.new_nonterminal("MathVars"),
                concrete_type: g.new_nonterminal("ConcreteType"),
                expr: g.new_nonterminal("Expr"),
                exprs: g.new_nonterminal("Exprs"),
                typed_expr: g.new_nonterminal("TypedExpr"),
                higher_app_arg: g.new_nonterminal("HigherAppArg"),
                higher_app_args: g.new_nonterminal("HigherAppArgs"),
                rel_sign: g.new_nonterminal("RelSign"),
                named_relation: g.new_nonterminal("NamedRelation"),
                let_named_relation: g.new_nonterminal("LetNamedRelation"),
                relation: g.new_nonterminal("Relation"),
                signed_rel: g.new_nonterminal("SignedRel"),
                bound: g.new_nonterminal("Bound"),
                formula: g.new_nonterminal("Formula"),
                formula_statement: g.new_nonterminal("FormulaStatement"),
                stmt: g.new_nonterminal("Stmt"),
                stmt_atom: g.new_nonterminal("StmtAtom"),
                term: g.new_nonterminal("Term"),
                adj_var: g.new_nonterminal("AdjVar"),
                verb_var: g.new_nonterminal("VerbVar"),
                noun_var: g.new_nonterminal("NounVar"),
                fun_var: g.new_nonterminal("FunVar"),
                noun_phrase: g.new_nonterminal("NounPhrase"),
                noun_phrase_prime: g.new_nonterminal("NounPhrasePrime"),
                noun_phrase_pl: g.new_nonterminal("NounPhrasePl"),
                noun_phrase_nameless: g.new_nonterminal("NounPhraseNameless"),
                struct_noun_nameless: g.new_nonterminal("StructNounNameless"),
                struct_app_expr: g.new_nonterminal("StructAppExpr"),
                asms: g.new_nonterminal("Asms"),
                just: g.new_nonterminal("Justification"),
                proof: g.new_nonterminal("Proof"),
                block: g.new_nonterminal("Block"),
                opt_title: g.new_nonterminal("OptTitle"),
                opt_label: g.new_nonterminal("OptLabel"),
                req_label: g.new_nonterminal("ReqLabel"),
                iff_kw: g.new_nonterminal("IffKw"),
                an_kw: g.new_nonterminal("AnKw"),
                for_all_kw: g.new_nonterminal("ForAllKw"),
                such_that_kw: g.new_nonterminal("SuchThatKw"),
                opt_we_have: g.new_nonterminal("OptWeHave"),
                opt_then: g.new_nonterminal("OptThen"),
                opt_write: g.new_nonterminal("OptWrite"),
                symbol_pattern: g.new_nonterminal("SymbolPattern"),
            };
            build_static_shared_primitives(&mut g, nts);
            proof::build(&mut g, nts);
            (g, nts)
        })
    }

    /// An oversized lexicon is rejected before rule generation. The infallible
    /// constructor preserves the existing API and reports failure on parse.
    pub fn from_lexicon(lexicon: &Lexicon) -> Self {
        Self::build(lexicon, &mut MODULE_GRAMMAR.budget())
    }

    pub(crate) fn build(lexicon: &Lexicon, builds: &mut Budget) -> Self {
        Self {
            grammar: Self::compile(lexicon, builds),
        }
    }

    fn compile(
        lexicon: &Lexicon,
        builds: &mut Budget,
    ) -> Result<CompiledGrammar<Located<Token>, ParseVal>, ResourceLimit> {
        SyntaxBudget::new().charge(lexicon)?;
        let (base_g, nts) = Self::static_core_template();
        let mut g = base_g.clone();
        let nts = *nts;

        // Lexicon-dependent productions only
        build_dynamic_shared_primitives(&mut g, lexicon, nts);
        expr::build(&mut g, lexicon, nts);
        stmt::build(&mut g, lexicon, nts);
        block::build(&mut g, lexicon, nts);

        g.charge_grammar(builds)?;
        Ok(g.compile(nts.block))
    }

    pub fn parse_block(&self, chunk: &[Located<Token>]) -> Result<Block, ParseChunkError> {
        self.parse_with_budget(chunk, &mut PARSE_WORK.budget())
    }

    pub(crate) fn parse_with_budget(
        &self,
        chunk: &[Located<Token>],
        work: &mut Budget,
    ) -> Result<Block, ParseChunkError> {
        self.parse_observed(chunk, work, &mut None)
    }

    pub(crate) fn parse_observed(
        &self,
        chunk: &[Located<Token>],
        work: &mut Budget,
        ambiguity: &mut Option<std::ops::Range<usize>>,
    ) -> Result<Block, ParseChunkError> {
        let grammar = self
            .grammar
            .as_ref()
            .map_err(|&limit| ParseChunkError::ResourceLimit(limit))?;
        BLOCK_TOKENS
            .check(chunk.len())
            .map_err(ParseChunkError::ResourceLimit)?;
        let keys: Vec<u64> = chunk.iter().map(|lt| token_match_key(&lt.value)).collect();
        // Cap distinct root extractions at 2: `parse_block` only distinguishes 0 / 1 / >=2
        // (ambiguity), avoiding O(4^k) Catalan blowup on ambiguous input (`R13-G7-P2-3`).
        let (vals, report) = work
            .within(PARSE_WORK, |budget| {
                grammar.try_full_parses_observed(chunk, Some(&keys), 2, budget, ambiguity)
            })
            .map_err(ParseChunkError::ResourceLimit)?;
        let mut blocks: Vec<Block> = Vec::with_capacity(vals.len());
        for v in vals {
            if let ParseVal::Block(b) = v.as_ref() {
                blocks.push(b.clone());
            }
        }
        match blocks.len() {
            0 => Err(ParseChunkError::NoParse(report)),
            1 => Ok(blocks.into_iter().next().unwrap()),
            n => Err(ParseChunkError::Ambiguous { count: n }),
        }
    }
}

fn build_dynamic_shared_primitives(g: &mut GBuilder, lexicon: &Lexicon, nts: SharedNts) {
    let typed_consts: BTreeSet<Token> = lexicon
        .typed_constants
        .iter()
        .filter(
            |(t, _, _)| !matches!(t, Token::Command(c) if crate::lexicon::is_reserved_core_command(c)),
        )
        .map(|(t, _, _)| t.clone())
        .collect();

    // var_sym (depends on lexicon's typed_constants)
    g.add_production(nts.var_sym, vec![non_const_var_tok(&typed_consts)], |cs| {
        let lt = cs[0].as_token();
        let Token::Variable(name) = &lt.value else {
            unreachable!()
        };
        ParseVal::Var(VarSymbol::named(lt.location.clone(), name.clone()))
    });
}

fn build_static_shared_primitives(g: &mut GBuilder, nts: SharedNts) {
    // var_list, var_list2, math_var, math_vars
    g.add_production(nts.var_list, vec![Symbol::NonTerminal(nts.var_sym)], |cs| {
        ParseVal::Vars(vec![cs[0].as_value().as_var()])
    });
    g.add_production(
        nts.var_list,
        vec![
            Symbol::NonTerminal(nts.var_list),
            sym(","),
            Symbol::NonTerminal(nts.var_sym),
        ],
        |cs| {
            let mut vs = cs[0].as_value().as_vars();
            vs.push(cs[2].as_value().as_var());
            ParseVal::Vars(vs)
        },
    );
    g.add_production(
        nts.var_list2,
        vec![
            Symbol::NonTerminal(nts.var_sym),
            sym(","),
            Symbol::NonTerminal(nts.var_list),
        ],
        |cs| {
            let mut vs = vec![cs[0].as_value().as_var()];
            vs.extend(cs[2].as_value().as_vars());
            ParseVal::Vars(vs)
        },
    );
    g.add_production(
        nts.math_var,
        vec![
            begin_env("math"),
            Symbol::NonTerminal(nts.var_sym),
            end_env("math"),
        ],
        |cs| cs[1].as_value().clone(),
    );
    g.add_production(
        nts.math_vars,
        vec![
            begin_env("math"),
            Symbol::NonTerminal(nts.var_list),
            end_env("math"),
        ],
        |cs| cs[1].as_value().clone(),
    );

    // Optional `[title]`: reject embedded environments (except inline `math`/`text`),
    // `\label{...}`, and any non-allowlisted TeX commands so formal structures or
    // TeX macro/box/conditional primitives can never be smuggled inside a title,
    // while tracking `{...}` brace groups so braced `]` (e.g. `[{Closed $[0, 1]$}]`)
    // does not prematurely terminate `[title]`.
    let title_toks = g.new_nonterminal("TitleToks");
    let title_inner_toks = g.new_nonterminal("TitleInnerToks");
    let title_brace_group = g.new_nonterminal("TitleBraceGroup");
    let title_tok_outer = GBuilder::terminal("title-tok", |lt| match &lt.value {
        Token::BracketR
        | Token::InvisibleBraceL
        | Token::InvisibleBraceR
        | Token::Label(_)
        | Token::Ref(_)
        | Token::CommandReference(_, _)
        | Token::NamedItem(_)
        | Token::CaseHeading(_) => false,
        Token::BeginEnv(env) | Token::EndEnv(env) => env == "math",
        _ => true,
    });
    let title_tok_inner = GBuilder::terminal("title-inner-tok", |lt| match &lt.value {
        Token::InvisibleBraceL
        | Token::InvisibleBraceR
        | Token::Label(_)
        | Token::CommandReference(_, _)
        | Token::NamedItem(_)
        | Token::CaseHeading(_) => false,
        Token::BeginEnv(env) | Token::EndEnv(env) => env == "math",
        _ => true,
    });
    g.add_production(title_inner_toks, vec![], |_| ParseVal::Toks(Vec::new()));
    g.add_production(
        title_inner_toks,
        vec![Symbol::NonTerminal(title_inner_toks), title_tok_inner],
        |cs| {
            let mut ts = match cs[0].as_value() {
                ParseVal::Toks(v) => v.clone(),
                _ => Vec::new(),
            };
            ts.push(cs[1].as_token().value.clone());
            ParseVal::Toks(ts)
        },
    );
    g.add_production(
        title_inner_toks,
        vec![
            Symbol::NonTerminal(title_inner_toks),
            Symbol::NonTerminal(title_brace_group),
        ],
        |cs| {
            let mut ts = match cs[0].as_value() {
                ParseVal::Toks(v) => v.clone(),
                _ => Vec::new(),
            };
            if let ParseVal::Toks(group) = cs[1].as_value() {
                ts.extend(group.iter().cloned());
            }
            ParseVal::Toks(ts)
        },
    );
    g.add_production(
        title_brace_group,
        vec![
            tok_eq(Token::InvisibleBraceL),
            Symbol::NonTerminal(title_inner_toks),
            tok_eq(Token::InvisibleBraceR),
        ],
        |cs| {
            let mut ts = vec![Token::InvisibleBraceL];
            if let ParseVal::Toks(inner) = cs[1].as_value() {
                ts.extend(inner.iter().cloned());
            }
            ts.push(Token::InvisibleBraceR);
            ParseVal::Toks(ts)
        },
    );
    g.add_production(
        title_brace_group,
        vec![
            tok_eq(Token::BeginEnv("text".to_string())),
            Symbol::NonTerminal(title_inner_toks),
            tok_eq(Token::EndEnv("text".to_string())),
        ],
        |cs| {
            let mut ts = vec![Token::BeginEnv("text".to_string())];
            if let ParseVal::Toks(inner) = cs[1].as_value() {
                ts.extend(inner.iter().cloned());
            }
            ts.push(Token::EndEnv("text".to_string()));
            ParseVal::Toks(ts)
        },
    );
    g.add_production(title_toks, vec![], |_| ParseVal::Toks(Vec::new()));
    g.add_production(
        title_toks,
        vec![Symbol::NonTerminal(title_toks), title_tok_outer],
        |cs| {
            let mut ts = match cs[0].as_value() {
                ParseVal::Toks(v) => v.clone(),
                _ => Vec::new(),
            };
            ts.push(cs[1].as_token().value.clone());
            ParseVal::Toks(ts)
        },
    );
    g.add_production(
        title_toks,
        vec![
            Symbol::NonTerminal(title_toks),
            Symbol::NonTerminal(title_brace_group),
        ],
        |cs| {
            let mut ts = match cs[0].as_value() {
                ParseVal::Toks(v) => v.clone(),
                _ => Vec::new(),
            };
            if let ParseVal::Toks(group) = cs[1].as_value() {
                ts.extend(group.iter().cloned());
            }
            ParseVal::Toks(ts)
        },
    );
    g.add_production(nts.opt_title, vec![], |_| ParseVal::OptTitle(None));
    g.add_production(
        nts.opt_title,
        vec![
            tok_eq(Token::BracketL),
            Symbol::NonTerminal(title_toks),
            tok_eq(Token::BracketR),
        ],
        |cs| {
            let ts = match cs[1].as_value() {
                ParseVal::Toks(v) => v.clone(),
                _ => Vec::new(),
            };
            ParseVal::OptTitle(Some(ts))
        },
    );

    // Labels (`\verbbase{word}` is allowed strictly after `\label{...}` on verb-headed
    // `definition`/`abbreviation` blocks, matching `Adapt.hs:110-160`, `R13-G6-B13`).
    g.add_production(nts.req_label, vec![label_tok()], |cs| {
        let Token::Label(m) = &cs[0].as_token().value else {
            unreachable!()
        };
        ParseVal::Marker(Marker(m.clone()))
    });
    g.add_production(nts.opt_label, vec![], |_| ParseVal::OptMarker(None));
    g.add_production(
        nts.opt_label,
        vec![Symbol::NonTerminal(nts.req_label)],
        |cs| ParseVal::OptMarker(Some(cs[0].as_value().as_marker())),
    );

    // Keywords
    g.add_production(nts.iff_kw, vec![word("iff")], |cs| {
        ParseVal::Loc(cs[0].as_token().location.clone())
    });
    g.add_production(
        nts.iff_kw,
        vec![word("if"), word("and"), word("only"), word("if")],
        |cs| ParseVal::Loc(cs[0].as_token().location.clone()),
    );

    g.add_production(nts.an_kw, vec![word("a")], |cs| {
        ParseVal::Loc(cs[0].as_token().location.clone())
    });
    g.add_production(nts.an_kw, vec![word("an")], |cs| {
        ParseVal::Loc(cs[0].as_token().location.clone())
    });

    g.add_production(nts.for_all_kw, vec![word("for"), word("all")], |cs| {
        ParseVal::Loc(cs[0].as_token().location.clone())
    });
    g.add_production(nts.for_all_kw, vec![word("all")], |cs| {
        ParseVal::Loc(cs[0].as_token().location.clone())
    });
    g.add_production(nts.for_all_kw, vec![word("for"), word("every")], |cs| {
        ParseVal::Loc(cs[0].as_token().location.clone())
    });
    g.add_production(nts.for_all_kw, vec![word("every")], |cs| {
        ParseVal::Loc(cs[0].as_token().location.clone())
    });

    g.add_production(nts.such_that_kw, vec![word("such"), word("that")], |cs| {
        ParseVal::Loc(cs[0].as_token().location.clone())
    });
    g.add_production(
        nts.such_that_kw,
        vec![word("s"), sym("."), word("t"), sym(".")],
        |cs| ParseVal::Loc(cs[0].as_token().location.clone()),
    );

    g.add_production(nts.opt_we_have, vec![], |_| ParseVal::Unit);
    g.add_production(nts.opt_we_have, vec![word("we"), word("have")], |_| {
        ParseVal::Unit
    });
    g.add_production(
        nts.opt_we_have,
        vec![word("we"), word("have"), word("that")],
        |_| ParseVal::Unit,
    );

    g.add_production(nts.opt_then, vec![], |_| ParseVal::Unit);
    g.add_production(nts.opt_then, vec![word("then")], |_| ParseVal::Unit);

    g.add_production(nts.opt_write, vec![], |_| ParseVal::Unit);
    for seq in [
        vec![word("we"), word("write")],
        vec![word("write")],
        vec![word("we"), word("say")],
        vec![word("we"), word("say"), word("that")],
        vec![word("say")],
        vec![word("say"), word("that")],
    ] {
        g.add_production(nts.opt_write, seq, |_| ParseVal::Unit);
    }
}
