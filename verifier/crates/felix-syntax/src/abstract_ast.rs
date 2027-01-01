//! Complete Felix abstract syntax tree (`Felix.Syntax.Abstract`).

use felix_core::OpaqueInt;

use crate::location::Location;
use crate::token::Token;

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct Marker(pub String);

impl From<&str> for Marker {
    fn from(s: &str) -> Self {
        Self(s.to_string())
    }
}

impl From<String> for Marker {
    fn from(s: String) -> Self {
        Self(s)
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct StructSymbol(pub String);

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum VarSymbol {
    Named { location: Location, name: String },
    Fresh { location: Location, id: usize },
}

impl VarSymbol {
    pub fn named(location: Location, name: impl Into<String>) -> Self {
        Self::Named {
            location,
            name: name.into(),
        }
    }

    pub fn location(&self) -> &Location {
        match self {
            VarSymbol::Named { location, .. } | VarSymbol::Fresh { location, .. } => location,
        }
    }

    pub fn name_key(&self) -> String {
        match self {
            VarSymbol::Named { name, .. } => name.clone(),
            VarSymbol::Fresh { id, .. } => format!("?{id}"),
        }
    }
}

pub enum ConcreteType {
    Prop,
    Set,
    Arrow(Box<ConcreteType>, Box<ConcreteType>),
}

impl ConcreteType {
    pub fn arrow(dom: ConcreteType, cod: ConcreteType) -> Self {
        Self::Arrow(Box::new(dom), Box::new(cod))
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum Associativity {
    LeftAssoc,
    NonAssoc,
    RightAssoc,
}

/// A holey token pattern (`None` = argument hole, `Some(tok)` = literal token).
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct Pattern(pub Vec<Option<Token>>);

impl Pattern {
    pub fn from_holey(parts: Vec<Option<Token>>) -> Self {
        Self(parts)
    }

    pub fn arity(&self) -> usize {
        self.0.iter().filter(|p| p.is_none()).count()
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct SgPl<T> {
    pub sg: T,
    pub pl: T,
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct MixfixItem {
    pub pattern: Pattern,
    pub marker: Marker,
    pub assoc: Associativity,
}

pub type FunctionSymbol = MixfixItem;

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct RelationSymbol {
    pub token: Token,
    pub parameter_arity: usize,
    pub marker: Marker,
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct PrefixPredicate {
    pub command: String,
    pub arity: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum AdjectiveSide {
    Left,
    Right,
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum AdjectiveLexicalIdentity {
    User(Pattern),
    Intrinsic { pattern: Pattern, marker: Marker },
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct AdjectiveLexicalItem {
    pub side: AdjectiveSide,
    pub identity: AdjectiveLexicalIdentity,
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct LexicalItemSgPl {
    pub pattern: SgPl<Pattern>,
    pub marker: Marker,
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct VerbLexicalItem {
    pub sg: Pattern,
    pub pl: Pattern,
    pub marker: Marker,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum Sign {
    Positive,
    Negative,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum PropositionalConstant {
    Bottom,
    Top,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum Connective {
    Conjunction,
    Disjunction,
    Implication,
    Equivalence,
    ExclusiveOr,
    NegatedDisjunction,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum Quantifier {
    Universally,
    Existentially,
    Nonexistentially,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TypedExpression {
    Expr(Box<Expr>),
    Formula(Box<Formula>),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StructApplication<A> {
    pub phrase: LexicalItemSgPl,
    pub arguments: Vec<A>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum StructAggregateEntry {
    Positional(Expr),
    Named {
        location: Location,
        symbol: StructSymbol,
        value: Expr,
    },
}

/// Source information on an application lowered from a declared binder.
/// Slots are one-based. The final argument is the only scope of the index.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BindingNotation {
    pub command: String,
    pub marker: Marker,
    pub slot: usize,
    pub arity: usize,
}

pub enum Expr {
    Var(VarSymbol),
    NaturalNumeral(Location, u128),
    OpaqueInteger(Location, OpaqueInt),
    TypedConstant(Location, Token, ConcreteType),
    HigherApply(
        Location,
        Box<TypedExpression>,
        Box<TypedExpression>,
        Option<Box<BindingNotation>>,
    ),
    Lambda(Location, Vec<VarSymbol>, ConcreteType, Box<TypedExpression>),
    Select(Location, Option<ConcreteType>, Box<TypedExpression>),
    Op(Location, MixfixItem, Vec<Expr>),
    StructOp(Location, StructSymbol, Option<Box<Expr>>),
    FiniteSet(Location, Vec<Expr>),
    Sep(Location, VarSymbol, Box<Expr>, Box<Stmt>),
    Replace(
        Location,
        Box<Expr>,
        Vec<(VarSymbol, Expr)>,
        Option<Box<Stmt>>,
    ),
    ReplacePred(Location, VarSymbol, VarSymbol, Box<Expr>, Box<Stmt>),
    StructAggregate(
        Location,
        Option<StructApplication<Expr>>,
        Vec<StructAggregateEntry>,
    ),
    StructReduct(Location, StructApplication<Expr>, Box<Expr>),
    StructReconstruction(
        Location,
        StructApplication<Expr>,
        Box<Expr>,
        Vec<StructAggregateEntry>,
    ),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Relation {
    Symbol(Location, RelationSymbol, Vec<Expr>),
    Expr(Location, Box<Expr>),
}

pub enum Chain {
    Base {
        lhs: Vec<Expr>,
        sign: Sign,
        relation: Relation,
        rhs: Vec<Expr>,
    },
    Cons {
        lhs: Vec<Expr>,
        sign: Sign,
        relation: Relation,
        rest: Box<Chain>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Bound {
    Unbounded,
    Bounded {
        location: Location,
        sign: Sign,
        relation: Relation,
        target: Box<Expr>,
    },
}

pub enum Formula {
    Chain(Chain),
    SetMap(Location, Option<Marker>, Box<Expr>, Box<Expr>, Box<Expr>),
    Expression(Box<Expr>),
    Predicate(Location, PrefixPredicate, Marker, Vec<Expr>),
    Connected(Location, Connective, Box<Formula>, Box<Formula>),
    Neg(Location, Box<Formula>),
    Quantified(Location, Quantifier, Vec<VarSymbol>, Bound, Box<Formula>),
    TypedQuantified(
        Location,
        Quantifier,
        Vec<VarSymbol>,
        ConcreteType,
        Box<Formula>,
    ),
    Constant(Location, PropositionalConstant),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Noun<A = Term> {
    pub location: Location,
    pub item: LexicalItemSgPl,
    pub args: Vec<A>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AdjL<A = Term> {
    pub location: Location,
    pub item: AdjectiveLexicalItem,
    pub args: Vec<A>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum AdjR<A = Term> {
    Adj {
        location: Location,
        item: AdjectiveLexicalItem,
        args: Vec<A>,
    },
    AttrThat(Box<VerbPhrase<A>>),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Adj<A = Term> {
    pub location: Location,
    pub item: AdjectiveLexicalItem,
    pub args: Vec<A>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Verb<A = Term> {
    pub location: Location,
    pub item: VerbLexicalItem,
    pub args: Vec<A>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Fun<A = Term> {
    pub location: Location,
    pub phrase: LexicalItemSgPl,
    pub args: Vec<A>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum VerbPhrase<A = Term> {
    Verb(Verb<A>),
    Adj(Vec<Adj<A>>),
    VerbNot(Verb<A>),
    AdjNot(Vec<Adj<A>>),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NounPhrase<A = Term> {
    pub left_adjs: Vec<AdjL<A>>,
    pub noun: Noun<A>,
    pub names: Vec<VarSymbol>,
    pub bound: Bound,
    pub right_adjs: Vec<AdjR<A>>,
    pub such_that: Option<Box<Stmt>>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StructNounPhrase<A = Term> {
    pub left_modifiers: Vec<AdjL<A>>,
    pub core: StructApplication<A>,
    pub right_modifiers: Vec<AdjR<A>>,
    pub residual: Option<Box<Stmt>>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct QuantPhrase {
    pub quantifier: Quantifier,
    pub noun_phrase: NounPhrase,
}

pub enum Term {
    Expr(Expr),
    Fun(Fun),
    Iota(Location, VarSymbol, Box<Stmt>),
    Quantified(Quantifier, Location, Box<NounPhrase>),
}

pub enum Stmt {
    Formula(Formula),
    VerbPhrase {
        args: Vec<Term>,
        verb: VerbPhrase,
    },
    Noun {
        polarity: Sign,
        args: Vec<Term>,
        noun: Box<NounPhrase>,
    },
    Struct(Box<Term>, StructNounPhrase),
    ExactStruct(Box<Term>, StructApplication<Term>),
    Neg(Location, Box<Stmt>),
    Exists(Location, Box<NounPhrase>),
    Connected {
        connective: Connective,
        location: Option<Location>,
        left: Box<Stmt>,
        right: Box<Stmt>,
    },
    QuantPhrase {
        location: Location,
        phrase: QuantPhrase,
        body: Box<Stmt>,
    },
    SymbolicQuantified {
        location: Location,
        quantifier: Quantifier,
        vars: Vec<VarSymbol>,
        bound: Bound,
        such_that: Option<Box<Stmt>>,
        body: Box<Stmt>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Asm {
    Suppose(Stmt),
    LetNoun(Vec<VarSymbol>, NounPhrase),
    LetIn(Vec<VarSymbol>, Expr),
    LetThe(VarSymbol, Fun),
    LetEq(VarSymbol, Expr),
    LetStruct(Vec<VarSymbol>, StructNounPhrase),
    LetRelation(Vec<VarSymbol>, Relation, Expr),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SymbolPattern {
    pub symbol: FunctionSymbol,
    pub vars: Vec<VarSymbol>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DefnHead {
    Adj(VarSymbol, Adj<VarSymbol>),
    Verb(VarSymbol, Verb<VarSymbol>),
    Noun(VarSymbol, Noun<VarSymbol>),
    SymbolicPredicate(PrefixPredicate, Marker, Vec<VarSymbol>),
    Rel(VarSymbol, RelationSymbol, Vec<VarSymbol>, VarSymbol),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Defn {
    Predicate {
        assumptions: Vec<Asm>,
        head: DefnHead,
        body: Stmt,
    },
    Fun {
        assumptions: Vec<Asm>,
        head: Fun<VarSymbol>,
        symbolic_equiv: Option<Term>,
        body: Term,
        result_phrase: Option<NounPhrase>,
    },
    Op {
        assumptions: Vec<Asm>,
        head: SymbolPattern,
        body: Expr,
        result_phrase: Option<NounPhrase>,
    },
    TypedConstant {
        location: Location,
        token: Token,
        core_type: ConcreteType,
        binding: Option<Box<BindingNotation>>,
        body: TypedExpression,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Justification {
    Auto(Option<Vec<Marker>>),
    ObviousReferences(Vec<Marker>),
    SetExt,
    StructureExt,
    Extensionality,
    Implicit,
    Assumption,
    Definition,
    Notion,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FixBinder {
    Symbolic(Vec<VarSymbol>, Bound),
    Typed(Vec<VarSymbol>, ConcreteType),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProofEnd {
    Ordinary(Option<Location>),
    Witness(Location, Vec<TypedExpression>),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Case {
    pub case_of: Stmt,
    pub proof: Proof,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NamedCase {
    pub location: Location,
    pub name: String,
    pub proof: Proof,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CalcRelationLink {
    pub sign: Sign,
    pub relation: Relation,
    pub rhs: Expr,
    pub justification: Justification,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CalcQuantifier {
    pub vars: Vec<VarSymbol>,
    pub bound: Bound,
    pub such_that: Option<Box<Stmt>>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Calc {
    RelationCalculation(Expr, Vec<CalcRelationLink>),
    Biconditionals(Formula, Vec<(Formula, Justification)>),
}

#[allow(clippy::large_enum_variant)]
pub enum Proof {
    Omitted(Location),
    QedEnd(ProofEnd, Justification),
    Contradiction(Location, Justification),
    ByCase(Location, Vec<Case>),
    ByContradiction(Location, Box<Proof>),
    BySetInduction(Location, Option<Term>, Box<Proof>),
    ByOrdInduction(Location, Box<Proof>),
    ByStructuralInduction(Location, VarSymbol, Vec<NamedCase>),
    Assume(Location, Stmt, Box<Proof>),
    Fix(Location, Vec<FixBinder>, Option<Stmt>, Box<Proof>),
    Calc(Location, Option<CalcQuantifier>, Calc, Box<Proof>),
    TakeVar(
        Location,
        Vec<VarSymbol>,
        Bound,
        Stmt,
        Justification,
        Box<Proof>,
    ),
    TakeTyped(
        Location,
        Vec<VarSymbol>,
        ConcreteType,
        Stmt,
        Justification,
        Box<Proof>,
    ),
    TakeNoun(Location, NounPhrase, Justification, Box<Proof>),
    Have(Location, Stmt, Justification, Box<Proof>),
    Since(
        Location,
        Stmt,
        Justification,
        Location,
        Stmt,
        Justification,
        Box<Proof>,
    ),
    Suffices(Location, Stmt, Justification, Box<Proof>),
    Subclaim(Location, Stmt, Box<Proof>, Box<Proof>),
    Define(Location, VarSymbol, Expr, Box<Proof>),
    DefineTyped(
        Location,
        VarSymbol,
        ConcreteType,
        TypedExpression,
        Box<Proof>,
    ),
    DefineFunction(
        Location,
        VarSymbol,
        VarSymbol,
        Expr,
        VarSymbol,
        Expr,
        Box<Proof>,
    ),
    DefineFunctionLocal(
        Location,
        VarSymbol,
        VarSymbol,
        Expr,
        VarSymbol,
        VarSymbol,
        Vec<(Expr, Formula)>,
        Box<Proof>,
    ),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum ClaimKind {
    Proposition,
    Theorem,
    Lemma,
    Corollary,
    Composition,
    PlainClaim,
    Classification,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AxiomDecl {
    pub assumptions: Vec<Asm>,
    pub statement: Stmt,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClaimDecl {
    pub assumptions: Vec<Asm>,
    pub statement: Stmt,
}

#[derive(Clone, Debug, Eq, PartialEq)]
#[allow(clippy::large_enum_variant)]
pub enum SignatureHead {
    TypedConstant {
        location: Location,
        token: Token,
        core_type: ConcreteType,
    },
    Adj(VarSymbol, Adj<VarSymbol>),
    Symbolic(SymbolPattern, NounPhrase),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SignatureDecl {
    pub assumptions: Vec<Asm>,
    pub head: SignatureHead,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StructField {
    pub location: Location,
    pub label: Option<Marker>,
    pub symbol: StructSymbol,
    pub owner: Option<Expr>,
    pub spec: Option<Formula>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StructDecl {
    pub assumptions: Vec<Asm>,
    pub name: LexicalItemSgPl,
    pub subject: VarSymbol,
    pub params: Vec<VarSymbol>,
    pub parents: Vec<(StructApplication<Term>, Option<Marker>)>,
    pub fields: Vec<StructField>,
    pub axioms: Vec<(Marker, Stmt)>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ConstructionDecl {
    pub assumptions: Vec<Asm>,
    pub struct_app: StructApplication<Term>,
    pub head: SymbolPattern,
    pub body: Expr,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InstanceDecl {
    pub struct_app: StructApplication<Term>,
    pub token: Token,
    pub body: Expr,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InductiveIntro {
    pub premises: Vec<Formula>,
    pub conclusion: Formula,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InductiveDecl {
    pub head: SymbolPattern,
    pub carrier: Expr,
    pub intros: Vec<InductiveIntro>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DatatypeClause {
    pub name: Option<String>,
    pub element: Expr,
    pub target: Expr,
    pub bounds: Vec<(VarSymbol, Expr)>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DatatypeDecl {
    pub head: Expr,
    pub clauses: Vec<DatatypeClause>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
#[allow(clippy::large_enum_variant)]
pub enum RecursiveClause {
    Equation {
        name: Option<String>,
        lhs: Expr,
        rhs: Expr,
    },
    Equivalence {
        name: Option<String>,
        lhs: Formula,
        rhs: Stmt,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum RecursiveHead {
    Function(SymbolPattern),
    Predicate(PrefixPredicate, Marker, Vec<VarSymbol>),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RecursiveDecl {
    pub assumptions: Vec<Asm>,
    pub head: RecursiveHead,
    pub domain_var: VarSymbol,
    pub domain: Expr,
    pub clauses: Vec<RecursiveClause>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Block {
    Axiom {
        location: Location,
        title: Option<Vec<Token>>,
        marker: Marker,
        axiom: AxiomDecl,
    },
    Claim {
        kind: ClaimKind,
        location: Location,
        title: Option<Vec<Token>>,
        marker: Marker,
        claim: ClaimDecl,
    },
    Proof {
        start: Location,
        proof: Proof,
        end: Location,
    },
    Defn {
        location: Location,
        title: Option<Vec<Token>>,
        marker: Marker,
        defn: Defn,
    },
    Abbreviation {
        location: Location,
        title: Option<Vec<Token>>,
        marker: Marker,
        defn: Defn,
    },
    Signature {
        location: Location,
        title: Option<Vec<Token>>,
        marker: Marker,
        signature: SignatureDecl,
    },
    Struct {
        location: Location,
        title: Option<Vec<Token>>,
        marker: Marker,
        struct_decl: StructDecl,
    },
    Construction {
        location: Location,
        title: Option<Vec<Token>>,
        marker: Marker,
        construction: ConstructionDecl,
    },
    Instance {
        location: Location,
        title: Option<Vec<Token>>,
        marker: Marker,
        instance: InstanceDecl,
    },
    Inductive {
        location: Location,
        title: Option<Vec<Token>>,
        marker: Marker,
        inductive: InductiveDecl,
    },
    Datatype {
        location: Location,
        title: Option<Vec<Token>>,
        marker: Marker,
        datatype: DatatypeDecl,
    },
    RecursiveDefinition {
        location: Location,
        title: Option<Vec<Token>>,
        marker: Marker,
        recursive: RecursiveDecl,
    },
}

impl Block {
    pub fn location(&self) -> &Location {
        match self {
            Block::Axiom { location, .. }
            | Block::Claim { location, .. }
            | Block::Defn { location, .. }
            | Block::Abbreviation { location, .. }
            | Block::Signature { location, .. }
            | Block::Struct { location, .. }
            | Block::Construction { location, .. }
            | Block::Instance { location, .. }
            | Block::Inductive { location, .. }
            | Block::Datatype { location, .. }
            | Block::RecursiveDefinition { location, .. } => location,
            Block::Proof { start, .. } => start,
        }
    }
}

impl Relation {
    pub fn location(&self) -> &Location {
        match self {
            Self::Symbol(location, ..) | Self::Expr(location, ..) => location,
        }
    }
}

impl Expr {
    pub fn location(&self) -> &Location {
        match self {
            Self::Var(var) => var.location(),
            Self::NaturalNumeral(location, ..)
            | Self::OpaqueInteger(location, ..)
            | Self::TypedConstant(location, ..)
            | Self::HigherApply(location, ..)
            | Self::Lambda(location, ..)
            | Self::Select(location, ..)
            | Self::Op(location, ..)
            | Self::StructOp(location, ..)
            | Self::FiniteSet(location, ..)
            | Self::Sep(location, ..)
            | Self::Replace(location, ..)
            | Self::ReplacePred(location, ..)
            | Self::StructAggregate(location, ..)
            | Self::StructReduct(location, ..)
            | Self::StructReconstruction(location, ..) => location,
        }
    }
}

impl StructAggregateEntry {
    pub fn location(&self) -> &Location {
        match self {
            Self::Positional(expr) => expr.location(),
            Self::Named { location, .. } => location,
        }
    }
}

impl Chain {
    pub fn location(&self) -> &Location {
        match self {
            Self::Base { relation, .. } | Self::Cons { relation, .. } => relation.location(),
        }
    }
}

impl Bound {
    pub fn location(&self) -> Option<&Location> {
        match self {
            Self::Unbounded => None,
            Self::Bounded { location, .. } => Some(location),
        }
    }
}

impl Formula {
    pub fn location(&self) -> &Location {
        match self {
            Self::Chain(chain) => chain.location(),
            Self::SetMap(location, ..)
            | Self::Predicate(location, ..)
            | Self::Connected(location, ..)
            | Self::Neg(location, ..)
            | Self::Quantified(location, ..)
            | Self::TypedQuantified(location, ..)
            | Self::Constant(location, ..) => location,
            Self::Expression(expr) => expr.location(),
        }
    }
}

impl TypedExpression {
    pub fn location(&self) -> &Location {
        match self {
            Self::Expr(expr) => expr.location(),
            Self::Formula(formula) => formula.location(),
        }
    }
}

impl<A> VerbPhrase<A> {
    pub fn location(&self) -> Option<&Location> {
        match self {
            Self::Verb(verb) | Self::VerbNot(verb) => Some(&verb.location),
            Self::Adj(adjs) | Self::AdjNot(adjs) => adjs.first().map(|adj| &adj.location),
        }
    }
}

impl<A> NounPhrase<A> {
    pub fn location(&self) -> &Location {
        &self.noun.location
    }
}

impl Term {
    pub fn location(&self) -> &Location {
        match self {
            Self::Expr(expr) => expr.location(),
            Self::Fun(fun) => &fun.location,
            Self::Iota(location, ..) | Self::Quantified(_, location, _) => location,
        }
    }
}

impl Stmt {
    pub fn location(&self) -> Option<&Location> {
        match self {
            Self::Formula(formula) => Some(formula.location()),
            Self::VerbPhrase { args, verb } => {
                verb.location().or_else(|| args.first().map(Term::location))
            }
            Self::Noun { noun, .. } => Some(noun.location()),
            Self::Struct(term, _) | Self::ExactStruct(term, _) => Some(term.location()),
            Self::Neg(location, _)
            | Self::Exists(location, _)
            | Self::QuantPhrase { location, .. }
            | Self::SymbolicQuantified { location, .. } => Some(location),
            Self::Connected { location, .. } => location.as_ref(),
        }
    }
}

impl ProofEnd {
    pub fn location(&self) -> Option<&Location> {
        match self {
            Self::Ordinary(location) => location.as_ref(),
            Self::Witness(location, _) => Some(location),
        }
    }
}

impl Proof {
    pub fn location(&self) -> Option<&Location> {
        match self {
            Self::QedEnd(end, _) => end.location(),
            Self::Omitted(location)
            | Self::Contradiction(location, ..)
            | Self::ByCase(location, ..)
            | Self::ByContradiction(location, ..)
            | Self::BySetInduction(location, ..)
            | Self::ByOrdInduction(location, ..)
            | Self::ByStructuralInduction(location, ..)
            | Self::Assume(location, ..)
            | Self::Fix(location, ..)
            | Self::Calc(location, ..)
            | Self::TakeVar(location, ..)
            | Self::TakeTyped(location, ..)
            | Self::TakeNoun(location, ..)
            | Self::Have(location, ..)
            | Self::Since(location, ..)
            | Self::Suffices(location, ..)
            | Self::Subclaim(location, ..)
            | Self::Define(location, ..)
            | Self::DefineTyped(location, ..)
            | Self::DefineFunction(location, ..)
            | Self::DefineFunctionLocal(location, ..) => Some(location),
        }
    }
}

// ============================================================================
// Stack-safe iterative `Drop` for all mutually-recursive AST types (H9)
// ============================================================================

#[allow(clippy::large_enum_variant)]
enum DropNode {
    Type(ConcreteType),
    Expr(Expr),
    Chain(Chain),
    Formula(Formula),
    Term(Term),
    Stmt(Stmt),
    Proof(Proof),
}

fn trivial_loc() -> Location {
    Location::anonymous(0, 0)
}

fn trivial_expr() -> Expr {
    Expr::NaturalNumeral(trivial_loc(), 0)
}

fn trivial_formula() -> Formula {
    Formula::Constant(trivial_loc(), PropositionalConstant::Bottom)
}

fn trivial_stmt() -> Stmt {
    Stmt::Formula(trivial_formula())
}

fn trivial_term() -> Term {
    Term::Expr(trivial_expr())
}

fn trivial_proof() -> Proof {
    Proof::Omitted(trivial_loc())
}

fn trivial_chain() -> Chain {
    Chain::Base {
        lhs: Vec::new(),
        sign: Sign::Positive,
        relation: Relation::Symbol(
            trivial_loc(),
            RelationSymbol {
                token: Token::Symbol(String::new()),
                parameter_arity: 0,
                marker: Marker(String::new()),
            },
            Vec::new(),
        ),
        rhs: Vec::new(),
    }
}

fn dismantle_typed_expr(te: &mut TypedExpression, stack: &mut Vec<DropNode>) {
    match te {
        TypedExpression::Expr(b) => {
            stack.push(DropNode::Expr(std::mem::replace(
                b.as_mut(),
                trivial_expr(),
            )));
        }
        TypedExpression::Formula(b) => {
            stack.push(DropNode::Formula(std::mem::replace(
                b.as_mut(),
                trivial_formula(),
            )));
        }
    }
}

fn dismantle_relation(rel: &mut Relation, stack: &mut Vec<DropNode>) {
    match rel {
        Relation::Symbol(_, _, args) => {
            for e in std::mem::take(args) {
                stack.push(DropNode::Expr(e));
            }
        }
        Relation::Expr(_, b) => {
            stack.push(DropNode::Expr(std::mem::replace(
                b.as_mut(),
                trivial_expr(),
            )));
        }
    }
}

fn dismantle_bound(bound: &mut Bound, stack: &mut Vec<DropNode>) {
    if let Bound::Bounded {
        relation, target, ..
    } = bound
    {
        dismantle_relation(relation, stack);
        stack.push(DropNode::Expr(std::mem::replace(
            target.as_mut(),
            trivial_expr(),
        )));
    }
}

fn dismantle_entries(entries: &mut Vec<StructAggregateEntry>, stack: &mut Vec<DropNode>) {
    for mut entry in std::mem::take(entries) {
        match &mut entry {
            StructAggregateEntry::Positional(e) => {
                stack.push(DropNode::Expr(std::mem::replace(e, trivial_expr())));
            }
            StructAggregateEntry::Named { value, .. } => {
                stack.push(DropNode::Expr(std::mem::replace(value, trivial_expr())));
            }
        }
    }
}

fn dismantle_verb_phrase(vp: &mut VerbPhrase<Term>, stack: &mut Vec<DropNode>) {
    match vp {
        VerbPhrase::Verb(v) | VerbPhrase::VerbNot(v) => {
            for t in std::mem::take(&mut v.args) {
                stack.push(DropNode::Term(t));
            }
        }
        VerbPhrase::Adj(adjs) | VerbPhrase::AdjNot(adjs) => {
            for mut a in std::mem::take(adjs) {
                for t in std::mem::take(&mut a.args) {
                    stack.push(DropNode::Term(t));
                }
            }
        }
    }
}

fn dismantle_adj_r(adj: &mut AdjR<Term>, stack: &mut Vec<DropNode>) {
    match adj {
        AdjR::Adj { args, .. } => {
            for t in std::mem::take(args) {
                stack.push(DropNode::Term(t));
            }
        }
        AdjR::AttrThat(vp) => dismantle_verb_phrase(vp.as_mut(), stack),
    }
}

fn dismantle_noun_phrase(np: &mut NounPhrase<Term>, stack: &mut Vec<DropNode>) {
    for mut a in std::mem::take(&mut np.left_adjs) {
        for t in std::mem::take(&mut a.args) {
            stack.push(DropNode::Term(t));
        }
    }
    for t in std::mem::take(&mut np.noun.args) {
        stack.push(DropNode::Term(t));
    }
    dismantle_bound(&mut np.bound, stack);
    for mut a in std::mem::take(&mut np.right_adjs) {
        dismantle_adj_r(&mut a, stack);
    }
    if let Some(mut s) = np.such_that.take() {
        stack.push(DropNode::Stmt(std::mem::replace(
            s.as_mut(),
            trivial_stmt(),
        )));
    }
}

fn dismantle_struct_noun_phrase(snp: &mut StructNounPhrase<Term>, stack: &mut Vec<DropNode>) {
    for mut a in std::mem::take(&mut snp.left_modifiers) {
        for t in std::mem::take(&mut a.args) {
            stack.push(DropNode::Term(t));
        }
    }
    for t in std::mem::take(&mut snp.core.arguments) {
        stack.push(DropNode::Term(t));
    }
    for mut a in std::mem::take(&mut snp.right_modifiers) {
        dismantle_adj_r(&mut a, stack);
    }
    if let Some(mut s) = snp.residual.take() {
        stack.push(DropNode::Stmt(std::mem::replace(
            s.as_mut(),
            trivial_stmt(),
        )));
    }
}

fn dismantle_type(ty: &mut ConcreteType, stack: &mut Vec<DropNode>) {
    if let ConcreteType::Arrow(d, c) = ty {
        stack.push(DropNode::Type(std::mem::replace(
            d.as_mut(),
            ConcreteType::Set,
        )));
        stack.push(DropNode::Type(std::mem::replace(
            c.as_mut(),
            ConcreteType::Set,
        )));
    }
}

fn dismantle_expr(expr: &mut Expr, stack: &mut Vec<DropNode>) {
    match expr {
        Expr::Var(_) | Expr::NaturalNumeral(_, _) | Expr::OpaqueInteger(_, _) => {}
        Expr::TypedConstant(_, _, ty) => {
            stack.push(DropNode::Type(std::mem::replace(ty, ConcreteType::Set)));
        }
        Expr::HigherApply(_, a, b, _) => {
            dismantle_typed_expr(a.as_mut(), stack);
            dismantle_typed_expr(b.as_mut(), stack);
        }
        Expr::Lambda(_, _, ty, body) => {
            stack.push(DropNode::Type(std::mem::replace(ty, ConcreteType::Set)));
            dismantle_typed_expr(body.as_mut(), stack);
        }
        Expr::Select(_, opt_ty, body) => {
            if let Some(ty) = opt_ty.take() {
                stack.push(DropNode::Type(ty));
            }
            dismantle_typed_expr(body.as_mut(), stack);
        }
        Expr::Op(_, _, args) | Expr::FiniteSet(_, args) => {
            for e in std::mem::take(args) {
                stack.push(DropNode::Expr(e));
            }
        }
        Expr::StructOp(_, _, opt_owner) => {
            if let Some(mut b) = opt_owner.take() {
                stack.push(DropNode::Expr(std::mem::replace(
                    b.as_mut(),
                    trivial_expr(),
                )));
            }
        }
        Expr::Sep(_, _, dom, body) | Expr::ReplacePred(_, _, _, dom, body) => {
            stack.push(DropNode::Expr(std::mem::replace(
                dom.as_mut(),
                trivial_expr(),
            )));
            stack.push(DropNode::Stmt(std::mem::replace(
                body.as_mut(),
                trivial_stmt(),
            )));
        }
        Expr::Replace(_, term_expr, bounds, opt_stmt) => {
            stack.push(DropNode::Expr(std::mem::replace(
                term_expr.as_mut(),
                trivial_expr(),
            )));
            for (_, e) in std::mem::take(bounds) {
                stack.push(DropNode::Expr(e));
            }
            if let Some(mut s) = opt_stmt.take() {
                stack.push(DropNode::Stmt(std::mem::replace(
                    s.as_mut(),
                    trivial_stmt(),
                )));
            }
        }
        Expr::StructAggregate(_, opt_app, entries) => {
            if let Some(mut app) = opt_app.take() {
                for e in std::mem::take(&mut app.arguments) {
                    stack.push(DropNode::Expr(e));
                }
            }
            dismantle_entries(entries, stack);
        }
        Expr::StructReduct(_, app, base) => {
            for e in std::mem::take(&mut app.arguments) {
                stack.push(DropNode::Expr(e));
            }
            stack.push(DropNode::Expr(std::mem::replace(
                base.as_mut(),
                trivial_expr(),
            )));
        }
        Expr::StructReconstruction(_, app, base, entries) => {
            for e in std::mem::take(&mut app.arguments) {
                stack.push(DropNode::Expr(e));
            }
            stack.push(DropNode::Expr(std::mem::replace(
                base.as_mut(),
                trivial_expr(),
            )));
            dismantle_entries(entries, stack);
        }
    }
}

fn dismantle_chain(chain: &mut Chain, stack: &mut Vec<DropNode>) {
    match chain {
        Chain::Base {
            lhs, relation, rhs, ..
        } => {
            for e in std::mem::take(lhs) {
                stack.push(DropNode::Expr(e));
            }
            dismantle_relation(relation, stack);
            for e in std::mem::take(rhs) {
                stack.push(DropNode::Expr(e));
            }
        }
        Chain::Cons {
            lhs,
            relation,
            rest,
            ..
        } => {
            for e in std::mem::take(lhs) {
                stack.push(DropNode::Expr(e));
            }
            dismantle_relation(relation, stack);
            stack.push(DropNode::Chain(std::mem::replace(
                rest.as_mut(),
                trivial_chain(),
            )));
        }
    }
}

fn dismantle_formula(formula: &mut Formula, stack: &mut Vec<DropNode>) {
    match formula {
        Formula::Constant(_, _) => {}
        Formula::Chain(c) => {
            stack.push(DropNode::Chain(std::mem::replace(c, trivial_chain())));
        }
        Formula::SetMap(_, _, a, b, c) => {
            stack.push(DropNode::Expr(std::mem::replace(
                a.as_mut(),
                trivial_expr(),
            )));
            stack.push(DropNode::Expr(std::mem::replace(
                b.as_mut(),
                trivial_expr(),
            )));
            stack.push(DropNode::Expr(std::mem::replace(
                c.as_mut(),
                trivial_expr(),
            )));
        }
        Formula::Expression(e) => {
            stack.push(DropNode::Expr(std::mem::replace(
                e.as_mut(),
                trivial_expr(),
            )));
        }
        Formula::Predicate(_, _, _, args) => {
            for e in std::mem::take(args) {
                stack.push(DropNode::Expr(e));
            }
        }
        Formula::Connected(_, _, l, r) => {
            stack.push(DropNode::Formula(std::mem::replace(
                l.as_mut(),
                trivial_formula(),
            )));
            stack.push(DropNode::Formula(std::mem::replace(
                r.as_mut(),
                trivial_formula(),
            )));
        }
        Formula::Neg(_, f) => {
            stack.push(DropNode::Formula(std::mem::replace(
                f.as_mut(),
                trivial_formula(),
            )));
        }
        Formula::Quantified(_, _, _, bound, f) => {
            dismantle_bound(bound, stack);
            stack.push(DropNode::Formula(std::mem::replace(
                f.as_mut(),
                trivial_formula(),
            )));
        }
        Formula::TypedQuantified(_, _, _, ty, f) => {
            stack.push(DropNode::Type(std::mem::replace(ty, ConcreteType::Set)));
            stack.push(DropNode::Formula(std::mem::replace(
                f.as_mut(),
                trivial_formula(),
            )));
        }
    }
}

fn dismantle_term(term: &mut Term, stack: &mut Vec<DropNode>) {
    match term {
        Term::Expr(e) => {
            stack.push(DropNode::Expr(std::mem::replace(e, trivial_expr())));
        }
        Term::Fun(f) => {
            for t in std::mem::take(&mut f.args) {
                stack.push(DropNode::Term(t));
            }
        }
        Term::Iota(_, _, s) => {
            stack.push(DropNode::Stmt(std::mem::replace(
                s.as_mut(),
                trivial_stmt(),
            )));
        }
        Term::Quantified(_, _, np) => {
            dismantle_noun_phrase(np.as_mut(), stack);
        }
    }
}

fn dismantle_stmt(stmt: &mut Stmt, stack: &mut Vec<DropNode>) {
    match stmt {
        Stmt::Formula(f) => {
            stack.push(DropNode::Formula(std::mem::replace(f, trivial_formula())));
        }
        Stmt::VerbPhrase { args, verb } => {
            for t in std::mem::take(args) {
                stack.push(DropNode::Term(t));
            }
            dismantle_verb_phrase(verb, stack);
        }
        Stmt::Noun { args, noun, .. } => {
            for t in std::mem::take(args) {
                stack.push(DropNode::Term(t));
            }
            dismantle_noun_phrase(noun.as_mut(), stack);
        }
        Stmt::Struct(t, snp) => {
            stack.push(DropNode::Term(std::mem::replace(
                t.as_mut(),
                trivial_term(),
            )));
            dismantle_struct_noun_phrase(snp, stack);
        }
        Stmt::ExactStruct(t, app) => {
            stack.push(DropNode::Term(std::mem::replace(
                t.as_mut(),
                trivial_term(),
            )));
            for a in std::mem::take(&mut app.arguments) {
                stack.push(DropNode::Term(a));
            }
        }
        Stmt::Neg(_, s) => {
            stack.push(DropNode::Stmt(std::mem::replace(
                s.as_mut(),
                trivial_stmt(),
            )));
        }
        Stmt::Exists(_, np) => {
            dismantle_noun_phrase(np.as_mut(), stack);
        }
        Stmt::Connected { left, right, .. } => {
            stack.push(DropNode::Stmt(std::mem::replace(
                left.as_mut(),
                trivial_stmt(),
            )));
            stack.push(DropNode::Stmt(std::mem::replace(
                right.as_mut(),
                trivial_stmt(),
            )));
        }
        Stmt::QuantPhrase { phrase, body, .. } => {
            dismantle_noun_phrase(&mut phrase.noun_phrase, stack);
            stack.push(DropNode::Stmt(std::mem::replace(
                body.as_mut(),
                trivial_stmt(),
            )));
        }
        Stmt::SymbolicQuantified {
            bound,
            such_that,
            body,
            ..
        } => {
            dismantle_bound(bound, stack);
            if let Some(mut s) = such_that.take() {
                stack.push(DropNode::Stmt(std::mem::replace(
                    s.as_mut(),
                    trivial_stmt(),
                )));
            }
            stack.push(DropNode::Stmt(std::mem::replace(
                body.as_mut(),
                trivial_stmt(),
            )));
        }
    }
}

fn dismantle_proof(proof: &mut Proof, stack: &mut Vec<DropNode>) {
    match proof {
        Proof::Omitted(_) | Proof::Contradiction(_, _) => {}
        Proof::QedEnd(end, _) => {
            if let ProofEnd::Witness(_, exprs) = end {
                for mut te in std::mem::take(exprs) {
                    dismantle_typed_expr(&mut te, stack);
                }
            }
        }
        Proof::ByCase(_, cases) => {
            for mut c in std::mem::take(cases) {
                stack.push(DropNode::Stmt(std::mem::replace(
                    &mut c.case_of,
                    trivial_stmt(),
                )));
                stack.push(DropNode::Proof(std::mem::replace(
                    &mut c.proof,
                    trivial_proof(),
                )));
            }
        }
        Proof::ByContradiction(_, p) | Proof::ByOrdInduction(_, p) => {
            stack.push(DropNode::Proof(std::mem::replace(
                p.as_mut(),
                trivial_proof(),
            )));
        }
        Proof::BySetInduction(_, opt_t, p) => {
            if let Some(t) = opt_t.take() {
                stack.push(DropNode::Term(t));
            }
            stack.push(DropNode::Proof(std::mem::replace(
                p.as_mut(),
                trivial_proof(),
            )));
        }
        Proof::ByStructuralInduction(_, _, cases) => {
            for mut c in std::mem::take(cases) {
                stack.push(DropNode::Proof(std::mem::replace(
                    &mut c.proof,
                    trivial_proof(),
                )));
            }
        }
        Proof::Assume(_, s, p) | Proof::Have(_, s, _, p) | Proof::Suffices(_, s, _, p) => {
            stack.push(DropNode::Stmt(std::mem::replace(s, trivial_stmt())));
            stack.push(DropNode::Proof(std::mem::replace(
                p.as_mut(),
                trivial_proof(),
            )));
        }
        Proof::Fix(_, binders, opt_s, p) => {
            for mut b in std::mem::take(binders) {
                match &mut b {
                    FixBinder::Symbolic(_, bound) => dismantle_bound(bound, stack),
                    FixBinder::Typed(_, ty) => {
                        stack.push(DropNode::Type(std::mem::replace(ty, ConcreteType::Set)));
                    }
                }
            }
            if let Some(s) = opt_s.take() {
                stack.push(DropNode::Stmt(s));
            }
            stack.push(DropNode::Proof(std::mem::replace(
                p.as_mut(),
                trivial_proof(),
            )));
        }
        Proof::Calc(_, opt_q, calc, p) => {
            if let Some(mut q) = opt_q.take() {
                dismantle_bound(&mut q.bound, stack);
                if let Some(mut s) = q.such_that.take() {
                    stack.push(DropNode::Stmt(std::mem::replace(
                        s.as_mut(),
                        trivial_stmt(),
                    )));
                }
            }
            match calc {
                Calc::RelationCalculation(start, links) => {
                    stack.push(DropNode::Expr(std::mem::replace(start, trivial_expr())));
                    for mut link in std::mem::take(links) {
                        dismantle_relation(&mut link.relation, stack);
                        stack.push(DropNode::Expr(std::mem::replace(
                            &mut link.rhs,
                            trivial_expr(),
                        )));
                    }
                }
                Calc::Biconditionals(start, rest) => {
                    stack.push(DropNode::Formula(std::mem::replace(
                        start,
                        trivial_formula(),
                    )));
                    for (f, _) in std::mem::take(rest) {
                        stack.push(DropNode::Formula(f));
                    }
                }
            }
            stack.push(DropNode::Proof(std::mem::replace(
                p.as_mut(),
                trivial_proof(),
            )));
        }
        Proof::TakeVar(_, _, bound, s, _, p) => {
            dismantle_bound(bound, stack);
            stack.push(DropNode::Stmt(std::mem::replace(s, trivial_stmt())));
            stack.push(DropNode::Proof(std::mem::replace(
                p.as_mut(),
                trivial_proof(),
            )));
        }
        Proof::TakeTyped(_, _, ty, s, _, p) => {
            stack.push(DropNode::Type(std::mem::replace(ty, ConcreteType::Set)));
            stack.push(DropNode::Stmt(std::mem::replace(s, trivial_stmt())));
            stack.push(DropNode::Proof(std::mem::replace(
                p.as_mut(),
                trivial_proof(),
            )));
        }
        Proof::TakeNoun(_, np, _, p) => {
            dismantle_noun_phrase(np, stack);
            stack.push(DropNode::Proof(std::mem::replace(
                p.as_mut(),
                trivial_proof(),
            )));
        }
        Proof::Since(_, s1, _, _, s2, _, p) => {
            stack.push(DropNode::Stmt(std::mem::replace(s1, trivial_stmt())));
            stack.push(DropNode::Stmt(std::mem::replace(s2, trivial_stmt())));
            stack.push(DropNode::Proof(std::mem::replace(
                p.as_mut(),
                trivial_proof(),
            )));
        }
        Proof::Subclaim(_, s, p1, p2) => {
            stack.push(DropNode::Stmt(std::mem::replace(s, trivial_stmt())));
            stack.push(DropNode::Proof(std::mem::replace(
                p1.as_mut(),
                trivial_proof(),
            )));
            stack.push(DropNode::Proof(std::mem::replace(
                p2.as_mut(),
                trivial_proof(),
            )));
        }
        Proof::Define(_, _, e, p) => {
            stack.push(DropNode::Expr(std::mem::replace(e, trivial_expr())));
            stack.push(DropNode::Proof(std::mem::replace(
                p.as_mut(),
                trivial_proof(),
            )));
        }
        Proof::DefineTyped(_, _, ty, te, p) => {
            stack.push(DropNode::Type(std::mem::replace(ty, ConcreteType::Set)));
            dismantle_typed_expr(te, stack);
            stack.push(DropNode::Proof(std::mem::replace(
                p.as_mut(),
                trivial_proof(),
            )));
        }
        Proof::DefineFunction(_, _, _, dom, _, body, p) => {
            stack.push(DropNode::Expr(std::mem::replace(dom, trivial_expr())));
            stack.push(DropNode::Expr(std::mem::replace(body, trivial_expr())));
            stack.push(DropNode::Proof(std::mem::replace(
                p.as_mut(),
                trivial_proof(),
            )));
        }
        Proof::DefineFunctionLocal(_, _, _, dom, _, _, branches, p) => {
            stack.push(DropNode::Expr(std::mem::replace(dom, trivial_expr())));
            for (e, f) in std::mem::take(branches) {
                stack.push(DropNode::Expr(e));
                stack.push(DropNode::Formula(f));
            }
            stack.push(DropNode::Proof(std::mem::replace(
                p.as_mut(),
                trivial_proof(),
            )));
        }
    }
}

fn drain_ast(mut stack: Vec<DropNode>) {
    while let Some(mut node) = stack.pop() {
        match &mut node {
            DropNode::Type(ty) => dismantle_type(ty, &mut stack),
            DropNode::Expr(e) => dismantle_expr(e, &mut stack),
            DropNode::Chain(c) => dismantle_chain(c, &mut stack),
            DropNode::Formula(f) => dismantle_formula(f, &mut stack),
            DropNode::Term(t) => dismantle_term(t, &mut stack),
            DropNode::Stmt(s) => dismantle_stmt(s, &mut stack),
            DropNode::Proof(p) => dismantle_proof(p, &mut stack),
        }
        // `node` now holds only empty collections and trivial leaf children, so
        // dropping it here performs at most one non-recursive pass.
    }
}

impl Drop for ConcreteType {
    fn drop(&mut self) {
        if matches!(self, ConcreteType::Set | ConcreteType::Prop) {
            return;
        }
        let mut stack = Vec::new();
        dismantle_type(self, &mut stack);
        if !stack.is_empty() {
            drain_ast(stack);
        }
    }
}

impl Drop for Expr {
    fn drop(&mut self) {
        if matches!(
            self,
            Expr::Var(_) | Expr::NaturalNumeral(_, _) | Expr::OpaqueInteger(_, _)
        ) {
            return;
        }
        let mut stack = Vec::new();
        dismantle_expr(self, &mut stack);
        if !stack.is_empty() {
            drain_ast(stack);
        }
    }
}

impl Drop for Chain {
    fn drop(&mut self) {
        if matches!(
            self,
            Chain::Base {
                lhs,
                relation: Relation::Symbol(_, _, args),
                rhs,
                ..
            } if lhs.is_empty() && args.is_empty() && rhs.is_empty()
        ) {
            return;
        }
        let mut stack = Vec::new();
        dismantle_chain(self, &mut stack);
        if !stack.is_empty() {
            drain_ast(stack);
        }
    }
}

impl Drop for Formula {
    fn drop(&mut self) {
        if matches!(self, Formula::Constant(_, _)) {
            return;
        }
        let mut stack = Vec::new();
        dismantle_formula(self, &mut stack);
        if !stack.is_empty() {
            drain_ast(stack);
        }
    }
}

impl Drop for Term {
    fn drop(&mut self) {
        if matches!(self, Term::Expr(Expr::NaturalNumeral(_, _))) {
            return;
        }
        let mut stack = Vec::new();
        dismantle_term(self, &mut stack);
        if !stack.is_empty() {
            drain_ast(stack);
        }
    }
}

impl Drop for Stmt {
    fn drop(&mut self) {
        if matches!(self, Stmt::Formula(Formula::Constant(_, _))) {
            return;
        }
        let mut stack = Vec::new();
        dismantle_stmt(self, &mut stack);
        if !stack.is_empty() {
            drain_ast(stack);
        }
    }
}

impl Drop for Proof {
    fn drop(&mut self) {
        if matches!(self, Proof::Omitted(_) | Proof::Contradiction(_, _)) {
            return;
        }
        let mut stack = Vec::new();
        dismantle_proof(self, &mut stack);
        if !stack.is_empty() {
            drain_ast(stack);
        }
    }
}

#[cfg(test)]
mod location_tests {
    use super::*;
    use crate::location::SourceDescriptor;

    fn loc(line: usize, col: usize) -> Location {
        Location::new(SourceDescriptor::new("test.tex"), line, col)
    }

    #[test]
    fn ast_location_helpers_return_canonical_locations() {
        let var_named = VarSymbol::named(loc(1, 2), "x");
        assert_eq!(var_named.location(), &loc(1, 2));
        let var_fresh = VarSymbol::Fresh {
            location: loc(1, 5),
            id: 0,
        };
        assert_eq!(var_fresh.location(), &loc(1, 5));

        let expr_var = Expr::Var(var_named.clone());
        assert_eq!(expr_var.location(), &loc(1, 2));
        let expr_num = Expr::NaturalNumeral(loc(2, 3), 7);
        assert_eq!(expr_num.location(), &loc(2, 3));

        let rel_expr = Relation::Expr(loc(3, 4), Box::new(expr_num.clone()));
        assert_eq!(rel_expr.location(), &loc(3, 4));

        let chain = Chain::Base {
            lhs: vec![expr_var.clone()],
            sign: Sign::Positive,
            relation: rel_expr.clone(),
            rhs: vec![expr_num.clone()],
        };
        assert_eq!(chain.location(), &loc(3, 4));

        let formula_chain = Formula::Chain(chain);
        assert_eq!(formula_chain.location(), &loc(3, 4));
        let formula_expr = Formula::Expression(Box::new(expr_var.clone()));
        assert_eq!(formula_expr.location(), &loc(1, 2));
        let formula_const = Formula::Constant(loc(4, 1), PropositionalConstant::Top);
        assert_eq!(formula_const.location(), &loc(4, 1));

        let te_expr = TypedExpression::Expr(Box::new(expr_num.clone()));
        assert_eq!(te_expr.location(), &loc(2, 3));
        let te_formula = TypedExpression::Formula(Box::new(formula_const.clone()));
        assert_eq!(te_formula.location(), &loc(4, 1));

        let bound_unbounded = Bound::Unbounded;
        assert_eq!(bound_unbounded.location(), None);
        let bound_bounded = Bound::Bounded {
            location: loc(5, 6),
            sign: Sign::Positive,
            relation: rel_expr,
            target: Box::new(expr_var.clone()),
        };
        assert_eq!(bound_bounded.location(), Some(&loc(5, 6)));

        let noun = Noun {
            location: loc(6, 7),
            item: LexicalItemSgPl {
                pattern: SgPl {
                    sg: Pattern(vec![Some(Token::Word("set".into()))]),
                    pl: Pattern(vec![Some(Token::Word("sets".into()))]),
                },
                marker: Marker::from("set"),
            },
            args: Vec::<Term>::new(),
        };
        let np = NounPhrase {
            left_adjs: Vec::new(),
            noun,
            names: Vec::new(),
            bound: Bound::Unbounded,
            right_adjs: Vec::new(),
            such_that: None,
        };
        assert_eq!(np.location(), &loc(6, 7));

        let term_expr = Term::Expr(expr_num.clone());
        assert_eq!(term_expr.location(), &loc(2, 3));
        let term_quant = Term::Quantified(Quantifier::Universally, loc(7, 8), Box::new(np.clone()));
        assert_eq!(term_quant.location(), &loc(7, 8));

        let stmt_formula = Stmt::Formula(formula_const.clone());
        assert_eq!(stmt_formula.location(), Some(&loc(4, 1)));
        let stmt_noun = Stmt::Noun {
            polarity: Sign::Positive,
            args: vec![term_expr.clone()],
            noun: Box::new(np),
        };
        assert_eq!(stmt_noun.location(), Some(&loc(6, 7)));
        let stmt_conn_none = Stmt::Connected {
            connective: Connective::Conjunction,
            location: None,
            left: Box::new(Stmt::Formula(formula_const.clone())),
            right: Box::new(Stmt::Formula(formula_const)),
        };
        assert_eq!(stmt_conn_none.location(), None);
        let stmt_conn_some = Stmt::Connected {
            connective: Connective::Implication,
            location: Some(loc(8, 9)),
            left: Box::new(stmt_formula),
            right: Box::new(stmt_noun),
        };
        assert_eq!(stmt_conn_some.location(), Some(&loc(8, 9)));

        let proof_implicit = Proof::QedEnd(ProofEnd::Ordinary(None), Justification::Implicit);
        assert_eq!(proof_implicit.location(), None);
        let proof_witness = Proof::QedEnd(
            ProofEnd::Witness(loc(9, 10), vec![te_expr]),
            Justification::Implicit,
        );
        assert_eq!(proof_witness.location(), Some(&loc(9, 10)));
        let proof_omitted = Proof::Omitted(loc(10, 11));
        assert_eq!(proof_omitted.location(), Some(&loc(10, 11)));
    }
}
