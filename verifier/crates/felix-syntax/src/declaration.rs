//! Logical declarations and a canonical encoding for prefix comparison.
//!
//! The verification context supplies the compiler, policy, module identity,
//! prelude role and ordered import keys. This encoder adds precisely the
//! *local* syntax in effect as each declaration is parsed. In particular the
//! grammar filtered for a whole file depends on future tokens and must never
//! serve as an identity for an earlier prefix.

use std::collections::BTreeMap;
use std::ops::Range;

use crate::abstract_ast::*;
use crate::adapt::SourceFixity;
use crate::{ConnectiveSyntax, Lexicon, Location, PlannedModuleLexicon, Token};
use felix_core::OpaqueInt;

/// Half-open block ranges for the checker's declaration transactions.
/// Only a pending claim or realization can own a following proof. Stray
/// proofs form separate (invalid) units, so they cannot swallow a preceding
/// valid declaration or move the point of a diagnostic.
pub fn declaration_ranges(blocks: &[Block]) -> impl Iterator<Item = Range<usize>> + '_ {
    let mut next = 0;
    std::iter::from_fn(move || {
        let start = next;
        let admits_proof = match blocks.get(start)? {
            Block::Claim { .. } | Block::Construction { .. } | Block::Instance { .. } => true,
            Block::Proof { .. }
            | Block::Axiom { .. }
            | Block::Defn { .. }
            | Block::Abbreviation { .. }
            | Block::Signature { .. }
            | Block::Struct { .. }
            | Block::Inductive { .. }
            | Block::Datatype { .. }
            | Block::RecursiveDefinition { .. } => false,
        };
        next += 1;
        if admits_proof && matches!(blocks.get(next), Some(Block::Proof { .. })) {
            next += 1;
        }
        Some(start..next)
    })
}

impl PlannedModuleLexicon {
    /// Visit declarations from a full parse of this module in source order.
    /// Each byte slice contains a single declaration (including its optional
    /// proof), suitable for chaining into the caller's previous digest. Use
    /// the range to recover current locations from the original blocks.
    ///
    /// # Panics
    /// If the caller passes a partial parse instead of all module blocks.
    pub fn encode_declarations(&self, blocks: &[Block], mut emit: impl FnMut(Range<usize>, &[u8])) {
        assert_eq!(blocks.len(), self.scan().chunks.len());
        let mut deltas = self.chunk_deltas().iter().peekable();
        let mut out = Encoder::default();
        for range in declaration_ranges(blocks) {
            out.bytes.clear();
            out.bytes.extend_from_slice(b"felix-declaration-v1\0");
            out.length(range.len());
            for i in range.clone() {
                out.optional(self.scan().chunk_fixities.get(i).and_then(Option::as_ref));
                out.optional(
                    deltas
                        .next_if(|(index, _)| *index == i)
                        .map(|(_, delta)| delta),
                );
                out.encode(&blocks[i]);
            }
            emit(range, &out.bytes);
        }
    }
}

// A stack of borrowed AST nodes avoids recursion even for long proof chains
// and higher-order types. Data is fixed-width or length-prefixed and follows
// field order. No Debug strings, native-width numbers or std::hash encoding.
#[derive(Default)]
struct Encoder<'a> {
    bytes: Vec<u8>,
    pending: Vec<&'a dyn Encode>,
}

impl<'a> Encoder<'a> {
    fn encode(&mut self, node: &'a dyn Encode) {
        self.pending.push(node);
        while let Some(next) = self.pending.pop() {
            next.write(self);
        }
    }

    fn optional<T: Encode>(&mut self, value: Option<&'a T>) {
        self.bytes.push(u8::from(value.is_some()));
        if let Some(value) = value {
            self.encode(value);
        }
    }

    fn length(&mut self, n: usize) {
        self.bytes.extend_from_slice(&(n as u64).to_be_bytes());
    }

    fn fields(&mut self, items: &[&'a dyn Encode]) {
        self.pending.extend(items.iter().rev().copied());
    }
}

trait Encode {
    fn write<'a>(&'a self, out: &mut Encoder<'a>);
}

impl<T: Encode> Encode for Box<T> {
    fn write<'a>(&'a self, out: &mut Encoder<'a>) {
        out.pending.push(self.as_ref());
    }
}

impl<T: Encode> Encode for Vec<T> {
    fn write<'a>(&'a self, out: &mut Encoder<'a>) {
        out.length(self.len());
        for item in self.iter().rev() {
            out.pending.push(item);
        }
    }
}

impl<K: Encode, V: Encode> Encode for BTreeMap<K, V> {
    fn write<'a>(&'a self, out: &mut Encoder<'a>) {
        out.length(self.len());
        for (key, value) in self.iter().rev() {
            out.fields(&[key, value]);
        }
    }
}

impl<T: Encode> Encode for Option<T> {
    fn write<'a>(&'a self, out: &mut Encoder<'a>) {
        out.bytes.push(u8::from(self.is_some()));
        if let Some(item) = self {
            out.pending.push(item);
        }
    }
}

impl<A: Encode, B: Encode> Encode for (A, B) {
    fn write<'a>(&'a self, out: &mut Encoder<'a>) {
        out.fields(&[&self.0, &self.1]);
    }
}

impl<A: Encode, B: Encode, C: Encode> Encode for (A, B, C) {
    fn write<'a>(&'a self, out: &mut Encoder<'a>) {
        out.fields(&[&self.0, &self.1, &self.2]);
    }
}

impl Encode for Location {
    fn write<'a>(&'a self, _: &mut Encoder<'a>) {}
}

impl Encode for String {
    fn write<'a>(&'a self, out: &mut Encoder<'a>) {
        out.length(self.len());
        out.bytes.extend_from_slice(self.as_bytes());
    }
}

impl Encode for usize {
    fn write<'a>(&'a self, out: &mut Encoder<'a>) {
        out.length(*self);
    }
}

impl Encode for u128 {
    fn write<'a>(&'a self, out: &mut Encoder<'a>) {
        out.bytes.extend_from_slice(&self.to_be_bytes());
    }
}

impl Encode for OpaqueInt {
    fn write<'a>(&'a self, out: &mut Encoder<'a>) {
        out.bytes.extend_from_slice(&self.0.to_be_bytes());
    }
}

// Both record and variant patterns are deliberately exhaustive. Adding a
// field or alternative to the AST requires a corresponding encoding decision.
// Explicit tags are checked for uniqueness by the compiler.
macro_rules! record {
    ($ty:ident $(<$arg:ident>)? { $($field:ident),+ $(,)? }) => {
        impl $(<$arg: Encode>)? Encode for $ty $(<$arg>)? {
            fn write<'a>(&'a self, out: &mut Encoder<'a>) {
                let Self { $($field),+ } = self;
                out.fields(&[$($field),+]);
            }
        }
    };
    ($ty:ident) => {
        impl Encode for $ty {
            fn write<'a>(&'a self, out: &mut Encoder<'a>) {
                let Self(value) = self;
                out.pending.push(value);
            }
        }
    };
}

macro_rules! variants {
    ($ty:ident $(<$arg:ident>)? {
        $($tag:literal => $variant:ident $(($($tuple:ident),+))? $({$($field:ident),+})?),+ $(,)?
    }) => {
        impl $(<$arg: Encode>)? Encode for $ty $(<$arg>)? {
            fn write<'a>(&'a self, out: &mut Encoder<'a>) {
                #[allow(clippy::enum_variant_names)] // Mirror the source enum.
                #[repr(u8)]
                enum Tag {
                    $($variant = $tag),+
                }
                match self {
                    $(Self::$variant $(($($tuple),+))? $({$($field),+})? => {
                        out.bytes.push(Tag::$variant as u8);
                        $(out.fields(&[$($tuple),+]);)?
                        $(out.fields(&[$($field),+]);)?
                    }),+
                }
            }
        }
    };
}

variants!(Token {
    0 => Word(s), 1 => Variable(s), 2 => Symbol(s), 3 => Integer(n),
    4 => Command(s), 5 => NamedItem(s), 6 => CaseHeading(s),
    7 => CommandReference(command, refs), 8 => Label(s), 9 => Ref(refs),
    10 => BeginEnv(name), 11 => EndEnv(name), 12 => ParenL, 13 => ParenR,
    14 => BracketL, 15 => BracketR, 16 => VisibleBraceL, 17 => VisibleBraceR,
    18 => InvisibleBraceL, 19 => InvisibleBraceR,
});
record!(Marker);
record!(StructSymbol);
record!(Pattern);
variants!(VarSymbol { 0 => Named {location, name}, 1 => Fresh {location, id} });
variants!(ConcreteType { 0 => Prop, 1 => Set, 2 => Arrow(domain, codomain) });
variants!(Associativity { 0 => LeftAssoc, 1 => NonAssoc, 2 => RightAssoc });
record!(SgPl<T> { sg, pl });
record!(MixfixItem {
    pattern,
    marker,
    assoc
});
record!(RelationSymbol {
    token,
    parameter_arity,
    marker
});
record!(PrefixPredicate { command, arity });
variants!(AdjectiveSide { 0 => Left, 1 => Right });
variants!(AdjectiveLexicalIdentity {
    0 => User(pattern), 1 => Intrinsic {pattern, marker},
});
record!(AdjectiveLexicalItem { side, identity });
record!(LexicalItemSgPl { pattern, marker });
record!(VerbLexicalItem { sg, pl, marker });
record!(BindingNotation {
    command,
    marker,
    slot,
    arity
});
variants!(Sign { 0 => Positive, 1 => Negative });
variants!(PropositionalConstant { 0 => Bottom, 1 => Top });
variants!(Connective {
    0 => Conjunction, 1 => Disjunction, 2 => Implication, 3 => Equivalence,
    4 => ExclusiveOr, 5 => NegatedDisjunction,
});
variants!(Quantifier { 0 => Universally, 1 => Existentially, 2 => Nonexistentially });
record!(SourceFixity { assoc, level });
variants!(ConnectiveSyntax {
    0 => PrefixNegation(token), 1 => InfixConnective {token, assoc, connective},
});
record!(Lexicon {
    mixfix_table,
    typed_constants,
    bindings,
    connectives,
    prefix_predicates,
    struct_funs,
    relation_symbols,
    verbs,
    adj_ls,
    adj_rs,
    nouns,
    struct_nouns,
    funs,
});

variants!(TypedExpression { 0 => Expr(expr), 1 => Formula(formula) });
record!(StructApplication<A> { phrase, arguments });
variants!(StructAggregateEntry {
    0 => Positional(value), 1 => Named {location, symbol, value},
});
variants!(Expr {
    0 => Var(variable),
    1 => NaturalNumeral(loc, n),
    2 => OpaqueInteger(loc, n),
    3 => TypedConstant(loc, token, ty),
    4 => HigherApply(loc, function, argument, binding),
    5 => Lambda(loc, vars, ty, body),
    6 => Select(loc, ty, predicate),
    7 => Op(loc, op, args),
    8 => StructOp(loc, symbol, owner),
    9 => FiniteSet(loc, values),
    10 => Sep(loc, var, domain, predicate),
    11 => Replace(loc, body, vars, guard),
    12 => ReplacePred(loc, x, y, domain, body),
    13 => StructAggregate(loc, structure, entries),
    14 => StructReduct(loc, structure, owner),
    15 => StructReconstruction(loc, structure, owner, entries),
});
variants!(Relation { 0 => Symbol(loc, symbol, args), 1 => Expr(loc, expr) });
variants!(Chain {
    0 => Base {lhs, sign, relation, rhs}, 1 => Cons {lhs, sign, relation, rest},
});
variants!(Bound {
    0 => Unbounded, 1 => Bounded {location, sign, relation, target},
});
variants!(Formula {
    0 => Chain(chain),
    1 => SetMap(loc, marker, value, domain, target),
    2 => Expression(expr),
    3 => Predicate(loc, predicate, marker, args),
    4 => Connected(loc, connective, left, right),
    5 => Neg(loc, inner),
    6 => Quantified(loc, quantifier, vars, bound, body),
    7 => TypedQuantified(loc, quantifier, vars, ty, body),
    8 => Constant(loc, constant),
});
record!(Noun<A> { location, item, args });
record!(AdjL<A> { location, item, args });
variants!(AdjR<A> {
    0 => Adj {location, item, args}, 1 => AttrThat(phrase),
});
record!(Adj<A> { location, item, args });
record!(Verb<A> { location, item, args });
record!(Fun<A> { location, phrase, args });
variants!(VerbPhrase<A> {
    0 => Verb(verb), 1 => Adj(adjs), 2 => VerbNot(verb), 3 => AdjNot(adjs),
});
record!(NounPhrase<A> {
    left_adjs, noun, names, bound, right_adjs, such_that,
});
record!(StructNounPhrase<A> {
    left_modifiers, core, right_modifiers, residual,
});
record!(QuantPhrase {
    quantifier,
    noun_phrase
});
variants!(Term {
    0 => Expr(expr), 1 => Fun(fun), 2 => Iota(loc, var, statement),
    3 => Quantified(quantifier, loc, phrase),
});
variants!(Stmt {
    0 => Formula(formula),
    1 => VerbPhrase {args, verb},
    2 => Noun {polarity, args, noun},
    3 => Struct(term, phrase),
    4 => ExactStruct(term, application),
    5 => Neg(loc, body),
    6 => Exists(loc, phrase),
    7 => Connected {connective, location, left, right},
    8 => QuantPhrase {location, phrase, body},
    9 => SymbolicQuantified {location, quantifier, vars, bound, such_that, body},
});
variants!(Asm {
    0 => Suppose(stmt), 1 => LetNoun(vars, noun), 2 => LetIn(vars, domain),
    3 => LetThe(var, fun), 4 => LetEq(var, expr), 5 => LetStruct(vars, phrase),
    6 => LetRelation(vars, relation, target),
});
record!(SymbolPattern { symbol, vars });
variants!(DefnHead {
    0 => Adj(var, adj), 1 => Verb(var, verb), 2 => Noun(var, noun),
    3 => SymbolicPredicate(predicate, marker, vars),
    4 => Rel(left, symbol, vars, right),
});
variants!(Defn {
    0 => Predicate {assumptions, head, body},
    1 => Fun {assumptions, head, symbolic_equiv, body, result_phrase},
    2 => Op {assumptions, head, body, result_phrase},
    3 => TypedConstant {location, token, core_type, binding, body},
});

variants!(Justification {
    0 => Auto(markers), 1 => ObviousReferences(markers), 2 => SetExt,
    3 => StructureExt, 4 => Extensionality, 5 => Implicit, 6 => Assumption,
    7 => Definition, 8 => Notion,
});
variants!(FixBinder { 0 => Symbolic(vars, bound), 1 => Typed(vars, ty) });
variants!(ProofEnd { 0 => Ordinary(loc), 1 => Witness(loc, values) });
record!(Case { case_of, proof });
record!(NamedCase {
    location,
    name,
    proof
});
record!(CalcRelationLink {
    sign,
    relation,
    rhs,
    justification
});
record!(CalcQuantifier {
    vars,
    bound,
    such_that
});
variants!(Calc {
    0 => RelationCalculation(start, links), 1 => Biconditionals(start, steps),
});
variants!(Proof {
    0 => Omitted(loc),
    1 => QedEnd(end, reason),
    2 => Contradiction(loc, reason),
    3 => ByCase(loc, cases),
    4 => ByContradiction(loc, proof),
    5 => BySetInduction(loc, term, proof),
    6 => ByOrdInduction(loc, proof),
    7 => ByStructuralInduction(loc, var, cases),
    8 => Assume(loc, assumption, rest),
    9 => Fix(loc, vars, guard, rest),
    10 => Calc(loc, quantifier, calc, rest),
    11 => TakeVar(loc, vars, bound, stmt, reason, rest),
    12 => TakeTyped(loc, vars, ty, stmt, reason, rest),
    13 => TakeNoun(loc, noun, reason, rest),
    14 => Have(loc, stmt, reason, rest),
    15 => Since(loc, premise, why, next_loc, stmt, reason, rest),
    16 => Suffices(loc, stmt, reason, rest),
    17 => Subclaim(loc, stmt, proof, rest),
    18 => Define(loc, var, expr, rest),
    19 => DefineTyped(loc, var, ty, expr, rest),
    20 => DefineFunction(loc, name, var, domain, arg, body, rest),
    21 => DefineFunctionLocal(loc, name, var, domain, arg, local, clauses, rest),
});

variants!(ClaimKind {
    0 => Proposition, 1 => Theorem, 2 => Lemma, 3 => Corollary,
    4 => Composition, 5 => PlainClaim, 6 => Classification,
});
record!(AxiomDecl {
    assumptions,
    statement
});
record!(ClaimDecl {
    assumptions,
    statement
});
variants!(SignatureHead {
    0 => TypedConstant {location, token, core_type}, 1 => Adj(var, adj),
    2 => Symbolic(symbol, phrase),
});
record!(SignatureDecl { assumptions, head });
record!(StructField {
    location,
    label,
    symbol,
    owner,
    spec
});
record!(StructDecl {
    assumptions,
    name,
    subject,
    params,
    parents,
    fields,
    axioms
});
record!(ConstructionDecl {
    assumptions,
    struct_app,
    head,
    body
});
record!(InstanceDecl {
    struct_app,
    token,
    body
});
record!(InductiveIntro {
    premises,
    conclusion
});
record!(InductiveDecl {
    head,
    carrier,
    intros
});
record!(DatatypeClause {
    name,
    element,
    target,
    bounds
});
record!(DatatypeDecl { head, clauses });
variants!(RecursiveClause {
    0 => Equation {name, lhs, rhs}, 1 => Equivalence {name, lhs, rhs},
});
variants!(RecursiveHead {
    0 => Function(symbol), 1 => Predicate(predicate, marker, vars),
});
record!(RecursiveDecl {
    assumptions,
    head,
    domain_var,
    domain,
    clauses
});
variants!(Block {
    0 => Axiom {location, title, marker, axiom},
    1 => Claim {kind, location, title, marker, claim},
    2 => Proof {start, proof, end},
    3 => Defn {location, title, marker, defn},
    4 => Abbreviation {location, title, marker, defn},
    5 => Signature {location, title, marker, signature},
    6 => Struct {location, title, marker, struct_decl},
    7 => Construction {location, title, marker, construction},
    8 => Instance {location, title, marker, instance},
    9 => Inductive {location, title, marker, inductive},
    10 => Datatype {location, title, marker, datatype},
    11 => RecursiveDefinition {location, title, marker, recursive},
});

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        plan_graph_lexicons, scan_complete_verification_text, ResolvedModule, ResolvedSourceGraph,
        SourceDescriptor,
    };

    fn parse(text: &str) -> (PlannedModuleLexicon, Vec<Block>) {
        let module = ResolvedModule {
            path: "module.tex".into(),
            canonical_path: "module.tex".into(),
            logical_path: None,
            is_prelude: false,
            imports: Vec::new(),
            source_bytes: text.as_bytes().to_vec(),
            scan: scan_complete_verification_text(SourceDescriptor::anonymous(), text).unwrap(),
        };
        let plan = plan_graph_lexicons(ResolvedSourceGraph {
            modules: vec![module],
        })
        .unwrap()
        .pop()
        .unwrap();
        let blocks = plan.parse_chunks().unwrap();
        (plan, blocks)
    }

    fn declarations(text: &str) -> Vec<Vec<u8>> {
        let (plan, blocks) = parse(text);
        let mut result = Vec::new();
        plan.encode_declarations(&blocks, |_, bytes| result.push(bytes.to_vec()));
        result
    }

    const LEMMA: &str = r"\begin{lemma}\label{one} $x = x$. \end{lemma}";
    const PROOF: &str = r"\begin{proof} Follows by \auto{first,second}. \end{proof}";

    #[test]
    fn only_pending_declarations_own_one_proof() {
        let text = r"
            \begin{proof} Follows. \end{proof}
            \begin{lemma}\label{implicit} $x=x$. \end{lemma}
            \begin{lemma}\label{explicit} $x=x$. \end{lemma}
            \begin{proof} Follows. \end{proof}
            \begin{proof} Follows. \end{proof}
            \begin{struct}\label{thing} A thing $S$ is a record. \end{struct}
            \begin{proof} Follows. \end{proof}
            \begin{construction}\label{make} The thing $\Maker{x} = x$. \end{construction}
            \begin{proof} Follows. \end{proof}
            \begin{instance}\label{tiny} The thing $\Tiny = \emptyset$. \end{instance}
            \begin{proof} Follows. \end{proof}
        ";
        let (plan, blocks) = parse(text);
        let mut seen = Vec::new();
        plan.encode_declarations(&blocks, |range, _| seen.push(range));
        assert_eq!(seen, [0..1, 1..2, 2..4, 4..5, 5..6, 6..7, 7..9, 9..11]);
        assert_eq!(declaration_ranges(&[]).next(), None);
    }

    #[test]
    fn layout_and_line_numbers_do_not_participate_in_identity() {
        let source = format!("{LEMMA}{PROOF}");
        let relocated = format!("{}{}", "% note\n".repeat(20), source)
            .replace("x = x", "x  =\n % comment\n  x")
            .replace("Follows", "\nFollows");
        let (_, blocks) = parse(&relocated);
        assert_eq!(blocks[0].location().line, 21);
        assert_eq!(declarations(&source), declarations(&relocated));
    }

    #[test]
    fn proof_and_marker_changes_invalidate_their_own_declaration() {
        let source = format!("{LEMMA}{PROOF}");
        let expected = declarations(&source);
        assert_eq!(expected.len(), 1);
        assert_ne!(expected, declarations(LEMMA));
        for (before, after) in [
            ("one", "two"),
            ("lemma", "theorem"),
            ("x = x", "x = y"),
            ("first,second", "second,first"),
            ("first,second", "firs,tsecond"),
            (r"\auto", r"\obv"),
        ] {
            assert_ne!(expected, declarations(&source.replace(before, after)));
        }
    }

    #[test]
    fn syntax_edits_start_at_the_introducing_declaration() {
        let source = format!(
            "{LEMMA}{}",
            r"\begin{definition}\label{combine}
                %! infixl 4
                $x \combine y = x$.
            \end{definition}"
        );
        let a = declarations(&source);
        let b = declarations(&source.replace("infixl 4", "infixl 5"));
        assert_eq!(a.len(), 2);
        assert_eq!(a[0], b[0]);
        assert_eq!(a[0], declarations(LEMMA)[0]);
        assert_ne!(a[1], b[1]);
    }

    #[test]
    fn long_proofs_are_encoded_iteratively() {
        let location = Location::anonymous(1, 1);
        let mut proof = Proof::Omitted(location.clone());
        for _ in 0..10_000 {
            proof = Proof::ByContradiction(location.clone(), Box::new(proof));
        }
        let mut out = Encoder::default();
        out.encode(&proof);
        assert_eq!(out.bytes.len(), 10_001);
        assert_eq!(out.bytes.last(), Some(&0));
    }
}
