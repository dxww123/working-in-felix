//! Fixed semantic vocabulary, natural numeral elaboration, and set-theoretic
//! constructions (`Felix.Checking.Elaboration.Vocabulary`,
//! `Felix.Checking.NaturalNumeral`, `Felix.Checking.SetConstruction`).

use felix_core::{
    CanonicalTerm, CoreIntrinsicTag, CoreType, FoundationAxiomTag, FrozenCheckedCore, GlobalTyping,
    ScopedCheckedCore,
};
use felix_kernel::{
    conjunction_introduction_proof, conjunction_left_proof, conjunction_right_proof, BuiltProof,
};

use crate::identity::GlobalId;
use crate::kernel_helpers::{
    assume, axiom, cases, characteristic, convert, disj_left, disj_right, eq_cong_app, eq_mp,
    eq_prop, eq_set, eq_sym, eq_trans, exists_e, exists_i, falsum_elim, indexed_hyp,
    introduce_foralls, member, mp, prop_ext, reflexive, rewrite, rewrite_set, shift, specialize,
    use_import, with_proof, Build, Ctx, ProofImport, Term,
};

/// Maximum natural numeral literal allowed by Haskell Felix (`maxNaturalNumeral = 1024`).
pub const MAX_NATURAL_NUMERAL: u128 = 1024;

/// Fixed semantic meanings bypassing global lookup (`Felix.Checking.Elaboration.Vocabulary`).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum FixedSemanticMeaning {
    Equality,
    Disequality,
    Intrinsic(CoreIntrinsicTag),
    NegatedIntrinsic(CoreIntrinsicTag),
}

/// Look up a `RelationSymbol` in the fixed semantic vocabulary strictly by
/// exact `(token, parameter_arity)` (`Felix.Checking.Elaboration.Vocabulary`,
/// `Vocabulary.hs:28-113`), never by user-supplied `\label` marker (`R12-G6-1`).
pub fn fixed_semantic_relation(sym: &felix_syntax::RelationSymbol) -> Option<FixedSemanticMeaning> {
    if sym.parameter_arity != 0 {
        return None;
    }
    match &sym.token {
        felix_syntax::Token::Symbol(s) if s == "=" => Some(FixedSemanticMeaning::Equality),
        felix_syntax::Token::Command(c) if c == "neq" => Some(FixedSemanticMeaning::Disequality),
        felix_syntax::Token::Command(c) if c == "in" => {
            Some(FixedSemanticMeaning::Intrinsic(CoreIntrinsicTag::Member))
        }
        felix_syntax::Token::Command(c) if c == "notin" => Some(
            FixedSemanticMeaning::NegatedIntrinsic(CoreIntrinsicTag::Member),
        ),
        _ => None,
    }
}

/// Look up an expression `Pattern` in the fixed semantic vocabulary strictly by
/// exact syntax pattern & arity (`Vocabulary.hs:76-113`), never by user `\label`
/// marker (`R12-G6-1`, `R12-G6-3`).
pub fn fixed_semantic_mixfix_pattern(pat: &felix_syntax::Pattern) -> Option<FixedSemanticMeaning> {
    use felix_syntax::Token;
    match pat.0.as_slice() {
        [Some(Token::Command(c))] if c == "emptyset" => {
            Some(FixedSemanticMeaning::Intrinsic(CoreIntrinsicTag::Empty))
        }
        [Some(Token::Command(c)), Some(Token::InvisibleBraceL), None, Some(Token::InvisibleBraceR)] =>
        {
            let tag = match c.as_str() {
                "unions" => CoreIntrinsicTag::FamilyUnion,
                "choice" => CoreIntrinsicTag::GlobalChoice,
                "pow" => CoreIntrinsicTag::PowerSet,
                "cumul" => CoreIntrinsicTag::UnivOf,
                "fst" => CoreIntrinsicTag::FirstProjection,
                "snd" => CoreIntrinsicTag::SecondProjection,
                _ => return None,
            };
            Some(FixedSemanticMeaning::Intrinsic(tag))
        }
        [Some(Token::Command(c)), Some(Token::InvisibleBraceL), None, Some(Token::InvisibleBraceR), Some(Token::InvisibleBraceL), None, Some(Token::InvisibleBraceR)] =>
        {
            let tag = match c.as_str() {
                "repl" => CoreIntrinsicTag::Repl,
                "sep" => CoreIntrinsicTag::Sep,
                "lfp" => CoreIntrinsicTag::ISetLfp,
                "upair" => CoreIntrinsicTag::PairSet,
                "pair" => CoreIntrinsicTag::OrderedPair,
                _ => return None,
            };
            Some(FixedSemanticMeaning::Intrinsic(tag))
        }
        [Some(Token::ParenL), None, Some(Token::Symbol(s)), None, Some(Token::ParenR)]
            if s == "," =>
        {
            Some(FixedSemanticMeaning::Intrinsic(
                CoreIntrinsicTag::OrderedPair,
            ))
        }
        _ => None,
    }
}

/// Look up an `Expr::Op` `MixfixItem` in the fixed semantic vocabulary by exact
/// pattern and supplied argument count (`R12-G6-1`).
pub fn fixed_semantic_mixfix_item(
    item: &felix_syntax::MixfixItem,
    arg_count: usize,
) -> Option<FixedSemanticMeaning> {
    let holes = item.pattern.0.iter().filter(|p| p.is_none()).count();
    if holes != arg_count {
        return None;
    }
    fixed_semantic_mixfix_pattern(&item.pattern)
}

/// Exact built-in equality verb `equals _ / equal _` (`Vocabulary.hs:61`, `R12-G6-1`).
pub fn is_builtin_eq_verb(item: &felix_syntax::VerbLexicalItem) -> bool {
    use felix_syntax::Token;
    matches!(
        item.sg.0.as_slice(),
        [Some(Token::Word(w)), None] if w == "equals"
    ) && matches!(
        item.pl.0.as_slice(),
        [Some(Token::Word(w)), None] if w == "equal"
    )
}

/// Exact built-in right equality adjective `equal to _` (`Vocabulary.hs:53-59`, `R12-G6-1`).
pub fn is_builtin_eq_adj_identity(identity: &felix_syntax::AdjectiveLexicalIdentity) -> bool {
    use felix_syntax::{AdjectiveLexicalIdentity, Token};
    match identity {
        AdjectiveLexicalIdentity::Intrinsic { pattern, .. } => matches!(
            pattern.0.as_slice(),
            [Some(Token::Word(w1)), Some(Token::Word(w2)), None]
                if w1 == "equal" && w2 == "to"
        ),
        AdjectiveLexicalIdentity::User(_) => false,
    }
}

/// Look up a bare surface command/symbol in the fixed semantic vocabulary.
/// Prefer `fixed_semantic_relation` / `fixed_semantic_mixfix_pattern` on parsed AST
/// items so user `\label` markers never hijack elaboration.
pub fn fixed_semantic_command(cmd: &str) -> Option<FixedSemanticMeaning> {
    match cmd {
        "=" | "eq" => Some(FixedSemanticMeaning::Equality),
        "neq" => Some(FixedSemanticMeaning::Disequality),
        "in" | "elem" => Some(FixedSemanticMeaning::Intrinsic(CoreIntrinsicTag::Member)),
        "notin" | "notelem" => Some(FixedSemanticMeaning::NegatedIntrinsic(
            CoreIntrinsicTag::Member,
        )),
        "emptyset" => Some(FixedSemanticMeaning::Intrinsic(CoreIntrinsicTag::Empty)),
        "unions" => Some(FixedSemanticMeaning::Intrinsic(
            CoreIntrinsicTag::FamilyUnion,
        )),
        "choice" => Some(FixedSemanticMeaning::Intrinsic(
            CoreIntrinsicTag::GlobalChoice,
        )),
        "pow" => Some(FixedSemanticMeaning::Intrinsic(CoreIntrinsicTag::PowerSet)),
        "cumul" => Some(FixedSemanticMeaning::Intrinsic(CoreIntrinsicTag::UnivOf)),
        "repl" => Some(FixedSemanticMeaning::Intrinsic(CoreIntrinsicTag::Repl)),
        "sep" => Some(FixedSemanticMeaning::Intrinsic(CoreIntrinsicTag::Sep)),
        "lfp" => Some(FixedSemanticMeaning::Intrinsic(CoreIntrinsicTag::ISetLfp)),
        "upair" => Some(FixedSemanticMeaning::Intrinsic(CoreIntrinsicTag::PairSet)),
        "pair" => Some(FixedSemanticMeaning::Intrinsic(
            CoreIntrinsicTag::OrderedPair,
        )),
        "fst" => Some(FixedSemanticMeaning::Intrinsic(
            CoreIntrinsicTag::FirstProjection,
        )),
        "snd" => Some(FixedSemanticMeaning::Intrinsic(
            CoreIntrinsicTag::SecondProjection,
        )),
        _ => None,
    }
}

/// Validated capability witnessing that `suc_id` is the exact canonical
/// ordinal successor `λx : Set. FamilyUnion (PairSet (PairSet x x) x)`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NaturalNumeralBasis {
    suc_id: GlobalId,
}

impl NaturalNumeralBasis {
    /// Validate `suc_body` against `checkNaturalNumeralBasis` in Haskell Felix:
    /// must have type `Set -> Set` and exact body
    /// `λx : Set. FamilyUnion (PairSet (PairSet x x) x)`.
    pub fn validate(suc_id: GlobalId, suc_body: &FrozenCheckedCore<GlobalId>) -> Option<Self> {
        let expected_ty = CoreType::arrow(CoreType::Set, CoreType::Set);
        if *suc_body.core_type() != expected_ty {
            return None;
        }
        let x = CanonicalTerm::Bound(0);
        let singleton_x = CanonicalTerm::app(
            CanonicalTerm::app(
                CanonicalTerm::Intrinsic(CoreIntrinsicTag::PairSet),
                x.clone(),
            ),
            x.clone(),
        );
        let pair_sx_x = CanonicalTerm::app(
            CanonicalTerm::app(
                CanonicalTerm::Intrinsic(CoreIntrinsicTag::PairSet),
                singleton_x,
            ),
            x,
        );
        let expected_body = CanonicalTerm::lam(
            CoreType::Set,
            CanonicalTerm::app(
                CanonicalTerm::Intrinsic(CoreIntrinsicTag::FamilyUnion),
                pair_sx_x,
            ),
        );
        if suc_body.term() == &expected_body {
            Some(Self { suc_id })
        } else {
            None
        }
    }

    pub fn suc_id(&self) -> &GlobalId {
        &self.suc_id
    }
}

/// Canonical set insertion: `FamilyUnion (PairSet (PairSet e e) s)`.
pub fn canonical_set_insert(
    e: CanonicalTerm<GlobalId>,
    s: CanonicalTerm<GlobalId>,
) -> CanonicalTerm<GlobalId> {
    let singleton = CanonicalTerm::app(
        CanonicalTerm::app(
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::PairSet),
            e.clone(),
        ),
        e,
    );
    let upair = CanonicalTerm::app(
        CanonicalTerm::app(
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::PairSet),
            singleton,
        ),
        s,
    );
    CanonicalTerm::app(
        CanonicalTerm::Intrinsic(CoreIntrinsicTag::FamilyUnion),
        upair,
    )
}

/// Build the canonical Core term for a finite set literal `{e_1, ..., e_n}`:
/// `foldr canonical_set_insert Empty elements`.
pub fn finite_set_term(elements: Vec<CanonicalTerm<GlobalId>>) -> CanonicalTerm<GlobalId> {
    elements.into_iter().rev().fold(
        CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty),
        |acc, e| canonical_set_insert(e, acc),
    )
}

/// Build the canonical Core term for a natural numeral `n <= MAX_NATURAL_NUMERAL`.
pub fn natural_numeral_term(
    n: u128,
    basis: Option<&NaturalNumeralBasis>,
) -> Result<CanonicalTerm<GlobalId>, String> {
    if n > MAX_NATURAL_NUMERAL {
        return Err(format!(
            "natural numeral {n} exceeds maximum {MAX_NATURAL_NUMERAL}"
        ));
    }
    let mut acc = CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty);
    if n == 0 {
        return Ok(acc);
    }
    let b = basis.ok_or_else(|| {
        "natural numeral > 0 requires validated FinalPrelude successor basis".to_string()
    })?;
    for _ in 0..n {
        acc = CanonicalTerm::app(CanonicalTerm::Global(*b.suc_id()), acc);
    }
    Ok(acc)
}

/// Build the canonical Core term for a functional replacement
/// `{ value | x_1 ∈ D_1, ..., x_n ∈ D_n [| condition] }`.
///
/// `bounds` are `(domain_term_in_outer_scope)` ordered outermost-first.
/// `value` and optional `condition` are in the scope extended by all `n` binders
/// (with `x_n` at de Bruijn 0, ..., `x_1` at de Bruijn `n-1`).
pub fn functional_replacement_term(
    domains: &[CanonicalTerm<GlobalId>],
    value: CanonicalTerm<GlobalId>,
    condition: Option<CanonicalTerm<GlobalId>>,
) -> Result<CanonicalTerm<GlobalId>, String> {
    let Some((last_dom, prefix_doms)) = domains.split_last() else {
        return Err("replacement requires at least one domain bound".to_string());
    };
    let filtered_last = match condition {
        Some(cond) => CanonicalTerm::app(
            CanonicalTerm::app(
                CanonicalTerm::Intrinsic(CoreIntrinsicTag::Sep),
                last_dom.clone(),
            ),
            CanonicalTerm::lam(CoreType::Set, cond),
        ),
        None => last_dom.clone(),
    };
    let mut acc = CanonicalTerm::app(
        CanonicalTerm::app(
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::Repl),
            filtered_last,
        ),
        CanonicalTerm::lam(CoreType::Set, value),
    );
    for dom in prefix_doms.iter().rev() {
        acc = CanonicalTerm::app(
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::FamilyUnion),
            CanonicalTerm::app(
                CanonicalTerm::app(
                    CanonicalTerm::Intrinsic(CoreIntrinsicTag::Repl),
                    dom.clone(),
                ),
                CanonicalTerm::lam(CoreType::Set, acc),
            ),
        );
    }
    Ok(acc)
}

/// Build the canonical Core term for a named relational replacement
/// `{ y | ∃x ∈ domain. relation(x, y) }`, where `relation` has `y` at de Bruijn 0
/// and `x` at de Bruijn 1.
///
/// Returns `(replacement_term, functionality_obligation_term)`.
pub fn relational_replacement_terms(
    domain: CanonicalTerm<GlobalId>,
    relation: CanonicalTerm<GlobalId>,
) -> (CanonicalTerm<GlobalId>, CanonicalTerm<GlobalId>) {
    // restrictedDomain = Sep domain (λx. ∃y. relation(x, y))
    let exists_y = CanonicalTerm::exists(CoreType::Set, relation.clone());
    let restricted_domain = CanonicalTerm::app(
        CanonicalTerm::app(
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::Sep),
            domain.clone(),
        ),
        CanonicalTerm::lam(CoreType::Set, exists_y),
    );
    // choiceFunction = λx. Select[Set] (λy. relation(x, y))
    let choice_fn = CanonicalTerm::lam(
        CoreType::Set,
        CanonicalTerm::app(
            CanonicalTerm::LogicalSelect(CoreType::Set),
            CanonicalTerm::lam(CoreType::Set, relation.clone()),
        ),
    );
    let replacement = CanonicalTerm::app(
        CanonicalTerm::app(
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::Repl),
            restricted_domain,
        ),
        choice_fn,
    );

    let rel_x_y1 = shift_term(&relation, 0, 1);
    let rel_x_y2 = shift_term(&relation, 1, 1);
    let y1_eq_y2 = CanonicalTerm::eq_term(
        CoreType::Set,
        CanonicalTerm::Bound(1),
        CanonicalTerm::Bound(0),
    );
    let inner = CanonicalTerm::imp(CanonicalTerm::and(rel_x_y1, rel_x_y2), y1_eq_y2);
    let x_in_dom = CanonicalTerm::app(
        CanonicalTerm::app(
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
            CanonicalTerm::Bound(0),
        ),
        shift_term(&domain, 0, 1),
    );
    let functionality = CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::imp(
            x_in_dom,
            CanonicalTerm::forall(CoreType::Set, CanonicalTerm::forall(CoreType::Set, inner)),
        ),
    );

    (replacement, functionality)
}

fn shift_term(
    term: &CanonicalTerm<GlobalId>,
    cutoff: usize,
    delta: usize,
) -> CanonicalTerm<GlobalId> {
    felix_core::shift_canonical(delta, cutoff, term)
}

type DecomposedFunctionalReplacement = (
    Vec<CanonicalTerm<GlobalId>>,
    CanonicalTerm<GlobalId>,
    Option<CanonicalTerm<GlobalId>>,
);

fn decompose_functional_replacement(
    term: &CanonicalTerm<GlobalId>,
    n_bounds: usize,
    has_condition: bool,
) -> Option<DecomposedFunctionalReplacement> {
    let mut domains = Vec::with_capacity(n_bounds);
    let mut cur = term;
    for _ in 0..n_bounds.saturating_sub(1) {
        let CanonicalTerm::App(fu, repl_app) = cur else {
            return None;
        };
        if **fu != CanonicalTerm::Intrinsic(CoreIntrinsicTag::FamilyUnion) {
            return None;
        }
        let CanonicalTerm::App(repl_dom, lam_inner) = repl_app.as_ref() else {
            return None;
        };
        let CanonicalTerm::App(repl_tag, dom) = repl_dom.as_ref() else {
            return None;
        };
        if **repl_tag != CanonicalTerm::Intrinsic(CoreIntrinsicTag::Repl) {
            return None;
        }
        let CanonicalTerm::Lam(_, inner) = lam_inner.as_ref() else {
            return None;
        };
        domains.push((**dom).clone());
        cur = inner;
    }
    let CanonicalTerm::App(repl_dom, lam_val) = cur else {
        return None;
    };
    let CanonicalTerm::App(repl_tag, last_dom_or_sep) = repl_dom.as_ref() else {
        return None;
    };
    if **repl_tag != CanonicalTerm::Intrinsic(CoreIntrinsicTag::Repl) {
        return None;
    }
    let CanonicalTerm::Lam(_, val) = lam_val.as_ref() else {
        return None;
    };
    let (last_dom, cond) = if has_condition {
        let CanonicalTerm::App(sep_dom, lam_cond) = last_dom_or_sep.as_ref() else {
            return None;
        };
        let CanonicalTerm::App(sep_tag, dom) = sep_dom.as_ref() else {
            return None;
        };
        if **sep_tag != CanonicalTerm::Intrinsic(CoreIntrinsicTag::Sep) {
            return None;
        }
        let CanonicalTerm::Lam(_, c) = lam_cond.as_ref() else {
            return None;
        };
        ((**dom).clone(), Some((**c).clone()))
    } else {
        ((**last_dom_or_sep).clone(), None)
    };
    domains.push(last_dom);
    Some((domains, (**val).clone(), cond))
}

/// Check a raw `CanonicalTerm<GlobalId>` in a context via `felix_core::check_scoped_canonical_core`.
pub fn check_in_context(
    gt: &GlobalTyping<GlobalId>,
    ctx: &felix_core::CoreContext,
    term: &CanonicalTerm<GlobalId>,
) -> Result<ScopedCheckedCore<GlobalId>, felix_core::CoreCheckError> {
    felix_core::check_scoped_canonical_core(gt, ctx, term)
}

/// Build a closed `felix_kernel` proof of the extensional membership theorem
/// for a top-level set construction (`Sep`, `Replace`, or `unions(Replace)`)
/// from its checked definition equation `def_import : ∀p_1..p_k. F(p_1..p_k) = rhs(p_1..p_k)`
/// and foundation axioms, matching Haskell `Felix.Checking.SetConstruction`.
///
/// Binary `union` expressions are intentionally NOT rewritten here so definitions
/// such as `surreal_add_left_options` retain their direct defining equation.
pub fn prove_set_construction_membership(
    root: &Ctx,
    def_import: ProofImport<'_>,
    arity: usize,
    body_ast: &felix_syntax::Expr,
    rhs_term: &Term,
) -> Result<Option<BuiltProof<GlobalId>>, String> {
    if !is_supported_set_construction(body_ast, rhs_term) {
        return Ok(None);
    }
    let param_tys = vec![CoreType::Set; arity + 1];
    let proof = introduce_foralls(root, &param_tys, |ctx| {
        let params: Vec<Term> = (1..=arity).rev().map(CanonicalTerm::Bound).collect();
        let w = CanonicalTerm::Bound(0);
        let def_eq = use_import(ctx, def_import, &params)?;
        let mem_w_head = CanonicalTerm::app(
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
            w.clone(),
        );
        let lhs_eq = eq_cong_app(reflexive(ctx, &mem_w_head)?, def_eq)?;
        let rhs_shifted = felix_core::shift_canonical(1, 0, rhs_term);
        let rhs_eq = prove_mem_eq_for_construction(ctx, &w, body_ast, &rhs_shifted)?;
        eq_trans(ctx, lhs_eq, rhs_eq)
    })?;
    Ok(Some(proof))
}

/// Decompose a canonical relational replacement term
/// `Repl (Sep D (λx. ∃y. R(x, y))) (λx. Select[Set] (λy. R(x, y)))`
/// into `(D, R)`.
pub(crate) fn decompose_relational_replacement(term: &Term) -> Option<(Term, Term)> {
    let CanonicalTerm::App(repl_dom, choice_fn) = term else {
        return None;
    };
    let CanonicalTerm::App(repl_tag, sep_app) = repl_dom.as_ref() else {
        return None;
    };
    if **repl_tag != CanonicalTerm::Intrinsic(CoreIntrinsicTag::Repl) {
        return None;
    }
    let CanonicalTerm::App(sep_dom, dom_pred) = sep_app.as_ref() else {
        return None;
    };
    let CanonicalTerm::App(sep_tag, dom) = sep_dom.as_ref() else {
        return None;
    };
    if **sep_tag != CanonicalTerm::Intrinsic(CoreIntrinsicTag::Sep) {
        return None;
    }
    let CanonicalTerm::Lam(CoreType::Set, ex_y) = dom_pred.as_ref() else {
        return None;
    };
    let CanonicalTerm::Exists(CoreType::Set, rel1) = ex_y.as_ref() else {
        return None;
    };
    let CanonicalTerm::Lam(CoreType::Set, sel_app) = choice_fn.as_ref() else {
        return None;
    };
    let CanonicalTerm::App(sel_tag, rel_lam) = sel_app.as_ref() else {
        return None;
    };
    if **sel_tag != CanonicalTerm::LogicalSelect(CoreType::Set) {
        return None;
    }
    let CanonicalTerm::Lam(CoreType::Set, rel2) = rel_lam.as_ref() else {
        return None;
    };
    if rel1 != rel2 {
        return None;
    }
    Some(((**dom).clone(), (**rel1).clone()))
}

/// Build a closed `felix_kernel` proof of the extensional membership theorem
/// `∀p_1..p_k, w. (w ∈ Op(p_1..p_k)) = (∃x. x ∈ D ∧ R(x, w))`
/// for a named relational replacement definition (`Expr::ReplacePred`),
/// using its definition equation `def_import`, its already-proved functionality
/// theorem `func_import`, and the trusted `logical_selection_witness(Set)`
/// `select_import` (matching Haskell `Felix.Checking.SetConstruction.relationalSetConstructionObjectFact`).
/// Shared pure-`felix_kernel` proof of
/// `(w ∈ rhs_shifted) = (∃x. x ∈ dom_w ∧ R(x, w))`
/// in a context `ctx` where `Bound(0)` is `w : Set` and `rhs_shifted` is the
/// relational replacement term already shifted under `w`.
/// `get_func_for_x(c1)` must prove `(x ∈ dom_x) → ∀y1, y2. (R(x, y1) ∧ R(x, y2)) → y1 = y2`
/// inside `c1` (where `Bound(0)` is `x`, `Bound(1)` is `w`, `Hyp(0)` is `x ∈ dom_x ∧ R(x, w)`,
/// and `Hyp(1)` is `∃x. x ∈ dom_w ∧ R(x, w)`).
fn prove_rel_repl_mem_eq_for_w(
    ctx: &Ctx,
    rhs_shifted: &Term,
    select_import: ProofImport<'_>,
    get_func_for_x: impl Fn(&Ctx) -> Build,
) -> Build {
    let w = CanonicalTerm::Bound(0);
    let Some((dom_w, rel_w)) = decompose_relational_replacement(rhs_shifted) else {
        return Err("shifted relational replacement decomposition failed".into());
    };
    let lam_dom_pred_w = CanonicalTerm::lam(
        CoreType::Set,
        CanonicalTerm::exists(CoreType::Set, rel_w.clone()),
    );
    let sep_w = CanonicalTerm::app(
        CanonicalTerm::app(
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::Sep),
            dom_w.clone(),
        ),
        lam_dom_pred_w.clone(),
    );
    let choice_fn_w = CanonicalTerm::lam(
        CoreType::Set,
        CanonicalTerm::app(
            CanonicalTerm::LogicalSelect(CoreType::Set),
            CanonicalTerm::lam(CoreType::Set, rel_w.clone()),
        ),
    );

    let dom_x = felix_core::shift_canonical(1, 0, &dom_w);
    let rel_xw = felix_core::instantiate_canonical(&CanonicalTerm::Bound(1), &rel_w);
    let r_mem = CanonicalTerm::exists(
        CoreType::Set,
        CanonicalTerm::and(
            member(CanonicalTerm::Bound(0), dom_x.clone()),
            rel_xw.clone(),
        ),
    );
    let l_mem = member(w.clone(), rhs_shifted.clone());

    // Forward: (w ∈ Repl(sep_w, choice_fn_w)) → (∃x. x ∈ dom_w ∧ R(x, w))
    let fwd = assume(ctx, &l_mem, |c| {
        let h_mem = indexed_hyp(c, 0)?;
        let repl_ax = axiom(
            c,
            FoundationAxiomTag::ReplacementCharacteristic,
            &[sep_w.clone(), choice_fn_w.clone(), w.clone()],
        )?;
        let ex_x = eq_mp(repl_ax, h_mem)?;
        exists_e(c, ex_x, &r_mem, |c1| {
            let h_pair = indexed_hyp(c1, 0)?;
            let h_in_s = conjunction_left_proof(h_pair)
                .map_err(|e| format!("rel_repl fwd conj_left failed: {e:?}"))?;
            let lam_dp_x = felix_core::shift_canonical(1, 0, &lam_dom_pred_w);
            let sep_ax = axiom(
                c1,
                FoundationAxiomTag::SeparationCharacteristic,
                &[dom_x.clone(), lam_dp_x, CanonicalTerm::Bound(0)],
            )?;
            let in_d_and_ex_y = eq_mp(sep_ax, h_in_s)?;
            let h_ex_y_raw = conjunction_right_proof(in_d_and_ex_y)
                .map_err(|e| format!("rel_repl fwd conj_right failed: {e:?}"))?;
            let ex_y_target = CanonicalTerm::exists(CoreType::Set, rel_w.clone());
            let h_ex_y = convert(c1, &ex_y_target, h_ex_y_raw)?;
            let r_mem_x = felix_core::shift_canonical(1, 0, &r_mem);
            exists_e(c1, h_ex_y, &r_mem_x, |c2| {
                let h_rel_xy = indexed_hyp(c2, 0)?;
                let h_pair_y = indexed_hyp(c2, 1)?;
                let h_in_s_y = conjunction_left_proof(h_pair_y.clone())
                    .map_err(|e| format!("rel_repl fwd inner conj_left failed: {e:?}"))?;
                let h_w_eq_fx = conjunction_right_proof(h_pair_y)
                    .map_err(|e| format!("rel_repl fwd inner conj_right failed: {e:?}"))?;
                let dom_y = felix_core::shift_canonical(2, 0, &dom_w);
                let lam_dp_y = felix_core::shift_canonical(2, 0, &lam_dom_pred_w);
                let sep_ax_y = axiom(
                    c2,
                    FoundationAxiomTag::SeparationCharacteristic,
                    &[dom_y, lam_dp_y, CanonicalTerm::Bound(1)],
                )?;
                let h_in_d_y = conjunction_left_proof(eq_mp(sep_ax_y, h_in_s_y)?)
                    .map_err(|e| format!("rel_repl fwd dom conj_left failed: {e:?}"))?;

                let pred_x_y =
                    CanonicalTerm::lam(CoreType::Set, felix_core::shift_canonical(1, 1, &rel_w));
                let sel_term = CanonicalTerm::app(
                    CanonicalTerm::LogicalSelect(CoreType::Set),
                    pred_x_y.clone(),
                );
                let sel_inst = use_import(
                    c2,
                    select_import,
                    &[pred_x_y.clone(), CanonicalTerm::Bound(0)],
                )?;
                let h_pred_y = convert(
                    c2,
                    &CanonicalTerm::app(pred_x_y.clone(), CanonicalTerm::Bound(0)),
                    h_rel_xy,
                )?;
                let h_pred_sel = mp(sel_inst, h_pred_y)?;
                let h_w_eq_sel =
                    convert(c2, &eq_set(CanonicalTerm::Bound(2), sel_term), h_w_eq_fx)?;
                let h_sel_eq_w = eq_sym(c2, h_w_eq_sel)?;
                let h_pred_eq = eq_cong_app(reflexive(c2, &pred_x_y)?, h_sel_eq_w)?;
                let h_pred_w = eq_mp(h_pred_eq, h_pred_sel)?;
                let rel_xw_y = felix_core::shift_canonical(1, 0, &rel_xw);
                let h_rel_xw_y = convert(c2, &rel_xw_y, h_pred_w)?;
                let conj = conjunction_introduction_proof(h_in_d_y, h_rel_xw_y)
                    .map_err(|e| format!("rel_repl fwd conj_intro failed: {e:?}"))?;
                let r_mem_y = felix_core::shift_canonical(2, 0, &r_mem);
                exists_i(c2, &r_mem_y, &CanonicalTerm::Bound(1), conj)
            })
        })
    })?;

    // Backward: (∃x. x ∈ dom_w ∧ R(x, w)) → (w ∈ Repl(sep_w, choice_fn_w))
    let bwd = assume(ctx, &r_mem, |c| {
        let h_ex = indexed_hyp(c, 0)?;
        exists_e(c, h_ex, &l_mem, |c1| {
            let h_pair = indexed_hyp(c1, 0)?;
            let h_in_d = conjunction_left_proof(h_pair.clone())
                .map_err(|e| format!("rel_repl bwd conj_left failed: {e:?}"))?;
            let h_rel_xw = conjunction_right_proof(h_pair)
                .map_err(|e| format!("rel_repl bwd conj_right failed: {e:?}"))?;

            let ex_y_target = CanonicalTerm::exists(CoreType::Set, rel_w.clone());
            let ex_y = exists_i(c1, &ex_y_target, &CanonicalTerm::Bound(1), h_rel_xw.clone())?;
            let lam_dp_x = felix_core::shift_canonical(1, 0, &lam_dom_pred_w);
            let sep_ax = axiom(
                c1,
                FoundationAxiomTag::SeparationCharacteristic,
                &[dom_x.clone(), lam_dp_x.clone(), CanonicalTerm::Bound(0)],
            )?;
            let h_dp_x = convert(
                c1,
                &CanonicalTerm::app(lam_dp_x, CanonicalTerm::Bound(0)),
                ex_y,
            )?;
            let h_in_d_and_dp = conjunction_introduction_proof(h_in_d.clone(), h_dp_x)
                .map_err(|e| format!("rel_repl bwd sep conj_intro failed: {e:?}"))?;
            let h_in_s = eq_mp(eq_sym(c1, sep_ax)?, h_in_d_and_dp)?;

            let pred_x = CanonicalTerm::lam(CoreType::Set, rel_w.clone());
            let sel_term =
                CanonicalTerm::app(CanonicalTerm::LogicalSelect(CoreType::Set), pred_x.clone());
            let sel_inst = use_import(
                c1,
                select_import,
                &[pred_x.clone(), CanonicalTerm::Bound(1)],
            )?;
            let h_pred_w = convert(
                c1,
                &CanonicalTerm::app(pred_x, CanonicalTerm::Bound(1)),
                h_rel_xw.clone(),
            )?;
            let h_pred_sel = mp(sel_inst, h_pred_w)?;
            let rel_xsel = felix_core::instantiate_canonical(&sel_term, &rel_w);
            let h_rel_xsel = convert(c1, &rel_xsel, h_pred_sel)?;

            let f_imp_in_d = get_func_for_x(c1)?;
            let f_y1_y2 = mp(f_imp_in_d, h_in_d)?;
            let f_eq = specialize(c1, f_y1_y2, &[CanonicalTerm::Bound(1), sel_term])?;
            let both_rel = conjunction_introduction_proof(h_rel_xw, h_rel_xsel)
                .map_err(|e| format!("rel_repl bwd func conj_intro failed: {e:?}"))?;
            let h_w_eq_sel = mp(f_eq, both_rel)?;

            let sep_x = felix_core::shift_canonical(1, 0, &sep_w);
            let choice_fn_x = felix_core::shift_canonical(1, 0, &choice_fn_w);
            let h_w_eq_fx = convert(
                c1,
                &eq_set(
                    CanonicalTerm::Bound(1),
                    CanonicalTerm::app(choice_fn_x.clone(), CanonicalTerm::Bound(0)),
                ),
                h_w_eq_sel,
            )?;
            let pair_in_repl = conjunction_introduction_proof(h_in_s, h_w_eq_fx)
                .map_err(|e| format!("rel_repl bwd repl conj_intro failed: {e:?}"))?;
            let repl_ax = axiom(
                c1,
                FoundationAxiomTag::ReplacementCharacteristic,
                &[sep_x, choice_fn_x, CanonicalTerm::Bound(1)],
            )?;
            let CanonicalTerm::Eq(_, _, repl_rhs) = repl_ax.statement().term() else {
                return Err("ReplacementCharacteristic is not an equation".into());
            };
            let repl_ex_target = (**repl_rhs).clone();
            let ex_repl = exists_i(c1, &repl_ex_target, &CanonicalTerm::Bound(0), pair_in_repl)?;
            eq_mp(eq_sym(c1, repl_ax)?, ex_repl)
        })
    })?;

    prop_ext(ctx, &l_mem, &r_mem, fwd, bwd)
}

pub fn prove_relational_replacement_membership(
    root: &Ctx,
    def_import: ProofImport<'_>,
    func_import: ProofImport<'_>,
    select_import: ProofImport<'_>,
    arity: usize,
    rhs_term: &Term,
) -> Result<Option<BuiltProof<GlobalId>>, String> {
    if decompose_relational_replacement(rhs_term).is_none() {
        return Ok(None);
    }
    let param_tys = vec![CoreType::Set; arity + 1];
    let proof = introduce_foralls(root, &param_tys, |ctx| {
        let params: Vec<Term> = (1..=arity).rev().map(CanonicalTerm::Bound).collect();
        let w = CanonicalTerm::Bound(0);
        let def_eq = use_import(ctx, def_import, &params)?;
        let mem_w_head = CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member), w);
        let lhs_eq = eq_cong_app(reflexive(ctx, &mem_w_head)?, def_eq)?;
        let rhs_shifted = felix_core::shift_canonical(1, 0, rhs_term);
        let rhs_eq = prove_rel_repl_mem_eq_for_w(ctx, &rhs_shifted, select_import, |c1| {
            let mut func_args: Vec<Term> =
                (2..=(arity + 1)).rev().map(CanonicalTerm::Bound).collect();
            func_args.push(CanonicalTerm::Bound(0));
            use_import(c1, func_import, &func_args)
        })?;
        eq_trans(ctx, lhs_eq, rhs_eq)
    })?;
    Ok(Some(proof))
}

/// Build a pure `felix_kernel` proof of
/// `∀w:Set. (w ∈ rhs_term) = (∃x:Set. x ∈ dom ∧ R(x, w))`
/// in an arbitrary local `ProofContext` `ctx`, given `func_proof` proving
/// `∀x:Set. x ∈ dom → ∀y1, y2:Set. (R(x, y1) ∧ R(x, y2)) → y1 = y2` in `ctx`
/// and `select_import` referring to `logical_selection_witness(CoreType::Set)`.
pub fn prove_local_relational_replacement_membership(
    ctx: &Ctx,
    rhs_term: &Term,
    func_proof: BuiltProof<GlobalId>,
    select_import: ProofImport<'_>,
) -> Result<Option<BuiltProof<GlobalId>>, String> {
    if decompose_relational_replacement(rhs_term).is_none() {
        return Ok(None);
    }
    let func_stmt = func_proof.statement().term().clone();
    let imp_pf = assume(ctx, &func_stmt, |ctx_f| {
        introduce_foralls(ctx_f, &[CoreType::Set], |c_w| {
            let rhs_shifted = felix_core::shift_canonical(1, 0, rhs_term);
            prove_rel_repl_mem_eq_for_w(c_w, &rhs_shifted, select_import, |c1| {
                // Inside c1: Hyp(0) = x ∈ dom ∧ R(x, w), Hyp(1) = ∃x. ..., Hyp(2) = func_stmt
                let h_func = indexed_hyp(c1, 2)?;
                specialize(c1, h_func, &[CanonicalTerm::Bound(0)])
            })
        })
    })?;
    let pf = mp(imp_pf, func_proof)?;
    Ok(Some(pf))
}

fn is_supported_set_construction(body_ast: &felix_syntax::Expr, rhs_term: &Term) -> bool {
    match body_ast {
        felix_syntax::Expr::Sep(_, _, _, _) => {
            matches!(
                rhs_term,
                CanonicalTerm::App(sep_dom, lam_pred)
                    if matches!(
                        sep_dom.as_ref(),
                        CanonicalTerm::App(tag, _)
                            if **tag == CanonicalTerm::Intrinsic(CoreIntrinsicTag::Sep)
                    ) && matches!(lam_pred.as_ref(), CanonicalTerm::Lam(CoreType::Set, _))
            )
        }
        felix_syntax::Expr::Replace(_, _, bounds, cond_ast) if !bounds.is_empty() => {
            decompose_functional_replacement(rhs_term, bounds.len(), cond_ast.is_some()).is_some()
        }
        // Note: Haskell `Elaboration.hs:7226-7270` (`compileNamedSetExpressionWithSource`)
        // only promotes `ExprSep`, `ExprReplace`, and `ExprReplacePred` to extensional
        // membership facts; `\unions{\{f(x) \mid x \in D\}}` retains its defining equation
        // (matching `algebra/monoid/subset.tex:pointwise_subset_powers`).
        _ => false,
    }
}

fn prove_mem_eq_for_construction(
    ctx: &Ctx,
    elem: &Term,
    expr: &felix_syntax::Expr,
    set_term: &Term,
) -> Build {
    match expr {
        felix_syntax::Expr::Sep(_, _, _, _) => prove_sep_mem_eq(ctx, elem, set_term),
        felix_syntax::Expr::Replace(_, _, bounds, cond_ast) if !bounds.is_empty() => {
            prove_repl_mem_eq(ctx, elem, set_term, bounds.len(), cond_ast.is_some())
        }
        _ => Err("unsupported set construction for kernel proof".into()),
    }
}

/// Prove `(elem ∈ Sep(D, λx. P(x))) = (elem ∈ D ∧ P(elem))`.
fn prove_sep_mem_eq(ctx: &Ctx, elem: &Term, set_term: &Term) -> Build {
    let CanonicalTerm::App(sep_dom, lam_pred) = set_term else {
        return Err("prove_sep_mem_eq: expected Sep app".into());
    };
    let CanonicalTerm::App(sep_tag, dom) = sep_dom.as_ref() else {
        return Err("prove_sep_mem_eq: expected Sep tag".into());
    };
    if **sep_tag != CanonicalTerm::Intrinsic(CoreIntrinsicTag::Sep) {
        return Err("prove_sep_mem_eq: head is not Sep".into());
    }
    let CanonicalTerm::Lam(CoreType::Set, pred_body) = lam_pred.as_ref() else {
        return Err("prove_sep_mem_eq: predicate is not Set lambda".into());
    };
    let ax = axiom(
        ctx,
        FoundationAxiomTag::SeparationCharacteristic,
        &[(**dom).clone(), (**lam_pred).clone(), elem.clone()],
    )?;
    let pred_inst = felix_core::instantiate_canonical(elem, pred_body);
    let target = eq_prop(
        member(elem.clone(), set_term.clone()),
        CanonicalTerm::and(member(elem.clone(), (**dom).clone()), pred_inst),
    );
    convert(ctx, &target, ax)
}

/// Base case (`n_bounds == 1`) of `(elem ∈ set_term) = (∃x. x ∈ D ∧ [C ∧] elem = V)`.
fn prove_repl_mem_eq_base(ctx: &Ctx, elem: &Term, set_term: &Term, has_condition: bool) -> Build {
    let CanonicalTerm::App(repl_dom, lam_val) = set_term else {
        return Err("prove_repl_mem_eq: expected Repl".into());
    };
    let CanonicalTerm::App(repl_tag, dom_or_sep) = repl_dom.as_ref() else {
        return Err("prove_repl_mem_eq: expected Repl tag".into());
    };
    if **repl_tag != CanonicalTerm::Intrinsic(CoreIntrinsicTag::Repl) {
        return Err("prove_repl_mem_eq: head is not Repl".into());
    }
    let CanonicalTerm::Lam(CoreType::Set, val_body) = lam_val.as_ref() else {
        return Err("prove_repl_mem_eq: value is not Set lambda".into());
    };
    if !has_condition {
        let ax = axiom(
            ctx,
            FoundationAxiomTag::ReplacementCharacteristic,
            &[(**dom_or_sep).clone(), (**lam_val).clone(), elem.clone()],
        )?;
        let rhs = CanonicalTerm::exists(
            CoreType::Set,
            CanonicalTerm::and(
                member(CanonicalTerm::Bound(0), shift(dom_or_sep)),
                eq_set(shift(elem), (**val_body).clone()),
            ),
        );
        let target = eq_prop(member(elem.clone(), set_term.clone()), rhs);
        return convert(ctx, &target, ax);
    }
    // Conditional 1-bound replacement: `Repl(Sep(D, λx. C(x)), λx. V(x))`.
    let CanonicalTerm::App(sep_dom, lam_cond) = dom_or_sep.as_ref() else {
        return Err("prove_repl_mem_eq: expected Sep for conditional Repl".into());
    };
    let CanonicalTerm::App(sep_tag, dom) = sep_dom.as_ref() else {
        return Err("prove_repl_mem_eq: expected Sep tag".into());
    };
    if **sep_tag != CanonicalTerm::Intrinsic(CoreIntrinsicTag::Sep) {
        return Err("prove_repl_mem_eq: expected Sep intrinsic".into());
    }
    let CanonicalTerm::Lam(CoreType::Set, cond_body) = lam_cond.as_ref() else {
        return Err("prove_repl_mem_eq: condition is not Set lambda".into());
    };
    let lhs = member(elem.clone(), set_term.clone());
    let rhs = CanonicalTerm::exists(
        CoreType::Set,
        CanonicalTerm::and(
            member(CanonicalTerm::Bound(0), shift(dom)),
            CanonicalTerm::and(
                (**cond_body).clone(),
                eq_set(shift(elem), (**val_body).clone()),
            ),
        ),
    );
    let fwd = assume(ctx, &lhs, |c| {
        let h = indexed_hyp(c, 0)?;
        let ex = characteristic(
            c,
            FoundationAxiomTag::ReplacementCharacteristic,
            &[(**dom_or_sep).clone(), (**lam_val).clone(), elem.clone()],
            false,
            h,
        )?;
        exists_e(c, ex, &rhs, |ext| {
            let x = CanonicalTerm::Bound(0);
            let dom1 = shift(dom);
            let lam_cond1 = shift(lam_cond);
            let elem1 = shift(elem);
            let h_and = indexed_hyp(ext, 0)?;
            let x_in_sep = conjunction_left_proof(h_and.clone())
                .map_err(|e| format!("repl cond fwd left: {e:?}"))?;
            let eq_raw = conjunction_right_proof(h_and)
                .map_err(|e| format!("repl cond fwd right: {e:?}"))?;
            let eq_v = convert(ext, &eq_set(elem1, (**val_body).clone()), eq_raw)?;
            let sep_and = characteristic(
                ext,
                FoundationAxiomTag::SeparationCharacteristic,
                &[dom1, lam_cond1, x.clone()],
                false,
                x_in_sep,
            )?;
            let x_in_d = conjunction_left_proof(sep_and.clone())
                .map_err(|e| format!("repl cond sep left: {e:?}"))?;
            let cond_raw = conjunction_right_proof(sep_and)
                .map_err(|e| format!("repl cond sep right: {e:?}"))?;
            let cond_p = convert(ext, cond_body, cond_raw)?;
            let inner_and = conjunction_introduction_proof(cond_p, eq_v)
                .map_err(|e| format!("repl cond inner and: {e:?}"))?;
            let full_and = conjunction_introduction_proof(x_in_d, inner_and)
                .map_err(|e| format!("repl cond full and: {e:?}"))?;
            exists_i(ext, &shift(&rhs), &x, full_and)
        })
    })?;
    let bwd = assume(ctx, &rhs, |c| {
        let h = indexed_hyp(c, 0)?;
        let ex_repl_target = CanonicalTerm::exists(
            CoreType::Set,
            CanonicalTerm::and(
                member(CanonicalTerm::Bound(0), shift(dom_or_sep)),
                eq_set(
                    shift(elem),
                    CanonicalTerm::app(shift(lam_val), CanonicalTerm::Bound(0)),
                ),
            ),
        );
        let ex_repl = exists_e(c, h, &ex_repl_target, |ext| {
            let x = CanonicalTerm::Bound(0);
            let dom1 = shift(dom);
            let lam_cond1 = shift(lam_cond);
            let lam_val1 = shift(lam_val);
            let elem1 = shift(elem);
            let h_and = indexed_hyp(ext, 0)?;
            let x_in_d = conjunction_left_proof(h_and.clone())
                .map_err(|e| format!("repl cond bwd left: {e:?}"))?;
            let rest = conjunction_right_proof(h_and)
                .map_err(|e| format!("repl cond bwd right: {e:?}"))?;
            let cond_p = conjunction_left_proof(rest.clone())
                .map_err(|e| format!("repl cond bwd cond: {e:?}"))?;
            let eq_v =
                conjunction_right_proof(rest).map_err(|e| format!("repl cond bwd eq: {e:?}"))?;
            let cond_app = convert(
                ext,
                &CanonicalTerm::app(lam_cond1.clone(), x.clone()),
                cond_p,
            )?;
            let sep_conj = conjunction_introduction_proof(x_in_d, cond_app)
                .map_err(|e| format!("repl cond bwd sep conj: {e:?}"))?;
            let x_in_sep = characteristic(
                ext,
                FoundationAxiomTag::SeparationCharacteristic,
                &[dom1, lam_cond1, x.clone()],
                true,
                sep_conj,
            )?;
            let eq_app = convert(
                ext,
                &eq_set(elem1, CanonicalTerm::app(lam_val1, x.clone())),
                eq_v,
            )?;
            let repl_conj = conjunction_introduction_proof(x_in_sep, eq_app)
                .map_err(|e| format!("repl cond bwd repl conj: {e:?}"))?;
            exists_i(ext, &shift(&ex_repl_target), &x, repl_conj)
        })?;
        characteristic(
            c,
            FoundationAxiomTag::ReplacementCharacteristic,
            &[(**dom_or_sep).clone(), (**lam_val).clone(), elem.clone()],
            true,
            ex_repl,
        )
    })?;
    prop_ext(ctx, &lhs, &rhs, fwd, bwd)
}

/// Prove `(elem ∈ set_term) = (∃x_1. x_1 ∈ D_1 ∧ ... ∧ [C ∧] elem = V)` iteratively
/// over `n_bounds >= 1` using an explicit frame stack so deep multi-bound
/// comprehensions never overflow small thread stacks.
fn prove_repl_mem_eq(
    ctx: &Ctx,
    elem: &Term,
    set_term: &Term,
    n_bounds: usize,
    has_condition: bool,
) -> Build {
    if n_bounds <= 1 {
        return prove_repl_mem_eq_base(ctx, elem, set_term, has_condition);
    }
    struct OuterReplFrame<'a> {
        ctx: Ctx,
        elem: Term,
        set_term: &'a Term,
        repl_app: &'a Term,
        dom: &'a Term,
        lam_inner: &'a Term,
        inner_set: &'a Term,
    }

    let mut frames: Vec<OuterReplFrame<'_>> = Vec::with_capacity(n_bounds - 1);
    let mut cur_ctx = ctx.clone();
    let mut cur_elem = elem.clone();
    let mut cur_set = set_term;
    let mut rem_bounds = n_bounds;

    while rem_bounds > 1 {
        // `cur_set = FamilyUnion(Repl(dom, λx. inner_set(x)))`.
        let CanonicalTerm::App(fu_tag, repl_app) = cur_set else {
            return Err("prove_repl_mem_eq: expected FamilyUnion".into());
        };
        if **fu_tag != CanonicalTerm::Intrinsic(CoreIntrinsicTag::FamilyUnion) {
            return Err("prove_repl_mem_eq: expected FamilyUnion intrinsic".into());
        }
        let CanonicalTerm::App(repl_dom, lam_inner) = repl_app.as_ref() else {
            return Err("prove_repl_mem_eq: expected Repl inside FamilyUnion".into());
        };
        let CanonicalTerm::App(repl_tag, dom) = repl_dom.as_ref() else {
            return Err("prove_repl_mem_eq: expected Repl tag inside FamilyUnion".into());
        };
        if **repl_tag != CanonicalTerm::Intrinsic(CoreIntrinsicTag::Repl) {
            return Err("prove_repl_mem_eq: expected Repl intrinsic inside FamilyUnion".into());
        }
        let CanonicalTerm::Lam(CoreType::Set, inner_set) = lam_inner.as_ref() else {
            return Err("prove_repl_mem_eq: inner body is not Set lambda".into());
        };
        let next_ctx = cur_ctx.extend_binder(CoreType::Set);
        let next_elem = shift(&cur_elem);
        frames.push(OuterReplFrame {
            ctx: cur_ctx,
            elem: cur_elem,
            set_term: cur_set,
            repl_app: repl_app.as_ref(),
            dom: dom.as_ref(),
            lam_inner: lam_inner.as_ref(),
            inner_set: inner_set.as_ref(),
        });
        cur_ctx = next_ctx;
        cur_elem = next_elem;
        cur_set = inner_set.as_ref();
        rem_bounds -= 1;
    }

    let mut inner_eq = prove_repl_mem_eq_base(&cur_ctx, &cur_elem, cur_set, has_condition)?;

    for frame in frames.into_iter().rev() {
        let ctx = &frame.ctx;
        let elem = &frame.elem;
        let set_term = frame.set_term;
        let repl_app = frame.repl_app;
        let dom = frame.dom;
        let lam_inner = frame.lam_inner;
        let inner_set = frame.inner_set;

        let inner_fof = match inner_eq.statement().term() {
            CanonicalTerm::Eq(CoreType::Prop, _, r) => (**r).clone(),
            _ => return Err("prove_repl_mem_eq: inner IH did not produce Prop equality".into()),
        };
        let ih_forall = felix_kernel::forall_introduction_proof(ctx, CoreType::Set, inner_eq)
            .map_err(|e| format!("repl nested forall_i IH: {e:?}"))?;

        let lhs = member(elem.clone(), set_term.clone());
        let rhs = CanonicalTerm::exists(
            CoreType::Set,
            CanonicalTerm::and(
                member(CanonicalTerm::Bound(0), shift(dom)),
                inner_fof.clone(),
            ),
        );
        inner_eq = with_proof(ctx, ih_forall, |ctx_ih| {
            let fwd = assume(ctx_ih, &lhs, |c| {
                let h = indexed_hyp(c, 0)?;
                let ex_u = characteristic(
                    c,
                    FoundationAxiomTag::FamilyUnionCharacteristic,
                    &[repl_app.clone(), elem.clone()],
                    false,
                    h,
                )?;
                exists_e(c, ex_u, &rhs, |c_u| {
                    let u = CanonicalTerm::Bound(0);
                    let dom_u = shift(dom);
                    let lam_inner_u = shift(lam_inner);
                    let elem_u = shift(elem);
                    let rhs_u = shift(&rhs);
                    let h_u = indexed_hyp(c_u, 0)?;
                    let u_in_repl = conjunction_left_proof(h_u.clone())
                        .map_err(|e| format!("repl nested fwd u left: {e:?}"))?;
                    let elem_in_u = conjunction_right_proof(h_u)
                        .map_err(|e| format!("repl nested fwd u right: {e:?}"))?;
                    let ex_x = characteristic(
                        c_u,
                        FoundationAxiomTag::ReplacementCharacteristic,
                        &[dom_u, lam_inner_u, u.clone()],
                        false,
                        u_in_repl,
                    )?;
                    with_proof(c_u, elem_in_u, |c_u2| {
                        exists_e(c_u2, ex_x.weaken_hypotheses(1), &rhs_u, |c_x| {
                            let x = CanonicalTerm::Bound(0);
                            let elem_x = shift(&elem_u);
                            let inner_set_x = felix_core::shift_canonical(1, 1, inner_set);
                            let rhs_x = shift(&rhs_u);
                            let h_x = indexed_hyp(c_x, 0)?;
                            let elem_in_u_x = indexed_hyp(c_x, 1)?;
                            let x_in_d = conjunction_left_proof(h_x.clone())
                                .map_err(|e| format!("repl nested fwd x left: {e:?}"))?;
                            let u_eq_raw = conjunction_right_proof(h_x)
                                .map_err(|e| format!("repl nested fwd x right: {e:?}"))?;
                            let u_eq_inner = convert(
                                c_x,
                                &eq_set(CanonicalTerm::Bound(1), inner_set_x),
                                u_eq_raw,
                            )?;
                            let elem_in_inner = rewrite_set(c_x, &elem_x, u_eq_inner, elem_in_u_x)?;
                            // Instantiate hoisted `ih_forall` (4 hypotheses deeper: lhs, h_u, elem_in_u, h_x) at `x`.
                            let ih_x =
                                specialize(c_x, indexed_hyp(c_x, 4)?, std::slice::from_ref(&x))?;
                            let inner_p = eq_mp(ih_x, elem_in_inner)?;
                            let x_and = conjunction_introduction_proof(x_in_d, inner_p)
                                .map_err(|e| format!("repl nested fwd x_and: {e:?}"))?;
                            exists_i(c_x, &rhs_x, &x, x_and)
                        })
                    })
                })
            })?;
            let bwd = assume(ctx_ih, &rhs, |c| {
                let h = indexed_hyp(c, 0)?;
                let ex_u_target = CanonicalTerm::exists(
                    CoreType::Set,
                    CanonicalTerm::and(
                        member(CanonicalTerm::Bound(0), shift(repl_app)),
                        member(shift(elem), CanonicalTerm::Bound(0)),
                    ),
                );
                let ex_u = exists_e(c, h, &ex_u_target, |c_x| {
                    let x = CanonicalTerm::Bound(0);
                    let dom_x = shift(dom);
                    let lam_inner_x = shift(lam_inner);
                    let h_x = indexed_hyp(c_x, 0)?;
                    let x_in_d = conjunction_left_proof(h_x.clone())
                        .map_err(|e| format!("repl nested bwd x left: {e:?}"))?;
                    let inner_p = conjunction_right_proof(h_x)
                        .map_err(|e| format!("repl nested bwd x right: {e:?}"))?;
                    // Instantiate hoisted `ih_forall` (2 hypotheses deeper: rhs, h_x) at `x`.
                    let ih_x = specialize(c_x, indexed_hyp(c_x, 2)?, std::slice::from_ref(&x))?;
                    let elem_in_inner = eq_mp(eq_sym(c_x, ih_x)?, inner_p)?;
                    // Witness `u = inner_set` in `FamilyUnionCharacteristic`:
                    // prove `inner_set ∈ Repl(dom_x, lam_inner_x)` via witness `x`.
                    let ex_wit_target = CanonicalTerm::exists(
                        CoreType::Set,
                        CanonicalTerm::and(
                            member(CanonicalTerm::Bound(0), shift(&dom_x)),
                            eq_set(
                                shift(inner_set),
                                CanonicalTerm::app(shift(&lam_inner_x), CanonicalTerm::Bound(0)),
                            ),
                        ),
                    );
                    let eq_refl = convert(
                        c_x,
                        &eq_set(
                            inner_set.clone(),
                            CanonicalTerm::app(lam_inner_x.clone(), x.clone()),
                        ),
                        reflexive(c_x, inner_set)?,
                    )?;
                    let wit_and = conjunction_introduction_proof(x_in_d, eq_refl)
                        .map_err(|e| format!("repl nested bwd wit_and: {e:?}"))?;
                    let ex_wit = exists_i(c_x, &ex_wit_target, &x, wit_and)?;
                    let inner_in_repl = characteristic(
                        c_x,
                        FoundationAxiomTag::ReplacementCharacteristic,
                        &[dom_x, lam_inner_x, inner_set.clone()],
                        true,
                        ex_wit,
                    )?;
                    let fu_and = conjunction_introduction_proof(inner_in_repl, elem_in_inner)
                        .map_err(|e| format!("repl nested bwd fu_and: {e:?}"))?;
                    exists_i(c_x, &shift(&ex_u_target), inner_set, fu_and)
                })?;
                characteristic(
                    c,
                    FoundationAxiomTag::FamilyUnionCharacteristic,
                    &[repl_app.clone(), elem.clone()],
                    true,
                    ex_u,
                )
            })?;
            prop_ext(ctx_ih, &lhs, &rhs, fwd, bwd)
        })?;
    }
    Ok(inner_eq)
}

/// Prove `∀z:Set. (z ∈ set_term) = FOF_RHS(z)` in `felix_kernel` for a local
/// nested comprehension `FamilyUnion(Repl(D_1, λx_1. ... Repl(D_k [or Sep], λx_k. V)))`
/// or indexed family union `FamilyUnion(Repl(D [or Sep], λx. V(x)))`.
pub fn prove_local_nested_repl_mem_iff(ctx: &Ctx, set_term: &Term) -> Option<Build> {
    // Check if `set_term` is `FamilyUnion(Repl(dom, λx. inner))`.
    let CanonicalTerm::App(fu_tag, repl_app) = set_term else {
        return None;
    };
    if **fu_tag != CanonicalTerm::Intrinsic(CoreIntrinsicTag::FamilyUnion) {
        return None;
    }
    // Count nested `FamilyUnion(Repl(..., λ. ...))` layers ending in `Repl(dom_last, λ. val)`.
    let mut cur = set_term;
    let mut n_bounds = 0usize;
    let mut is_nested_repl = false;
    let mut has_condition = false;
    loop {
        if let CanonicalTerm::App(fu, inner_repl) = cur {
            if **fu == CanonicalTerm::Intrinsic(CoreIntrinsicTag::FamilyUnion) {
                if let CanonicalTerm::App(rd, lam) = inner_repl.as_ref() {
                    if let CanonicalTerm::App(rt, _) = rd.as_ref() {
                        if **rt == CanonicalTerm::Intrinsic(CoreIntrinsicTag::Repl) {
                            if let CanonicalTerm::Lam(CoreType::Set, body) = lam.as_ref() {
                                n_bounds += 1;
                                cur = body;
                                continue;
                            }
                        }
                    }
                }
            }
        }
        if let CanonicalTerm::App(rd, lam) = cur {
            if let CanonicalTerm::App(rt, dom_or_sep) = rd.as_ref() {
                if **rt == CanonicalTerm::Intrinsic(CoreIntrinsicTag::Repl)
                    && matches!(lam.as_ref(), CanonicalTerm::Lam(CoreType::Set, _))
                {
                    n_bounds += 1;
                    is_nested_repl = true;
                    if let CanonicalTerm::App(sd, sl) = dom_or_sep.as_ref() {
                        if let CanonicalTerm::App(st, _) = sd.as_ref() {
                            if **st == CanonicalTerm::Intrinsic(CoreIntrinsicTag::Sep)
                                && matches!(sl.as_ref(), CanonicalTerm::Lam(CoreType::Set, _))
                            {
                                has_condition = true;
                            }
                        }
                    }
                }
            }
        }
        break;
    }
    if is_nested_repl && n_bounds >= 2 {
        return Some(introduce_foralls(ctx, &[CoreType::Set], |c_z| {
            prove_repl_mem_eq(
                c_z,
                &CanonicalTerm::Bound(0),
                &shift(set_term),
                n_bounds,
                has_condition,
            )
        }));
    }
    // Otherwise check single-layer indexed family union `FamilyUnion(Repl(dom [or Sep], λx. V(x)))`.
    if let CanonicalTerm::App(rd, lam) = repl_app.as_ref() {
        if let CanonicalTerm::App(rt, dom_or_sep) = rd.as_ref() {
            if **rt == CanonicalTerm::Intrinsic(CoreIntrinsicTag::Repl)
                && matches!(lam.as_ref(), CanonicalTerm::Lam(CoreType::Set, _))
            {
                let mut cond = false;
                if let CanonicalTerm::App(sd, sl) = dom_or_sep.as_ref() {
                    if let CanonicalTerm::App(st, _) = sd.as_ref() {
                        if **st == CanonicalTerm::Intrinsic(CoreIntrinsicTag::Sep)
                            && matches!(sl.as_ref(), CanonicalTerm::Lam(CoreType::Set, _))
                        {
                            cond = true;
                        }
                    }
                }
                return Some(introduce_foralls(ctx, &[CoreType::Set], |c_z| {
                    prove_family_union_repl_mem_eq(
                        c_z,
                        &CanonicalTerm::Bound(0),
                        &shift(set_term),
                        cond,
                    )
                }));
            }
        }
    }
    None
}

/// Prove `(elem ∈ FamilyUnion(Repl(dom_or_sep, λx. V(x)))) = (∃x. x ∈ D ∧ [C(x) ∧] elem ∈ V(x))`.
fn prove_family_union_repl_mem_eq(
    ctx: &Ctx,
    elem: &Term,
    set_term: &Term,
    has_condition: bool,
) -> Build {
    let CanonicalTerm::App(fu_tag, repl_app) = set_term else {
        return Err("prove_family_union_repl_mem_eq: expected FamilyUnion".into());
    };
    if **fu_tag != CanonicalTerm::Intrinsic(CoreIntrinsicTag::FamilyUnion) {
        return Err("prove_family_union_repl_mem_eq: expected FamilyUnion intrinsic".into());
    }
    let CanonicalTerm::App(repl_dom, lam_val) = repl_app.as_ref() else {
        return Err("prove_family_union_repl_mem_eq: expected Repl".into());
    };
    let CanonicalTerm::App(repl_tag, dom_or_sep) = repl_dom.as_ref() else {
        return Err("prove_family_union_repl_mem_eq: expected Repl tag".into());
    };
    if **repl_tag != CanonicalTerm::Intrinsic(CoreIntrinsicTag::Repl) {
        return Err("prove_family_union_repl_mem_eq: expected Repl intrinsic".into());
    }
    let CanonicalTerm::Lam(CoreType::Set, val_body) = lam_val.as_ref() else {
        return Err("prove_family_union_repl_mem_eq: value is not Set lambda".into());
    };
    let (dom, lam_cond_opt, cond_body_opt) = if has_condition {
        let CanonicalTerm::App(sep_dom, lam_cond) = dom_or_sep.as_ref() else {
            return Err("prove_family_union_repl_mem_eq: expected Sep".into());
        };
        let CanonicalTerm::App(sep_tag, d) = sep_dom.as_ref() else {
            return Err("prove_family_union_repl_mem_eq: expected Sep tag".into());
        };
        if **sep_tag != CanonicalTerm::Intrinsic(CoreIntrinsicTag::Sep) {
            return Err("prove_family_union_repl_mem_eq: expected Sep intrinsic".into());
        }
        let CanonicalTerm::Lam(CoreType::Set, cb) = lam_cond.as_ref() else {
            return Err("prove_family_union_repl_mem_eq: cond is not Set lambda".into());
        };
        (d.as_ref(), Some(lam_cond.as_ref()), Some(cb.as_ref()))
    } else {
        (dom_or_sep.as_ref(), None, None)
    };

    let mem_x = member(CanonicalTerm::Bound(0), shift(dom));
    let mem_elem = member(shift(elem), (**val_body).clone());
    let body_conj = match cond_body_opt {
        Some(c) => CanonicalTerm::and(mem_x, CanonicalTerm::and(c.clone(), mem_elem)),
        None => CanonicalTerm::and(mem_x, mem_elem),
    };
    let lhs = member(elem.clone(), set_term.clone());
    let rhs = CanonicalTerm::exists(CoreType::Set, body_conj);

    let fwd = assume(ctx, &lhs, |c| {
        let h = indexed_hyp(c, 0)?;
        let ex_u = characteristic(
            c,
            FoundationAxiomTag::FamilyUnionCharacteristic,
            &[(**repl_app).clone(), elem.clone()],
            false,
            h,
        )?;
        exists_e(c, ex_u, &rhs, |c_u| {
            let u = CanonicalTerm::Bound(0);
            let dom_or_sep_u = shift(dom_or_sep);
            let lam_val_u = shift(lam_val);
            let elem_u = shift(elem);
            let rhs_u = shift(&rhs);
            let h_u = indexed_hyp(c_u, 0)?;
            let u_in_repl = conjunction_left_proof(h_u.clone())
                .map_err(|e| format!("fu_repl fwd u left: {e:?}"))?;
            let elem_in_u =
                conjunction_right_proof(h_u).map_err(|e| format!("fu_repl fwd u right: {e:?}"))?;
            let ex_x = characteristic(
                c_u,
                FoundationAxiomTag::ReplacementCharacteristic,
                &[dom_or_sep_u, lam_val_u, u.clone()],
                false,
                u_in_repl,
            )?;
            with_proof(c_u, elem_in_u, |c_u2| {
                exists_e(c_u2, ex_x.weaken_hypotheses(1), &rhs_u, |c_x| {
                    let x = CanonicalTerm::Bound(0);
                    let elem_x = shift(&elem_u);
                    let val_x = felix_core::shift_canonical(1, 1, val_body);
                    let rhs_x = shift(&rhs_u);
                    let h_x = indexed_hyp(c_x, 0)?;
                    let elem_in_u_x = indexed_hyp(c_x, 1)?;
                    let x_in_ds = conjunction_left_proof(h_x.clone())
                        .map_err(|e| format!("fu_repl fwd x left: {e:?}"))?;
                    let u_eq_raw = conjunction_right_proof(h_x)
                        .map_err(|e| format!("fu_repl fwd x right: {e:?}"))?;
                    let u_eq_v = convert(c_x, &eq_set(CanonicalTerm::Bound(1), val_x), u_eq_raw)?;
                    let elem_in_v = rewrite_set(c_x, &elem_x, u_eq_v, elem_in_u_x)?;
                    let full_and = if let (Some(lc), Some(cb)) = (lam_cond_opt, cond_body_opt) {
                        let dom_x = shift(&shift(dom));
                        let lc_x = shift(&shift(lc));
                        let cb_x = felix_core::shift_canonical(1, 1, cb);
                        let sep_and = characteristic(
                            c_x,
                            FoundationAxiomTag::SeparationCharacteristic,
                            &[dom_x, lc_x, x.clone()],
                            false,
                            x_in_ds,
                        )?;
                        let x_in_d = conjunction_left_proof(sep_and.clone())
                            .map_err(|e| format!("fu_repl fwd sep left: {e:?}"))?;
                        let cond_raw = conjunction_right_proof(sep_and)
                            .map_err(|e| format!("fu_repl fwd sep right: {e:?}"))?;
                        let cond_p = convert(c_x, &cb_x, cond_raw)?;
                        let inner = conjunction_introduction_proof(cond_p, elem_in_v)
                            .map_err(|e| format!("fu_repl fwd inner: {e:?}"))?;
                        conjunction_introduction_proof(x_in_d, inner)
                            .map_err(|e| format!("fu_repl fwd full: {e:?}"))?
                    } else {
                        conjunction_introduction_proof(x_in_ds, elem_in_v)
                            .map_err(|e| format!("fu_repl fwd full: {e:?}"))?
                    };
                    exists_i(c_x, &rhs_x, &x, full_and)
                })
            })
        })
    })?;
    let bwd = assume(ctx, &rhs, |c| {
        let h = indexed_hyp(c, 0)?;
        let ex_u_target = CanonicalTerm::exists(
            CoreType::Set,
            CanonicalTerm::and(
                member(CanonicalTerm::Bound(0), shift(repl_app)),
                member(shift(elem), CanonicalTerm::Bound(0)),
            ),
        );
        let ex_u = exists_e(c, h, &ex_u_target, |c_x| {
            let x = CanonicalTerm::Bound(0);
            let dom_or_sep_x = shift(dom_or_sep);
            let lam_val_x = shift(lam_val);
            let h_x = indexed_hyp(c_x, 0)?;
            let (x_in_ds, elem_in_v) = if let Some(lc) = lam_cond_opt {
                let dom_x = shift(dom);
                let lc_x = shift(lc);
                let x_in_d = conjunction_left_proof(h_x.clone())
                    .map_err(|e| format!("fu_repl bwd d: {e:?}"))?;
                let rest =
                    conjunction_right_proof(h_x).map_err(|e| format!("fu_repl bwd rest: {e:?}"))?;
                let cond_p = conjunction_left_proof(rest.clone())
                    .map_err(|e| format!("fu_repl bwd cond: {e:?}"))?;
                let ev =
                    conjunction_right_proof(rest).map_err(|e| format!("fu_repl bwd ev: {e:?}"))?;
                let cond_app = convert(c_x, &CanonicalTerm::app(lc_x.clone(), x.clone()), cond_p)?;
                let sep_and = conjunction_introduction_proof(x_in_d, cond_app)
                    .map_err(|e| format!("fu_repl bwd sep_and: {e:?}"))?;
                let x_in_sep = characteristic(
                    c_x,
                    FoundationAxiomTag::SeparationCharacteristic,
                    &[dom_x, lc_x, x.clone()],
                    true,
                    sep_and,
                )?;
                (x_in_sep, ev)
            } else {
                let x_in_d = conjunction_left_proof(h_x.clone())
                    .map_err(|e| format!("fu_repl bwd d: {e:?}"))?;
                let ev =
                    conjunction_right_proof(h_x).map_err(|e| format!("fu_repl bwd ev: {e:?}"))?;
                (x_in_d, ev)
            };
            let ex_wit_target = CanonicalTerm::exists(
                CoreType::Set,
                CanonicalTerm::and(
                    member(CanonicalTerm::Bound(0), shift(&dom_or_sep_x)),
                    eq_set(
                        shift(val_body),
                        CanonicalTerm::app(shift(&lam_val_x), CanonicalTerm::Bound(0)),
                    ),
                ),
            );
            let eq_refl = convert(
                c_x,
                &eq_set(
                    (**val_body).clone(),
                    CanonicalTerm::app(lam_val_x.clone(), x.clone()),
                ),
                reflexive(c_x, val_body)?,
            )?;
            let wit_and = conjunction_introduction_proof(x_in_ds, eq_refl)
                .map_err(|e| format!("fu_repl bwd wit_and: {e:?}"))?;
            let ex_wit = exists_i(c_x, &ex_wit_target, &x, wit_and)?;
            let v_in_repl = characteristic(
                c_x,
                FoundationAxiomTag::ReplacementCharacteristic,
                &[dom_or_sep_x, lam_val_x, (**val_body).clone()],
                true,
                ex_wit,
            )?;
            let fu_and = conjunction_introduction_proof(v_in_repl, elem_in_v)
                .map_err(|e| format!("fu_repl bwd fu_and: {e:?}"))?;
            exists_i(c_x, &shift(&ex_u_target), val_body, fu_and)
        })?;
        characteristic(
            c,
            FoundationAxiomTag::FamilyUnionCharacteristic,
            &[(**repl_app).clone(), elem.clone()],
            true,
            ex_u,
        )
    })?;
    prop_ext(ctx, &lhs, &rhs, fwd, bwd)
}

/// Recognize a finite set literal `canonical_set_insert(a_1, ... canonical_set_insert(a_k, Empty))`
/// with `2 <= k <= 16` and return its elements `[a_1, ..., a_k]`.
fn recognize_finite_set_literal(set_term: &Term) -> Option<Vec<Term>> {
    let mut elems = Vec::new();
    let mut cur = set_term;
    loop {
        if *cur == CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty) {
            break;
        }
        let CanonicalTerm::App(fu, pair_outer) = cur else {
            return None;
        };
        if **fu != CanonicalTerm::Intrinsic(CoreIntrinsicTag::FamilyUnion) {
            return None;
        }
        let CanonicalTerm::App(ps_l, tail) = pair_outer.as_ref() else {
            return None;
        };
        let CanonicalTerm::App(ps_tag, sing) = ps_l.as_ref() else {
            return None;
        };
        if **ps_tag != CanonicalTerm::Intrinsic(CoreIntrinsicTag::PairSet) {
            return None;
        }
        let CanonicalTerm::App(ps2_l, e2) = sing.as_ref() else {
            return None;
        };
        let CanonicalTerm::App(ps2_tag, e1) = ps2_l.as_ref() else {
            return None;
        };
        if **ps2_tag != CanonicalTerm::Intrinsic(CoreIntrinsicTag::PairSet) || e1 != e2 {
            return None;
        }
        elems.push((**e1).clone());
        if elems.len() > 16 {
            return None;
        }
        cur = tail.as_ref();
    }
    if elems.len() >= 2 {
        Some(elems)
    } else {
        None
    }
}

/// Prove `(elem ∈ canonical_set_insert(head, tail)) = ((elem = head) ∨ (elem ∈ tail))`
/// purely in `felix_kernel` from `FamilyUnionCharacteristic` and `PairSetCharacteristic`.
fn prove_cons_mem_eq(ctx: &Ctx, elem: &Term, head: &Term, tail: &Term) -> Build {
    let pair_hh = CanonicalTerm::app(
        CanonicalTerm::app(
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::PairSet),
            head.clone(),
        ),
        head.clone(),
    );
    let pair_sh_t = CanonicalTerm::app(
        CanonicalTerm::app(
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::PairSet),
            pair_hh.clone(),
        ),
        tail.clone(),
    );
    let cons_ht = CanonicalTerm::app(
        CanonicalTerm::Intrinsic(CoreIntrinsicTag::FamilyUnion),
        pair_sh_t.clone(),
    );
    let lhs = member(elem.clone(), cons_ht);
    let eq_eh = eq_set(elem.clone(), head.clone());
    let mem_et = member(elem.clone(), tail.clone());
    let rhs = CanonicalTerm::or(eq_eh.clone(), mem_et.clone());

    let fwd = assume(ctx, &lhs, |c| {
        let h_in = indexed_hyp(c, 0)?;
        let ex_w = characteristic(
            c,
            FoundationAxiomTag::FamilyUnionCharacteristic,
            &[pair_sh_t.clone(), elem.clone()],
            false,
            h_in,
        )?;
        exists_e(c, ex_w, &rhs, |cw| {
            let elem_w = shift(elem);
            let head_w = shift(head);
            let tail_w = shift(tail);
            let pair_hh_w = shift(&pair_hh);
            let rhs_w = shift(&rhs);
            let w = CanonicalTerm::Bound(0);
            let h_conj = indexed_hyp(cw, 0)?;
            let w_in_p = conjunction_left_proof(h_conj.clone())
                .map_err(|e| format!("cons fwd left: {e:?}"))?;
            let e_in_w =
                conjunction_right_proof(h_conj).map_err(|e| format!("cons fwd right: {e:?}"))?;
            let w_disj = characteristic(
                cw,
                FoundationAxiomTag::PairSetCharacteristic,
                &[pair_hh_w.clone(), tail_w.clone(), w.clone()],
                false,
                w_in_p,
            )?;
            cases(
                cw,
                w_disj,
                &rhs_w,
                |cl| {
                    let h_eq_sh = indexed_hyp(cl, 0)?;
                    let pred = CanonicalTerm::lam(
                        CoreType::Set,
                        member(shift(&elem_w), CanonicalTerm::Bound(0)),
                    );
                    let e_in_sh = rewrite(cl, h_eq_sh, &pred, e_in_w.weaken_hypotheses(1))?;
                    let e_disj = characteristic(
                        cl,
                        FoundationAxiomTag::PairSetCharacteristic,
                        &[head_w.clone(), head_w.clone(), elem_w.clone()],
                        false,
                        e_in_sh,
                    )?;
                    let eq_eh_w = eq_set(elem_w.clone(), head_w.clone());
                    let pf_eh = cases(
                        cl,
                        e_disj,
                        &eq_eh_w,
                        |c1| indexed_hyp(c1, 0),
                        |c2| indexed_hyp(c2, 0),
                    )?;
                    disj_left(cl, pf_eh, &member(elem_w.clone(), tail_w.clone()))
                },
                |cr| {
                    let h_eq_t = indexed_hyp(cr, 0)?;
                    let pred = CanonicalTerm::lam(
                        CoreType::Set,
                        member(shift(&elem_w), CanonicalTerm::Bound(0)),
                    );
                    let e_in_t = rewrite(cr, h_eq_t, &pred, e_in_w.weaken_hypotheses(1))?;
                    disj_right(cr, &eq_set(elem_w.clone(), head_w.clone()), e_in_t)
                },
            )
        })
    })?;

    let bwd = assume(ctx, &rhs, |c| {
        let h_disj = indexed_hyp(c, 0)?;
        let ex_target = CanonicalTerm::exists(
            CoreType::Set,
            CanonicalTerm::and(
                member(CanonicalTerm::Bound(0), shift(&pair_sh_t)),
                member(shift(elem), CanonicalTerm::Bound(0)),
            ),
        );
        cases(
            c,
            h_disj,
            &lhs,
            |cl| {
                let h_eh = indexed_hyp(cl, 0)?;
                let e_disj = disj_left(cl, h_eh, &eq_eh)?;
                let e_in_sh = characteristic(
                    cl,
                    FoundationAxiomTag::PairSetCharacteristic,
                    &[head.clone(), head.clone(), elem.clone()],
                    true,
                    e_disj,
                )?;
                let sh_refl = reflexive(cl, &pair_hh)?;
                let sh_disj = disj_left(cl, sh_refl, &eq_set(pair_hh.clone(), tail.clone()))?;
                let sh_in_p = characteristic(
                    cl,
                    FoundationAxiomTag::PairSetCharacteristic,
                    &[pair_hh.clone(), tail.clone(), pair_hh.clone()],
                    true,
                    sh_disj,
                )?;
                let conj = conjunction_introduction_proof(sh_in_p, e_in_sh)
                    .map_err(|e| format!("cons bwd l conj: {e:?}"))?;
                let ex_w = exists_i(cl, &ex_target, &pair_hh, conj)?;
                characteristic(
                    cl,
                    FoundationAxiomTag::FamilyUnionCharacteristic,
                    &[pair_sh_t.clone(), elem.clone()],
                    true,
                    ex_w,
                )
            },
            |cr| {
                let h_et = indexed_hyp(cr, 0)?;
                let t_refl = reflexive(cr, tail)?;
                let t_disj = disj_right(cr, &eq_set(tail.clone(), pair_hh.clone()), t_refl)?;
                let t_in_p = characteristic(
                    cr,
                    FoundationAxiomTag::PairSetCharacteristic,
                    &[pair_hh.clone(), tail.clone(), tail.clone()],
                    true,
                    t_disj,
                )?;
                let conj = conjunction_introduction_proof(t_in_p, h_et)
                    .map_err(|e| format!("cons bwd r conj: {e:?}"))?;
                let ex_w = exists_i(cr, &ex_target, tail, conj)?;
                characteristic(
                    cr,
                    FoundationAxiomTag::FamilyUnionCharacteristic,
                    &[pair_sh_t.clone(), elem.clone()],
                    true,
                    ex_w,
                )
            },
        )
    })?;

    prop_ext(ctx, &lhs, &rhs, fwd, bwd)
}

fn prove_finite_set_elems_mem_eq(ctx: &Ctx, elem: &Term, elems: &[Term]) -> Build {
    debug_assert!(!elems.is_empty());
    if elems.len() == 1 {
        let a = &elems[0];
        let empty = CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty);
        let cons_a_empty = canonical_set_insert(a.clone(), empty.clone());
        let step = prove_cons_mem_eq(ctx, elem, a, &empty)?;
        let lhs = member(elem.clone(), cons_a_empty);
        let rhs = eq_set(elem.clone(), a.clone());
        // Hoist `step` once via `with_proof` so both `fwd` and `bwd` reference it
        // by hypothesis index rather than duplicating its proof tree.
        return with_proof(ctx, step, |c_step| {
            let fwd = assume(c_step, &lhs, |c| {
                let h = indexed_hyp(c, 0)?;
                let step_h = indexed_hyp(c, 1)?;
                let disj = eq_mp(step_h, h)?;
                cases(
                    c,
                    disj,
                    &rhs,
                    |cl| indexed_hyp(cl, 0),
                    |cr| {
                        let h_emp = indexed_hyp(cr, 0)?;
                        let bot = characteristic(
                            cr,
                            FoundationAxiomTag::EmptyCharacteristic,
                            std::slice::from_ref(elem),
                            false,
                            h_emp,
                        )?;
                        falsum_elim(cr, bot, &rhs)
                    },
                )
            })?;
            let bwd = assume(c_step, &rhs, |c| {
                let h = indexed_hyp(c, 0)?;
                let step_h = indexed_hyp(c, 1)?;
                let disj = disj_left(c, h, &member(elem.clone(), empty.clone()))?;
                let step_sym = eq_sym(c, step_h)?;
                eq_mp(step_sym, disj)
            })?;
            prop_ext(c_step, &lhs, &rhs, fwd, bwd)
        });
    }
    let head = &elems[0];
    let rest = &elems[1..];
    let tail_term = rest.iter().rev().fold(
        CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty),
        |acc, e| canonical_set_insert(e.clone(), acc),
    );
    let full_term = canonical_set_insert(head.clone(), tail_term.clone());
    let step = prove_cons_mem_eq(ctx, elem, head, &tail_term)?;
    let tail_eq = prove_finite_set_elems_mem_eq(ctx, elem, rest)?;
    let tail_rhs = match tail_eq.statement().term() {
        CanonicalTerm::Eq(CoreType::Prop, _, r) => (**r).clone(),
        _ => return Err("finite set tail proof not Prop eq".into()),
    };
    let lhs = member(elem.clone(), full_term);
    let eq_eh = eq_set(elem.clone(), head.clone());
    let rhs = CanonicalTerm::or(eq_eh.clone(), tail_rhs.clone());
    // Hoist both `step` and `tail_eq` once per recursion level so the proof size
    // stays O(k) instead of O(2^k).
    with_proof(ctx, step, |c1| {
        with_proof(c1, tail_eq.weaken_hypotheses(1), |c2| {
            // In `c2`: hyp 0 = `tail_eq`, hyp 1 = `step`.
            let fwd = assume(c2, &lhs, |c| {
                // hyp 0 = `lhs`, hyp 1 = `tail_eq`, hyp 2 = `step`.
                let h = indexed_hyp(c, 0)?;
                let step_h = indexed_hyp(c, 2)?;
                let disj = eq_mp(step_h, h)?;
                cases(
                    c,
                    disj,
                    &rhs,
                    |cl| disj_left(cl, indexed_hyp(cl, 0)?, &tail_rhs),
                    |cr| {
                        // hyp 0 = `elem ∈ tail`, hyp 1 = `lhs`, hyp 2 = `tail_eq`.
                        let h_t = indexed_hyp(cr, 0)?;
                        let tail_h = indexed_hyp(cr, 2)?;
                        let pf_tail = eq_mp(tail_h, h_t)?;
                        disj_right(cr, &eq_eh, pf_tail)
                    },
                )
            })?;
            let bwd = assume(c2, &rhs, |c| {
                // hyp 0 = `rhs`, hyp 1 = `tail_eq`, hyp 2 = `step`.
                let h = indexed_hyp(c, 0)?;
                let step_h = indexed_hyp(c, 2)?;
                let step_sym = eq_sym(c, step_h)?;
                let mid = CanonicalTerm::or(eq_eh.clone(), member(elem.clone(), tail_term.clone()));
                let mid_pf = cases(
                    c,
                    h,
                    &mid,
                    |cl| {
                        disj_left(
                            cl,
                            indexed_hyp(cl, 0)?,
                            &member(elem.clone(), tail_term.clone()),
                        )
                    },
                    |cr| {
                        // hyp 0 = `tail_rhs`, hyp 1 = `rhs`, hyp 2 = `tail_eq`.
                        let h_tr = indexed_hyp(cr, 0)?;
                        let tail_h = indexed_hyp(cr, 2)?;
                        let te_sym = eq_sym(cr, tail_h)?;
                        let pf_in_t = eq_mp(te_sym, h_tr)?;
                        disj_right(cr, &eq_eh, pf_in_t)
                    },
                )?;
                eq_mp(step_sym, mid_pf)
            })?;
            prop_ext(c2, &lhs, &rhs, fwd, bwd)
        })
    })
}

/// Prove the pure-FOF membership biconditional `∀x:Set. (x ∈ {a_1, ..., a_k}) = (x = a_1 ∨ ... ∨ x = a_k)`
/// purely in `felix_kernel` for a local `Let I = {a_1, ..., a_k}` binding (`2 <= k <= 16`).
pub fn prove_local_finite_set_mem_iff(ctx: &Ctx, set_term: &Term) -> Option<Build> {
    let elems = recognize_finite_set_literal(set_term)?;
    Some(introduce_foralls(ctx, &[CoreType::Set], |c_x| {
        let shifted_elems: Vec<Term> = elems.iter().map(shift).collect();
        prove_finite_set_elems_mem_eq(c_x, &CanonicalTerm::Bound(0), &shifted_elems)
    }))
}
