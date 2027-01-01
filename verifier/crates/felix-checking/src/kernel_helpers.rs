//! Reusable natural-deduction proof combinators built strictly on top of the
//! sealed `felix_kernel::proof` API.
//!
//! Nothing in this module can forge a `KernelDerivation` or bypass `felix_kernel`;
//! every constructed proof is independently replayable via
//! `felix_kernel::replay_closed_derivation`.

use felix_core::{
    check_scoped_canonical_core, instantiate_canonical, shift_canonical, CanonicalTerm,
    CoreIntrinsicTag, CoreType, FoundationAxiomTag, FrozenCheckedCore, ScopedCheckedCore,
};
use felix_kernel::{
    conjunction_introduction_proof, conjunction_left_proof, conjunction_right_proof,
    conversion_proof, disjunction_elimination_proof, disjunction_left_proof,
    disjunction_right_proof, double_negation_elimination_proof,
    equality_congruence_application_proof, equality_modus_ponens_proof, equality_reflexivity_proof,
    existential_elimination_proof, existential_introduction_proof, falsum_elimination_proof,
    forall_elimination_proof, forall_introduction_proof, foundation_proof, hypothesis_proof,
    implication_elimination_proof, implication_introduction_proof, imported_proof,
    negation_elimination_proof, negation_introduction_proof, truth_introduction_proof, BuiltProof,
    HypothesisIx, ImportIx, ProofContext,
};

use crate::identity::GlobalId;

pub type Term = CanonicalTerm<GlobalId>;
pub type Ctx = ProofContext<GlobalId>;
pub type Proof = BuiltProof<GlobalId>;
pub type Build<T = Proof> = Result<T, String>;
pub type ProofImport<'a> = (ImportIx, &'a FrozenCheckedCore<GlobalId>);

#[inline]
pub fn empty() -> Term {
    CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty)
}

#[inline]
pub fn pair_set(a: Term, b: Term) -> Term {
    CanonicalTerm::app(
        CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::PairSet), a),
        b,
    )
}

#[inline]
pub fn singleton(a: Term) -> Term {
    pair_set(a.clone(), a)
}

#[inline]
pub fn family_union(f: Term) -> Term {
    CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::FamilyUnion), f)
}

#[inline]
pub fn power_set(a: Term) -> Term {
    CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::PowerSet), a)
}

#[inline]
pub fn sep(dom: Term, pred: Term) -> Term {
    CanonicalTerm::app(
        CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::Sep), dom),
        pred,
    )
}

#[inline]
pub fn repl(dom: Term, func: Term) -> Term {
    CanonicalTerm::app(
        CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::Repl), dom),
        func,
    )
}

#[inline]
pub fn univ_of(seed: Term) -> Term {
    CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::UnivOf), seed)
}

#[inline]
pub fn member(elem: Term, set: Term) -> Term {
    CanonicalTerm::app(
        CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member), elem),
        set,
    )
}

#[inline]
pub fn ordered_pair(a: Term, b: Term) -> Term {
    CanonicalTerm::app(
        CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::OrderedPair), a),
        b,
    )
}

#[inline]
pub fn fst(p: Term) -> Term {
    CanonicalTerm::app(
        CanonicalTerm::Intrinsic(CoreIntrinsicTag::FirstProjection),
        p,
    )
}

#[inline]
pub fn snd(p: Term) -> Term {
    CanonicalTerm::app(
        CanonicalTerm::Intrinsic(CoreIntrinsicTag::SecondProjection),
        p,
    )
}

#[inline]
pub fn eq_set(a: Term, b: Term) -> Term {
    CanonicalTerm::eq_term(CoreType::Set, a, b)
}

#[inline]
pub fn eq_prop(a: Term, b: Term) -> Term {
    CanonicalTerm::eq_term(CoreType::Prop, a, b)
}

#[inline]
pub fn shift(t: &Term) -> Term {
    shift_canonical(1, 0, t)
}

#[inline]
pub fn shift_by(n: usize, t: &Term) -> Term {
    if n == 0 {
        t.clone()
    } else {
        shift_canonical(n, 0, t)
    }
}

#[inline]
pub fn subset_term(a: Term, b: Term) -> Term {
    CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::imp(
            member(CanonicalTerm::Bound(0), shift(&a)),
            member(CanonicalTerm::Bound(0), shift(&b)),
        ),
    )
}

#[inline]
pub fn equiv_conj(a: Term, b: Term) -> Term {
    CanonicalTerm::and(
        CanonicalTerm::imp(a.clone(), b.clone()),
        CanonicalTerm::imp(b, a),
    )
}

pub fn conjunctions(items: Vec<Term>) -> Term {
    let mut it = items.into_iter();
    match it.next() {
        None => CanonicalTerm::Truth,
        Some(first) => it.fold(first, CanonicalTerm::and),
    }
}

pub fn disjunctions(items: Vec<Term>) -> Term {
    let mut it = items.into_iter();
    match it.next() {
        None => CanonicalTerm::Falsum,
        Some(first) => it.fold(first, CanonicalTerm::or),
    }
}

pub fn implications(premises: Vec<Term>, conclusion: Term) -> Term {
    if premises.is_empty() {
        conclusion
    } else {
        CanonicalTerm::imp(conjunctions(premises), conclusion)
    }
}

pub fn foralls(count: usize, mut body: Term) -> Term {
    for _ in 0..count {
        body = CanonicalTerm::forall(CoreType::Set, body);
    }
    body
}

pub fn foralls_typed(tys: &[CoreType], mut body: Term) -> Term {
    for ty in tys.iter().rev() {
        body = CanonicalTerm::forall(ty.clone(), body);
    }
    body
}

pub fn variables(count: usize) -> Vec<Term> {
    (0..count).rev().map(CanonicalTerm::Bound).collect()
}

pub fn context_width(ctx: &Ctx) -> usize {
    ctx.types().len()
}

pub fn weaken_from(root: &Ctx, current: &Ctx, term: &Term) -> Term {
    let diff = context_width(current)
        .checked_sub(context_width(root))
        .expect("weaken_from requires current context to extend root context");
    shift_by(diff, term)
}

pub fn parameters_at(param_count: usize, ctx: &Ctx) -> Vec<Term> {
    let w = context_width(ctx);
    let start = w
        .checked_sub(param_count)
        .expect("parameters_at requires context width >= param_count");
    (start..w).rev().map(CanonicalTerm::Bound).collect()
}

pub fn check(ctx: &Ctx, term: &Term) -> Build<ScopedCheckedCore<GlobalId>> {
    ctx.scoped_term(term)
        .map_err(|e| format!("kernel_helpers::check failed: {e:?}"))
}

pub fn check_under(
    ctx: &Ctx,
    binder_ty: CoreType,
    body: &Term,
) -> Build<ScopedCheckedCore<GlobalId>> {
    let ext = ctx.types().push(binder_ty);
    check_scoped_canonical_core(ctx.global_typing(), &ext, body)
        .map_err(|e| format!("kernel_helpers::check_under failed: {e:?}"))
}

pub fn hyp(ctx: &Ctx, prop: &Term) -> Build {
    for (idx, h) in ctx.hypotheses().iter().enumerate() {
        if h.term() == prop {
            return hypothesis_proof(ctx, HypothesisIx(idx))
                .map_err(|e| format!("hypothesis_proof failed: {e:?}"));
        }
    }
    Err(format!(
        "kernel_helpers::hyp: proposition not found in {} hypotheses",
        ctx.hypotheses().len()
    ))
}

pub fn indexed_hyp(ctx: &Ctx, idx: usize) -> Build {
    hypothesis_proof(ctx, HypothesisIx(idx))
        .map_err(|e| format!("indexed_hyp({idx}) failed: {e:?}"))
}

pub fn introduce_foralls<F>(ctx: &Ctx, tys: &[CoreType], f: F) -> Build
where
    F: FnOnce(&Ctx) -> Build,
{
    match tys.split_first() {
        None => f(ctx),
        Some((first, rest)) => {
            let inner_ctx = ctx.extend_binder(first.clone());
            let body = introduce_foralls(&inner_ctx, rest, f)?;
            forall_introduction_proof(ctx, first.clone(), body)
                .map_err(|e| format!("forall_introduction_proof failed: {e:?}"))
        }
    }
}

pub fn introduce_set_foralls<F>(ctx: &Ctx, count: usize, f: F) -> Build
where
    F: FnOnce(&Ctx) -> Build,
{
    let tys = vec![CoreType::Set; count];
    introduce_foralls(ctx, &tys, f)
}

pub fn assume<F>(ctx: &Ctx, prop: &Term, f: F) -> Build
where
    F: FnOnce(&Ctx) -> Build,
{
    let checked = check(ctx, prop)?;
    let ext = ctx.extend_hypothesis(checked.clone());
    let body = f(&ext)?;
    implication_introduction_proof(checked, body)
        .map_err(|e| format!("implication_introduction_proof failed: {e:?}"))
}

pub fn assume_premises<F>(ctx: &Ctx, premises: &[Term], f: F) -> Build
where
    F: FnOnce(&Ctx) -> Build,
{
    if premises.is_empty() {
        f(ctx)
    } else {
        let conj = conjunctions(premises.to_vec());
        assume(ctx, &conj, f)
    }
}

pub fn with_proof<F>(ctx: &Ctx, proof: Proof, f: F) -> Build
where
    F: FnOnce(&Ctx) -> Build,
{
    let stmt = proof.statement().clone();
    let ext = ctx.extend_hypothesis(stmt.clone());
    let body = f(&ext)?;
    let imp = implication_introduction_proof(stmt, body)
        .map_err(|e| format!("with_proof imp_intro failed: {e:?}"))?;
    implication_elimination_proof(imp, proof)
        .map_err(|e| format!("with_proof imp_elim failed: {e:?}"))
}

pub fn specialize(ctx: &Ctx, mut proof: Proof, args: &[Term]) -> Build {
    for arg in args {
        let checked = check(ctx, arg)?;
        proof = forall_elimination_proof(proof, checked)
            .map_err(|e| format!("forall_elimination_proof failed: {e:?}"))?;
    }
    Ok(proof)
}

pub fn axiom(ctx: &Ctx, tag: FoundationAxiomTag, args: &[Term]) -> Build {
    let base = foundation_proof(ctx, tag);
    specialize(ctx, base, args)
}

pub fn use_import(ctx: &Ctx, imp: ProofImport<'_>, args: &[Term]) -> Build {
    let base = imported_proof(ctx, imp.0, imp.1);
    specialize(ctx, base, args)
}

pub fn use_family(root: &Ctx, ctx: &Ctx, imp: ProofImport<'_>, args: &[Term]) -> Build {
    let mut full = parameters_at(context_width(root), ctx);
    full.extend_from_slice(args);
    use_import(ctx, imp, &full)
}

pub fn reflexive(ctx: &Ctx, term: &Term) -> Build {
    let checked = check(ctx, term)?;
    equality_reflexivity_proof(checked)
        .map_err(|e| format!("equality_reflexivity_proof failed: {e:?}"))
}

pub fn convert(ctx: &Ctx, target: &Term, proof: Proof) -> Build {
    if proof.statement().term() == target {
        return Ok(proof);
    }
    let checked = check(ctx, target)?;
    conversion_proof(ctx, proof, checked).map_err(|e| format!("conversion_proof failed: {e:?}"))
}

pub fn mp(imp_proof: Proof, prem_proof: Proof) -> Build {
    implication_elimination_proof(imp_proof, prem_proof)
        .map_err(|e| format!("implication_elimination_proof failed: {e:?}"))
}

pub fn apply_premises(mut proof: Proof, premises: Vec<Proof>) -> Build {
    for p in premises {
        proof = mp(proof, p)?;
    }
    Ok(proof)
}

pub fn build_left_conj(ctx: &Ctx, proofs: Vec<Proof>) -> Build {
    let mut it = proofs.into_iter();
    let Some(first) = it.next() else {
        return truth_introduction_proof(ctx)
            .map_err(|e| format!("truth_introduction_proof failed: {e:?}"));
    };
    let mut acc = first;
    for p in it {
        acc = conjunction_introduction_proof(acc, p)
            .map_err(|e| format!("conjunction_introduction_proof failed: {e:?}"))?;
    }
    Ok(acc)
}

pub fn apply_conditions(ctx: &Ctx, proof: Proof, premises: Vec<Proof>) -> Build {
    if premises.is_empty() {
        Ok(proof)
    } else {
        let conj = build_left_conj(ctx, premises)?;
        mp(proof, conj)
    }
}

pub fn eq_mp(eq_proof: Proof, prem_proof: Proof) -> Build {
    equality_modus_ponens_proof(eq_proof, prem_proof)
        .map_err(|e| format!("equality_modus_ponens_proof failed: {e:?}"))
}

pub fn eq_cong_app(f_eq: Proof, a_eq: Proof) -> Build {
    equality_congruence_application_proof(f_eq, a_eq)
        .map_err(|e| format!("equality_congruence_application_proof failed: {e:?}"))
}

/// Transport `proof : P a` along `eq_proof : a = b` to obtain `P b`.
pub fn eq_transport(ctx: &Ctx, eq_proof: Proof, pred: &Term, proof: Proof) -> Build {
    let pred_refl = reflexive(ctx, pred)?;
    let app_eq = eq_cong_app(pred_refl, eq_proof)?;
    let (lhs_prop, _) = match app_eq.statement().term() {
        CanonicalTerm::Eq(CoreType::Prop, l, r) => ((**l).clone(), (**r).clone()),
        _ => return Err("eq_transport: congruence did not produce Prop equality".into()),
    };
    let aligned = convert(ctx, &lhs_prop, proof)?;
    eq_mp(app_eq, aligned)
}

/// Prove `b = a` from `a = b`.
pub fn eq_sym(ctx: &Ctx, eq_proof: Proof) -> Build {
    let (ty, lhs, _rhs) = match eq_proof.statement().term() {
        CanonicalTerm::Eq(ty, l, r) => (ty.clone(), (**l).clone(), (**r).clone()),
        _ => return Err("eq_sym: expected equality proof".into()),
    };
    let pred = CanonicalTerm::lam(
        ty.clone(),
        CanonicalTerm::eq_term(ty, CanonicalTerm::Bound(0), shift(&lhs)),
    );
    let base = reflexive(ctx, &lhs)?;
    let transported = eq_transport(ctx, eq_proof, &pred, base)?;
    match transported.statement().term() {
        CanonicalTerm::App(lam, arg) => {
            if let CanonicalTerm::Lam(_, body) = lam.as_ref() {
                let target = instantiate_canonical(arg, body);
                return convert(ctx, &target, transported);
            }
            Ok(transported)
        }
        _ => Ok(transported),
    }
}

/// Prove `a = c` from `a = b` and `b = c`.
pub fn eq_trans(ctx: &Ctx, eq_ab: Proof, eq_bc: Proof) -> Build {
    let (ty, a, _) = match eq_ab.statement().term() {
        CanonicalTerm::Eq(ty, l, r) => (ty.clone(), (**l).clone(), (**r).clone()),
        _ => return Err("eq_trans: expected equality proof for lhs".into()),
    };
    let pred = CanonicalTerm::lam(
        ty.clone(),
        CanonicalTerm::eq_term(ty, shift(&a), CanonicalTerm::Bound(0)),
    );
    let transported = eq_transport(ctx, eq_bc, &pred, eq_ab)?;
    match transported.statement().term() {
        CanonicalTerm::App(lam, arg) => {
            if let CanonicalTerm::Lam(_, body) = lam.as_ref() {
                let target = instantiate_canonical(arg, body);
                return convert(ctx, &target, transported);
            }
            Ok(transported)
        }
        _ => Ok(transported),
    }
}

/// Rewrite using `eq_proof : a = b` and predicate `pred = λx. body(x)` on `proof : body(a)`,
/// returning `body(b)` beta-reduced once.
pub fn rewrite(ctx: &Ctx, eq_proof: Proof, pred: &Term, proof: Proof) -> Build {
    let transported = eq_transport(ctx, eq_proof, pred, proof)?;
    if let CanonicalTerm::App(lam, arg) = transported.statement().term() {
        if let CanonicalTerm::Lam(_, body) = lam.as_ref() {
            let target = instantiate_canonical(arg, body);
            return convert(ctx, &target, transported);
        }
    }
    Ok(transported)
}

/// Prove `elem ∈ B` from `A = B` and `elem ∈ A`.
pub fn rewrite_set(ctx: &Ctx, elem: &Term, eq_set_proof: Proof, mem_proof: Proof) -> Build {
    let pred = CanonicalTerm::lam(CoreType::Set, member(shift(elem), CanonicalTerm::Bound(0)));
    rewrite(ctx, eq_set_proof, &pred, mem_proof)
}

/// Prove `b ∈ S` from `a = b` and `a ∈ S`.
pub fn rewrite_elem(ctx: &Ctx, set: &Term, eq_elem_proof: Proof, mem_proof: Proof) -> Build {
    let pred = CanonicalTerm::lam(CoreType::Set, member(CanonicalTerm::Bound(0), shift(set)));
    rewrite(ctx, eq_elem_proof, &pred, mem_proof)
}

/// Apply a Prop-equality foundation axiom (forward if `!reverse`, backward if `reverse`).
pub fn characteristic(
    ctx: &Ctx,
    tag: FoundationAxiomTag,
    args: &[Term],
    reverse: bool,
    proof: Proof,
) -> Build {
    let eq = axiom(ctx, tag, args)?;
    let directed = if reverse { eq_sym(ctx, eq)? } else { eq };
    let lhs = match directed.statement().term() {
        CanonicalTerm::Eq(CoreType::Prop, l, _) => (**l).clone(),
        _ => return Err(format!("characteristic({tag:?}): expected Prop equality")),
    };
    let aligned = convert(ctx, &lhs, proof)?;
    eq_mp(directed, aligned)
}

/// Prove `p = q` (as `Prop`) from `p → q` and `q → p` using `PropositionalExtensionality`.
pub fn prop_ext(ctx: &Ctx, p: &Term, q: &Term, fwd: Proof, bwd: Proof) -> Build {
    let ext = axiom(
        ctx,
        FoundationAxiomTag::PropositionalExtensionality,
        &[p.clone(), q.clone()],
    )?;
    let step = mp(ext, fwd)?;
    mp(step, bwd)
}

/// Prove `a = b` (as `Set`) from `∀x. x ∈ a → x ∈ b` and `∀x. x ∈ b → x ∈ a`.
pub fn set_ext(ctx: &Ctx, a: &Term, b: &Term, fwd: Proof, bwd: Proof) -> Build {
    let ext = axiom(
        ctx,
        FoundationAxiomTag::SetExtensionality,
        &[a.clone(), b.clone()],
    )?;
    let step = mp(ext, fwd)?;
    mp(step, bwd)
}

pub fn exists_i(ctx: &Ctx, exists_target: &Term, witness: &Term, body_proof: Proof) -> Build {
    let CanonicalTerm::Exists(ty, body) = exists_target else {
        return Err("exists_i: target is not Exists".into());
    };
    let body_checked = check_under(ctx, ty.clone(), body)?;
    let wit_checked = check(ctx, witness)?;
    let expected_inst = instantiate_canonical(witness, body);
    let aligned = convert(ctx, &expected_inst, body_proof)?;
    existential_introduction_proof(ctx, wit_checked, body_checked, aligned)
        .map_err(|e| format!("existential_introduction_proof failed: {e:?}"))
}

pub fn exists_many(ctx: &Ctx, target: &Term, witnesses: &[Term], proof: Proof) -> Build {
    match witnesses.split_first() {
        None => convert(ctx, target, proof),
        Some((w, rest)) => {
            let CanonicalTerm::Exists(_, body) = target else {
                return Err("exists_many: target lost existential binder".into());
            };
            let inner_target = instantiate_canonical(w, body);
            let inner = exists_many(ctx, &inner_target, rest, proof)?;
            exists_i(ctx, target, w, inner)
        }
    }
}

pub fn exists_e<F>(ctx: &Ctx, ex_proof: Proof, target: &Term, branch: F) -> Build
where
    F: FnOnce(&Ctx) -> Build,
{
    let (ty, body) = match ex_proof.statement().term() {
        CanonicalTerm::Exists(ty, body) => (ty.clone(), (**body).clone()),
        _ => return Err("exists_e: expected existential proof".into()),
    };
    let res_checked = check(ctx, target)?;
    let inner_ctx = ctx.extend_binder(ty);
    let body_checked = check(&inner_ctx, &body)?;
    let branch_ctx = inner_ctx.extend_hypothesis(body_checked.clone());
    let branch_proof = branch(&branch_ctx)?;
    let shifted_target = shift(target);
    let branch_aligned = convert(&branch_ctx, &shifted_target, branch_proof)?;
    let body_imp = implication_introduction_proof(body_checked, branch_aligned)
        .map_err(|e| format!("exists_e imp_intro failed: {e:?}"))?;
    existential_elimination_proof(ctx, ex_proof, res_checked, body_imp)
        .map_err(|e| format!("existential_elimination_proof failed: {e:?}"))
}

pub fn eliminate_witnesses<F>(
    ctx: &Ctx,
    count: usize,
    proof: Proof,
    target: &Term,
    build: F,
) -> Build
where
    F: FnOnce(&Ctx) -> Build,
{
    if count == 0 {
        with_proof(ctx, proof, build)
    } else {
        exists_e(ctx, proof, target, |ext| {
            let inner = indexed_hyp(ext, 0)?;
            let shifted_target = shift(target);
            eliminate_witnesses(ext, count - 1, inner, &shifted_target, build)
        })
    }
}

pub fn disj_left(ctx: &Ctx, left: Proof, right: &Term) -> Build {
    let r = check(ctx, right)?;
    disjunction_left_proof(ctx, left, r)
        .map_err(|e| format!("disjunction_left_proof failed: {e:?}"))
}

pub fn disj_right(ctx: &Ctx, left: &Term, right: Proof) -> Build {
    let l = check(ctx, left)?;
    disjunction_right_proof(ctx, l, right)
        .map_err(|e| format!("disjunction_right_proof failed: {e:?}"))
}

pub fn cases<FL, FR>(
    ctx: &Ctx,
    disj_proof: Proof,
    target: &Term,
    left_branch: FL,
    right_branch: FR,
) -> Build
where
    FL: FnOnce(&Ctx) -> Build,
    FR: FnOnce(&Ctx) -> Build,
{
    let (l_term, r_term) = match disj_proof.statement().term() {
        CanonicalTerm::Or(l, r) => ((**l).clone(), (**r).clone()),
        _ => return Err("cases: expected disjunction proof".into()),
    };
    let l_imp = assume(ctx, &l_term, |c| {
        let p = left_branch(c)?;
        convert(c, target, p)
    })?;
    let r_imp = assume(ctx, &r_term, |c| {
        let p = right_branch(c)?;
        convert(c, target, p)
    })?;
    disjunction_elimination_proof(ctx, disj_proof, l_imp, r_imp)
        .map_err(|e| format!("disjunction_elimination_proof failed: {e:?}"))
}

/// Inject `proof` of `alternatives[idx]` into left-associated disjunction `alternatives[0] ∨ ... ∨ alternatives[n-1]`.
pub fn intro_left_disjunct(ctx: &Ctx, idx: usize, alternatives: &[Term], proof: Proof) -> Build {
    if idx >= alternatives.len() {
        return Err(format!(
            "intro_left_disjunct: index {idx} out of range {}",
            alternatives.len()
        ));
    }
    if alternatives.len() == 1 {
        return convert(ctx, &alternatives[0], proof);
    }
    let last_idx = alternatives.len() - 1;
    if idx == last_idx {
        let prefix = disjunctions(alternatives[..last_idx].to_vec());
        disj_right(ctx, &prefix, proof)
    } else {
        let inner = intro_left_disjunct(ctx, idx, &alternatives[..last_idx], proof)?;
        disj_left(ctx, inner, &alternatives[last_idx])
    }
}

/// Eliminate a left-associated disjunction `alternatives[0] ∨ ... ∨ alternatives[n-1]`
/// (or `Falsum` when `alternatives.is_empty()`).
pub fn elim_left_disjunction<F>(
    ctx: &Ctx,
    alternatives: &[Term],
    disj_proof: Proof,
    target: &Term,
    branch: &F,
) -> Build
where
    F: Fn(&Ctx, usize, Proof) -> Build,
{
    match alternatives.len() {
        0 => {
            let tgt = check(ctx, target)?;
            falsum_elimination_proof(disj_proof, tgt)
                .map_err(|e| format!("elim_left_disjunction empty failed: {e:?}"))
        }
        1 => branch(ctx, 0, disj_proof),
        n => {
            let last_idx = n - 1;
            let prefix = &alternatives[..last_idx];
            cases(
                ctx,
                disj_proof,
                target,
                |l_ctx| {
                    let l_proof = indexed_hyp(l_ctx, 0)?;
                    elim_left_disjunction(l_ctx, prefix, l_proof, target, branch)
                },
                |r_ctx| {
                    let r_proof = indexed_hyp(r_ctx, 0)?;
                    branch(r_ctx, last_idx, r_proof)
                },
            )
        }
    }
}

/// Classical case split on `prop ∨ ¬prop` proved via `DoubleNegationElim`.
pub fn by_cases<FY, FN>(ctx: &Ctx, prop: &Term, target: &Term, yes: FY, no: FN) -> Build
where
    FY: FnOnce(&Ctx) -> Build,
    FN: FnOnce(&Ctx) -> Build,
{
    let disj = CanonicalTerm::or(prop.clone(), CanonicalTerm::not(prop.clone()));
    let neg_disj = CanonicalTerm::not(disj.clone());
    let neg_disj_checked = check(ctx, &neg_disj)?;
    let outer = ctx.extend_hypothesis(neg_disj_checked.clone());
    let prop_checked = check(&outer, prop)?;
    let inner = outer.extend_hypothesis(prop_checked.clone());
    let p_in_inner = indexed_hyp(&inner, 0)?;
    let disj_from_p = disj_left(&inner, p_in_inner, &CanonicalTerm::not(prop.clone()))?;
    let neg_disj_in_inner = indexed_hyp(&inner, 1)?;
    let bot1 = negation_elimination_proof(&inner, disj_from_p, neg_disj_in_inner)
        .map_err(|e| format!("by_cases bot1 failed: {e:?}"))?;
    let not_p = negation_introduction_proof(&outer, prop_checked, bot1)
        .map_err(|e| format!("by_cases not_p failed: {e:?}"))?;
    let disj_from_not_p = disj_right(&outer, prop, not_p)?;
    let neg_disj_in_outer = indexed_hyp(&outer, 0)?;
    let bot2 = negation_elimination_proof(&outer, disj_from_not_p, neg_disj_in_outer)
        .map_err(|e| format!("by_cases bot2 failed: {e:?}"))?;
    let double_neg = negation_introduction_proof(ctx, neg_disj_checked, bot2)
        .map_err(|e| format!("by_cases double_neg failed: {e:?}"))?;
    let disj_checked = check(ctx, &disj)?;
    let excluded = double_negation_elimination_proof(ctx, disj_checked, double_neg)
        .map_err(|e| format!("by_cases dne failed: {e:?}"))?;
    cases(ctx, excluded, target, yes, no)
}

pub fn falsum_elim(ctx: &Ctx, falsum_proof: Proof, target: &Term) -> Build {
    let tgt = check(ctx, target)?;
    falsum_elimination_proof(falsum_proof, tgt)
        .map_err(|e| format!("falsum_elimination_proof failed: {e:?}"))
}

pub fn neg_intro<F>(ctx: &Ctx, prop: &Term, f: F) -> Build
where
    F: FnOnce(&Ctx) -> Build,
{
    let checked = check(ctx, prop)?;
    let ext = ctx.extend_hypothesis(checked.clone());
    let bot = f(&ext)?;
    negation_introduction_proof(ctx, checked, bot)
        .map_err(|e| format!("negation_introduction_proof failed: {e:?}"))
}

pub fn neg_elim(ctx: &Ctx, pos: Proof, neg: Proof) -> Build {
    negation_elimination_proof(ctx, pos, neg)
        .map_err(|e| format!("negation_elimination_proof failed: {e:?}"))
}

/// Project a target formula from any conjunction in `ctx.hypotheses()`, or assemble
/// a `Truth` / `And` target recursively from available hypotheses.
pub fn known(ctx: &Ctx, target: &Term) -> Build {
    let mut hyps = Vec::with_capacity(ctx.hypotheses().len());
    for i in 0..ctx.hypotheses().len() {
        hyps.push(indexed_hyp(ctx, i)?);
    }
    derive_from_premises(ctx, &hyps, target)
}

pub fn derive_from_premises(ctx: &Ctx, premises: &[Proof], target: &Term) -> Build {
    if let Some(found) = find_conjunct_in_premises(premises, target)? {
        return Ok(found);
    }
    match target {
        CanonicalTerm::Truth => truth_introduction_proof(ctx)
            .map_err(|e| format!("derive_from_premises Truth failed: {e:?}")),
        CanonicalTerm::And(l, r) => {
            let lp = derive_from_premises(ctx, premises, l)?;
            let rp = derive_from_premises(ctx, premises, r)?;
            conjunction_introduction_proof(lp, rp)
                .map_err(|e| format!("derive_from_premises And failed: {e:?}"))
        }
        _ => Err(format!(
            "kernel_helpers::known: could not derive target from {} premises",
            premises.len()
        )),
    }
}

fn find_conjunct_in_premises(premises: &[Proof], target: &Term) -> Build<Option<Proof>> {
    for p in premises {
        if let Some(found) = project_conjunct(p, target)? {
            return Ok(Some(found));
        }
    }
    Ok(None)
}

fn project_conjunct(proof: &Proof, target: &Term) -> Build<Option<Proof>> {
    if proof.statement().term() == target {
        return Ok(Some(proof.clone()));
    }
    if matches!(proof.statement().term(), CanonicalTerm::And(_, _)) {
        let left = conjunction_left_proof(proof.clone())
            .map_err(|e| format!("conjunction_left_proof failed: {e:?}"))?;
        if let Some(found) = project_conjunct(&left, target)? {
            return Ok(Some(found));
        }
        let right = conjunction_right_proof(proof.clone())
            .map_err(|e| format!("conjunction_right_proof failed: {e:?}"))?;
        if let Some(found) = project_conjunct(&right, target)? {
            return Ok(Some(found));
        }
    }
    Ok(None)
}

/// Prove `a ∈ {a, b}`.
pub fn pair_left(ctx: &Ctx, a: &Term, b: &Term) -> Build {
    let refl = reflexive(ctx, a)?;
    let disj = disj_left(ctx, refl, &eq_set(a.clone(), b.clone()))?;
    characteristic(
        ctx,
        FoundationAxiomTag::PairSetCharacteristic,
        &[a.clone(), b.clone(), a.clone()],
        true,
        disj,
    )
}

/// Prove `b ∈ {a, b}`.
pub fn pair_right(ctx: &Ctx, a: &Term, b: &Term) -> Build {
    let refl = reflexive(ctx, b)?;
    let disj = disj_right(ctx, &eq_set(b.clone(), a.clone()), refl)?;
    characteristic(
        ctx,
        FoundationAxiomTag::PairSetCharacteristic,
        &[a.clone(), b.clone(), b.clone()],
        true,
        disj,
    )
}

/// Prove `elem = a` from `elem ∈ {a, a}`.
pub fn singleton_member(ctx: &Ctx, elem: &Term, a: &Term, proof: Proof) -> Build {
    let alts = characteristic(
        ctx,
        FoundationAxiomTag::PairSetCharacteristic,
        &[a.clone(), a.clone(), elem.clone()],
        false,
        proof,
    )?;
    let goal = eq_set(elem.clone(), a.clone());
    cases(ctx, alts, &goal, |b| hyp(b, &goal), |b| hyp(b, &goal))
}

/// Prove `elem ∈ FamilyUnion(family)` from `witness ∈ family` and `elem ∈ witness`.
pub fn union_i(
    ctx: &Ctx,
    family: &Term,
    elem: &Term,
    witness: &Term,
    in_family: Proof,
    in_witness: Proof,
) -> Build {
    let both = conjunction_introduction_proof(in_family, in_witness)
        .map_err(|e| format!("union_i conj failed: {e:?}"))?;
    let ex_target = CanonicalTerm::exists(
        CoreType::Set,
        CanonicalTerm::and(
            member(CanonicalTerm::Bound(0), shift(family)),
            member(shift(elem), CanonicalTerm::Bound(0)),
        ),
    );
    let ex = exists_i(ctx, &ex_target, witness, both)?;
    characteristic(
        ctx,
        FoundationAxiomTag::FamilyUnionCharacteristic,
        &[family.clone(), elem.clone()],
        true,
        ex,
    )
}

/// Prove `∀x. x ∈ Empty → x ∈ set`.
pub fn empty_subset(ctx: &Ctx, set: &Term) -> Build {
    introduce_set_foralls(ctx, 1, |c| {
        let x = CanonicalTerm::Bound(0);
        let s = shift(set);
        assume(c, &member(x.clone(), empty()), |ext| {
            let mem = indexed_hyp(ext, 0)?;
            let bot = characteristic(
                ext,
                FoundationAxiomTag::EmptyCharacteristic,
                std::slice::from_ref(&x),
                false,
                mem,
            )?;
            falsum_elim(ext, bot, &member(x.clone(), s.clone()))
        })
    })
}

/// Prove `¬(Empty = {Empty})`.
pub fn prove_bit_inequality(ctx: &Ctx) -> Build {
    let eq = eq_set(empty(), singleton(empty()));
    neg_intro(ctx, &eq, |ext| {
        let e = indexed_hyp(ext, 0)?;
        let rev = eq_sym(ext, e)?;
        let in_sing = pair_left(ext, &empty(), &empty())?;
        let in_empty = rewrite_set(ext, &empty(), rev, in_sing)?;
        characteristic(
            ext,
            FoundationAxiomTag::EmptyCharacteristic,
            &[empty()],
            false,
            in_empty,
        )
    })
}

/// Prove `z ∈ canonical_set_insert(a, s)` from `z = a` (or directly for `a ∈ canonical_set_insert(a, s)`).
pub fn insert_mem_head(ctx: &Ctx, a: &Term, s: &Term) -> Build {
    let sing = singleton(a.clone());
    let family = pair_set(sing.clone(), s.clone());
    let in_fam = pair_left(ctx, &sing, s)?;
    let in_sing = pair_left(ctx, a, a)?;
    union_i(ctx, &family, a, &sing, in_fam, in_sing)
}

/// Prove `z ∈ canonical_set_insert(a, s)` from `z ∈ s`.
pub fn insert_mem_tail(ctx: &Ctx, z: &Term, a: &Term, s: &Term, z_in_s: Proof) -> Build {
    let sing = singleton(a.clone());
    let family = pair_set(sing.clone(), s.clone());
    let in_fam = pair_right(ctx, &sing, s)?;
    union_i(ctx, &family, z, s, in_fam, z_in_s)
}

/// Prove `z = a ∨ z ∈ s` from `z ∈ canonical_set_insert(a, s)`.
pub fn insert_mem_elim(ctx: &Ctx, z: &Term, a: &Term, s: &Term, mem: Proof) -> Build {
    let sing = singleton(a.clone());
    let family = pair_set(sing.clone(), s.clone());
    let ex = characteristic(
        ctx,
        FoundationAxiomTag::FamilyUnionCharacteristic,
        &[family, z.clone()],
        false,
        mem,
    )?;
    let goal = CanonicalTerm::or(eq_set(z.clone(), a.clone()), member(z.clone(), s.clone()));
    exists_e(ctx, ex, &goal, |ext| {
        let w = CanonicalTerm::Bound(0);
        let z1 = shift(z);
        let a1 = shift(a);
        let s1 = shift(s);
        let sing1 = singleton(a1.clone());
        let g1 = shift(&goal);
        let pair_and = indexed_hyp(ext, 0)?;
        let w_in_fam = conjunction_left_proof(pair_and.clone())
            .map_err(|e| format!("insert_mem_elim left: {e:?}"))?;
        let z_in_w = conjunction_right_proof(pair_and)
            .map_err(|e| format!("insert_mem_elim right: {e:?}"))?;
        let w_alts = characteristic(
            ext,
            FoundationAxiomTag::PairSetCharacteristic,
            &[sing1.clone(), s1.clone(), w.clone()],
            false,
            w_in_fam,
        )?;
        with_proof(ext, z_in_w, |ext2| {
            cases(
                ext2,
                w_alts.weaken_hypotheses(1),
                &g1,
                |b1| {
                    let w_eq_sing = indexed_hyp(b1, 0)?;
                    let z_in_w2 = indexed_hyp(b1, 1)?;
                    let z_in_sing = rewrite_set(b1, &z1, w_eq_sing, z_in_w2)?;
                    let z_eq_a = singleton_member(b1, &z1, &a1, z_in_sing)?;
                    disj_left(b1, z_eq_a, &member(z1.clone(), s1.clone()))
                },
                |b2| {
                    let w_eq_s = indexed_hyp(b2, 0)?;
                    let z_in_w2 = indexed_hyp(b2, 1)?;
                    let z_in_s = rewrite_set(b2, &z1, w_eq_s, z_in_w2)?;
                    disj_right(b2, &eq_set(z1.clone(), a1.clone()), z_in_s)
                },
            )
        })
    })
}

/// Derive `∀p_1..p_k : Set. P(p_1..p_k) → C` in `felix_kernel` from the
/// definition equation `def_import : ∀p_1..p_k : Set. P(p_1..p_k) = body`,
/// where `path` navigates left (`false`) / right (`true`) through nested
/// conjunctions in `body` to reach `C`.
pub fn prove_predicate_conjunct_view(
    root: &Ctx,
    def_import: ProofImport<'_>,
    id: GlobalId,
    arity: usize,
    path: &[bool],
) -> Build {
    let param_tys = vec![CoreType::Set; arity];
    introduce_foralls(root, &param_tys, |ctx| {
        let params: Vec<Term> = (0..arity).rev().map(CanonicalTerm::Bound).collect();
        let mut head = CanonicalTerm::Global(id);
        for p in &params {
            head = CanonicalTerm::app(head, p.clone());
        }
        assume(ctx, &head, |c| {
            let h_head = indexed_hyp(c, 0)?;
            let def_eq = use_import(c, def_import, &params)?;
            let mut cur = eq_mp(def_eq, h_head)?;
            for &go_right in path {
                cur = if go_right {
                    conjunction_right_proof(cur)
                        .map_err(|e| format!("predicate view and_right failed: {e:?}"))?
                } else {
                    conjunction_left_proof(cur)
                        .map_err(|e| format!("predicate view and_left failed: {e:?}"))?
                };
            }
            Ok(cur)
        })
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use felix_core::{checked_foundation, GlobalTyping};

    #[test]
    #[should_panic(expected = "weaken_from")]
    fn p3_weaken_from_panics_cleanly_on_underflow() {
        let foundation = checked_foundation().unwrap();
        let gt = GlobalTyping::from_lookup(|_: &GlobalId| None);
        let root = ProofContext::root(foundation, gt);
        let extended = root.extend_binder(CoreType::Set);
        let _ = weaken_from(&extended, &root, &CanonicalTerm::Truth);
    }

    #[test]
    #[should_panic(expected = "parameters_at")]
    fn p3_parameters_at_panics_cleanly_on_underflow() {
        let foundation = checked_foundation().unwrap();
        let gt = GlobalTyping::from_lookup(|_: &GlobalId| None);
        let root = ProofContext::root(foundation, gt);
        let _ = parameters_at(2, &root);
    }
}
