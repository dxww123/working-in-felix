//! Final prelude validation and builtin structure manifest
//! (`Felix.Checking.FinalPrelude`).

use std::collections::BTreeMap;

use felix_core::{
    CanonicalTerm, CheckedFoundation, CoreIntrinsicTag, CoreType, FoundationAxiomTag,
    FrozenCheckedCore, GlobalTyping, KernelRuleTag,
};
use felix_kernel::{
    forall_introduction_proof, hypothesis_proof, implication_introduction_proof,
    set_lfp_bound_proof, set_lfp_fixed_proof, set_lfp_induct_proof, set_lfp_least_proof,
    HypothesisIx, ProofContext,
};

use crate::authority::{DirectAuthorization, FactAuthority, KernelConstructionDescriptor};
use crate::identity::{GlobalId, GlobalObjectInfo, ObjectClosure, ScopedTable};
use crate::set_construction::NaturalNumeralBasis;

/// The 17 named public declaration roles exported by `prelude.tex` (covering all 18 Haskell
/// `PreludePublicRole`s once `omega_universe`'s defining equation is validated alongside it).
pub const PRELUDE_PUBLIC_ROLES: [&str; 17] = [
    "choice_member",
    "universe_replacement_closed",
    "universe_minimal",
    "universe_nested",
    "lfp_bound",
    "lfp_least",
    "lfp_fixed",
    "lfp_induct",
    "suc",
    "transitiveset",
    "inductive_set",
    "omega_universe",
    "omega",
    "natural_number",
    "infinity",
    "omega_inductive",
    "omega_minimal",
];

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FinalPreludeError {
    AlreadySealed,
    MissingSuccessorDefinition,
    InvalidSuccessorBasis,
    EscapeHatchInPrelude { marker: String },
    OpaqueSymbolInPrelude { name: String },
    MissingPublicRole { role: String },
    DuplicatePublicRole { role: String },
    RoleKindMismatch { role: String },
    RoleContentMismatch { role: String },
}

/// Validated `FinalPrelude` seal carrying the `NaturalNumeralBasis` capability.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SealedFinalPrelude {
    pub numeral_basis: NaturalNumeralBasis,
    pub validated_roles: Vec<String>,
}

fn member_term(
    elem: CanonicalTerm<GlobalId>,
    set: CanonicalTerm<GlobalId>,
) -> CanonicalTerm<GlobalId> {
    CanonicalTerm::app(
        CanonicalTerm::app(CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member), elem),
        set,
    )
}

fn expected_universe_nested() -> CanonicalTerm<GlobalId> {
    CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::imp(
                member_term(
                    CanonicalTerm::Bound(0),
                    CanonicalTerm::app(
                        CanonicalTerm::Intrinsic(CoreIntrinsicTag::UnivOf),
                        CanonicalTerm::Bound(1),
                    ),
                ),
                CanonicalTerm::forall(
                    CoreType::Set,
                    CanonicalTerm::imp(
                        member_term(
                            CanonicalTerm::Bound(0),
                            CanonicalTerm::app(
                                CanonicalTerm::Intrinsic(CoreIntrinsicTag::UnivOf),
                                CanonicalTerm::Bound(1),
                            ),
                        ),
                        member_term(
                            CanonicalTerm::Bound(0),
                            CanonicalTerm::app(
                                CanonicalTerm::Intrinsic(CoreIntrinsicTag::UnivOf),
                                CanonicalTerm::Bound(2),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )
}

fn expected_transitive_set_body() -> CanonicalTerm<GlobalId> {
    CanonicalTerm::lam(
        CoreType::Set,
        CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::imp(
                member_term(CanonicalTerm::Bound(0), CanonicalTerm::Bound(1)),
                CanonicalTerm::forall(
                    CoreType::Set,
                    CanonicalTerm::imp(
                        member_term(CanonicalTerm::Bound(0), CanonicalTerm::Bound(1)),
                        member_term(CanonicalTerm::Bound(0), CanonicalTerm::Bound(2)),
                    ),
                ),
            ),
        ),
    )
}

fn expected_inductive_body(suc_id: GlobalId) -> CanonicalTerm<GlobalId> {
    CanonicalTerm::lam(
        CoreType::Set,
        CanonicalTerm::and(
            member_term(
                CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty),
                CanonicalTerm::Bound(0),
            ),
            CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::imp(
                    member_term(CanonicalTerm::Bound(0), CanonicalTerm::Bound(1)),
                    member_term(
                        CanonicalTerm::app(CanonicalTerm::Global(suc_id), CanonicalTerm::Bound(0)),
                        CanonicalTerm::Bound(1),
                    ),
                ),
            ),
        ),
    )
}

fn expected_omega_body(u0_id: GlobalId, inductive_id: GlobalId) -> CanonicalTerm<GlobalId> {
    CanonicalTerm::app(
        CanonicalTerm::app(
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::Sep),
            CanonicalTerm::Global(u0_id),
        ),
        CanonicalTerm::lam(
            CoreType::Set,
            CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::imp(
                    CanonicalTerm::app(
                        CanonicalTerm::Global(inductive_id),
                        CanonicalTerm::Bound(0),
                    ),
                    member_term(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                ),
            ),
        ),
    )
}

fn expected_omega_extensionality(
    omega_id: GlobalId,
    u0_id: GlobalId,
    inductive_id: GlobalId,
) -> CanonicalTerm<GlobalId> {
    CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::eq_term(
            CoreType::Prop,
            member_term(CanonicalTerm::Bound(0), CanonicalTerm::Global(omega_id)),
            CanonicalTerm::and(
                member_term(CanonicalTerm::Bound(0), CanonicalTerm::Global(u0_id)),
                CanonicalTerm::forall(
                    CoreType::Set,
                    CanonicalTerm::imp(
                        CanonicalTerm::app(
                            CanonicalTerm::Global(inductive_id),
                            CanonicalTerm::Bound(0),
                        ),
                        member_term(CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                    ),
                ),
            ),
        ),
    )
}

fn expected_natural_number_body(omega_id: GlobalId) -> CanonicalTerm<GlobalId> {
    CanonicalTerm::lam(
        CoreType::Set,
        member_term(CanonicalTerm::Bound(0), CanonicalTerm::Global(omega_id)),
    )
}

fn expected_minimality(inductive_id: GlobalId, omega_id: GlobalId) -> CanonicalTerm<GlobalId> {
    CanonicalTerm::forall(
        CoreType::Set,
        CanonicalTerm::imp(
            CanonicalTerm::app(CanonicalTerm::Global(inductive_id), CanonicalTerm::Bound(0)),
            CanonicalTerm::forall(
                CoreType::Set,
                CanonicalTerm::imp(
                    member_term(CanonicalTerm::Bound(0), CanonicalTerm::Global(omega_id)),
                    member_term(CanonicalTerm::Bound(0), CanonicalTerm::Bound(1)),
                ),
            ),
        ),
    )
}

/// Construct the canonical closed `SetLfp` rule proposition matching Haskell
/// `expectedSetLfpRuleTarget` (`FinalPrelude.hs:765`).
pub fn expected_set_lfp_rule_target(
    foundation: &CheckedFoundation,
    tag: KernelRuleTag,
) -> Option<FrozenCheckedCore<GlobalId>> {
    let gt = GlobalTyping::from_lookup(|_: &GlobalId| None);
    let root_ctx = ProofContext::root(foundation.clone(), gt.clone());
    match tag {
        KernelRuleTag::SetLfpBound => {
            let c1 = root_ctx.extend_binder(CoreType::Set);
            let c2 = c1.extend_binder(CoreType::arrow(CoreType::Set, CoreType::Set));
            let d = c2.scoped_term(&CanonicalTerm::Bound(1)).ok()?;
            let f = c2.scoped_term(&CanonicalTerm::Bound(0)).ok()?;
            let p0 = set_lfp_bound_proof(&c2, d, f).ok()?;
            let p1 =
                forall_introduction_proof(&c1, CoreType::arrow(CoreType::Set, CoreType::Set), p0)
                    .ok()?;
            let p2 = forall_introduction_proof(&root_ctx, CoreType::Set, p1).ok()?;
            p2.statement().close()
        }
        KernelRuleTag::SetLfpLeast => {
            let c1 = root_ctx.extend_binder(CoreType::Set);
            let c2 = c1.extend_binder(CoreType::arrow(CoreType::Set, CoreType::Set));
            let c3 = c2.extend_binder(CoreType::Set);
            let d = c3.scoped_term(&CanonicalTerm::Bound(2)).ok()?;
            let f = c3.scoped_term(&CanonicalTerm::Bound(1)).ok()?;
            let c = c3.scoped_term(&CanonicalTerm::Bound(0)).ok()?;
            let fc = c3
                .scoped_term(&CanonicalTerm::app(f.term().clone(), c.term().clone()))
                .ok()?;
            let bounded = felix_kernel::subset_proposition(&gt, &c, &d).ok()?;
            let closed = felix_kernel::subset_proposition(&gt, &fc, &c).ok()?;
            let c4 = c3.extend_hypothesis(closed.clone());
            let c5 = c4.extend_hypothesis(bounded.clone());
            let hp_closed = hypothesis_proof(&c5, HypothesisIx(1)).ok()?;
            let hp_bounded = hypothesis_proof(&c5, HypothesisIx(0)).ok()?;
            let p0 = set_lfp_least_proof(&c5, d, f, c, hp_closed, hp_bounded).ok()?;
            let p1 = implication_introduction_proof(bounded, p0).ok()?;
            let p2 = implication_introduction_proof(closed, p1).ok()?;
            let p3 = forall_introduction_proof(&c2, CoreType::Set, p2).ok()?;
            let p4 =
                forall_introduction_proof(&c1, CoreType::arrow(CoreType::Set, CoreType::Set), p3)
                    .ok()?;
            let p5 = forall_introduction_proof(&root_ctx, CoreType::Set, p4).ok()?;
            p5.statement().close()
        }
        KernelRuleTag::SetLfpFixed => {
            let c1 = root_ctx.extend_binder(CoreType::Set);
            let c2 = c1.extend_binder(CoreType::arrow(CoreType::Set, CoreType::Set));
            let d = c2.scoped_term(&CanonicalTerm::Bound(1)).ok()?;
            let f = c2.scoped_term(&CanonicalTerm::Bound(0)).ok()?;
            let mono = felix_kernel::bounded_mono_proposition(&gt, &d, &f).ok()?;
            let c3 = c2.extend_hypothesis(mono.clone());
            let hp_mono = hypothesis_proof(&c3, HypothesisIx(0)).ok()?;
            let p0 = set_lfp_fixed_proof(&c3, d, f, hp_mono).ok()?;
            let p1 = implication_introduction_proof(mono, p0).ok()?;
            let p2 =
                forall_introduction_proof(&c1, CoreType::arrow(CoreType::Set, CoreType::Set), p1)
                    .ok()?;
            let p3 = forall_introduction_proof(&root_ctx, CoreType::Set, p2).ok()?;
            p3.statement().close()
        }
        KernelRuleTag::SetLfpInduct => {
            let c1 = root_ctx.extend_binder(CoreType::Set);
            let c2 = c1.extend_binder(CoreType::arrow(CoreType::Set, CoreType::Set));
            let c3 = c2.extend_binder(CoreType::arrow(CoreType::Set, CoreType::Prop));
            let c4 = c3.extend_binder(CoreType::Set);
            let d = c4.scoped_term(&CanonicalTerm::Bound(3)).ok()?;
            let f = c4.scoped_term(&CanonicalTerm::Bound(2)).ok()?;
            let p = c4.scoped_term(&CanonicalTerm::Bound(1)).ok()?;
            let a = c4.scoped_term(&CanonicalTerm::Bound(0)).ok()?;
            let mono = felix_kernel::bounded_mono_proposition(&gt, &d, &f).ok()?;
            let fp = felix_kernel::set_lfp_term(&gt, &d, &f).ok()?;
            let clos = felix_kernel::induction_closure_proposition(&gt, &d, &f, &p).ok()?;
            let mem = felix_kernel::member_proposition(&gt, &a, &fp).ok()?;
            let c5 = c4.extend_hypothesis(mono.clone());
            let c6 = c5.extend_hypothesis(mem.clone());
            let c7 = c6.extend_hypothesis(clos.clone());
            let hp_mono = hypothesis_proof(&c7, HypothesisIx(2)).ok()?;
            let hp_mem = hypothesis_proof(&c7, HypothesisIx(1)).ok()?;
            let hp_clos = hypothesis_proof(&c7, HypothesisIx(0)).ok()?;
            let p0 = set_lfp_induct_proof(&c7, d, f, p, a, hp_mono, hp_mem, hp_clos).ok()?;
            let p1 = implication_introduction_proof(clos, p0).ok()?;
            let p2 = implication_introduction_proof(mem, p1).ok()?;
            let p3 = implication_introduction_proof(mono, p2).ok()?;
            let p4 = forall_introduction_proof(&c3, CoreType::Set, p3).ok()?;
            let p5 =
                forall_introduction_proof(&c2, CoreType::arrow(CoreType::Set, CoreType::Prop), p4)
                    .ok()?;
            let p6 =
                forall_introduction_proof(&c1, CoreType::arrow(CoreType::Set, CoreType::Set), p5)
                    .ok()?;
            let p7 = forall_introduction_proof(&root_ctx, CoreType::Set, p6).ok()?;
            p7.statement().close()
        }
    }
}

struct PreludeAuditView<'a> {
    closure: &'a ObjectClosure,
    authorities: &'a ScopedTable<String, FactAuthority>,
    facts: &'a ScopedTable<String, FrozenCheckedCore<GlobalId>>,
    definition_facts: &'a BTreeMap<GlobalId, (String, FrozenCheckedCore<GlobalId>)>,
    abbreviation_facts: &'a BTreeMap<GlobalId, (String, FrozenCheckedCore<GlobalId>)>,
}

fn find_unique_definition_global<'a>(
    view: &PreludeAuditView<'a>,
    role: &str,
    expected_descriptor: KernelConstructionDescriptor,
) -> Result<&'a GlobalObjectInfo, FinalPreludeError> {
    if view
        .abbreviation_facts
        .iter()
        .any(|(&id, (name, _))| view.closure.is_global_visible(id) && name == role)
    {
        return Err(FinalPreludeError::RoleKindMismatch {
            role: role.to_string(),
        });
    }
    let matches: Vec<GlobalId> = view
        .definition_facts
        .iter()
        .filter_map(|(&id, (name, _))| {
            (view.closure.is_global_visible(id) && name == role).then_some(id)
        })
        .collect();
    let id = match matches.as_slice() {
        [] => {
            if view.authorities.contains_key(role) {
                return Err(FinalPreludeError::RoleKindMismatch {
                    role: role.to_string(),
                });
            }
            return Err(FinalPreludeError::MissingPublicRole {
                role: role.to_string(),
            });
        }
        [single] => *single,
        _ => {
            return Err(FinalPreludeError::DuplicatePublicRole {
                role: role.to_string(),
            });
        }
    };
    let auth = view
        .authorities
        .get(role)
        .ok_or_else(|| FinalPreludeError::RoleKindMismatch {
            role: role.to_string(),
        })?;
    if auth.authorization != DirectAuthorization::CheckedKernelConstruction(expected_descriptor) {
        return Err(FinalPreludeError::RoleKindMismatch {
            role: role.to_string(),
        });
    }
    view.closure
        .lookup_id(id)
        .ok_or_else(|| FinalPreludeError::MissingPublicRole {
            role: role.to_string(),
        })
}

fn find_unique_abbreviation_global<'a>(
    view: &PreludeAuditView<'a>,
    role: &str,
) -> Result<&'a GlobalObjectInfo, FinalPreludeError> {
    if view
        .definition_facts
        .iter()
        .any(|(&id, (name, _))| view.closure.is_global_visible(id) && name == role)
        || view.facts.contains_key(role)
    {
        return Err(FinalPreludeError::RoleKindMismatch {
            role: role.to_string(),
        });
    }
    let matches: Vec<GlobalId> = view
        .abbreviation_facts
        .iter()
        .filter_map(|(&id, (name, _))| {
            (view.closure.is_global_visible(id) && name == role).then_some(id)
        })
        .collect();
    let id = match matches.as_slice() {
        [] => {
            return Err(FinalPreludeError::MissingPublicRole {
                role: role.to_string(),
            });
        }
        [single] => *single,
        _ => {
            return Err(FinalPreludeError::DuplicatePublicRole {
                role: role.to_string(),
            });
        }
    };
    view.closure
        .lookup_id(id)
        .ok_or_else(|| FinalPreludeError::MissingPublicRole {
            role: role.to_string(),
        })
}

fn expect_definition_body(
    view: &PreludeAuditView<'_>,
    role: &str,
    expected_descriptor: KernelConstructionDescriptor,
    expected_type: &CoreType,
    expected_body: &CanonicalTerm<GlobalId>,
) -> Result<GlobalId, FinalPreludeError> {
    let info = find_unique_definition_global(view, role, expected_descriptor)?;
    if info.core_type != *expected_type {
        return Err(FinalPreludeError::RoleContentMismatch {
            role: role.to_string(),
        });
    }
    let Some(def) = &info.definition else {
        return Err(FinalPreludeError::RoleContentMismatch {
            role: role.to_string(),
        });
    };
    if def.term() != expected_body {
        return Err(FinalPreludeError::RoleContentMismatch {
            role: role.to_string(),
        });
    }
    let Some(pub_fact) = view.facts.get(role) else {
        return Err(FinalPreludeError::MissingPublicRole {
            role: role.to_string(),
        });
    };
    let Some((_, def_fact)) = view.definition_facts.get(&info.id) else {
        return Err(FinalPreludeError::MissingPublicRole {
            role: role.to_string(),
        });
    };
    if pub_fact != def_fact {
        return Err(FinalPreludeError::RoleContentMismatch {
            role: role.to_string(),
        });
    }
    if expected_descriptor == KernelConstructionDescriptor::CheckedDefinitionEquation {
        let expected_eq =
            CanonicalTerm::definition_equation_target(info.id, expected_type, expected_body);
        if pub_fact.term() != &expected_eq {
            return Err(FinalPreludeError::RoleContentMismatch {
                role: role.to_string(),
            });
        }
    }
    Ok(info.id)
}

fn expect_claim_fact<'a>(
    view: &PreludeAuditView<'a>,
    role: &str,
    allow_auth: impl Fn(&DirectAuthorization) -> bool,
) -> Result<&'a FrozenCheckedCore<GlobalId>, FinalPreludeError> {
    if view
        .definition_facts
        .iter()
        .any(|(&id, (name, _))| view.closure.is_global_visible(id) && name == role)
        || view
            .abbreviation_facts
            .iter()
            .any(|(&id, (name, _))| view.closure.is_global_visible(id) && name == role)
    {
        return Err(FinalPreludeError::RoleKindMismatch {
            role: role.to_string(),
        });
    }
    let fact = view
        .facts
        .get(role)
        .ok_or_else(|| FinalPreludeError::MissingPublicRole {
            role: role.to_string(),
        })?;
    let auth = view
        .authorities
        .get(role)
        .ok_or_else(|| FinalPreludeError::RoleKindMismatch {
            role: role.to_string(),
        })?;
    if !allow_auth(&auth.authorization) {
        return Err(FinalPreludeError::RoleKindMismatch {
            role: role.to_string(),
        });
    }
    Ok(fact)
}

fn expect_claim_target(
    view: &PreludeAuditView<'_>,
    role: &str,
    expected: &CanonicalTerm<GlobalId>,
    allow_auth: impl Fn(&DirectAuthorization) -> bool,
) -> Result<(), FinalPreludeError> {
    let actual = expect_claim_fact(view, role, allow_auth)?;
    if actual.term() != expected {
        return Err(FinalPreludeError::RoleContentMismatch {
            role: role.to_string(),
        });
    }
    Ok(())
}

/// Audit a verified `prelude.tex` closure, authority table, definitions,
/// abbreviations, and facts — matching Haskell `resolveAndValidatePublicRoles`
/// (`FinalPrelude.hs:550`).
///
/// Enforces:
/// 1. Every prelude authority is `Clean` and has no outstanding proof requests.
/// 2. All 17 named public roles (covering Haskell's 18 `PreludePublicRole`s) have the exact
///    expected declaration kind (definition, abbreviation, foundation leaf, guarded SetLfp rule,
///    or proved claim) and the exact expected canonical definition body or proposition term.
/// 3. Extracts the validated `NaturalNumeralBasis` capability for `"suc"`.
pub fn validate_final_prelude(
    foundation: &CheckedFoundation,
    closure: &ObjectClosure,
    authorities: &ScopedTable<String, FactAuthority>,
    facts: &ScopedTable<String, FrozenCheckedCore<GlobalId>>,
    definition_facts: &BTreeMap<GlobalId, (String, FrozenCheckedCore<GlobalId>)>,
    abbreviation_facts: &BTreeMap<GlobalId, (String, FrozenCheckedCore<GlobalId>)>,
) -> Result<SealedFinalPrelude, FinalPreludeError> {
    for (marker, auth) in authorities {
        if !auth.safety.is_clean() || auth.has_pending_requests() {
            return Err(FinalPreludeError::EscapeHatchInPrelude {
                marker: marker.clone(),
            });
        }
    }
    // Match Haskell `FinalPrelude.hs:1011-1025`: every visible symbol declared in
    // `prelude.tex` must carry a checked defining body (no opaque `Block::Signature` symbols).
    for info in closure.objects().values() {
        if closure.is_global_visible(info.id) && info.definition.is_none() {
            return Err(FinalPreludeError::OpaqueSymbolInPrelude {
                name: info.name.clone(),
            });
        }
    }

    let view = PreludeAuditView {
        closure,
        authorities,
        facts,
        definition_facts,
        abbreviation_facts,
    };

    // 1. Validate successor definition first so partial prelude fragments before
    //    `suc` still report `MissingSuccessorDefinition`.
    let suc_entry = match find_unique_definition_global(
        &view,
        "suc",
        KernelConstructionDescriptor::CheckedDefinitionEquation,
    ) {
        Ok(entry) => entry,
        Err(FinalPreludeError::MissingPublicRole { .. }) => {
            return Err(FinalPreludeError::MissingSuccessorDefinition);
        }
        Err(e) => return Err(e),
    };
    let suc_body = suc_entry
        .definition
        .as_ref()
        .ok_or(FinalPreludeError::InvalidSuccessorBasis)?;
    let numeral_basis = NaturalNumeralBasis::validate(suc_entry.id, suc_body)
        .ok_or(FinalPreludeError::InvalidSuccessorBasis)?;
    let expected_suc_eq = CanonicalTerm::definition_equation_target(
        suc_entry.id,
        &suc_entry.core_type,
        suc_body.term(),
    );
    let suc_pub_fact = facts
        .get("suc")
        .ok_or(FinalPreludeError::MissingSuccessorDefinition)?;
    let (_, suc_def_fact) = definition_facts
        .get(&suc_entry.id)
        .ok_or(FinalPreludeError::MissingSuccessorDefinition)?;
    if suc_pub_fact != suc_def_fact || suc_pub_fact.term() != &expected_suc_eq {
        return Err(FinalPreludeError::RoleContentMismatch {
            role: "suc".to_string(),
        });
    }

    // 2. Foundation axiom claims (`choice_member`, `universe_replacement_closed`,
    //    `universe_minimal`; matches Haskell `FinalPrelude.hs:111-130`, `R13-G6-B43`).
    let allow_foundation_or_proof = |auth: &DirectAuthorization| {
        matches!(
            auth,
            DirectAuthorization::CheckedKernelConstruction(
                KernelConstructionDescriptor::FoundationLeaf
            ) | DirectAuthorization::CheckedSourceProof { .. }
        )
    };
    for (role, tag) in [
        ("choice_member", FoundationAxiomTag::GlobalChoiceMember),
        (
            "universe_replacement_closed",
            FoundationAxiomTag::UnivOfReplacementClosed,
        ),
        ("universe_minimal", FoundationAxiomTag::UnivOfMinimal),
    ] {
        let expected = foundation.axiom_frozen(tag).eliminate_void::<GlobalId>();
        expect_claim_target(&view, role, expected.term(), allow_foundation_or_proof)?;
    }

    // 3. Derived `universe_nested` claim.
    let allow_source_proof =
        |auth: &DirectAuthorization| matches!(auth, DirectAuthorization::CheckedSourceProof { .. });
    expect_claim_target(
        &view,
        "universe_nested",
        &expected_universe_nested(),
        allow_source_proof,
    )?;

    // 4. Guarded `SetLfp` claims (`lfp_bound`, `lfp_least`, `lfp_fixed`, `lfp_induct`).
    let allow_lfp_or_proof = |auth: &DirectAuthorization| {
        matches!(
            auth,
            DirectAuthorization::CheckedKernelConstruction(
                KernelConstructionDescriptor::GuardedFoundationRules
            ) | DirectAuthorization::CheckedSourceProof { .. }
        )
    };
    for (role, tag) in [
        ("lfp_bound", KernelRuleTag::SetLfpBound),
        ("lfp_least", KernelRuleTag::SetLfpLeast),
        ("lfp_fixed", KernelRuleTag::SetLfpFixed),
        ("lfp_induct", KernelRuleTag::SetLfpInduct),
    ] {
        let expected = expected_set_lfp_rule_target(foundation, tag).ok_or_else(|| {
            FinalPreludeError::RoleContentMismatch {
                role: role.to_string(),
            }
        })?;
        expect_claim_target(&view, role, expected.term(), allow_lfp_or_proof)?;
    }

    // 5. Core natural-number definitions (`transitiveset`, `inductive_set`,
    //    `omega_universe`, `omega`) and transparent abbreviation (`natural_number`).
    let set_to_prop = CoreType::arrow(CoreType::Set, CoreType::Prop);
    let _transitive_id = expect_definition_body(
        &view,
        "transitiveset",
        KernelConstructionDescriptor::CheckedDefinitionEquation,
        &set_to_prop,
        &expected_transitive_set_body(),
    )?;
    let inductive_id = expect_definition_body(
        &view,
        "inductive_set",
        KernelConstructionDescriptor::CheckedDefinitionEquation,
        &set_to_prop,
        &expected_inductive_body(suc_entry.id),
    )?;
    let u0_id = expect_definition_body(
        &view,
        "omega_universe",
        KernelConstructionDescriptor::CheckedDefinitionEquation,
        &CoreType::Set,
        &CanonicalTerm::app(
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::UnivOf),
            CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty),
        ),
    )?;
    let omega_id = expect_definition_body(
        &view,
        "omega",
        KernelConstructionDescriptor::CheckedSetConstructionExtensionality,
        &CoreType::Set,
        &expected_omega_body(u0_id, inductive_id),
    )?;
    let omega_ext = facts
        .get("omega")
        .ok_or_else(|| FinalPreludeError::MissingPublicRole {
            role: "omega".to_string(),
        })?;
    if omega_ext.term() != &expected_omega_extensionality(omega_id, u0_id, inductive_id) {
        return Err(FinalPreludeError::RoleContentMismatch {
            role: "omega".to_string(),
        });
    }

    let nat_info = find_unique_abbreviation_global(&view, "natural_number")?;
    let expected_nat_body = expected_natural_number_body(omega_id);
    if nat_info.core_type != set_to_prop
        || nat_info.definition.as_ref().map(|d| d.term()) != Some(&expected_nat_body)
    {
        return Err(FinalPreludeError::RoleContentMismatch {
            role: "natural_number".to_string(),
        });
    }
    let expected_nat_eq =
        CanonicalTerm::definition_equation_target(nat_info.id, &set_to_prop, &expected_nat_body);
    let Some((_, nat_abbr_fact)) = abbreviation_facts.get(&nat_info.id) else {
        return Err(FinalPreludeError::MissingPublicRole {
            role: "natural_number".to_string(),
        });
    };
    if nat_abbr_fact.term() != &expected_nat_eq {
        return Err(FinalPreludeError::RoleContentMismatch {
            role: "natural_number".to_string(),
        });
    }

    // 6. Derived natural-number theorems (`infinity`, `omega_inductive`, `omega_minimal`).
    let infinity_fact = expect_claim_fact(&view, "infinity", allow_source_proof)?;
    match infinity_fact.term() {
        CanonicalTerm::App(pred, witness) => match (pred.as_ref(), witness.as_ref()) {
            (CanonicalTerm::Global(pred_id), CanonicalTerm::Global(witness_id))
                if *pred_id == inductive_id =>
            {
                let valid_witness = closure.is_global_visible(*witness_id)
                    && closure
                        .lookup_id(*witness_id)
                        .is_some_and(|w| w.core_type == CoreType::Set && w.definition.is_some());
                if !valid_witness {
                    return Err(FinalPreludeError::RoleContentMismatch {
                        role: "infinity".to_string(),
                    });
                }
            }
            _ => {
                return Err(FinalPreludeError::RoleContentMismatch {
                    role: "infinity".to_string(),
                });
            }
        },
        _ => {
            return Err(FinalPreludeError::RoleContentMismatch {
                role: "infinity".to_string(),
            });
        }
    }

    expect_claim_target(
        &view,
        "omega_inductive",
        &CanonicalTerm::app(
            CanonicalTerm::Global(inductive_id),
            CanonicalTerm::Global(omega_id),
        ),
        allow_source_proof,
    )?;

    expect_claim_target(
        &view,
        "omega_minimal",
        &expected_minimality(inductive_id, omega_id),
        allow_source_proof,
    )?;

    let validated_roles = PRELUDE_PUBLIC_ROLES
        .iter()
        .map(|&r| r.to_string())
        .collect();

    Ok(SealedFinalPrelude {
        numeral_basis,
        validated_roles,
    })
}
