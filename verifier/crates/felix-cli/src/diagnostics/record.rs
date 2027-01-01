use super::*;
use felix_checking::{
    AmbiguousInductionReason, CheckingError as C, ElaborationError as E, InductionKind,
    LimitCounter, ObviousError as O, ProofDiagnostic,
};

#[derive(Default)]
pub(crate) struct Record {
    pub annotation: Option<Box<crate::notation::Annotation>>,
    pub code: &'static str,
    pub phase: &'static str,
    pub message: String,
    pub proof: ProofDiagnostic,
    pub unknown: Option<String>,
    pub visible: Vec<String>,
    pub request: Option<usize>,
    pub prepared: usize,
    pub help: Vec<String>,
    pub expected: Vec<String>,
    pub ambiguous_end: Option<Location>,
    pub found: Option<String>,
    pub induction: Option<(InductionKind, AmbiguousInductionReason)>,
    pub related_locations: Vec<(PathBuf, Location, &'static str)>,
}

pub(crate) type ParseFailure = (Failure, Box<Record>);

fn format_token_for_human(tok: &felix_syntax::Token) -> String {
    use felix_syntax::Token;
    match tok {
        Token::Word(w) => format!("word `{w}`"),
        Token::Symbol(s) => format!("symbol `{s}`"),
        Token::Command(c) => format!("command `\\{c}`"),
        Token::Variable(v) => format!("variable `{v}`"),
        Token::BeginEnv(e) => format!("`\\begin{{{e}}}`"),
        Token::EndEnv(e) => format!("`\\end{{{e}}}`"),
        Token::Label(l) => format!("`\\label{{{l}}}`"),
        Token::Ref(rs) | Token::CommandReference(_, rs) => {
            format!("reference `{}`", rs.join(", "))
        }
        other => {
            let text = other.to_display_text();
            if text.is_empty() {
                format!("{other:?}")
            } else {
                format!("`{text}`")
            }
        }
    }
}

fn format_obvious_error(err: &O) -> String {
    use felix_checking::obvious::ObviousLimit;
    match err {
        O::NoMatchingConclusion => {
            "obvious inference found no local or cited fact whose conclusion matches the goal"
                .into()
        }
        O::AntecedentUnavailable => {
            "obvious inference matched a rule, but could not establish a required premise".into()
        }
        O::UndeterminedParameter(slot) => {
            format!("obvious inference could not determine parameter #{slot}")
        }
        O::FalsityPairUnavailable => {
            "obvious inference could not derive a contradiction from the active facts".into()
        }
        O::UnsupportedHigherOrderInstantiation => {
            "obvious inference encountered an unsupported higher-order instantiation".into()
        }
        O::UnsupportedTermOutsideUniverse => {
            "obvious inference selected a term outside its local search universe".into()
        }
        O::CanonicalDefinitionEvidenceRequired => {
            "the proof did not use canonical definition evidence".into()
        }
        O::RefutationSaturated => {
            "local obvious search saturated without closing all branches".into()
        }
        O::ResourceExhausted(limit) => {
            let name = match limit {
                ObviousLimit::FocusedWorkLimit => "focused work",
                ObviousLimit::RefutationWorkLimit => "refutation work",
                ObviousLimit::ConversionOperationLimit => "conversion operation",
                ObviousLimit::ConversionPoolLimit => "conversion work",
                ObviousLimit::GroundTermLimit => "ground term",
                ObviousLimit::BranchNodeLimit => "branch node",
                ObviousLimit::RuleInstanceLimit => "rule instance",
            };
            format!("local obvious search exceeded its {name} limit")
        }
        O::MalformedInput(detail) => format!("malformed obvious proof input: {detail}"),
        O::RepeatedState => "local obvious search encountered a repeated proof state".into(),
        O::IntegrityFailure => "local obvious proof integrity check failed".into(),
        O::ConversionFailed => "kernel conversion failed during obvious inference".into(),
        O::RequiredConversionNotConvertible => {
            "terms are not convertible under the required definition".into()
        }
        O::ConversionAccountingInvariant => {
            "internal conversion work accounting invariant failed".into()
        }
    }
}

fn format_elaboration_error(err: &E) -> String {
    match err {
        E::UnboundVariable(name) => format!("Variable `{name}` is not bound here."),
        E::UnknownSymbol(name) => format!("Symbol `{name}` is not defined here."),
        E::DuplicateParameter(msg)
        | E::SelfReferentialBound(msg)
        | E::StructureSoundness(msg)
        | E::UnsupportedSyntax(msg) => msg.clone(),
        E::CoreCheck(e) => format!("Core type check failed: {e:?}."),
    }
}

fn format_checking_error(
    err: &C,
    obvious_failure: Option<&O>,
    resolve_module: &impl Fn(u32) -> Option<String>,
) -> String {
    let mod_name = |id: u32| -> String {
        if id == felix_checking::identity::BUILTIN_MODULE_ID {
            "built-in".to_owned()
        } else {
            resolve_module(id).unwrap_or_else(|| format!("module #{id}"))
        }
    };
    match err {
        C::UnknownReference(name) => format!("Cannot cite `{name}` in this scope."),
        C::Elaboration(e) => format_elaboration_error(e),
        C::NotClosed => "Elaborated statement contains an unbound variable.".into(),
        C::NotProposition(ty) => format!("Expected a proposition, found type `{ty:?}`."),
        C::UnprovedClaim(name) => format!("No completed proof for `{name}`."),
        C::ObviousFailed(reason) => format_obvious_error(reason),
        C::ProofStepMismatch(reason) => {
            if let Some(obvious) = obvious_failure {
                format_obvious_error(obvious)
            } else {
                reason.clone()
            }
        }
        C::AmbiguousInduction { kind, reason } => {
            let label = match kind {
                InductionKind::Set => "set",
                InductionKind::Transfinite => "transfinite",
            };
            match reason {
                AmbiguousInductionReason::MultipleBinders(eligible) => {
                    if eligible.is_empty() {
                        format!(
                            "{label} induction without an explicit variable has no unique focus."
                        )
                    } else {
                        let vars: Vec<String> = eligible.iter().map(|v| format!("`{v}`")).collect();
                        format!(
                            "{label} induction without an explicit variable has no unique focus; eligible binders: {}.",
                            vars.join(", ")
                        )
                    }
                }
                AmbiguousInductionReason::MultipleGuardsOnBinder { binder, guards } => {
                    if guards.len() == 1 {
                        format!(
                            "{label} induction on `{binder}` has duplicate hereditary guard `{}` (×{}).",
                            guards[0].name, guards[0].count
                        )
                    } else if guards.iter().any(|g| g.count > 1) {
                        let guard_list: Vec<String> = guards
                            .iter()
                            .map(|g| {
                                if g.count > 1 {
                                    format!("`{}` (×{})", g.name, g.count)
                                } else {
                                    format!("`{}`", g.name)
                                }
                            })
                            .collect();
                        format!(
                            "{label} induction on `{binder}` has multiple hereditary guards (with duplicates): {}.",
                            guard_list.join(", ")
                        )
                    } else {
                        let guard_list: Vec<String> =
                            guards.iter().map(|g| format!("`{}`", g.name)).collect();
                        format!(
                            "{label} induction on `{binder}` has multiple hereditary guards: {}.",
                            guard_list.join(", ")
                        )
                    }
                }
            }
        }
        C::ProofDepthLimitExceeded { limit } => {
            format!("Proof nesting depth exceeded the limit of {limit} active frames.")
        }
        C::AtpLimitExceeded {
            resource,
            requested,
            limit,
        } => {
            format!(
                "Unresolved obligation buffer exceeded {resource} limit ({requested} > {limit})."
            )
        }
        C::KernelReplayFailed(msg) => format!("Kernel replay failed: {msg}."),
        C::KernelReplayLimitExceeded { resource, limit } => {
            format!("Kernel replay exceeded {resource} limit ({limit}).")
        }
        C::ConflictingFactAlias {
            marker,
            first_module,
            second_module,
        } => {
            if first_module == second_module {
                format!(
                    "Duplicate label `{marker}` declared more than once in `{}`.",
                    mod_name(*first_module)
                )
            } else {
                format!(
                    "Duplicate label `{marker}` declared in both `{}` and `{}`.",
                    mod_name(*first_module),
                    mod_name(*second_module)
                )
            }
        }
        C::ConflictingGlobalName {
            name,
            first_module,
            second_module,
        } => {
            if first_module == second_module {
                format!(
                    "Duplicate symbol `{name}` declared more than once in `{}`.",
                    mod_name(*first_module)
                )
            } else {
                format!(
                    "Conflicting symbol `{name}` declared in both `{}` and `{}`.",
                    mod_name(*first_module),
                    mod_name(*second_module)
                )
            }
        }
        C::ModuleArtifact(msg) => format!("Module import error: {msg}."),
        C::IdentityMerge(msg) => format!("Symbol identity merge error: {msg}."),
        C::UnexpectedProofBlock => "Proof block does not follow a claim.".into(),
        C::FinalPrelude(e) => format!("Prelude validation failed: {e:?}."),
        C::RecordProof(msg) => format!("Record proof error: {msg}."),
        C::InductiveInvalid(msg) => format!("Invalid inductive declaration: {msg}."),
        C::DatatypeInvalid(msg) => format!("Invalid datatype declaration: {msg}."),
        C::RecursionInvalid(msg) => format!("Invalid recursive declaration: {msg}."),
    }
}

fn is_limit_code(code: &str) -> bool {
    matches!(
        code,
        "INTERNAL_LIMIT"
            | "PROOF_DEPTH_LIMIT"
            | "CORE_STRUCTURE_LIMIT"
            | "ATP_REQUEST_LIMIT"
            | "KERNEL_REPLAY_LIMIT"
            | "SOURCE_LIMIT"
            | "LEXICON_LIMIT"
            | "PARSE_LIMIT"
    )
}

pub fn parse(plan: &PlannedModuleLexicon) -> Result<Vec<felix_syntax::Block>, ParseFailure> {
    parse_selected(plan, |_| true)
}

pub(crate) fn parse_selected(
    plan: &PlannedModuleLexicon,
    include: impl Fn(usize) -> bool,
) -> Result<Vec<felix_syntax::Block>, ParseFailure> {
    let mut ambiguity = None;
    plan.parse_selected_chunks(&mut ambiguity, include)
        .map_err(|(idx, err)| {
            let failure = Failure::parse(&err);
            let chunk = plan
                .scan()
                .chunks
                .get(idx)
                .map_or(&[][..], |chunk| &chunk[..]);
            let mut r = Record {
                phase: "parse",
                ..Default::default()
            };
            let mut at = 0;
            r.code = match err {
                ParseChunkError::InvalidSyntax(_) => {
                    r.message = format_parse_chunk_error(plan.path(), idx, chunk, &err);
                    "PARSE_INVALID_SYNTAX"
                }
                ParseChunkError::NoParse(report) => {
                    at = report.position;
                    let found = chunk.get(at).map_or_else(
                        || "end of block".to_owned(),
                        |t| format_token_for_human(&t.value),
                    );
                    r.message = format!("parse error in block #{idx}: unexpected {found}");
                    r.expected = report.expected.into_iter().take(24).collect();
                    r.found = Some(found);
                    "PARSE_UNEXPECTED"
                }
                ParseChunkError::Ambiguous { .. } => {
                    r.message = format_parse_chunk_error(plan.path(), idx, chunk, &err);
                    if let Some(range) = ambiguity {
                        at = range.start;
                        r.ambiguous_end = chunk.get(range.end - 1).map(|t| t.location.clone());
                    }
                    "PARSE_AMBIGUOUS"
                }
                ParseChunkError::ResourceLimit(_) => {
                    r.message = format_parse_chunk_error(plan.path(), idx, chunk, &err);
                    "PARSE_LIMIT"
                }
            };
            r.proof.location = chunk
                .get(at)
                .or_else(|| chunk.last())
                .map(|t| t.location.clone());
            if let Some(felix_syntax::Token::Label(m)) = chunk
                .iter()
                .map(|t| &t.value)
                .find(|v| matches!(v, felix_syntax::Token::Label(_)))
            {
                r.proof.declaration = m.clone();
            }
            (failure, Box::new(r))
        })
}

fn obvious_code(err: &O) -> &'static str {
    match err {
        O::AntecedentUnavailable => "ANTECEDENT_UNAVAILABLE",
        O::UndeterminedParameter(_) => "UNDETERMINED_PARAMETER",
        O::NoMatchingConclusion => "NO_MATCHING_CONCLUSION",
        O::RefutationSaturated => "REFUTATION_SATURATED",
        O::ResourceExhausted(_) => "INTERNAL_LIMIT",
        _ => "INTERNAL_SEARCH",
    }
}

fn checking_code(err: &C, failure: Option<&O>) -> &'static str {
    if let Some(code) = Failure::checking_limit(err) {
        return code;
    }
    match err {
        C::UnknownReference(_) => "UNKNOWN_REFERENCE",
        C::Elaboration(E::DuplicateParameter(_)) => "DUPLICATE_BINDER",
        C::Elaboration(E::UnboundVariable(_)) => "UNBOUND_VARIABLE",
        C::Elaboration(E::UnknownSymbol(_)) => "UNKNOWN_SYMBOL",
        C::Elaboration(_) => "ELABORATION",
        C::ObviousFailed(reason) => obvious_code(reason),
        C::AmbiguousInduction { .. } => "AMBIGUOUS_INDUCTION",
        C::ProofStepMismatch(_) => failure.map_or("STEP_MISMATCH", obvious_code),
        C::KernelReplayFailed(_) => "KERNEL_REPLAY",
        C::ConflictingFactAlias { .. } | C::ConflictingGlobalName { .. } => "DUPLICATE_NAME",
        C::UnprovedClaim(_) => "UNPROVED_CLAIM",
        _ => "CHECKING_ERROR",
    }
}

impl Record {
    pub fn checking(
        driver: &ModuleDriver,
        err: &C,
        suggestions: bool,
        resolve_module: impl Fn(u32) -> Option<String>,
    ) -> Self {
        let mut r = Self {
            phase: "checking",
            proof: driver.last_proof_diagnostic().cloned().unwrap_or_default(),
            ..Default::default()
        };
        if r.proof.location.is_none() {
            r.proof.location = driver.last_block_location().cloned();
        }
        r.code = checking_code(err, r.proof.obvious_failure.as_ref());
        if let C::UnknownReference(name) = err {
            r.unknown = Some(name.clone());
            if suggestions {
                r.visible = driver.visible_reference_names();
            }
        }
        if let C::AmbiguousInduction { kind, reason } = err {
            r.induction = Some((*kind, reason.clone()));
        }
        r.message = format_checking_error(err, r.proof.obvious_failure.as_ref(), &resolve_module);
        r
    }

    pub fn checking_error_only(err: &C, resolve_module: impl Fn(u32) -> Option<String>) -> Self {
        let induction = match err {
            C::AmbiguousInduction { kind, reason } => Some((*kind, reason.clone())),
            _ => None,
        };
        Self {
            phase: "checking",
            code: checking_code(err, None),
            message: format_checking_error(err, None, &resolve_module),
            induction,
            ..Default::default()
        }
    }

    pub fn show(&self, full: bool) {
        let p = &self.proof;
        let field = |name: &str, v: &str| eprintln!("      = {name:<11} {}", terminal::Text(v));
        if !p.step_path.is_empty() {
            field("step", &p.step_path.join(" > "));
        }
        if p.subgoal > 0 {
            field("subgoal", &p.subgoal.to_string());
        }
        if let Some(goal) = &p.goal {
            field("goal", goal);
        }
        if let Some(found) = &self.found {
            field("found", found);
        }
        if !self.expected.is_empty() {
            let cap = if full { self.expected.len() } else { 8 };
            let shown: Vec<&str> = self.expected.iter().take(cap).map(String::as_str).collect();
            let mut text = shown.join(", ");
            if self.expected.len() > cap {
                text.push_str(&format!(
                    ", … {} more (--diagnostic-detail full)",
                    self.expected.len() - cap
                ));
            }
            field("expected", &text);
        }
        if let Some(solver) = &p.solver {
            field("solver", &solver.to_string());
        }
        for (label, entries, default_cap) in [
            ("local", &p.bindings, 8usize),
            ("assume", &p.hypotheses, 8usize),
            ("match", &p.matches, 4usize),
        ] {
            let n = if full { entries.len() } else { default_cap };
            for item in entries.iter().take(n) {
                field(label, item);
            }
            if entries.len() > n {
                field(
                    label,
                    &format!("… {} more (--diagnostic-detail full)", entries.len() - n),
                );
            }
        }
        let show_limits =
            full || is_limit_code(self.code) || p.limits.iter().any(LimitCounter::is_near_limit);
        if show_limits {
            for item in &p.limits {
                field("limit", &item.to_string());
            }
        }
        if !p.references.is_empty() {
            field("refs", &p.references.join(", "));
        }
        if p.truncated {
            field("note", "context truncated");
        }
        if let Some(index) = self.request {
            field("request", &format!("#{index} (zero-based dump index)"));
        }
        if full && self.prepared > 0 {
            field(
                "not run",
                &format!("{} prepared ATP tier(s)", self.prepared),
            );
        }
        for tip in &self.help {
            field("help", tip);
        }
    }
}
