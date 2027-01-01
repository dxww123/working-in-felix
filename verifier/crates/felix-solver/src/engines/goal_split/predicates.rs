use super::*;

pub(super) fn is_invertible_rhs<G>(rhs: &CanonicalTerm<G>, tier2: bool) -> bool {
    matches!(
        rhs,
        CanonicalTerm::Forall(_, _)
            | CanonicalTerm::And(_, _)
            | CanonicalTerm::Imp(_, _)
            | CanonicalTerm::Eq(CoreType::Prop, _, _)
    ) || extract_conj(rhs).is_some()
        || (tier2
            && matches!(
                rhs,
                CanonicalTerm::Not(inner) if matches!(inner.as_ref(), CanonicalTerm::Exists(_, _))
            ))
}

fn is_destructible_hyp_rhs<G>(rhs: &CanonicalTerm<G>) -> bool {
    matches!(rhs, CanonicalTerm::Or(_, _) | CanonicalTerm::And(_, _))
        || extract_conj(rhs).is_some()
        || is_disjunctive_hyp_rhs(rhs)
        || is_existential_conj_rhs(rhs, 0)
}

fn is_existential_conj_rhs<G>(rhs: &CanonicalTerm<G>, depth: usize) -> bool {
    if depth >= 4 {
        return false;
    }
    match rhs {
        CanonicalTerm::Exists(_, body) => {
            matches!(body.as_ref(), CanonicalTerm::And(_, _))
                || extract_conj(body.as_ref()).is_some()
                || is_existential_conj_rhs(body.as_ref(), depth + 1)
        }
        _ => false,
    }
}

fn is_classical_or_native_disj<G>(term: &CanonicalTerm<G>) -> bool {
    match term {
        CanonicalTerm::Or(_, _) => true,
        CanonicalTerm::Imp(ant, b)
            if !matches!(
                b.as_ref(),
                CanonicalTerm::Falsum | CanonicalTerm::Imp(_, _) | CanonicalTerm::Forall(_, _)
            ) =>
        {
            match ant.as_ref() {
                CanonicalTerm::Imp(a, fal)
                    if matches!(fal.as_ref(), CanonicalTerm::Falsum)
                        && !matches!(
                            a.as_ref(),
                            CanonicalTerm::Imp(_, _) | CanonicalTerm::Forall(_, _)
                        ) =>
                {
                    true
                }
                CanonicalTerm::Not(a)
                    if !matches!(
                        a.as_ref(),
                        CanonicalTerm::Imp(_, _) | CanonicalTerm::Forall(_, _)
                    ) =>
                {
                    true
                }
                _ => false,
            }
        }
        _ => false,
    }
}

fn is_disjunctive_hyp_rhs<G>(rhs: &CanonicalTerm<G>) -> bool {
    if is_classical_or_native_disj(rhs) {
        return true;
    }
    match rhs {
        CanonicalTerm::Or(_, _) => true,
        CanonicalTerm::Exists(_, body) => {
            is_classical_or_native_disj(body.as_ref())
                || matches!(
                    body.as_ref(),
                    CanonicalTerm::Exists(_, inner) if is_classical_or_native_disj(inner.as_ref())
                )
        }
        _ => false,
    }
}

#[derive(Clone, Debug)]
pub(super) struct HypDefMatch<G> {
    pub(super) source: ExtSource,
    pub(super) flipped: bool,
    pub(super) specificity: usize,
    pub(super) args: Vec<CanonicalTerm<G>>,
    pub(super) guard_steps: Vec<QuantStep<G>>,
    pub(super) unfolded: CanonicalTerm<G>,
}

/// An ordered view of the biconditionals in one context. Imported
/// premises are closed. Extending the binder stack never shifts them.
pub(super) struct Definitions<'a, G> {
    rules: Vec<Definition<'a, G>>,
}

struct Definition<'a, G> {
    source: ExtSource,
    formula: &'a CanonicalTerm<G>,
    lhs: &'a CanonicalTerm<G>,
    rhs: &'a CanonicalTerm<G>,
    binders: usize,
    num_guards: usize,
}

impl<'a, G: Clone + Ord> Definitions<'a, G> {
    pub(super) fn new(ctx: &'a ProofContext<G>, problem: &'a SolverProblem<'_, G>) -> Self {
        let locals = ctx
            .hypotheses()
            .iter()
            .enumerate()
            .map(|(i, h)| (ExtSource::Hyp(i), h.term()));
        let imports = problem
            .premises
            .iter()
            .enumerate()
            .map(|(i, p)| (ExtSource::Premise(i), p.fact.term()));
        let rules = locals
            .chain(imports)
            .filter_map(|(source, formula)| {
                let mut cur = formula;
                let mut binders = 0;
                while let CanonicalTerm::Forall(_, body) = cur {
                    binders += 1;
                    cur = body;
                }
                let mut num_guards = 0;
                while let CanonicalTerm::Imp(_, body) = cur {
                    if num_guards >= 3 {
                        return None;
                    }
                    num_guards += 1;
                    cur = body;
                }
                let CanonicalTerm::Eq(CoreType::Prop, lhs, rhs) = cur else {
                    return None;
                };
                Some(Definition {
                    source,
                    formula,
                    lhs,
                    rhs,
                    binders,
                    num_guards,
                })
            })
            .collect();
        Self { rules }
    }

    pub(super) fn best(
        &self,
        ctx: &ProofContext<G>,
        hyp: &CanonicalTerm<G>,
        require_disjunctive: bool,
        allow_conj_unfold: bool,
    ) -> Option<HypDefMatch<G>> {
        self.best_with_options(ctx, hyp, require_disjunctive, allow_conj_unfold, false)
    }

    pub(super) fn best_with_guarded(
        &self,
        ctx: &ProofContext<G>,
        hyp: &CanonicalTerm<G>,
        require_disjunctive: bool,
        allow_conj_unfold: bool,
    ) -> Option<HypDefMatch<G>> {
        self.best_with_options(ctx, hyp, require_disjunctive, allow_conj_unfold, true)
    }

    fn best_with_options(
        &self,
        ctx: &ProofContext<G>,
        hyp: &CanonicalTerm<G>,
        require_disjunctive: bool,
        allow_conj_unfold: bool,
        allow_guarded: bool,
    ) -> Option<HypDefMatch<G>> {
        if !matches!(hyp, CanonicalTerm::App(..)) {
            return None;
        }
        let mut best: Option<HypDefMatch<G>> = None;
        let mut most_specific = 0;
        for rule in &self.rules {
            if let Some(m) = rule.find(
                ctx,
                hyp,
                require_disjunctive,
                allow_conj_unfold,
                allow_guarded,
                &mut most_specific,
            ) {
                if best.as_ref().is_none_or(|b| m.specificity > b.specificity) {
                    best = Some(m);
                }
            }
        }
        // A more specific atomic characterization shadows a generic
        // destructible rule even if it cannot be unfolded here.
        best.filter(|m| m.specificity >= most_specific)
    }
}

impl<G: Clone + Ord> Definition<'_, G> {
    fn find(
        &self,
        ctx: &ProofContext<G>,
        hyp: &CanonicalTerm<G>,
        require_disjunctive: bool,
        allow_conj_unfold: bool,
        allow_guarded: bool,
        most_specific: &mut usize,
    ) -> Option<HypDefMatch<G>> {
        if self.num_guards > 0 && !allow_guarded {
            return None;
        }
        let m = self.binders;
        let mut found = None;
        for (lhs_pat, rhs, flipped) in [(self.lhs, self.rhs, false), (self.rhs, self.lhs, true)] {
            if !matches!(lhs_pat, CanonicalTerm::App(_, _)) {
                continue;
            }
            let mut bindings = vec![None; m];
            if !match_pred_def_pattern(lhs_pat, hyp, m, &mut bindings)
                || bindings.iter().any(Option::is_none)
            {
                continue;
            }
            let specificity = pattern_nonvar_size(lhs_pat, m);
            if self.num_guards == 0 {
                *most_specific = (*most_specific).max(specificity);
            }
            if found.is_some() {
                continue;
            }
            if self.num_guards > 0 && specificity < 2 {
                continue;
            }
            let rhs_ok = if require_disjunctive {
                is_disjunctive_hyp_rhs(rhs)
            } else {
                is_destructible_hyp_rhs(rhs)
            };
            if !rhs_ok {
                continue;
            }
            // Require a compound LHS pattern (`specificity >= 2`, e.g. `in(x, fld(S))`, `in(x, inter(A, B))`)
            // or a non-recursive disjunctive definition so we don't blindly unfold unrelated unary atoms.
            let (head, _) = lhs_pat.application_spine();
            let allow_nonrec_conj = allow_conj_unfold
                && (matches!(rhs, CanonicalTerm::And(_, _)) || extract_conj(rhs).is_some());
            if specificity <= 1
                && (!(is_disjunctive_hyp_rhs(rhs) || allow_nonrec_conj)
                    || contains_head_sym(rhs, head, 0))
            {
                continue;
            }
            let args: Vec<_> = bindings.into_iter().collect::<Option<_>>()?;
            let Some(inst) = self.instantiate(ctx, &args) else {
                continue;
            };
            let mut cur = &inst;
            let mut guard_steps = Vec::with_capacity(self.num_guards);
            let mut guards_ok = true;
            for _ in 0..self.num_guards {
                let CanonicalTerm::Imp(g, rest) = cur else {
                    guards_ok = false;
                    break;
                };
                if let Some(g_ix) = ctx.hypotheses().iter().position(|h| h.term() == g.as_ref()) {
                    guard_steps.push(QuantStep::Imp(g_ix));
                } else if let CanonicalTerm::And(g1, g2) = g.as_ref() {
                    if let (Some(g1_ix), Some(g2_ix)) = (
                        ctx.hypotheses()
                            .iter()
                            .position(|h| h.term() == g1.as_ref()),
                        ctx.hypotheses()
                            .iter()
                            .position(|h| h.term() == g2.as_ref()),
                    ) {
                        guard_steps.push(QuantStep::ImpAnd(g1_ix, g2_ix));
                    } else {
                        guards_ok = false;
                        break;
                    }
                } else {
                    guards_ok = false;
                    break;
                }
                cur = rest.as_ref();
            }
            if !guards_ok {
                continue;
            }
            let unfolded = match cur {
                CanonicalTerm::Eq(CoreType::Prop, ul, ur) => {
                    if flipped {
                        ul.as_ref().clone()
                    } else {
                        ur.as_ref().clone()
                    }
                }
                _ => return None,
            };
            found = Some(HypDefMatch {
                source: self.source,
                flipped,
                specificity,
                args,
                guard_steps,
                unfolded,
            });
        }
        found
    }

    fn instantiate(
        &self,
        ctx: &ProofContext<G>,
        args: &[CanonicalTerm<G>],
    ) -> Option<CanonicalTerm<G>> {
        let mut term = self.formula.clone();
        for arg in args {
            let CanonicalTerm::Forall(ty, body) = &term else {
                return None;
            };
            if ctx.scoped_term(arg).ok()?.core_type() != ty {
                return None;
            }
            term = felix_core::instantiate_canonical(arg, body);
        }
        Some(term)
    }
}
