//! Signed clause generation and reconstruction recipes.
use super::*;

/// Instantiate a subformula relative to its locally bound parameters. The
/// definition is independent of the caller's Skolem terms, which are actual
/// arguments only. Positive and negative directions use the same predicate.
struct Template<G: Ord> {
    body: ProtoTerm<G>,
    slots: Vec<usize>,
    args: Vec<FoTerm>,
}

impl<G: Clone + Ord> ClausifyCtx<'_, '_, G> {
    fn template(
        &mut self,
        sub: &CanonicalTerm<G>,
        env: &[Option<FoTerm>],
        inner: usize,
    ) -> Option<Template<G>> {
        // Unlike analysis, lowering and template construction visit occurrences.
        self.work.charge(self.analysis.get(sub).size)?;
        let slots = collect_free_slots(sub, env.len(), inner);
        let mut params = vec![None; env.len()];
        let mut args = Vec::with_capacity(slots.len());
        for (param, &slot) in slots.iter().enumerate() {
            let arg = env[slot].as_ref()?;
            self.work.charge(arg.weight())?;
            args.push(arg.clone());
            params[slot] = Some(param);
        }
        let body = build_proto_term(sub, env.len(), inner, &params)?;
        Some(Template { body, slots, args })
    }

    /// Emit def -> sub for positive uses and sub -> def for negative uses.
    /// Reserve each direction before recursively processing the definition.
    fn introduce_tseitin(
        &mut self,
        sub: &CanonicalTerm<G>,
        env: &[Option<FoTerm>],
        need_pos: bool,
        need_neg: bool,
    ) -> Option<(SymId, Vec<FoTerm>)> {
        let Template { body, slots, args } = self.template(sub, env, 0)?;
        let param_sorts: Vec<u16> = args.iter().map(|a| self.sym_table.term_sort(a)).collect();
        let sym = self.sym_table.intern_tseitin(param_sorts.clone(), body);
        let emitted = self.tseitin_emitted.entry(sym).or_default();
        let emit_pos = need_pos && !emitted.0;
        let emit_neg = need_neg && !emitted.1;
        emitted.0 |= emit_pos;
        emitted.1 |= emit_neg;
        let mut definitions = Vec::new();
        for (positive, emit) in [(true, emit_pos), (false, emit_neg)] {
            if !emit {
                continue;
            }
            let mut def_env = vec![None; env.len()];
            let mut params = Vec::with_capacity(slots.len());
            for (i, &slot) in slots.iter().enumerate() {
                let variable = FoTerm::Var(VarId::new(i as u32, param_sorts[i]));
                def_env[slot] = Some(variable.clone());
                params.push(variable);
            }
            let mut next = slots.len() as u32;
            let rows = self.clausify_signed(sub, positive, &mut def_env, &mut next)?;
            self.work.append(
                self.extra_defs.len().saturating_add(definitions.len()),
                rows.len(),
            )?;
            self.work.charge(rows.len().saturating_mul(params.len()))?;
            let head = FoLit {
                positive: !positive,
                atom: FoAtom::pred(sym, params),
            };
            let source = if positive {
                InputSource::TseitinPos(sym)
            } else {
                InputSource::TseitinNeg(sym)
            };
            for (mut lits, step) in rows {
                lits.insert(0, head.clone());
                definitions.push(RawInputClause {
                    lits,
                    meta: InputClauseMeta {
                        source,
                        root_source: self.root_source,
                        step,
                        is_conjecture: self.is_conjecture,
                    },
                });
            }
        }
        self.extra_defs.extend(definitions);
        Some((sym, args))
    }
    pub(super) fn clausify_or_rename(
        &mut self,
        sub: &CanonicalTerm<G>,
        positive: bool,
        binder_env: &mut Vec<Option<FoTerm>>,
        next_var: &mut u32,
        force_rename: bool,
    ) -> Option<Vec<SignedClause>> {
        if !is_atomic_formula(sub)
            && (force_rename || self.analysis.get(sub).count(positive) > TSEITIN_THRESHOLD)
        {
            let (def_sym, args) = self.introduce_tseitin(sub, binder_env, positive, !positive)?;
            return Some(vec![(
                vec![FoLit {
                    positive,
                    atom: FoAtom::pred(def_sym, args),
                }],
                Arc::new(CnfStep::Leaf),
            )]);
        }
        self.clausify_signed(sub, positive, binder_env, next_var)
    }

    /// Attempt direct linear clausification up to `MAX_LINEAR_DISTRIBUTE_CLAUSES`, falling back
    /// cleanly to Tseitin renaming whenever extra DER-inlined clauses or inner distribution limits
    /// overflow the cap (while resource budget is still healthy).
    pub(super) fn clausify_linear_or_rename(
        &mut self,
        sub: &CanonicalTerm<G>,
        positive: bool,
        binder_env: &mut Vec<Option<FoTerm>>,
        next_var: &mut u32,
    ) -> Option<Vec<SignedClause>> {
        if let Some(rows) = self.clausify_signed(sub, positive, binder_env, next_var) {
            if rows.len() <= MAX_LINEAR_DISTRIBUTE_CLAUSES {
                return Some(rows);
            }
        }
        if self.work.check().is_err() {
            return None;
        }
        self.clausify_or_rename(sub, positive, binder_env, next_var, true)
    }

    pub(super) fn clausify_signed(
        &mut self,
        term: &CanonicalTerm<G>,
        positive: bool,
        binder_env: &mut Vec<Option<FoTerm>>,
        next_var: &mut u32,
    ) -> Option<Vec<SignedClause>> {
        self.work.visit()?;
        match (positive, term) {
            (true, CanonicalTerm::Truth) | (false, CanonicalTerm::Falsum) => Some(Vec::new()),
            (true, CanonicalTerm::Falsum) | (false, CanonicalTerm::Truth) => {
                Some(vec![(Vec::new(), Arc::new(CnfStep::Leaf))])
            }
            (_, CanonicalTerm::Not(inner)) => {
                let sub = self.clausify_signed(inner, !positive, binder_env, next_var)?;
                self.work.clauses(sub.len())?;
                Some(
                    sub.into_iter()
                        .map(|(l, s)| (l, Arc::new(CnfStep::Not(s))))
                        .collect(),
                )
            }

            (true, CanonicalTerm::And(..))
            | (false, CanonicalTerm::Or(..))
            | (false, CanonicalTerm::Imp(..)) => self.join(term, binder_env, next_var),
            (true, CanonicalTerm::Or(..))
            | (false, CanonicalTerm::And(..))
            | (true, CanonicalTerm::Imp(..)) => self.distribute(term, binder_env, next_var),
            (_, CanonicalTerm::Eq(CoreType::Prop, ..)) => {
                self.biconditional(term, positive, binder_env, next_var)
            }
            (_, CanonicalTerm::Forall(_, _)) | (_, CanonicalTerm::Exists(_, _)) => {
                self.quantified(term, positive, binder_env, next_var)
            }
            _ => {
                self.work.charge(self.analysis.get(term).size)?;
                let atom = lower_atom(
                    self.ref_ctx,
                    term,
                    binder_env,
                    self.sym_table,
                    self.type_cache,
                    self.has_prop_quant,
                    self.has_non_set_ho,
                )?;
                Some(vec![(
                    vec![FoLit { positive, atom }],
                    Arc::new(CnfStep::Leaf),
                )])
            }
        }
    }

    fn join(
        &mut self,
        term: &CanonicalTerm<G>,
        env: &mut Vec<Option<FoTerm>>,
        next: &mut u32,
    ) -> Option<Vec<SignedClause>> {
        use CanonicalTerm as T;
        type Wrap = fn(Arc<CnfStep>) -> CnfStep;
        let (a, b, pa, pb, wrap_a, wrap_b) = match term {
            T::And(a, b) => (
                a,
                b,
                true,
                true,
                CnfStep::AndRefuteLeft as Wrap,
                CnfStep::AndRefuteRight as Wrap,
            ),
            T::Or(a, b) => (
                a,
                b,
                false,
                false,
                CnfStep::OrProveLeft as Wrap,
                CnfStep::OrProveRight as Wrap,
            ),
            T::Imp(a, b) => (
                a,
                b,
                true,
                false,
                CnfStep::ImpProveByRefuteAnt as Wrap,
                CnfStep::ImpProveByProveConcl as Wrap,
            ),
            _ => unreachable!(),
        };
        let ca = self.clausify_signed(a, pa, env, next)?;
        let cb = self.clausify_signed(b, pb, env, next)?;
        self.work.clauses(ca.len().saturating_add(cb.len()))?;
        let mut out = Vec::with_capacity(ca.len() + cb.len());
        for (clauses, wrap) in [(ca, wrap_a), (cb, wrap_b)] {
            out.extend(clauses.into_iter().map(|(l, s)| (l, Arc::new(wrap(s)))));
        }
        Some(out)
    }

    /// The second portfolio avoids proxies against an atomic side for small
    /// formulas. It must still bound the number of nested polarity forks.
    /// Even a one-clause result can require two recursive visits per level.
    fn iff_side(
        &mut self,
        side: &CanonicalTerm<G>,
        opposite: &CanonicalTerm<G>,
        large: bool,
        env: &mut Vec<Option<FoTerm>>,
        next: &mut u32,
    ) -> Option<(Vec<SignedClause>, Vec<SignedClause>)> {
        let shape = self.analysis.get(side);
        let opposite_atomic = is_atomic_formula(opposite);
        let exceeds_linear = |pos: bool| {
            shape.count(pos) > MAX_CLAUSES_PER_FORMULA
                && linear_clause_cap(side, pos, self.analysis, MAX_LINEAR_DISTRIBUTE_CLAUSES)
                    .is_none()
        };
        let rename = !is_atomic_formula(side)
            && if self.tier2 && opposite_atomic {
                shape.iff_depth >= 2 || exceeds_linear(false) || exceeds_linear(true)
            } else {
                shape.quantified || large || (!self.tier2 && !opposite_atomic)
            };
        let emit_tseitin = |this: &mut Self, env: &mut Vec<Option<FoTerm>>| {
            let (sym, args) = this.introduce_tseitin(side, env, true, true)?;
            let atom = FoAtom::pred(sym, args);
            let leaf = |positive| {
                vec![(
                    vec![FoLit {
                        positive,
                        atom: atom.clone(),
                    }],
                    Arc::new(CnfStep::Leaf),
                )]
            };
            Some((leaf(false), leaf(true)))
        };
        if rename {
            emit_tseitin(self, env)
        } else {
            let n_opt = self.clausify_signed(side, false, env, next);
            let p_opt = n_opt
                .as_ref()
                .and_then(|_| self.clausify_signed(side, true, env, next));
            match (n_opt, p_opt) {
                (Some(n), Some(p))
                    if !self.tier2
                        || !opposite_atomic
                        || (n.len() <= MAX_LINEAR_DISTRIBUTE_CLAUSES
                            && p.len() <= MAX_LINEAR_DISTRIBUTE_CLAUSES) =>
                {
                    Some((n, p))
                }
                _ if self.tier2
                    && opposite_atomic
                    && !is_atomic_formula(side)
                    && self.work.check().is_ok() =>
                {
                    emit_tseitin(self, env)
                }
                _ => None,
            }
        }
    }

    fn biconditional(
        &mut self,
        term: &CanonicalTerm<G>,
        positive: bool,
        env: &mut Vec<Option<FoTerm>>,
        next: &mut u32,
    ) -> Option<Vec<SignedClause>> {
        let CanonicalTerm::Eq(_, a, b) = term else {
            unreachable!()
        };
        let large = self.analysis.get(term).count(positive) > TSEITIN_THRESHOLD;
        let (na, pa) = self.iff_side(a, b, large, env, next)?;
        let (nb, pb) = self.iff_side(b, a, large, env, next)?;
        let (mut left, right) = if positive {
            let lim_fwd = if self.tier2 && (na.len() == 1 || pb.len() == 1) {
                MAX_LINEAR_DISTRIBUTE_CLAUSES
            } else {
                MAX_CLAUSES_PER_FORMULA
            };
            let lim_bwd = if self.tier2 && (nb.len() == 1 || pa.len() == 1) {
                MAX_LINEAR_DISTRIBUTE_CLAUSES
            } else {
                MAX_CLAUSES_PER_FORMULA
            };
            (
                distribute_with_limit(self.work, &na, &pb, lim_fwd, |sa, sb| {
                    Arc::new(CnfStep::IffRefuteFwd(sa, sb))
                })?,
                distribute_with_limit(self.work, &nb, &pa, lim_bwd, |sb, sa| {
                    Arc::new(CnfStep::IffRefuteBwd(sb, sa))
                })?,
            )
        } else {
            let lim_fwd = if self.tier2 && (pa.len() == 1 || pb.len() == 1) {
                MAX_LINEAR_DISTRIBUTE_CLAUSES
            } else {
                MAX_CLAUSES_PER_FORMULA
            };
            let lim_bwd = if self.tier2 && (na.len() == 1 || nb.len() == 1) {
                MAX_LINEAR_DISTRIBUTE_CLAUSES
            } else {
                MAX_CLAUSES_PER_FORMULA
            };
            let forward = distribute_with_limit(self.work, &pa, &pb, lim_fwd, |sa, sb| {
                Arc::new(CnfStep::IffProve {
                    fwd: Arc::new(CnfStep::ImpProveByRefuteAnt(sa)),
                    bwd: Arc::new(CnfStep::ImpProveByRefuteAnt(sb)),
                })
            })?;
            let backward = distribute_with_limit(self.work, &na, &nb, lim_bwd, |sa, sb| {
                Arc::new(CnfStep::IffProve {
                    fwd: Arc::new(CnfStep::ImpProveByProveConcl(sb)),
                    bwd: Arc::new(CnfStep::ImpProveByProveConcl(sa)),
                })
            })?;
            (forward, backward)
        };
        self.work.clauses(left.len().saturating_add(right.len()))?;
        left.extend(right);
        Some(left)
    }

    fn distribute(
        &mut self,
        term: &CanonicalTerm<G>,
        env: &mut Vec<Option<FoTerm>>,
        next: &mut u32,
    ) -> Option<Vec<SignedClause>> {
        use CanonicalTerm as T;
        let (a, b, pos_a, pos_b, step) = match term {
            T::Or(a, b) => (a, b, true, true, CnfStep::OrRefute as fn(_, _) -> _),
            T::And(a, b) => (a, b, false, false, CnfStep::AndProve as fn(_, _) -> _),
            T::Imp(a, b) => (a, b, false, true, CnfStep::ImpRefute as fn(_, _) -> _),
            _ => unreachable!(),
        };
        let lhs = self.analysis.get(a);
        let ea = lhs.count(pos_a);
        let eb = self.analysis.get(b).count(pos_b);
        let single_lit_a = is_atomic_formula(a.as_ref())
            || matches!(a.as_ref(), T::Not(inner) if is_atomic_formula(inner.as_ref()));
        // When distributing a single literal `a` (`|a| == 1`, `ea == 1`) over a large positive
        // linear conjunctive/guarded spine `b` exceeding `MAX_CLAUSES_PER_FORMULA` (`33..=96`
        // clauses, where Tseitin's `clausify_signed` would otherwise exceed the 32-clause cap
        // and drop the formula), distribute linearly up to `MAX_LINEAR_DISTRIBUTE_CLAUSES` (96).
        // Smaller subformulas (`7..=32` clauses) keep normal Tseitin factoring so shared guards
        // aren't duplicated across passive clauses.
        let linear_b_ok = self.tier2
            && ea == 1
            && single_lit_a
            && pos_b
            && eb > MAX_CLAUSES_PER_FORMULA
            && matches!(
                b.as_ref(),
                T::And(..) | T::Imp(..) | T::Forall(..) | T::Exists(..)
            )
            && linear_clause_cap(
                b.as_ref(),
                pos_b,
                self.analysis,
                MAX_LINEAR_DISTRIBUTE_CLAUSES,
            )
            .is_some();
        let rename_a = (ea * eb > TSEITIN_THRESHOLD && ea > 1)
            || (matches!(term, T::Imp(..))
                && self.tier2
                && ea >= 2
                && lhs.quantified
                && !is_atomic_formula(b));
        let rename_b = if self.tier2 {
            (!rename_a && ea > 1 && ea * eb > TSEITIN_THRESHOLD && eb > 1)
                || (eb > MAX_CLAUSES_PER_FORMULA && !linear_b_ok)
        } else {
            ea * eb > TSEITIN_THRESHOLD && eb > 1
        };
        let left = self.clausify_or_rename(a, pos_a, env, next, rename_a)?;
        let right = if linear_b_ok {
            self.clausify_linear_or_rename(b, pos_b, env, next)?
        } else {
            self.clausify_or_rename(b, pos_b, env, next, rename_b)?
        };
        let limit = if linear_b_ok {
            MAX_LINEAR_DISTRIBUTE_CLAUSES
        } else {
            MAX_CLAUSES_PER_FORMULA
        };
        distribute_with_limit(self.work, &left, &right, limit, |x, y| Arc::new(step(x, y)))
    }

    fn quantified(
        &mut self,
        term: &CanonicalTerm<G>,
        positive: bool,
        env: &mut Vec<Option<FoTerm>>,
        next: &mut u32,
    ) -> Option<Vec<SignedClause>> {
        let (ty, body, universal) = match term {
            CanonicalTerm::Forall(ty, body) => (ty, body, true),
            CanonicalTerm::Exists(ty, body) => (ty, body, false),
            _ => unreachable!(),
        };
        if universal == positive {
            let sort = self.sym_table.intern_sort(ty)?;
            let var = VarId::new(*next, sort);
            *next = next.checked_add(1)?;
            env.push(Some(FoTerm::Var(var)));
            let result = self.clausify_signed(body, positive, env, next);
            env.pop();
            let mut rows = result?;
            self.work.clauses(rows.len())?;
            for (_, step) in &mut rows {
                let inner = step.clone();
                *step = Arc::new(if positive {
                    CnfStep::ForallRefute { var, inner }
                } else {
                    CnfStep::ExistsProve { var, inner }
                });
            }
            if positive && *ty != CoreType::Prop {
                if let Some(extra) = self.try_clausify_mizar_der_def(ty, body, env, next) {
                    self.work.append(rows.len(), extra.len())?;
                    rows.extend(extra);
                }
            }
            return Some(rows);
        }
        let Template {
            body: template,
            args,
            ..
        } = self.template(body, env, 1)?;
        let param_sorts: Vec<u16> = args.iter().map(|a| self.sym_table.term_sort(a)).collect();
        let sk_sym = self
            .sym_table
            .intern_skolem(ty.clone(), param_sorts, positive, template);
        let sk_term = FoTerm::app(sk_sym, args.clone());
        let weight = sk_term.weight();
        env.push(Some(sk_term));
        let result = self.clausify_signed(body, positive, env, next);
        env.pop();
        let mut rows = result?;
        self.work.charge(rows.len().saturating_mul(weight))?;
        for (_, step) in &mut rows {
            let inner = step.clone();
            let args = args.clone();
            *step = Arc::new(if positive {
                CnfStep::ExistsRefuteSkolem {
                    sk_sym,
                    args,
                    inner,
                }
            } else {
                CnfStep::ForallProveSkolem {
                    sk_sym,
                    args,
                    inner,
                }
            });
        }
        Some(rows)
    }

    /// Detect Mizar-style definitional-equality equivalences under a positive `∀C:ty. body`:
    /// `G_1 => ... => G_k => ((C = t) <=> Φ(C))` (in any orientation of `=` and `<=>`) where `t`
    /// is an FO `App` term free of `C` (`Bound(0)`) and `Φ` is a complex/quantified formula.
    /// Emits direct DER-inlined forward clauses for `G_1(t) => ... => G_k(t) => Φ(t)` without
    /// Tseitin-renaming `Φ`, reconstructing `(t = t)` in 1 kernel `Refl` node!
    fn try_clausify_mizar_der_def<'t>(
        &mut self,
        var_ty: &CoreType,
        body: &'t CanonicalTerm<G>,
        binder_env: &mut Vec<Option<FoTerm>>,
        next_var: &mut u32,
    ) -> Option<Vec<SignedClause>> {
        let mut cur = body;
        let mut guards: Vec<&'t CanonicalTerm<G>> = Vec::new();
        while let CanonicalTerm::Imp(g, rest) = cur {
            if guards.len() >= 4 {
                return None;
            }
            guards.push(g.as_ref());
            cur = rest.as_ref();
        }
        let CanonicalTerm::Eq(CoreType::Prop, a, b) = cur else {
            return None;
        };
        let extract_eq_var0 = |side: &'t CanonicalTerm<G>| -> Option<&'t CanonicalTerm<G>> {
            let CanonicalTerm::Eq(eq_ty, l, r) = side else {
                return None;
            };
            if eq_ty != var_ty {
                return None;
            }
            if matches!(l.as_ref(), CanonicalTerm::Bound(0)) {
                Some(r.as_ref())
            } else if matches!(r.as_ref(), CanonicalTerm::Bound(0)) {
                Some(l.as_ref())
            } else {
                None
            }
        };
        let (def_rhs_canon, phi, eq_on_lhs) = if let Some(t) = extract_eq_var0(a) {
            (t, b.as_ref(), true)
        } else {
            let t = extract_eq_var0(b)?;
            (t, a.as_ref(), false)
        };
        if is_atomic_formula(phi)
            || !self.analysis.get(phi).quantified
            || self.analysis.get(phi).count(true) > 16
        {
            return None;
        }
        // A self-reference cannot define the quantified variable. Check just
        // that slot before lowering, including occurrences under inner binders.
        self.work.charge(self.analysis.get(def_rhs_canon).size)?;
        if !collect_free_slots(def_rhs_canon, 1, 0).is_empty() {
            return None;
        }
        binder_env.push(None);
        let def_term_opt = lower_typed_term(
            self.ref_ctx,
            def_rhs_canon,
            var_ty,
            binder_env,
            self.sym_table,
            self.type_cache,
            self.has_non_set_ho,
        );
        let Some(def_term) = def_term_opt else {
            binder_env.pop();
            return None;
        };
        if !matches!(def_term, FoTerm::App(_, _)) {
            binder_env.pop();
            return None;
        }
        let last_slot = binder_env.len() - 1;
        binder_env[last_slot] = Some(def_term.clone());
        let phi_clauses = self.clausify_signed(phi, true, binder_env, next_var);
        let mut acc = match phi_clauses {
            Some(cs) if !cs.is_empty() && cs.len() <= 16 => cs
                .into_iter()
                .map(|(lits, s_phi)| {
                    let wrapped = if eq_on_lhs {
                        Arc::new(CnfStep::IffRefuteFwd(Arc::new(CnfStep::Leaf), s_phi))
                    } else {
                        Arc::new(CnfStep::IffRefuteBwd(Arc::new(CnfStep::Leaf), s_phi))
                    };
                    (lits, wrapped)
                })
                .collect::<Vec<_>>(),
            _ => {
                binder_env.pop();
                return None;
            }
        };
        for &g in guards.iter().rev() {
            let Some(cg) = self.clausify_signed(g, false, binder_env, next_var) else {
                binder_env.pop();
                return None;
            };
            let Some(next_acc) = distribute_with(self.work, &cg, &acc, |sg, sr| {
                Arc::new(CnfStep::ImpRefute(sg, sr))
            }) else {
                binder_env.pop();
                return None;
            };
            if next_acc.len() > 24 {
                binder_env.pop();
                return None;
            }
            acc = next_acc;
        }
        binder_env.pop();
        self.work
            .charge(acc.len().saturating_mul(def_term.weight()))?;
        Some(
            acc.into_iter()
                .map(|(lits, inner)| {
                    (
                        lits,
                        Arc::new(CnfStep::ForallRefuteTerm {
                            term: def_term.clone(),
                            inner,
                        }),
                    )
                })
                .collect(),
        )
    }
}
