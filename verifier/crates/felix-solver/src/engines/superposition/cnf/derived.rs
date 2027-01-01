//! Derive first-order union and singleton inputs from matching axioms.
use super::*;
fn match_binary_app<G>(
    term: &CanonicalTerm<G>,
) -> Option<(&CanonicalTerm<G>, &CanonicalTerm<G>, &CanonicalTerm<G>)> {
    let CanonicalTerm::App(fa, b) = term else {
        return None;
    };
    let CanonicalTerm::App(f, a) = fa.as_ref() else {
        return None;
    };
    if matches!(
        f.as_ref(),
        CanonicalTerm::Global(_) | CanonicalTerm::Intrinsic(_)
    ) {
        Some((f.as_ref(), a.as_ref(), b.as_ref()))
    } else {
        None
    }
}

fn match_unary_app<G>(term: &CanonicalTerm<G>) -> Option<(&CanonicalTerm<G>, &CanonicalTerm<G>)> {
    let CanonicalTerm::App(f, a) = term else {
        return None;
    };
    if matches!(
        f.as_ref(),
        CanonicalTerm::Global(_) | CanonicalTerm::Intrinsic(_)
    ) {
        Some((f.as_ref(), a.as_ref()))
    } else {
        None
    }
}

pub(super) fn emit_derived_binary_union_clauses<G: Clone + Ord>(
    premises: &[SolverPremise<'_, G>],
    binder_depth: usize,
    tier2: bool,
    sym_table: &mut SymTable<G>,
    out: &mut Vec<RawInputClause>,
) {
    struct UnionAx<G> {
        prem_ix: usize,
        mem_head: CanonicalTerm<G>,
        unions_head: CanonicalTerm<G>,
        flipped: bool,
        elem_first: bool,
        and_swapped: bool,
        and_classical: bool,
    }
    struct PairAx<G> {
        prem_ix: usize,
        mem_head: CanonicalTerm<G>,
        pairset_head: CanonicalTerm<G>,
        flipped: bool,
        arg_order: [u8; 3],
        eq0_swapped: bool,
        eq1_swapped: bool,
        or_classical: bool,
    }
    struct EmptyAx<G> {
        prem_ix: usize,
        mem_head: CanonicalTerm<G>,
        empty_head: CanonicalTerm<G>,
        kind: EmptyAxKind,
    }

    let mut union_ax: Option<UnionAx<G>> = None;
    let mut pair_ax: Option<PairAx<G>> = None;
    let mut empty_ax: Option<EmptyAx<G>> = None;

    for (ix, prem) in premises.iter().enumerate() {
        let t = prem.fact.term();
        // Check 2-binder `unions` axiom:
        // `∀X0:Set. ∀X1:Set. in(elem, unions(set)) =_Prop ∃Y:Set. (in(Y, set) ∧ in(elem, Y))`
        if union_ax.is_none() {
            if let CanonicalTerm::Forall(CoreType::Set, b1) = t {
                if let CanonicalTerm::Forall(CoreType::Set, b2) = b1.as_ref() {
                    if let CanonicalTerm::Eq(CoreType::Prop, l, r) = b2.as_ref() {
                        for (lhs, rhs, flipped) in [
                            (l.as_ref(), r.as_ref(), false),
                            (r.as_ref(), l.as_ref(), true),
                        ] {
                            let Some((mem_h, elem_t, uni_t)) = match_binary_app(lhs) else {
                                continue;
                            };
                            let Some((uni_h, set_t)) = match_unary_app(uni_t) else {
                                continue;
                            };
                            let elem_first = match (elem_t, set_t) {
                                (CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)) => true,
                                (CanonicalTerm::Bound(0), CanonicalTerm::Bound(1)) => false,
                                _ => continue,
                            };
                            let CanonicalTerm::Exists(CoreType::Set, ex_b) = rhs else {
                                continue;
                            };
                            let (and_classical, c0, c1) = match ex_b.as_ref() {
                                CanonicalTerm::And(a, b) => (false, a.as_ref(), b.as_ref()),
                                CanonicalTerm::Imp(inner, bot0)
                                    if matches!(bot0.as_ref(), CanonicalTerm::Falsum) =>
                                {
                                    let CanonicalTerm::Imp(a, inner_r) = inner.as_ref() else {
                                        continue;
                                    };
                                    let CanonicalTerm::Imp(b, bot1) = inner_r.as_ref() else {
                                        continue;
                                    };
                                    if !matches!(bot1.as_ref(), CanonicalTerm::Falsum) {
                                        continue;
                                    }
                                    (true, a.as_ref(), b.as_ref())
                                }
                                _ => continue,
                            };
                            let elem_s = if elem_first { 2usize } else { 1usize };
                            let set_s = if elem_first { 1usize } else { 2usize };
                            let is_y_in_set = |c: &CanonicalTerm<G>| {
                                match_binary_app(c).is_some_and(|(mh, a, b)| {
                                    mh == mem_h
                                        && *a == CanonicalTerm::Bound(0)
                                        && *b == CanonicalTerm::Bound(set_s)
                                })
                            };
                            let is_elem_in_y = |c: &CanonicalTerm<G>| {
                                match_binary_app(c).is_some_and(|(mh, a, b)| {
                                    mh == mem_h
                                        && *a == CanonicalTerm::Bound(elem_s)
                                        && *b == CanonicalTerm::Bound(0)
                                })
                            };
                            let and_swapped = if is_y_in_set(c0) && is_elem_in_y(c1) {
                                false
                            } else if is_elem_in_y(c0) && is_y_in_set(c1) {
                                true
                            } else {
                                continue;
                            };
                            union_ax = Some(UnionAx {
                                prem_ix: ix,
                                mem_head: mem_h.clone(),
                                unions_head: uni_h.clone(),
                                flipped,
                                elem_first,
                                and_swapped,
                                and_classical,
                            });
                            break;
                        }
                    }
                }
            }
        }
        // Check 3-binder `pairset` axiom:
        // `∀X0:Set. ∀X1:Set. ∀X2:Set. in(elem, pairset(a, b)) =_Prop (elem = a ∨ elem = b)`
        if pair_ax.is_none() {
            if let CanonicalTerm::Forall(CoreType::Set, b1) = t {
                if let CanonicalTerm::Forall(CoreType::Set, b2) = b1.as_ref() {
                    if let CanonicalTerm::Forall(CoreType::Set, b3) = b2.as_ref() {
                        if let CanonicalTerm::Eq(CoreType::Prop, l, r) = b3.as_ref() {
                            for (lhs, rhs, flipped) in [
                                (l.as_ref(), r.as_ref(), false),
                                (r.as_ref(), l.as_ref(), true),
                            ] {
                                let Some((mem_h, elem_t, pair_t)) = match_binary_app(lhs) else {
                                    continue;
                                };
                                let Some((pair_h, pa_t, pb_t)) = match_binary_app(pair_t) else {
                                    continue;
                                };
                                let (
                                    CanonicalTerm::Bound(ea),
                                    CanonicalTerm::Bound(aa),
                                    CanonicalTerm::Bound(ba),
                                ) = (elem_t, pa_t, pb_t)
                                else {
                                    continue;
                                };
                                if *ea >= 3
                                    || *aa >= 3
                                    || *ba >= 3
                                    || ea == aa
                                    || ea == ba
                                    || aa == ba
                                {
                                    continue;
                                }
                                let (or_classical, d0, d1) = match rhs {
                                    CanonicalTerm::Or(a, b) => (false, a.as_ref(), b.as_ref()),
                                    CanonicalTerm::Imp(ant, b) => {
                                        let CanonicalTerm::Imp(a, bot) = ant.as_ref() else {
                                            continue;
                                        };
                                        if !matches!(bot.as_ref(), CanonicalTerm::Falsum) {
                                            continue;
                                        }
                                        (true, a.as_ref(), b.as_ref())
                                    }
                                    _ => continue,
                                };
                                let (
                                    CanonicalTerm::Eq(CoreType::Set, e0l, e0r),
                                    CanonicalTerm::Eq(CoreType::Set, e1l, e1r),
                                ) = (d0, d1)
                                else {
                                    continue;
                                };
                                let eq0_swapped = if e0l.as_ref() == elem_t && e0r.as_ref() == pa_t
                                {
                                    false
                                } else if e0l.as_ref() == pa_t && e0r.as_ref() == elem_t {
                                    true
                                } else {
                                    continue;
                                };
                                let eq1_swapped = if e1l.as_ref() == elem_t && e1r.as_ref() == pb_t
                                {
                                    false
                                } else if e1l.as_ref() == pb_t && e1r.as_ref() == elem_t {
                                    true
                                } else {
                                    continue;
                                };
                                // Binder slot index (`0` = outermost `Bound(2)`, `2` = innermost `Bound(0)`).
                                let arg_order = [(2 - *aa) as u8, (2 - *ba) as u8, (2 - *ea) as u8];
                                pair_ax = Some(PairAx {
                                    prem_ix: ix,
                                    mem_head: mem_h.clone(),
                                    pairset_head: pair_h.clone(),
                                    flipped,
                                    arg_order,
                                    eq0_swapped,
                                    eq1_swapped,
                                    or_classical,
                                });
                                break;
                            }
                        }
                    }
                }
            }
        }
        // Check 1-binder `empty` axiom: `∀X0:Set. ¬in(X0, empty)` or `∀X0:Set. in(X0, empty) → ⊥`
        if tier2 && empty_ax.is_none() {
            if let CanonicalTerm::Forall(CoreType::Set, body) = t {
                let (inner, kind) = match body.as_ref() {
                    CanonicalTerm::Not(a) => (Some(a.as_ref()), EmptyAxKind::Not),
                    CanonicalTerm::Imp(a, bot) if matches!(bot.as_ref(), CanonicalTerm::Falsum) => {
                        (Some(a.as_ref()), EmptyAxKind::ImpFalsum)
                    }
                    _ => (None, EmptyAxKind::Not),
                };
                if let Some(atom) = inner {
                    if let Some((mem_h, elem_t, emp_t)) = match_binary_app(atom) {
                        if matches!(elem_t, CanonicalTerm::Bound(0))
                            && matches!(
                                emp_t,
                                CanonicalTerm::Global(_) | CanonicalTerm::Intrinsic(_)
                            )
                        {
                            empty_ax = Some(EmptyAx {
                                prem_ix: ix,
                                mem_head: mem_h.clone(),
                                empty_head: emp_t.clone(),
                                kind,
                            });
                        }
                    }
                }
            }
        }
        if union_ax.is_some() && pair_ax.is_some() && (!tier2 || empty_ax.is_some()) {
            break;
        }
    }

    let (Some(u), Some(p)) = (union_ax, pair_ax) else {
        return;
    };
    if u.mem_head != p.mem_head {
        return;
    }

    let shift_h = |h: CanonicalTerm<G>| {
        if binder_depth == 0 {
            h
        } else {
            felix_core::shift_canonical(binder_depth, 0, &h)
        }
    };
    let unions_sym = sym_table.intern(shift_h(u.unions_head), 1);
    let pairset_sym = sym_table.intern(shift_h(p.pairset_head), 2);

    // Only emit derived `in(X, unions(pairset(A, B)))` bridge clauses when the problem
    // actually forms `unions(pairset(_, _))` somewhere in its clauses!
    fn term_has_uni_pair(t: &FoTerm, u_sym: SymId, p_sym: SymId) -> bool {
        match t {
            FoTerm::Var(_) => false,
            FoTerm::App(sym, args) => {
                if *sym == u_sym
                    && args.len() == 1
                    && matches!(&args[0], FoTerm::App(s2, a2) if *s2 == p_sym && a2.len() == 2)
                {
                    return true;
                }
                args.iter().any(|a| term_has_uni_pair(a, u_sym, p_sym))
            }
        }
    }
    let uses_uni_pair = out.iter().any(|c| {
        c.lits.iter().any(|l| match &l.atom {
            FoAtom::Pred(_, args) => args
                .iter()
                .any(|a| term_has_uni_pair(a, unions_sym, pairset_sym)),
            FoAtom::Eq(a, b) => {
                term_has_uni_pair(a, unions_sym, pairset_sym)
                    || term_has_uni_pair(b, unions_sym, pairset_sym)
            }
        })
    });
    if !uses_uni_pair {
        return;
    }

    let mem_sym = sym_table.intern(shift_h(u.mem_head.clone()), 2);

    let va = FoTerm::Var(VarId(0));
    let vb = FoTerm::Var(VarId(1));
    let vx = FoTerm::Var(VarId(2));
    let uni_ab = FoTerm::app(
        unions_sym,
        [FoTerm::app(pairset_sym, [va.clone(), vb.clone()])],
    );

    let base_spec = BinaryUnionSpec {
        union_prem: u.prem_ix,
        pair_prem: p.prem_ix,
        unions_sym,
        pairset_sym,
        union_flipped: u.flipped,
        union_elem_first: u.elem_first,
        union_and_swapped: u.and_swapped,
        union_and_classical: u.and_classical,
        pair_flipped: p.flipped,
        pair_arg_order: p.arg_order,
        pair_eq0_swapped: p.eq0_swapped,
        pair_eq1_swapped: p.eq1_swapped,
        pair_or_classical: p.or_classical,
        dir: BinaryUnionDir::Elim,
    };
    let root_src = InputSource::Premise(u.prem_ix);
    let leaf_step = Arc::new(CnfStep::Leaf);

    // 1. Elim: `¬in(X, unions(pairset(A, B))) ∨ in(X, A) ∨ in(X, B)`
    out.push(RawInputClause {
        lits: vec![
            FoLit {
                positive: false,
                atom: FoAtom::pred(mem_sym, [vx.clone(), uni_ab.clone()]),
            },
            FoLit {
                positive: true,
                atom: FoAtom::pred(mem_sym, [vx.clone(), va.clone()]),
            },
            FoLit {
                positive: true,
                atom: FoAtom::pred(mem_sym, [vx.clone(), vb.clone()]),
            },
        ],
        meta: InputClauseMeta {
            source: InputSource::DerivedBinaryUnion(BinaryUnionSpec {
                dir: BinaryUnionDir::Elim,
                ..base_spec
            }),
            root_source: root_src,
            step: leaf_step.clone(),
            is_conjecture: false,
        },
    });
    // 2. IntroLeft: `¬in(X, A) ∨ in(X, unions(pairset(A, B)))`
    out.push(RawInputClause {
        lits: vec![
            FoLit {
                positive: false,
                atom: FoAtom::pred(mem_sym, [vx.clone(), va]),
            },
            FoLit {
                positive: true,
                atom: FoAtom::pred(mem_sym, [vx.clone(), uni_ab.clone()]),
            },
        ],
        meta: InputClauseMeta {
            source: InputSource::DerivedBinaryUnion(BinaryUnionSpec {
                dir: BinaryUnionDir::IntroLeft,
                ..base_spec
            }),
            root_source: root_src,
            step: leaf_step.clone(),
            is_conjecture: false,
        },
    });
    // 3. IntroRight: `¬in(X, B) ∨ in(X, unions(pairset(A, B)))`
    out.push(RawInputClause {
        lits: vec![
            FoLit {
                positive: false,
                atom: FoAtom::pred(mem_sym, [vx.clone(), vb]),
            },
            FoLit {
                positive: true,
                atom: FoAtom::pred(mem_sym, [vx, uni_ab]),
            },
        ],
        meta: InputClauseMeta {
            source: InputSource::DerivedBinaryUnion(BinaryUnionSpec {
                dir: BinaryUnionDir::IntroRight,
                ..base_spec
            }),
            root_source: root_src,
            step: leaf_step.clone(),
            is_conjecture: false,
        },
    });

    // 4. Tier-2 Derived Singleton Lemma:
    //    If `empty_ax` matches `mem_head` and `unions(pairset(pairset(A, A), empty))`
    //    (or `empty` on left) occurs in the clauses, emit Skolem-free:
    //      - `¬in(X, unions(pairset(pairset(A, A), empty))) ∨ X = A`
    //      - `+in(A, unions(pairset(pairset(A, A), empty)))`
    if tier2 {
        if let Some(emp) = empty_ax {
            if emp.mem_head == u.mem_head {
                let empty_sym = sym_table.intern(shift_h(emp.empty_head), 0);
                fn find_singleton_orient(
                    t: &FoTerm,
                    u_sym: SymId,
                    p_sym: SymId,
                    e_sym: SymId,
                    saw_right: &mut bool,
                    saw_left: &mut bool,
                ) {
                    if let FoTerm::App(sym, args) = t {
                        if *sym == u_sym && args.len() == 1 {
                            if let FoTerm::App(s2, a2) = &args[0] {
                                if *s2 == p_sym && a2.len() == 2 {
                                    let is_pair_same = |x: &FoTerm| matches!(x, FoTerm::App(sp, ap) if *sp == p_sym && ap.len() == 2 && ap[0] == ap[1]);
                                    let is_emp = |x: &FoTerm| matches!(x, FoTerm::App(se, ae) if *se == e_sym && ae.is_empty());
                                    if is_pair_same(&a2[0]) && is_emp(&a2[1]) {
                                        *saw_right = true;
                                    } else if is_emp(&a2[0]) && is_pair_same(&a2[1]) {
                                        *saw_left = true;
                                    }
                                }
                            }
                        }
                        for a in args {
                            find_singleton_orient(a, u_sym, p_sym, e_sym, saw_right, saw_left);
                        }
                    }
                }
                let mut saw_right = false;
                let mut saw_left = false;
                for c in out.iter() {
                    for l in &c.lits {
                        match &l.atom {
                            FoAtom::Pred(_, args) => {
                                for a in args {
                                    find_singleton_orient(
                                        a,
                                        unions_sym,
                                        pairset_sym,
                                        empty_sym,
                                        &mut saw_right,
                                        &mut saw_left,
                                    );
                                }
                            }
                            FoAtom::Eq(a, b) => {
                                find_singleton_orient(
                                    a,
                                    unions_sym,
                                    pairset_sym,
                                    empty_sym,
                                    &mut saw_right,
                                    &mut saw_left,
                                );
                                find_singleton_orient(
                                    b,
                                    unions_sym,
                                    pairset_sym,
                                    empty_sym,
                                    &mut saw_right,
                                    &mut saw_left,
                                );
                            }
                        }
                    }
                }
                for (enabled, empty_on_left) in [(saw_right, false), (saw_left, true)] {
                    if !enabled {
                        continue;
                    }
                    let va0 = FoTerm::Var(VarId(0));
                    let vx1 = FoTerm::Var(VarId(1));
                    let pair_aa = FoTerm::app(pairset_sym, [va0.clone(), va0.clone()]);
                    let emp_t = FoTerm::constant(empty_sym);
                    let outer_pair = if empty_on_left {
                        FoTerm::app(pairset_sym, [emp_t, pair_aa])
                    } else {
                        FoTerm::app(pairset_sym, [pair_aa, emp_t])
                    };
                    let sing_a = FoTerm::app(unions_sym, [outer_pair]);
                    let sspec = SingletonSpec {
                        union_prem: u.prem_ix,
                        pair_prem: p.prem_ix,
                        empty_prem: emp.prem_ix,
                        unions_sym,
                        pairset_sym,
                        empty_sym,
                        empty_on_left,
                        empty_kind: emp.kind,
                        union_flipped: u.flipped,
                        union_elem_first: u.elem_first,
                        union_and_swapped: u.and_swapped,
                        union_and_classical: u.and_classical,
                        pair_flipped: p.flipped,
                        pair_arg_order: p.arg_order,
                        pair_eq0_swapped: p.eq0_swapped,
                        pair_eq1_swapped: p.eq1_swapped,
                        pair_or_classical: p.or_classical,
                        dir: SingletonDir::Elim,
                    };
                    // Elim: `¬in(X, unions(pairset(pairset(A, A), empty))) ∨ X = A`
                    out.push(RawInputClause {
                        lits: vec![
                            FoLit {
                                positive: false,
                                atom: FoAtom::pred(mem_sym, [vx1.clone(), sing_a.clone()]),
                            },
                            FoLit {
                                positive: true,
                                atom: FoAtom::Eq(vx1, va0.clone()),
                            },
                        ],
                        meta: InputClauseMeta {
                            source: InputSource::DerivedSingleton(SingletonSpec {
                                dir: SingletonDir::Elim,
                                ..sspec
                            }),
                            root_source: root_src,
                            step: leaf_step.clone(),
                            is_conjecture: false,
                        },
                    });
                    // Intro: `+in(A, unions(pairset(pairset(A, A), empty)))`
                    out.push(RawInputClause {
                        lits: vec![FoLit {
                            positive: true,
                            atom: FoAtom::pred(mem_sym, [va0, sing_a]),
                        }],
                        meta: InputClauseMeta {
                            source: InputSource::DerivedSingleton(SingletonSpec {
                                dir: SingletonDir::Intro,
                                ..sspec
                            }),
                            root_source: root_src,
                            step: leaf_step.clone(),
                            is_conjecture: false,
                        },
                    });
                }
            }
        }
    }
}
