//! Pre-CNF Quantifier-Free Propositional + EUF Tautology Premise Filter.
//!
//! Many automated exports from proof assistants (especially Metamath `set.mm` Hilbert rules
//! like `asyl221anc`, `ampbid`, `aeqtri`, `af1oeq123d`, plus equality congruence axioms across
//! HOL/Isabelle/Coq) supply dozens of universally quantified classical + equality tautologies
//! as input premises. Because Tseitin renaming splits large tautologies into non-tautological
//! clauses full of bare `$o` variables (`PropTrue(X)`), they both falsely trigger FOOL mode
//! and flood saturation with useless resolvents.
//!
//! Dropping a closed premise `∀x̄. φ(x̄)` whose negation `¬φ(c̄)` is unsatisfiable in
//! Propositional + Ground EUF (`CdclSolver` + congruence closure over `CanonicalTerm::App`)
//! is 100% sound (strictly narrows premises), 100% refutationally complete (`felix-kernel`
//! and superposition natively entail every classical + EUF validity), and requires zero TCB
//! changes.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::Arc;

use felix_core::{CanonicalTerm, CoreType};

use crate::engines::superposition::avatar::{lit_neg, make_lit, CdclSolver, SatClauseProof};
use crate::engines::superposition::term::ClauseId;

const MAX_SCAN_NODES: usize = 256;
const MAX_TAUT_VARS: usize = 64;
const MAX_TAUT_CLAUSES: usize = 256;
const MAX_EUF_NODES: usize = 192;
const MAX_CONFLICTS: usize = 64;

fn scan_qf<'a, G: Ord>(
    term: &'a CanonicalTerm<G>,
    in_prop: bool,
    pol: u8,
    has_prop_binder: bool,
    has_eq: &mut bool,
    has_const_bool: &mut bool,
    has_bipolar_atom: &mut bool,
    saw_quantifier: &mut bool,
    seen_atoms: &mut BTreeMap<&'a CanonicalTerm<G>, u8>,
    nodes: &mut usize,
) -> bool {
    *nodes += 1;
    if *nodes > MAX_SCAN_NODES {
        return false;
    }
    let flip_pol = |p: u8| match p {
        1 => 2,
        2 => 1,
        _ => 3,
    };
    let track_atom = |atom: &'a CanonicalTerm<G>,
                      pol: u8,
                      has_eq: bool,
                      has_const_bool: bool,
                      has_bipolar_atom: &mut bool,
                      seen_atoms: &mut BTreeMap<&'a CanonicalTerm<G>, u8>| {
        if in_prop && !has_prop_binder && !has_eq && !has_const_bool && !*has_bipolar_atom {
            match seen_atoms.get_mut(&atom) {
                Some(prev) => {
                    *prev |= pol;
                    if *prev == 3 {
                        *has_bipolar_atom = true;
                    }
                }
                None => {
                    seen_atoms.insert(atom, pol);
                }
            }
        }
    };
    match term {
        CanonicalTerm::Forall(_, _) | CanonicalTerm::Exists(_, _) => {
            *saw_quantifier = true;
            false
        }
        CanonicalTerm::Truth | CanonicalTerm::Falsum => {
            if in_prop {
                *has_const_bool = true;
            }
            true
        }
        CanonicalTerm::Not(a) => scan_qf(
            a,
            in_prop,
            flip_pol(pol),
            has_prop_binder,
            has_eq,
            has_const_bool,
            has_bipolar_atom,
            saw_quantifier,
            seen_atoms,
            nodes,
        ),
        CanonicalTerm::And(a, b) | CanonicalTerm::Or(a, b) => {
            scan_qf(
                a,
                in_prop,
                pol,
                has_prop_binder,
                has_eq,
                has_const_bool,
                has_bipolar_atom,
                saw_quantifier,
                seen_atoms,
                nodes,
            ) && scan_qf(
                b,
                in_prop,
                pol,
                has_prop_binder,
                has_eq,
                has_const_bool,
                has_bipolar_atom,
                saw_quantifier,
                seen_atoms,
                nodes,
            )
        }
        CanonicalTerm::Imp(a, b) => {
            scan_qf(
                a,
                in_prop,
                flip_pol(pol),
                has_prop_binder,
                has_eq,
                has_const_bool,
                has_bipolar_atom,
                saw_quantifier,
                seen_atoms,
                nodes,
            ) && scan_qf(
                b,
                in_prop,
                pol,
                has_prop_binder,
                has_eq,
                has_const_bool,
                has_bipolar_atom,
                saw_quantifier,
                seen_atoms,
                nodes,
            )
        }
        CanonicalTerm::Eq(CoreType::Prop, a, b) => {
            scan_qf(
                a,
                in_prop,
                3,
                has_prop_binder,
                has_eq,
                has_const_bool,
                has_bipolar_atom,
                saw_quantifier,
                seen_atoms,
                nodes,
            ) && scan_qf(
                b,
                in_prop,
                3,
                has_prop_binder,
                has_eq,
                has_const_bool,
                has_bipolar_atom,
                saw_quantifier,
                seen_atoms,
                nodes,
            )
        }
        CanonicalTerm::Eq(_, a, b) => {
            *has_eq = true;
            scan_qf(
                a,
                false,
                pol,
                has_prop_binder,
                has_eq,
                has_const_bool,
                has_bipolar_atom,
                saw_quantifier,
                seen_atoms,
                nodes,
            ) && scan_qf(
                b,
                false,
                pol,
                has_prop_binder,
                has_eq,
                has_const_bool,
                has_bipolar_atom,
                saw_quantifier,
                seen_atoms,
                nodes,
            )
        }
        CanonicalTerm::App(a, b) => {
            track_atom(
                term,
                pol,
                *has_eq,
                *has_const_bool,
                has_bipolar_atom,
                seen_atoms,
            );
            scan_qf(
                a,
                false,
                pol,
                has_prop_binder,
                has_eq,
                has_const_bool,
                has_bipolar_atom,
                saw_quantifier,
                seen_atoms,
                nodes,
            ) && scan_qf(
                b,
                false,
                pol,
                has_prop_binder,
                has_eq,
                has_const_bool,
                has_bipolar_atom,
                saw_quantifier,
                seen_atoms,
                nodes,
            )
        }
        CanonicalTerm::Lam(_, b) => scan_qf(
            b,
            false,
            pol,
            has_prop_binder,
            has_eq,
            has_const_bool,
            has_bipolar_atom,
            saw_quantifier,
            seen_atoms,
            nodes,
        ),
        CanonicalTerm::Bound(_)
        | CanonicalTerm::Global(_)
        | CanonicalTerm::Intrinsic(_)
        | CanonicalTerm::OpaqueInteger(_)
        | CanonicalTerm::LogicalSelect(_) => {
            track_atom(
                term,
                pol,
                *has_eq,
                *has_const_bool,
                has_bipolar_atom,
                seen_atoms,
            );
            true
        }
    }
}

/// Returns `(is_tautology, work_units)` where `is_tautology` is `true` iff `formula` is provably
/// a universally quantified (or ground) quantifier-free classical + EUF validity (`∀x̄. φ(x̄)`
/// with `¬φ(c̄)` UNSAT under CDCL + congruence closure). `work_units` bounds the effort spent
/// so callers can bill `BudgetTracker`.
pub(crate) fn is_qf_euf_tautology_with_work<G: Clone + Ord>(
    formula: &CanonicalTerm<G>,
) -> (bool, usize) {
    is_qf_euf_tautology_depth(formula, 8, false)
}

fn is_qf_euf_tautology_depth<G: Clone + Ord>(
    formula: &CanonicalTerm<G>,
    conj_depth: u8,
    inherited_prop_binder: bool,
) -> (bool, usize) {
    let mut cur = formula;
    let mut n_binders = 0usize;
    let mut has_prop_binder = inherited_prop_binder;
    while let CanonicalTerm::Forall(ty, body) = cur {
        n_binders += 1;
        if *ty == CoreType::Prop {
            has_prop_binder = true;
        }
        cur = body.as_ref();
    }
    match cur {
        CanonicalTerm::Truth => return (true, 1 + n_binders),
        CanonicalTerm::Eq(ty, l, r) if *ty != CoreType::Prop => {
            if Arc::ptr_eq(l, r) {
                return (true, 1 + n_binders);
            }
        }
        CanonicalTerm::Imp(_, _)
        | CanonicalTerm::Or(_, _)
        | CanonicalTerm::Not(_)
        | CanonicalTerm::And(_, _)
        | CanonicalTerm::Eq(CoreType::Prop, _, _) => {}
        _ => return (false, 1 + n_binders),
    }
    let mut has_eq = false;
    let mut has_const_bool = false;
    let mut has_bipolar_atom = false;
    let mut saw_quantifier = false;
    let mut seen_atoms = BTreeMap::new();
    let mut nodes = 0usize;
    if !scan_qf(
        cur,
        true,
        1,
        has_prop_binder,
        &mut has_eq,
        &mut has_const_bool,
        &mut has_bipolar_atom,
        &mut saw_quantifier,
        &mut seen_atoms,
        &mut nodes,
    ) {
        if conj_depth > 0 && matches!(cur, CanonicalTerm::And(_, _)) {
            let mut leaves = Vec::new();
            let mut stack = vec![cur];
            let mut ok_flat = true;
            while let Some(node) = stack.pop() {
                if let CanonicalTerm::And(a, b) = node {
                    if leaves.len() + stack.len() + 2 > 16 {
                        ok_flat = false;
                        break;
                    }
                    stack.push(b.as_ref());
                    stack.push(a.as_ref());
                } else {
                    leaves.push(node);
                }
            }
            if ok_flat && leaves.len() >= 2 {
                let mut total_ops = 1 + n_binders + nodes;
                let mut all_taut = true;
                for leaf in leaves {
                    let (t, ops) =
                        is_qf_euf_tautology_depth(leaf, conj_depth - 1, has_prop_binder);
                    total_ops = total_ops.saturating_add(ops);
                    if !t || total_ops > 2048 {
                        all_taut = false;
                        break;
                    }
                }
                if all_taut {
                    return (true, total_ops);
                }
                return (false, total_ops);
            }
        }
        // Hoist interleaved positive `Forall`s past positive `Imp(guard, _)` antecedents
        // (`∀x. g(x) ⇒ ∀y. g(y) ⇒ φ(x, y)` ≡ `∀x. ∀y. g(x) ⇒ g(y) ⇒ φ(x, y)` since `y ∉ FV(g(x))`),
        // shifting each guard into the common inner binder depth! Also splits `And` under guards.
        if saw_quantifier && matches!(cur, CanonicalTerm::Imp(_, _)) {
            let mut guards: Vec<(&CanonicalTerm<G>, usize)> = Vec::new();
            let mut inner_binders = 0usize;
            let mut inner_prop = has_prop_binder;
            let mut node = cur;
            while inner_binders < 32 && guards.len() < 32 {
                match node {
                    CanonicalTerm::Forall(ty, body) => {
                        inner_binders += 1;
                        if *ty == CoreType::Prop {
                            inner_prop = true;
                        }
                        node = body.as_ref();
                    }
                    CanonicalTerm::Imp(ant, rest) => {
                        guards.push((ant.as_ref(), inner_binders));
                        node = rest.as_ref();
                    }
                    _ => break,
                }
            }
            if inner_binders > 0 || (conj_depth > 0 && matches!(node, CanonicalTerm::And(_, _))) {
                let shifted_guards: Vec<CanonicalTerm<G>> = guards
                    .iter()
                    .map(|&(g, gd)| {
                        let shift = inner_binders - gd;
                        if shift == 0 {
                            g.clone()
                        } else {
                            felix_core::shift_canonical(shift, 0, g)
                        }
                    })
                    .collect();
                let wrap_guards = |body: CanonicalTerm<G>| {
                    let mut acc = body;
                    for g in shifted_guards.iter().rev() {
                        acc = CanonicalTerm::Imp(Arc::new(g.clone()), Arc::new(acc));
                    }
                    acc
                };
                if conj_depth > 0 && matches!(node, CanonicalTerm::And(_, _)) {
                    let mut leaves = Vec::new();
                    let mut stack = vec![node];
                    let mut ok_flat = true;
                    while let Some(n_it) = stack.pop() {
                        if let CanonicalTerm::And(a, b) = n_it {
                            if leaves.len() + stack.len() + 2 > 16 {
                                ok_flat = false;
                                break;
                            }
                            stack.push(b.as_ref());
                            stack.push(a.as_ref());
                        } else {
                            leaves.push(n_it);
                        }
                    }
                    if ok_flat && leaves.len() >= 2 {
                        let mut total_ops = 1 + n_binders + nodes + shifted_guards.len();
                        let mut all_taut = true;
                        for leaf in leaves {
                            let wrapped = wrap_guards(leaf.clone());
                            let (t, ops) =
                                is_qf_euf_tautology_depth(&wrapped, conj_depth - 1, inner_prop);
                            total_ops = total_ops.saturating_add(ops);
                            if !t || total_ops > 2048 {
                                all_taut = false;
                                break;
                            }
                        }
                        if all_taut {
                            return (true, total_ops);
                        }
                    }
                } else if inner_binders > 0 {
                    let hoisted = wrap_guards(node.clone());
                    let (t, ops) = is_qf_euf_tautology_depth(
                        &hoisted,
                        conj_depth.saturating_sub(1),
                        inner_prop,
                    );
                    if t {
                        return (true, 1 + n_binders + nodes + ops);
                    }
                }
            }
        }
        if saw_quantifier {
            if let Some((is_qtaut, q_ops)) = check_quantified_fol_tautology(cur) {
                return (is_qtaut, 1 + nodes + q_ops);
            }
        }
        return (false, 1 + nodes);
    }
    if let CanonicalTerm::Eq(ty, l, r) = cur {
        if *ty != CoreType::Prop {
            return (l == r, 1 + nodes);
        }
    }
    if !has_prop_binder && !has_eq && !has_const_bool && !has_bipolar_atom {
        return (false, 1 + nodes);
    }

    let mut enc = Encoder::<G>::new();
    let Some(root_lit) = enc.encode(cur) else {
        return (false, 1 + nodes);
    };
    let Some(root_lit) = root_lit else {
        // Constant `Truth`!
        return (true, 1 + nodes);
    };
    // Assert `¬cur` by adding unit clause `[lit_neg(root_lit)]`.
    enc.clauses.push(vec![lit_neg(root_lit)]);

    let mut solver = CdclSolver::new(enc.num_vars);
    let dummy = SatClauseProof::Input(ClauseId(0));
    for cl in enc.clauses {
        if solver.add_clause_level0(cl, dummy.clone()).is_err() {
            return (true, 32 + nodes);
        }
    }

    // Build compact EUF node table when equality atoms or compound-predicate Prop equivalences exist.
    let need_euf = !enc.eq_atoms.is_empty()
        || (!enc.prop_eq_atoms.is_empty()
            && enc
                .pred_atoms
                .iter()
                .any(|(_, p)| matches!(p, CanonicalTerm::App(_, _))));
    let euf_tpl = if need_euf {
        EufDag::build(&enc.eq_atoms, &enc.prop_eq_atoms, &enc.pred_atoms)
    } else {
        None
    };

    let base_ops = 32 + nodes;
    let mut conflicts = 0usize;
    loop {
        if let Some(mut confl) = solver.propagate() {
            loop {
                conflicts += 1;
                if conflicts > MAX_CONFLICTS {
                    return (false, base_ops + conflicts * 32);
                }
                if solver.decision_level() == 0 {
                    return (true, base_ops + conflicts * 32);
                }
                let (learned, bt_level, chain) = solver.analyze_conflict(confl, false);
                solver.backtrack(bt_level);
                solver.add_learned_and_enqueue(learned, chain);
                match solver.propagate() {
                    Some(next) => confl = next,
                    None => break,
                }
            }
        }

        let next_dec = solver.pick_branch_lit();
        if next_dec.is_none() || solver.decision_level() == 0 {
            if let Some(ref dag) = euf_tpl {
                if let Some(euf_clause) = dag.find_conflict(&solver) {
                    let confl = solver.add_euf_conflict_clause(euf_clause, ClauseId(0));
                    if solver.decision_level() == 0 {
                        return (true, base_ops + conflicts * 32);
                    }
                    conflicts += 1;
                    if conflicts > MAX_CONFLICTS {
                        return (false, base_ops + conflicts * 32);
                    }
                    let (learned, bt_level, chain) = solver.analyze_conflict(confl, false);
                    solver.backtrack(bt_level);
                    solver.add_learned_and_enqueue(learned, chain);
                    continue;
                }
            }
        }

        let Some(dec_lit) = next_dec else {
            // Complete EUF-consistent countermodel found -> NOT a tautology!
            return (false, base_ops + conflicts * 32);
        };
        solver.new_decision_level();
        let ok = solver.enqueue(dec_lit, None);
        debug_assert!(ok);
    }
}

const MAX_Q_NORM_OPS: usize = 192;

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum QNorm<G: Ord> {
    Truth,
    Falsum,
    Atom(bool, CanonicalTerm<G>),
    And(Vec<QNorm<G>>),
    Or(Vec<QNorm<G>>),
    Forall(CoreType, Box<QNorm<G>>),
    Exists(CoreType, Box<QNorm<G>>),
}

fn unshift_qterm<G: Clone>(
    term: &CanonicalTerm<G>,
    cutoff: usize,
    ops: &mut usize,
) -> Option<CanonicalTerm<G>> {
    let mut exhausted = false;
    let res = crate::dag::scoped_replace(term, cutoff, |node, d| {
        *ops = ops.saturating_add(1);
        if *ops > MAX_Q_NORM_OPS {
            exhausted = true;
            return Err(());
        }
        let CanonicalTerm::Bound(i) = node else {
            return Ok(None);
        };
        if *i < d {
            Ok(None)
        } else if *i == d {
            Err(())
        } else {
            Ok(Some(CanonicalTerm::Bound(*i - 1)))
        }
    });
    if exhausted {
        return None;
    }
    res
}

fn qnorm_unshift<G: Clone + Ord>(
    node: &QNorm<G>,
    depth: usize,
    ops: &mut usize,
) -> Option<QNorm<G>> {
    *ops = ops.saturating_add(1);
    if *ops > MAX_Q_NORM_OPS {
        return None;
    }
    match node {
        QNorm::Truth => Some(QNorm::Truth),
        QNorm::Falsum => Some(QNorm::Falsum),
        QNorm::Atom(pos, t) => {
            let unsh = unshift_qterm(t, depth, ops)?;
            let canon = match &unsh {
                CanonicalTerm::Eq(ty, l, r) if *ty != CoreType::Prop && l > r => {
                    CanonicalTerm::Eq(ty.clone(), r.clone(), l.clone())
                }
                _ => unsh,
            };
            Some(QNorm::Atom(*pos, canon))
        }
        QNorm::And(cs) => {
            let mut out = Vec::with_capacity(cs.len());
            for c in cs {
                out.push(qnorm_unshift(c, depth, ops)?);
            }
            make_qand(out)
        }
        QNorm::Or(cs) => {
            let mut out = Vec::with_capacity(cs.len());
            for c in cs {
                out.push(qnorm_unshift(c, depth, ops)?);
            }
            make_qor(out)
        }
        QNorm::Forall(ty, b) => Some(QNorm::Forall(
            ty.clone(),
            Box::new(qnorm_unshift(b, depth.checked_add(1)?, ops)?),
        )),
        QNorm::Exists(ty, b) => Some(QNorm::Exists(
            ty.clone(),
            Box::new(qnorm_unshift(b, depth.checked_add(1)?, ops)?),
        )),
    }
}

fn make_qand<G: Clone + Ord>(items: Vec<QNorm<G>>) -> Option<QNorm<G>> {
    let mut flat = Vec::with_capacity(items.len());
    for it in items {
        match it {
            QNorm::Falsum => return Some(QNorm::Falsum),
            QNorm::Truth => {}
            QNorm::And(sub) => flat.extend(sub),
            other => flat.push(other),
        }
    }
    if flat.is_empty() {
        return Some(QNorm::Truth);
    }
    flat.sort();
    flat.dedup();
    if flat.len() == 1 {
        return flat.into_iter().next();
    }
    // Check complementary atomic literals `A ∧ ¬A`.
    for x in &flat {
        if let QNorm::Atom(false, t) = x {
            if flat.binary_search(&QNorm::Atom(true, t.clone())).is_ok() {
                return Some(QNorm::Falsum);
            }
        }
    }
    Some(QNorm::And(flat))
}

fn make_qor<G: Clone + Ord>(items: Vec<QNorm<G>>) -> Option<QNorm<G>> {
    let mut flat = Vec::with_capacity(items.len());
    for it in items {
        match it {
            QNorm::Truth => return Some(QNorm::Truth),
            QNorm::Falsum => {}
            QNorm::Or(sub) => flat.extend(sub),
            other => flat.push(other),
        }
    }
    if flat.is_empty() {
        return Some(QNorm::Falsum);
    }
    flat.sort();
    flat.dedup();
    if flat.len() == 1 {
        return flat.into_iter().next();
    }
    for x in &flat {
        if let QNorm::Atom(false, t) = x {
            if flat.binary_search(&QNorm::Atom(true, t.clone())).is_ok() {
                return Some(QNorm::Truth);
            }
        }
    }
    Some(QNorm::Or(flat))
}

fn make_qforall<G: Clone + Ord>(
    ty: CoreType,
    body: QNorm<G>,
    ops: &mut usize,
) -> Option<QNorm<G>> {
    *ops = ops.saturating_add(1);
    if *ops > MAX_Q_NORM_OPS {
        return None;
    }
    // Every Felix `CoreType` is inhabited (`default_inhabitant`), so vacuous `∀x. φ ≡ φ`.
    let mut probe_ops = *ops;
    let unsh = qnorm_unshift(&body, 0, &mut probe_ops);
    *ops = probe_ops;
    if *ops > MAX_Q_NORM_OPS {
        return None;
    }
    if let Some(unsh) = unsh {
        return Some(unsh);
    }
    match body {
        QNorm::And(cs) => {
            let mut out = Vec::with_capacity(cs.len());
            for c in cs {
                out.push(make_qforall(ty.clone(), c, ops)?);
            }
            make_qand(out)
        }
        QNorm::Or(cs) => {
            let mut indep = Vec::new();
            let mut dep = Vec::new();
            for c in cs {
                let mut p_ops = *ops;
                let u = qnorm_unshift(&c, 0, &mut p_ops);
                *ops = p_ops;
                if *ops > MAX_Q_NORM_OPS {
                    return None;
                }
                if let Some(u) = u {
                    indep.push(u);
                } else {
                    dep.push(c);
                }
            }
            if indep.is_empty() {
                Some(QNorm::Forall(ty, Box::new(QNorm::Or(dep))))
            } else if dep.is_empty() {
                make_qor(indep)
            } else if dep.len() == 1 {
                let single = dep.into_iter().next()?;
                indep.push(make_qforall(ty, single, ops)?);
                make_qor(indep)
            } else {
                let inner = make_qor(dep)?;
                indep.push(QNorm::Forall(ty, Box::new(inner)));
                make_qor(indep)
            }
        }
        other => Some(QNorm::Forall(ty, Box::new(other))),
    }
}

fn make_qexists<G: Clone + Ord>(
    ty: CoreType,
    body: QNorm<G>,
    ops: &mut usize,
) -> Option<QNorm<G>> {
    *ops = ops.saturating_add(1);
    if *ops > MAX_Q_NORM_OPS {
        return None;
    }
    let mut probe_ops = *ops;
    let unsh = qnorm_unshift(&body, 0, &mut probe_ops);
    *ops = probe_ops;
    if *ops > MAX_Q_NORM_OPS {
        return None;
    }
    if let Some(unsh) = unsh {
        return Some(unsh);
    }
    match body {
        QNorm::Or(cs) => {
            let mut out = Vec::with_capacity(cs.len());
            for c in cs {
                out.push(make_qexists(ty.clone(), c, ops)?);
            }
            make_qor(out)
        }
        QNorm::And(cs) => {
            let mut indep = Vec::new();
            let mut dep = Vec::new();
            for c in cs {
                let mut p_ops = *ops;
                let u = qnorm_unshift(&c, 0, &mut p_ops);
                *ops = p_ops;
                if *ops > MAX_Q_NORM_OPS {
                    return None;
                }
                if let Some(u) = u {
                    indep.push(u);
                } else {
                    dep.push(c);
                }
            }
            if indep.is_empty() {
                Some(QNorm::Exists(ty, Box::new(QNorm::And(dep))))
            } else if dep.is_empty() {
                make_qand(indep)
            } else if dep.len() == 1 {
                let single = dep.into_iter().next()?;
                indep.push(make_qexists(ty, single, ops)?);
                make_qand(indep)
            } else {
                let inner = make_qand(dep)?;
                indep.push(QNorm::Exists(ty, Box::new(inner)));
                make_qand(indep)
            }
        }
        other => Some(QNorm::Exists(ty, Box::new(other))),
    }
}

/// Charge the expanded tree size of an opaque atom against `ops` so subsequent
/// structural `Ord`/`Eq` comparisons on `QNorm::Atom` cannot blow up on shared DAGs.
fn charge_atom_nodes<G>(term: &CanonicalTerm<G>, ops: &mut usize) -> bool {
    let mut stack = vec![term];
    while let Some(node) = stack.pop() {
        *ops = ops.saturating_add(1);
        if *ops > MAX_Q_NORM_OPS {
            return false;
        }
        stack.extend(crate::dag::children(node));
    }
    true
}

fn normalize_qnorm<G: Clone + Ord>(
    term: &CanonicalTerm<G>,
    negated: bool,
    ops: &mut usize,
) -> Option<QNorm<G>> {
    *ops = ops.saturating_add(1);
    if *ops > MAX_Q_NORM_OPS {
        return None;
    }
    match term {
        CanonicalTerm::Truth => Some(if negated { QNorm::Falsum } else { QNorm::Truth }),
        CanonicalTerm::Falsum => Some(if negated { QNorm::Truth } else { QNorm::Falsum }),
        CanonicalTerm::Not(a) => normalize_qnorm(a, !negated, ops),
        CanonicalTerm::And(a, b) => {
            let na = normalize_qnorm(a, negated, ops)?;
            let nb = normalize_qnorm(b, negated, ops)?;
            if negated {
                make_qor(vec![na, nb])
            } else {
                make_qand(vec![na, nb])
            }
        }
        CanonicalTerm::Or(a, b) => {
            let na = normalize_qnorm(a, negated, ops)?;
            let nb = normalize_qnorm(b, negated, ops)?;
            if negated {
                make_qand(vec![na, nb])
            } else {
                make_qor(vec![na, nb])
            }
        }
        CanonicalTerm::Imp(a, b) => {
            if negated {
                let na = normalize_qnorm(a, false, ops)?;
                let nb = normalize_qnorm(b, true, ops)?;
                make_qand(vec![na, nb])
            } else {
                let na = normalize_qnorm(a, true, ops)?;
                let nb = normalize_qnorm(b, false, ops)?;
                make_qor(vec![na, nb])
            }
        }
        CanonicalTerm::Forall(ty, b) => {
            let nb = normalize_qnorm(b, negated, ops)?;
            if negated {
                make_qexists(ty.clone(), nb, ops)
            } else {
                make_qforall(ty.clone(), nb, ops)
            }
        }
        CanonicalTerm::Exists(ty, b) => {
            let nb = normalize_qnorm(b, negated, ops)?;
            if negated {
                make_qforall(ty.clone(), nb, ops)
            } else {
                make_qexists(ty.clone(), nb, ops)
            }
        }
        CanonicalTerm::Eq(CoreType::Prop, _, _) => None,
        CanonicalTerm::Eq(ty, l, r) => {
            if !charge_atom_nodes(l, ops) || !charge_atom_nodes(r, ops) {
                return None;
            }
            let canon = if l <= r {
                term.clone()
            } else {
                CanonicalTerm::Eq(ty.clone(), r.clone(), l.clone())
            };
            Some(QNorm::Atom(!negated, canon))
        }
        _ => {
            if !charge_atom_nodes(term, ops) {
                return None;
            }
            Some(QNorm::Atom(!negated, term.clone()))
        }
    }
}

/// Check whether `cur` (after peeling outer `Forall`s) is a sound One-Point Rule validity
/// (optionally under `<= 4` outer sort-guard `Imp`s `G_1 => ... => G_k => (Q <=> R)`):
/// - Existential: `(∃x:T. [g(x) ∧] x = a ∧ φ(x)) <=> φ(a)` (with `g(a) ∈ {G_r}`)
/// - Universal:   `(∀x:T. [g(x) =>] x = a => φ(x)) <=> φ(a)` (with `g(a) ∈ {G_r}`)
/// for `T ∈ {Set, Prop}` (handling `=` and `<=>` uniformly). 100% sound in classical + EUF.
fn check_one_point_tautology<G: Clone + Ord>(
    cur: &CanonicalTerm<G>,
    ops: &mut usize,
) -> bool {
    let mut guards: Vec<&CanonicalTerm<G>> = Vec::new();
    let mut body = cur;
    while guards.len() < 4 {
        let CanonicalTerm::Imp(g, rest) = body else {
            break;
        };
        guards.push(g.as_ref());
        body = rest.as_ref();
    }
    let CanonicalTerm::Eq(CoreType::Prop, lhs, rhs) = body else {
        return false;
    };
    let matches_pair = |qside: &CanonicalTerm<G>, rside: &CanonicalTerm<G>, ops: &mut usize| -> bool {
        if !charge_atom_nodes(rside, ops) {
            return false;
        }
        match qside {
            CanonicalTerm::Exists(ty @ (CoreType::Set | CoreType::Prop), inner) => {
                let mut conjs = Vec::new();
                let mut stack = vec![inner.as_ref()];
                while let Some(node) = stack.pop() {
                    *ops = ops.saturating_add(1);
                    if *ops > MAX_Q_NORM_OPS || conjs.len() + stack.len() >= 6 {
                        return false;
                    }
                    if let CanonicalTerm::And(a, b) = node {
                        stack.push(b.as_ref());
                        stack.push(a.as_ref());
                    } else {
                        conjs.push(node);
                    }
                }
                if conjs.len() < 2 {
                    return false;
                }
                for (eq_i, c) in conjs.iter().enumerate() {
                    let CanonicalTerm::Eq(eq_ty, el, er) = c else {
                        continue;
                    };
                    if eq_ty != ty {
                        continue;
                    }
                    let target_shifted = match (el.as_ref(), er.as_ref()) {
                        (CanonicalTerm::Bound(0), other) | (other, CanonicalTerm::Bound(0)) => other,
                        _ => continue,
                    };
                    let Some(witness) = unshift_qterm(target_shifted, 0, ops) else {
                        continue;
                    };
                    if !charge_atom_nodes(&witness, ops) {
                        return false;
                    }
                    let mut remaining = Vec::new();
                    let mut ok = true;
                    for (j, cj) in conjs.iter().enumerate() {
                        if j == eq_i {
                            continue;
                        }
                        if !charge_atom_nodes(cj, ops) {
                            ok = false;
                            break;
                        }
                        let inst = felix_core::instantiate_canonical(&witness, cj);
                        if guards.iter().any(|g| **g == inst) {
                            continue;
                        }
                        remaining.push(inst);
                    }
                    if !ok || remaining.len() != 1 {
                        continue;
                    }
                    if &remaining[0] == rside {
                        return true;
                    }
                }
                false
            }
            CanonicalTerm::Forall(ty @ (CoreType::Set | CoreType::Prop), inner) => {
                let mut ants = Vec::new();
                let mut c = inner.as_ref();
                while ants.len() < 6 {
                    let CanonicalTerm::Imp(a, rest) = c else {
                        break;
                    };
                    let mut stack = vec![a.as_ref()];
                    while let Some(node) = stack.pop() {
                        *ops = ops.saturating_add(1);
                        if *ops > MAX_Q_NORM_OPS || ants.len() + stack.len() >= 6 {
                            return false;
                        }
                        if let CanonicalTerm::And(x, y) = node {
                            stack.push(y.as_ref());
                            stack.push(x.as_ref());
                        } else {
                            ants.push(node);
                        }
                    }
                    c = rest.as_ref();
                }
                if ants.is_empty() || !charge_atom_nodes(c, ops) {
                    return false;
                }
                for (eq_i, a) in ants.iter().enumerate() {
                    let CanonicalTerm::Eq(eq_ty, el, er) = a else {
                        continue;
                    };
                    if eq_ty != ty {
                        continue;
                    }
                    let target_shifted = match (el.as_ref(), er.as_ref()) {
                        (CanonicalTerm::Bound(0), other) | (other, CanonicalTerm::Bound(0)) => other,
                        _ => continue,
                    };
                    let Some(witness) = unshift_qterm(target_shifted, 0, ops) else {
                        continue;
                    };
                    if !charge_atom_nodes(&witness, ops) {
                        return false;
                    }
                    let mut all_guards_ok = true;
                    for (j, aj) in ants.iter().enumerate() {
                        if j == eq_i {
                            continue;
                        }
                        if !charge_atom_nodes(aj, ops) {
                            all_guards_ok = false;
                            break;
                        }
                        let inst = felix_core::instantiate_canonical(&witness, aj);
                        if !guards.iter().any(|g| **g == inst) {
                            all_guards_ok = false;
                            break;
                        }
                    }
                    if !all_guards_ok {
                        continue;
                    }
                    let concl_inst = felix_core::instantiate_canonical(&witness, c);
                    if &concl_inst == rside {
                        return true;
                    }
                }
                false
            }
            _ => false,
        }
    };
    matches_pair(lhs.as_ref(), rhs.as_ref(), ops) || matches_pair(rhs.as_ref(), lhs.as_ref(), ops)
}

/// Returns `true` iff `formula` is a guarded vacuous quantifier redundancy
/// `∀t:$o. (∀x:Set. g(x) => t) <=> t` or `∀t:$o. (∃x:Set. g(x) & t) <=> t` (either direction
/// of `<=>`) where `g` is already witnessed inhabited (`∃x. g(x)` or ground `g(c)`) in the
/// active problem. Dropping such redundant axioms preserves 100% soundness & completeness.
pub(in crate::engines::superposition) fn is_guarded_vacuous_quant_redundancy<G: Ord>(
    formula: &CanonicalTerm<G>,
    inhabited_guards: &BTreeSet<G>,
) -> bool {
    if inhabited_guards.is_empty() {
        return false;
    }
    let CanonicalTerm::Forall(CoreType::Prop, body) = formula else {
        return false;
    };
    let CanonicalTerm::Eq(CoreType::Prop, l, r) = body.as_ref() else {
        return false;
    };
    let check_side = |qside: &CanonicalTerm<G>, other: &CanonicalTerm<G>| -> bool {
        if !matches!(other, CanonicalTerm::Bound(0)) {
            return false;
        }
        match qside {
            CanonicalTerm::Forall(CoreType::Set, inner) => {
                if let CanonicalTerm::Imp(g, t) = inner.as_ref() {
                    if matches!(t.as_ref(), CanonicalTerm::Bound(1)) {
                        if let CanonicalTerm::App(gh, ga) = g.as_ref() {
                            if matches!(ga.as_ref(), CanonicalTerm::Bound(0)) {
                                if let CanonicalTerm::Global(gsym) = gh.as_ref() {
                                    return inhabited_guards.contains(gsym);
                                }
                            }
                        }
                    }
                }
                false
            }
            CanonicalTerm::Exists(CoreType::Set, inner) => {
                if let CanonicalTerm::And(a, b) = inner.as_ref() {
                    let g_opt = match (a.as_ref(), b.as_ref()) {
                        (g, CanonicalTerm::Bound(1)) | (CanonicalTerm::Bound(1), g) => Some(g),
                        _ => None,
                    };
                    if let Some(CanonicalTerm::App(gh, ga)) = g_opt {
                        if matches!(ga.as_ref(), CanonicalTerm::Bound(0)) {
                            if let CanonicalTerm::Global(gsym) = gh.as_ref() {
                                return inhabited_guards.contains(gsym);
                            }
                        }
                    }
                }
                false
            }
            _ => false,
        }
    };
    check_side(l.as_ref(), r.as_ref()) || check_side(r.as_ref(), l.as_ref())
}

/// Strictly structural classification of a higher-order extensionality congruence axiom:
/// `∀v̄. [outer_guards ⇒] (∀x̄. [inner_guards(x̄) ⇒] f@x̄ =/⇔ g@x̄) ⇒ [outer_guards' ⇒] H(a₁..aₙ) =/⇔ H(b₁..bₙ)`
/// where `H` is a rigid `Global`, all `aᵢ, bᵢ` are outer-bound variables, `1 <= k <= 3`
/// positions differ with matching `Arrow`-typed variable pairs `(fᵢ, gᵢ)`, and EVERY differing
/// pair has a corresponding pointwise extensionality antecedent. Zero symbol-name matching.
#[derive(Clone, Debug)]
pub(super) struct HoCongAxiom<G> {
    pub head: G,
    pub arity: usize,
    pub diff_positions: Vec<usize>,
    pub arrow_tys: Vec<CoreType>,
    pub all_cod_set: bool,
    pub guarded: bool,
}

/// Classify `formula` as an unguarded or guarded HO extensionality congruence axiom.
pub(super) fn classify_ho_congruence_axiom<G: Clone + Eq>(
    formula: &CanonicalTerm<G>,
) -> Option<HoCongAxiom<G>> {
    let mut binder_tys: Vec<&CoreType> = Vec::new();
    let mut ants: Vec<(&CanonicalTerm<G>, usize)> = Vec::new();
    let mut cur = formula;
    let mut steps = 0usize;
    while steps < 80 {
        steps += 1;
        match cur {
            CanonicalTerm::Forall(ty, body) => {
                if binder_tys.len() >= 32 {
                    return None;
                }
                binder_tys.push(ty);
                cur = body.as_ref();
            }
            CanonicalTerm::Imp(ant, rest) => {
                if ants.len() >= 48 {
                    return None;
                }
                ants.push((ant.as_ref(), binder_tys.len()));
                cur = rest.as_ref();
            }
            _ => break,
        }
    }
    let m = binder_tys.len();
    if m < 2
        || ants.is_empty()
        || !binder_tys
            .iter()
            .any(|ty| matches!(ty, CoreType::Arrow(_, _)))
    {
        return None;
    }
    let CanonicalTerm::Eq(eq_ty, lhs, rhs) = cur else {
        return None;
    };
    if !matches!(eq_ty, CoreType::Set | CoreType::Prop | CoreType::Arrow(..)) {
        return None;
    }
    if !matches!(lhs.as_ref(), CanonicalTerm::App(_, _))
        || !matches!(rhs.as_ref(), CanonicalTerm::App(_, _))
    {
        return None;
    }
    let (lh, largs) = lhs.application_spine();
    let (rh, rargs) = rhs.application_spine();
    let CanonicalTerm::Global(head_g) = lh else {
        return None;
    };
    if lh != rh || largs.len() != rargs.len() || largs.is_empty() {
        return None;
    }
    let mut diff_pairs: Vec<(usize, usize, usize)> = Vec::new();
    for (pos, (a, b)) in largs.iter().zip(rargs.iter()).enumerate() {
        let (CanonicalTerm::Bound(ia), CanonicalTerm::Bound(ib)) = (a, b) else {
            return None;
        };
        if *ia >= m || *ib >= m {
            return None;
        }
        if ia != ib {
            let u_slot = m - 1 - *ia;
            let v_slot = m - 1 - *ib;
            let u_ty = binder_tys[u_slot];
            let v_ty = binder_tys[v_slot];
            if u_ty != v_ty || !matches!(u_ty, CoreType::Arrow(_, _)) || diff_pairs.len() >= 3 {
                return None;
            }
            diff_pairs.push((pos, u_slot, v_slot));
        }
    }
    if diff_pairs.is_empty() {
        return None;
    }

    // Verify EVERY differing arrow pair `(u_slot, v_slot)` has a matching pointwise
    // extensionality antecedent `∀x₁..x_d. [inner_guards ⇒] u @ x̄ =/⇔ v @ x̄`.
    let mut any_guarded = false;
    let mut all_cod_set = true;
    let mut diff_positions = Vec::with_capacity(diff_pairs.len());
    let mut arrow_tys = Vec::with_capacity(diff_pairs.len());

    for &(pos, u_slot, v_slot) in &diff_pairs {
        let mut best: Option<(bool, bool)> = None; // (is_guarded, cod_is_set)
        for &(ant, k_at_ant) in &ants {
            if u_slot >= k_at_ant || v_slot >= k_at_ant {
                continue;
            }
            let mut ac = ant;
            let mut d = 0usize;
            let mut has_inner_guard = false;
            let mut asteps = 0usize;
            while asteps < 16 {
                asteps += 1;
                match ac {
                    CanonicalTerm::Forall(_, body) if d < 8 => {
                        d += 1;
                        ac = body.as_ref();
                    }
                    CanonicalTerm::Imp(_, rest) => {
                        has_inner_guard = true;
                        ac = rest.as_ref();
                    }
                    _ => break,
                }
            }
            if d == 0 {
                continue;
            }
            let CanonicalTerm::Eq(cod_ty, el, er) = ac else {
                continue;
            };
            if !matches!(el.as_ref(), CanonicalTerm::App(_, _))
                || !matches!(er.as_ref(), CanonicalTerm::App(_, _))
            {
                continue;
            }
            let (elh, elargs) = el.application_spine();
            let (erh, erargs) = er.application_spine();
            if elargs.len() != d || erargs.len() != d {
                continue;
            }
            let (CanonicalTerm::Bound(hu), CanonicalTerm::Bound(hv)) = (elh, erh) else {
                continue;
            };
            let target_u = (k_at_ant - 1 - u_slot) + d;
            let target_v = (k_at_ant - 1 - v_slot) + d;
            if !((*hu == target_u && *hv == target_v) || (*hu == target_v && *hv == target_u)) {
                continue;
            }
            // All `d` inner bound variables must occur distinctly in matching positions on both sides.
            let mut seen_arg = 0u16;
            let mut args_ok = true;
            for (ea, eb) in elargs.iter().zip(erargs.iter()) {
                let (CanonicalTerm::Bound(ja), CanonicalTerm::Bound(jb)) = (ea, eb) else {
                    args_ok = false;
                    break;
                };
                if *ja >= d || ja != jb || (seen_arg & (1u16 << *ja)) != 0 {
                    args_ok = false;
                    break;
                }
                seen_arg |= 1u16 << *ja;
            }
            if !args_ok {
                continue;
            }
            let cod_is_set = *cod_ty == CoreType::Set;
            match best {
                // Prefer an unguarded match if both guarded and unguarded antecedents exist.
                Some((true, _)) if !has_inner_guard => best = Some((false, cod_is_set)),
                None => best = Some((has_inner_guard, cod_is_set)),
                _ => {}
            }
        }
        let (pair_guarded, cod_is_set) = best?;
        any_guarded |= pair_guarded;
        all_cod_set &= cod_is_set;
        diff_positions.push(pos);
        arrow_tys.push(binder_tys[u_slot].clone());
    }

    Some(HoCongAxiom {
        head: head_g.clone(),
        arity: largs.len(),
        diff_positions,
        arrow_tys,
        all_cod_set,
        guarded: any_guarded,
    })
}

/// Structural classification of a higher-order typing-guard axiom:
/// `∀v̄. (antecedents with >= 1 inner universal arrow-var guard ∀x̄. [G(x̄) ⇒] G'(F_i @ x̄)) ⇒ G_out(H(v̄))`
/// where `G_out` is a unary rigid `Global` predicate and `H` is a rigid `Global` head applied to
/// distinct outer bound variables including at least one arrow-typed variable `F_i`.
pub(super) struct HoTypeGuardAxiom<G> {
    pub head: G,
    pub arity: usize,
}

/// Purely structural pre-CNF classifier for higher-order typing-guard axioms (0-TCB, zero
/// symbol-name matching). Disjoint from `classify_ho_congruence_axiom` (whose conclusion is `Eq`).
pub(super) fn classify_ho_type_guard_axiom<G: Clone + Ord>(
    formula: &CanonicalTerm<G>,
) -> Option<HoTypeGuardAxiom<G>> {
    let mut binder_tys: Vec<&CoreType> = Vec::new();
    let mut ants: Vec<(&CanonicalTerm<G>, usize)> = Vec::new();
    let mut cur = formula;
    let mut steps = 0usize;
    while steps < 64 {
        steps += 1;
        match cur {
            CanonicalTerm::Forall(ty, body) => {
                if binder_tys.len() >= 32 {
                    return None;
                }
                binder_tys.push(ty);
                cur = body.as_ref();
            }
            CanonicalTerm::Imp(ant, rest) => {
                if ants.len() >= 48 {
                    return None;
                }
                ants.push((ant.as_ref(), binder_tys.len()));
                cur = rest.as_ref();
            }
            _ => break,
        }
    }
    let m = binder_tys.len();
    if m == 0
        || ants.is_empty()
        || !binder_tys
            .iter()
            .any(|ty| matches!(ty, CoreType::Arrow(_, _)))
    {
        return None;
    }
    // Conclusion must be unary `Global(G_out) @ (Global(H) @ v_{i_0} @ ... @ v_{i_{a-1}})`.
    let CanonicalTerm::App(g_out, inner) = cur else {
        return None;
    };
    if !matches!(g_out.as_ref(), CanonicalTerm::Global(_))
        || !matches!(inner.as_ref(), CanonicalTerm::App(_, _))
    {
        return None;
    }
    let (h_head, h_args) = inner.application_spine();
    let CanonicalTerm::Global(head_g) = h_head else {
        return None;
    };
    if h_args.is_empty() || h_args.len() > 12 {
        return None;
    }
    let mut seen_slots = 0u64;
    let mut arrow_slots: Vec<usize> = Vec::new();
    for &arg in &h_args {
        let CanonicalTerm::Bound(idx) = arg else {
            return None;
        };
        if *idx >= m {
            return None;
        }
        let slot = m - 1 - *idx;
        if (seen_slots & (1u64 << slot)) != 0 {
            return None;
        }
        seen_slots |= 1u64 << slot;
        if matches!(binder_tys[slot], CoreType::Arrow(_, _)) {
            arrow_slots.push(slot);
        }
    }
    if arrow_slots.is_empty() {
        return None;
    }

    // Verify at least one antecedent is an inner universal guard `∀x₁..x_d. [guards ⇒] P(... (F_i @ x̄))`
    // for some arrow-typed variable `F_i` occurring in `H(v̄)`.
    let has_arrow_guard_ant = ants.iter().any(|&(ant, k_at_ant)| {
        let mut ac = ant;
        let mut d = 0usize;
        let mut asteps = 0usize;
        while asteps < 16 {
            asteps += 1;
            match ac {
                CanonicalTerm::Forall(_, body) if d < 8 => {
                    d += 1;
                    ac = body.as_ref();
                }
                CanonicalTerm::Imp(_, rest) => {
                    ac = rest.as_ref();
                }
                _ => break,
            }
        }
        if d == 0 {
            return false;
        }
        let (p_head, p_args) = ac.application_spine();
        if !matches!(p_head, CanonicalTerm::Global(_)) || p_args.is_empty() {
            return false;
        }
        p_args.iter().any(|&p_arg| {
            let (f_head, f_args) = p_arg.application_spine();
            if f_args.len() != d {
                return false;
            }
            let CanonicalTerm::Bound(hf) = f_head else {
                return false;
            };
            let matches_arrow_slot = arrow_slots.iter().any(|&slot| {
                slot < k_at_ant && *hf == (k_at_ant - 1 - slot) + d
            });
            if !matches_arrow_slot {
                return false;
            }
            let mut seen_arg = 0u16;
            for &fa in &f_args {
                let CanonicalTerm::Bound(j) = fa else {
                    return false;
                };
                if *j >= d || (seen_arg & (1u16 << *j)) != 0 {
                    return false;
                }
                seen_arg |= 1u16 << *j;
            }
            true
        })
    });
    if !has_arrow_guard_ant {
        return None;
    }

    Some(HoTypeGuardAxiom {
        head: head_g.clone(),
        arity: h_args.len(),
    })
}

/// Usage summary for a rigid `Global` head `H` across all non-congruence formulas in a problem,
/// used to drop congruence axioms whose head never appears with `>= 2` distinct/dynamic args.
pub(super) struct HeadArgUsage<'a, G> {
    pub seen_any: bool,
    pub partial_or_dynamic: bool,
    /// Per argument position `pos`: `None` = unseen, `Some(Some(t))` = single closed ground arg `t`,
    /// `Some(None)` = `>= 2` distinct or open/variable arguments observed.
    pub arg_state: Vec<Option<Option<&'a CanonicalTerm<G>>>>,
}

impl<G> Default for HeadArgUsage<'_, G> {
    fn default() -> Self {
        Self {
            seen_any: false,
            partial_or_dynamic: false,
            arg_state: Vec::new(),
        }
    }
}

impl<G: Eq> HeadArgUsage<'_, G> {
    pub(super) fn needs_cong_at(&self, diff_positions: &[usize]) -> bool {
        if !self.seen_any {
            return false;
        }
        if self.partial_or_dynamic {
            return true;
        }
        diff_positions.iter().any(|&pos| {
            matches!(self.arg_state.get(pos), Some(Some(None)))
        })
    }
}

fn term_has_free_bound<G>(root: &CanonicalTerm<G>) -> bool {
    let mut stack = vec![(root, 0usize)];
    let mut visits = 0usize;
    while let Some((node, inner)) = stack.pop() {
        visits += 1;
        if visits > 128 {
            return true;
        }
        match node {
            CanonicalTerm::Bound(i) => {
                if *i >= inner {
                    return true;
                }
            }
            CanonicalTerm::App(a, b)
            | CanonicalTerm::And(a, b)
            | CanonicalTerm::Or(a, b)
            | CanonicalTerm::Imp(a, b)
            | CanonicalTerm::Eq(_, a, b) => {
                stack.push((b, inner));
                stack.push((a, inner));
            }
            CanonicalTerm::Not(a) => stack.push((a, inner)),
            CanonicalTerm::Lam(_, a)
            | CanonicalTerm::Forall(_, a)
            | CanonicalTerm::Exists(_, a) => stack.push((a, inner + 1)),
            _ => {}
        }
    }
    false
}

/// Scan non-congruence active formulas once (pointer-memoized over the DAG) to record how
/// each congruence-axiom head `H` is used. Returns `false` only if `op_cap` is exceeded
/// (in which case callers conservatively keep all congruence axioms).
pub(super) fn collect_head_arg_usage<'a, G: Clone + Ord>(
    roots: impl Iterator<Item = &'a CanonicalTerm<G>>,
    target_arities: &BTreeMap<G, usize>,
    usage: &mut BTreeMap<G, HeadArgUsage<'a, G>>,
    ops: &mut usize,
    op_cap: usize,
) -> bool {
    let mut visited: HashSet<(*const CanonicalTerm<G>, bool)> = HashSet::new();
    let mut stack: Vec<(&'a CanonicalTerm<G>, bool)> = Vec::new();
    for r in roots {
        stack.push((r, false));
    }
    while let Some((node, is_head)) = stack.pop() {
        if !visited.insert((std::ptr::from_ref(node), is_head)) {
            continue;
        }
        *ops += 1;
        if *ops > op_cap {
            return false;
        }
        match node {
            CanonicalTerm::Global(g) => {
                if !is_head {
                    if let Some(&req_arity) = target_arities.get(g) {
                        let u = usage.entry(g.clone()).or_default();
                        u.seen_any = true;
                        if req_arity > 0 {
                            u.partial_or_dynamic = true;
                        }
                    }
                }
            }
            CanonicalTerm::App(f, a) => {
                if !is_head {
                    let (head, args) = node.application_spine();
                    if let CanonicalTerm::Global(g) = head {
                        if let Some(&req_arity) = target_arities.get(g) {
                            let u = usage.entry(g.clone()).or_default();
                            u.seen_any = true;
                            if args.len() < req_arity {
                                u.partial_or_dynamic = true;
                            } else if !u.partial_or_dynamic {
                                if u.arg_state.len() < req_arity {
                                    u.arg_state.resize(req_arity, None);
                                }
                                for (pos, &arg) in args.iter().take(req_arity).enumerate() {
                                    match u.arg_state[pos] {
                                        Some(None) => {}
                                        None => {
                                            if term_has_free_bound(arg) {
                                                u.arg_state[pos] = Some(None);
                                            } else {
                                                u.arg_state[pos] = Some(Some(arg));
                                            }
                                        }
                                        Some(Some(prev)) => {
                                            if term_has_free_bound(arg) || prev != arg {
                                                u.arg_state[pos] = Some(None);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                stack.push((f.as_ref(), true));
                stack.push((a.as_ref(), false));
            }
            CanonicalTerm::Not(a)
            | CanonicalTerm::Lam(_, a)
            | CanonicalTerm::Forall(_, a)
            | CanonicalTerm::Exists(_, a) => {
                stack.push((a.as_ref(), false));
            }
            CanonicalTerm::And(a, b)
            | CanonicalTerm::Or(a, b)
            | CanonicalTerm::Imp(a, b)
            | CanonicalTerm::Eq(_, a, b) => {
                stack.push((b.as_ref(), false));
                stack.push((a.as_ref(), false));
            }
            _ => {}
        }
    }
    true
}

/// Detect sound quantified first-order equivalence/implication tautologies (`A <=> B` or `A => B`)
/// whose miniscoped NNF normal forms are identical (e.g. HOL4 `FORALL_AND_THM_`, `OR_EXISTS_THM_`,
/// `LEFT_OR_EXISTS_THM_`, `NOT_EXISTS_THM_`, `NOT_FORALL_THM_`, `FORALL_SIMP_`, One-Point Rules,
/// and Metamath `aax_gen_ax`). Eliminates dozens of Skolem-bomb tautology clauses before CNF.
fn check_quantified_fol_tautology<G: Clone + Ord>(
    cur: &CanonicalTerm<G>,
) -> Option<(bool, usize)> {
    let mut ops = 0usize;
    if check_one_point_tautology(cur, &mut ops) {
        return Some((true, ops));
    }
    let (a, b) = match cur {
        CanonicalTerm::Eq(CoreType::Prop, a, b) | CanonicalTerm::Imp(a, b) => (a, b),
        _ => return None,
    };
    let Some(na) = normalize_qnorm(a, false, &mut ops) else {
        return Some((false, ops));
    };
    let Some(nb) = normalize_qnorm(b, false, &mut ops) else {
        return Some((false, ops));
    };
    Some((na == nb, ops))
}

#[cfg(test)]
fn is_qf_euf_tautology<G: Clone + Ord>(formula: &CanonicalTerm<G>) -> bool {
    is_qf_euf_tautology_with_work(formula).0
}

struct Encoder<G: Ord> {
    num_vars: usize,
    clauses: Vec<Vec<u32>>,
    eq_map: BTreeMap<(CoreType, CanonicalTerm<G>, CanonicalTerm<G>), usize>,
    pred_map: BTreeMap<CanonicalTerm<G>, usize>,
    eq_atoms: Vec<(usize, CanonicalTerm<G>, CanonicalTerm<G>)>,
    /// Atomic `Prop` equivalences `(sat_var, lhs, rhs)` for propositional-extensionality congruence.
    prop_eq_atoms: Vec<(usize, CanonicalTerm<G>, CanonicalTerm<G>)>,
    pred_atoms: Vec<(usize, CanonicalTerm<G>)>,
}

impl<G: Clone + Ord> Encoder<G> {
    fn new() -> Self {
        Self {
            num_vars: 0,
            clauses: Vec::new(),
            eq_map: BTreeMap::new(),
            pred_map: BTreeMap::new(),
            eq_atoms: Vec::new(),
            prop_eq_atoms: Vec::new(),
            pred_atoms: Vec::new(),
        }
    }

    fn alloc_var(&mut self) -> Option<usize> {
        if self.num_vars >= MAX_TAUT_VARS {
            return None;
        }
        let v = self.num_vars;
        self.num_vars += 1;
        Some(v)
    }

    fn push_clause(&mut self, cl: Vec<u32>) -> Option<()> {
        if self.clauses.len() >= MAX_TAUT_CLAUSES {
            return None;
        }
        self.clauses.push(cl);
        Some(())
    }

    /// Returns `Some(Some(lit))` for a propositional literal, `Some(None)` for constant `Truth`,
    /// or `None` on size-cap abort.
    fn encode(&mut self, term: &CanonicalTerm<G>) -> Option<Option<u32>> {
        match term {
            CanonicalTerm::Truth => Some(None),
            CanonicalTerm::Falsum => {
                let v = self.alloc_var()?;
                self.push_clause(vec![make_lit(v, false)])?;
                Some(Some(make_lit(v, true)))
            }
            CanonicalTerm::Not(a) => match self.encode(a)? {
                None => {
                    let v = self.alloc_var()?;
                    self.push_clause(vec![make_lit(v, false)])?;
                    Some(Some(make_lit(v, true)))
                }
                Some(la) => Some(Some(lit_neg(la))),
            },
            CanonicalTerm::And(a, b) => {
                let ea = self.encode(a)?;
                let eb = self.encode(b)?;
                match (ea, eb) {
                    (None, x) | (x, None) => Some(x),
                    (Some(la), Some(lb)) => {
                        let v = self.alloc_var()?;
                        let lv = make_lit(v, true);
                        // v <=> (la & lb)
                        self.push_clause(vec![lit_neg(lv), la])?;
                        self.push_clause(vec![lit_neg(lv), lb])?;
                        self.push_clause(vec![lv, lit_neg(la), lit_neg(lb)])?;
                        Some(Some(lv))
                    }
                }
            }
            CanonicalTerm::Or(a, b) => {
                let ea = self.encode(a)?;
                let eb = self.encode(b)?;
                match (ea, eb) {
                    (None, _) | (_, None) => Some(None),
                    (Some(la), Some(lb)) => {
                        let v = self.alloc_var()?;
                        let lv = make_lit(v, true);
                        // v <=> (la | lb)
                        self.push_clause(vec![lit_neg(la), lv])?;
                        self.push_clause(vec![lit_neg(lb), lv])?;
                        self.push_clause(vec![lit_neg(lv), la, lb])?;
                        Some(Some(lv))
                    }
                }
            }
            CanonicalTerm::Imp(a, b) => {
                let ea = self.encode(a)?;
                let eb = self.encode(b)?;
                match (ea, eb) {
                    (_, None) => Some(None),
                    (None, Some(lb)) => Some(Some(lb)),
                    (Some(la), Some(lb)) => {
                        let v = self.alloc_var()?;
                        let lv = make_lit(v, true);
                        // v <=> (!la | lb)
                        self.push_clause(vec![la, lv])?;
                        self.push_clause(vec![lit_neg(lb), lv])?;
                        self.push_clause(vec![lit_neg(lv), lit_neg(la), lb])?;
                        Some(Some(lv))
                    }
                }
            }
            CanonicalTerm::Eq(CoreType::Prop, a, b) => {
                let ea = self.encode(a)?;
                let eb = self.encode(b)?;
                match (ea, eb) {
                    (None, None) => Some(None),
                    (None, Some(lb)) => Some(Some(lb)),
                    (Some(la), None) => Some(Some(la)),
                    (Some(la), Some(lb)) => {
                        if la == lb {
                            return Some(None);
                        }
                        let v = self.alloc_var()?;
                        let lv = make_lit(v, true);
                        // v <=> (la <=> lb)
                        self.push_clause(vec![lit_neg(lv), lit_neg(la), lb])?;
                        self.push_clause(vec![lit_neg(lv), la, lit_neg(lb)])?;
                        self.push_clause(vec![lv, la, lb])?;
                        self.push_clause(vec![lv, lit_neg(la), lit_neg(lb)])?;
                        let is_term_like = |t: &CanonicalTerm<G>| {
                            matches!(
                                t,
                                CanonicalTerm::Bound(_)
                                    | CanonicalTerm::Global(_)
                                    | CanonicalTerm::App(_, _)
                            )
                        };
                        if is_term_like(a) && is_term_like(b) {
                            self.prop_eq_atoms
                                .push((v, a.as_ref().clone(), b.as_ref().clone()));
                        }
                        Some(Some(lv))
                    }
                }
            }
            CanonicalTerm::Eq(ty, l, r) => {
                if l == r {
                    return Some(None);
                }
                let (lo, hi) = if l <= r {
                    (l.as_ref().clone(), r.as_ref().clone())
                } else {
                    (r.as_ref().clone(), l.as_ref().clone())
                };
                let key = (ty.clone(), lo.clone(), hi.clone());
                let v = if let Some(&v) = self.eq_map.get(&key) {
                    v
                } else {
                    let v = self.alloc_var()?;
                    self.eq_map.insert(key, v);
                    self.eq_atoms.push((v, lo, hi));
                    v
                };
                Some(Some(make_lit(v, true)))
            }
            _ => {
                let v = if let Some(&v) = self.pred_map.get(term) {
                    v
                } else {
                    let v = self.alloc_var()?;
                    self.pred_map.insert(term.clone(), v);
                    self.pred_atoms.push((v, term.clone()));
                    v
                };
                Some(Some(make_lit(v, true)))
            }
        }
    }
}

/// Compact term-DAG for Congruence Closure over curried `CanonicalTerm::App` terms.
struct EufDag {
    num_nodes: usize,
    apps: Vec<(usize, usize, usize)>, // (node_id, fun_id, arg_id)
    eq_edges: Vec<(usize, usize, usize)>, // (sat_var, lhs_node, rhs_node)
    pred_nodes: Vec<(usize, usize)>,      // (sat_var, node_id)
}

#[derive(Clone, Copy)]
enum ProofReason {
    DirectEq(usize),                     // sat_var
    Cong(usize, usize, usize, usize),    // (f1, f2, a1, a2)
}

impl EufDag {
    fn build<G: Clone + Ord>(
        eq_atoms: &[(usize, CanonicalTerm<G>, CanonicalTerm<G>)],
        prop_eq_atoms: &[(usize, CanonicalTerm<G>, CanonicalTerm<G>)],
        pred_atoms: &[(usize, CanonicalTerm<G>)],
    ) -> Option<Self> {
        let mut ids: BTreeMap<CanonicalTerm<G>, usize> = BTreeMap::new();
        let mut apps: Vec<(usize, usize, usize)> = Vec::new();

        fn intern<G: Clone + Ord>(
            t: &CanonicalTerm<G>,
            ids: &mut BTreeMap<CanonicalTerm<G>, usize>,
            apps: &mut Vec<(usize, usize, usize)>,
        ) -> Option<usize> {
            if let Some(&id) = ids.get(t) {
                return Some(id);
            }
            if ids.len() >= MAX_EUF_NODES {
                return None;
            }
            let id = match t {
                CanonicalTerm::App(f, a) => {
                    let fid = intern(f, ids, apps)?;
                    let aid = intern(a, ids, apps)?;
                    if ids.len() >= MAX_EUF_NODES {
                        return None;
                    }
                    let nid = ids.len();
                    ids.insert(t.clone(), nid);
                    apps.push((nid, fid, aid));
                    nid
                }
                _ => {
                    let nid = ids.len();
                    ids.insert(t.clone(), nid);
                    nid
                }
            };
            Some(id)
        }

        let mut eq_edges = Vec::with_capacity(eq_atoms.len() + prop_eq_atoms.len());
        for (v, l, r) in eq_atoms {
            let lid = intern(l, &mut ids, &mut apps)?;
            let rid = intern(r, &mut ids, &mut apps)?;
            eq_edges.push((*v, lid, rid));
        }
        // Propositional extensionality: `(p <=> q) => p =_o q`, unconditionally valid in
        // `felix-kernel`, allowing congruence across `$o`-typed arguments (e.g. `ccif @ ph @ A @ B`).
        for (v, l, r) in prop_eq_atoms {
            if let (Some(lid), Some(rid)) = (
                intern(l, &mut ids, &mut apps),
                intern(r, &mut ids, &mut apps),
            ) {
                eq_edges.push((*v, lid, rid));
            }
        }
        let mut pred_nodes = Vec::with_capacity(pred_atoms.len());
        for (v, p) in pred_atoms {
            let pid = intern(p, &mut ids, &mut apps)?;
            pred_nodes.push((*v, pid));
        }
        Some(Self {
            num_nodes: ids.len(),
            apps,
            eq_edges,
            pred_nodes,
        })
    }

    fn find_conflict(&self, solver: &CdclSolver) -> Option<Vec<u32>> {
        let n = self.num_nodes;
        let mut parent: Vec<usize> = (0..n).collect();
        // Proof forest: `pf_adj[u]` holds `(v, reason)` for every merged edge.
        let mut pf_adj: Vec<Vec<(usize, ProofReason)>> = vec![Vec::new(); n];

        fn find(parent: &mut [usize], mut x: usize) -> usize {
            while parent[x] != x {
                parent[x] = parent[parent[x]];
                x = parent[x];
            }
            x
        }

        fn merge(
            parent: &mut [usize],
            pf_adj: &mut [Vec<(usize, ProofReason)>],
            u: usize,
            v: usize,
            reason: ProofReason,
        ) -> bool {
            let ru = find(parent, u);
            let rv = find(parent, v);
            if ru == rv {
                return false;
            }
            parent[ru] = rv;
            pf_adj[u].push((v, reason));
            pf_adj[v].push((u, reason));
            true
        }

        for &(v, l, r) in &self.eq_edges {
            if solver.val[v] > 0 {
                merge(&mut parent, &mut pf_adj, l, r, ProofReason::DirectEq(v));
            }
        }

        // Fixed-point congruence closure over curried `App(f, a)` nodes.
        let mut sig_table: HashMap<(usize, usize), (usize, usize, usize)> =
            HashMap::with_capacity(self.apps.len());
        loop {
            let mut merged_any = false;
            sig_table.clear();
            for &(nid, fid, aid) in &self.apps {
                let rf = find(&mut parent, fid);
                let ra = find(&mut parent, aid);
                if let Some(&(prev_n, prev_f, prev_a)) = sig_table.get(&(rf, ra)) {
                    if merge(
                        &mut parent,
                        &mut pf_adj,
                        nid,
                        prev_n,
                        ProofReason::Cong(fid, prev_f, aid, prev_a),
                    ) {
                        merged_any = true;
                    }
                } else {
                    sig_table.insert((rf, ra), (nid, fid, aid));
                }
            }
            if !merged_any {
                break;
            }
        }

        // Extract exact supporting true equality variables via memoized BFS on the proof forest.
        let explain = |start: usize, goal: usize| -> Vec<usize> {
            let mut used = Vec::new();
            let mut work = vec![(start, goal)];
            let mut visited_pairs: HashSet<(usize, usize)> = HashSet::new();
            let mut visited = vec![false; n];
            let mut prev: Vec<Option<(usize, ProofReason)>> = vec![None; n];
            let mut queue = std::collections::VecDeque::new();
            while let Some((u, v)) = work.pop() {
                if u == v {
                    continue;
                }
                let pair = if u < v { (u, v) } else { (v, u) };
                if !visited_pairs.insert(pair) {
                    continue;
                }
                visited.fill(false);
                queue.clear();
                visited[u] = true;
                prev[u] = None;
                queue.push_back(u);
                while let Some(cur) = queue.pop_front() {
                    if cur == v {
                        break;
                    }
                    for &(nxt, reason) in &pf_adj[cur] {
                        if !visited[nxt] {
                            visited[nxt] = true;
                            prev[nxt] = Some((cur, reason));
                            queue.push_back(nxt);
                        }
                    }
                }
                if !visited[v] {
                    debug_assert!(false, "EUF proof forest disconnected for equivalent nodes");
                    continue;
                }
                let mut cur = v;
                while let Some((p, reason)) = prev[cur] {
                    match reason {
                        ProofReason::DirectEq(ev) => used.push(ev),
                        ProofReason::Cong(f1, f2, a1, a2) => {
                            work.push((f1, f2));
                            work.push((a1, a2));
                        }
                    }
                    cur = p;
                }
            }
            used.sort_unstable();
            used.dedup();
            used
        };

        // 1. Check falsified equalities whose sides became congruent.
        for &(v, l, r) in &self.eq_edges {
            if solver.val[v] < 0 && find(&mut parent, l) == find(&mut parent, r) {
                let used = explain(l, r);
                let mut cl = Vec::with_capacity(used.len() + 1);
                for ev in used {
                    cl.push(make_lit(ev, false));
                }
                cl.push(make_lit(v, true));
                debug_assert!(cl.iter().all(|&lit| solver.eval_lit(lit) < 0));
                return Some(cl);
            }
        }

        // 2. Check contradictory predicate atoms in the same equivalence class.
        let mut rep_pos: HashMap<usize, (usize, usize)> = HashMap::new();
        for &(v, nid) in &self.pred_nodes {
            if solver.val[v] > 0 {
                let r = find(&mut parent, nid);
                rep_pos.entry(r).or_insert((v, nid));
            }
        }
        for &(v, nid) in &self.pred_nodes {
            if solver.val[v] < 0 {
                let r = find(&mut parent, nid);
                if let Some(&(pv, pnid)) = rep_pos.get(&r) {
                    let used = explain(pnid, nid);
                    let mut cl = Vec::with_capacity(used.len() + 2);
                    for ev in used {
                        cl.push(make_lit(ev, false));
                    }
                    cl.push(make_lit(pv, false));
                    cl.push(make_lit(v, true));
                    debug_assert!(cl.iter().all(|&lit| solver.eval_lit(lit) < 0));
                    return Some(cl);
                }
            }
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Arc;

    #[test]
    fn tautology_filter_detects_propositional_and_congruence_validities_only() {
        let b = CanonicalTerm::<u32>::Bound;
        let g = CanonicalTerm::<u32>::Global;
        let imp = |x, y| CanonicalTerm::Imp(Arc::new(x), Arc::new(y));
        let and = |x, y| CanonicalTerm::And(Arc::new(x), Arc::new(y));
        let iff = |x, y| CanonicalTerm::Eq(CoreType::Prop, Arc::new(x), Arc::new(y));
        let eq = |x, y| CanonicalTerm::Eq(CoreType::Set, Arc::new(x), Arc::new(y));
        let app = |f, a| CanonicalTerm::App(Arc::new(f), Arc::new(a));
        let fa_o = |body| CanonicalTerm::Forall(CoreType::Prop, Arc::new(body));
        let fa_s = |body| CanonicalTerm::Forall(CoreType::Set, Arc::new(body));

        // 1. Metamath `ampbid`: ∀ph,ps,ch:$o. (ph => ps) => ((ph => (ps <=> ch)) => (ph => ch))
        let ampbid = fa_o(fa_o(fa_o(imp(
            imp(b(2), b(1)),
            imp(imp(b(2), iff(b(1), b(0))), imp(b(2), b(0))),
        ))));
        assert!(is_qf_euf_tautology(&ampbid));

        // 2. Metamath `apreq12d`: ∀ph:$o, A,B,C,D. (ph => A=B) => (ph => C=D) => ph => f(A,C)=f(B,D)
        let f2 = |x, y| app(app(g(10), x), y);
        let apreq12d = fa_o(fa_s(fa_s(fa_s(fa_s(imp(
            imp(b(4), eq(b(3), b(2))),
            imp(
                imp(b(4), eq(b(1), b(0))),
                imp(b(4), eq(f2(b(3), b(1)), f2(b(2), b(0)))),
            ),
        ))))));
        assert!(is_qf_euf_tautology(&apreq12d));

        // 3. Metamath `afneq1d`: ∀ph:$o, A,F,G. (ph => F=G) => ph => (P(F,A) <=> P(G,A))
        let p2 = |x, y| app(app(g(20), x), y);
        let afneq1d = fa_o(fa_s(fa_s(fa_s(imp(
            imp(b(3), eq(b(1), b(0))),
            imp(b(3), iff(p2(b(1), b(2)), p2(b(0), b(2)))),
        )))));
        assert!(is_qf_euf_tautology(&afneq1d));

        // 4. Non-tautology (commutativity): ∀A,B. f(A,B) = f(B,A) must return FALSE!
        let comm = fa_s(fa_s(eq(f2(b(1), b(0)), f2(b(0), b(1)))));
        assert!(!is_qf_euf_tautology(&comm));

        // 5. Non-tautology propositional: ∀ph,ps:$o. (ph => ps) => (ps => ph) must return FALSE!
        let bad_prop = fa_o(fa_o(imp(imp(b(1), b(0)), imp(b(0), b(1)))));
        assert!(!is_qf_euf_tautology(&bad_prop));

        // 6. Non-tautology conditional: ∀A,B. P(A,B) & Q(A,B) => R(A,B) must return FALSE!
        let cond = fa_s(fa_s(imp(
            and(p2(b(1), b(0)), app(g(21), b(1))),
            app(g(22), b(0)),
        )));
        assert!(!is_qf_euf_tautology(&cond));

        // 7. Propositional-extensionality congruence: ∀ph,ps:$o, A,B. (ph <=> ps) => cif(ph,A,B) = cif(ps,A,B)
        let cif = |c, x, y| app(app(app(g(30), c), x), y);
        let cif_cong = fa_o(fa_o(fa_s(fa_s(imp(
            iff(b(3), b(2)),
            eq(cif(b(3), b(1), b(0)), cif(b(2), b(1), b(0))),
        )))));
        assert!(is_qf_euf_tautology(&cif_cong));

        // 8. Memoized congruence explanation on repeated-arg chain.
        let f4 = |x: CanonicalTerm<u32>| {
            app(
                app(app(app(g(40), x.clone()), x.clone()), x.clone()),
                x,
            )
        };
        // 8 pairs (x_0..x_7, y_0..y_7) = 16 binders: x_i = b(15 - 2*i), y_i = b(14 - 2*i).
        let mut chain = eq(b(1), b(0));
        for i in (1..8usize).rev() {
            let xi = b(15 - 2 * i);
            let yi = b(14 - 2 * i);
            let xp = b(15 - 2 * (i - 1));
            let yp = b(14 - 2 * (i - 1));
            chain = imp(and(eq(xi, f4(xp)), eq(yi, f4(yp))), chain);
        }
        chain = imp(eq(b(15), b(14)), chain);
        for _ in 0..16 {
            chain = fa_s(chain);
        }
        assert!(is_qf_euf_tautology(&chain));

        // 9. Pure FOF propositional tautologies (`Set` binders only, e.g. HOL4 satTheory / Coq and_ind).
        let not = |x| CanonicalTerm::Not(Arc::new(x));
        let or = |x, y| CanonicalTerm::Or(Arc::new(x), Arc::new(y));
        let p1 = |x| app(g(50), x);
        // `∀t:Set. ~~P(t) <=> P(t)`
        let not_not = fa_s(iff(not(not(p1(b(0)))), p1(b(0))));
        assert!(is_qf_euf_tautology(&not_not));
        // `∀p,q,r:Set. (P(p) <=> (P(q) & P(r))) <=> ((P(p) | ~P(q) | ~P(r)) & (P(q) | ~P(p)) & (P(r) | ~P(p)))`
        let dc_conj = fa_s(fa_s(fa_s(iff(
            iff(p1(b(2)), and(p1(b(1)), p1(b(0)))),
            and(
                or(p1(b(2)), or(not(p1(b(1))), not(p1(b(0))))),
                and(or(p1(b(1)), not(p1(b(2)))), or(p1(b(0)), not(p1(b(2))))),
            ),
        ))));
        assert!(is_qf_euf_tautology(&dc_conj));
        // Ground propositional tautology (0 binders): `~(~P(c)) <=> P(c)`.
        let ground_nn = iff(not(not(p1(g(51)))), p1(g(51)));
        assert!(is_qf_euf_tautology(&ground_nn));
        // FOF non-tautology with repeated predicate atom: `∀x,y:Set. (P(x) => P(y)) => (P(y) => P(x))`.
        let fof_non_taut = fa_s(fa_s(imp(imp(p1(b(1)), p1(b(0))), imp(p1(b(0)), p1(b(1))))));
        assert!(!is_qf_euf_tautology(&fof_non_taut));
        // Monotone repeated-atom axiom `(P(x) => Q(x)) & (P(x) => R(x))` must skip CDCL fast (`ops < 32`)!
        let q1 = |x| app(g(52), x);
        let r1 = |x| app(g(53), x);
        let monotone = fa_s(and(imp(p1(b(0)), q1(b(0))), imp(p1(b(0)), r1(b(0)))));
        let (is_t, ops) = is_qf_euf_tautology_with_work(&monotone);
        assert!(!is_t && ops < 32, "monotone FOF axiom should skip CDCL, ops={ops}");
        // Single-occurrence biconditional `P(x) <=> Q(x)` must also skip CDCL fast (`ops < 32`)!
        let simple_iff = fa_s(iff(p1(b(0)), q1(b(0))));
        let (is_t2, ops2) = is_qf_euf_tautology_with_work(&simple_iff);
        assert!(!is_t2 && ops2 < 32, "single-occurrence iff should skip CDCL, ops={ops2}");
    }

    #[test]
    fn quantified_fol_tautology_filter_catches_miniscoping_validities_only() {
        let b = CanonicalTerm::<u32>::Bound;
        let g = CanonicalTerm::<u32>::Global;
        let not = |x| CanonicalTerm::Not(Arc::new(x));
        let and = |x, y| CanonicalTerm::And(Arc::new(x), Arc::new(y));
        let or = |x, y| CanonicalTerm::Or(Arc::new(x), Arc::new(y));
        let imp = |x, y| CanonicalTerm::Imp(Arc::new(x), Arc::new(y));
        let iff = |x, y| CanonicalTerm::Eq(CoreType::Prop, Arc::new(x), Arc::new(y));
        let app = |f, a| CanonicalTerm::App(Arc::new(f), Arc::new(a));
        let fa_s = |body| CanonicalTerm::Forall(CoreType::Set, Arc::new(body));
        let ex_s = |body| CanonicalTerm::Exists(CoreType::Set, Arc::new(body));
        let fa_o = |body| CanonicalTerm::Forall(CoreType::Prop, Arc::new(body));
        let p = |x| app(g(1), x);
        let q = |x| app(g(2), x);
        let r = |x, y| app(app(g(3), x), y);

        // 1. HOL4 `FORALL_AND_THM_`: `(∀x. P(x) & Q(x)) <=> (∀x. P(x)) & (∀x. Q(x))`
        let forall_and = iff(fa_s(and(p(b(0)), q(b(0)))), and(fa_s(p(b(0))), fa_s(q(b(0)))));
        assert!(is_qf_euf_tautology(&forall_and));

        // 2. HOL4 `OR_EXISTS_THM_`: `(∃x. P(x)) | (∃x. Q(x)) <=> (∃x. P(x) | Q(x))`
        let or_exists = iff(or(ex_s(p(b(0))), ex_s(q(b(0)))), ex_s(or(p(b(0)), q(b(0)))));
        assert!(is_qf_euf_tautology(&or_exists));

        // 3. HOL4 `LEFT_OR_EXISTS_THM_`: `∀y. (∃x. R(y, x)) | Q(y) <=> ∃x. R(y, x) | Q(y)`
        let left_or_exists = fa_s(iff(
            or(ex_s(r(b(1), b(0))), q(b(0))),
            ex_s(or(r(b(1), b(0)), q(b(1)))),
        ));
        assert!(is_qf_euf_tautology(&left_or_exists));

        // 4. HOL4 `NOT_EXISTS_THM_`: `~(∃x. P(x)) <=> ∀x. ~P(x)`
        let not_exists = iff(not(ex_s(p(b(0)))), fa_s(not(p(b(0)))));
        assert!(is_qf_euf_tautology(&not_exists));

        // 5. HOL4 `FORALL_SIMP_`: `∀ph:Prop. (∀x:Set. ph) <=> ph`
        let forall_simp = fa_o(iff(fa_s(b(1)), b(0)));
        assert!(is_qf_euf_tautology(&forall_simp));

        // 6. Metamath `aax_gen_ax`: `∀ph:Prop. ph => (∀x:Set. ph)`
        let aax_gen = fa_o(imp(b(0), fa_s(b(1))));
        assert!(is_qf_euf_tautology(&aax_gen));

        // 7. Non-tautology: `(∀x. P(x) | Q(x)) <=> (∀x. P(x)) | (∀x. Q(x))` is FALSE!
        let bad_forall_or = iff(fa_s(or(p(b(0)), q(b(0)))), or(fa_s(p(b(0))), fa_s(q(b(0)))));
        assert!(!is_qf_euf_tautology(&bad_forall_or));

        // 8. Non-tautology: `(∃x. P(x) & Q(x)) <=> (∃x. P(x)) & (∃x. Q(x))` is FALSE!
        let bad_exists_and = iff(ex_s(and(p(b(0)), q(b(0)))), and(ex_s(p(b(0))), ex_s(q(b(0)))));
        assert!(!is_qf_euf_tautology(&bad_exists_and));

        // 9. Non-tautology: `∀x. ∃y. R(x, y) <=> ∃y. ∀x. R(x, y)` (quantifier swap) is FALSE!
        let quant_swap = iff(fa_s(ex_s(r(b(1), b(0)))), ex_s(fa_s(r(b(0), b(1)))));
        assert!(!is_qf_euf_tautology(&quant_swap));

        // 10. Exponential shared-DAG atom inside quantified iff must abort fast within `MAX_Q_NORM_OPS`!
        let mut dag = Arc::new(b(0));
        for _ in 0..32 {
            dag = Arc::new(CanonicalTerm::App(
                Arc::new(CanonicalTerm::App(Arc::new(g(9)), dag.clone())),
                dag,
            ));
        }
        let dag_atom = CanonicalTerm::App(Arc::new(g(1)), dag);
        let dag_quant_iff = iff(fa_s(dag_atom.clone()), fa_s(dag_atom));
        let (is_t, ops) = is_qf_euf_tautology_with_work(&dag_quant_iff);
        assert!(!is_t && ops <= 1 + MAX_SCAN_NODES + MAX_Q_NORM_OPS + 16, "ops={ops}");
    }

    #[test]
    fn guarded_and_conjunctive_hol_tautologies_pruned_soundly() {
        let g = |i: u32| CanonicalTerm::Global(i);
        let b = |i: usize| CanonicalTerm::Bound(i);
        let app = |f, a| CanonicalTerm::App(Arc::new(f), Arc::new(a));
        let eq = |a, c| CanonicalTerm::Eq(CoreType::Set, Arc::new(a), Arc::new(c));
        let iff = |a, c| CanonicalTerm::Eq(CoreType::Prop, Arc::new(a), Arc::new(c));
        let imp = |a, c| CanonicalTerm::Imp(Arc::new(a), Arc::new(c));
        let and = |a, c| CanonicalTerm::And(Arc::new(a), Arc::new(c));
        let not = |a| CanonicalTerm::Not(Arc::new(a));
        let fa_s = |body| CanonicalTerm::Forall(CoreType::Set, Arc::new(body));
        let fa_o = |body| CanonicalTerm::Forall(CoreType::Prop, Arc::new(body));
        let ex_s = |body| CanonicalTerm::Exists(CoreType::Set, Arc::new(body));
        let guard = |x| app(g(1), x);

        // 1. Guarded symmetry: `∀x. g(x) ⇒ ∀y. g(y) ⇒ (x = y ⇔ y = x)`
        let guarded_sym = fa_s(imp(
            guard(b(0)),
            fa_s(imp(guard(b(0)), iff(eq(b(1), b(0)), eq(b(0), b(1))))),
        ));
        assert!(is_qf_euf_tautology(&guarded_sym));

        // 2. Guarded reflexivity truth equivalence: `∀x. g(x) ⇒ (x = x ⇔ ⊤)`
        let guarded_refl = fa_s(imp(guard(b(0)), iff(eq(b(0), b(0)), CanonicalTerm::Truth)));
        assert!(is_qf_euf_tautology(&guarded_refl));

        // 3. Conjunctive HOL4 Boolean tautology: `(∀t:$o. ¬¬t ⇔ t) ∧ (¬⊤ ⇔ ⊥) ∧ (¬⊥ ⇔ ⊤)`
        let conj_bool = and(
            fa_o(iff(not(not(b(0))), b(0))),
            and(
                iff(not(CanonicalTerm::Truth), CanonicalTerm::Falsum),
                iff(not(CanonicalTerm::Falsum), CanonicalTerm::Truth),
            ),
        );
        assert!(is_qf_euf_tautology(&conj_bool));

        // 4. Negative soundness checks: non-tautologies must NEVER be dropped!
        let bad_eq = fa_s(imp(guard(b(0)), fa_s(imp(guard(b(0)), eq(b(1), b(0))))));
        assert!(!is_qf_euf_tautology(&bad_eq));
        let bad_ex = fa_s(imp(guard(b(0)), ex_s(guard(b(0)))));
        assert!(!is_qf_euf_tautology(&bad_ex));
    }
}
