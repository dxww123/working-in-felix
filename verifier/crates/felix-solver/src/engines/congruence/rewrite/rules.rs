//! Compile only the first-order cases supported by the rewriter. Keep
//! lexical binder order separate from the direction of an equation.
use super::*;

#[derive(Eq, PartialEq, Ord, PartialOrd)]
enum Head<G> {
    Global(G, usize),
    Local(usize, usize),
}

/// A Set-valued pattern variable cannot be applied to arguments. The rigid
/// head and arity are therefore stable under every eligible substitution.
fn head<G: Clone>(mut term: &CanonicalTerm<G>, binders: usize) -> Option<Head<G>> {
    let mut arity = 0;
    while let CanonicalTerm::App(f, _) = term {
        arity += 1;
        term = f;
    }
    match term {
        CanonicalTerm::Global(g) => Some(Head::Global(g.clone(), arity)),
        CanonicalTerm::Bound(i) => Some(Head::Local(i.checked_sub(binders)?, arity)),
        _ => None,
    }
}

pub(super) struct Rules<G> {
    pub all: Vec<DirectedRwRule<G>>,
    index: BTreeMap<Head<G>, Vec<usize>>,
}

impl<G: Clone + Ord> Rules<G> {
    pub fn eligible(&self, term: &CanonicalTerm<G>) -> &[usize] {
        head(term, 0)
            .and_then(|key| self.index.get(&key))
            .map_or(&[], Vec::as_slice)
    }
}

struct Prefix<G> {
    steps: Vec<RwPeelStep>,
    guards: Vec<CanonicalTerm<G>>,
    vars: u32,
    binders: usize,
}

fn peel<'a, G: Clone + Ord>(
    mut term: &'a CanonicalTerm<G>,
    work: &mut Work<'_>,
) -> Search<Option<(Prefix<G>, &'a CanonicalTerm<G>)>> {
    let mut binders = 0;
    let mut steps = Vec::new();
    let mut raw = Vec::new();
    loop {
        match term {
            CanonicalTerm::Forall(CoreType::Set, body) if binders < MAX_RW_BINDERS => {
                steps.push(RwPeelStep::Forall(binders));
                binders += 1;
                term = body;
            }
            CanonicalTerm::Imp(g, body) if raw.len() < MAX_RW_GUARDS => {
                steps.push(RwPeelStep::Imp(raw.len()));
                raw.push((binders, g.as_ref()));
                term = body;
            }
            CanonicalTerm::Eq(CoreType::Set, ..) => break,
            CanonicalTerm::Global(_) | CanonicalTerm::App(..)
                if !raw.is_empty() && raw.len() <= 4 =>
            {
                break
            }
            _ => return Ok(None),
        }
        work.visit(1)?;
    }
    let mut vars = 0;
    let mut guards = Vec::with_capacity(raw.len());
    for (depth, g) in raw {
        // A binder inserted after this guard increases its de Bruijn index
        // and the binder count equally, preserving its outer-to-inner slot.
        let info = pattern(g, depth, work)?;
        if !info.guard {
            return Ok(None);
        }
        vars |= info.vars;
        guards.push(if depth == binders {
            g.clone()
        } else {
            felix_core::shift_canonical(binders - depth, 0, g)
        });
    }
    Ok(Some((
        Prefix {
            steps,
            guards,
            vars,
            binders,
        },
        term,
    )))
}

pub(super) fn compile<G: Clone + Ord>(
    facts: &[ExtractedFact<'_, G>],
    work: &mut Work<'_>,
) -> Search<(Rules<G>, GuardProver<G>)> {
    let mut all = Vec::new();
    let mut horns = Vec::new();
    let mut quantified = false;
    for (fact_idx, f) in facts.iter().enumerate() {
        work.visit(1)?;
        let Some((prefix, tail)) = peel(f.term, work)? else {
            continue;
        };
        let Prefix {
            steps,
            guards,
            vars,
            binders,
        } = prefix;
        if let CanonicalTerm::Eq(CoreType::Set, l, r) = tail {
            let a = pattern(l, binders, work)?;
            let b = pattern(r, binders, work)?;
            if !a.expr || !b.expr || l == r {
                continue;
            }
            quantified |= binders > 0;
            // Substitution of a leaf cannot decrease the occurrence count.
            // Neither direction can connect two admissible search states.
            if a.size > MAX_RW_TERM_SIZE || b.size > MAX_RW_TERM_SIZE {
                continue;
            }
            for (pat, repl, src, dst, flipped) in [(l, r, &a, &b, false), (r, l, &b, &a, true)] {
                if matches!(pat.as_ref(),CanonicalTerm::Bound(i) if *i<binders)
                    || ((dst.vars | vars) & !src.vars) != 0
                {
                    continue;
                }
                let priority = src.priority(dst);
                if priority <= 2 || dst.size <= src.size + 4 {
                    all.push(DirectedRwRule {
                        fact_idx,
                        num_binders: binders,
                        peel_steps: steps.clone(),
                        guards: guards.clone(),
                        flipped,
                        pat: pat.as_ref().clone(),
                        repl: repl.as_ref().clone(),
                        priority,
                        repl_size: dst.size,
                    });
                }
            }
        } else {
            let info = pattern(tail, binders, work)?;
            if !info.expr {
                continue;
            }
            let backward_ok = matches!(tail, CanonicalTerm::App(..))
                && (vars & !info.vars) == 0
                && info.vars != 0;
            let forward_ok =
                (1..=2).contains(&guards.len()) && (info.vars & !vars) == 0 && vars != 0;
            if backward_ok || forward_ok {
                horns.push(HornGuardRule {
                    fact_idx,
                    num_binders: binders,
                    peel_steps: steps,
                    guards,
                    head: tail.clone(),
                    backward_ok,
                    forward_ok,
                });
            }
        }
    }
    if !quantified || all.is_empty() {
        return Err(IncompleteReason::Saturated);
    }
    all.sort_by_key(|r| (r.priority, !r.guards.is_empty(), r.repl_size));
    let mut index = BTreeMap::<Head<G>, Vec<usize>>::new();
    for (i, rule) in all.iter().enumerate() {
        if let Some(key) = head(&rule.pat, rule.num_binders) {
            index.entry(key).or_default().push(i);
        }
    }
    let mut ground = BTreeMap::new();
    if all.iter().any(|rule| !rule.guards.is_empty()) {
        for (i, f) in facts.iter().enumerate() {
            work.visit(1)?;
            if matches!(
                f.term,
                CanonicalTerm::Global(_)
                    | CanonicalTerm::App(..)
                    | CanonicalTerm::Eq(CoreType::Set, ..)
            ) {
                ground
                    .entry(f.term.clone())
                    .or_insert_with(|| Arc::new(Guard::Fact(i)));
            }
        }
    } else {
        horns.clear();
    }
    Ok((Rules { all, index }, GuardProver::new(horns, ground, work)?))
}
