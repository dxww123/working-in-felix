//! A finite prefix suffices to capture full shapes of the usual small
//! clauses. Stop at the first omitted node, including for wide inputs.
use crate::engines::superposition::term::{FoAtom, FoLit, FoTerm};

pub(super) const MAX_NODES: usize = 64;
type Node = [u32; 3];

fn push(nodes: &mut Vec<Node>, kind: u32, id: u32, arity: usize) -> bool {
    if nodes.len() == MAX_NODES {
        return false;
    }
    let Ok(arity) = u32::try_from(arity) else {
        return false;
    };
    nodes.push([kind, id, arity]);
    true
}

fn term(nodes: &mut Vec<Node>, t: &FoTerm) -> bool {
    match t {
        FoTerm::Var(v) => push(nodes, 0, v.index(), 0),
        FoTerm::App(f, args) => {
            push(nodes, 1, f.0, args.len()) && args.iter().all(|x| term(nodes, x))
        }
    }
}

pub(super) fn encode(lits: &[FoLit]) -> (Vec<Node>, bool) {
    // Literal weights use cached subtree sizes and include the atom root.
    let mut size = 0usize;
    for lit in lits {
        size = MAX_NODES.min(size.saturating_add(lit.weight()));
        if size == MAX_NODES {
            break;
        }
    }
    let mut nodes = Vec::with_capacity(size);
    let complete = lits.iter().all(|lit| {
        let sign = u32::from(!lit.positive);
        match &lit.atom {
            FoAtom::Eq(l, r) => {
                push(&mut nodes, 2 + sign, 0, 2) && term(&mut nodes, l) && term(&mut nodes, r)
            }
            FoAtom::Pred(p, args) => {
                push(&mut nodes, 4 + sign, p.0, args.len())
                    && args.iter().all(|x| term(&mut nodes, x))
            }
        }
    });
    (nodes, !complete)
}

#[test]
fn repeated_variables_and_exact_prefix_bound() {
    use crate::engines::superposition::term::{SymId, VarId};
    let x = FoTerm::Var(VarId(7));
    let lit = FoLit {
        positive: false,
        atom: FoAtom::Eq(x.clone(), FoTerm::app(SymId(8), [x])),
    };
    let (prefix, truncated) = encode(std::slice::from_ref(&lit));
    assert_eq!(prefix, [[3, 0, 2], [0, 7, 0], [1, 8, 1], [0, 7, 0]]);
    assert!(!truncated);
    let mut many = vec![lit.clone(); MAX_NODES / 4];
    let (all, partial) = encode(&many);
    assert!(!partial);
    many.push(lit);
    assert_eq!(encode(&many), (all, true));
}
