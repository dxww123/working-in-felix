use super::*;
use crate::engines::superposition::term::{ProtoTerm, SORT_SET};
use felix_core::{CanonicalTerm::*, CoreType::Set};

fn fixture() -> (SymTable<u32>, FoTerm, FoTerm, FoTerm) {
    let mut table = SymTable::new();
    let a = FoTerm::app(table.intern(Global(0), 0), []);
    let f = table.intern(Lam(Set, Bound(0).into()), 1);
    let sk = table.intern_skolem(Set, vec![SORT_SET], true, ProtoTerm::Closed(Truth));
    let x = FoTerm::app(sk, [a.clone()]);
    let y = FoTerm::app(sk, [FoTerm::app(f, [a.clone()])]);
    (table, x, y, a)
}

#[test]
fn same_and_deleted_negative_equality_link_the_reduced_witness() {
    let (table, x, y, a) = fixture();
    let first = FoLit::neg(FoAtom::Eq(y.clone(), a.clone()));
    let after = FoLit::neg(FoAtom::Eq(x.clone(), a));
    let mut scan = SkolemScan::default();
    record_rewrites(
        &[first],
        &[HoLitAction::BetaSame(0)],
        &[after],
        &table,
        &mut scan,
    );
    assert_eq!(scan.rewrite_pairs, [(x.clone(), y.clone())].into());
    let deleted = FoLit::neg(FoAtom::Eq(x.clone(), y.clone()));
    let mut scan = SkolemScan::default();
    record_rewrites(
        &[deleted],
        &[HoLitAction::DeleteEqRefl],
        &[],
        &table,
        &mut scan,
    );
    assert_eq!(scan.rewrite_pairs, [(x, y)].into());
}

#[test]
fn flipped_predicate_changes_polarity_and_atom_but_does_not_swap_arguments() {
    let (mut table, x, y, a) = fixture();
    let neg_eq = Not(Eq(Set, Bound(0).into(), Global(0).into()).into());
    let p = table.intern(Lam(Set, neg_eq.into()), 1);
    let first = FoLit::neg(FoAtom::pred(p, [y.clone()]));
    let after = FoLit {
        positive: true,
        atom: FoAtom::Eq(x.clone(), a),
    };
    let mut scan = SkolemScan::default();
    record_rewrites(
        &[first],
        &[HoLitAction::BetaFlip(0)],
        &[after],
        &table,
        &mut scan,
    );
    assert_eq!(scan.rewrite_pairs, [(x, y)].into());
}

#[test]
fn do_not_cross_match_unchanged_distinct_or_ambiguous_witnesses() {
    let (mut table, x, y, a) = fixture();
    let sk = table.intern_skolem(Set, vec![SORT_SET], true, ProtoTerm::Closed(Truth));
    let other = FoTerm::app(sk, [a.clone()]);
    let first = FoLit::neg(FoAtom::Eq(x.clone(), y.clone()));
    let mut scan = SkolemScan::default();
    record_rewrites(
        &[first.clone()],
        &[HoLitAction::Keep(0)],
        &[first.clone()],
        &table,
        &mut scan,
    );
    let after = FoLit::neg(FoAtom::Eq(other.clone(), y));
    record_rewrites(
        &[first.clone()],
        &[HoLitAction::BetaSame(0)],
        &[after],
        &table,
        &mut scan,
    );
    let p = table.intern(Global(5), 1);
    let after = FoLit::neg(FoAtom::pred(p, [x]));
    record_rewrites(
        &[first],
        &[HoLitAction::BetaFlip(0)],
        &[after],
        &table,
        &mut scan,
    );
    assert!(scan.rewrite_pairs.is_empty());
}
