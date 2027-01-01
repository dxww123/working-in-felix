use super::*;
use crate::declaration::audit_tests::parse;
use crate::kernel_helpers::{empty, eq_set};

fn module(owner: u32, source: &str) -> ModuleArtifact {
    let mut driver = ModuleDriver::new();
    driver.enter_module(owner, &[owner]).unwrap();
    driver.set_internal_solver_config(felix_solver::SolverConfig::enabled_default());
    driver.check_blocks(&parse(source), false).unwrap();
    driver.finish_module().unwrap()
}

fn selected(driver: &ModuleDriver) -> Vec<String> {
    let ctx = ProofContext::root(driver.foundation.clone(), driver.closure.global_typing());
    let goal = ctx.scoped_term(&eq_set(empty(), empty())).unwrap();
    driver
        .collect_eligible_internal_lemmas(&ctx, &goal, &[], &[])
        .into_iter()
        .map(|(name, _)| name)
        .collect()
}

#[test]
fn inherited_index_respects_consumer_order_before_formula_deduplication() {
    let first = module(
        1,
        r"
        \begin{axiom}\label{first} For all $x$ we have $x=x$. \end{axiom}
        \begin{theorem}\label{zeta} $\emptyset=\emptyset$. \end{theorem}
        \begin{theorem}\label{alpha} For all $x,y$ we have $x=x$ and $y=y$. \end{theorem}",
    );
    let second = module(
        11,
        r"
        \begin{theorem}\label{second} For all $x$ we have $x=x$. \end{theorem}",
    );
    let mask = Arc::new(ModuleMask::from_ids(&[1, 11, 16]));
    let mut middle = ModuleDriver::from_imports(16, mask, &[&second, &first]).unwrap();
    middle.set_search_order(&[1, 11, 16]).unwrap();
    assert_eq!(selected(&middle), ["first", "zeta", "alpha"]);
    assert!(!middle.authorities().get("first").unwrap().safety.is_clean());
    let (artifact, seed) = middle.finish_module_with_seed().unwrap();
    let mask = Arc::new(ModuleMask::from_ids(&[1, 11, 16, 17]));
    let seed = Arc::new(seed);
    for mut consumer in [
        ModuleDriver::from_imports(17, mask.clone(), &[&artifact, &first, &second]).unwrap(),
        ModuleDriver::from_seed_and_deltas(17, mask, seed, &[]).unwrap(),
    ] {
        // This consumer reaches 11 before visiting the middle module.
        consumer.set_search_order(&[11, 1, 16, 17]).unwrap();
        assert_eq!(selected(&consumer), ["second", "zeta", "alpha"]);
        assert!(consumer
            .authorities()
            .get("second")
            .unwrap()
            .safety
            .is_clean());
        let idx = consumer.eligible_lemma_index.borrow();
        let bucket: Vec<_> = idx
            .zero_concl
            .iter()
            .map(|&i| consumer.current_module_lemmas[i].1.as_str())
            .collect();
        assert_eq!(bucket, ["second", "first", "zeta", "alpha"]);
        drop(idx);
        // The same cached index can return to the identity view.
        consumer.set_search_order(&[1, 11, 16, 17]).unwrap();
        assert_eq!(selected(&consumer), ["first", "zeta", "alpha"]);
    }
}

#[test]
fn ranking_cannot_add_hide_or_duplicate_owners() {
    let mut d = ModuleDriver::new();
    let sparse = 1 << 30;
    d.enter_module(4, &[sparse, 1, 4]).unwrap();
    d.set_search_order(&[sparse, 1, 4]).unwrap();
    for invalid in [
        &[sparse, 4][..],
        &[sparse, 4, 1],
        &[sparse, 1, 1, 4],
        &[sparse, 1, 7, 4],
        &[sparse, 1, BUILTIN_MODULE_ID, 4],
    ] {
        assert!(d.set_search_order(invalid).is_err());
        assert!(d.search_order.owner(sparse) < d.search_order.owner(1));
        assert!(!d.is_module_visible(7));
    }
}
