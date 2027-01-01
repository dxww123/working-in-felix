use super::*;
use crate::declaration::tests::{boot_driver_with_prelude, check_snippet};

fn empty_worker(owner: u32) -> ModuleDriver {
    ModuleDriver::from_imports(owner, Arc::new(ModuleMask::from_ids(&[owner])), &[]).unwrap()
}

// The two arguments of the commutation predicate agree on the definiens.
// Only the first one is the result position when the equation is transported.
const CONTEXTUAL_RESULT_VOCABULARY: &str = r"
\begin{signature}\label{graph_application}
    $\apply{f}{x}$ is a set.
\end{signature}
\begin{struct}\label{sample_magma}
    A sample magma $A$ is a onesorted structure equipped with
    \begin{enumerate}
        \item $\samplecombine$;
    \end{enumerate}.
\end{struct}
\begin{abbreviation}\label{sample_product}
    %! infixl 4
    $a\sampledot b = \samplecombine(a,b)$.
\end{abbreviation}
\begin{abbreviation}\label{sample_commutes}
    $a$ commutes with $b$ iff $a\sampledot b = b\sampledot a$.
\end{abbreviation}";

#[test]
fn contextual_result_is_proved_and_usable_after_import_and_cache_restore() {
    let mut lexicon = felix_syntax::Lexicon::builtins();
    let mut producer = empty_worker(1);
    check_snippet(&mut producer, &mut lexicon, CONTEXTUAL_RESULT_VOCABULARY).unwrap();
    check_snippet(
        &mut producer,
        &mut lexicon,
        r"\begin{definition}\label{sample_value}
            Let $A$ be a sample magma.
            Let $X$ be a set.
            $\samplevalue{A}{X}=X$, which is a set that commutes with $X$.
          \end{definition}",
    )
    .unwrap();
    let producer = producer.finish_module().unwrap();
    let relocated = ModuleArtifact::restore_verified_exports(
        &producer.encode_verified_exports(&[]).unwrap(),
        7,
        &[],
        DecoderLimits::standard(),
    )
    .unwrap();
    for imported in [&producer, &relocated] {
        let mut consumer = ModuleDriver::from_imports(
            2,
            Arc::new(ModuleMask::from_ids(&[imported.owner, 2])),
            &[imported],
        )
        .unwrap();
        let result = consumer
            .notions
            .rules
            .iter()
            .find(|rule| rule.theorem_name == "\0result:sample_value_result")
            .expect("the result is published as a rule");
        assert_eq!(result.forall_count, 2);
        assert_eq!(result.premise_count, 1);
        assert_eq!(result.family, NotionRegistrationFamily::WholeConclusion);
        let mut body = result.statement.term();
        while let CanonicalTerm::Forall(_, next) | CanonicalTerm::Imp(_, next) = body {
            body = next;
        }
        assert!(matches!(body, CanonicalTerm::Eq(CoreType::Set, l, r) if l != r));
        check_snippet(
            &mut consumer,
            &mut lexicon,
            r"\begin{proposition}\label{uses_sample_value}
                Let $A$ be a sample magma.
                Let $X$ be a set.
                Then $\samplevalue{A}{X}$ commutes with $X$.
              \end{proposition}
              \begin{proof} Follows by notion. \end{proof}",
        )
        .unwrap();
        assert!(consumer.emitted_requests().is_empty());
    }
}

#[test]
fn contextual_result_must_hold_of_the_body_before_registration() {
    let mut lexicon = felix_syntax::Lexicon::builtins();
    let mut driver = empty_worker(1);
    check_snippet(&mut driver, &mut lexicon, CONTEXTUAL_RESULT_VOCABULARY).unwrap();
    let before = driver.notions.rules.len();
    let failure = check_snippet(
        &mut driver,
        &mut lexicon,
        r"\begin{definition}\label{bad_value}
            Let $A$ be a sample magma.
            Let $X,Y$ be sets.
            $\badvalue{A}{X}{Y}=X$, which is a set that commutes with $Y$.
          \end{definition}",
    )
    .unwrap_err();
    assert!(
        matches!(failure, crate::CheckingError::ProofStepMismatch(_)),
        "{failure:?}"
    );
    assert_eq!(driver.notions.rules.len(), before);
    assert!(driver.emitted_requests().is_empty());
}

#[test]
fn verified_exports_keep_internal_names_stable_when_slots_change() {
    let generate = |owner, path| {
        let mut driver = empty_worker(owner);
        let names = crate::certificates::GlobalNames::new([(owner, [path; 32])]).unwrap();
        driver.configure_owned_proofs(Arc::new(names), false, None);
        let id = GlobalId((u64::from(owner) << 32) | 7);
        let name = driver.anonymous_global_name("def", id);
        let anonymous = driver.allocate_anonymous_authority_key(&name);
        (name, anonymous)
    };
    assert_eq!(generate(3, 0), generate(123, 0));
    assert_ne!(generate(3, 0), generate(3, 1));
}

#[test]
fn verified_exports_remap_and_rebind_the_entire_import_chain() {
    let limits = DecoderLimits::standard();
    let mask = |ids: &[u32]| Arc::new(ModuleMask::from_ids(ids));
    let (driver, mut lexicon) = boot_driver_with_prelude();
    let base = driver.finish_module().unwrap();
    let mut driver = ModuleDriver::from_imports(3, mask(&[0, 3]), &[&base]).unwrap();
    check_snippet(
        &mut driver,
        &mut lexicon,
        r"\begin{definition}\label{slot_def} $\slotconstant = \emptyset$. \end{definition}
          \begin{struct}\label{cache_box}
          A cachebox $B$ is a onesorted structure equipped with
          \begin{enumerate}\item a set $\cachevalue[B]$;\end{enumerate}.
          \end{struct}",
    )
    .unwrap();
    let first = driver.finish_module().unwrap();
    let mut driver = ModuleDriver::from_imports(6, mask(&[0, 3, 6]), &[&base, &first]).unwrap();
    check_snippet(
        &mut driver,
        &mut lexicon,
        r"\begin{theorem}\label{slot_eq} $\slotconstant = \emptyset$. \end{theorem}
          \begin{proof} Follows by \obv{slot_def}. \end{proof}",
    )
    .unwrap();
    let second = driver.finish_module().unwrap();
    let a = base.encode_verified_exports(&[]).unwrap();
    let b = first.encode_verified_exports(&[&base]).unwrap();
    let c = second.encode_verified_exports(&[&first, &base]).unwrap();
    let base = ModuleArtifact::restore_verified_exports(&a, 90, &[], limits).unwrap();
    let first = ModuleArtifact::restore_verified_exports(&b, 10, &[&base], limits).unwrap();
    let second =
        ModuleArtifact::restore_verified_exports(&c, 12, &[&first, &base], limits).unwrap();
    let visible = mask(&[10, 12, 90, 5]);
    let mut consumer =
        ModuleDriver::from_imports(5, visible.clone(), &[&base, &first, &second]).unwrap();
    assert!(consumer.facts().contains_key("slot_eq"));
    check_snippet(
        &mut consumer,
        &mut lexicon,
        r"\begin{theorem}\label{cached_field}
          Let $B$ be a cachebox. Then $\cachevalue[B]=\cachevalue[B]$.
          \end{theorem}\begin{proof} Follows. \end{proof}",
    )
    .unwrap();
    let other_base = ModuleArtifact::restore_verified_exports(&a, 90, &[], limits).unwrap();
    assert!(ModuleDriver::from_imports(5, visible, &[&other_base, &first, &second]).is_err());
    assert!(
        ModuleArtifact::restore_verified_exports(&c, 12, &[&first, &other_base], limits).is_err()
    );
    assert!(ModuleArtifact::restore_verified_exports(&c, 12, &[&first, &first], limits).is_err());
    assert!(ModuleArtifact::restore_verified_exports(&c, 12, &[&first], limits).is_err());
}

#[test]
fn verified_exports_require_clean_complete_versioned_records() {
    let module = empty_worker(7).finish_module().unwrap();
    let good = module.encode_verified_exports(&[]).unwrap();
    let mut legacy = good.clone();
    legacy[..8].copy_from_slice(b"FLXMOD06");
    let limits = DecoderLimits::standard();
    let restore = |bytes: &[u8]| ModuleArtifact::restore_verified_exports(bytes, 1, &[], limits);
    assert!(restore(&good).is_ok());
    assert!(restore(&legacy).is_err());
    assert!(restore(&good[..good.len() - 1]).is_err());
    assert!(restore(&[good.as_slice(), &[1]].concat()).is_err());
    assert!(matches!(
        ModuleArtifact::restore_verified_exports(
            &good,
            1,
            &[],
            DecoderLimits {
                maximum_nodes: 1,
                ..limits
            }
        ),
        Err(ModuleArtifactCodecError::Limit(_))
    ));
    let mut driver = empty_worker(7);
    check_snippet(
        &mut driver,
        &mut felix_syntax::Lexicon::builtins(),
        r"\begin{axiom}\label{cached_axiom} For all $x$ we have $x=x$. \end{axiom}",
    )
    .unwrap();
    assert!(driver
        .finish_module()
        .unwrap()
        .encode_verified_exports(&[])
        .is_err());
}

#[test]
fn term_codec_preserves_sharing_and_enforces_expanded_check_work() {
    let mut term = CanonicalTerm::Truth;
    for _ in 0..80 {
        let child = Arc::new(term);
        term = CanonicalTerm::And(child.clone(), child);
    }
    let mut out = Encoder::default();
    out.write(&term);
    assert!(out.bytes.len() < 1000);
    let mut input = Decoder {
        bytes: &out.bytes,
        position: 0,
        budget: DecoderBudget::new(DecoderLimits::standard()),
        depth: 0,
        terms: Vec::new(),
        last_term_height: 0,
        typing: GlobalTyping::from_lookup(|_| None),
        imports: None,
        imported_objects: HashMap::new(),
        local_objects: BTreeMap::new(),
        references: BTreeSet::new(),
        owner: 0,
    };
    let restored = input.read::<CanonicalTerm<GlobalId>>().unwrap();
    assert_eq!(input.last_term_height, 82);
    assert!(input
        .checked(&CoreContext::empty(), &CoreType::Prop, &restored)
        .is_err());
}
