use std::collections::{BTreeMap, HashMap, HashSet};
use std::ptr;

use felix_core::{
    CanonicalTerm, CoreContext, CoreType, DecoderBudget, DecoderLimits, ScopedCheckedCore,
};

use super::{check_depth, wire as w, CertificateError::Invalid, ProofRecord, Result};
use crate::derivation::{DerivationNode, KernelDerivation};

/// Encode one independently decodable frame. The callback supplies a stable,
/// injective name for each global, including globals hidden in typing evidence.
pub fn encode<G: Clone + Ord>(
    records: &[ProofRecord<G>],
    global: impl FnMut(&G) -> Option<Vec<u8>>,
    limits: DecoderLimits,
) -> Result<Vec<u8>> {
    let mut encoder = encoder::<_, _, false>(global, limits);
    encoder.bytes(w::MAGIC)?;
    encoder.list(records.len())?;
    for record in records {
        encoder.record(record)?;
    }
    encoder.bytes(&[w::END])?;
    Ok(encoder.data)
}

pub(super) fn encode_input<G: Clone + Ord>(
    input: &super::diagnostic::Input<G>,
    global: impl FnMut(&G) -> Option<Vec<u8>>,
    limits: DecoderLimits,
) -> Result<Vec<u8>> {
    let mut encoder = encoder::<_, _, true>(global, limits);
    encoder.bytes(w::INPUT_MAGIC)?;
    let mut fields = vec![
        encoder.context(&input.context)?,
        encoder.scope(&input.goal)?,
    ];
    encoder.premises(&mut fields, &input.hypotheses, &input.imports)?;
    encoder.entry(w::INPUT, &fields)?;
    encoder.bytes(&[w::END])?;
    Ok(encoder.data)
}

fn encoder<'a, G, F, const INPUT: bool>(
    global: F,
    limits: DecoderLimits,
) -> Encoder<'a, G, F, INPUT> {
    Encoder {
        global,
        budget: DecoderBudget::new(limits),
        data: Vec::new(),
        names: HashSet::new(),
        globals: BTreeMap::new(),
        types: HashMap::new(),
        type_ids: HashMap::new(),
        contexts: HashMap::new(),
        terms: HashMap::new(),
        term_ids: HashMap::new(),
        evidence: HashMap::new(),
        evidence_ids: HashMap::new(),
        scopes: HashMap::new(),
        proofs: HashMap::new(),
    }
}

// Pointer keys refer exclusively to nodes borrowed from the input for the
// lifetime of this encoder. Their addresses are never written to the frame.
struct Encoder<'a, G, F, const INPUT: bool> {
    global: F,
    budget: DecoderBudget,
    data: Vec<u8>,
    names: HashSet<Vec<u8>>,
    globals: BTreeMap<&'a G, (u32, &'a CoreType)>,
    types: HashMap<*const CoreType, Id>,
    type_ids: HashMap<Syntax, u32>,
    contexts: HashMap<(u32, u32), u32>,
    evidence: HashMap<*const [(G, CoreType)], u32>,
    evidence_ids: HashMap<Vec<u32>, u32>,
    terms: HashMap<*const CanonicalTerm<G>, Id>,
    term_ids: HashMap<Syntax, u32>,
    scopes: HashMap<[u32; 4], u32>,
    proofs: HashMap<*const DerivationNode<G>, Id>,
}

// All ordinary syntax nodes have at most three u32 fields. Four words
// accommodate the signed integer literal, the only larger fixed-size field.
#[derive(PartialEq, Eq, Hash)]
struct Syntax(u8, [u32; 4]);

#[derive(Clone, Copy)]
struct Id {
    index: u32,
    height: u64,
}

fn index(n: usize) -> Result<u32> {
    u32::try_from(n).map_err(|_| Invalid("index overflow"))
}

/// Iterative postorder with memoized subtree heights. Even an already emitted
/// subtree must fit beneath its new parent.
struct Postorder<'a, T> {
    stack: Vec<(&'a T, bool, u64)>,
    limits: DecoderLimits,
}

impl<'a, T> Postorder<'a, T> {
    fn new(root: &'a T, limits: DecoderLimits) -> Self {
        Self {
            stack: vec![(root, false, 1)],
            limits,
        }
    }

    fn next(
        &mut self,
        known: impl Fn(&T) -> Option<Id>,
        children: impl Fn(&'a T) -> Vec<&'a T>,
    ) -> Result<Option<(&'a T, u64)>> {
        while let Some((node, ready, depth)) = self.stack.pop() {
            if known(node).is_some() {
                continue;
            }
            check_depth(self.limits, depth)?;
            if ready {
                let mut height = 1;
                for child in children(node) {
                    height = height.max(1 + known(child).ok_or(Invalid("missing child"))?.height);
                }
                check_depth(self.limits, height)?;
                return Ok(Some((node, height)));
            }
            self.stack.push((node, true, depth));
            self.stack.extend(
                children(node)
                    .into_iter()
                    .rev()
                    .map(|c| (c, false, depth + 1)),
            );
        }
        Ok(None)
    }
}

impl<'a, G: Clone + Ord, F: FnMut(&G) -> Option<Vec<u8>>, const INPUT: bool>
    Encoder<'a, G, F, INPUT>
{
    fn bytes(&mut self, bytes: &[u8]) -> Result<()> {
        self.budget.admit_input(bytes.len() as u128)?;
        self.data.extend_from_slice(bytes);
        Ok(())
    }

    fn entry(&mut self, tag: u8, fields: &[u32]) -> Result<()> {
        self.budget.charge_nodes(1)?;
        self.bytes(&[tag])?;
        for field in fields {
            self.bytes(&field.to_le_bytes())?;
        }
        Ok(())
    }

    // A proof embedded after decoding can have a different allocation pattern
    // for its terms, types and evidence. Intern their exact wire content, while
    // keeping proof-node identity (and thus the kernel's memo behavior) intact.
    fn syntax(&mut self, tag: u8, fields: &[u32]) -> Result<u32> {
        let mut key = Syntax(tag, [0; 4]);
        key.1[..fields.len()].copy_from_slice(fields);
        let table = if matches!(tag, w::PROP | w::SET | w::ARROW) {
            &mut self.type_ids
        } else {
            &mut self.term_ids
        };
        if let Some(id) = table.get(&key) {
            return Ok(*id);
        }
        let id = index(table.len())?;
        table.insert(key, id);
        self.entry(tag, fields)?;
        Ok(id)
    }

    fn list(&mut self, n: usize) -> Result<u32> {
        self.budget.admit_list_width(n as u128)?;
        self.budget.charge_elements(n as u128)?;
        index(n)
    }

    fn record(&mut self, record: &'a ProofRecord<G>) -> Result<()> {
        let mut fields = vec![
            self.context(&record.context)?,
            self.scope(&record.goal)?,
            self.proof(&record.derivation)?,
        ];
        self.premises(&mut fields, &record.hypotheses, &record.imports)?;
        self.entry(w::ROOT, &fields)
    }

    fn premises(
        &mut self,
        fields: &mut Vec<u32>,
        hypotheses: &'a [ScopedCheckedCore<G>],
        imports: &'a [felix_core::FrozenCheckedCore<G>],
    ) -> Result<()> {
        fields.push(self.list(hypotheses.len())?);
        for hyp in hypotheses {
            fields.push(self.scope(hyp)?);
        }
        fields.push(self.list(imports.len())?);
        for fact in imports {
            fields.push(self.scope_fields(
                0,
                fact.core_type(),
                fact.term(),
                fact.global_type_entries(),
            )?);
        }
        Ok(())
    }

    fn context(&mut self, context: &'a CoreContext) -> Result<u32> {
        check_depth(self.budget.limits(), context.len() as u64)?;
        let mut parent = 0;
        for binder in context.iter().collect::<Vec<_>>().into_iter().rev() {
            let ty = self.ty(binder)?;
            let next = index(self.contexts.len() + 1)?;
            let id = *self.contexts.entry((parent, ty)).or_insert(next);
            if id == next {
                self.entry(w::CONTEXT, &[parent, ty])?;
            }
            parent = id;
        }
        Ok(parent)
    }

    fn evidence(&mut self, globals: &'a [(G, CoreType)]) -> Result<u32> {
        if globals.is_empty() {
            return Ok(0);
        }
        let key = ptr::from_ref(globals);
        if let Some(id) = self.evidence.get(&key) {
            return Ok(*id);
        }
        self.budget.admit_list_width(globals.len() as u128)?;
        let mut fields = vec![index(globals.len())?];
        // Evidence is stored in process-local G order. Traverse new globals by
        // portable name, then list the frame IDs in ascending order, so owner
        // renumbering changes neither the global table nor the evidence.
        let mut unseen = Vec::new();
        for (g, ty) in globals {
            if let Some((id, existing)) = self.globals.get(g) {
                if ty != *existing {
                    return Err(Invalid("inconsistent global typing"));
                }
                fields.push(*id);
            } else {
                let bytes = (self.global)(g).ok_or(Invalid("unmapped global"))?;
                self.budget.admit_byte_field(bytes.len() as u128)?;
                self.budget.admit_input(bytes.len() as u128)?;
                unseen.push((bytes, g, ty));
            }
        }
        fields[1..].sort_unstable();
        unseen.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        for (bytes, g, ty) in unseen {
            let ty_id = self.ty(ty)?;
            self.entry(w::GLOBAL, &[ty_id, index(bytes.len())?])?;
            self.data.extend_from_slice(&bytes); // charged before buffering
            if !self.names.insert(bytes) {
                return Err(Invalid("ambiguous global"));
            }
            let id = index(self.globals.len())?;
            self.globals.insert(g, (id, ty));
            fields.push(id);
        }
        let id = if let Some(id) = self.evidence_ids.get(&fields) {
            *id
        } else {
            self.budget.charge_elements(globals.len() as u128)?;
            self.entry(w::EVIDENCE, &fields)?;
            let id = index(self.evidence_ids.len() + 1)?;
            self.evidence_ids.insert(fields, id);
            id
        };
        self.evidence.insert(key, id);
        Ok(id)
    }

    fn scope(&mut self, scope: &'a ScopedCheckedCore<G>) -> Result<u32> {
        let context = self.context(scope.context())?;
        self.scope_fields(
            context,
            scope.core_type(),
            scope.term(),
            scope.global_type_entries(),
        )
    }

    fn scope_fields(
        &mut self,
        ctx: u32,
        ty: &'a CoreType,
        term: &'a CanonicalTerm<G>,
        globals: &'a [(G, CoreType)],
    ) -> Result<u32> {
        let evidence = self.evidence(globals)?;
        let fields = [ctx, self.ty(ty)?, self.term(term)?, evidence];
        if let Some(id) = self.scopes.get(&fields) {
            return Ok(*id);
        }
        self.entry(w::SCOPE, &fields)?;
        let id = index(self.scopes.len())?;
        self.scopes.insert(fields, id);
        Ok(id)
    }

    fn ty(&mut self, root: &'a CoreType) -> Result<u32> {
        let mut walk = Postorder::new(root, self.budget.limits());
        while let Some((ty, height)) = walk.next(
            |t| self.types.get(&ptr::from_ref(t)).copied(),
            |t| match t {
                CoreType::Arrow(a, b) => vec![a, b],
                _ => vec![],
            },
        )? {
            let index = match ty {
                CoreType::Prop => self.syntax(w::PROP, &[])?,
                CoreType::Set => self.syntax(w::SET, &[])?,
                CoreType::Arrow(a, b) => {
                    let child = |t: &CoreType| self.types[&ptr::from_ref(t)].index;
                    self.syntax(w::ARROW, &[child(a), child(b)])?
                }
            };
            self.types.insert(ptr::from_ref(ty), Id { index, height });
        }
        Ok(self.types[&ptr::from_ref(root)].index)
    }

    fn term(&mut self, root: &'a CanonicalTerm<G>) -> Result<u32> {
        use CanonicalTerm::*;
        let mut walk = Postorder::new(root, self.budget.limits());
        while let Some((term, height)) = walk.next(
            |t| self.terms.get(&ptr::from_ref(t)).copied(),
            |t| match t {
                App(a, b) | And(a, b) | Or(a, b) | Imp(a, b) | Eq(_, a, b) => vec![a, b],
                Lam(_, a) | Not(a) | Forall(_, a) | Exists(_, a) => vec![a],
                _ => vec![],
            },
        )? {
            let child = |t: &CanonicalTerm<G>| self.terms[&ptr::from_ref(t)].index;
            let (tag, fields) = match term {
                Bound(i) => (w::BOUND, vec![index(*i)?]),
                Global(g) => (
                    w::TERM_GLOBAL,
                    vec![self.globals.get(g).ok_or(Invalid("missing global"))?.0],
                ),
                Intrinsic(tag) => (w::INTRINSIC, vec![u32::from(tag.code())]),
                LogicalSelect(ty) => (w::LOGICAL_SELECT, vec![self.ty(ty)?]),
                OpaqueInteger(i) => {
                    self.budget.admit_magnitude(16)?;
                    let words = [0, 32, 64, 96].map(|shift| (i.0 >> shift) as u32);
                    (w::OPAQUE_INTEGER, words.to_vec())
                }
                App(a, b) => (w::APP, vec![child(a), child(b)]),
                Lam(t, a) => (w::LAM, vec![child(a), self.ty(t)?]),
                Falsum => (w::FALSUM, vec![]),
                Truth => (w::TRUTH, vec![]),
                Not(a) => (w::NOT, vec![child(a)]),
                And(a, b) => (w::AND, vec![child(a), child(b)]),
                Or(a, b) => (w::OR, vec![child(a), child(b)]),
                Imp(a, b) => (w::IMP, vec![child(a), child(b)]),
                Eq(t, a, b) => (w::EQ, vec![child(a), child(b), self.ty(t)?]),
                Forall(t, a) => (w::FORALL, vec![child(a), self.ty(t)?]),
                Exists(t, a) => (w::EXISTS, vec![child(a), self.ty(t)?]),
            };
            // Only a diagnostic solver input models the physical term DAG:
            // its budget can depend on whether equal nodes were shared. The
            // postorder walk already visits each allocation once. Proof
            // certificates still canonicalize syntax across allocations.
            let index = if INPUT {
                let id = index(self.terms.len())?;
                self.entry(tag, &fields)?;
                id
            } else {
                self.syntax(tag, &fields)?
            };
            self.terms.insert(ptr::from_ref(term), Id { index, height });
        }
        Ok(self.terms[&ptr::from_ref(root)].index)
    }

    fn proof_id(&self, proof: &KernelDerivation<G>) -> u32 {
        self.proofs[&ptr::from_ref(proof.node())].index
    }

    fn proof(&mut self, root: &'a KernelDerivation<G>) -> Result<u32> {
        let mut walk = Postorder::new(root, self.budget.limits());
        while let Some((proof, height)) = walk.next(
            |p| self.proofs.get(&ptr::from_ref(p.node())).copied(),
            |p| {
                p.children_with_hypothesis_depth(0)
                    .into_iter()
                    .map(|(c, _)| c)
                    .collect()
            },
        )? {
            self.rule(proof.node())?;
            self.proofs.insert(
                ptr::from_ref(proof.node()),
                Id {
                    index: index(self.proofs.len())?,
                    height,
                },
            );
        }
        Ok(self.proof_id(root))
    }

    fn rule(&mut self, node: &'a DerivationNode<G>) -> Result<()> {
        use DerivationNode::*;
        let (tag, fields) = match node {
            UseImportedFact(a) => (w::USE_IMPORTED_FACT, vec![index(a.0)?]),
            UseLocalHypothesis(a) => (w::USE_LOCAL_HYPOTHESIS, vec![index(a.0)?]),
            UseFoundationFact(a) => (w::USE_FOUNDATION_FACT, vec![u32::from(a.code())]),
            TruthIntroduction => (w::TRUTH_INTRODUCTION, vec![]),
            NegationIntroduction(a, b) => (
                w::NEGATION_INTRODUCTION,
                vec![self.scope(a)?, self.proof_id(b)],
            ),
            NegationElimination(a, b) => (
                w::NEGATION_ELIMINATION,
                vec![self.proof_id(a), self.proof_id(b)],
            ),
            ConjunctionIntroduction(a, b) => (
                w::CONJUNCTION_INTRODUCTION,
                vec![self.proof_id(a), self.proof_id(b)],
            ),
            ConjunctionLeftElimination(a) => {
                (w::CONJUNCTION_LEFT_ELIMINATION, vec![self.proof_id(a)])
            }
            ConjunctionRightElimination(a) => {
                (w::CONJUNCTION_RIGHT_ELIMINATION, vec![self.proof_id(a)])
            }
            DisjunctionLeftIntroduction(a, b) => (
                w::DISJUNCTION_LEFT_INTRODUCTION,
                vec![self.proof_id(a), self.scope(b)?],
            ),
            DisjunctionRightIntroduction(a, b) => (
                w::DISJUNCTION_RIGHT_INTRODUCTION,
                vec![self.scope(a)?, self.proof_id(b)],
            ),
            DisjunctionElimination(a, b, c) => (
                w::DISJUNCTION_ELIMINATION,
                vec![self.proof_id(a), self.proof_id(b), self.proof_id(c)],
            ),
            ExistentialIntroduction(a, b, c) => (
                w::EXISTENTIAL_INTRODUCTION,
                vec![self.scope(a)?, self.scope(b)?, self.proof_id(c)],
            ),
            ExistentialElimination(a, b, c) => (
                w::EXISTENTIAL_ELIMINATION,
                vec![self.proof_id(a), self.scope(b)?, self.proof_id(c)],
            ),
            ImplicationElimination(a, b) => (
                w::IMPLICATION_ELIMINATION,
                vec![self.proof_id(a), self.proof_id(b)],
            ),
            ForallElimination(a, b) => (
                w::FORALL_ELIMINATION,
                vec![self.proof_id(a), self.scope(b)?],
            ),
            FalsumElimination(a, b) => (
                w::FALSUM_ELIMINATION,
                vec![self.proof_id(a), self.scope(b)?],
            ),
            ImplicationIntroduction(a, b) => (
                w::IMPLICATION_INTRODUCTION,
                vec![self.scope(a)?, self.proof_id(b)],
            ),
            ForallIntroduction(a, b) => {
                (w::FORALL_INTRODUCTION, vec![self.ty(a)?, self.proof_id(b)])
            }
            ConvertJudgement(a, b, c) => (
                w::CONVERT_JUDGEMENT,
                vec![
                    self.proof_id(a),
                    self.scope(b)?,
                    u32::try_from(c.amount()).map_err(|_| Invalid("cost"))?,
                ],
            ),
            EqualityReflexivity(a) => (w::EQUALITY_REFLEXIVITY, vec![self.scope(a)?]),
            EqualityCongruenceApplication(a, b) => (
                w::EQUALITY_CONGRUENCE_APPLICATION,
                vec![self.proof_id(a), self.proof_id(b)],
            ),
            EqualityCongruenceLambda(a, b) => (
                w::EQUALITY_CONGRUENCE_LAMBDA,
                vec![self.ty(a)?, self.proof_id(b)],
            ),
            EqualityModusPonens(a, b) => (
                w::EQUALITY_MODUS_PONENS,
                vec![self.proof_id(a), self.proof_id(b)],
            ),
            ApplySetLfpBound(a, b) => {
                (w::APPLY_SET_LFP_BOUND, vec![self.scope(a)?, self.scope(b)?])
            }
            ApplySetLfpLeast(a, b, c, d, e) => (
                w::APPLY_SET_LFP_LEAST,
                vec![
                    self.scope(a)?,
                    self.scope(b)?,
                    self.scope(c)?,
                    self.proof_id(d),
                    self.proof_id(e),
                ],
            ),
            ApplySetLfpFixed(a, b, c) => (
                w::APPLY_SET_LFP_FIXED,
                vec![self.scope(a)?, self.scope(b)?, self.proof_id(c)],
            ),
            ApplySetLfpInduct(a, b, c, d, e, f, g) => (
                w::APPLY_SET_LFP_INDUCT,
                vec![
                    self.scope(a)?,
                    self.scope(b)?,
                    self.scope(c)?,
                    self.scope(d)?,
                    self.proof_id(e),
                    self.proof_id(f),
                    self.proof_id(g),
                ],
            ),
        };
        self.entry(tag, &fields)
    }
}
