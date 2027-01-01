use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::sync::Arc;

use felix_core::{
    counted_check_scoped_canonical_core, counted_scoped_with_merged_globals, CanonicalTerm,
    CoreContext, CoreIntrinsicTag, CoreType, DecoderBudget, DecoderLimits, GlobalTyping, OpaqueInt,
    ScopedCheckedCore,
};

use super::{
    charge, check_depth, structural_budget, wire as w, CertificateError::Invalid, ProofCandidate,
    ProofRecord, Result,
};

mod proof;
use super::diagnostic::Input;
use proof::Proof;

/// Decode one complete frame without exposing any derivation. The name resolver
/// must resolve only symbols in the current program. The current global typing
/// is used even for globals no longer visible in a reduced term.
pub fn decode<G: Clone + Ord>(
    bytes: &[u8],
    gt: &GlobalTyping<G>,
    mut global: impl FnMut(&[u8]) -> Option<G>,
    limits: DecoderLimits,
) -> Result<Vec<ProofCandidate<G>>> {
    let mut proofs = Vec::new();
    parse_frame(
        bytes,
        gt,
        |name, _| global(name),
        limits,
        Frame::Proofs(&mut proofs),
    )?;
    Ok(proofs)
}

pub(super) fn decode_input<G: Clone + Ord>(
    bytes: &[u8],
    gt: &GlobalTyping<G>,
    global: impl FnMut(&[u8], &CoreType) -> Option<G>,
    limits: DecoderLimits,
) -> Result<Input<G>> {
    let mut inputs = None;
    parse_frame(bytes, gt, global, limits, Frame::Inputs(&mut inputs))?;
    inputs.ok_or(Invalid("missing diagnostic input"))
}

// Only the caller chooses the decoding mode. Diagnostic streams have a
// distinct version and cannot contain any kernel derivation instructions.
enum Frame<'a, G> {
    Proofs(&'a mut Vec<ProofCandidate<G>>),
    Inputs(&'a mut Option<Input<G>>),
}

fn parse_frame<G: Clone + Ord>(
    bytes: &[u8],
    gt: &GlobalTyping<G>,
    mut global: impl FnMut(&[u8], &CoreType) -> Option<G>,
    limits: DecoderLimits,
    mut frame: Frame<'_, G>,
) -> Result<()> {
    let mut budget = DecoderBudget::new(limits);
    budget.admit_input(bytes.len() as u128)?;
    let mut input = Reader {
        bytes,
        budget,
        work: structural_budget(limits),
    };
    let magic = match frame {
        Frame::Proofs(_) => w::MAGIC,
        Frame::Inputs(_) => w::INPUT_MAGIC,
    };
    if input.take(magic.len())? != magic {
        return Err(Invalid("version"));
    }
    let mut tables = Tables {
        gt,
        types: Vec::new(),
        terms: Vec::new(),
        globals: Vec::new(),
        evidence: vec![BTreeMap::new()],
        contexts: vec![CoreContext::empty()],
        scopes: Vec::new(),
        proofs: Vec::new(),
    };
    let mut names = HashSet::new();
    let mut symbols = BTreeSet::new();
    loop {
        let tag = input.byte()?;
        if tag == w::END {
            break;
        }
        input.budget.charge_nodes(1)?;
        match tag {
            w::GLOBAL => {
                let ty = input.reference(&tables.types)?.value.clone();
                let n = input.index()?;
                input.budget.admit_byte_field(n as u128)?;
                let name = input.take(n)?;
                let g = global(name, &ty).ok_or(Invalid("unresolved global"))?;
                if !names.insert(name) || !symbols.insert(g.clone()) {
                    return Err(Invalid("ambiguous global"));
                }
                let checked =
                    input.check(gt, &CoreContext::empty(), &CanonicalTerm::Global(g), &ty)?;
                tables.globals.push(checked);
            }
            w::EVIDENCE => tables.read_evidence(&mut input)?,
            w::PROP | w::SET | w::ARROW => tables.read_type(&mut input, tag)?,
            w::CONTEXT => {
                let parent = input.reference(&tables.contexts)?;
                input.depth(parent.len() as u64 + 1)?;
                let binder = tables.ty(&mut input)?;
                tables.contexts.push(parent.push(binder));
            }
            w::SCOPE => tables.read_scope(&mut input)?,
            w::ROOT => {
                let Frame::Proofs(roots) = &mut frame else {
                    return Err(Invalid("unexpected proof root"));
                };
                input.budget.charge_elements(1)?;
                input.budget.admit_list_width(roots.len() as u128 + 1)?;
                roots.push(tables.root(&mut input)?);
            }
            w::INPUT => {
                let Frame::Inputs(data) = &mut frame else {
                    return Err(Invalid("unexpected diagnostic input"));
                };
                let context = input.reference(&tables.contexts)?.clone();
                let goal = input.reference(&tables.scopes)?.clone();
                **data = Some(tables.read_inputs(&mut input, context, goal)?);
                if input.byte()? != w::END {
                    return Err(Invalid("diagnostic trailing data"));
                }
                break;
            }
            w::BOUND..=w::EXISTS => tables.read_term(&mut input, tag)?,
            _ if matches!(frame, Frame::Proofs(_)) => tables.read_proof(&mut input, tag)?,
            _ => return Err(Invalid("invalid diagnostic instruction")),
        }
    }
    if !input.bytes.is_empty() {
        return Err(Invalid("trailing bytes"));
    }
    Ok(())
}

struct Reader<'a> {
    bytes: &'a [u8],
    budget: DecoderBudget,
    work: u64,
}

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8]> {
        let (data, rest) = self.bytes.split_at_checked(n).ok_or(Invalid("truncated"))?;
        self.bytes = rest;
        Ok(data)
    }

    fn fixed<const N: usize>(&mut self) -> Result<[u8; N]> {
        self.take(N)?.try_into().map_err(|_| Invalid("truncated"))
    }

    fn byte(&mut self) -> Result<u8> {
        Ok(self.fixed::<1>()?[0])
    }
    fn word(&mut self) -> Result<u32> {
        Ok(u32::from_le_bytes(self.fixed()?))
    }
    fn index(&mut self) -> Result<usize> {
        Ok(self.word()? as usize)
    }
    fn code(&mut self) -> Result<u8> {
        u8::try_from(self.word()?).map_err(|_| Invalid("invalid code"))
    }

    // Only already completed entries can be resolved, ruling out cycles and
    // forward references without a recursive traversal or a separate mark pass.
    fn reference<'t, T>(&mut self, table: &'t [T]) -> Result<&'t T> {
        table
            .get(self.index()?)
            .ok_or(Invalid("invalid table reference"))
    }

    fn list(&mut self) -> Result<usize> {
        let n = self.index()?;
        self.budget.admit_list_width(n as u128)?;
        self.budget.charge_elements(n as u128)?;
        if n > self.bytes.len() / 4 {
            return Err(Invalid("truncated list"));
        }
        Ok(n)
    }

    fn depth(&self, depth: u64) -> Result<()> {
        check_depth(self.budget.limits(), depth)
    }

    fn check<G: Clone + Ord>(
        &mut self,
        gt: &GlobalTyping<G>,
        ctx: &CoreContext,
        term: &CanonicalTerm<G>,
        ty: &CoreType,
    ) -> Result<ScopedCheckedCore<G>> {
        let (scope, after) = counted_check_scoped_canonical_core(gt, self.work, ctx, term);
        self.work = after;
        let scope = scope.map_err(|_| Invalid("ill-typed term or exhausted budget"))?;
        if !scope
            .core_type()
            .counted_eq_with(ty, &mut || charge(&mut self.work))?
        {
            return Err(Invalid("declared type mismatch"));
        }
        Ok(scope)
    }
}

struct Node<T> {
    value: Arc<T>,
    height: u64,
}

struct Tables<'a, G> {
    gt: &'a GlobalTyping<G>,
    types: Vec<Node<CoreType>>,
    terms: Vec<Node<CanonicalTerm<G>>>,
    globals: Vec<ScopedCheckedCore<G>>,
    evidence: Vec<BTreeMap<G, usize>>,
    contexts: Vec<CoreContext>,
    scopes: Vec<ScopedCheckedCore<G>>,
    proofs: Vec<Proof<G>>,
}

impl<G: Clone + Ord> Tables<'_, G> {
    fn ty(&self, r: &mut Reader) -> Result<CoreType> {
        Ok(r.reference(&self.types)?.value.as_ref().clone())
    }

    fn read_type(&mut self, r: &mut Reader, tag: u8) -> Result<()> {
        let (ty, height) = match tag {
            w::PROP => (CoreType::Prop, 1),
            w::SET => (CoreType::Set, 1),
            w::ARROW => {
                let a = r.reference(&self.types)?;
                let b = r.reference(&self.types)?;
                (
                    CoreType::Arrow(a.value.clone(), b.value.clone()),
                    1 + a.height.max(b.height),
                )
            }
            _ => return Err(Invalid("invalid type")),
        };
        r.depth(height)?;
        self.types.push(Node {
            value: Arc::new(ty),
            height,
        });
        Ok(())
    }

    fn read_term(&mut self, r: &mut Reader, tag: u8) -> Result<()> {
        use CanonicalTerm::*;
        let mut height = 1;
        let mut child = |r: &mut Reader| -> Result<_> {
            let c = r.reference(&self.terms)?;
            height = height.max(1 + c.height);
            Ok(c.value.clone())
        };
        let term = match tag {
            w::BOUND => Bound(r.index()?),
            w::TERM_GLOBAL => r.reference(&self.globals)?.term().clone(),
            w::INTRINSIC => {
                Intrinsic(CoreIntrinsicTag::from_code(r.code()?).map_err(|_| Invalid("intrinsic"))?)
            }
            w::LOGICAL_SELECT => LogicalSelect(self.ty(r)?),
            w::OPAQUE_INTEGER => {
                r.budget.admit_magnitude(16)?;
                OpaqueInteger(OpaqueInt(i128::from_le_bytes(r.fixed()?)))
            }
            w::APP => App(child(r)?, child(r)?),
            w::LAM => {
                let body = child(r)?;
                Lam(self.ty(r)?, body)
            }
            w::FALSUM => Falsum,
            w::TRUTH => Truth,
            w::NOT => Not(child(r)?),
            w::AND => And(child(r)?, child(r)?),
            w::OR => Or(child(r)?, child(r)?),
            w::IMP => Imp(child(r)?, child(r)?),
            w::EQ => {
                let a = child(r)?;
                let b = child(r)?;
                Eq(self.ty(r)?, a, b)
            }
            w::FORALL => {
                let body = child(r)?;
                Forall(self.ty(r)?, body)
            }
            w::EXISTS => {
                let body = child(r)?;
                Exists(self.ty(r)?, body)
            }
            _ => return Err(Invalid("invalid term")),
        };
        r.depth(height)?;
        self.terms.push(Node {
            value: Arc::new(term),
            height,
        });
        Ok(())
    }

    fn read_evidence(&mut self, r: &mut Reader) -> Result<()> {
        let mut entries = BTreeMap::new();
        for _ in 0..r.list()? {
            let i = r.index()?;
            let checked = self.globals.get(i).ok_or(Invalid("unknown global"))?;
            let CanonicalTerm::Global(g) = checked.term() else {
                return Err(Invalid("global"));
            };
            if entries.insert(g.clone(), i).is_some() {
                return Err(Invalid("duplicate global"));
            }
        }
        self.evidence.push(entries);
        Ok(())
    }

    fn read_scope(&mut self, r: &mut Reader) -> Result<()> {
        let ctx = r.reference(&self.contexts)?;
        let ty = r.reference(&self.types)?;
        let term = r.reference(&self.terms)?;
        let globals = r.reference(&self.evidence)?;
        let mut scope = r.check(self.gt, ctx, &term.value, &ty.value)?;

        // Reductions may carry evidence for globals absent in the final syntax.
        // Restore it only from globals independently checked against this run.
        let inferred = scope.global_type_entries();
        for (g, _) in inferred {
            charge(&mut r.work)?;
            if !globals.contains_key(g) {
                return Err(Invalid("missing global evidence"));
            }
        }
        if globals.len() > inferred.len() {
            let mut extra = Vec::new();
            for (g, index) in globals {
                charge(&mut r.work)?;
                if inferred.binary_search_by(|(k, _)| k.cmp(g)).is_err() {
                    extra.push(&self.globals[*index]);
                }
            }
            let (merged, after) = counted_scoped_with_merged_globals(r.work, &scope, &extra);
            r.work = after;
            scope = merged.map_err(|_| Invalid("invalid global evidence"))?;
        }
        self.scopes.push(scope);
        Ok(())
    }

    fn read_inputs(
        &self,
        r: &mut Reader,
        context: CoreContext,
        goal: ScopedCheckedCore<G>,
    ) -> Result<Input<G>> {
        let mut hypotheses = Vec::new();
        for _ in 0..r.list()? {
            hypotheses.push(r.reference(&self.scopes)?.clone());
        }
        let mut imports = Vec::new();
        for _ in 0..r.list()? {
            imports.push(
                r.reference(&self.scopes)?
                    .close()
                    .ok_or(Invalid("open import"))?,
            );
        }
        Ok(Input {
            context,
            goal,
            hypotheses,
            imports,
        })
    }

    fn root(&self, r: &mut Reader) -> Result<ProofCandidate<G>> {
        let context = r.reference(&self.contexts)?.clone();
        let goal = r.reference(&self.scopes)?.clone();
        let proof = r.reference(&self.proofs)?;
        let Input {
            context,
            goal,
            hypotheses,
            imports,
        } = self.read_inputs(r, context, goal)?;
        if proof.required_imports > imports.len() || proof.required_hypotheses > hypotheses.len() {
            return Err(Invalid("out of range premise"));
        }
        Ok(ProofCandidate {
            record: ProofRecord {
                context,
                goal,
                derivation: proof.value.clone(),
                hypotheses,
                imports,
            },
            comparison_budget: structural_budget(r.budget.limits()),
        })
    }
}
