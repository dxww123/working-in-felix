//! Single-pass head-residualized logical decomposition (`Felix.Checking.Obvious.LogicalView`).
//!
//! Iterative over an explicit heap stack so deeply nested formulas never overflow small
//! Windows thread stacks.

use felix_core::{
    open_scoped_exists, open_scoped_forall, open_scoped_implication, split_scoped_conjunction,
    split_scoped_disjunction, split_scoped_equality, split_scoped_negation, CanonicalTerm,
    CoreType, GlobalTyping, ScopedCheckedCore,
};
use felix_kernel::ConversionPool;

use crate::identity::GlobalId;

use super::conversion::try_residualize_head;
use super::{ObviousError, ObviousLimit};

/// Tracks whether a proposition's logical head was already exposed or recovered by beta reduction.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PreparedHeadExposure {
    AlreadyExposed(ScopedCheckedCore<GlobalId>),
    Residualized {
        original: ScopedCheckedCore<GlobalId>,
        residual: ScopedCheckedCore<GlobalId>,
    },
}

impl PreparedHeadExposure {
    #[inline]
    pub fn original(&self) -> &ScopedCheckedCore<GlobalId> {
        match self {
            Self::AlreadyExposed(t) => t,
            Self::Residualized { original, .. } => original,
        }
    }

    #[inline]
    pub fn residual(&self) -> &ScopedCheckedCore<GlobalId> {
        match self {
            Self::AlreadyExposed(t) => t,
            Self::Residualized { residual, .. } => residual,
        }
    }

    #[inline]
    pub fn was_residualized(&self) -> bool {
        matches!(self, Self::Residualized { .. })
    }
}

/// Checked logical view node stored flat inside a `LogicalViewArena` (iterative & cache-friendly).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub struct LogicalViewId(pub u32);

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum LogicalNode {
    Truth,
    Falsum,
    Equality {
        operand_ty: CoreType,
        left: ScopedCheckedCore<GlobalId>,
        right: ScopedCheckedCore<GlobalId>,
    },
    Neutral,
    Negation(LogicalViewId),
    Conjunction(LogicalViewId, LogicalViewId),
    Disjunction(LogicalViewId, LogicalViewId),
    Implication(LogicalViewId, LogicalViewId),
    Universal(CoreType, LogicalViewId),
    Existential(CoreType, LogicalViewId),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LogicalViewEntry {
    pub exposure: PreparedHeadExposure,
    pub node: LogicalNode,
    /// Number of quantifiers opened from the root `ProofContext`.
    pub binder_depth: usize,
}

/// Expose just the outermost logical connective of `term` (head-residualizing beta redexes once).
pub fn expose_head(
    gt: &GlobalTyping<GlobalId>,
    pool: &mut ConversionPool,
    conv_spent: &mut u64,
    term: &ScopedCheckedCore<GlobalId>,
) -> Result<PreparedHeadExposure, ObviousError> {
    if let Some(res) = try_residualize_head(gt, pool, conv_spent, term)? {
        Ok(PreparedHeadExposure::Residualized {
            original: term.clone(),
            residual: res,
        })
    } else {
        Ok(PreparedHeadExposure::AlreadyExposed(term.clone()))
    }
}

/// Flat arena of decomposed `LogicalViewEntry` nodes.
#[derive(Clone, Debug, Default)]
pub struct LogicalViewArena {
    pub entries: Vec<LogicalViewEntry>,
}

impl LogicalViewArena {
    pub fn new() -> Self {
        Self::default()
    }

    #[inline]
    pub fn get(&self, id: LogicalViewId) -> &LogicalViewEntry {
        &self.entries[id.0 as usize]
    }

    /// Iteratively decompose `root` into `LogicalViewArena`, optionally descending under
    /// quantifiers (`descend_quantifiers`) and charging `work` per node.
    #[allow(clippy::too_many_arguments)]
    pub fn prepare(
        &mut self,
        gt: &GlobalTyping<GlobalId>,
        pool: &mut ConversionPool,
        conv_spent: &mut u64,
        work: &mut usize,
        limit_kind: ObviousLimit,
        root: &ScopedCheckedCore<GlobalId>,
        descend_quantifiers: bool,
    ) -> Result<LogicalViewId, ObviousError> {
        type MemoKey = (CanonicalTerm<GlobalId>, Vec<CoreType>);
        enum Frame {
            Visit(ScopedCheckedCore<GlobalId>, usize, Vec<CoreType>),
            BuildUnary(MemoKey, PreparedHeadExposure, usize, u8, Option<CoreType>),
            BuildBinary(MemoKey, PreparedHeadExposure, usize, u8),
        }
        const TAG_NEG: u8 = 0;
        const TAG_FORALL: u8 = 1;
        const TAG_EXISTS: u8 = 2;
        const TAG_AND: u8 = 3;
        const TAG_OR: u8 = 4;
        const TAG_IMP: u8 = 5;

        let mut stack = vec![Frame::Visit(root.clone(), 0, Vec::new())];
        let mut results: Vec<LogicalViewId> = Vec::new();
        let mut memo: std::collections::HashMap<MemoKey, LogicalViewId> =
            std::collections::HashMap::new();
        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Visit(term, bdepth, binders) => {
                    let key = (term.term().clone(), binders.clone());
                    if let Some(&cached) = memo.get(&key) {
                        results.push(cached);
                        continue;
                    }
                    if *work == 0 {
                        return Err(ObviousError::ResourceExhausted(limit_kind));
                    }
                    *work -= 1;
                    let exposure = expose_head(gt, pool, conv_spent, &term)?;
                    let residual = exposure.residual().clone();
                    match residual.term() {
                        CanonicalTerm::Truth => {
                            let id = LogicalViewId(self.entries.len() as u32);
                            self.entries.push(LogicalViewEntry {
                                exposure,
                                node: LogicalNode::Truth,
                                binder_depth: bdepth,
                            });
                            memo.insert(key, id);
                            results.push(id);
                        }
                        CanonicalTerm::Falsum => {
                            let id = LogicalViewId(self.entries.len() as u32);
                            self.entries.push(LogicalViewEntry {
                                exposure,
                                node: LogicalNode::Falsum,
                                binder_depth: bdepth,
                            });
                            memo.insert(key, id);
                            results.push(id);
                        }
                        CanonicalTerm::Eq(_, _, _) => {
                            let (op_ty, left, right) = split_scoped_equality(&residual)
                                .ok_or(ObviousError::IntegrityFailure)?;
                            let id = LogicalViewId(self.entries.len() as u32);
                            self.entries.push(LogicalViewEntry {
                                exposure,
                                node: LogicalNode::Equality {
                                    operand_ty: op_ty,
                                    left,
                                    right,
                                },
                                binder_depth: bdepth,
                            });
                            memo.insert(key, id);
                            results.push(id);
                        }
                        CanonicalTerm::Not(_) => {
                            let inner = split_scoped_negation(&residual)
                                .ok_or(ObviousError::IntegrityFailure)?;
                            stack.push(Frame::BuildUnary(key, exposure, bdepth, TAG_NEG, None));
                            stack.push(Frame::Visit(inner, bdepth, binders));
                        }
                        CanonicalTerm::And(_, _) => {
                            let (l, r) = split_scoped_conjunction(&residual)
                                .ok_or(ObviousError::IntegrityFailure)?;
                            stack.push(Frame::BuildBinary(key, exposure, bdepth, TAG_AND));
                            stack.push(Frame::Visit(r, bdepth, binders.clone()));
                            stack.push(Frame::Visit(l, bdepth, binders));
                        }
                        CanonicalTerm::Or(_, _) => {
                            let (l, r) = split_scoped_disjunction(&residual)
                                .ok_or(ObviousError::IntegrityFailure)?;
                            stack.push(Frame::BuildBinary(key, exposure, bdepth, TAG_OR));
                            stack.push(Frame::Visit(r, bdepth, binders.clone()));
                            stack.push(Frame::Visit(l, bdepth, binders));
                        }
                        CanonicalTerm::Imp(_, _) => {
                            let (l, r) = open_scoped_implication(&residual)
                                .ok_or(ObviousError::IntegrityFailure)?;
                            stack.push(Frame::BuildBinary(key, exposure, bdepth, TAG_IMP));
                            stack.push(Frame::Visit(r, bdepth, binders.clone()));
                            stack.push(Frame::Visit(l, bdepth, binders));
                        }
                        CanonicalTerm::Forall(_, _) if descend_quantifiers => {
                            let (ty, body) = open_scoped_forall(&residual)
                                .ok_or(ObviousError::IntegrityFailure)?;
                            let mut next_b = binders;
                            next_b.push(ty.clone());
                            stack.push(Frame::BuildUnary(
                                key,
                                exposure,
                                bdepth,
                                TAG_FORALL,
                                Some(ty),
                            ));
                            stack.push(Frame::Visit(body, bdepth + 1, next_b));
                        }
                        CanonicalTerm::Exists(_, _) if descend_quantifiers => {
                            let (ty, body) = open_scoped_exists(&residual)
                                .ok_or(ObviousError::IntegrityFailure)?;
                            let mut next_b = binders;
                            next_b.push(ty.clone());
                            stack.push(Frame::BuildUnary(
                                key,
                                exposure,
                                bdepth,
                                TAG_EXISTS,
                                Some(ty),
                            ));
                            stack.push(Frame::Visit(body, bdepth + 1, next_b));
                        }
                        _ => {
                            let id = LogicalViewId(self.entries.len() as u32);
                            self.entries.push(LogicalViewEntry {
                                exposure,
                                node: LogicalNode::Neutral,
                                binder_depth: bdepth,
                            });
                            memo.insert(key, id);
                            results.push(id);
                        }
                    }
                }
                Frame::BuildUnary(key, exposure, bdepth, tag, ty_opt) => {
                    let child = results.pop().ok_or(ObviousError::IntegrityFailure)?;
                    let node = match tag {
                        TAG_NEG => LogicalNode::Negation(child),
                        TAG_FORALL => LogicalNode::Universal(
                            ty_opt.ok_or(ObviousError::IntegrityFailure)?,
                            child,
                        ),
                        TAG_EXISTS => LogicalNode::Existential(
                            ty_opt.ok_or(ObviousError::IntegrityFailure)?,
                            child,
                        ),
                        _ => return Err(ObviousError::IntegrityFailure),
                    };
                    let id = LogicalViewId(self.entries.len() as u32);
                    self.entries.push(LogicalViewEntry {
                        exposure,
                        node,
                        binder_depth: bdepth,
                    });
                    memo.insert(key, id);
                    results.push(id);
                }
                Frame::BuildBinary(key, exposure, bdepth, tag) => {
                    let right = results.pop().ok_or(ObviousError::IntegrityFailure)?;
                    let left = results.pop().ok_or(ObviousError::IntegrityFailure)?;
                    let node = match tag {
                        TAG_AND => LogicalNode::Conjunction(left, right),
                        TAG_OR => LogicalNode::Disjunction(left, right),
                        TAG_IMP => LogicalNode::Implication(left, right),
                        _ => return Err(ObviousError::IntegrityFailure),
                    };
                    let id = LogicalViewId(self.entries.len() as u32);
                    self.entries.push(LogicalViewEntry {
                        exposure,
                        node,
                        binder_depth: bdepth,
                    });
                    memo.insert(key, id);
                    results.push(id);
                }
            }
        }
        results.pop().ok_or(ObviousError::IntegrityFailure)
    }
}
