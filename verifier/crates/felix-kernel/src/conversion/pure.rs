//! Package-private, pure call-by-name conversion machine mirroring
//! `Felix.Checking.Kernel.Conversion.Pure` with exact deterministic `Transition`
//! work accounting and explicit heap stacks so deep terms cannot overflow the
//! call stack before exhausting their conversion budget.

use std::collections::{BTreeMap, VecDeque};
use std::sync::Arc;

use felix_core::{CanonicalTerm, CoreContext, CoreIntrinsicTag, CoreType, GlobalTyping, OpaqueInt};

struct CheckedGt<'a, G> {
    gt: &'a GlobalTyping<G>,
    expected: &'a BTreeMap<G, CoreType>,
}

impl<'a, G: Ord> CheckedGt<'a, G> {
    fn lookup(&self, global: &G, fallback_expected: &CoreType) -> Result<CoreType, EngineFailure> {
        let Some(actual) = self.gt.lookup(global) else {
            return Err(EngineFailure::TypeFlowMismatch {
                expected: fallback_expected.clone(),
                actual: fallback_expected.clone(),
            });
        };
        let Some(recorded) = self.expected.get(global) else {
            return Err(EngineFailure::TypeFlowMismatch {
                expected: fallback_expected.clone(),
                actual,
            });
        };
        if *recorded != actual {
            return Err(EngineFailure::TypeFlowMismatch {
                expected: recorded.clone(),
                actual,
            });
        }
        Ok(actual)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
struct Depth(usize);

impl Depth {
    #[inline]
    fn inc(self) -> Self {
        Self(self.0 + 1)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
struct Lvl(usize);

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum EngineFailure {
    LimitExhausted,
    ExpectedArrow(CoreType),
    TypeFlowMismatch {
        expected: CoreType,
        actual: CoreType,
    },
    BoundIndexOutOfScope {
        depth: usize,
        index: usize,
    },
    SemanticLevelOutOfScope {
        depth: usize,
        level: usize,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct QuotedCore<G> {
    pub context: CoreContext,
    pub core_type: CoreType,
    pub term: CanonicalTerm<G>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct QuotedSpine<G> {
    pub steps: Vec<QuotedSpineStep<G>>,
    pub terminal: QuotedCore<G>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum QuotedSpineStep<G> {
    Universal(CoreType),
    Premise(QuotedCore<G>),
}

#[derive(Clone, Copy, Debug)]
enum Transition {
    BuildRootEnvironment,
    ObserveCode,
    CompareType,
    FollowEnvironmentLink,
    ApplyValue,
    ForceSuspension,
    EnterBeta,
    ExtendNeutral,
    TraverseNeutralArgument,
    ReflectBinder,
    CompareSemanticValue,
    MaterializeConstructor,
    QuoteConstructor,
    EmitSpineStep,
}

struct Machine {
    remaining: u64,
}

impl Machine {
    #[inline]
    fn new(limit: u64) -> Self {
        Self { remaining: limit }
    }

    #[inline]
    fn charge(&mut self, _t: Transition) -> Result<(), EngineFailure> {
        if self.remaining == 0 {
            Err(EngineFailure::LimitExhausted)
        } else {
            self.remaining -= 1;
            Ok(())
        }
    }
}

/// Persistent O(1)-extendable environment list with iterative `Drop` so deep
/// binder environments cannot overflow the call stack on teardown.
#[derive(Clone)]
struct Environment<G> {
    depth: Depth,
    head: Option<Arc<EnvNode<G>>>,
}

struct EnvNode<G> {
    entry: TypedSuspension<G>,
    tail: Option<Arc<EnvNode<G>>>,
}

enum DropWork<G> {
    Env(Arc<EnvNode<G>>),
    Susp(TypedSuspension<G>),
    Val(Value<G>),
}

/// Heap-boxed `Value<G>` with iterative `Drop` so deep `Value` <-> `TypedSuspension`
/// <-> `Environment` ownership chains never recurse on the native call stack.
#[derive(Clone)]
struct BoxedValue<G>(Option<Box<Value<G>>>);

impl<G> BoxedValue<G> {
    #[inline]
    fn new(val: Value<G>) -> Self {
        Self(Some(Box::new(val)))
    }

    #[inline]
    fn into_inner(mut self) -> Value<G> {
        *self.0.take().expect("BoxedValue occupied")
    }
}

impl<G> std::ops::Deref for BoxedValue<G> {
    type Target = Value<G>;

    #[inline]
    fn deref(&self) -> &Self::Target {
        self.0.as_deref().expect("BoxedValue occupied")
    }
}

impl<G> Drop for BoxedValue<G> {
    fn drop(&mut self) {
        if let Some(boxed) = self.0.take() {
            match *boxed {
                Value::Falsum | Value::Truth => {}
                Value::Neutral(ref n) if n.arguments.is_empty() => {}
                Value::Lambda {
                    ref environment, ..
                } if environment.head.is_none() => {}
                Value::Universal(ref c) | Value::Existential(ref c)
                    if c.environment.head.is_none() => {}
                val => drain_drop_work(vec![DropWork::Val(val)]),
            }
        }
    }
}

fn drain_drop_work<G>(mut work: Vec<DropWork<G>>) {
    while let Some(item) = work.pop() {
        match item {
            DropWork::Env(node) => {
                if let Ok(inner) = Arc::try_unwrap(node) {
                    let EnvNode { entry, tail } = inner;
                    if let Some(tail_arc) = tail {
                        work.push(DropWork::Env(tail_arc));
                    }
                    work.push(DropWork::Susp(entry));
                }
            }
            DropWork::Susp(susp) => match susp.content {
                SuspensionContent::SuspendedTerm {
                    mut environment, ..
                } => {
                    if let Some(head) = environment.head.take() {
                        work.push(DropWork::Env(head));
                    }
                }
                SuspensionContent::SuspendedValue(mut boxed_val) => {
                    if let Some(boxed) = boxed_val.0.take() {
                        work.push(DropWork::Val(*boxed));
                    }
                }
            },
            DropWork::Val(val) => match val {
                Value::Falsum | Value::Truth => {}
                Value::Lambda {
                    mut environment, ..
                } => {
                    if let Some(head) = environment.head.take() {
                        work.push(DropWork::Env(head));
                    }
                }
                Value::Neutral(neutral) => {
                    for arg in neutral.arguments {
                        work.push(DropWork::Susp(arg.arg));
                    }
                }
                Value::Negation(s) => {
                    work.push(DropWork::Susp(s));
                }
                Value::Conjunction(l, r)
                | Value::Disjunction(l, r)
                | Value::Implication(l, r)
                | Value::Equality(_, l, r) => {
                    work.push(DropWork::Susp(r));
                    work.push(DropWork::Susp(l));
                }
                Value::Universal(mut closure) | Value::Existential(mut closure) => {
                    if let Some(head) = closure.environment.head.take() {
                        work.push(DropWork::Env(head));
                    }
                }
            },
        }
    }
}

impl<G> Drop for Environment<G> {
    fn drop(&mut self) {
        let mut cur = self.head.take();
        while let Some(head) = cur {
            let Ok(inner) = Arc::try_unwrap(head) else {
                return;
            };
            let EnvNode { entry, tail } = inner;
            match entry.content {
                SuspensionContent::SuspendedTerm {
                    ref environment, ..
                } if environment.head.is_none() => {
                    cur = tail;
                }
                _ => {
                    let mut work = Vec::with_capacity(2);
                    if let Some(t) = tail {
                        work.push(DropWork::Env(t));
                    }
                    work.push(DropWork::Susp(entry));
                    drain_drop_work(work);
                    return;
                }
            }
        }
    }
}

impl<G> Environment<G> {
    fn empty() -> Self {
        Self {
            depth: Depth(0),
            head: None,
        }
    }

    fn extend(&self, suspension: TypedSuspension<G>) -> Self {
        Self {
            depth: self.depth.inc(),
            head: Some(Arc::new(EnvNode {
                entry: suspension,
                tail: self.head.clone(),
            })),
        }
    }
}

#[derive(Clone)]
struct TypedSuspension<G> {
    core_type: CoreType,
    content: SuspensionContent<G>,
}

#[derive(Clone)]
enum SuspensionContent<G> {
    SuspendedTerm {
        depth: Depth,
        environment: Environment<G>,
        term: CanonicalTerm<G>,
    },
    SuspendedValue(BoxedValue<G>),
}

#[derive(Clone)]
struct PendingArgument<G> {
    depth: Depth,
    environment: Environment<G>,
    term: CanonicalTerm<G>,
}

#[derive(Clone)]
enum Value<G> {
    Lambda {
        binder_type: CoreType,
        body_type: CoreType,
        depth: Depth,
        environment: Environment<G>,
        body: CanonicalTerm<G>,
    },
    Neutral(Neutral<G>),
    Falsum,
    Truth,
    Negation(TypedSuspension<G>),
    Conjunction(TypedSuspension<G>, TypedSuspension<G>),
    Disjunction(TypedSuspension<G>, TypedSuspension<G>),
    Implication(TypedSuspension<G>, TypedSuspension<G>),
    Equality(CoreType, TypedSuspension<G>, TypedSuspension<G>),
    Universal(BinderClosure<G>),
    Existential(BinderClosure<G>),
}

#[derive(Clone)]
struct BinderClosure<G> {
    binder_type: CoreType,
    depth: Depth,
    environment: Environment<G>,
    body: CanonicalTerm<G>,
}

#[derive(Clone)]
struct Neutral<G> {
    head: SemanticHead<G>,
    head_type: CoreType,
    arguments: Vec<NeutralArgument<G>>,
    result_type: CoreType,
}

#[derive(Clone)]
struct NeutralArgument<G> {
    arg_type: CoreType,
    arg: TypedSuspension<G>,
}

#[derive(Clone)]
enum SemanticHead<G> {
    Local(Lvl),
    Global(G),
    Intrinsic(CoreIntrinsicTag),
    LogicalSelect(CoreType),
    OpaqueInteger(OpaqueInt),
}

impl<G> Value<G> {
    fn value_type(&self) -> CoreType {
        match self {
            Value::Lambda {
                binder_type,
                body_type,
                ..
            } => CoreType::arrow(binder_type.clone(), body_type.clone()),
            Value::Neutral(n) => n.result_type.clone(),
            Value::Falsum
            | Value::Truth
            | Value::Negation(_)
            | Value::Conjunction(_, _)
            | Value::Disjunction(_, _)
            | Value::Implication(_, _)
            | Value::Equality(_, _, _)
            | Value::Universal(_)
            | Value::Existential(_) => CoreType::Prop,
        }
    }
}

fn level_to_index(depth: Depth, level: Lvl) -> Result<usize, EngineFailure> {
    if level.0 < depth.0 {
        Ok(depth.0 - level.0 - 1)
    } else {
        Err(EngineFailure::SemanticLevelOutOfScope {
            depth: depth.0,
            level: level.0,
        })
    }
}

fn build_root_environment<G>(
    m: &mut Machine,
    context: &CoreContext,
) -> Result<(Depth, Environment<G>), EngineFailure> {
    let mut types_nearest_first = Vec::new();
    let mut cur = context.clone();
    while let Some((core_type, rest)) = cur.uncons() {
        m.charge(Transition::BuildRootEnvironment)?;
        types_nearest_first.push(core_type.clone());
        cur = rest;
    }
    let mut depth = Depth(0);
    let mut env = Environment::empty();
    for core_type in types_nearest_first.into_iter().rev() {
        let neutral = Neutral {
            head: SemanticHead::Local(Lvl(depth.0)),
            head_type: core_type.clone(),
            arguments: Vec::new(),
            result_type: core_type.clone(),
        };
        let suspension = TypedSuspension {
            core_type,
            content: SuspensionContent::SuspendedValue(BoxedValue::new(Value::Neutral(neutral))),
        };
        env = env.extend(suspension);
        depth = depth.inc();
    }
    Ok((depth, env))
}

fn lookup_environment<G: Clone>(
    m: &mut Machine,
    index: usize,
    env: &Environment<G>,
) -> Result<TypedSuspension<G>, EngineFailure> {
    let mut cur = env.head.as_deref();
    let mut rem = index;
    loop {
        let Some(node) = cur else {
            return Err(EngineFailure::BoundIndexOutOfScope {
                depth: env.depth.0,
                index,
            });
        };
        m.charge(Transition::FollowEnvironmentLink)?;
        if rem == 0 {
            return Ok(node.entry.clone());
        }
        rem -= 1;
        cur = node.tail.as_deref();
    }
}

fn compare_core_type(
    m: &mut Machine,
    left: &CoreType,
    right: &CoreType,
) -> Result<bool, EngineFailure> {
    const INLINE_CAP: usize = 16;
    let mut inline: [(&CoreType, &CoreType); INLINE_CAP] = [(left, right); INLINE_CAP];
    let mut sp = 1usize;
    let mut overflow: Vec<(&CoreType, &CoreType)> = Vec::new();
    loop {
        let (l, r) = if let Some(pair) = overflow.pop() {
            pair
        } else if sp > 0 {
            sp -= 1;
            inline[sp]
        } else {
            break;
        };
        m.charge(Transition::CompareType)?;
        match (l, r) {
            (CoreType::Prop, CoreType::Prop) | (CoreType::Set, CoreType::Set) => {}
            (CoreType::Arrow(ld, lc), CoreType::Arrow(rd, rc)) => {
                if overflow.is_empty() && sp + 2 <= INLINE_CAP {
                    inline[sp] = (lc, rc);
                    inline[sp + 1] = (ld, rd);
                    sp += 2;
                } else {
                    overflow.push((lc, rc));
                    overflow.push((ld, rd));
                }
            }
            _ => return Ok(false),
        }
    }
    Ok(true)
}

fn require_core_type(
    m: &mut Machine,
    expected: &CoreType,
    actual: &CoreType,
) -> Result<(), EngineFailure> {
    if compare_core_type(m, expected, actual)? {
        Ok(())
    } else {
        Err(EngineFailure::TypeFlowMismatch {
            expected: expected.clone(),
            actual: actual.clone(),
        })
    }
}

fn collect_application_spine<G: Clone>(
    m: &mut Machine,
    depth: Depth,
    env: &Environment<G>,
    mut term: &CanonicalTerm<G>,
    mut extra_rev: Vec<PendingArgument<G>>,
) -> Result<(CanonicalTerm<G>, Vec<PendingArgument<G>>), EngineFailure> {
    // Store pending arguments in LIFO stack order (`extra_rev.last()` is the
    // next argument to apply): peeling outer `App` nodes pushes directly onto
    // `extra_rev` in O(1) without reversing or copying prior arguments.
    loop {
        m.charge(Transition::ObserveCode)?;
        match term {
            CanonicalTerm::App(function, argument) => {
                extra_rev.push(PendingArgument {
                    depth,
                    environment: env.clone(),
                    term: (**argument).clone(),
                });
                term = function;
            }
            head => {
                return Ok((head.clone(), extra_rev));
            }
        }
    }
}

enum EvalStep<G> {
    Term {
        depth: Depth,
        env: Environment<G>,
        expected: CoreType,
        term: CanonicalTerm<G>,
        extra_rev: Vec<PendingArgument<G>>,
    },
    Force(TypedSuspension<G>),
    Apply {
        value: Value<G>,
        argument: TypedSuspension<G>,
    },
}

struct ApplyArgsFrame<G> {
    expected: CoreType,
    remaining_rev: Vec<PendingArgument<G>>,
}

fn run_eval_loop<G: Clone + Ord>(
    m: &mut Machine,
    gt: &CheckedGt<'_, G>,
    mut step: EvalStep<G>,
) -> Result<Value<G>, EngineFailure> {
    let mut conts: Vec<ApplyArgsFrame<G>> = Vec::new();

    'eval: loop {
        let produced: Value<G> = match step {
            EvalStep::Force(suspension) => {
                m.charge(Transition::ForceSuspension)?;
                match suspension.content {
                    SuspensionContent::SuspendedTerm {
                        depth,
                        environment,
                        term,
                    } => {
                        step = EvalStep::Term {
                            depth,
                            env: environment,
                            expected: suspension.core_type,
                            term,
                            extra_rev: Vec::new(),
                        };
                        continue 'eval;
                    }
                    SuspensionContent::SuspendedValue(val) => val.into_inner(),
                }
            }
            EvalStep::Apply { value, argument } => match value {
                Value::Lambda {
                    binder_type,
                    body_type,
                    depth: closure_depth,
                    environment: closure_env,
                    body,
                } => {
                    require_core_type(m, &binder_type, &argument.core_type)?;
                    m.charge(Transition::EnterBeta)?;
                    let extended = closure_env.extend(argument);
                    step = EvalStep::Term {
                        depth: closure_depth.inc(),
                        env: extended,
                        expected: body_type,
                        term: body,
                        extra_rev: Vec::new(),
                    };
                    continue 'eval;
                }
                Value::Neutral(mut neutral) => {
                    m.charge(Transition::ExtendNeutral)?;
                    match &neutral.result_type {
                        CoreType::Arrow(domain, codomain) => {
                            require_core_type(m, domain, &argument.core_type)?;
                            let dom = (**domain).clone();
                            let cod = (**codomain).clone();
                            neutral.arguments.push(NeutralArgument {
                                arg_type: dom,
                                arg: argument,
                            });
                            neutral.result_type = cod;
                            Value::Neutral(neutral)
                        }
                        other => return Err(EngineFailure::ExpectedArrow(other.clone())),
                    }
                }
                other => return Err(EngineFailure::ExpectedArrow(other.value_type())),
            },
            EvalStep::Term {
                depth,
                env,
                expected,
                term,
                extra_rev,
            } => {
                let (head_term, mut arguments_rev) =
                    collect_application_spine(m, depth, &env, &term, extra_rev)?;

                let ensure_no_args =
                    |m: &mut Machine, expected_ty: &CoreType, args: &[PendingArgument<G>]| {
                        require_core_type(m, &CoreType::Prop, expected_ty)?;
                        if !args.is_empty() {
                            return Err(EngineFailure::ExpectedArrow(CoreType::Prop));
                        }
                        Ok(())
                    };

                match &head_term {
                    CanonicalTerm::Bound(index) => {
                        let entry = lookup_environment(m, *index, &env)?;
                        conts.push(ApplyArgsFrame {
                            expected,
                            remaining_rev: arguments_rev,
                        });
                        step = EvalStep::Force(entry);
                        continue 'eval;
                    }
                    CanonicalTerm::Global(global) => {
                        let actual = gt.lookup(global, &expected)?;
                        let neutral = Neutral {
                            head: SemanticHead::Global(global.clone()),
                            head_type: actual.clone(),
                            arguments: Vec::new(),
                            result_type: actual,
                        };
                        conts.push(ApplyArgsFrame {
                            expected,
                            remaining_rev: arguments_rev,
                        });
                        Value::Neutral(neutral)
                    }
                    CanonicalTerm::Intrinsic(intrinsic) => {
                        let actual = intrinsic.core_type();
                        let neutral = Neutral {
                            head: SemanticHead::Intrinsic(*intrinsic),
                            head_type: actual.clone(),
                            arguments: Vec::new(),
                            result_type: actual,
                        };
                        conts.push(ApplyArgsFrame {
                            expected,
                            remaining_rev: arguments_rev,
                        });
                        Value::Neutral(neutral)
                    }
                    CanonicalTerm::LogicalSelect(ty) => {
                        let actual = ty.clone().logical_selection_type();
                        let neutral = Neutral {
                            head: SemanticHead::LogicalSelect(ty.clone()),
                            head_type: actual.clone(),
                            arguments: Vec::new(),
                            result_type: actual,
                        };
                        conts.push(ApplyArgsFrame {
                            expected,
                            remaining_rev: arguments_rev,
                        });
                        Value::Neutral(neutral)
                    }
                    CanonicalTerm::OpaqueInteger(n) => {
                        let neutral = Neutral {
                            head: SemanticHead::OpaqueInteger(n.clone()),
                            head_type: CoreType::Set,
                            arguments: Vec::new(),
                            result_type: CoreType::Set,
                        };
                        conts.push(ApplyArgsFrame {
                            expected,
                            remaining_rev: arguments_rev,
                        });
                        Value::Neutral(neutral)
                    }
                    CanonicalTerm::Lam(binder_type, body) => match arguments_rev.pop() {
                        None => match &expected {
                            CoreType::Arrow(expected_binder, body_type) => {
                                require_core_type(m, expected_binder, binder_type)?;
                                Value::Lambda {
                                    binder_type: binder_type.clone(),
                                    body_type: (**body_type).clone(),
                                    depth,
                                    environment: env,
                                    body: (**body).clone(),
                                }
                            }
                            other => return Err(EngineFailure::ExpectedArrow(other.clone())),
                        },
                        Some(PendingArgument {
                            depth: arg_depth,
                            environment: arg_env,
                            term: arg_term,
                        }) => {
                            m.charge(Transition::ApplyValue)?;
                            let suspended = TypedSuspension {
                                core_type: binder_type.clone(),
                                content: SuspensionContent::SuspendedTerm {
                                    depth: arg_depth,
                                    environment: arg_env,
                                    term: arg_term,
                                },
                            };
                            m.charge(Transition::EnterBeta)?;
                            let extended = env.extend(suspended);
                            step = EvalStep::Term {
                                depth: depth.inc(),
                                env: extended,
                                expected,
                                term: (**body).clone(),
                                extra_rev: arguments_rev,
                            };
                            continue 'eval;
                        }
                    },
                    CanonicalTerm::Falsum => {
                        ensure_no_args(m, &expected, &arguments_rev)?;
                        Value::Falsum
                    }
                    CanonicalTerm::Truth => {
                        ensure_no_args(m, &expected, &arguments_rev)?;
                        Value::Truth
                    }
                    CanonicalTerm::Not(child) => {
                        ensure_no_args(m, &expected, &arguments_rev)?;
                        Value::Negation(TypedSuspension {
                            core_type: CoreType::Prop,
                            content: SuspensionContent::SuspendedTerm {
                                depth,
                                environment: env,
                                term: (**child).clone(),
                            },
                        })
                    }
                    CanonicalTerm::And(left, right) => {
                        ensure_no_args(m, &expected, &arguments_rev)?;
                        Value::Conjunction(
                            TypedSuspension {
                                core_type: CoreType::Prop,
                                content: SuspensionContent::SuspendedTerm {
                                    depth,
                                    environment: env.clone(),
                                    term: (**left).clone(),
                                },
                            },
                            TypedSuspension {
                                core_type: CoreType::Prop,
                                content: SuspensionContent::SuspendedTerm {
                                    depth,
                                    environment: env,
                                    term: (**right).clone(),
                                },
                            },
                        )
                    }
                    CanonicalTerm::Or(left, right) => {
                        ensure_no_args(m, &expected, &arguments_rev)?;
                        Value::Disjunction(
                            TypedSuspension {
                                core_type: CoreType::Prop,
                                content: SuspensionContent::SuspendedTerm {
                                    depth,
                                    environment: env.clone(),
                                    term: (**left).clone(),
                                },
                            },
                            TypedSuspension {
                                core_type: CoreType::Prop,
                                content: SuspensionContent::SuspendedTerm {
                                    depth,
                                    environment: env,
                                    term: (**right).clone(),
                                },
                            },
                        )
                    }
                    CanonicalTerm::Imp(premise, conclusion) => {
                        ensure_no_args(m, &expected, &arguments_rev)?;
                        Value::Implication(
                            TypedSuspension {
                                core_type: CoreType::Prop,
                                content: SuspensionContent::SuspendedTerm {
                                    depth,
                                    environment: env.clone(),
                                    term: (**premise).clone(),
                                },
                            },
                            TypedSuspension {
                                core_type: CoreType::Prop,
                                content: SuspensionContent::SuspendedTerm {
                                    depth,
                                    environment: env,
                                    term: (**conclusion).clone(),
                                },
                            },
                        )
                    }
                    CanonicalTerm::Eq(op_type, left, right) => {
                        ensure_no_args(m, &expected, &arguments_rev)?;
                        Value::Equality(
                            op_type.clone(),
                            TypedSuspension {
                                core_type: op_type.clone(),
                                content: SuspensionContent::SuspendedTerm {
                                    depth,
                                    environment: env.clone(),
                                    term: (**left).clone(),
                                },
                            },
                            TypedSuspension {
                                core_type: op_type.clone(),
                                content: SuspensionContent::SuspendedTerm {
                                    depth,
                                    environment: env,
                                    term: (**right).clone(),
                                },
                            },
                        )
                    }
                    CanonicalTerm::Forall(binder_type, body) => {
                        ensure_no_args(m, &expected, &arguments_rev)?;
                        Value::Universal(BinderClosure {
                            binder_type: binder_type.clone(),
                            depth,
                            environment: env,
                            body: (**body).clone(),
                        })
                    }
                    CanonicalTerm::Exists(binder_type, body) => {
                        ensure_no_args(m, &expected, &arguments_rev)?;
                        Value::Existential(BinderClosure {
                            binder_type: binder_type.clone(),
                            depth,
                            environment: env,
                            body: (**body).clone(),
                        })
                    }
                    CanonicalTerm::App(_, _) => {
                        return Err(EngineFailure::TypeFlowMismatch {
                            expected: expected.clone(),
                            actual: expected,
                        });
                    }
                }
            }
        };

        while let Some(mut frame) = conts.pop() {
            if let Some(arg) = frame.remaining_rev.pop() {
                m.charge(Transition::ApplyValue)?;
                match produced.value_type() {
                    CoreType::Arrow(ref domain, _) => {
                        let suspended = TypedSuspension {
                            core_type: (**domain).clone(),
                            content: SuspensionContent::SuspendedTerm {
                                depth: arg.depth,
                                environment: arg.environment,
                                term: arg.term,
                            },
                        };
                        conts.push(frame);
                        step = EvalStep::Apply {
                            value: produced,
                            argument: suspended,
                        };
                        continue 'eval;
                    }
                    actual => return Err(EngineFailure::ExpectedArrow(actual)),
                }
            } else {
                require_core_type(m, &frame.expected, &produced.value_type())?;
            }
        }
        return Ok(produced);
    }
}

fn force<G: Clone + Ord>(
    m: &mut Machine,
    gt: &CheckedGt<'_, G>,
    suspension: &TypedSuspension<G>,
) -> Result<Value<G>, EngineFailure> {
    run_eval_loop(m, gt, EvalStep::Force(suspension.clone()))
}

fn evaluate_exact<G: Clone + Ord>(
    m: &mut Machine,
    gt: &CheckedGt<'_, G>,
    depth: Depth,
    env: &Environment<G>,
    expected: &CoreType,
    term: &CanonicalTerm<G>,
) -> Result<Value<G>, EngineFailure> {
    run_eval_loop(
        m,
        gt,
        EvalStep::Term {
            depth,
            env: env.clone(),
            expected: expected.clone(),
            term: term.clone(),
            extra_rev: Vec::new(),
        },
    )
}

fn apply_value<G: Clone + Ord>(
    m: &mut Machine,
    gt: &CheckedGt<'_, G>,
    _caller_depth: Depth,
    value: Value<G>,
    argument: TypedSuspension<G>,
) -> Result<Value<G>, EngineFailure> {
    run_eval_loop(m, gt, EvalStep::Apply { value, argument })
}

fn reflect<G>(
    m: &mut Machine,
    depth: Depth,
    core_type: CoreType,
) -> Result<TypedSuspension<G>, EngineFailure> {
    m.charge(Transition::ReflectBinder)?;
    let neutral = Neutral {
        head: SemanticHead::Local(Lvl(depth.0)),
        head_type: core_type.clone(),
        arguments: Vec::new(),
        result_type: core_type.clone(),
    };
    Ok(TypedSuspension {
        core_type,
        content: SuspensionContent::SuspendedValue(BoxedValue::new(Value::Neutral(neutral))),
    })
}

fn has_head_redex<G: Clone>(
    m: &mut Machine,
    content: &SuspensionContent<G>,
) -> Result<bool, EngineFailure> {
    let mut applied = false;
    let mut cur = content.clone();
    loop {
        match cur {
            SuspensionContent::SuspendedTerm {
                depth,
                environment,
                term,
            } => {
                m.charge(Transition::ObserveCode)?;
                match &term {
                    CanonicalTerm::App(function, _) => {
                        applied = true;
                        cur = SuspensionContent::SuspendedTerm {
                            depth,
                            environment,
                            term: (**function).clone(),
                        };
                    }
                    CanonicalTerm::Bound(index) => {
                        let captured = lookup_environment(m, *index, &environment)?;
                        cur = captured.content;
                    }
                    CanonicalTerm::Lam(_, _) => return Ok(applied),
                    _ => return Ok(false),
                }
            }
            SuspensionContent::SuspendedValue(val) => {
                m.charge(Transition::CompareSemanticValue)?;
                return Ok(matches!(*val, Value::Lambda { .. }) && applied);
            }
        }
    }
}

fn resolve_content<G: Clone>(
    m: &mut Machine,
    content: SuspensionContent<G>,
) -> Result<SuspensionContent<G>, EngineFailure> {
    let mut cur = content;
    loop {
        match cur {
            SuspensionContent::SuspendedTerm {
                depth,
                environment,
                term,
            } => {
                m.charge(Transition::ObserveCode)?;
                if let CanonicalTerm::Bound(index) = &term {
                    let captured = lookup_environment(m, *index, &environment)?;
                    cur = captured.content;
                } else {
                    return Ok(SuspensionContent::SuspendedTerm {
                        depth,
                        environment,
                        term,
                    });
                }
            }
            other @ SuspensionContent::SuspendedValue(_) => {
                m.charge(Transition::CompareSemanticValue)?;
                return Ok(other);
            }
        }
    }
}

fn congruent_contents<G: Clone + Eq>(
    m: &mut Machine,
    depth: Depth,
    left: SuspensionContent<G>,
    right: SuspensionContent<G>,
) -> Result<bool, EngineFailure> {
    let mut stack = vec![(depth, left, right)];

    while let Some((depth, left, right)) = stack.pop() {
        let left_head = resolve_content(m, left)?;
        let right_head = resolve_content(m, right)?;
        match (left_head, right_head) {
            (
                SuspensionContent::SuspendedTerm {
                    depth: ld,
                    environment: le,
                    term: lt,
                },
                SuspensionContent::SuspendedTerm {
                    depth: rd,
                    environment: re,
                    term: rt,
                },
            ) => {
                let make_pair = |lc: &CanonicalTerm<G>, rc: &CanonicalTerm<G>| {
                    (
                        depth,
                        SuspensionContent::SuspendedTerm {
                            depth: ld,
                            environment: le.clone(),
                            term: lc.clone(),
                        },
                        SuspensionContent::SuspendedTerm {
                            depth: rd,
                            environment: re.clone(),
                            term: rc.clone(),
                        },
                    )
                };
                match (&lt, &rt) {
                    (CanonicalTerm::Global(lg), CanonicalTerm::Global(rg)) => {
                        if lg != rg {
                            return Ok(false);
                        }
                    }
                    (CanonicalTerm::Intrinsic(li), CanonicalTerm::Intrinsic(ri)) => {
                        if li != ri {
                            return Ok(false);
                        }
                    }
                    (CanonicalTerm::LogicalSelect(lty), CanonicalTerm::LogicalSelect(rty)) => {
                        if !compare_core_type(m, lty, rty)? {
                            return Ok(false);
                        }
                    }
                    (CanonicalTerm::OpaqueInteger(ln), CanonicalTerm::OpaqueInteger(rn)) => {
                        if ln != rn {
                            return Ok(false);
                        }
                    }
                    (CanonicalTerm::App(lf, la), CanonicalTerm::App(rf, ra))
                    | (CanonicalTerm::And(lf, la), CanonicalTerm::And(rf, ra))
                    | (CanonicalTerm::Or(lf, la), CanonicalTerm::Or(rf, ra))
                    | (CanonicalTerm::Imp(lf, la), CanonicalTerm::Imp(rf, ra)) => {
                        stack.push(make_pair(la, ra));
                        stack.push(make_pair(lf, rf));
                    }
                    (CanonicalTerm::Lam(lty, lb), CanonicalTerm::Lam(rty, rb))
                    | (CanonicalTerm::Forall(lty, lb), CanonicalTerm::Forall(rty, rb))
                    | (CanonicalTerm::Exists(lty, lb), CanonicalTerm::Exists(rty, rb)) => {
                        if !compare_core_type(m, lty, rty)? {
                            return Ok(false);
                        }
                        let arg = reflect(m, depth, lty.clone())?;
                        stack.push((
                            depth.inc(),
                            SuspensionContent::SuspendedTerm {
                                depth: ld.inc(),
                                environment: le.extend(arg.clone()),
                                term: (**lb).clone(),
                            },
                            SuspensionContent::SuspendedTerm {
                                depth: rd.inc(),
                                environment: re.extend(arg),
                                term: (**rb).clone(),
                            },
                        ));
                    }
                    (CanonicalTerm::Falsum, CanonicalTerm::Falsum)
                    | (CanonicalTerm::Truth, CanonicalTerm::Truth) => {}
                    (CanonicalTerm::Not(lc), CanonicalTerm::Not(rc)) => {
                        stack.push(make_pair(lc, rc));
                    }
                    (CanonicalTerm::Eq(lty, lf, ls), CanonicalTerm::Eq(rty, rf, rs)) => {
                        if !compare_core_type(m, lty, rty)? {
                            return Ok(false);
                        }
                        stack.push(make_pair(ls, rs));
                        stack.push(make_pair(lf, rf));
                    }
                    _ => return Ok(false),
                }
            }
            (SuspensionContent::SuspendedValue(lv), SuspensionContent::SuspendedValue(rv)) => {
                match (&*lv, &*rv) {
                    (
                        Value::Neutral(Neutral {
                            head: SemanticHead::Local(ll),
                            head_type: lt,
                            arguments: la,
                            ..
                        }),
                        Value::Neutral(Neutral {
                            head: SemanticHead::Local(rl),
                            head_type: rt,
                            arguments: ra,
                            ..
                        }),
                    ) if la.is_empty() && ra.is_empty() && ll == rl => {
                        if !compare_core_type(m, lt, rt)? {
                            return Ok(false);
                        }
                    }
                    _ => return Ok(false),
                }
            }
            _ => return Ok(false),
        }
    }
    Ok(true)
}

fn enter_binder<G: Clone + Ord>(
    m: &mut Machine,
    gt: &CheckedGt<'_, G>,
    closure: &BinderClosure<G>,
    argument: TypedSuspension<G>,
) -> Result<Value<G>, EngineFailure> {
    require_core_type(m, &closure.binder_type, &argument.core_type)?;
    let extended = closure.environment.extend(argument);
    evaluate_exact(
        m,
        gt,
        closure.depth.inc(),
        &extended,
        &CoreType::Prop,
        &closure.body,
    )
}

fn compare_semantic_heads<G: Eq>(
    m: &mut Machine,
    left: &SemanticHead<G>,
    right: &SemanticHead<G>,
) -> Result<bool, EngineFailure> {
    match (left, right) {
        (SemanticHead::Local(l), SemanticHead::Local(r)) => Ok(l == r),
        (SemanticHead::Global(l), SemanticHead::Global(r)) => Ok(l == r),
        (SemanticHead::Intrinsic(l), SemanticHead::Intrinsic(r)) => Ok(l == r),
        (SemanticHead::LogicalSelect(l), SemanticHead::LogicalSelect(r)) => {
            compare_core_type(m, l, r)
        }
        (SemanticHead::OpaqueInteger(l), SemanticHead::OpaqueInteger(r)) => Ok(l == r),
        _ => Ok(false),
    }
}

enum CompareTask<G> {
    Values {
        depth: Depth,
        core_type: CoreType,
        pair: Box<(Value<G>, Value<G>)>,
    },
    Suspensions {
        depth: Depth,
        core_type: CoreType,
        left: TypedSuspension<G>,
        right: TypedSuspension<G>,
    },
    Neutrals {
        depth: Depth,
        left: Neutral<G>,
        right: Neutral<G>,
    },
    NeutralArgs {
        depth: Depth,
        left: Vec<NeutralArgument<G>>,
        right: Vec<NeutralArgument<G>>,
        index: usize,
    },
}

fn compare_values<G: Clone + Ord>(
    m: &mut Machine,
    gt: &CheckedGt<'_, G>,
    depth: Depth,
    core_type: &CoreType,
    left: &Value<G>,
    right: &Value<G>,
) -> Result<bool, EngineFailure> {
    let mut stack = vec![CompareTask::Values {
        depth,
        core_type: core_type.clone(),
        pair: Box::new((left.clone(), right.clone())),
    }];

    while let Some(task) = stack.pop() {
        match task {
            CompareTask::Suspensions {
                depth,
                core_type,
                left,
                right,
            } => {
                let left_redex = has_head_redex(m, &left.content)?;
                let may_reduce = if left_redex {
                    true
                } else {
                    has_head_redex(m, &right.content)?
                };
                let congruent = if may_reduce {
                    congruent_contents(m, depth, left.content.clone(), right.content.clone())?
                } else {
                    false
                };
                if !congruent {
                    let lv = force(m, gt, &left)?;
                    let rv = force(m, gt, &right)?;
                    stack.push(CompareTask::Values {
                        depth,
                        core_type,
                        pair: Box::new((lv, rv)),
                    });
                }
            }
            CompareTask::Neutrals { depth, left, right } => {
                if !compare_semantic_heads(m, &left.head, &right.head)? {
                    return Ok(false);
                }
                let same_head_ty = compare_core_type(m, &left.head_type, &right.head_type)?;
                let same_res = if same_head_ty {
                    compare_core_type(m, &left.result_type, &right.result_type)?
                } else {
                    false
                };
                if !same_res {
                    return Ok(false);
                }
                stack.push(CompareTask::NeutralArgs {
                    depth,
                    left: left.arguments,
                    right: right.arguments,
                    index: 0,
                });
            }
            CompareTask::NeutralArgs {
                depth,
                left,
                right,
                index,
            } => match (left.get(index), right.get(index)) {
                (None, None) => {}
                (Some(la), Some(ra)) => {
                    m.charge(Transition::TraverseNeutralArgument)?;
                    if !compare_core_type(m, &la.arg_type, &ra.arg_type)? {
                        return Ok(false);
                    }
                    let arg_type = la.arg_type.clone();
                    let la_arg = la.arg.clone();
                    let ra_arg = ra.arg.clone();
                    stack.push(CompareTask::NeutralArgs {
                        depth,
                        left,
                        right,
                        index: index + 1,
                    });
                    stack.push(CompareTask::Suspensions {
                        depth,
                        core_type: arg_type,
                        left: la_arg,
                        right: ra_arg,
                    });
                }
                (None, Some(_)) | (Some(_), None) => {
                    m.charge(Transition::TraverseNeutralArgument)?;
                    return Ok(false);
                }
            },
            CompareTask::Values {
                depth,
                core_type,
                pair,
            } => {
                let (left, right) = *pair;
                m.charge(Transition::CompareSemanticValue)?;
                match &core_type {
                    CoreType::Arrow(domain, result) => match (&left, &right) {
                        (Value::Lambda { .. }, Value::Lambda { .. })
                        | (Value::Lambda { .. }, Value::Neutral(_))
                        | (Value::Neutral(_), Value::Lambda { .. }) => {
                            let reflected = reflect(m, depth, (**domain).clone())?;
                            m.charge(Transition::ApplyValue)?;
                            let left_res = apply_value(m, gt, depth, left, reflected.clone())?;
                            require_core_type(m, result, &left_res.value_type())?;
                            m.charge(Transition::ApplyValue)?;
                            let right_res = apply_value(m, gt, depth, right, reflected)?;
                            require_core_type(m, result, &right_res.value_type())?;
                            stack.push(CompareTask::Values {
                                depth: depth.inc(),
                                core_type: (**result).clone(),
                                pair: Box::new((left_res, right_res)),
                            });
                        }
                        (Value::Neutral(_), Value::Neutral(_)) => {
                            let (Value::Neutral(ln), Value::Neutral(rn)) = (left, right) else {
                                unreachable!()
                            };
                            stack.push(CompareTask::Neutrals {
                                depth,
                                left: ln,
                                right: rn,
                            });
                        }
                        _ => {
                            let actual = match left {
                                Value::Lambda { .. } | Value::Neutral(_) => right.value_type(),
                                _ => left.value_type(),
                            };
                            return Err(EngineFailure::TypeFlowMismatch {
                                expected: core_type,
                                actual,
                            });
                        }
                    },
                    CoreType::Set => match (left, right) {
                        (Value::Neutral(ln), Value::Neutral(rn)) => {
                            stack.push(CompareTask::Neutrals {
                                depth,
                                left: ln,
                                right: rn,
                            });
                        }
                        _ => return Ok(false),
                    },
                    CoreType::Prop => match (left, right) {
                        (Value::Truth, Value::Truth) | (Value::Falsum, Value::Falsum) => {}
                        (Value::Negation(lc), Value::Negation(rc)) => {
                            stack.push(CompareTask::Suspensions {
                                depth,
                                core_type: CoreType::Prop,
                                left: lc,
                                right: rc,
                            });
                        }
                        (Value::Conjunction(lf, ls), Value::Conjunction(rf, rs))
                        | (Value::Disjunction(lf, ls), Value::Disjunction(rf, rs))
                        | (Value::Implication(lf, ls), Value::Implication(rf, rs)) => {
                            stack.push(CompareTask::Suspensions {
                                depth,
                                core_type: CoreType::Prop,
                                left: ls,
                                right: rs,
                            });
                            stack.push(CompareTask::Suspensions {
                                depth,
                                core_type: CoreType::Prop,
                                left: lf,
                                right: rf,
                            });
                        }
                        (Value::Equality(lt, lf, ls), Value::Equality(rt, rf, rs)) => {
                            if !compare_core_type(m, &lt, &rt)? {
                                return Ok(false);
                            }
                            stack.push(CompareTask::Suspensions {
                                depth,
                                core_type: lt.clone(),
                                left: ls,
                                right: rs,
                            });
                            stack.push(CompareTask::Suspensions {
                                depth,
                                core_type: lt,
                                left: lf,
                                right: rf,
                            });
                        }
                        (Value::Universal(lc), Value::Universal(rc))
                        | (Value::Existential(lc), Value::Existential(rc)) => {
                            if !compare_core_type(m, &lc.binder_type, &rc.binder_type)? {
                                return Ok(false);
                            }
                            let arg = reflect(m, depth, lc.binder_type.clone())?;
                            let lb = enter_binder(m, gt, &lc, arg.clone())?;
                            let rb = enter_binder(m, gt, &rc, arg)?;
                            stack.push(CompareTask::Values {
                                depth: depth.inc(),
                                core_type: CoreType::Prop,
                                pair: Box::new((lb, rb)),
                            });
                        }
                        (Value::Neutral(ln), Value::Neutral(rn)) => {
                            stack.push(CompareTask::Neutrals {
                                depth,
                                left: ln,
                                right: rn,
                            });
                        }
                        _ => return Ok(false),
                    },
                }
            }
        }
    }
    Ok(true)
}

enum QuoteTask<G> {
    Value {
        depth: Depth,
        core_type: CoreType,
        value: Value<G>,
    },
    Suspension {
        depth: Depth,
        core_type: CoreType,
        suspension: TypedSuspension<G>,
    },
}

enum QuoteBinKind {
    And,
    Or,
    Imp,
}

enum QuoteFrame<G> {
    Lam {
        domain: CoreType,
    },
    Not,
    BinAfterLeft {
        kind: QuoteBinKind,
        depth: Depth,
        rhs: TypedSuspension<G>,
    },
    BinAfterRight {
        kind: QuoteBinKind,
        left: CanonicalTerm<G>,
    },
    EqAfterLeft {
        op_ty: CoreType,
        depth: Depth,
        rhs: TypedSuspension<G>,
    },
    EqAfterRight {
        op_ty: CoreType,
        left: CanonicalTerm<G>,
    },
    Quant {
        is_forall: bool,
        binder_type: CoreType,
    },
    NeutralArg {
        depth: Depth,
        acc: CanonicalTerm<G>,
        remaining: VecDeque<NeutralArgument<G>>,
    },
}

fn quote_value<G: Clone + Ord>(
    m: &mut Machine,
    gt: &CheckedGt<'_, G>,
    depth: Depth,
    core_type: &CoreType,
    value: &Value<G>,
) -> Result<CanonicalTerm<G>, EngineFailure> {
    let mut frames: Vec<QuoteFrame<G>> = Vec::new();
    let mut task = QuoteTask::Value {
        depth,
        core_type: core_type.clone(),
        value: value.clone(),
    };

    'quote: loop {
        let mut produced: CanonicalTerm<G> = match task {
            QuoteTask::Suspension {
                depth,
                core_type,
                suspension,
            } => {
                let val = force(m, gt, &suspension)?;
                task = QuoteTask::Value {
                    depth,
                    core_type,
                    value: val,
                };
                continue 'quote;
            }
            QuoteTask::Value {
                depth,
                core_type,
                value,
            } => {
                enum QuoteLeaf<G> {
                    Term(CanonicalTerm<G>),
                    Neutral(Neutral<G>),
                }

                let leaf = match (&core_type, value) {
                    (CoreType::Arrow(domain, result), val @ Value::Lambda { .. }) => {
                        m.charge(Transition::QuoteConstructor)?;
                        let arg = reflect(m, depth, (**domain).clone())?;
                        m.charge(Transition::ApplyValue)?;
                        let body_val = apply_value(m, gt, depth, val, arg)?;
                        require_core_type(m, result, &body_val.value_type())?;
                        frames.push(QuoteFrame::Lam {
                            domain: (**domain).clone(),
                        });
                        task = QuoteTask::Value {
                            depth: depth.inc(),
                            core_type: (**result).clone(),
                            value: body_val,
                        };
                        continue 'quote;
                    }
                    (CoreType::Arrow(_, _), Value::Neutral(n)) => QuoteLeaf::Neutral(n),
                    (CoreType::Arrow(_, _), _) => {
                        return Err(EngineFailure::ExpectedArrow(core_type));
                    }
                    (CoreType::Set, Value::Neutral(n)) => QuoteLeaf::Neutral(n),
                    (CoreType::Set, _) => {
                        return Err(EngineFailure::TypeFlowMismatch {
                            expected: CoreType::Set,
                            actual: CoreType::Prop,
                        });
                    }
                    (CoreType::Prop, Value::Falsum) => {
                        m.charge(Transition::QuoteConstructor)?;
                        QuoteLeaf::Term(CanonicalTerm::Falsum)
                    }
                    (CoreType::Prop, Value::Truth) => {
                        m.charge(Transition::QuoteConstructor)?;
                        QuoteLeaf::Term(CanonicalTerm::Truth)
                    }
                    (CoreType::Prop, Value::Negation(c)) => {
                        m.charge(Transition::QuoteConstructor)?;
                        frames.push(QuoteFrame::Not);
                        task = QuoteTask::Suspension {
                            depth,
                            core_type: CoreType::Prop,
                            suspension: c,
                        };
                        continue 'quote;
                    }
                    (CoreType::Prop, Value::Conjunction(l, r)) => {
                        m.charge(Transition::QuoteConstructor)?;
                        frames.push(QuoteFrame::BinAfterLeft {
                            kind: QuoteBinKind::And,
                            depth,
                            rhs: r,
                        });
                        task = QuoteTask::Suspension {
                            depth,
                            core_type: CoreType::Prop,
                            suspension: l,
                        };
                        continue 'quote;
                    }
                    (CoreType::Prop, Value::Disjunction(l, r)) => {
                        m.charge(Transition::QuoteConstructor)?;
                        frames.push(QuoteFrame::BinAfterLeft {
                            kind: QuoteBinKind::Or,
                            depth,
                            rhs: r,
                        });
                        task = QuoteTask::Suspension {
                            depth,
                            core_type: CoreType::Prop,
                            suspension: l,
                        };
                        continue 'quote;
                    }
                    (CoreType::Prop, Value::Implication(l, r)) => {
                        m.charge(Transition::QuoteConstructor)?;
                        frames.push(QuoteFrame::BinAfterLeft {
                            kind: QuoteBinKind::Imp,
                            depth,
                            rhs: r,
                        });
                        task = QuoteTask::Suspension {
                            depth,
                            core_type: CoreType::Prop,
                            suspension: l,
                        };
                        continue 'quote;
                    }
                    (CoreType::Prop, Value::Equality(op_ty, l, r)) => {
                        m.charge(Transition::QuoteConstructor)?;
                        frames.push(QuoteFrame::EqAfterLeft {
                            op_ty: op_ty.clone(),
                            depth,
                            rhs: r,
                        });
                        task = QuoteTask::Suspension {
                            depth,
                            core_type: op_ty,
                            suspension: l,
                        };
                        continue 'quote;
                    }
                    (CoreType::Prop, Value::Universal(closure)) => {
                        m.charge(Transition::QuoteConstructor)?;
                        let arg = reflect(m, depth, closure.binder_type.clone())?;
                        let body_val = enter_binder(m, gt, &closure, arg)?;
                        frames.push(QuoteFrame::Quant {
                            is_forall: true,
                            binder_type: closure.binder_type,
                        });
                        task = QuoteTask::Value {
                            depth: depth.inc(),
                            core_type: CoreType::Prop,
                            value: body_val,
                        };
                        continue 'quote;
                    }
                    (CoreType::Prop, Value::Existential(closure)) => {
                        m.charge(Transition::QuoteConstructor)?;
                        let arg = reflect(m, depth, closure.binder_type.clone())?;
                        let body_val = enter_binder(m, gt, &closure, arg)?;
                        frames.push(QuoteFrame::Quant {
                            is_forall: false,
                            binder_type: closure.binder_type,
                        });
                        task = QuoteTask::Value {
                            depth: depth.inc(),
                            core_type: CoreType::Prop,
                            value: body_val,
                        };
                        continue 'quote;
                    }
                    (CoreType::Prop, Value::Neutral(n)) => QuoteLeaf::Neutral(n),
                    (CoreType::Prop, _) => {
                        return Err(EngineFailure::TypeFlowMismatch {
                            expected: CoreType::Prop,
                            actual: core_type,
                        });
                    }
                };

                match leaf {
                    QuoteLeaf::Term(t) => t,
                    QuoteLeaf::Neutral(neutral) => {
                        m.charge(Transition::QuoteConstructor)?;
                        let head_term = match neutral.head {
                            SemanticHead::Local(lvl) => {
                                CanonicalTerm::Bound(level_to_index(depth, lvl)?)
                            }
                            SemanticHead::Global(g) => CanonicalTerm::Global(g),
                            SemanticHead::Intrinsic(i) => CanonicalTerm::Intrinsic(i),
                            SemanticHead::LogicalSelect(ty) => CanonicalTerm::LogicalSelect(ty),
                            SemanticHead::OpaqueInteger(n) => CanonicalTerm::OpaqueInteger(n),
                        };
                        let mut remaining: VecDeque<NeutralArgument<G>> = neutral.arguments.into();
                        if let Some(first) = remaining.pop_front() {
                            m.charge(Transition::QuoteConstructor)?;
                            frames.push(QuoteFrame::NeutralArg {
                                depth,
                                acc: head_term,
                                remaining,
                            });
                            task = QuoteTask::Suspension {
                                depth,
                                core_type: first.arg_type,
                                suspension: first.arg,
                            };
                            continue 'quote;
                        }
                        head_term
                    }
                }
            }
        };

        while let Some(frame) = frames.pop() {
            match frame {
                QuoteFrame::Lam { domain } => {
                    produced = CanonicalTerm::lam(domain, produced);
                }
                QuoteFrame::Not => {
                    produced = CanonicalTerm::not(produced);
                }
                QuoteFrame::BinAfterLeft { kind, depth, rhs } => {
                    frames.push(QuoteFrame::BinAfterRight {
                        kind,
                        left: produced,
                    });
                    task = QuoteTask::Suspension {
                        depth,
                        core_type: CoreType::Prop,
                        suspension: rhs,
                    };
                    continue 'quote;
                }
                QuoteFrame::BinAfterRight { kind, left } => {
                    produced = match kind {
                        QuoteBinKind::And => CanonicalTerm::and(left, produced),
                        QuoteBinKind::Or => CanonicalTerm::or(left, produced),
                        QuoteBinKind::Imp => CanonicalTerm::imp(left, produced),
                    };
                }
                QuoteFrame::EqAfterLeft { op_ty, depth, rhs } => {
                    frames.push(QuoteFrame::EqAfterRight {
                        op_ty: op_ty.clone(),
                        left: produced,
                    });
                    task = QuoteTask::Suspension {
                        depth,
                        core_type: op_ty,
                        suspension: rhs,
                    };
                    continue 'quote;
                }
                QuoteFrame::EqAfterRight { op_ty, left } => {
                    produced = CanonicalTerm::eq_term(op_ty, left, produced);
                }
                QuoteFrame::Quant {
                    is_forall,
                    binder_type,
                } => {
                    produced = if is_forall {
                        CanonicalTerm::forall(binder_type, produced)
                    } else {
                        CanonicalTerm::exists(binder_type, produced)
                    };
                }
                QuoteFrame::NeutralArg {
                    depth,
                    acc,
                    mut remaining,
                } => {
                    let next_acc = CanonicalTerm::app(acc, produced);
                    if let Some(next) = remaining.pop_front() {
                        m.charge(Transition::QuoteConstructor)?;
                        frames.push(QuoteFrame::NeutralArg {
                            depth,
                            acc: next_acc,
                            remaining,
                        });
                        task = QuoteTask::Suspension {
                            depth,
                            core_type: next.arg_type,
                            suspension: next.arg,
                        };
                        continue 'quote;
                    }
                    produced = next_acc;
                }
            }
        }
        return Ok(produced);
    }
}

enum MatTask<G> {
    Term {
        target_depth: Depth,
        local_binders: usize,
        env: Environment<G>,
        term: CanonicalTerm<G>,
    },
    Suspension {
        target_depth: Depth,
        suspension: TypedSuspension<G>,
    },
}

enum MatBinKind {
    App,
    And,
    Or,
    Imp,
}

enum MatFrame<G> {
    Lam(CoreType),
    Not,
    Forall(CoreType),
    Exists(CoreType),
    BinAfterLeft {
        kind: MatBinKind,
        target_depth: Depth,
        local_binders: usize,
        env: Environment<G>,
        rhs: CanonicalTerm<G>,
    },
    BinAfterRight {
        kind: MatBinKind,
        left: CanonicalTerm<G>,
    },
    EqAfterLeft {
        op_ty: CoreType,
        target_depth: Depth,
        local_binders: usize,
        env: Environment<G>,
        rhs: CanonicalTerm<G>,
    },
    EqAfterRight {
        op_ty: CoreType,
        left: CanonicalTerm<G>,
    },
}

fn run_materialize_loop<G: Clone + Ord>(
    m: &mut Machine,
    gt: &CheckedGt<'_, G>,
    mut task: MatTask<G>,
) -> Result<CanonicalTerm<G>, EngineFailure> {
    let mut frames: Vec<MatFrame<G>> = Vec::new();

    'mat: loop {
        let mut produced: CanonicalTerm<G> = match task {
            MatTask::Suspension {
                target_depth,
                suspension,
            } => match suspension.content {
                SuspensionContent::SuspendedTerm {
                    environment, term, ..
                } => {
                    task = MatTask::Term {
                        target_depth,
                        local_binders: 0,
                        env: environment,
                        term,
                    };
                    continue 'mat;
                }
                SuspensionContent::SuspendedValue(val) => {
                    quote_value(m, gt, target_depth, &suspension.core_type, &val)?
                }
            },
            MatTask::Term {
                target_depth,
                local_binders,
                env,
                term,
            } => {
                m.charge(Transition::MaterializeConstructor)?;
                match &term {
                    CanonicalTerm::Bound(index) => {
                        let index = *index;
                        if index < local_binders {
                            m.charge(Transition::QuoteConstructor)?;
                            CanonicalTerm::Bound(index)
                        } else {
                            let suspension = lookup_environment(m, index - local_binders, &env)?;
                            task = MatTask::Suspension {
                                target_depth,
                                suspension,
                            };
                            continue 'mat;
                        }
                    }
                    CanonicalTerm::Global(_)
                    | CanonicalTerm::Intrinsic(_)
                    | CanonicalTerm::LogicalSelect(_)
                    | CanonicalTerm::OpaqueInteger(_)
                    | CanonicalTerm::Falsum
                    | CanonicalTerm::Truth => {
                        m.charge(Transition::QuoteConstructor)?;
                        term
                    }
                    CanonicalTerm::App(f, a) => {
                        m.charge(Transition::QuoteConstructor)?;
                        frames.push(MatFrame::BinAfterLeft {
                            kind: MatBinKind::App,
                            target_depth,
                            local_binders,
                            env: env.clone(),
                            rhs: (**a).clone(),
                        });
                        task = MatTask::Term {
                            target_depth,
                            local_binders,
                            env,
                            term: (**f).clone(),
                        };
                        continue 'mat;
                    }
                    CanonicalTerm::Lam(ty, b) => {
                        m.charge(Transition::QuoteConstructor)?;
                        frames.push(MatFrame::Lam(ty.clone()));
                        task = MatTask::Term {
                            target_depth: target_depth.inc(),
                            local_binders: local_binders + 1,
                            env,
                            term: (**b).clone(),
                        };
                        continue 'mat;
                    }
                    CanonicalTerm::Not(p) => {
                        m.charge(Transition::QuoteConstructor)?;
                        frames.push(MatFrame::Not);
                        task = MatTask::Term {
                            target_depth,
                            local_binders,
                            env,
                            term: (**p).clone(),
                        };
                        continue 'mat;
                    }
                    CanonicalTerm::And(l, r) => {
                        m.charge(Transition::QuoteConstructor)?;
                        frames.push(MatFrame::BinAfterLeft {
                            kind: MatBinKind::And,
                            target_depth,
                            local_binders,
                            env: env.clone(),
                            rhs: (**r).clone(),
                        });
                        task = MatTask::Term {
                            target_depth,
                            local_binders,
                            env,
                            term: (**l).clone(),
                        };
                        continue 'mat;
                    }
                    CanonicalTerm::Or(l, r) => {
                        m.charge(Transition::QuoteConstructor)?;
                        frames.push(MatFrame::BinAfterLeft {
                            kind: MatBinKind::Or,
                            target_depth,
                            local_binders,
                            env: env.clone(),
                            rhs: (**r).clone(),
                        });
                        task = MatTask::Term {
                            target_depth,
                            local_binders,
                            env,
                            term: (**l).clone(),
                        };
                        continue 'mat;
                    }
                    CanonicalTerm::Imp(l, r) => {
                        m.charge(Transition::QuoteConstructor)?;
                        frames.push(MatFrame::BinAfterLeft {
                            kind: MatBinKind::Imp,
                            target_depth,
                            local_binders,
                            env: env.clone(),
                            rhs: (**r).clone(),
                        });
                        task = MatTask::Term {
                            target_depth,
                            local_binders,
                            env,
                            term: (**l).clone(),
                        };
                        continue 'mat;
                    }
                    CanonicalTerm::Eq(ty, l, r) => {
                        m.charge(Transition::QuoteConstructor)?;
                        frames.push(MatFrame::EqAfterLeft {
                            op_ty: ty.clone(),
                            target_depth,
                            local_binders,
                            env: env.clone(),
                            rhs: (**r).clone(),
                        });
                        task = MatTask::Term {
                            target_depth,
                            local_binders,
                            env,
                            term: (**l).clone(),
                        };
                        continue 'mat;
                    }
                    CanonicalTerm::Forall(ty, b) => {
                        m.charge(Transition::QuoteConstructor)?;
                        frames.push(MatFrame::Forall(ty.clone()));
                        task = MatTask::Term {
                            target_depth: target_depth.inc(),
                            local_binders: local_binders + 1,
                            env,
                            term: (**b).clone(),
                        };
                        continue 'mat;
                    }
                    CanonicalTerm::Exists(ty, b) => {
                        m.charge(Transition::QuoteConstructor)?;
                        frames.push(MatFrame::Exists(ty.clone()));
                        task = MatTask::Term {
                            target_depth: target_depth.inc(),
                            local_binders: local_binders + 1,
                            env,
                            term: (**b).clone(),
                        };
                        continue 'mat;
                    }
                }
            }
        };

        while let Some(frame) = frames.pop() {
            match frame {
                MatFrame::Lam(ty) => {
                    produced = CanonicalTerm::lam(ty, produced);
                }
                MatFrame::Not => {
                    produced = CanonicalTerm::not(produced);
                }
                MatFrame::Forall(ty) => {
                    produced = CanonicalTerm::forall(ty, produced);
                }
                MatFrame::Exists(ty) => {
                    produced = CanonicalTerm::exists(ty, produced);
                }
                MatFrame::BinAfterLeft {
                    kind,
                    target_depth,
                    local_binders,
                    env,
                    rhs,
                } => {
                    frames.push(MatFrame::BinAfterRight {
                        kind,
                        left: produced,
                    });
                    task = MatTask::Term {
                        target_depth,
                        local_binders,
                        env,
                        term: rhs,
                    };
                    continue 'mat;
                }
                MatFrame::BinAfterRight { kind, left } => {
                    produced = match kind {
                        MatBinKind::App => CanonicalTerm::app(left, produced),
                        MatBinKind::And => CanonicalTerm::and(left, produced),
                        MatBinKind::Or => CanonicalTerm::or(left, produced),
                        MatBinKind::Imp => CanonicalTerm::imp(left, produced),
                    };
                }
                MatFrame::EqAfterLeft {
                    op_ty,
                    target_depth,
                    local_binders,
                    env,
                    rhs,
                } => {
                    frames.push(MatFrame::EqAfterRight {
                        op_ty,
                        left: produced,
                    });
                    task = MatTask::Term {
                        target_depth,
                        local_binders,
                        env,
                        term: rhs,
                    };
                    continue 'mat;
                }
                MatFrame::EqAfterRight { op_ty, left } => {
                    produced = CanonicalTerm::eq_term(op_ty, left, produced);
                }
            }
        }
        return Ok(produced);
    }
}

fn materialize_suspension<G: Clone + Ord>(
    m: &mut Machine,
    gt: &CheckedGt<'_, G>,
    target_depth: Depth,
    suspension: &TypedSuspension<G>,
) -> Result<CanonicalTerm<G>, EngineFailure> {
    run_materialize_loop(
        m,
        gt,
        MatTask::Suspension {
            target_depth,
            suspension: suspension.clone(),
        },
    )
}

fn materialize_term<G: Clone + Ord>(
    m: &mut Machine,
    gt: &CheckedGt<'_, G>,
    target_depth: Depth,
    local_binders: usize,
    env: &Environment<G>,
    term: &CanonicalTerm<G>,
) -> Result<CanonicalTerm<G>, EngineFailure> {
    run_materialize_loop(
        m,
        gt,
        MatTask::Term {
            target_depth,
            local_binders,
            env: env.clone(),
            term: term.clone(),
        },
    )
}

fn residualize_value_head<G: Clone + Ord>(
    m: &mut Machine,
    gt: &CheckedGt<'_, G>,
    depth: Depth,
    value: &Value<G>,
) -> Result<CanonicalTerm<G>, EngineFailure> {
    match value {
        Value::Falsum => {
            m.charge(Transition::QuoteConstructor)?;
            Ok(CanonicalTerm::Falsum)
        }
        Value::Truth => {
            m.charge(Transition::QuoteConstructor)?;
            Ok(CanonicalTerm::Truth)
        }
        Value::Negation(c) => {
            m.charge(Transition::QuoteConstructor)?;
            Ok(CanonicalTerm::not(materialize_suspension(m, gt, depth, c)?))
        }
        Value::Conjunction(l, r) => {
            m.charge(Transition::QuoteConstructor)?;
            let lt = materialize_suspension(m, gt, depth, l)?;
            let rt = materialize_suspension(m, gt, depth, r)?;
            Ok(CanonicalTerm::and(lt, rt))
        }
        Value::Disjunction(l, r) => {
            m.charge(Transition::QuoteConstructor)?;
            let lt = materialize_suspension(m, gt, depth, l)?;
            let rt = materialize_suspension(m, gt, depth, r)?;
            Ok(CanonicalTerm::or(lt, rt))
        }
        Value::Implication(l, r) => {
            m.charge(Transition::QuoteConstructor)?;
            let lt = materialize_suspension(m, gt, depth, l)?;
            let rt = materialize_suspension(m, gt, depth, r)?;
            Ok(CanonicalTerm::imp(lt, rt))
        }
        Value::Equality(op_ty, l, r) => {
            m.charge(Transition::QuoteConstructor)?;
            let lt = materialize_suspension(m, gt, depth, l)?;
            let rt = materialize_suspension(m, gt, depth, r)?;
            Ok(CanonicalTerm::eq_term(op_ty.clone(), lt, rt))
        }
        Value::Universal(closure) => {
            m.charge(Transition::QuoteConstructor)?;
            let bt = materialize_term(m, gt, depth.inc(), 1, &closure.environment, &closure.body)?;
            Ok(CanonicalTerm::forall(closure.binder_type.clone(), bt))
        }
        Value::Existential(closure) => {
            m.charge(Transition::QuoteConstructor)?;
            let bt = materialize_term(m, gt, depth.inc(), 1, &closure.environment, &closure.body)?;
            Ok(CanonicalTerm::exists(closure.binder_type.clone(), bt))
        }
        Value::Neutral(n) => residualize_neutral(m, gt, depth, n),
        Value::Lambda {
            binder_type,
            environment,
            body,
            ..
        } => {
            m.charge(Transition::QuoteConstructor)?;
            let bt = materialize_term(m, gt, depth.inc(), 1, environment, body)?;
            Ok(CanonicalTerm::lam(binder_type.clone(), bt))
        }
    }
}

fn residualize_neutral<G: Clone + Ord>(
    m: &mut Machine,
    gt: &CheckedGt<'_, G>,
    depth: Depth,
    neutral: &Neutral<G>,
) -> Result<CanonicalTerm<G>, EngineFailure> {
    m.charge(Transition::QuoteConstructor)?;
    let mut term = match &neutral.head {
        SemanticHead::Local(lvl) => CanonicalTerm::Bound(level_to_index(depth, *lvl)?),
        SemanticHead::Global(g) => CanonicalTerm::Global(g.clone()),
        SemanticHead::Intrinsic(i) => CanonicalTerm::Intrinsic(*i),
        SemanticHead::LogicalSelect(ty) => CanonicalTerm::LogicalSelect(ty.clone()),
        SemanticHead::OpaqueInteger(n) => CanonicalTerm::OpaqueInteger(n.clone()),
    };
    for arg in &neutral.arguments {
        m.charge(Transition::QuoteConstructor)?;
        let arg_term = materialize_suspension(m, gt, depth, &arg.arg)?;
        term = CanonicalTerm::app(term, arg_term);
    }
    Ok(term)
}

pub(crate) fn run_convertible<G: Clone + Ord>(
    gt: &GlobalTyping<G>,
    expected_globals: &BTreeMap<G, CoreType>,
    limit: u64,
    context: &CoreContext,
    core_type: &CoreType,
    left: &CanonicalTerm<G>,
    right: &CanonicalTerm<G>,
) -> (Result<bool, EngineFailure>, u64) {
    let checked_gt = CheckedGt {
        gt,
        expected: expected_globals,
    };
    let mut m = Machine::new(limit);
    let res = (|| {
        let (depth, env) = build_root_environment(&mut m, context)?;
        let lv = evaluate_exact(&mut m, &checked_gt, depth, &env, core_type, left)?;
        let rv = evaluate_exact(&mut m, &checked_gt, depth, &env, core_type, right)?;
        compare_values(&mut m, &checked_gt, depth, core_type, &lv, &rv)
    })();
    (res, m.remaining)
}

pub(crate) fn run_beta_normalize<G: Clone + Ord>(
    gt: &GlobalTyping<G>,
    expected_globals: &BTreeMap<G, CoreType>,
    limit: u64,
    context: &CoreContext,
    core_type: &CoreType,
    term: &CanonicalTerm<G>,
) -> (Result<QuotedCore<G>, EngineFailure>, u64) {
    let checked_gt = CheckedGt {
        gt,
        expected: expected_globals,
    };
    let mut m = Machine::new(limit);
    let res = (|| {
        let (depth, env) = build_root_environment(&mut m, context)?;
        let val = evaluate_exact(&mut m, &checked_gt, depth, &env, core_type, term)?;
        let quoted = quote_value(&mut m, &checked_gt, depth, core_type, &val)?;
        Ok(QuotedCore {
            context: context.clone(),
            core_type: core_type.clone(),
            term: quoted,
        })
    })();
    (res, m.remaining)
}

pub(crate) fn run_residualize_head<G: Clone + Ord>(
    gt: &GlobalTyping<G>,
    expected_globals: &BTreeMap<G, CoreType>,
    limit: u64,
    context: &CoreContext,
    core_type: &CoreType,
    term: &CanonicalTerm<G>,
) -> (Result<QuotedCore<G>, EngineFailure>, u64) {
    let checked_gt = CheckedGt {
        gt,
        expected: expected_globals,
    };
    let mut m = Machine::new(limit);
    let res = (|| {
        let (depth, env) = build_root_environment(&mut m, context)?;
        let val = evaluate_exact(&mut m, &checked_gt, depth, &env, core_type, term)?;
        let quoted = residualize_value_head(&mut m, &checked_gt, depth, &val)?;
        Ok(QuotedCore {
            context: context.clone(),
            core_type: core_type.clone(),
            term: quoted,
        })
    })();
    (res, m.remaining)
}

pub(crate) fn run_prepare_implication_spine<G: Clone + Ord>(
    gt: &GlobalTyping<G>,
    expected_globals: &BTreeMap<G, CoreType>,
    limit: u64,
    context: &CoreContext,
    term: &CanonicalTerm<G>,
) -> (Result<QuotedSpine<G>, EngineFailure>, u64) {
    let checked_gt = CheckedGt {
        gt,
        expected: expected_globals,
    };
    let mut m = Machine::new(limit);
    let res = (|| {
        let (mut depth, env) = build_root_environment(&mut m, context)?;
        let mut val = evaluate_exact(&mut m, &checked_gt, depth, &env, &CoreType::Prop, term)?;
        let mut scoped = context.clone();
        let mut steps: Vec<QuotedSpineStep<G>> = Vec::new();
        loop {
            match val {
                Value::Universal(closure) => {
                    let arg = reflect(&mut m, depth, closure.binder_type.clone())?;
                    val = enter_binder(&mut m, &checked_gt, &closure, arg)?;
                    scoped = scoped.push(closure.binder_type.clone());
                    depth = depth.inc();
                    steps.push(QuotedSpineStep::Universal(closure.binder_type));
                }
                Value::Implication(premise, conclusion) => {
                    let quoted = materialize_suspension(&mut m, &checked_gt, depth, &premise)?;
                    val = force(&mut m, &checked_gt, &conclusion)?;
                    steps.push(QuotedSpineStep::Premise(QuotedCore {
                        context: scoped.clone(),
                        core_type: CoreType::Prop,
                        term: quoted,
                    }));
                }
                terminal => {
                    let quoted = residualize_value_head(&mut m, &checked_gt, depth, &terminal)?;
                    m.charge(Transition::EmitSpineStep)?;
                    for _ in 0..steps.len() {
                        m.charge(Transition::EmitSpineStep)?;
                    }
                    return Ok(QuotedSpine {
                        steps,
                        terminal: QuotedCore {
                            context: scoped,
                            core_type: CoreType::Prop,
                            term: quoted,
                        },
                    });
                }
            }
        }
    })();
    (res, m.remaining)
}
