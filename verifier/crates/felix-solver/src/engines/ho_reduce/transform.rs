//! Stack-safe bottom-up transformations. A traversal owns a cache only while
//! its input lives. Beta contraction can introduce fresh roots; keep every
//! such root alive until the traversal completes, too.
use super::*;
use std::collections::HashMap;

type Node<G> = Arc<CanonicalTerm<G>>;
type Key<G> = (*const CanonicalTerm<G>, usize);

pub(super) enum Edit<G> {
    Done(Node<G>),
    Revisit(Node<G>),
}

enum Task<G> {
    Enter(Node<G>, usize),
    Finish(Node<G>, usize, usize),
    Alias(Key<G>, Key<G>),
}

fn key<G>(t: &Node<G>, depth: usize) -> Key<G> {
    (Arc::as_ptr(t), depth)
}

fn operands<G>(t: &CanonicalTerm<G>) -> impl DoubleEndedIterator<Item = &Node<G>> {
    use CanonicalTerm::*;
    match t {
        App(a, b) | And(a, b) | Or(a, b) | Imp(a, b) | Eq(_, a, b) => [Some(a), Some(b)],
        Forall(_, b) | Exists(_, b) | Lam(_, b) | Not(b) => [Some(b), None],
        Bound(_) | Global(_) | Intrinsic(_) | LogicalSelect(_) | OpaqueInteger(_) | Truth
        | Falsum => [None, None],
    }
    .into_iter()
    .flatten()
}

fn rebuild<G>(t: Node<G>, depth: usize, done: &HashMap<Key<G>, Node<G>>) -> Node<G> {
    use CanonicalTerm::*;
    let child = |arg: &Node<G>| &done[&key(arg, depth)];
    if operands(&t).all(|p| Arc::ptr_eq(p, child(p))) {
        return t;
    }
    let get = |arg: &Node<G>| child(arg).clone();
    Arc::new(match t.as_ref() {
        App(a, b) => App(get(a), get(b)),
        And(a, b) => And(get(a), get(b)),
        Or(a, b) => Or(get(a), get(b)),
        Imp(a, b) => Imp(get(a), get(b)),
        Eq(ty, a, b) => Eq(ty.clone(), get(a), get(b)),
        Lam(ty, b) => Lam(ty.clone(), get(b)),
        Forall(ty, b) => Forall(ty.clone(), get(b)),
        Exists(ty, b) => Exists(ty.clone(), get(b)),
        Not(b) => Not(get(b)),
        _ => return t,
    })
}

pub(super) fn rewrite<G: Clone>(
    term: &CanonicalTerm<G>,
    limit: usize,
    budget: &mut BudgetTracker,
    mut edit: impl FnMut(Node<G>, &mut BudgetTracker, &mut usize) -> Option<Edit<G>>,
) -> Option<CanonicalTerm<G>> {
    let mut credit = 0;
    let first = Arc::new(term.clone());
    let start = 0;
    let root = key(&first, start);
    let mut todo = vec![Task::Enter(first.clone(), start)];
    let mut keep_alive = vec![first];
    let mut done = HashMap::new();
    while let Some(frame) = todo.pop() {
        match frame {
            Task::Enter(t, d) => {
                if d > limit {
                    return None;
                }
                if done.contains_key(&key(&t, d)) {
                    continue;
                }
                budget.prepay(1, &mut credit).then_some(())?;
                let child_depth = d.checked_add(1)?;
                todo.push(Task::Finish(t.clone(), d, child_depth));
                todo.extend(
                    operands(&t)
                        .rev()
                        .map(|arg| Task::Enter(arg.clone(), child_depth)),
                );
            }
            Task::Finish(t, d, child_depth) => {
                let id = key(&t, d);
                match edit(rebuild(t, child_depth, &done), budget, &mut credit)? {
                    Edit::Done(value) => {
                        done.insert(id, value);
                    }
                    Edit::Revisit(next) => {
                        let depth = d.checked_add(1)?;
                        keep_alive.push(next.clone());
                        todo.push(Task::Alias(id, key(&next, depth)));
                        todo.push(Task::Enter(next, depth));
                    }
                }
            }
            Task::Alias(id, next) => {
                done.insert(id, done[&next].clone());
            }
        }
    }
    done.remove(&root).map(Arc::unwrap_or_clone)
}
