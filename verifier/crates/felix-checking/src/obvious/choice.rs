//! Choice ownership forest within one focused scheduler (`Felix.Checking.Obvious.Choice`).
//!
//! Shared producers are roots; retiring a choice iteratively removes every owned descendant
//! using an explicit heap frontier so deep choice chains never overflow small thread stacks.

use std::collections::{BTreeMap, BTreeSet};

/// Owner of a choice node inside a focused search scheduler.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum Owner {
    RootContinuation,
    OwnedChoice(u64),
}

/// One node in the ownership forest. Private fields prevent detaching a child or forging
/// its inherited producer.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Choice<P, V> {
    parent: Owner,
    producer: Option<P>,
    children: BTreeSet<u64>,
    payload: V,
}

impl<P, V> Choice<P, V> {
    #[inline]
    pub fn parent(&self) -> Owner {
        self.parent
    }

    #[inline]
    pub fn producer(&self) -> Option<&P> {
        self.producer.as_ref()
    }

    #[inline]
    pub fn payload(&self) -> &V {
        &self.payload
    }

    #[inline]
    pub fn payload_mut(&mut self) -> &mut V {
        &mut self.payload
    }
}

/// Explicit ownership forest of active search choices.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Forest<P, V> {
    choices: BTreeMap<u64, Choice<P, V>>,
}

impl<P: Clone, V> Forest<P, V> {
    pub fn new() -> Self {
        Self {
            choices: BTreeMap::new(),
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.choices.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.choices.is_empty()
    }

    #[inline]
    pub fn get(&self, id: u64) -> Option<&Choice<P, V>> {
        self.choices.get(&id)
    }

    #[inline]
    pub fn owner_producer(&self, owner: Owner) -> Option<Option<P>> {
        match owner {
            Owner::RootContinuation => Some(None),
            Owner::OwnedChoice(id) => self.choices.get(&id).map(|c| c.producer.clone()),
        }
    }

    #[inline]
    pub fn live(&self, owner: Owner) -> bool {
        match owner {
            Owner::RootContinuation => true,
            Owner::OwnedChoice(id) => self.choices.contains_key(&id),
        }
    }

    /// Insert a child choice inheriting `owner`'s enclosing producer. Returns `false` if
    /// `id` already exists or `owner` is no longer live.
    pub fn insert(&mut self, id: u64, owner: Owner, payload: V) -> bool {
        let Some(enclosing) = self.owner_producer(owner) else {
            return false;
        };
        self.insert_owned(id, owner, enclosing, payload)
    }

    /// Insert a shared producer choice rooted at `RootContinuation`.
    pub fn insert_producer(&mut self, id: u64, producer: P, payload: V) -> bool {
        self.insert_owned(id, Owner::RootContinuation, Some(producer), payload)
    }

    fn insert_owned(&mut self, id: u64, owner: Owner, producer: Option<P>, payload: V) -> bool {
        if self.choices.contains_key(&id) {
            return false;
        }
        if let Owner::OwnedChoice(ancestor) = owner {
            let Some(parent_choice) = self.choices.get_mut(&ancestor) else {
                return false;
            };
            parent_choice.children.insert(id);
        }
        self.choices.insert(
            id,
            Choice {
                parent: owner,
                producer,
                children: BTreeSet::new(),
                payload,
            },
        );
        true
    }

    /// Update the payload of choice `id` in place if live.
    pub fn adjust(&mut self, id: u64, f: impl FnOnce(&mut V)) {
        if let Some(choice) = self.choices.get_mut(&id) {
            f(&mut choice.payload);
        }
    }

    /// Iteratively retire `id` and all owned descendants (`Obvious/Choice.hs:97-111`).
    pub fn retire(&mut self, id: u64) -> usize {
        let Some(first) = self.choices.remove(&id) else {
            return 0;
        };
        if let Owner::OwnedChoice(ancestor) = first.parent {
            if let Some(parent_choice) = self.choices.get_mut(&ancestor) {
                parent_choice.children.remove(&id);
            }
        }
        let mut removed = 1usize;
        let mut frontier: Vec<u64> = first.children.into_iter().collect();
        while let Some(next) = frontier.pop() {
            if let Some(cur) = self.choices.remove(&next) {
                removed += 1;
                frontier.extend(cur.children);
            }
        }
        removed
    }
}
