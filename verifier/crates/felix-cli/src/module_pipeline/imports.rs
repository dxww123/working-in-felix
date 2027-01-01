//! Transitive imports in graph order. Retain the smaller payload for each
//! row so a high-index parent does not force storage of a long zero prefix.
use super::*;

pub(crate) struct Imports {
    bits: Bits,
    count: usize,
}

enum Bits {
    Dense(Vec<u64>),
    Sparse(Vec<(usize, u64)>),
}

impl Imports {
    fn words(&self) -> impl Iterator<Item = (usize, u64)> + '_ {
        let (dense, sparse): (&[u64], &[(usize, u64)]) = match &self.bits {
            Bits::Dense(words) => (words, &[]),
            Bits::Sparse(words) => (&[], words),
        };
        dense
            .iter()
            .copied()
            .enumerate()
            .chain(sparse.iter().copied())
    }
}

struct Scratch {
    words: Vec<u64>,
    touched: Vec<usize>,
}

impl Scratch {
    fn new(n: usize) -> Self {
        Self {
            words: vec![0; n.div_ceil(64)],
            touched: Vec::new(),
        }
    }

    fn add(&mut self, index: usize, word: u64) {
        if word != 0 && self.words[index] == 0 {
            self.touched.push(index);
        }
        self.words[index] |= word;
    }

    fn extend(&mut self, previous: &[Imports], direct: &[usize]) -> Imports {
        for &id in direct {
            self.add(id / 64, 1u64 << (id % 64));
            for (index, bits) in previous[id].words() {
                self.add(index, bits);
            }
        }
        let count = self
            .touched
            .iter()
            .map(|&id| self.words[id].count_ones() as usize)
            .sum();
        let len = direct.iter().max().map_or(0, |i| i / 64 + 1);
        let bits = if self.touched.len() * 2 < len {
            self.touched.sort_unstable();
            Bits::Sparse(self.touched.iter().map(|&i| (i, self.words[i])).collect())
        } else {
            Bits::Dense(self.words[..len].to_vec())
        };
        for id in self.touched.drain(..) {
            self.words[id] = 0;
        }
        Imports { bits, count }
    }
}

impl crate::module_schedule::Visibility for Imports {
    fn len(&self) -> usize {
        self.count
    }
    fn members(&self) -> impl Iterator<Item = usize> + '_ {
        self.words().flat_map(|(i, mut word)| {
            std::iter::from_fn(move || {
                if word == 0 {
                    return None;
                }
                let id = i * 64 + word.trailing_zeros() as usize;
                word &= word - 1;
                Some(id)
            })
        })
    }
}

pub(super) fn visibility(sources: &[ModuleSource]) -> Vec<Imports> {
    let mut scratch = Scratch::new(sources.len());
    let mut result = Vec::with_capacity(sources.len());
    for module in sources {
        result.push(scratch.extend(&result, &module.direct_imports));
    }
    result
}

/// Recreate the graph walk that would have been seen with this module as
/// the entry point. Owner indices depend on unrelated siblings, so replay
/// direct edges in local source order when a module needs checking.
pub(super) fn owner_postorder(root: usize, direct: &[Vec<usize>], count: usize) -> Vec<u32> {
    let mut owners = Vec::with_capacity(count);
    let mut seen = HashSet::with_capacity(count);
    let mut stack = vec![(root, direct[root].iter())];
    while let Some((id, children)) = stack.last_mut() {
        if let Some(&child) = children.next() {
            if seen.insert(child) {
                stack.push((child, direct[child].iter()));
            }
        } else {
            owners.push(*id as u32);
            stack.pop();
        }
    }
    owners
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn consumer_order_is_independent_of_sibling_discovery() {
        // 1 and 2 share a dependency, 3 directly depends on 2 then 1.
        // A request for 4 first discovers the sibling 1.
        let direct = [vec![], vec![0], vec![0], vec![2, 1, 2], vec![1, 3]];
        assert_eq!(owner_postorder(3, &direct, 4), [0, 2, 1, 3]);
        assert_eq!(owner_postorder(4, &direct, 5), [0, 1, 2, 3, 4]);
    }

    #[test]
    fn deep_consumers_use_an_iterative_local_walk() {
        let n = 50_000;
        let direct: Vec<_> = (0..n)
            .map(|i| if i == 0 { vec![] } else { vec![i - 1, 0] })
            .collect();
        let slots: Vec<_> = (0..n as u32).collect();
        assert_eq!(owner_postorder(n - 1, &direct, n), slots);
    }

    #[test]
    fn wide_shallow_graph_stores_only_the_occupied_words() {
        let n = 100_000;
        let mut scratch = Scratch::new(n);
        let mut rows = Vec::with_capacity(n);
        let mut stored = 0;
        for i in 0..n {
            let direct = [0, i.saturating_sub(1)];
            let parents: &[usize] = if i % 2 == 0 { &[] } else { &direct };
            let row = scratch.extend(&rows, parents);
            stored += row.words().count();
            // Two occupied words cost at most four dense words.
            assert!(row.words().count() <= 4);
            assert_eq!(
                row.members().collect::<Vec<_>>(),
                parents
                    .iter()
                    .copied()
                    .collect::<std::collections::BTreeSet<_>>()
                    .into_iter()
                    .collect::<Vec<_>>()
            );
            rows.push(row);
        }
        assert!(stored <= n + 128);
    }

    #[test]
    fn packed_reachability_matches_an_independent_walk_across_word_boundaries() {
        let mut scratch = Scratch::new(260);
        let mut rows = vec![];
        let mut edges = Vec::new();
        for i in 0..260 {
            let parents: Vec<usize> = if i < 2 {
                vec![]
            } else if i % 7 == 0 {
                vec![i - 2, i / 2, i - 2]
            } else {
                vec![i - 1]
            };
            rows.push(scratch.extend(&rows, &parents));
            edges.push(parents);
            let mut seen = std::collections::BTreeSet::new();
            let mut stack = edges[i].clone();
            while let Some(id) = stack.pop() {
                if seen.insert(id) {
                    stack.extend_from_slice(&edges[id]);
                }
            }
            assert_eq!(rows[i].len(), seen.len());
            assert!(rows[i].members().eq(seen));
        }
        let direct = edges.iter().map(Vec::as_slice).collect::<Vec<_>>();
        let visited = check_dag(&direct, &rows, 2, true, |i, parents| {
            assert!(parents.iter().map(|(id, _)| *id).eq(rows[i].members()));
            Ok::<_, ()>(i)
        })
        .unwrap();
        assert!(visited
            .iter()
            .all(|out| matches!(out, ModuleOutcome::Complete(_))));
        rows[1] = scratch.extend(&rows, &[0]);
        let result = check_dag(&direct, &rows, 2, true, |_, _| -> Result<(), ()> {
            panic!("sibling became visible")
        });
        assert!(matches!(
            result,
            Err(crate::module_schedule::ScheduleError::InvalidDependency {
                module: 1,
                dependency: 0
            })
        ));
    }
}
