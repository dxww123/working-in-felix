//! Validate the graph and import visibility before starting any worker.
use super::{BTreeSet, ScheduleError, Visibility};

pub(super) struct Plan {
    pub(super) children: Vec<Vec<usize>>,
    pub(super) indegrees: Vec<usize>,
    pub(super) critical_height: Vec<usize>,
    pub(super) order: Vec<usize>,
}

pub(super) fn prepare(
    direct_imports: &[&[usize]],
    visible_imports: &[impl Visibility],
) -> Result<Plan, ScheduleError> {
    let count = direct_imports.len();
    if visible_imports.len() != count {
        return Err(ScheduleError::CyclicImports);
    }
    let mut children = vec![Vec::new(); count];
    let mut indegrees = vec![0; count];
    for (module, dependencies) in direct_imports.iter().enumerate() {
        let unique: BTreeSet<_> = dependencies.iter().copied().collect();
        for dependency in unique {
            if dependency >= count || dependency == module {
                return Err(ScheduleError::InvalidDependency { module, dependency });
            }
            children[dependency].push(module);
            indegrees[module] += 1;
        }
    }
    let mut remaining = indegrees.clone();
    let mut queue: BTreeSet<_> = (0..count).filter(|&i| remaining[i] == 0).collect();
    let mut expected = vec![false; count];
    let mut topo_order = Vec::with_capacity(count);
    while let Some(module) = queue.pop_first() {
        verify_imports(
            module,
            direct_imports[module],
            visible_imports,
            &mut expected,
        )?;
        topo_order.push(module);
        for &child in &children[module] {
            remaining[child] -= 1;
            if remaining[child] == 0 {
                queue.insert(child);
            }
        }
    }
    if topo_order.len() != count {
        return Err(ScheduleError::CyclicImports);
    }
    // Precompute critical-path height in O(V + E) so deep library spines run before
    // shallow leaves (`R17-G7-P2-4`).
    let mut critical_height = vec![0usize; count];
    for &module in topo_order.iter().rev() {
        let mut best = 0usize;
        for &child in &children[module] {
            best = best.max(critical_height[child] + 1);
        }
        critical_height[module] = best;
    }

    Ok(Plan {
        children,
        indegrees,
        critical_height,
        order: topo_order,
    })
}

// Induct over the independently computed topological order. Every parent
// has already passed this exact check. The expected set must equal the
// direct parents and their validated ancestors. Consume it once, leaving
// the same empty scratch row for the next module even on very wide graphs.
fn verify_imports(
    module: usize,
    direct: &[usize],
    visible: &[impl Visibility],
    expected: &mut [bool],
) -> Result<(), ScheduleError> {
    let mut missing = 0;
    for &parent in direct.iter().rev() {
        if expected[parent] {
            continue;
        }
        expected[parent] = true;
        missing += 1;
        for id in visible[parent].members() {
            if !std::mem::replace(&mut expected[id], true) {
                missing += 1;
            }
        }
    }
    let required = missing;
    for dependency in visible[module].members() {
        if dependency >= expected.len() || !std::mem::take(&mut expected[dependency]) {
            return Err(ScheduleError::InvalidDependency { module, dependency });
        }
        missing -= 1;
    }
    if missing != 0 || required != visible[module].len() {
        let dependency = expected.iter().position(|&set| set).unwrap_or(module);
        return Err(ScheduleError::InvalidDependency { module, dependency });
    }
    Ok(())
}
