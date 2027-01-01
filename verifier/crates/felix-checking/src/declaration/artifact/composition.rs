//! A bit denotes a group of rules already checked together. Two rules can
//! skip comparison only when they share at least one completed validation.
use super::*;

#[derive(Debug)]
struct Rule {
    owner: u32,
    name: String,
    law: CompiledCompositionLaw,
}

/// Group by coverage *before* generating pairs. In a chain, one group contains
/// the inherited closure and only the new rules visit its members.
fn visit_new_pairs<'a, T: 'a, E>(
    values: impl IntoIterator<Item = (u8, &'a T)>,
    mut visit: impl FnMut(&T, &T) -> Result<(), E>,
) -> Result<(), E> {
    let mut groups = BTreeMap::<u8, Vec<&T>>::new();
    for (coverage, rule) in values {
        for (&prior, others) in &groups {
            if prior & coverage != 0 {
                continue;
            }
            for other in others {
                visit(other, rule)?;
            }
        }
        groups.entry(coverage).or_default().push(rule);
    }
    Ok(())
}

fn validate<'a>(
    rules: impl IntoIterator<Item = (u8, &'a Rule)>,
    work: &mut RestoreWork,
) -> Result<(), CheckingError> {
    visit_new_pairs(rules, |a, b| {
        work.candidates += 1;
        // A source driver has already checked local overlaps at declaration.
        if a.owner == b.owner {
            return Ok(());
        }
        work.comparisons += 1;
        if composition_laws_overlap(&a.law, &b.law) {
            return Err(artifact_error(format!(
                "overlapping composition laws `{}` and `{}` across imported modules",
                a.name, b.name
            )));
        }
        Ok(())
    })
}

pub(super) fn validate_driver(
    driver: &ModuleDriver,
    coverage: impl Fn(u32) -> u8,
    work: &mut RestoreWork,
) -> Result<(), CheckingError> {
    if driver.compositions.len() < 2 {
        return Ok(());
    }
    let mut rules = Vec::with_capacity(driver.compositions.len());
    for (owner, marker) in &driver.compositions {
        if let Some(fact) = driver.facts.get(&marker.0) {
            if let Some(law) = compile_composition_law(fact.term()) {
                work.compiled += 1;
                rules.push(Rule {
                    owner: *owner,
                    name: marker.0.clone(),
                    law,
                });
            }
        }
    }
    validate(rules.iter().map(|r| (coverage(r.owner), r)), work)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn incremental_candidates_match_uncovered_pairs_for_every_order() {
        for masks in [
            [3, 1, 2, 0],
            [0, 2, 1, 3],
            [1, 1, 1, 1],
            [0, 0, 0, 0],
            [3, 5, 6, 0],
        ] {
            let ids = [0, 1, 2, 3];
            let mut pairs = Vec::new();
            visit_new_pairs(masks.into_iter().zip(&ids), |a, b| {
                pairs.push((*a, *b));
                Ok::<_, ()>(())
            })
            .unwrap();
            pairs.sort_unstable();
            let mut reference = Vec::new();
            for i in 0..ids.len() {
                for j in i + 1..ids.len() {
                    if masks[i] & masks[j] == 0 {
                        reference.push((i, j));
                    }
                }
            }
            assert_eq!(pairs, reference);
        }
    }

    #[test]
    fn incremental_candidates_exclude_the_entire_seed() {
        let ids: Vec<_> = (0..1024).collect();
        let mut count = 0;
        visit_new_pairs(ids.iter().map(|id| (u8::from(*id != 1023), id)), |_, _| {
            count += 1;
            Ok::<_, ()>(())
        })
        .unwrap();
        assert_eq!(count, 1023);
    }
}
