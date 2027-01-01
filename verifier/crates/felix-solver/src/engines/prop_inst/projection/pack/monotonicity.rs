//! Transport a binary relation through the same constructor on both
//! operands. The target can name either operand by a projected equation.
//! A shared higher-order parameter is matched once for the whole rule.
use super::*;

pub(super) fn derive<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let (head, args) = goal.application_spine();
    if args.len() != 2 {
        return None;
    }
    let ctx = local.ctx;
    for (i, premise) in rec.premises().iter().enumerate().take(MAX_RULES) {
        let (types, body) = strip_foralls(premise.fact.term());
        let n = types.len();
        if n == 0 || n > MAX_DEPTH {
            continue;
        }
        let Imp(input, output) = body else {
            continue;
        };
        if !is_lift(head, input, output) {
            continue;
        }
        if !budget.consume_work(1) {
            return None;
        }
        let mut slots = vec![None; n];
        if !local.matches(output, goal, &mut slots, MAX_DEPTH) {
            continue;
        }
        let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        let expected = instantiate_many(output, &args);
        if !local.compatible(&expected, goal, MAX_DEPTH) {
            continue;
        }
        let mut trial = rec.clone();
        let law = trial.use_premise_in(ctx, i).ok()?;
        let Some(value) =
            backchain::apply_with(ctx, law, n + 1, args.into_iter(), &mut trial, |g, r| {
                local.known(g, r)
            })
        else {
            local.discard_cache();
            continue;
        };
        let eq = local.congruence(&expected, goal, &mut trial)?;
        let result = trial.prove_eq_mp(eq, value).ok()?;
        *rec = trial;
        return Some(result);
    }
    None
}

fn is_lift<G: std::cmp::Eq>(head: &Term<G>, input: &Term<G>, output: &Term<G>) -> bool {
    let (p, indices) = input.application_spine();
    let (q, images) = output.application_spine();
    if p != head || q != head {
        return false;
    }
    let ([x, y], [u, v]) = (indices.as_slice(), images.as_slice()) else {
        return false;
    };
    let (f, a) = u.application_spine();
    let (g, b) = v.application_spine();
    f == g && a.len() == b.len() && a.iter().zip(&b).any(|(l, r)| l == x && r == y)
}
