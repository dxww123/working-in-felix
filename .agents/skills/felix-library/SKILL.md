---
name: felix-library
description: Write, review, and verify Felix definitions, theorems, proofs, and notation in library/. Use for formal TeX modules, exercises, and research manuscripts in this checkout.
---

# Working in Felix

## Find the right statement

Start with the nearest theory and one place that uses it. Search `library/NOTATION.md`
by command or phrase. When the Felix search server is available, use
`search_commands` to find candidates, `get_command` to read a statement, and
`find_usages` to see how authors apply it. Check the declaring TeX file for the
current hypotheses, argument order, and scope. New declarations can precede
their index entries.

For example, in `library/set/function-power.tex`, compare `function_evaluation`
with `function_evaluation_apply`. The first defines the map. The second gives
the value at a function and states the membership assumptions needed to use it.
Prefer the application lemma when evaluating the map.

## Choose a module

- Put a reusable result in the subject that owns its objects. Add a new module
  to the appropriate chapter imports so `library/everything.tex` can reach it.
- Keep manuscript-specific choices and calculations in `library/papers/`.
  Import supporting modules from the manuscript entry file. General theory
  should remain independent of individual papers.
- Put worked exercises in `library/exercises/`. Preserve the foundation in
  `library/prelude.tex` unless the task explicitly changes it.
- Use exact filename casing and forward slashes in `\import{...}`. Prefer
  library-relative paths such as `\import{set/function-space.tex}`.

## Review the mathematics

Read the statement with its proof folded. Identify the objects, their domains,
the hypotheses, and the conclusion. Try one ordinary application. If it needs
a hidden convention, make the relevant assumption or intermediate lemma explicit.

- Distinguish a structure from its carrier. Check which membership relation
  is in scope. For a new set, prove a membership criterion and use it once.
- Distinguish evaluation of a function graph, $f(x)$, from logical application
  with `\Apply`. Before replacing an existential witness by an equality, check
  existence, uniqueness, and the domain where the proposed value is defined.
- Keep common witnesses in scope across a list of claims. In a calculation,
  justify each change of relation. Prove a denominator is nonzero before
  cancelling, and handle its zero set separately when needed.
- For an evolution equation, state the data, time interval, and solution class.
  Separate continuity at an endpoint from interior differentiability and
  one-sided derivatives. Check that a componentwise argument gives the claimed
  regularity in the stated space.

## Write the proof and check the display

Use stable labels. For a routine closure step, try `by notion` when the
structure evidence is in scope. Cite a direct fact with `\obv{label}` or use
`\auto{label1,label2}` for focused search. Split a difficult inference at the
mathematical step that explains why it holds.

Edit a display template at its `@render` directive in the declaring source.
Compare the preview with the expanded definition, including binder scope,
argument order, domains, and endpoint conditions. The editor and search tools
also use `library/lexicon.tsv` and `library/NOTATION.md`. Check the affected
entries when notation moves or changes.

## Verify the affected entry points

Run commands from the checkout root. Build the bundled checker after changes
to the verifier. Cargo can reuse an existing build that matches the sources.

~~~sh
cargo build --locked --release --manifest-path verifier/Cargo.toml -p felix-cli
~~~

On macOS and Linux, check a module with

~~~sh
./verifier/target/release/felix library/set/function-power.tex
~~~

On Windows with PowerShell, use

~~~powershell
& .\verifier\target\release\felix.exe library/set/function-power.tex
~~~

Substitute the edited module or the affected manuscript entry file. Quote paths
containing spaces. Check the first failing inference before changing later steps.
Use `--diagnostic-detail full` for truncated goals or context.

Report the verified entry points and the authorization summary. A clean check
finishes successfully with zero source axioms, explicit proof gaps, and external
authorizations. `--parseonly` checks syntax without verifying proofs.
`--replay --store-report` reports certificate reuse and any repairs.
Use `--fresh` when an independent check is needed. Keep the proof store,
diagnostics, exports, and build products local.
