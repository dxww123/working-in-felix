<h1 align="center">Working in Felix</h1>

<p align="center">
  <strong>One manuscript for your readers and your proof checker.</strong>
</p>

<p align="center">
  <a href="#a-proof-you-can-run">Example</a> ·
  <a href="#quick-start">Quick start</a> ·
  <a href="#explore-the-library">Explore the library</a> ·
  <a href="#write-in-vs-code">VS Code</a> ·
  <a href="#search-from-an-assistant">MCP</a> ·
  <a href="#publish-a-reading-copy">Publish</a>
</p>

<p align="center"><sub>Windows · macOS · Linux</sub></p>

**Working in Felix** is a workspace for writing and checking mathematics.
Our aim is to make formal verification part of writing a research paper.
In one `.tex` file, you can explain an idea in prose, state a theorem in
controlled mathematical English with TeX notation, and give a proof that
Felix checks. The same source produces a web edition where readers can
inspect definitions and follow citations.

Suppose a colleague asks, *Where did you use that hypothesis?* You can
change it in the manuscript, rerun the checker, and see which inference
needs a new argument. Try it below.

## A proof you can run

Suppose $A \subseteq B$ and $B \subseteq C$. Why is $A \cup C = C$?

```tex
\import{set.tex}

\begin{proposition}\label{union_along_inclusions}
    Suppose $A\subseteq B$ and $B\subseteq C$.
    Then $A\union C=C$.
\end{proposition}
\begin{proof}
    We have $A\subseteq C$ by \obv{subseteq_transitive}.
    Follows by \obv{union_absorb_subseteq_left}.
\end{proof}
```

The first step uses [transitivity](library/set.tex#L100) to establish
$A \subseteq C$. The second applies [absorption](library/set.tex#L581).
Each `\obv{...}` names a fact that justifies a direct inference.
For a step that needs proof search, `\auto{...}` lets you supply relevant lemmas.

The [definition of union](library/set.tex#L447) gives `A\union C` its meaning.
Its `@render` line tells the editor and website to display $A \cup C$.

## Quick start

### 1. Get the source and Rust

Choose **Code → Download ZIP** on GitHub and extract the archive, or clone
this repository with Git. Open a terminal in the folder containing `library/`
and `verifier/`. Run all the commands in this guide from that folder.

Install [Rust](https://rust-lang.org/tools/install/) 1.91 or newer with Cargo
and the [native build tools](https://doc.rust-lang.org/book/ch01-01-installation.html)
for your platform. No TeX distribution, editor extension, or AI service is required.

| Platform | Terminal | Build tools |
| --- | --- | --- |
| Windows | PowerShell | Install the Visual Studio C++ Build Tools and Windows SDK when prompted by rustup. |
| macOS | Terminal | Run `xcode-select --install` if the Command Line Tools are missing. |
| Linux | A shell such as Bash | Install GCC or Clang and the development tools for your distribution. On Debian or Ubuntu, use `sudo apt install build-essential`. |

Reopen the terminal after installation. The commands below use forward slashes
and work in PowerShell, Bash, and Zsh.

### 2. Check an existing proof

```sh
rustc --version
cargo build --locked --release --manifest-path verifier/Cargo.toml -p felix-cli
./verifier/target/release/felix library/logic/contrapositive.tex
```

Open [the proof of contraposition](library/logic/contrapositive.tex) alongside
the terminal. A clean check ends with `verified` and exit status `0`. Look for
`0 source axioms`, `0 explicit proof gaps`, and `0 external authorizations`.

### 3. Check your own file

Create `library/first-proof.tex` in UTF-8 and paste the entire
[example above](#a-proof-you-can-run), including the import. Then run

```sh
./verifier/target/release/felix library/first-proof.tex
```

**Try changing a hypothesis.** Replace `B\subseteq C` with `C\subseteq B`
and run the same command. Which line loses its justification?

<details>
<summary>Why the modified argument fails</summary>

Felix points to the line that cites `subseteq_transitive`. The goal is
$A \subseteq C$, but the revised assumptions only put both sets inside $B$.
For a counterexample, take $A = B = \lbrace 1\rbrace$ and $C = \varnothing$.

To see the goal and assumptions together, run

```sh
./verifier/target/release/felix --diagnostic-detail full library/first-proof.tex
```

</details>

Restore `B\subseteq C` and check the proof again before continuing.

### What a successful check means

Felix checks the formal declarations and proofs in the file and its imports.
Its kernel checks the evidence produced by proof search. Every proof rests
on a fixed set-theoretic foundation described in the [prelude](library/prelude.tex).
The count of source axioms refers to assumptions introduced on top of that
foundation.

Expository prose and display templates remain the author’s responsibility.
For instance, when a proof uses continuity at an endpoint, check that the
displayed statement still makes that assumption visible.

The verifier reuses work in `.cache/store/`. Keep that directory local to a
trusted checkout. Add a flag before the filename when you need a different check.

| Flag | When to use it |
| --- | --- |
| `--diagnostic-detail full` | Inspect the context and goal at the first failing inference. |
| `--fresh` | Reprove the file and its imports without reading cached proofs. |
| `--replay --store-report` | Replay saved certificates and see how many proofs required repair. |
| `--parseonly` | Check syntax and notation while drafting. This skips proof verification. |

## Explore the library

| Component | What you can do with it |
| --- | --- |
| [Mathematical library](library/) | Reuse definitions and proofs, from the [prelude](library/prelude.tex) to analysis, geometry, algebra, and category theory. |
| [Rust verifier](verifier/) | Check a manuscript and its imports, inspect a failing proof step, or search declarations from the terminal. |
| [VS Code extension](vscode-extension/) | Read symbols inline, search for lemmas, preview typeset formulas, and verify the current file. |
| [Search server](search-mcp/) | Give an MCP-compatible assistant read-only access to declarations, notation, and examples of use. |
| [Site generator](docgen/) | Turn a verifier export into a static HTML and MathML site with linked citations and pop-up definitions. |

### Follow a mathematical question

You can open these files on GitHub before installing anything.

- **Combinatorics.** [Why does a diagonal of Pascal's triangle sum to another binomial coefficient?](library/exercises/binomial-hockey-stick.tex)
- **Algebra.** [How does the Yoneda embedding give Cayley's theorem?](library/exercises/yoneda-cayley-group.tex)
- **Geometry.** [Why does the integral of an exact form vanish on a closed oriented manifold?](library/exercises/stokes-closed-exact-integral.tex)
- **Research manuscripts.** Follow a [moving-frame argument for Ricci flow](library/papers/A%20Remark%20on%20Ricci%20Flow%20of%20Left%20Invariant%20Metrics.tex) or a [lifespan estimate for elastic waves](library/papers/Finite-Time%20Breakdown%20of%20Three-Dimensional%20Elastic%20Waves%20in%20Saint%20Venant-Kirchhoff%20Materials.tex).

To check a manuscript, pass its entry file to the verifier. Quote paths that
contain spaces. [`everything.tex`](library/everything.tex) collects the general
library and exercises. [`site.tex`](library/site.tex) adds selected manuscript
material. For a first reading, start with one module.

### Find a lemma

Browse the [notation index](library/NOTATION.md), or build the local search
index and look up a lemma from the example.

```sh
./verifier/target/release/felix index build --root library
./verifier/target/release/felix search union_absorb_subseteq_left
```

The first field of a result is its **ID**. Replace `ID` below with that value.
The **label**, such as `union_absorb_subseteq_left`, is what you cite in a proof.

```sh
./verifier/target/release/felix show ID
./verifier/target/release/felix usages ID --limit 100
```

Look for `union_along_inclusions` in the output of `usages`. It takes you back
to the line in `first-proof.tex` that uses absorption. After edits, run
`./verifier/target/release/felix index refresh --root library`.

Keep imports relative to `library/`, use forward slashes, and match filename
case exactly. Place reusable lemmas in their subject area and manuscript-specific
arguments in [`library/papers/`](library/papers/).

## Write in VS Code

Install [VS Code](https://code.visualstudio.com/) 1.90 or newer and
[Node.js](https://nodejs.org/en/download) 22 or newer with npm. With the Rust
toolchain from the quick start, build an extension for the machine you are using.

```sh
npm --prefix vscode-extension ci
npm --prefix vscode-extension run package:target
```

The packaging command builds and bundles the native verifier. It supports
x64 and ARM64 on Windows, macOS, and Linux. If PowerShell blocks `npm.ps1`,
use `npm.cmd` in both commands.

1. In VS Code, open the Command Palette and run
   [**Extensions: Install from VSIX...**](https://code.visualstudio.com/docs/configure/extensions/extension-marketplace#_install-from-a-vsix).
   Choose the newly built `.vsix` in `vscode-extension/`.
2. Open the repository folder and select `library/first-proof.tex`.
3. Run **Felix: Open MathML Preview to the Side**. Compare the union in the
   source with its rendered form.
4. Use **Felix: Search Library Commands** to find a lemma and
   **Felix: Verify Current File** to check the proof.

AI completions are off by default. If you enable them, the configured provider
can receive text from the current document and relevant library excerpts.

## Search from an assistant

The optional [Model Context Protocol](https://modelcontextprotocol.io/) server
indexes the library locally. With Python 3.11 or newer and
[uv](https://docs.astral.sh/uv/getting-started/installation/), check which
library and index the server will use.

```sh
uv run --project search-mcp --locked felix-search-mcp --library library --print-paths
```

In your MCP client, add a **stdio** server with the repository root as its
working directory. Use the following command and arguments. If the client
cannot set a working directory, replace `search-mcp` and `library` with their
absolute paths in your local configuration.

```json
{
  "command": "uv",
  "args": ["run", "--project", "search-mcp", "--locked", "felix-search-mcp", "--library", "library"]
}
```

Try asking *“Which lemma lets me simplify a union when one set contains the
other? Show me its hypotheses and a proof that uses it.”* The server exposes
`search_commands`, `get_command`, and `find_usages`. The
[Felix library skill](.agents/skills/felix-library/SKILL.md) gives coding
assistants guidance on writing and checking proofs.

## Publish a reading copy

After the example verifies, export it and its imports, build the site, and
serve it locally.

```sh
./verifier/target/release/felix --emit-doc-ir doc-ir library/first-proof.tex
cargo build --locked --release --manifest-path docgen/Cargo.toml
./docgen/target/release/felix-docgen build --ir doc-ir --out site
./docgen/target/release/felix-docgen serve --dir site
```

Open [the local site](http://127.0.0.1:8080/) and follow a citation back to
its declaration. Press `Ctrl+C` to stop the server. For each new export,
choose an unused path for `doc-ir` and a fresh site directory. Review the
included source text and comments before sharing the site.

## Credits and licenses

Working in Felix builds on [Felix](https://github.com/felixprover/felix)
and is independently maintained. The contributors dedicate their work on the
library, verifier, site generator, search server, and skill to the public
domain under CC0 1.0.
The [VS Code extension](vscode-extension/LICENSE) uses the MIT license.
See [LICENSE](LICENSE) and [THIRD_PARTY_NOTICES](THIRD_PARTY_NOTICES) for
the scope of those terms and acknowledgments.
