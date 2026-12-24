# Maintaining the blueprint

This file is for people who change the blueprint: where the facts come from, how to build, how
to move to a newer SPQR commit, the content rules and the pitfalls. `README.md` says what the
blueprint shows.

## Sources

The Lean proofs are in the SPQR verification repository,
<https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify>. This project
requires it as a Lake package at a fixed commit on its `main` branch (see "The SPQR commit"
below). Lake fetches it to `.lake/packages/Spqr`. The theorems shown here are in these files
of that package:

| Chapter | Property | Lean files |
|---------|----------|------------|
| 1. The state machine | none | `SrcTranslated/Types.lean` (the extracted `States` type), `Spqr/Specs/Braid/StateMachine/EpochDispatch.lean` (`States.epochOf`) |
| 2. Departures from the spec | none | none. The text cites `src/` at `dd8e6b9` and the spec |
| 3. One key per epoch | PROP-21 | `Spqr/Specs/Braid/Scka/EpochUniqueness.lean`, `Spqr/Specs/Braid/Scka/EpochUniqueness/KeyFloor.lean`, `Spqr/Specs/Braid/StateMachine/Run.lean` |
| 4. How a party reacts to a message | PROP-30 | `Spqr/Specs/Braid/StateMachine/EpochDispatch.lean` |
| 5. How a message is written as bytes | PROP-35, STRUCT-02a | `Spqr/Specs/V1/Chunked/States/Serialize/Message/Roundtrip.lean`, `Spqr/Specs/V1/Chunked/States/Serialize/Message/NotInjective.lean`, `Spqr/Specs/Lib/Recv/ParseEq.lean` |
| 6. The code refines a model of the spec | none | `Spqr/Specs/Braid/StateMachine/Model.lean`, `Spqr/Specs/Braid/StateMachine/Relation.lean`, `Spqr/Specs/Braid/StateMachine/Refinement.lean`, `Spqr/Specs/Braid/Deviations.lean`, `Spqr/Specs/Braid/StateMachine/{SeededRun,SeededPrims,ConstRng}.lean` |
| 7. Reachable states and a step-wise converse of refinement | none | `Spqr/Specs/Braid/StateMachine/{ShapeInvariant,StepTotality,PbRoundtrip}.lean`, `Spqr/Specs/Braid/IncrementalKem/KemRoundTrip.lean` |

`SrcTranslated/` is the Aeneas translation of the Rust code in `src/` of the same repository.
The Rust code is the same at `dd8e6b9` and at the pinned commit. The PROP numbers come from the
team's property catalog, which is not published. The pages do not show the PROP numbers,
because readers cannot look them up. The table above gives the property of each chapter for
the team.

The specification is ML-KEM Braid, Rev. 1, by R. Schmidt (Signal), last updated 2025-09-26,
at <https://signal.org/docs/specifications/mlkembraid/mlkembraid.pdf>. The section numbers on
the pages (§1.1, §2.5, transitions (1) to (13)) refer to this document. The SCKA paper is
Auerbach, Dodis, Jost, Katsumata, Schmidt, IACR ePrint 2025/2267.

## Requirements

* Graphviz `dot` (tested with 2.43), to render the diagrams.
* Python 3, for `scripts/single_page.py`.

## The SPQR commit

`lakefile.lean` requires SPQR at `42bcd443c1c87721a11f4401337aa960d9e0e182` on `main`. The
theorems of chapters 3 to 7 are on `main` (PRs #574, #663, #753, #755, #781, #816, #830, #831,
#844, #846 and #847).

Links to GitHub use two kinds of commit:

* The links in the chapter text to the Rust code (`src/...#L...`) are written by hand, at
  `dd8e6b9c8295e27e28aec68ea05c03a8719e45b9`. If `src/` changes on SPQR `main`, update them
  and check the line numbers.
* The links from each Blueprint node to its Lean declaration are made by VersoBlueprint, at
  the commit that `lakefile.lean` requires.

To move to a newer SPQR commit:

1. Put the new commit in the `require Spqr` line of `lakefile.lean`. Use a commit on `main`,
   because a squash merge can remove a branch commit from GitHub.
2. If SPQR changed its Lean toolchain, change `lean-toolchain` and the VersoBlueprint branch
   (`v4.N.0`) to match.
3. Copy the revisions of ProofWidgets, plausible and Cli from SPQR's `lake-manifest.json` to
   `lakefile.lean`.
4. Run `lake update`, then set `lean-toolchain` back to SPQR's toolchain if it changed.
5. Build. `lake exe vbp check` reports nodes whose Lean declaration no longer exists.
6. Update `STATUS_NOTE` in `scripts/single_page.py` and the commit above.

## Build

```bash
diagrams/render.sh          # .dot -> .svg, after any diagram change
lake exe vbp build          # Verso site in _out/site (about 9 s after the first build)
lake exe vbp check          # checks the generated site
scripts/single_page.py      # single page in _out/spqr-state-properties.html
```

To see the site, serve it. The graph and previews load data with JavaScript.

```bash
cd _out/site/html-multi && python3 -m http.server 8766
```

The first build gets Mathlib from its cache and compiles Aeneas, the SPQR modules that the
chapters import, Verso and VersoBlueprint. Run it under a memory cap, for example
`systemd-run --user --scope -p MemoryMax=16G -p MemorySwapMax=0 lake build`.

## Layout

| Path | Content |
|------|---------|
| `SpqrBlueprint/Overview.lean` | Top-level document: chapter order, dependency graph, summary |
| `SpqrBlueprint/Chapters/StateMachine.lean` | Chapter 1: the state machine, no theorems |
| `SpqrBlueprint/Chapters/Departures.lean` | Chapter 2: the seven departures, no theorems |
| `SpqrBlueprint/Chapters/EpochUniqueness.lean` | Chapter 3: one key per epoch (PROP-21) |
| `SpqrBlueprint/Chapters/EpochDispatch.lean` | Chapter 4: how `States::recv` reacts (PROP-30) |
| `SpqrBlueprint/Chapters/WireFormat.lean` | Chapter 5: how a message is written as bytes (PROP-35, STRUCT-02a) |
| `SpqrBlueprint/Chapters/Refinement.lean` | Chapter 6: the code refines a Lean model of the §2.5 machine |
| `SpqrBlueprint/Chapters/Converse.lean` | Chapter 7: reachable states, a step-wise converse of refinement, two round trips |
| `SpqrBlueprint/Style.lean` | CSS and JavaScript of the site: Lean pills, node names, table-of-contents toggle |
| `SpqrBlueprint/LeanSource.lean` | `:::leanSources`: the SPQR source text that the Lean pills show |
| `SpqrBlueprint/Diagram.lean` | The `svgDiagram` and `defTitle` directives and the `figRef` role |
| `SpqrBlueprint/DiagramVersion.lean` | Generated by `render.sh`: the hash of the SVG files |
| `SpqrBlueprint.lean` | Library root that imports `Overview`. `vbp build` needs it |
| `BlueprintMain.lean` | Entry point that `vbp build` runs |
| `diagrams/*.dot` | Diagram sources. `render.sh` writes the `.svg` files |
| `scripts/single_page.py` | Builds the single HTML page |
| `reviews/*.md` | Notes from accuracy reviews against the spec |
| `spqr-src` | Symlink to `.lake/packages/Spqr`, for the source links (see "Pitfalls") |
| `.github/workflows/ci.yml` | Builds the site and deploys it to GitHub Pages |

## How the pieces fit

A chapter is a Verso document. Prose explains the property in plain words. A diagram is
embedded with

```
:::svgDiagram "recv-eq.svg" (label := "recv-eq") (caption := "The receive transitions ...")
:::
```

A diagram with a label gets a number in its chapter, for example "Figure 3.2". The caption is
plain text. `{figRef "recv-eq"}[]` links to the figure and shows its number. `(wide := true)` lets a
figure be wider than the text column, up to 80rem.

Each Lean result is a Blueprint node that links to the declaration:

```
:::theorem "recv_of_lt" (lean := "spqr.v1.chunked.states.recv_of_lt") (uses := "epoch_of")
If $`m.\mathit{epoch} < \mathit{epochOf}(s)`, then `States::recv` ...
:::
```

`(uses := "a, b")` and `{uses "label"}[]` add edges to the dependency graph. `{uses}` works only
inside a node. To link to a node from other text, use `{bpref "label"}[]`, which adds no edge. The chapter must
import the SPQR module that declares the theorem. Under the statement of each node, the site shows a "Lean" pill and the names of the Lean
declarations, as the secure-messaging blueprint does. Each name links to its declaration on
GitHub. The pill opens the Lean source of these declarations, as in the secure-messaging
blueprint: the statement of a theorem without its proof, and the whole of any other declaration,
without its leading docstring. `:::leanSources` at the end of each chapter reads the names of the
chapter's `lean` attributes and copies the source text from the SPQR package at build time
(`SpqrBlueprint/LeanSource.lean`). A chapter with nodes must end with this block. VersoBlueprint
renders the Lean panel after the node, folded (`verso.blueprint.foldCodeBlocks` in `lakefile.lean`).
`styleJs` in `SpqrBlueprint/Style.lean` moves it into the node, adds the pill and replaces the
rendered signatures by the source text. The same file adds the
button that hides the table of contents.

A node can have a name, shown after its number, as in the secure-messaging blueprint. Put the
name in a `defTitle` block before the node:

```
:::defTitle "refines" "Refinement relation"
:::
```

The block renders a hidden marker, and `styleJs` moves the name into the heading of the node.

The diagrams are Graphviz DOT, rendered to SVG by `diagrams/render.sh`. The script removes the
fixed size, so the SVG scales. Lean reads the SVG during the elaboration of the chapter.
Thus, before `vbp build`, run `render.sh`. Lake does not track the SVG files, so `render.sh` also
writes their hash to `SpqrBlueprint/DiagramVersion.lean`, as a definition. `Diagram.lean`
imports that module, so a changed diagram rebuilds every chapter. A hash in a comment does not
work: the `.olean` file stays the same, and Lake does not rebuild the importers. If you edit an SVG by hand, run `render.sh` anyway.

`scripts/single_page.py` does not use the Verso output. It does these steps:

1. It reads the chapter sources, in the order of `Overview.lean`.
2. It converts the small Verso subset used here to HTML: paragraphs, `*` lists, `code`,
   `` $`math` ``, display math `` $$`...` `` (with `cases`), `*bold*`, `{uses}`, `{bpref}` (with
   or without link text), `{figRef}`, `{ref}` to a chapter tag, nodes, `defTitle` and
   `svgDiagram`.
3. It inlines the SVG files and copies each Lean statement from the SPQR sources.
4. It draws the dependency graph with `dot`.

If you use more Verso syntax in a chapter, extend the script. If the snapshot date or a PR
status changes, update `STATUS_NOTE` in the script.

## Publishing

`.github/workflows/ci.yml` builds the site on every push and pull request. It runs `lake
build`, `lake exe vbp build`, `lake exe vbp check` and `scripts/single_page.py`. On a push to
`main`, it deploys `_out/site/html-multi` to GitHub Pages. CI does not run
`diagrams/render.sh`, so commit the SVG files and `SpqrBlueprint/DiagramVersion.lean` after a
diagram change.

The single page is about 264 KB and has no external files. If you click a figure, a small inline
script shows it bigger. This script is the only JavaScript on the page.

## Content rules

* Every claim on a page must match a theorem or the spec. Say what a theorem does not show.
  For example, chapter 3 is about one party and says nothing about the two parties' keys
  agreeing. Chapter 4 compares control states and key presence, not the data of the states.
  Chapter 6 compares the data too, with the code's primitives in place of those of §2.2. Its
  main theorem covers only calls that succeed. Its step theorems cover failures of `States::recv`,
  only on states with the expected shape.
* Transition numbers are those of ML-KEM Braid Rev. 1 §2.5 (`# Transition (n)` in the
  pseudocode). Only (1) and (7) are numbered send transitions. The other send calls and the
  receive calls that do not complete a decoder are self-loops without a number. Keys are
  emitted at (5) and (7). (5) and (13) move to the next epoch.
* The departure names (`kdf-auth-salt`, `future-epoch-error`, `ct1ack-accepted`, `late-ek-chunk`,
  `mac-failure-no-abort`, `protocol-info-no-mac`, `hek-byte-order`) are the verification project's names for the
  departures of the code from the spec. The Lean files of chapter 4 use the same names for
  `future-epoch-error`, `ct1ack-accepted` and `late-ek-chunk`. Chapter 2
  defines all seven. The decisions on them are provisional until Signal rules on them.
  `hek-byte-order` started on these pages, and the team has not adopted the name yet.
* The pages are self-contained. Do not send readers to `docs/spqr-properties.md` or to other
  files that are not published. Links to the spec, to the code at a fixed commit and to the
  secure-messaging blueprint are allowed. Do not use PROP numbers on the pages.
* Chapter order: the state machine first, because it defines the words the other chapters use,
  then the departures, then the SCKA-level promise (§1.1), then the detail of `recv` (§2.5),
  then the byte encoding of messages, which the spec does not define, then the refinement of
  the whole §2.5 machine, then its step-wise converse on reachable states.
* Chapter 5 is about `spqr::recv` in `src/lib.rs`, which reads bytes. Chapter 4 is about
  `States::recv`, which gets the parsed message. Keep the two names apart.
* The diagrams are drawn by hand, so nothing checks them against the theorems. If you change
  a diagram, check it against the Lean definitions (`specRecvEq`, `keyFloor`) and the spec.

## Pitfalls

* SPQR's header linter (`linter.style.headerAlt`) is on by default and parses the whole file
  again. On a Verso document that includes two or more chapters this takes many minutes, and
  `lake build` looks hung. The lakefile turns it off with `weak.linter.style.headerAlt`.
* `globs` on a `lean_lib` replaces the default, so the root module must be in it:
  ``globs := #[.andSubmodules `SpqrBlueprint]``. Without this, `vbp build` fails with
  "unknown module `SpqrBlueprint`".
* The lakefile pins ProofWidgets, plausible and Cli to SPQR's revisions (from SPQR's
  `lake-manifest.json`). Without the pins, verso-blueprint moves them to its own revisions,
  and the Mathlib cache no longer matches. Then Lake builds Mathlib from source.
* The Blueprint must use the same Lean toolchain as SPQR, because it imports SPQR modules.
  Now both use `v4.36.0`, and VersoBlueprint is on its `v4.36.0` branch.
* `lake update` writes VersoBlueprint's toolchain to `lean-toolchain`. After `lake update`,
  set `lean-toolchain` back to SPQR's toolchain.
* During `lake build`, Lean has no source search path, so VersoBlueprint finds the source file
  of a declaration only in the project root or in a folder directly below it. The symlink
  `spqr-src` points at `.lake/packages/Spqr` for this reason. Without it, the nodes have no
  GitHub links. After you change the symlink, delete `.lake/build/lib/lean/SpqrBlueprint*`,
  because Lake does not see the change and keeps the old chapters.
* A `-- text` line is not a comment in Verso document syntax.

## Ideas not done yet

* Generate `recv-eq.dot` from `specRecvEq` in Lean, so the diagram cannot drift from the
  theorem. The other diagrams are illustrations and stay hand-drawn.
* Add chapters for the next state properties as they are proved.
