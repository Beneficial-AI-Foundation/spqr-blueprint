# CLAUDE.md

Read `maintaining.md` first. It has the build commands, the layout, the content rules and the
pitfalls.

## Rules for agents

* After any change to a chapter or a diagram, run `diagrams/render.sh`, `lake exe vbp build`,
  `lake exe vbp check` and `scripts/single_page.py`. Look at the result (for example with a
  headless Chrome screenshot) before you report that it works.
* Check every factual sentence against the Lean source in `.lake/packages/Spqr` (the pinned
  SPQR commit) or against the spec (ML-KEM Braid Rev. 1). Do not describe a theorem as
  stronger than it is.
* Do not change SPQR from this repository. Move to a newer SPQR commit only as "The SPQR
  commit" in `maintaining.md` describes.
* The site is public: every push to `main` deploys it. Open pull requests as drafts and merge
  only after the user agrees.
* If `lake build` stops printing and uses no CPU for minutes, or `lean` runs at 100% CPU for
  minutes, see "Pitfalls" in `maintaining.md` before you change the lakefile.
