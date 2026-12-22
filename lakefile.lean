import Lake
open Lake DSL

-- Pin the packages that SPQR (through Mathlib) and verso-blueprint both use to the revisions
-- in SPQR's `lake-manifest.json`. Then the Mathlib cache matches, and verso-blueprint does not
-- move them to its own revisions.
require proofwidgets from git
  "https://github.com/leanprover-community/ProofWidgets4"@"2f0f3520daeac2d9310ff25b7a877a0e5cdaa203"
require plausible from git
  "https://github.com/leanprover-community/plausible"@"054b228ce0ac61d767c6e71ba73a24728f191b72"
require Cli from git
  "https://github.com/leanprover/lean4-cli"@"50810f72af7618bee62fe9800dc26e806c188703"
-- The Lean proofs. Each Blueprint node links to its declaration at this commit of SPQR `main`.
require Spqr from git
  "https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify"@"42bcd443c1c87721a11f4401337aa960d9e0e182"
require VersoBlueprint from git "https://github.com/leanprover/verso-blueprint"@"v4.36.0"

package SpqrBlueprint where
  precompileModules := false
  leanOptions := #[
    ⟨`experimental.module, true⟩,
    -- SPQR's header linter is on by default and re-parses the whole file, which takes
    -- minutes on a Verso document that includes several chapters.
    ⟨`weak.linter.style.headerAlt, false⟩,
    -- VersoBlueprint v4.37 requires a project name.
    ⟨`weak.verso.blueprint.project, "SpqrBlueprint"⟩,
    -- Show the Lean code panel under each node folded. Its header links to the declaration
    -- on GitHub.
    ⟨`weak.verso.blueprint.foldCodeBlocks, true⟩]

@[default_target]
lean_lib SpqrBlueprint where
  roots := #[`SpqrBlueprint]
  globs := #[.andSubmodules `SpqrBlueprint]

