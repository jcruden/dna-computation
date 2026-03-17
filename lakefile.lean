import Lake
open Lake DSL

package «dna-computation» where
  -- Keep strict Lean behavior for predictable theorem development.
  moreLeanArgs := #[
    "-DmaxSynthPendingDepth=3",
    "-DautoImplicit=false",
    "-DrelaxedAutoImplicit=false",
    "-Dpp.unicode.fun=true",
    "-Dweak.linter.mathlibStandardSet=true"
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git"

@[default_target]
lean_lib DnaComputation where
