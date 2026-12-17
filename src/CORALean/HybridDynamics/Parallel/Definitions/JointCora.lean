module

public import CORALean.ContSet.HPolytope.Float.Operations.Lift

@[expose] public section

/-!
# `ParallelHybridAutomaton.JointCora`: a joint transition of CORA.cpp's merge

A transition of the joint state of `N` states at a float scalar, as CORA.cpp's
`ParallelHybridAutomaton::merge_transition_sets` returns it: the guard in halfspace form, the
reset matrix, the input matrix of the `G` global inputs, the offset and the index of the target
location tuple.

## Inputs
* `𝕋` – the scalar
* `N` – the joint state dimension
* `G` – the number of global inputs

## Output
* the type of a joint transition
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float


-- =====================================  MAIN DEFINITION  ====================================== --

/-- A joint transition: guard, reset matrix, input matrix of the `G` global inputs, offset and
the index of the target tuple. -/
abbrev ParallelHybridAutomaton.JointCora (𝕋 : Type) (N G : ℕ) : Type :=
  HPolytope 𝕋 (Vec 𝕋 N) × Mat 𝕋 N N × Mat 𝕋 N G × Vec 𝕋 N × ℕ

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
