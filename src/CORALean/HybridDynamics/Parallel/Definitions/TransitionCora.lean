module

public import CORALean.ContSet.HPolytope.Float.Operations.Lift

@[expose] public section

/-!
# `ParallelHybridAutomaton.TransitionCora`: a transition as CORA.cpp's merge reads it

A transition of a location on `n` states at a float scalar, as CORA.cpp's
`ParallelHybridAutomaton::merge_transition_sets` reads it: a polytope guard in halfspace form, a
linear reset `x ↦ A x + B u + c` with `m` inputs (`c` absent if the reset has none), the target
location of its component and the label (`""` none).

## Inputs
* `𝕋` – the scalar
* `n` – the state dimension of the component

## Output
* the type of a transition
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ========================================  MAIN TYPE  ========================================= --

/-- A transition of a component: polytope guard, linear reset, target and label. -/
structure ParallelHybridAutomaton.TransitionCora (𝕋 : Type) (n : ℕ) where
  guard : Float.HPolytope 𝕋 (Vec 𝕋 n)
  m : ℕ
  A : Mat 𝕋 n n
  B : Mat 𝕋 n m
  c : Option (Vec 𝕋 n)
  target : ℕ
  label : String

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
