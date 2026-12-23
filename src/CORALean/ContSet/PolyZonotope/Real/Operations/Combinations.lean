module

public import CORALean.ContSet.PolyZonotope.Real.Operations.LinComb
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# `PolyZonotope.combinations`: the convex combinations of a number of points

The segments between two points of the set (`PolyZonotope.linComb` of the set with itself), taken
again and again: a round holds the combinations of two of the points of the round before, so `r`
rounds hold those of `2 ^ r` points (`convexHull_subset_of_segments`). Every round multiplies the
number of generators by about four.

## Inputs
* `pZ` – polynomial zonotope
* `points` – number of points

## Output
* polynomial zonotope that holds every combination of so many points
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Real

variable {α : Type} [AddCommGroup α] [Module ℝ α]


-- =====================================  MAIN DEFINITION  ====================================== --

noncomputable def PolyZonotope.combinations (pZ : PolyZonotope α) (points : ℕ) : PolyZonotope α :=
  (fun S => S.linComb S)^[Nat.clog 2 points] pZ

end CORALean.Real


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
