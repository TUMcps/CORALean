module

public import CORALean.ContSet.PolyZonotope.Real.Operations.Combinations

@[expose] public section

/-!
# `PolyZonotope.convHullSelf`

The convex hull of one polynomial zonotope: by Carathéodory every point of it is a combination of
`n + 1` points of the set. CORA's `convHull_(pZ)` is `linComb(pZ, pZ)`, the combinations of two,
which is not convex in dimension three (`PolyZonotope.convHull_cora_counterexample`).

## Inputs
* `pZ` – polynomial zonotope

## Output
* polynomial zonotope enclosing the convex hull
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Real

variable {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

noncomputable def PolyZonotope.convHullSelf (pZ : PolyZonotope (Vec ℝ n)) :
    PolyZonotope (Vec ℝ n) :=
  pZ.combinations (n + 1)

end CORALean.Real


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
