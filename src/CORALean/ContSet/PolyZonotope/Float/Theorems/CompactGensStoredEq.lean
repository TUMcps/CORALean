module

public import CORALean.ContSet.PolyZonotope.Float.Operations.CompactGensStored
public import CORALean.ContSet.PolyZonotope.Float.Theorems.Basic
public import CORALean.ContSet.PolyZonotope.Float.Theorems.TabAtKeepTab

@[expose] public section

/-!
# `compactGensStored` is `compactGens`

The tables hold the very values `compactGens` recomputes, and storing a set does not change it.

## Inputs
* `pZ` – polynomial zonotope

## Hypotheses
* none

## Conclusion
* the two are the same polynomial zonotope
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem PolyZonotope.compactGensStored_eq (pZ : PolyZonotope (Vec 𝕋 n)) :
    pZ.compactGensStored = pZ.compactGens := by
  simp only [PolyZonotope.compactGensStored, PolyZonotope.materialise_eq,
    PolyZonotope.repTab_getD, PolyZonotope.tabAt_keepTab]
  rfl

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
