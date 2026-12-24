module

public import CORALean.ContSet.PolyZonotope.Float.Instances
public import CORALean.ContSet.PolyZonotope.Float.Operations.RmUnused
public import CORALean.ContSet.PolyZonotope.Real.Theorems.SubsetRmIdOfZero

@[expose] public section

/-!
# The removal of unread factors keeps every point

For every list `S`, since only the factors with a zero exponent row go.

## Inputs
* `pZ` – polynomial zonotope
* `S` – factors that may go

## Hypotheses
* none

## Conclusion
* the set lies in the one without the factors
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem PolyZonotope.rmUnused_outer (pZ : PolyZonotope (Vec 𝕋 n)) (S : Finset (Fin pZ.p)) :
    pZ.toSet ⊆ (pZ.rmUnused S).toSet :=
  InflatedContSet.mono_subset
    (Real.PolyZonotope.subset_rmId_of_zero (InflatedContSet.nominal pZ) _ fun _ hk =>
      (Finset.mem_filter.1 hk).2) (subset_refl _)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
