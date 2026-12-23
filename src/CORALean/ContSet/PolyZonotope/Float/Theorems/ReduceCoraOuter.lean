module

public import CORALean.ContSet.PolyZonotope.Float.Operations.ReduceCora
public import CORALean.ContSet.PolyZonotope.Float.Theorems.CompactFactorsNominal
public import CORALean.ContSet.PolyZonotope.Float.Theorems.ReduceSplitOuter

@[expose] public section

/-!
# `PolyZonotope.reduceCora` encloses

`reduceCora` chooses the generators to remove and hands them to `reduceSplit`, which encloses for
every choice; at or below the count it only drops the unused factors, which encloses.

## Inputs
* `pZ` – polynomial zonotope
* `o` – order kept
* `order` – order of equal exponent columns

## Hypotheses
* none

## Conclusion
* the set lies in its reduction
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- `reduceCora` encloses. -/
theorem PolyZonotope.reduceCora_outer (pZ : PolyZonotope (Vec 𝕋 n)) (o : ℕ)
    (order : ℕ → Array (Array ℕ) → Array ℕ) :
    pZ.toSet ⊆ (pZ.reduceCora o order).1.toSet := by
  unfold PolyZonotope.reduceCora
  split_ifs
  · exact PolyZonotope.reduceSplit_outer _ _ _ _ _ _
  · exact PolyZonotope.compactFactors_outer pZ

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
