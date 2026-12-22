module

public import CORALean.ContSet.PolyZonotope.Float.Theorems.MemToSetIffFiber
public import CORALean.ContSet.PolyZonotope.Float.Theorems.ReduceAdaptiveFiber

@[expose] public section

/-!
# `reduceAdaptive` over-approximates

The set is the union of its fibers, and the reduction keeps each (`reduceAdaptive_fiber`), whatever
generators the rule selects.

## Inputs
* `pZ` – polynomial zonotope
* `diagpercent` – admissible distance, relative to the box diagonal
* `p` – square root precision

## Hypotheses
* none

## Conclusion
* the set is contained in the result
-/

-- Authors:       Claude Sonnet 5.5, Claude Opus 5.6
-- Written:       11-November-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- Boxing the selected generators and adding equal exponent columns only grow the set. -/
theorem PolyZonotope.reduceAdaptive_outer (pZ : PolyZonotope (Vec 𝕋 n)) (diagpercent : 𝕋) (p : ℕ) :
    pZ.toSet ⊆ (pZ.reduceAdaptive diagpercent p).toSet := fun x hx => by
  obtain ⟨a, ha, hxa⟩ := (PolyZonotope.mem_toSet_iff_fiber pZ x).mp hx
  exact (PolyZonotope.mem_toSet_iff_fiber _ x).mpr
    ⟨a, ha, PolyZonotope.reduceAdaptive_fiber pZ diagpercent p ha hxa⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
