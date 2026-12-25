module

public import CORALean.ContSet.PolyZonotope.Float.Operations.GeneratorError

@[expose] public section

/-!
# `PolyZonotope.generatorError` without its store

The definition stores the radius, which both bounds of the box read. The store is the identity,
so the box is `Interval.symmetric` of the radius, the form the proofs read.

## Inputs
* `G` – stored bound matrix

## Hypotheses
* none

## Conclusion
* `generatorError G` is the symmetric box of the radius of `G`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n h : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

@[simp] theorem PolyZonotope.generatorError_eq (G : Mat 𝕋 n h) :
    PolyZonotope.generatorError G = Interval.symmetric (radius G) := by
  unfold PolyZonotope.generatorError
  congr 1
  funext i
  simp [Vector.get]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
