module

public import CORALean.ContSet.Zonotope.Float.Operations.MatPlusInterval
public import CORALean.ContSet.Interval.Float.Theorems.MatPlusOuter

@[expose] public section

/-!
# A matrix zonotope plus an interval matrix is over-approximated

The interval matrix joins the error box, whose sum rounds outward.

## Inputs
* `Z` – matrix zonotope
* `I` – interval matrix

## Hypotheses
* none

## Conclusion
* every sum of a member of each lies in the result
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Pointwise

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {m n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.matPlusInterval_outer (Z : Zonotope (Mat 𝕋 m n))
    (I : Interval (Mat 𝕋 m n)) :
    Z.toSet + I.toSet ⊆ (Zonotope.matPlusInterval Z I).toSet := by
  rintro _ ⟨_, ⟨a, ha, e, he, rfl⟩, x, hx, rfl⟩
  refine ⟨a, ha, e + x, Interval.matPlus_outer _ _ he hx, ?_⟩
  show a + (e + x) = a + e + x
  abel

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
