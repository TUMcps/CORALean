module

public import CORALean.ContSet.Conversion.Float.Theorems.ConZonotopeConPolyZonoEqContains
public import CORALean.ContSet.Conversion.Float.Theorems.HPolytopeConZonotopeBoxContains

@[expose] public section

/-!
# CORA's `conPolyZono(conZonotope(P))` contains what `P` and the box share

The two conversions in turn.

## Inputs
* `P` – polytope in halfspace form
* `B` – box

## Hypotheses
* `hP` – `P` has no slack and no error box

## Conclusion
* every point of `P` in `B` is in the result
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem HPolytope.conPolyZonoBox_contains {P : HPolytope 𝕋 (Vec 𝕋 n)} (hP : P.IsErrFree)
    (B : Interval (Vec 𝕋 n)) :
    P.toSet ∩ B.toSet ⊆ (P.conZonotopeBox B).conPolyZonoEq.toSet :=
  subset_trans (HPolytope.conZonotopeBox_contains hP B)
    (ConZonotope.conPolyZonoEq_contains _)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
