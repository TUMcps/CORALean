module

public import CORALean.ContSet.Conversion.Float.Operations.Interval_to_ZonotopeWithError
public import CORALean.ContSet.Conversion.Float.Theorems.IntervalZonotopeContains
public import CORALean.ContSet.Zonotope.Float.Theorems.AddMemPlus
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic
public import CORALean.ContSet.Zonotope.Float.Theorems.MemOfError

@[expose] public section

/-!
# A sum of points lies in the box with its error box

A point of `B` plus a point of `E` lies in `Interval.zonotopeWithError B E`.

## Inputs
* `B` – box
* `E` – error box
* `y` – point of the box
* `z` – point of the error box

## Hypotheses
* `hy` – first point in the box
* `hz` – second point in the error box

## Conclusion
* sum in the zonotope
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Interval.add_mem_zonotopeWithError {B E : Interval (Vec 𝕋 n)} {y z : Vec ℝ n}
    (hy : y ∈ B.toSet)
    (hz : z ∈ E.toSet) : y + z ∈ (Interval.zonotopeWithError B E).toSet := by
  unfold Interval.zonotopeWithError
  rw [Interval.materialise_eq]
  exact Zonotope.add_mem_plus (Interval.zonotope_contains B hy) (Zonotope.mem_ofError hz)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
