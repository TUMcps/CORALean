module

public import CORALean.ContSet.Zonotope.Float.Instances
public import CORALean.ContSet.Zonotope.Float.Theorems.ToRealVecMemPoint

@[expose] public section

/-!
# The zero vector lies in the stored origin

A vector equal to `0` lies in the zonotope of the stored origin.

## Inputs
* `v` – vector

## Hypotheses
* `hv` – vector is `0`

## Conclusion
* vector in the stored origin
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic ContSet Pointwise Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.mem_point_zero {v : Vec ℝ n} (hv : v = 0) :
    v ∈ (Zonotope.point (fun _ : Fin n => (zero : 𝕋))).toSet := by
  have := Zonotope.toRealVec_mem_point (fun _ : Fin n => (zero : 𝕋))
  rwa [show toRealVec (fun _ : Fin n => (zero : 𝕋)) = v from funext fun i => by
    rw [hv]; exact toReal_zero] at this

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
