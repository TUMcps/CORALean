module

public import CORALean.ContSet.Zonotope.Float.Instances

@[expose] public section

/-!
# A point stays in the reduced zonotope

A point of `Z` lies in `Z` reduced to the order `ρ`.

## Inputs
* `Z` – zonotope
* `a` – point
* `ρ` – zonotope order

## Hypotheses
* `ha` – point in the zonotope

## Conclusion
* point in the reduced zonotope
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

theorem Zonotope.mem_reduce {Z : Zonotope (Vec 𝕋 n)} {a : Vec ℝ n} (ha : a ∈ Z.toSet) (ρ : ℕ) :
    a ∈ (Reduce.reduce Z ρ : Zonotope (Vec 𝕋 n)).toSet :=
  Reduce.reduce_outer (S := Zonotope (Vec 𝕋 n)) Z ρ ha

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
