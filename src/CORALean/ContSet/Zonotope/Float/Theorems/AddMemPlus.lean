module

public import CORALean.ContSet.Zonotope.Float.Instances

@[expose] public section

/-!
# A sum of points lies in the sum of the zonotopes

A point of `Z₁` plus a point of `Z₂` lies in `Z₁ ⊞ Z₂`.

## Inputs
* `Z₁` – first zonotope
* `Z₂` – second zonotope
* `a` – first point
* `b` – second point

## Hypotheses
* `ha` – first point in the first zonotope
* `hb` – second point in the second zonotope

## Conclusion
* sum of the points in the sum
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

theorem Zonotope.add_mem_plus {Z₁ Z₂ : Zonotope (Vec 𝕋 n)} {a b : Vec ℝ n} (ha : a ∈ Z₁.toSet)
    (hb : b ∈ Z₂.toSet) : a + b ∈ (Plus.plus Z₁ Z₂ : Zonotope (Vec 𝕋 n)).toSet :=
  Plus.plus_outer (S := Zonotope (Vec 𝕋 n)) Z₁ Z₂ (Set.add_mem_add ha hb)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
