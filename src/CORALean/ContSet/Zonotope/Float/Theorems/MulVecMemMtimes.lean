module

public import CORALean.ContSet.Zonotope.Float.Instances

@[expose] public section

/-!
# An image lies in the product with the interval matrix

`A a` lies in `I Z` for a matrix `A` of the interval `I` and a point `a` of `Z`.

## Inputs
* `I` – interval matrix
* `A` – matrix
* `Z` – zonotope
* `a` – point

## Hypotheses
* `hA` – matrix in the interval
* `ha` – point in the zonotope

## Conclusion
* image in the product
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

theorem Zonotope.mulVec_mem_mtimes {I : Interval (Mat 𝕋 n n)} {A : Mat ℝ n n} (hA : A ∈ I.toSet)
    {Z : Zonotope (Vec 𝕋 n)} {a : Vec ℝ n} (ha : a ∈ Z.toSet) :
    A *ᵥ a ∈ (Mtimes.mtimes (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) I Z : Zonotope (Vec 𝕋 n)).toSet :=
  Mtimes.mtimes_outer (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) I Z (Set.mem_biUnion hA ⟨a, ha, rfl⟩)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
