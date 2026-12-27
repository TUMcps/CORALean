module

public import CORALean.ContSet.Ellipsoid.Float.Operations.Plus
public import CORALean.ContSet.Ellipsoid.Float.Theorems.PlusWithinOuter

@[expose] public section

/-!
# `Ellipsoid.plus` encloses the Minkowski sum

The rounded squares of the scalings bracket them, so `plusWithin_outer` applies. The scalings are
non-zero by a separate hypothesis: `1/0` is `0` in Lean and would satisfy the bound vacuously.

## Inputs
* `s₁` – scaling of `E₁`
* `s₂` – scaling of `E₂`
* `E₁` – first ellipsoid
* `E₂` – second ellipsoid

## Hypotheses
* `hne₁` – `s₁ ≠ 0`
* `hne₂` – `s₂ ≠ 0`
* `hs` – the inverse squared scalings `1/s₁²`, `1/s₂²` sum to at most one

## Conclusion
* the Minkowski sum lies in the result
-/

-- Authors:       Claude Opus 5, Claude Opus 5.5
-- Written:       02-September-2026
-- Last update:   27-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Pointwise FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Ellipsoid.plus_outer (s₁ s₂ : 𝕋) (E₁ E₂ : Ellipsoid 𝕋 n)
    (hne₁ : toReal s₁ ≠ 0) (hne₂ : toReal s₂ ≠ 0)
    (hs : 1 / toReal s₁ ^ 2 + 1 / toReal s₂ ^ 2 ≤ 1) :
    E₁.toSet + E₂.toSet ⊆ (Ellipsoid.plus s₁ s₂ E₁ E₂).toSet :=
  Ellipsoid.plusWithin_outer E₁ E₂
    (by rw [sq]; exact ⟨mulDown_le_mul s₁ s₁, mul_le_mulUp s₁ s₁⟩)
    (by rw [sq]; exact ⟨mulDown_le_mul s₂ s₂, mul_le_mulUp s₂ s₂⟩) hne₁ hne₂ hs

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
