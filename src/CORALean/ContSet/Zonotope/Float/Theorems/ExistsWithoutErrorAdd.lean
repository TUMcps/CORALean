module

public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopeIntervalContains
public import CORALean.ContSet.Zonotope.Float.Instances
public import CORALean.ContSet.Zonotope.Float.Operations.WithoutError

@[expose] public section

/-!
# A point splits into the box and the error box

A point of `Z` is a point of the box of its center and generators plus a point of its error box.

## Inputs
* `Z` – zonotope
* `a` – point

## Hypotheses
* `ha` – point in the zonotope

## Conclusion
* the two summands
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

theorem Zonotope.exists_withoutError_add {Z : Zonotope (Vec 𝕋 n)} {a : Vec ℝ n} (ha : a ∈ Z.toSet) :
    ∃ y ∈ (Zonotope.withoutError Z).interval.toSet, ∃ z ∈ Z.I_error.toSet, a = y + z := by
  obtain ⟨y, hy, z, hz, h⟩ := ha
  refine ⟨y, Zonotope.interval_contains _ ⟨y, hy, 0, fun i => ?_, add_zero y⟩, z, hz, h.symm⟩
  show toReal (zero : 𝕋) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ toReal (zero : 𝕋)
  rw [toReal_zero]; exact ⟨le_rfl, le_rfl⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
