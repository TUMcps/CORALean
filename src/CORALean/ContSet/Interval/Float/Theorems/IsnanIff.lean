module

public import CORALean.ContSet.Interval.Float.Operations.Basic

@[expose] public section

/-!
# `Interval.isnan` answers whether a bound is a NaN

## Inputs
* `I` – interval

## Hypotheses
* none

## Conclusion
* the answer is `true` exactly if some float that a bound stores is a NaN
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 α : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] [Floats 𝕋 α]


-- =======================================  MAIN THEOREM  ======================================= --

theorem Interval.isnan_iff (I : Interval α) :
    I.isnan (𝕋 := 𝕋) = true ↔
      ∃ f ∈ Floats.floats (𝕋 := 𝕋) I.inf ++ Floats.floats (𝕋 := 𝕋) I.sup,
        ToRat.isNaN f = true := by
  -- a NaN in the lower bounds or in the upper ones
  simp only [Interval.isnan, noNaN, List.not_all_eq_any_not, Bool.not_not, ← List.any_append,
    List.any_eq_true]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
