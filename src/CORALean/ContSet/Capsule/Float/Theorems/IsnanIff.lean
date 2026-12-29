module

public import CORALean.ContSet.Capsule.Float.Operations.Isnan

@[expose] public section

/-!
# `Capsule.isnan` answers whether a stored number is a NaN

## Inputs
* `C` – capsule

## Hypotheses
* none

## Conclusion
* the answer is `false` exactly if no entry of the center and of the generator and not the radius
  is a NaN
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Capsule.isnan_eq_false_iff (C : Capsule 𝕋 n) : -- --- CONCL ---
    C.isnan = false ↔ (∀ i, ToRat.isNaN (C.c i) = false) ∧ (∀ i, ToRat.isNaN (C.g i) = false) ∧
      ToRat.isNaN C.r = false := by -- --- PROOF ---
  -- a vector holds no NaN exactly if no entry is one
  have h : ∀ v : Vec 𝕋 n, noNaN (𝕋 := 𝕋) v = true ↔ ∀ i, ToRat.isNaN (v i) = false := by
    intro v
    simp [noNaN, Floats.floats, List.all_eq_true, List.mem_ofFn]
  simp only [Capsule.isnan, Bool.or_eq_false_iff, Bool.not_eq_false', h, and_assoc]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
