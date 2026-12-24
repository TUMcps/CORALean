module

public import CORALean.ContSet.Zonotope.Float.Instances
public import CORALean.ContSet.Zonotope.Float.Operations.IsCentered

@[expose] public section

/-!
# A centered zonotope holds `0`

Where `Zonotope.isCentered` succeeds the zero coefficients give `0`.

## Inputs
* `Z` – zonotope

## Hypotheses
* `h` – test succeeds

## Conclusion
* `0` in the zonotope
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

theorem Zonotope.zero_mem_of_isCentered {Z : Zonotope (Vec 𝕋 n)}
    (h : Z.isCentered = true) : -- --- CONCL ---
    (0 : Vec ℝ n) ∈ Z.toSet := by -- --- PROOF ---
  replace h := fun i => List.all_eq_true.1 h i (List.mem_finRange i)
  simp only [Bool.and_eq_true] at h
  have hz : ∀ i, toReal (Z.c i) = 0 := fun i => le_antisymm
    (by simpa [toReal_zero] using toReal_le_of_le (h i).1.1.1)
    (by simpa [toReal_zero] using toReal_le_of_le (h i).1.1.2)
  refine ⟨0, ⟨fun _ => 0, fun _ => by simp, ?_⟩, 0, fun i => ⟨?_, ?_⟩, add_zero 0⟩
  · have h0 : (InflatedContSet.nominal Z : Real.Zonotope (Vec ℝ n)).c = 0 := funext hz
    simp only [h0, zero_smul, Finset.sum_const_zero, add_zero]
  · exact (toReal_le_of_le (h i).1.2).trans_eq toReal_zero
  · exact toReal_zero.symm.trans_le (toReal_le_of_le (h i).2)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
