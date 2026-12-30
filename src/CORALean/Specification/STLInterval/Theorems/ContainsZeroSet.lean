module

public import CORALean.Specification.STLInterval.Operations.ContainsZero
public import CORALean.Specification.STLInterval.Theorems.Basic

@[expose] public section

/-!
# The zero test reads whether `0` is a time of the interval

## Inputs
* `U` – time interval

## Hypotheses
* none

## Conclusion
* the test holds exactly if `0 ∈ U`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ExactLe 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem STLInterval.containsZero_iff_mem (U : STLInterval 𝕋) : -- --- CONCL ---
    U.containsZero = true ↔ (0 : ℝ) ∈ U.set := by -- --- PROOF ---
  cases U with
  | empty => simp [STLInterval.containsZero, STLInterval.set]
  | nonempty l u lc rc _ hlt h0 =>
    simp only [STLInterval.containsZero, STLInterval.set, STLInterval.rawSet,
      Set.mem_setOf_eq, Bool.and_eq_true, decide_eq_true_eq, toReal_zero_eq, EReal.coe_zero]
    constructor
    · -- a closed lower end at `0` is reached, and the upper end is above it or closed at it
      rintro ⟨hlc, hl⟩
      rw [hl, EReal.coe_zero] at hlt
      refine ⟨Or.inr ⟨hlc, by rw [hl, EReal.coe_zero]⟩, ?_⟩
      rcases hlt with h | ⟨h, -, hrc⟩
      · exact Or.inl h
      · exact Or.inr ⟨hrc, h⟩
    · rintro ⟨h | ⟨hlc, hl⟩, -⟩
      · exact absurd h (not_lt.2 (by exact_mod_cast h0))
      · exact ⟨hlc, by exact_mod_cast hl⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
