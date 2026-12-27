module

public import CORALean.NN.Theorems.Basic
public import Mathlib.Data.Sign.Basic

@[expose] public section

/-!
# The sign of a bracketed number

`Bracket.sign` holds the sign: `±1` where the bracket is strictly on one side of zero, `0` where
both ends are zero, and otherwise the whole of `[-1, 1]`.

## Inputs
* `I` – the bracket
* `a` – the number

## Hypotheses
* `h` – the bracket holds the number

## Conclusion
* the bracket's sign holds the number's
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem Bracket.Holds.sign {I : Bracket 𝕋} {a : ℝ} (h : I.Holds a) : -- --- CONCL ---
    I.sign.Holds (SignType.sign a : ℝ) := by -- --- PROOF ---
  have h₀ := toReal_zero (𝕋 := 𝕋)
  unfold Bracket.sign
  split_ifs with h₁ h₂ h₃
  · -- strictly positive, then strictly negative
    have := (h₀.symm.trans_lt (toReal_lt_of_ltStrict h₁)).trans_le h.1
    simpa [sign_pos this] using Bracket.holds_one (𝕋 := 𝕋)
  · have := h.2.trans_lt ((toReal_lt_of_ltStrict h₂).trans_eq h₀)
    simp [sign_neg this, Bracket.Holds, Bracket.point, toReal_neg, toReal_one]
  · -- both ends are zero
    rw [Bool.and_eq_true] at h₃
    have h₄ := (h₀.symm.trans_le (toReal_le_of_le h₃.1)).trans h.1
    have h₅ := h.2.trans ((toReal_le_of_le h₃.2).trans_eq h₀)
    simpa [le_antisymm h₅ h₄] using Bracket.holds_zero (𝕋 := 𝕋)
  · simp only [Bracket.Holds, toReal_neg, toReal_one]
    rcases lt_trichotomy a 0 with ha | ha | ha <;> simp [ha, sign_neg, sign_pos]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
