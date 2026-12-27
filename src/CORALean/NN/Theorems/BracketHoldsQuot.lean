module

public import CORALean.NN.Theorems.Basic

@[expose] public section

/-!
# The quotient of two bracketed numbers

`Bracket.quot` holds `a / b` where the divisor's bracket lies above zero: `x / b` is monotone in `b`
for either sign of `x`, so at the bracket's ends it is on both sides.

## Inputs
* `I` – the bracket of the dividend
* `J` – the bracket of the divisor
* `a` – the dividend
* `b` – the divisor

## Hypotheses
* `h` – the dividend is held
* `h'` – the divisor is held
* `hJ` – its bracket lies above zero

## Conclusion
* the quotient is held
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A quotient of a number not above zero rises with the divisor. -/
private theorem Bracket.aux_div_le {x b c : ℝ} (hx : x ≤ 0) (hc : 0 < c) (h : c ≤ b) :
    x / c ≤ x / b := by
  have := div_le_div_of_nonneg_left (neg_nonneg.mpr hx) hc h
  rwa [neg_div, neg_div, neg_le_neg_iff] at this


-- =======================================  MAIN THEOREM  ======================================= --

theorem Bracket.Holds.quot {I J : Bracket 𝕋} {a b : ℝ} (h : I.Holds a) (h' : J.Holds b)
    (hJ : 0 < toReal J.lo) : -- --- CONCL ---
    (I.quot J).Holds (a / b) := by -- --- PROOF ---
  have hb : 0 < b := hJ.trans_le h'.1
  have hh : 0 < toReal J.hi := hb.trans_le h'.2
  simp only [Bracket.Holds, Bracket.quot, toReal_minimum, toReal_maximum]
  constructor
  · -- the lower end by its sign
    refine le_trans ?_ (div_le_div_of_nonneg_right h.1 hb.le)
    rcases le_total 0 (toReal I.lo) with h₀ | h₀
    · exact (min_le_right _ _).trans ((divDown_le_div _ _ hh).trans
        (div_le_div_of_nonneg_left h₀ hb h'.2))
    · exact (min_le_left _ _).trans ((divDown_le_div _ _ hJ).trans
        (Bracket.aux_div_le h₀ hJ h'.1))
  · -- the upper one likewise
    refine le_trans (div_le_div_of_nonneg_right h.2 hb.le) ?_
    rcases le_total 0 (toReal I.hi) with h₀ | h₀
    · exact ((div_le_div_of_nonneg_left h₀ hJ h'.1).trans (div_le_divUp _ _ hJ)).trans
        (le_max_left _ _)
    · exact ((Bracket.aux_div_le h₀ hb h'.2).trans (div_le_divUp _ _ hh)).trans
        (le_max_right _ _)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
