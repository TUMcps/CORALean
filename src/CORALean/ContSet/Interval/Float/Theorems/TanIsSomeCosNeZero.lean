module

public import CORALean.ContSet.Interval.Float.Operations.Tan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-!
# A bounded `tan` box is free of poles

`Interval.tan` returns a bound of a coordinate only where the range is certified shorter than `π`
with a cosine of one strict sign at both ends, so the cosine has no zero on the range: `tan` is
smooth on the box, not only bounded by the returned ends.

## Inputs
* `p` – tuning of the cosine
* `I` – interval vector
* `i` – coordinate
* `x` – value in the range

## Hypotheses
* `h` – the coordinate has a lower bound
* `h1` – `x` is at least the lower end
* `h2` – `x` is at most the upper end

## Conclusion
* the cosine of `x` is not zero
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- No zero of the cosine between two points of one strict sign of it less than `π` apart. -/
private theorem aux_cos_ne_zero {l u x : ℝ} (h1 : l ≤ x) (h2 : x ≤ u) (hw : u - l < Real.pi)
    (hs : 0 < Real.cos l * Real.cos u) : -- --- CONCL ---
    Real.cos x ≠ 0 := by -- --- PROOF ---
  intro hx
  have ha : 0 ≤ Real.sin (x - l) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hb : 0 ≤ Real.sin (u - x) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have e1 : Real.cos l = Real.sin x * Real.sin (x - l) := by
    conv_lhs => rw [show l = x - (x - l) by ring, Real.cos_sub, hx]
    ring
  have e2 : Real.cos u = -(Real.sin x * Real.sin (u - x)) := by
    conv_lhs => rw [show u = x + (u - x) by ring, Real.cos_add, hx]
    ring
  rw [e1, e2] at hs
  nlinarith [mul_nonneg ha hb,
    mul_nonneg (sq_nonneg (Real.sin x)) (mul_nonneg ha hb)]


-- =======================================  MAIN THEOREM  ======================================= --

theorem Interval.cos_ne_zero_of_isSome_tan {p : ℕ} {I : Interval (Vec 𝕋 n)} {i : Fin n} {x : ℝ}
    (h : ((I.tan p).lo i).isSome) (h1 : toReal (I.inf i) ≤ x)
    (h2 : x ≤ toReal (I.sup i)) : -- --- CONCL ---
    Real.cos x ≠ 0 := by -- --- PROOF ---
  simp only [Interval.tan, Interval.step_tanBranch] at h
  split_ifs at h with hw hp hq
  -- 1. a positive cosine at both ends, 2. a negative one, on a range shorter than `π`
  · refine aux_cos_ne_zero h1 h2 (lt_of_le_of_lt (sub_le_subUp _ _)
      (lt_trans (toReal_lt_of_ltStrict hw) piBelow_lt_pi)) (mul_pos ?_ ?_)
    · exact lt_of_lt_of_le (by simpa [toReal_zero] using toReal_lt_of_ltStrict hp.1)
        (cosDown_le p _)
    · exact lt_of_lt_of_le (by simpa [toReal_zero] using toReal_lt_of_ltStrict hp.2)
        (cosDown_le p _)
  · refine aux_cos_ne_zero h1 h2 (lt_of_le_of_lt (sub_le_subUp _ _)
      (lt_trans (toReal_lt_of_ltStrict hw) piBelow_lt_pi)) (mul_pos_of_neg_of_neg ?_ ?_)
    · exact lt_of_le_of_lt (le_cosUp p _)
        (by simpa [toReal_zero] using toReal_lt_of_ltStrict hq.1)
    · exact lt_of_le_of_lt (le_cosUp p _)
        (by simpa [toReal_zero] using toReal_lt_of_ltStrict hq.2)
  all_goals simp at h

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
