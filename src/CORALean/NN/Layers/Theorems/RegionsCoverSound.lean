module

public import CORALean.NN.Layers.Operations.RegionsCover
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section

/-!
# Accepted regions cover the range

Every point of `[a, b]` lies in one of the accepted regions.

## Inputs
* `a` – lower end
* `b` – upper end
* `R` – the regions
* `t` – a point

## Hypotheses
* `h` – the regions are accepted
* `ha` – `t` is above `a`
* `hb` – `t` is below `b`

## Conclusion
* some region holds `t`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

/-- Every point of the range lies in one of the accepted regions. -/
theorem regionsCover_sound (a b : 𝕋) (R : List (𝕋 × 𝕋)) (h : regionsCover a b R = true)
    (t : ℝ) (ha : toReal a ≤ t) (hb : t ≤ toReal b) : -- --- CONCL ---
    ∃ r ∈ R, toReal r.1 ≤ t ∧ t ≤ toReal r.2 := by -- --- PROOF ---
  induction R generalizing a with
  | nil => simp [regionsCover] at h
  | cons r rest ih =>
    simp only [regionsCover, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    have hr : toReal r.1 ≤ toReal a := by
      rw [← ToRat.toReal_toRat r.1, ← ToRat.toReal_toRat a]
      exact Rat.cast_le.2 h.1
    by_cases ht : t ≤ toReal r.2
    · exact ⟨r, by simp, hr.trans ha, ht⟩
    rcases h.2 with h2 | h2
    · have : toReal b ≤ toReal r.2 := by
        rw [← ToRat.toReal_toRat b, ← ToRat.toReal_toRat r.2]
        exact Rat.cast_le.2 h2
      exact absurd (hb.trans this) ht
    · obtain ⟨q, hq, hqt⟩ := ih r.2 h2 (le_of_lt (not_le.1 ht))
      exact ⟨q, by simp [hq], hqt⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
