module

public import CORALean.Global.Float.FormatNearest
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Half the width does not reach both ends from a rounded center

CORA.cpp's `Taylm::from_interval` took `0.5 (lo + hi)` for the center and `0.5 (hi - lo)` for the
radius. For `[1, 1 + 2⁻⁵²]` the center is no double, whichever way it is rounded one end is lost.
`Interval.taylm` takes the larger distance of the ends from the stored center
(`Interval.taylm_contains`).

## Inputs
* none

## Hypotheses
* none

## Conclusion
* the center less the radius is above the lower end, or the center plus the radius is below the
  upper one
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- No double lies strictly between `2` and its successor. -/
private theorem aux_not_format : -- --- CONCL ---
    ¬IsFormat 53 (-1074) (2 + 2 ^ (-52 : ℤ)) := by -- --- PROOF ---
  rintro ⟨m, e, he, hm, h⟩
  have hp : (0 : ℚ) < 2 ^ e := zpow_pos two_pos e
  rcases le_or_gt e (-52) with h1 | h1
  · -- a fine unit needs more than 53 bits
    have h2 : (2 : ℚ) ^ e ≤ 2 ^ (-52 : ℤ) := zpow_le_zpow_right₀ one_le_two h1
    have h3 : (m : ℚ) ≤ 2 ^ 53 := by exact_mod_cast (le_abs_self m).trans hm
    have h4 : (m : ℚ) * 2 ^ e ≤ 2 ^ 53 * 2 ^ (-52 : ℤ) :=
      mul_le_mul h3 h2 hp.le (by positivity)
    rw [← h] at h4
    norm_num at h4
  · -- a coarse unit has no such multiple
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, e = -51 + k := ⟨(e + 51).toNat, by omega⟩
    rw [zpow_add₀ two_ne_zero, zpow_natCast] at h
    have h2 : (2 ^ 53 + 1 : ℚ) = m * 2 ^ k * 2 := by
      norm_num at h ⊢
      linarith
    have h3 : (2 ^ 53 + 1 : ℤ) = m * 2 ^ k * 2 := by exact_mod_cast h2
    omega


-- =======================================  MAIN THEOREM  ======================================= --

theorem fromInterval_radius_counterexample : -- --- CONCL ---
    let lo : ℚ := 1
    let hi : ℚ := 1 + 2 ^ (-52 : ℤ)
    ∀ s : ℚ, IsNearest 53 (-1074) (lo + hi) s →
      lo < s / 2 - (hi - lo) / 2 ∨ s / 2 + (hi - lo) / 2 < hi := by -- --- PROOF ---
  intro lo hi s hs
  by_contra h
  rw [not_or, not_lt, not_lt] at h
  have : s = 2 + 2 ^ (-52 : ℤ) := by
    simp only [lo, hi] at h
    generalize (2 : ℚ) ^ (-52 : ℤ) = v at h ⊢
    linarith [h.1, h.2]
  exact aux_not_format (this ▸ hs.format)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
