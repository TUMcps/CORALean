module

public import CORALean.ContSet.Interval.Float.Operations.CosExtrema
public import CORALean.Global.Float.Instances.Real.Instances
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
# `Interval.cosExtrema` holds every cosine, at the reals

At the reals, with the cosine, the ceiling and `π` themselves, the formula of CORA.cpp is
right: after the shift `lb` lies in `(-2π, 0]`, so the cosine reaches `1` inside the box exactly
if the upper end is nonnegative, and without it its maximum is at an end. The rounding of a float
run is not covered.

## Inputs
* `I` – box
* `x` – point

## Hypotheses
* `hx` – `x` lies in `I`

## Conclusion
* the cosines of `x` lie in the box
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open _root_.Real

variable {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- Below the next period's start the cosine on `[a, b]`, `a` in `(-2π, 0]`, peaks at an end. -/
private theorem Interval.aux_cos_le_ends {a b y : ℝ} (ha : -(2 * π) < a) (hb : b < 0)
    (hay : a ≤ y) (hyb : y ≤ b) : -- --- CONCL ---
    cos y ≤ max (cos a) (cos b) := by -- --- PROOF ---
  -- the cosine falls to `-π` and rises after it
  rcases le_total y (-π) with h | h
  · refine le_trans ?_ (le_max_left _ _)
    rw [← cos_add_two_pi y, ← cos_add_two_pi a]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  · refine le_trans ?_ (le_max_right _ _)
    rw [← cos_neg y, ← cos_neg b]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)

/-- The maximum of the cosine on `[lb, ub]` bounds it there. -/
private theorem Interval.aux_cos_le_max {lb ub x : ℝ} (hl : lb ≤ x) (hu : x ≤ ub) : -- --- CONCL ---
    cos x ≤ Interval.step_cosMax (𝕋 := ℝ) cos (fun y => (⌈y⌉ : ℝ)) π lb ub := by -- --- PROOF ---
  set k : ℤ := ⌈lb / ((1 + 1) * π)⌉ with hk
  have h2 : (0 : ℝ) < (1 + 1) * π := by positivity
  change cos x ≤ max (if !decide (ub + -((k : ℝ) * ((1 + 1) * π)) ≤ 0) then (1 : ℝ)
      else if !decide (0 ≤ ub + -((k : ℝ) * ((1 + 1) * π))) then -1 else 0)
    (max (cos (lb + -((k : ℝ) * ((1 + 1) * π)))) (cos (ub + -((k : ℝ) * ((1 + 1) * π)))))
  -- the point and the ends, shifted by whole periods
  have hper : ∀ y : ℝ, cos (y + -((k : ℝ) * ((1 + 1) * π))) = cos y := fun y => by
    rw [← sub_eq_add_neg, show (1 + 1 : ℝ) * π = 2 * π by ring]
    exact cos_sub_int_mul_two_pi y k
  have ha : -(2 * π) < lb + -((k : ℝ) * ((1 + 1) * π)) := by
    have h := Int.ceil_lt_add_one (lb / ((1 + 1) * π))
    rw [← hk, ← sub_lt_iff_lt_add, lt_div_iff₀ h2] at h
    nlinarith
  rcases lt_or_ge (ub + -((k : ℝ) * ((1 + 1) * π))) 0 with hb | hb
  · refine le_trans ?_ (le_max_right _ _)
    rw [← hper x]
    exact Interval.aux_cos_le_ends ha hb (by linarith) (by linarith)
  -- the upper end reaches the period's start: its sign, or its cosine at `0`, is `1`
  · refine le_trans (cos_le_one x) ?_
    rcases hb.lt_or_eq with hb | hb
    · exact le_max_of_le_left (by simp [not_le.mpr hb])
    · exact le_max_of_le_right (le_max_of_le_right (by rw [← hb, cos_zero]))


-- =======================================  MAIN THEOREM  ======================================= --

theorem Interval.mem_cosExtrema (I : Interval (Vec ℝ n)) (x : Vec ℝ n)
    (hx : x ∈ I.toSet) : -- --- CONCL ---
    (fun i => cos (x i))
      ∈ (I.cosExtrema cos (fun y => (⌈y⌉ : ℝ)) π).toSet := by -- --- PROOF ---
  intro i
  refine ⟨?_, Interval.aux_cos_le_max (hx i).1 (hx i).2⟩
  -- the lower bound is the upper one of the cosine shifted by `π`
  have h := Interval.aux_cos_le_max (lb := I.inf i + -π) (ub := I.sup i + -π) (x := x i + -π)
    (add_le_add (hx i).1 (le_refl _)) (add_le_add (hx i).2 (le_refl _))
  rw [← sub_eq_add_neg (x i), cos_sub_pi] at h
  exact neg_le.mp h

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
