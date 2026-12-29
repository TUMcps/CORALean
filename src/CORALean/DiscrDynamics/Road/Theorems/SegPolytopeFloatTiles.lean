module

public import CORALean.DiscrDynamics.Road.Operations.SegPolytopeFloat
public import CORALean.Global.Float.Instances.Real.Instances
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The corners of the segments cut the lane across

At `ℝ` the two corners `e` and `e + 1` of `Road.segPolytopeFloat` at a path point lie on the line
across the heading, within half the width of the point, and one deviation width apart. The border `e
+ 1` of segment `e` is the border of the next, so the segments cut the cross-section without gaps.

## Inputs
* `width` – width of the lane
* `count` – number of deviation segments
* `e` – lower border of the segment
* `p` – path point
* `a` – heading there

## Hypotheses
* `width_nonneg` – the width is not negative
* `e_nonneg` – the border is not negative
* `e_lt` – the segment exists

## Conclusion
* both corners across the lane, inside it, one segment apart
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps


-- =======================================  MAIN THEOREM  ======================================= --

theorem Road.segPolytopeFloat_tiles (width count e : ℝ) (p : ℝ × ℝ) (a : ℝ)
    (width_nonneg : 0 ≤ width) (e_nonneg : 0 ≤ e) (e_lt : e + 1 ≤ count) : -- --- CONCL ---
    let c := fun k => Road.segPolytopeFloat Real.cos Real.sin Real.pi width count k p a
    (∀ k ∈ Set.Icc e (e + 1), ((c k).1 - p.1) * Real.cos a + ((c k).2 - p.2) * Real.sin a = 0 ∧
        ((c k).1 - p.1) ^ 2 + ((c k).2 - p.2) ^ 2 ≤ (width / 2) ^ 2) ∧
      ((c (e + 1)).1 - (c e).1) ^ 2 + ((c (e + 1)).2 - (c e).2) ^ 2 =
        (width / count) ^ 2 := by -- --- PROOF ---
  intro c
  have hc : 0 < count := by linarith
  -- the corner as the path point plus its offset across
  have h : ∀ k, c k = (p.1 + (k - count / 2) * (Real.sin a * (width / count)),
      p.2 + (k - count / 2) * (-Real.cos a * (width / count))) := by
    intro k
    change (p.1 + (k + -(1 / 2 * count)) * (Real.cos (a + -(1 / 2 * Real.pi)) * (width / count)),
      p.2 + (k + -(1 / 2 * count)) * (Real.sin (a + -(1 / 2 * Real.pi)) * (width / count))) = _
    rw [show a + -(1 / 2 * Real.pi) = a - Real.pi / 2 by ring, Real.cos_sub_pi_div_two,
      Real.sin_sub_pi_div_two, show k + -(1 / 2 * count) = k - count / 2 by ring]
  refine ⟨fun k hk => ?_, ?_⟩
  -- across the heading, at most half the width away
  · rw [h k]
    refine ⟨by ring, ?_⟩
    have hb : |(k - count / 2) * (width / count)| ≤ width / 2 := by
      have hk' : |k - count / 2| ≤ count / 2 :=
        abs_le.2 ⟨by linarith [hk.1], by linarith [hk.2]⟩
      rw [abs_mul, abs_of_nonneg (div_nonneg width_nonneg hc.le)]
      refine (mul_le_mul_of_nonneg_right hk' (div_nonneg width_nonneg hc.le)).trans (le_of_eq ?_)
      field_simp
    refine le_trans (le_of_eq ?_) (sq_le_sq' (abs_le.1 hb).1 (abs_le.1 hb).2)
    linear_combination ((k - count / 2) * (width / count)) ^ 2 * Real.sin_sq_add_cos_sq a
  -- one segment apart
  · rw [h e, h (e + 1)]
    linear_combination (width / count) ^ 2 * Real.sin_sq_add_cos_sq a

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
