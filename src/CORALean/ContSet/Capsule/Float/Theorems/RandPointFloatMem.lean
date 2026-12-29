module

public import CORALean.ContSet.Capsule.Float.Operations.RandPointFloat
public import CORALean.ContSet.Capsule.Real.Capsule
public import CORALean.Global.Float.SumUpReal
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# A random point lies in its capsule

At `ℝ` the point of `Capsule.randPointFloat` lies in the capsule, for draws of the direction that
are not all zero, a position in `[-1, 1]` and a share of the radius in `[0, 1]`.

## Inputs
* `n` – dimension
* `extreme` – type of the point
* `c` – center
* `g` – generator
* `r` – radius
* `x` – draws of the direction
* `s` – position on the axis
* `t` – share of the radius

## Hypotheses
* `r_nonneg` – the capsule is not empty
* `x_ne` – the direction is defined
* `s_le` – the position lies in `[-1, 1]`
* `t_nonneg` – the share is not negative
* `t_le` – the share is at most one

## Conclusion
* the point lies in the capsule
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps


-- =======================================  MAIN THEOREM  ======================================= --

theorem Capsule.randPointFloat_mem {n : ℕ} (extreme : Bool) (c g : Vec ℝ n) (r : ℝ)
    (x : Vec ℝ n) (s t : ℝ) (r_nonneg : 0 ≤ r) (x_ne : ∃ i, x i ≠ 0) (s_le : |s| ≤ 1)
    (t_nonneg : 0 ≤ t) (t_le : t ≤ 1) : -- --- CONCL ---
    Capsule.randPointFloat Real.sqrt extreme c g r x s t ∈
      (⟨c, g, r⟩ : Real.Capsule n).toSet := by -- --- PROOF ---
  -- the direction has unit length
  have hpos : 0 < ∑ i, x i * x i := by
    obtain ⟨i, hi⟩ := x_ne
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg (x j))
      ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩
  set N := Real.sqrt (∑ i, x i * x i) with hN
  have hunit : ∑ i, (x i / N) * (x i / N) = 1 := by
    simp only [div_mul_div_comm, ← Finset.sum_div, hN, Real.mul_self_sqrt hpos.le]
    exact div_self hpos.ne'
  -- the position lies on the axis and the step off it is at most the radius
  have key : ∀ position radius : ℝ, |position| ≤ 1 → 0 ≤ radius → radius ≤ r →
      (fun i => c i + g i * position + x i / N * radius) ∈
        (⟨c, g, r⟩ : Real.Capsule n).toSet := by
    intro position radius hp h0 h1
    refine ⟨position, abs_le.1 hp, ?_⟩
    have diff : ∑ i, (c i + g i * position + x i / N * radius - (c i + position * g i)) ^ 2 =
        radius ^ 2 := by
      have each : ∀ i, (c i + g i * position + x i / N * radius - (c i + position * g i)) ^ 2 =
          (x i / N) * (x i / N) * radius ^ 2 := fun i => by ring
      rw [Finset.sum_congr rfl fun i _ => each i, ← Finset.sum_mul, hunit, one_mul]
    change Real.sqrt _ ≤ r
    rw [diff, Real.sqrt_sq h0]
    exact h1
  -- the definition's root is the one of the sum of squares
  have norm_eq : Real.sqrt (sumUp fun i => x i * x i) = N := by rw [sumUp_real]
  change (fun i => c i + g i * (if extreme then _ else s) +
      x i / Real.sqrt (sumUp fun i => x i * x i) * (if extreme then r else r * t)) ∈ _
  rw [norm_eq]
  refine key _ _ ?_ ?_ ?_
  -- the position: the draw, or the sign of the direction along the generator
  · cases extreme
    · exact s_le
    · simp only [if_true]
      split_ifs
      · change |(0 : ℝ)| ≤ 1
        simp
      · change |-(1 : ℝ)| ≤ 1
        simp
      · change |(1 : ℝ)| ≤ 1
        simp
  -- the radius lies between zero and the capsule's
  · cases extreme
    · exact mul_nonneg r_nonneg t_nonneg
    · exact r_nonneg
  · cases extreme
    · exact mul_le_of_le_one_right r_nonneg t_le
    · exact le_rfl

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
