module

public import CORALean.ContSet.Zonotope.Float.Operations.CheckHoldsPoints
public import CORALean.ContSet.Zonotope.Real.Zonotope
public import CORALean.ContSet.VPolytope.Float.Theorems.MemRows
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A zonotope that passes the check holds the hull of the points

## Inputs
* `tol` – tolerance per coordinate
* `c` – center
* `G` – generators
* `points` – the points
* `B` – the factors
* `x` – a point of the hull

## Hypotheses
* `h` – the check passes
* `hx` – `x` is a convex combination of the points

## Conclusion
* a point of the zonotope lies within `tol` of `x` in every coordinate
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.checkHoldsPoints_sound {tol : ℚ} {c : Fin n → ℚ} {G points : List (Fin n → ℚ)}
    {B : List (List ℚ)} (h : Zonotope.checkHoldsPoints tol c G points B = true) (x : Vec ℝ n)
    (hx : x ∈ (Real.VPolytope.ofRows points).toSet) : -- --- CONCL ---
    ∃ y ∈ (⟨G.length, fun i => (c i : ℝ), fun j i => (G[j] i : ℝ)⟩ :
      Real.Zonotope (Vec ℝ n)).toSet, ∀ i, |y i - x i| ≤ tol := by -- --- PROOF ---
  simp only [Zonotope.checkHoldsPoints, decide_eq_true_eq] at h
  obtain ⟨α, hα, hα1, ex⟩ := VPolytope.mem_rows hx
  -- the factors of `x` are the same mean of the factors of the points
  set β : Fin G.length → ℝ := fun j =>
    ∑ p : Fin points.length, α p * (((B.getD p []).getD j 0 : ℚ) : ℝ) with hβ
  have hβ1 : ∀ j, |β j| ≤ 1 := by
    intro j
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ => ?_).trans_eq hα1)
    rw [abs_mul, abs_of_nonneg (hα p)]
    refine mul_le_of_le_one_right (hα p) ?_
    exact_mod_cast (h p).1 j
  refine ⟨_, ⟨β, hβ1, rfl⟩, fun i => ?_⟩
  set r : Fin points.length → ℝ := fun p =>
    (c i : ℝ) + ∑ j : Fin G.length, (((B.getD p []).getD j 0 : ℚ) : ℝ) * G[j] i - points[p] i
  have hr : ∀ p, |r p| ≤ (tol : ℝ) := fun p => by
    have := (Rat.cast_le (K := ℝ)).mpr ((h p).2 i)
    rw [Rat.cast_abs, Rat.cast_sub, Rat.cast_add, Rat.cast_sum] at this
    simp only [Rat.cast_mul] at this
    exact this
  -- the error at `x` is the mean of the errors at the points
  have e : ((fun i => (c i : ℝ)) + ∑ j, β j • fun i => (G[j] i : ℝ) : Vec ℝ n) i - x i =
      ∑ p, α p * r p := by
    have es : ((fun i => (c i : ℝ)) + ∑ j, β j • fun i => (G[j] i : ℝ) : Vec ℝ n) i =
        (c i : ℝ) + ∑ j, β j * G[j] i := by
      change (c i : ℝ) + (∑ j : Fin G.length, β j • fun i => (G[j] i : ℝ)) i = _
      rw [Finset.sum_apply]
      rfl
    -- the factors and the center, as means over the points
    have e1 : ∑ j, β j * (G[j] i : ℝ) =
        ∑ p, α p * ∑ j : Fin G.length, (((B.getD p []).getD j 0 : ℚ) : ℝ) * G[j] i := by
      simp only [hβ, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => by ring
    have e2 : (c i : ℝ) = ∑ p, α p * (c i : ℝ) := by rw [← Finset.sum_mul, hα1, one_mul]
    rw [es, e1, ex i]
    conv_lhs => rw [e2]
    simp only [r, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ p, |α p * r p| ≤ ∑ p, α p * (tol : ℝ) := Finset.sum_le_sum fun p _ => by
        rw [abs_mul, abs_of_nonneg (hα p)]
        exact mul_le_mul_of_nonneg_left (hr p) (hα p)
    _ = tol := by rw [← Finset.sum_mul, hα1, one_mul]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
