module

public import CORALean.Global.Tensor
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-!
# `Location.potIntSwapCora`: CORA's swap of a hit for the next time-point set loses a jump

The last block of CORA's `@location/potInt.m`: if a hyperplane guard is hit by one time-interval
set (or two in a row) that does not lie in it, and the time-point set after it does, the hit is
replaced by the time-point set. A touch of the guard at the end of a step says nothing about the
crossings before it. Counterexample: `ẋ₁ = x₂, ẋ₂ = x₃, ẋ₃ = 0` from `(1, -3, 4)`, the guard
`x₁ = 0` and the step `1`. The run reaches the guard first at `t = 1/2`, with `x₂ = -1`, and again
at `t = 1`, with `x₂ = 1`; the swap keeps the second state only, for any set over the step.
MATLAB CORA v2026.1.0 then verifies the unsafe set `x₂ ≤ -1/2` of the next location.
`Location.pinCrossingFloat` keeps the purpose of the swap and proves it.

## Inputs
* none

## Hypotheses
* none

## Conclusion
* a run of the flow from the start that is inside the invariant up to `1/2` and on the guard at
  `1/2` with `x₂ = -1`; for any set over the step that holds the run on `[0, 1]`, the swap drops
  that state: it keeps states with `x₂ = 1` only
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix

variable {n : ℕ}

-- The model: CORA's code as printed, kept only to be refuted.
/-- CORA's swap: the set `R` over the step that hits the guard, or the time-point set `P` after it
if `P` lies in the guard and `R` does not. -/
noncomputable def Location.potIntSwapCora (guard R P : Set (Vec ℝ n)) : Set (Vec ℝ n) :=
  open Classical in if P ⊆ guard ∧ ¬ R ⊆ guard then P else R


-- =======================================  MAIN THEOREM  ======================================= --

/-- The run `x₁(t) = 1 - 3t + 2t²` jumps at `t = 1/2`; the swap keeps its state at `t = 1` only. -/
theorem Location.potIntSwapCora_counterexample : -- --- CONCL ---
    ∃ x : ℝ → Vec ℝ 3, x 0 = ![1, -3, 4] ∧
      (∀ t, HasDerivAt x (!![0, 1, 0; 0, 0, 1; 0, 0, 0] *ᵥ x t) t) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) (1 / 2), 0 < x t 0) ∧ x (1 / 2) 0 = 0 ∧ x (1 / 2) 1 = -1 ∧
      ∀ R : Set (Vec ℝ 3), (∀ t ∈ Set.Icc (0 : ℝ) 1, x t ∈ R) →
        x (1 / 2) ∈ R ∧ x (1 / 2) ∉ Location.potIntSwapCora {y | y 0 = 0} R {x 1} ∧
        ∀ y ∈ Location.potIntSwapCora {y | y 0 = 0} R {x 1}, y 1 = 1 := by -- --- PROOF ---
  refine ⟨fun t => ![1 - 3 * t + 2 * t ^ 2, -3 + 4 * t, 4], by simp, fun t => ?_, fun t ht => ?_,
    by norm_num, by norm_num, fun R hR => ?_⟩
  · -- the run solves the flow, entry by entry
    have h₁ : HasDerivAt (fun s : ℝ => 1 - 3 * s + 2 * s ^ 2) (-3 + 4 * t) t := by
      refine (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).const_mul 3)).add
        (((hasDerivAt_id' t).pow 2).const_mul 2)).congr_deriv ?_
      norm_num
      ring
    have h₂ : HasDerivAt (fun s : ℝ => -3 + 4 * s) 4 t := by
      refine ((hasDerivAt_const t (-3 : ℝ)).add ((hasDerivAt_id' t).const_mul 4)).congr_deriv ?_
      norm_num
    refine hasDerivAt_pi.mpr fun i => ?_
    fin_cases i
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h₁
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h₂
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hasDerivAt_const t (4 : ℝ)
  · -- `x₁(t) = 2 (t - 1/2) (t - 1)` is positive before `1/2`
    have h : 0 < (1 / 2 - t) * (1 - t) := mul_pos (by linarith [ht.2]) (by linarith [ht.2])
    simp only [Matrix.cons_val_zero]
    nlinarith
  · -- the set at `1` lies in the guard, the set over the step holds the start and does not
    have h0 := hR 0 (by norm_num)
    have hs : Location.potIntSwapCora {y : Vec ℝ 3 | y 0 = 0} R
        {![1 - 3 * (1 : ℝ) + 2 * 1 ^ 2, -3 + 4 * 1, 4]}
        = {![1 - 3 * (1 : ℝ) + 2 * 1 ^ 2, -3 + 4 * 1, 4]} := by
      refine if_pos ⟨?_, fun h => ?_⟩
      · rintro y rfl
        norm_num
      · have := h h0
        norm_num at this
    refine ⟨hR _ (by norm_num), ?_, ?_⟩
    · rw [hs]
      intro h
      have := congrFun (Set.mem_singleton_iff.mp h) 1
      norm_num at this
    · rw [hs]
      rintro y rfl
      norm_num

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
