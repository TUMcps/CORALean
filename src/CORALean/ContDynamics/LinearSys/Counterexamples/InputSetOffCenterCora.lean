module

public import CORALean.ContDynamics.LinearSys.Operations.InputReach
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-!
# The set over the first step misses the start for an input set off the origin

`initReach` and `oneStep` of CORA.cpp add the input solution of the whole step to the set over the
step, which holds the earlier times only if the input set holds `0`. For `x' = u`, `X = {0}`, `U =
{1}` and a step of `1` that set is `{1}` and misses the start `x(0) = 0`. `LinearSys.reachRunNear`
refuses such a set: its center belongs to the constant input.

## Inputs
* `sys` – linear system

## Hypotheses
* `hA` – state matrix is `0`

## Conclusion
* start outside the set over the step
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Real

open CORALean Pointwise Matrix


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.start_not_mem_add_inputReach (sys : LinearSys ℝ 1)
    (hA : sys.A = 0) : -- --- CONCL ---
    (0 : Vec ℝ 1) ∉ ({0} : Set (Vec ℝ 1))
      + sys.inputReach (S := ExactSet) {1} 1 := by -- --- PROOF ---
  rintro ⟨a, ha, w, ⟨u, hu, -, rfl⟩, h⟩
  have h0 : a = 0 := ha
  subst h0
  have hi : (∫ s in (0 : ℝ)..1, NormedSpace.exp ((1 - s) • Scalar.toRealMat sys.A) *ᵥ u s)
      = ∫ _ in (0 : ℝ)..1, (1 : Vec ℝ 1) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    have h1 : u s = 1 := hu s hs
    have h2 : Scalar.toRealMat sys.A = 0 := by rw [hA]; rfl
    simp only [h1, h2, smul_zero, NormedSpace.exp_zero, Matrix.one_mulVec]
  simp only [zero_add] at h
  rw [hi, intervalIntegral.integral_const, sub_zero, one_smul] at h
  simpa using congrFun h 0

end CORALean.Real


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
