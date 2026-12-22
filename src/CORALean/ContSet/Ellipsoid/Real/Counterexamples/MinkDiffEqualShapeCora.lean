module

public import CORALean.ContSet.Ellipsoid.Real.Ellipsoid
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

/-!
# CORA's `minkDiff` of two ellipsoids of nearly equal shape is no outer set

CORA's `@ellipsoid/minkDiff` tests the shape matrices for equality within a tolerance
(`withinTol`) and then returns the point `q₁ - q₂`. That is the difference for equal shapes only.
For `Q₁ = 1 + 2⁻⁴⁶` and `Q₂ = 1` in `ℝ¹`, within the tolerance `100 ε` of double precision, the
difference `{x | x + E₂ ⊆ E₁}` also holds `2⁻⁴⁸`, which the returned point misses.

# The returned point misses a point of the difference

## Inputs
* none

## Hypotheses
* none

## Conclusion
* two ellipsoids with shapes within `2⁻⁴⁵` and a point of their difference that is not `q₁ - q₂`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Real

variable {n : ℕ}


-- The model: CORA's code as printed, kept only to be refuted.
def Ellipsoid.minkDiffEqualShapeCora (E₁ E₂ : Ellipsoid n) : Set (Vec ℝ n) := {E₁.q - E₂.q}

end CORALean.Real

namespace CORALean.Real

open Matrix
open scoped MatrixOrder


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The set of a one-dimensional ellipsoid of positive shape `a` around `0`. -/
private theorem aux_mem_iff {a : ℝ} (ha : 0 < a) (h : (a • (1 : Mat ℝ 1 1)).PosSemidef)
    (x : Vec ℝ 1) : -- --- CONCL ---
    x ∈ (⟨a • 1, 0, h⟩ : Ellipsoid 1).toSet ↔ x 0 * x 0 ≤ a := by -- --- PROOF ---
  -- the pseudo-inverse of `a • 1` is `a⁻¹ • 1`
  have hp : (⟨a • 1, 0, h⟩ : Ellipsoid 1).Qpinv = a⁻¹ • 1 := by
    show cfc (fun x : ℝ => x⁻¹) (a • (1 : Mat ℝ 1 1)) = a⁻¹ • 1
    rw [← Algebra.algebraMap_eq_smul_one, cfc_algebraMap, Algebra.algebraMap_eq_smul_one]
  have hr : ∃ w : Vec ℝ 1, x - 0 = (a • (1 : Mat ℝ 1 1)) *ᵥ w :=
    ⟨a⁻¹ • x, by simp [Matrix.smul_mulVec, Matrix.mulVec_smul, ha.ne']⟩
  show ((x - 0) ⬝ᵥ (⟨a • 1, 0, h⟩ : Ellipsoid 1).Qpinv *ᵥ (x - 0) ≤ 1 ∧ _) ↔ _
  rw [hp, and_iff_left hr]
  simp only [sub_zero, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Fin.sum_univ_one,
    Pi.smul_apply, smul_eq_mul]
  rw [show x 0 * (a⁻¹ * x 0) = x 0 * x 0 / a by ring, div_le_one ha]


-- =======================================  MAIN THEOREM  ======================================= --

theorem Ellipsoid.minkDiffEqualShape_cora_counterexample : -- --- CONCL ---
    ∃ E₁ E₂ : Ellipsoid 1, |E₁.Q 0 0 - E₂.Q 0 0| ≤ (2 : ℝ)⁻¹ ^ 45 ∧
      ∃ x : Vec ℝ 1, (∀ y ∈ E₂.toSet, x + y ∈ E₁.toSet) ∧
        x ∉ E₁.minkDiffEqualShapeCora E₂ := by -- --- PROOF ---
  -- the data: shape `1 + 2⁻⁴⁶` and shape `1`, both around `0`
  have ha : (0 : ℝ) < 1 + (2 : ℝ)⁻¹ ^ 46 := by positivity
  have h1 : ((1 + (2 : ℝ)⁻¹ ^ 46) • (1 : Mat ℝ 1 1)).PosSemidef := PosSemidef.one.smul ha.le
  have h2 : ((1 : ℝ) • (1 : Mat ℝ 1 1)).PosSemidef := PosSemidef.one.smul zero_le_one
  refine ⟨⟨_, 0, h1⟩, ⟨_, 0, h2⟩, ?_, fun _ => (2 : ℝ)⁻¹ ^ 48, fun y hy => ?_, fun h => ?_⟩
  · simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, add_sub_cancel_left]
    rw [abs_of_nonneg (by positivity)]
    norm_num
  -- the shifted unit interval stays in the larger one
  · rw [aux_mem_iff one_pos h2] at hy
    rw [aux_mem_iff ha h1]
    have hy1 : y 0 ≤ 1 := by nlinarith
    have hx : (2 : ℝ)⁻¹ ^ 48 * 2 + (2 : ℝ)⁻¹ ^ 48 * (2 : ℝ)⁻¹ ^ 48 ≤ (2 : ℝ)⁻¹ ^ 46 := by
      norm_num
    have hxy := mul_le_mul_of_nonneg_left hy1 (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ 48 by positivity)
    show ((2 : ℝ)⁻¹ ^ 48 + y 0) * ((2 : ℝ)⁻¹ ^ 48 + y 0) ≤ _
    nlinarith
  -- but the point is not the returned one
  · have h0 := congrFun (Set.mem_singleton_iff.mp h) 0
    simp at h0

end CORALean.Real


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
