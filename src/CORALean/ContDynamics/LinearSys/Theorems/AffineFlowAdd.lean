module

public import CORALean.ContDynamics.LinearSys.Definitions.AffineFlow
public import CORALean.ContDynamics.LinearSys.Theorems.ExpIntegralAddMulVec

@[expose] public section

/-!
# The flow under a constant input one step on

The flow after `t + r` is the flow after `t` mapped by `e^{Ar}`, plus the constant input over `r`.

## Inputs
* `sys` – linear system
* `x₀` – start state
* `u₀` – constant input
* `t` – first time
* `r` – second time

## Hypotheses
* `ht` – nonnegative first time
* `hr` – nonnegative second time

## Conclusion
* flow after the sum of the times
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix
open NormedSpace (exp)

variable {𝕋 : Type} [Scalar 𝕋] {n : ℕ}


attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

private theorem aux_exp_add (A : Mat ℝ n n) (a b : ℝ) (v : Vec ℝ n) :
    exp ((a + b) • A) *ᵥ v = exp (b • A) *ᵥ (exp (a • A) *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, ← Matrix.exp_add_of_commute _ _
    ((Commute.refl A).smul_left b |>.smul_right a), ← add_smul, add_comm]


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.affineFlow_add (sys : LinearSys 𝕋 n) (x₀ u₀ : Vec ℝ n) {t r : ℝ} (ht : 0 ≤ t)
    (hr : 0 ≤ r) : sys.affineFlow x₀ u₀ (t + r)
      = exp (r • Scalar.toRealMat sys.A) *ᵥ sys.affineFlow x₀ u₀ t
        + Real.MatExp.expIntegral (Scalar.toRealMat sys.A) r *ᵥ u₀ := by
  simp only [LinearSys.affineFlow]
  rw [Real.MatExp.expIntegral_add_mulVec _ _ ht hr, aux_exp_add, Matrix.mulVec_add, add_assoc]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
