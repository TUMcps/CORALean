module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.Basic
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.NormLeOfSumAbsLe
public import CORALean.Global.Float.SoundFloatArithmetic

@[expose] public section

/-!
# The float balanced norm bounds the balanced norm

`MatExp.scaledNormUpFloat` of `M` is at least `‖S⁻¹ X S‖_∞` for every real `X` with entries at most
those of `M` in magnitude, `M` itself among them.

## Inputs
* `s` – float scales
* `M` – float matrix
* `X` – real matrix

## Hypotheses
* `hs` – the scales are positive
* `hX` – the entries of `X` are at most those of `M` in magnitude

## Conclusion
* the balanced norm of `X` is at most the float one of `M`
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix FloatOps SoundFloatArithmetic

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem MatExp.norm_scaleConj_le_scaledNormUpFloat {s : Vec 𝕋 n}
    (hs : ∀ i, 0 < toReal (s i)) (M : Mat 𝕋 n n) {X : Mat ℝ n n}
    (hX : ∀ j k, |X j k| ≤ |toReal (M j k)|) : -- --- CONCL ---
    ‖Real.MatExp.scaleConj (toRealVec s) X‖
      ≤ toReal (MatExp.scaledNormUpFloat s M) := by -- --- PROOF ---
  set f : Fin n → 𝕋 := fun j => sumUp fun k => divUp (mulUp (absolute (M j k)) (s k)) (s j)
    with hf
  have hnn : 0 ≤ toReal (MatExp.scaledNormUpFloat s M) := by
    unfold MatExp.scaledNormUpFloat; rw [toReal_maximum, toReal_zero]; exact le_max_left _ _
  refine Real.MatExp.norm_le_of_sum_abs_le _ hnn fun j => ?_
  have hrow : ∑ k, |Real.MatExp.scaleConj (toRealVec s) X j k| ≤ toReal (f j) := by
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) (sum_le_sumUp _)
    have hsj := hs j
    have hsk := hs k
    have happ : Real.MatExp.scaleConj (toRealVec s) X j k
        = X j k * toReal (s k) / toReal (s j) := by
      simp [Real.MatExp.scaleConj, Matrix.mul_diagonal, Matrix.diagonal_mul, toRealVec]; ring
    rw [happ, abs_div, abs_mul, abs_of_pos hsk, abs_of_pos hsj]
    have h1 := mul_le_mulUp (absolute (M j k)) (s k)
    rw [toReal_absolute] at h1
    refine le_trans (div_le_div_of_nonneg_right ?_ hsj.le) (div_le_divUp _ _ hsj)
    exact le_trans (mul_le_mul_of_nonneg_right (hX j k) hsk.le) h1
  refine le_trans hrow (le_trans (le_maximumOver f j) ?_)
  unfold MatExp.scaledNormUpFloat; rw [toReal_maximum]; exact le_max_right _ _

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
