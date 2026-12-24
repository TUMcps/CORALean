module

public import CORALean.ContDynamics.NonlinearSysDT.Definitions.FloatJacModel

@[expose] public section

/-!
# A float model with Jacobians that holds on one pair of boxes

The memberships of `FloatJacModel.Encloses` at the points of the boxes `X` and `U` only: what a
model with partial functions satisfies on the boxes of a run.
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m r : ℕ}


-- ========================================  MAIN TYPE  ========================================= --

/-- The model encloses `g` and its Jacobians at the points of the one pair of boxes `X`, `U`. -/
structure NonlinearSysDT.FloatJacModel.EnclosesAt (fm : NonlinearSysDT.FloatJacModel 𝕋 n m r)
    (g : Vec ℝ n → Vec ℝ m → Vec ℝ r) (X : Interval (Vec 𝕋 n)) (U : Interval (Vec 𝕋 m)) :
    Prop where
  f_mem : ∀ x ∈ X.toSet, ∀ u ∈ U.toSet, g x u ∈ (fm.f X U).toSet
  jacX_mem : ∀ x ∈ X.toSet, ∀ u ∈ U.toSet,
    jacobianMat (fun x' => g x' u) x ∈ (fm.jacX X U).toSet
  jacU_mem : ∀ x ∈ X.toSet, ∀ u ∈ U.toSet,
    jacobianMat (fun u' => g x u') u ∈ (fm.jacU X U).toSet

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
