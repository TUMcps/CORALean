module

public import CORALean.ContDynamics.LinearSys.Definitions.IsVerifyZonoInvariant
public import CORALean.ContDynamics.LinearSys.Definitions.IsVerifyZonoWeighted
public import CORALean.ContDynamics.LinearSys.Definitions.Basic

@[expose] public section

/-!
# The start state of the zonotope reach encloses the system at `t = 0`

`⟨c, G⟩`, `Φ = I`, no input and no error: every initial state is carried exactly, `e^{0 A} = 1` and
nothing has been contributed over an empty window. Both what `LinearSys.IsVerifyZonoInvariant`
asks in the scales and what `LinearSys.IsVerifyZonoWeighted` asks in a weight hold.

## Inputs
* `sys` – linear system
* `s` – scales
* `c` – float center of the initial set
* `G` – float generators of the initial set
* `u₀` – constant input
* `V` – set of the varying input
* `cert` – Lyapunov certificate of `A`, if any

## Hypotheses
* none

## Conclusion
* the start state encloses the system at `0`, in the scales and in the weight
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic Matrix NormedSpace

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.isVerifyZono_init (sys : LinearSys 𝕋 n) (s : Vec ℝ n) (c : Vec 𝕋 n)
    (G : Mat 𝕋 n m) (u₀ : Vec ℝ n) (V : Set (Vec ℝ n))
    (cert : Option (Mat 𝕋 n n × Mat 𝕋 n n × 𝕋 × 𝕋)) : -- --- CONCL ---
    let st : LinearSys.VerifyZonoState 𝕋 n m := ⟨c, G, zero, fun i j => if i = j then one else zero,
      zero, [], fun _ => zero, zero, zero, zero⟩
    sys.IsVerifyZonoInvariant s (toRealVec c) (toRealMat G) u₀ V 0 st ∧
      sys.IsVerifyZonoWeighted cert s (toRealVec c) (toRealMat G) u₀ 0 st := by -- --- PROOF ---
  have hI : toRealMat (fun (i j : Fin n) => if i = j then (one : 𝕋) else zero) = 1 := by
    ext p q
    simp only [toRealMat, Matrix.one_apply]
    split_ifs <;> simp [toReal_zero, toReal_one]
  have hΓ0 : Real.MatExp.expIntegral (toRealMat sys.A) 0 = 0 := by
    simp [Real.MatExp.expIntegral]
  constructor
  · -- no error, `Φ = I`, nothing contributed
    refine ⟨le_rfl, by simp [toReal_zero], by simp [toReal_zero], by simp [toReal_zero],
      fun b _ i => ?_, fun a ha x _ i => ?_, fun y hy => ?_⟩
    · simp [hΓ0, toReal_zero]
    · simp only [hI, zero_smul, exp_zero, sub_self, Matrix.zero_mulVec, Pi.zero_apply, abs_zero,
        toReal_zero, zero_mul, le_refl]
    · obtain ⟨u, -, -, rfl⟩ := hy
      exact ⟨0, rfl, 0, 0, fun i => by simp [toReal_zero], fun i => by simp [toReal_zero],
        by simp⟩
  · intro P L a σ _ _
    refine ⟨by simp [toReal_zero], by simp [toReal_zero], fun b _ => ?_, fun a' _ x _ => ?_⟩
    · simp [hΓ0, toReal_zero]
    · simp [hI, toReal_zero]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
