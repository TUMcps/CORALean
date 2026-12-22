module

public import CORALean.ContDynamics.LinearSys.Operations.NonlinearSysFloatModel
public import CORALean.ContDynamics.NonlinearSys.Theorems.FloatModelEnclosesOfForall
public import CORALean.ContSet.Interval.Float.Theorems.MemPoint
public import CORALean.ContSet.Interval.Float.Theorems.MtimesOuter
public import CORALean.ContSet.Interval.Float.Theorems.PlusOuter

@[expose] public section

/-!
# The float model of a linear system encloses it

`nonlinearSysFloatModel` encloses `sys.nonlinearSys`: the field's value lies in `A X ⊕ U`, and the
slope between two points is `A` and the identity, which the Jacobian boxes hold.

## Inputs
* `sys` – linear system

## Hypotheses
* none

## Conclusion
* the float model encloses the linear system as a nonlinear one
-/

-- Authors:       Claude Opus 5.5
-- Written:       04-October-2026
-- Last update:   21-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix CORALean.Float FloatOps ContSet ContSetLike SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.nonlinearSysFloatModel_encloses (sys : LinearSys 𝕋 n) : -- --- CONCL ---
    sys.nonlinearSysFloatModel.Encloses sys.nonlinearSys := by -- --- PROOF ---
  refine .of_forall (fun X U x hx u hu => Interval.plus_outer _ _
    ⟨_, Interval.mtimes_outer sys.A X ⟨x, hx, rfl⟩, u, hu, rfl⟩)
    fun X U x hx x' hx' u hu u' hu' => ?_
  -- the identity is stored exactly, so it reads as the identity matrix
  have h1 : toRealMat
      (fun i j : Fin n => if i = j then (FloatOps.one : 𝕋) else FloatOps.zero) = 1 := by
    funext i j
    by_cases hij : i = j
    · subst hij
      simp [toRealMat, toReal_one]
    · simp [toRealMat, hij, toReal_zero, Matrix.one_apply_ne hij]
  refine ⟨Scalar.toRealMat sys.A, Interval.mem_point sys.A, 1, ?_, ?_⟩
  · rw [← h1]
    exact Interval.mem_point _
  · -- `(A x + u) - (A x' + u') = A (x - x') + 1 (u - u')`
    simp only [LinearSys.nonlinearSys, Matrix.mulVec_sub, Matrix.one_mulVec]
    abel

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
