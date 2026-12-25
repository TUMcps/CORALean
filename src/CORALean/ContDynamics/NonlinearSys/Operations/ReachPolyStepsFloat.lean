module

public import CORALean.ContDynamics.NonlinearSys.Definitions.PolyReachStep
public import CORALean.ContDynamics.NonlinearSys.Operations.LinReachPolyFloat
public import CORALean.ContSet.PolyZonotope.Float.Operations.Materialise
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `NonlinearSys.FloatHessModel.reachPolyStepsFloat`, fixed steps from a polynomial zonotope

CORA.cpp's loop of the `poly` reach at a fixed step size from a polynomial zonotope: the first step
starts at error zero and leaves its sets as computed, every later one starts from the time-point set
and the error of the step before and reduces both its sets (`linReachPolyFloat`). The last
arguments are whether the first step here reduces, the number of steps `k`, the start set `R` and
the error to start from.

## Inputs
* `fm` – float Hessian model
* `U` – input zonotope
* `options` – step size, Taylor order, zonotope order
* `enlarge` – factor of the error loop
* `fuel` – bound on the error loop
* `maxError` – largest admitted error
* `order` – order of the merged columns
* `tensor3` – orders of a third-order step

## Output
* the `k` steps, or none when one fails
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       25-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- One step from `R`, reduced or as computed. -/
@[step_of NonlinearSys.FloatHessModel.reachPolyStepsFloat]
def NonlinearSys.step_polyReach (fm : NonlinearSys.FloatHessModel 𝕋 n m)
    (U : Zonotope (Vec 𝕋 m)) (options : LinearSys.ReachFloatOptions 𝕋) (enlarge : 𝕋) (fuel : ℕ)
    (maxError : Option (Vec 𝕋 n)) (order : ℕ → Array (Array ℕ) → Array ℕ)
    (tensor3 : Option (ℕ × ℕ)) (reduce : Bool) (R : PolyZonotope (Vec 𝕋 n))
    (abstrerr : Vec 𝕋 n) : Option (NonlinearSys.PolyReachStep 𝕋 n) :=
  if reduce then
    (fm.linReachPolyFloat U options enlarge fuel R abstrerr maxError order tensor3).map
      fun (S, Ti, Tp) => ⟨S, some (Ti.2, Tp.2), Ti.1.materialise, Tp.1.materialise⟩
  else
    (fm.linReachPolyLoopFloat U options enlarge fuel R abstrerr maxError order tensor3).map
      fun S => ⟨S, none, S.1.materialise, S.2.1.materialise⟩


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `k` steps from `R`; the steps after the first reduce. -/
def NonlinearSys.FloatHessModel.reachPolyStepsFloat (fm : NonlinearSys.FloatHessModel 𝕋 n m)
    (U : Zonotope (Vec 𝕋 m)) (options : LinearSys.ReachFloatOptions 𝕋) (enlarge : 𝕋) (fuel : ℕ)
    (maxError : Option (Vec 𝕋 n)) (order : ℕ → Array (Array ℕ) → Array ℕ)
    (tensor3 : Option (ℕ × ℕ)) :
    Bool → ℕ → PolyZonotope (Vec 𝕋 n) → Vec 𝕋 n →
      Option (List (NonlinearSys.PolyReachStep 𝕋 n))
  | _, 0, _, _ => some []
  | reduce, k + 1, R, abstrerr => do
    let s ← NonlinearSys.step_polyReach fm U options enlarge fuel maxError order tensor3 reduce R
      abstrerr
    -- the next step starts at this one's end, with its error
    let rest ← fm.reachPolyStepsFloat U options enlarge fuel maxError order tensor3 true k s.R
      s.full.2.2
    pure (s :: rest)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
