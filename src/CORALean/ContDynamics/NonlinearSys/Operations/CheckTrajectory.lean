module

public import CORALean.ContDynamics.NonlinearSys.Definitions.TrajSegment
public import CORALean.ContDynamics.NonlinearSys.Operations.LinReachFloat
public import CORALean.ContSet.Zonotope.Float.Operations.Basic
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `checkTrajectory`: simulated states against the reach sets of one point

A simulation returns states of `ẋ = f(x, u)` and proves nothing about them. The check runs the
proven float reach (`pointRunFloat`) from the start point, `steps` steps of size `Δt` for each
segment under its constant input, and accepts the segment if every point of the set at its end is
within `tol` of the simulated state (`checkNear`). The next segment continues from that set, or from
the point `restart` (a jump, or a step of a noisy system). The start set and the segments are the
arguments of the run.

## Inputs
* `fm` – float Hessian model
* `alg` – abstraction algorithm
* `η` – Taylor terms of each step
* `ρ` – zonotope order of each step
* `steps` – steps per segment
* `tol` – tolerance

## Output
* whether every segment is accepted, or none if a step of the reach fails
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- Whether every point of `Z` is within `tol` of `x` in every coordinate, exactly over ℚ. -/
@[step_of NonlinearSys.FloatHessModel.checkTrajectory]
def NonlinearSys.step_checkNear (tol : ℚ) (x : Vec 𝕋 n) (Z : Zonotope (Vec 𝕋 n)) : Bool :=
  (∀ i, |ToRat.toRat (Z.c i) - ToRat.toRat (x i)| + (∑ k, |ToRat.toRat (Z.G k i)|)
    + max |ToRat.toRat (Z.I_error.inf i)| |ToRat.toRat (Z.I_error.sup i)| ≤ tol : Bool)

/-- The set at the end of `k` steps of `linReachFloat` from `R`, or `none` if one fails. -/
@[step_of NonlinearSys.FloatHessModel.checkTrajectory]
def NonlinearSys.FloatHessModel.step_pointRunFloat (fm : NonlinearSys.FloatHessModel 𝕋 n m)
    (alg : NonlinearSys.LinReachAlg) (U : Zonotope (Vec 𝕋 m))
    (options : LinearSys.ReachFloatOptions 𝕋) :
    ℕ → Zonotope (Vec 𝕋 n) → Option (Zonotope (Vec 𝕋 n))
  | 0, R => some R
  | k + 1, R => do
    let step ← fm.linReachFloat alg U options R .reachFloatInput     -- (R(τ), R(t + Δt))
    fm.step_pointRunFloat alg U options k step.2


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Whether every segment of a simulated trajectory ends within `tol` of the reach set. -/
def NonlinearSys.FloatHessModel.checkTrajectory (fm : NonlinearSys.FloatHessModel 𝕋 n m)
    (alg : NonlinearSys.LinReachAlg) (η ρ steps : ℕ) (tol : ℚ) :
    Zonotope (Vec 𝕋 n) → List (NonlinearSys.TrajSegment 𝕋 n m) → Option Bool
  | _, [] => some true
  | R, s :: segs => do
    let Rt ← fm.step_pointRunFloat alg (Zonotope.point s.u) { Δt := s.Δt, η := η, ρ := ρ } steps
      (s.restart.elim R Zonotope.point)
    let rest ← fm.checkTrajectory alg η ρ steps tol Rt segs
    pure (NonlinearSys.step_checkNear tol s.x Rt && rest)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
