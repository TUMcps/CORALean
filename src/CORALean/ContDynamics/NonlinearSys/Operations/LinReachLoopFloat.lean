module

public import CORALean.ContDynamics.NonlinearSys.Operations.LinPointFloat
public import CORALean.ContDynamics.NonlinearSys.Operations.LinReachLoopAtFloat

@[expose] public section

/-!
# One step of CORA's `linReach` at `alg = 'lin'`, with its error loop, in floats

`linReach.m` bounds the abstraction error by a loop: apply `1.1 abstrerr` (the last step's error)
as an input box, run the linearized system with it (`Rmax`), read the Lagrange remainder over
`Rmax` (`priv_abstrerr_lin`) and accept once its magnitude `trueError` is within the box, else go
round with `abstrerr = trueError`. The sets are one linear step with input
`f(z✱) ⊕ B(U - u✱) ⊕ VerrorDyn`. The step fails if `trueError` exceeds `maxError` (CORA splits)
or `fuel` runs out. As in the adaptive pass, the Hessian is read over `Rmax` joined with `p`, and
`Rmax` is one `oneStepFloat` with the error in its input. The guess is tested as
`trueError ≤ e`, which a rounded quotient `trueError ./ e ≤ 1` can pass by an ulp.

## Inputs
* `fm` – float Hessian model
* `U` – input zonotope
* `options` – reachability options
* `enlarge` – enlargement of the error, CORA's `1.1`
* `fuel` – iteration bound
* `R` – start zonotope
* `abstrerr` – the last step's abstraction error
* `maxError` – largest admissible error, if any
* `step` – linear step

## Output
* the time-interval and end sets of the step and its abstraction error, or none
-/

-- Authors:       Claude Sonnet 5.5
-- Written:       12-November-2026
-- Last update:   23-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `(R(τ_k), R(t_{k+1}), abstrerr)` from `R = R(t_k)` under inputs in `U`, the abstraction error
bounded by CORA's loop from the last step's `abstrerr`, or `none` if the loop or the linear step
fails. -/
def NonlinearSys.FloatHessModel.linReachLoopFloat (fm : NonlinearSys.FloatHessModel 𝕋 n m)
    (U : Zonotope (Vec 𝕋 m)) (options : LinearSys.ReachFloatOptions 𝕋) (enlarge : 𝕋) (fuel : ℕ)
    (R : Zonotope (Vec 𝕋 n)) (abstrerr : Vec 𝕋 n) (maxError : Option (Vec 𝕋 n) := none)
    (step : NonlinearSys.LinearStep := .reachFloatInput) :
    Option (Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n) × Vec 𝕋 n) :=
  fm.linReachLoopAtFloat                                            -- at p.x, stored
    (Interval.point (fm.linPointFloat options.Δt R U).1).materialise.inf U options enlarge fuel R
    abstrerr maxError step

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
