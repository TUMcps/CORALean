module

public import CORALean.ContDynamics.NonlinearSys.Operations.LinReachLoopFloat
public import CORALean.ContDynamics.NonlinearSys.Theorems.LinReachLoopAtFloatOuterOfLe

@[expose] public section

/-!
# One step of CORA's `linReach` with its error loop holds every shorter run of the real system

The step is `linReachLoopAtFloat` at the stored point of `linPointFloat`, and
`linReachLoopAtFloat_outer_of_le` holds for any point. No region is checked, and nothing beyond
`Encloses` is assumed.

## Inputs
* `fm` – float Hessian model
* `sys` – system
* `U` – input zonotope
* `options` – reachability options
* `enlarge` – enlargement of the error
* `fuel` – iteration bound
* `R` – start zonotope
* `abstrerr` – the last step's abstraction error
* `maxError` – largest admissible error, if any
* `step` – linear step

## Hypotheses
* `h` – model encloses system

## Conclusion
* a successful step encloses every run no longer than the step, and at its end one of its length
-/

-- Authors:       Claude Sonnet 5.5, Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic ContSet ContSetLike Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- A successful step has a positive width, and every run of `sys` on `[0, T]`, `T ≤ Δt`, from
`R` under inputs in `U` is in `R(τ)`, and in `R(t₁)` at `T = Δt`. -/
theorem NonlinearSys.FloatHessModel.Encloses.linReachLoopFloat_outer_of_le
    {fm : NonlinearSys.FloatHessModel 𝕋 n m} {sys : NonlinearSys n m} (h : fm.Encloses sys)
    {U : Zonotope (Vec 𝕋 m)} {options : LinearSys.ReachFloatOptions 𝕋} {enlarge : 𝕋} {fuel : ℕ}
    {R : Zonotope (Vec 𝕋 n)} {abstrerr : Vec 𝕋 n} {maxError : Option (Vec 𝕋 n)}
    {step : NonlinearSys.LinearStep} :
    ∀ Rτ Rt err, (Rτ, Rt, err) ∈ fm.linReachLoopFloat U options enlarge fuel R abstrerr maxError
        step →
      0 < toReal options.Δt ∧ ∀ {T : ℝ} {x : ℝ → Vec ℝ n} {u : ℝ → Vec ℝ m}
      {y : ℝ → Vec ℝ sys.q}, 0 ≤ T → T ≤ toReal options.Δt →
        sys.IsTrajectory (S := ExactSet) (Set.Icc 0 T) R.toSet U.toSet x u y →
        (∀ t ∈ Set.Icc 0 T, x t ∈ Rτ.toSet) ∧
          (T = toReal options.Δt → x T ∈ Rt.toSet) :=
  fun Rτ Rt err hP => h.linReachLoopAtFloat_outer_of_le Rτ Rt err hP

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
