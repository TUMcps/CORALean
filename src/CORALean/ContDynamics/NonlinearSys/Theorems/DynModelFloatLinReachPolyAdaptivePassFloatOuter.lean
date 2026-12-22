module

public import CORALean.ContDynamics.NonlinearSys.Theorems.DynModelFloatEncloses
public import CORALean.ContDynamics.NonlinearSys.Theorems.LinReachPolyAdaptivePassFloatOuter

@[expose] public section

/-!
# The oracle's `linReachPolyAdaptivePassFloat` on dynamics trees encloses the real runs

What `nonlinearSys.linReachPolyAdaptivePass` evaluates, with no hypothesis left on the model:
`linReachPolyAdaptivePassFloat` on the model the oracle builds from the request's trees
(`dynModelFloat`), for every tree, `tan` and quotients of states included, since a box off their
domain is refused: every run over the pass is in the time-interval set, and at its end in the end
set, for the system whose field is the trees' real value. `dynModelFloat_encloses` discharges the
`Encloses` hypothesis of `linReachPolyAdaptivePassFloat_outer`.

## Inputs
* `p` – the tuning of the elementary functions
* `f` – the tree of each component
* `sys` – the system the trees denote
* `U` – the input set
* `options` – the step size and the orders
* `enlarge` – the growth of the error guess
* `redFactor` – the reduction factor of the error
* `prec` – the precision of the error loop
* `fuel` – the bound on the loop rounds
* `R` – the start set of the step
* `errorAdm` – the admissible abstraction error

## Hypotheses
* `hsys` – the system's field is the trees' value

## Conclusion
* every run over the pass is in the time-interval set, and at its end in the end set
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic ContSet ContSetLike Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearSys.dynModelFloat_linReachPolyAdaptivePassFloat_outer {p : ℕ}
    {f : Fin n → DynExpr 𝕋} {sys : NonlinearSys n m}
    (hsys : ∀ x u, sys.f x u = fun i => (f i).eval x u)
    {U : Zonotope (Vec 𝕋 m)}
    {options : LinearSys.ReachFloatOptions 𝕋} {enlarge redFactor : 𝕋} {prec fuel : ℕ}
    {R : PolyZonotope (Vec 𝕋 n)} {errorAdm : Vec 𝕋 n} :
    ∀ P ∈ (NonlinearSys.dynModelFloat p n m f).linReachPolyAdaptivePassFloat U options enlarge
        redFactor prec fuel R errorAdm,
      0 < toReal options.Δt ∧ ∀ {x : ℝ → Vec ℝ n} {u : ℝ → Vec ℝ m} {y : ℝ → Vec ℝ sys.q},
        sys.IsTrajectory (S := ExactSet) (Set.Icc 0 (toReal options.Δt)) R.toSet U.toSet x u y →
        (∀ t ∈ Set.Icc 0 (toReal options.Δt), x t ∈ P.Rti.toSet) ∧
          x (toReal options.Δt) ∈ P.Rtp.toSet :=
  (NonlinearSys.dynModelFloat_encloses hsys).linReachPolyAdaptivePassFloat_outer

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
