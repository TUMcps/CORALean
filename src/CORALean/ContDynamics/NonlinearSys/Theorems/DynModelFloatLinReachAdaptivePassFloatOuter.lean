module

public import CORALean.ContDynamics.NonlinearSys.Theorems.DynModelFloatEncloses
public import CORALean.ContDynamics.NonlinearSys.Theorems.LinReachAdaptivePassFloatOuter

@[expose] public section

/-!
# The oracle's `linReachAdaptivePassFloat` on dynamics trees encloses the real runs

What `nonlinearSys.linReachAdaptivePass` evaluates, with no hypothesis left on the model:
`linReachAdaptivePassFloat` on the model the oracle
builds from the request's trees (`dynModelFloat`), for trees of the proved fragment
(`DynExpr.IsSmooth`): every run over the pass is in the time-interval set, and at its end in the
end set, for the system whose field is the trees' real value.
`dynModelFloat_encloses` discharges the `Encloses` hypothesis of `linReachAdaptivePassFloat_outer`.

## Inputs
* `p` – the tuning of the elementary functions
* `f` – the tree of each component
* `sys` – the system the trees denote
* `κ` – the tensor order of the pass
* `U` – the input set
* `options` – the step size and the orders
* `enlarge` – the growth of the error guess
* `redFactor` – the reduction factor of the error
* `prec` – the precision of the error loop
* `fuel` – the bound on the loop rounds
* `R` – the start set of the step
* `errorAdm` – the admissible abstraction error
* `step` – the linear step used

## Hypotheses
* `hf` – every tree lies in the fragment
* `hsys` – the system's field is the trees' value

## Conclusion
* every run over the pass is in the time-interval set, and at its end in the end set
-/

-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic ContSet ContSetLike Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearSys.dynModelFloat_linReachAdaptivePassFloat_outer {p : ℕ} {f : Fin n → DynExpr 𝕋}
    (hf : ∀ i, (f i).IsSmooth n m) {sys : NonlinearSys n m}
    (hsys : ∀ x u, sys.f x u = fun i => (f i).eval x u)
    {κ : ℕ} {U : Zonotope (Vec 𝕋 m)}
    {options : LinearSys.ReachFloatOptions 𝕋} {enlarge redFactor : 𝕋} {prec fuel : ℕ}
    {R : Zonotope (Vec 𝕋 n)} {errorAdm : Vec 𝕋 n}
    {step : NonlinearSys.LinearStep} :
    ∀ P ∈ (NonlinearSys.dynModelFloat p n m f).linReachAdaptivePassFloat κ U options enlarge
        redFactor prec fuel R errorAdm step,
      0 < toReal options.Δt ∧ ∀ {x : ℝ → Vec ℝ n} {u : ℝ → Vec ℝ m} {y : ℝ → Vec ℝ sys.q},
        sys.IsTrajectory (S := ExactSet) (Set.Icc 0 (toReal options.Δt)) R.toSet U.toSet x u y →
        (∀ t ∈ Set.Icc 0 (toReal options.Δt), x t ∈ P.Rti.toSet) ∧
          x (toReal options.Δt) ∈ P.Rtp.toSet :=
  (NonlinearSys.dynModelFloat_encloses hf hsys).linReachAdaptivePassFloat_outer

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
