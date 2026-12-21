module

public import CORALean.ContDynamics.NonlinearSys.Theorems.DynModelFloatEncloses
public import CORALean.ContDynamics.NonlinearSys.Theorems.LinReachFloatOuter

@[expose] public section

/-!
# The oracle's `linReachFloat` on dynamics trees encloses the real runs

What `nonlinearSys.linReach` evaluates, with no hypothesis left on the model: `linReachFloat` on
the model the oracle
builds from the request's trees (`dynModelFloat`), for trees of the proved fragment
(`DynExpr.IsSmooth`): every run over the step is in the time-interval set, and at its end in the
end set, for the system whose field is the trees' real value.
`dynModelFloat_encloses` discharges the `Encloses` hypothesis of `linReachFloat_outer`.

## Inputs
* `p` – the tuning of the elementary functions
* `f` – the tree of each component
* `sys` – the system the trees denote
* `alg` – the abstraction-error bound used
* `U` – the input set
* `options` – the step size and the orders
* `R` – the start set of the step
* `step` – the linear step used

## Hypotheses
* `hf` – every tree lies in the fragment
* `hsys` – the system's field is the trees' value

## Conclusion
* every run over the step is in the time-interval set, and at its end in the end set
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

theorem NonlinearSys.dynModelFloat_linReachFloat_outer {p : ℕ} {f : Fin n → DynExpr 𝕋}
    (hf : ∀ i, (f i).IsSmooth n m) {sys : NonlinearSys n m}
    (hsys : ∀ x u, sys.f x u = fun i => (f i).eval x u)
    {alg : NonlinearSys.LinReachAlg} {U : Zonotope (Vec 𝕋 m)}
    {options : LinearSys.ReachFloatOptions 𝕋}
    {R : Zonotope (Vec 𝕋 n)} {step : NonlinearSys.LinearStep} :
    ∀ Rτ Rt, (Rτ, Rt) ∈ (NonlinearSys.dynModelFloat p n m f).linReachFloat alg U options R step →
      0 < toReal options.Δt ∧ ∀ {x : ℝ → Vec ℝ n} {u : ℝ → Vec ℝ m} {y : ℝ → Vec ℝ sys.q},
        sys.IsTrajectory (S := ExactSet) (Set.Icc 0 (toReal options.Δt))
          R.toSet U.toSet x u y →
        (∀ t ∈ Set.Icc 0 (toReal options.Δt), x t ∈ Rτ.toSet) ∧
          x (toReal options.Δt) ∈ Rt.toSet :=
  (NonlinearSys.dynModelFloat_encloses hf hsys).linReachFloat_outer

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
