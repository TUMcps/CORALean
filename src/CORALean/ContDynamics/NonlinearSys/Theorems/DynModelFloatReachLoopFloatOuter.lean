module

public import CORALean.ContDynamics.NonlinearSys.Theorems.DynModelFloatEncloses
public import CORALean.ContDynamics.NonlinearSys.Theorems.ReachLoopFloatOuter

@[expose] public section

/-!
# The oracle's `reachLoopFloat` on dynamics trees encloses the real runs

What `nonlinearSys.reach` (`errorBound: "loop"`) evaluates, with no hypothesis left on the model:
`reachLoopFloat` on the model the oracle
builds from the request's trees (`dynModelFloat`), for trees of the proved fragment
(`DynExpr.IsSmooth`): every run over the horizon is, in each window, in that window's set, for the
system whose field is the trees' real value.
`dynModelFloat_encloses` discharges the `Encloses` hypothesis of `reachLoopFloat_outer`.

## Inputs
* `p` – the tuning of the elementary functions
* `f` – the tree of each component
* `sys` – the system the trees denote
* `params` – the initial set, input set and horizon
* `options` – the step size and the orders
* `enlarge` – the growth of the error guess
* `fuel` – the bound on the loop rounds
* `maxError` – the largest error accepted, if any
* `step` – the linear step used

## Hypotheses
* `hf` – every tree lies in the fragment
* `hsys` – the system's field is the trees' value

## Conclusion
* every run over the horizon is, in each window, in that window's set
-/

-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearSys.dynModelFloat_reachLoopFloat_outer {p : ℕ} {f : Fin n → DynExpr 𝕋}
    (hf : ∀ i, (f i).IsSmooth n m) {sys : NonlinearSys n m}
    (hsys : ∀ x u, sys.f x u = fun i => (f i).eval x u)
    {params : Reach.InputParams (Zonotope (Vec 𝕋 n)) (Zonotope (Vec 𝕋 m)) ℚ}
    {options : LinearSys.ReachFloatOptions 𝕋} {enlarge : 𝕋} {fuel : ℕ}
    {maxError : Option (Vec 𝕋 n)} {step : NonlinearSys.LinearStep} :
    ∀ Rs ∈ (NonlinearSys.dynModelFloat p n m f).reachLoopFloat params options enlarge fuel maxError
        step,
      ∃ N : ℕ, (N : ℝ) * toReal options.Δt = (params.tFinal : ℝ) - params.tStart ∧
        Rs.length = N ∧ ∀ {x : ℝ → Vec ℝ n} {u : ℝ → Vec ℝ m} {y : ℝ → Vec ℝ sys.q},
          sys.IsTrajectory (S := ExactSet)
            (Set.Icc 0 ((params.tFinal : ℝ) - params.tStart)) params.X₀.toSet
            params.U.toSet x u y →
          ∀ (k : ℕ) (hk : k < Rs.length), ∀ t ∈ Set.Icc ((k : ℝ) * toReal options.Δt)
            (((k : ℝ) + 1) * toReal options.Δt), x t ∈ Rs[k].toSet :=
  (NonlinearSys.dynModelFloat_encloses hf hsys).reachLoopFloat_outer

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
