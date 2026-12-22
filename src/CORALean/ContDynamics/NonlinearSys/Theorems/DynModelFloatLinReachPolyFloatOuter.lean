module

public import CORALean.ContDynamics.NonlinearSys.Theorems.DynModelFloatEncloses
public import CORALean.ContDynamics.NonlinearSys.Theorems.LinReachPolyFloatOuter

@[expose] public section

/-!
# The oracle's `linReachPolyFloat` on dynamics trees encloses the real runs

What `nonlinearSys.linReachPoly` evaluates, with no hypothesis left on the model:
`linReachPolyFloat` on the model the oracle builds from the request's trees (`dynModelFloat`), for
every tree, `tan` and quotients of states included, since a box off their domain is refused: every
run over the step is in the time-interval set, and at its end in the end set, for the system whose
field is the trees' real value. `dynModelFloat_encloses` discharges the `Encloses` hypothesis of
`linReachPolyFloat_outer`.

## Inputs
* `p` – the tuning of the elementary functions
* `f` – the tree of each component
* `sys` – the system the trees denote
* `U` – the input set
* `options` – the step size and the orders
* `enlarge` – the growth of the error guess
* `fuel` – the bound on the loop rounds
* `R` – the start set of the step
* `abstrerr` – the error guess to start from
* `maxError` – the largest error accepted, if any
* `order` – the order of the generator columns
* `tensor3` – the orders of the error at tensor order 3, if any

## Hypotheses
* `hsys` – the system's field is the trees' value

## Conclusion
* every run over the step is in the time-interval set, and at its end in the end set
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic ContSet ContSetLike Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearSys.dynModelFloat_linReachPolyFloat_outer {p : ℕ} {f : Fin n → DynExpr 𝕋}
    {sys : NonlinearSys n m}
    (hsys : ∀ x u, sys.f x u = fun i => (f i).eval x u)
    {U : Zonotope (Vec 𝕋 m)} {options : LinearSys.ReachFloatOptions 𝕋} {enlarge : 𝕋} {fuel : ℕ}
    {R : PolyZonotope (Vec 𝕋 n)} {abstrerr : Vec 𝕋 n} {maxError : Option (Vec 𝕋 n)}
    {order : ℕ → Array (Array ℕ) → Array ℕ} {tensor3 : Option (ℕ × ℕ)} :
    ∀ S Rτ Rt, (S, Rτ, Rt) ∈ (NonlinearSys.dynModelFloat p n m f).linReachPolyFloat U options
        enlarge fuel R abstrerr
        maxError order tensor3 →
      0 < toReal options.Δt ∧ ∀ {x : ℝ → Vec ℝ n} {u : ℝ → Vec ℝ m} {y : ℝ → Vec ℝ sys.q},
        sys.IsTrajectory (S := ExactSet) (Set.Icc 0 (toReal options.Δt)) R.toSet U.toSet x u y →
        (∀ t ∈ Set.Icc 0 (toReal options.Δt), x t ∈ Rτ.1.toSet) ∧
          x (toReal options.Δt) ∈ Rt.1.toSet :=
  (NonlinearSys.dynModelFloat_encloses hsys).linReachPolyFloat_outer

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
