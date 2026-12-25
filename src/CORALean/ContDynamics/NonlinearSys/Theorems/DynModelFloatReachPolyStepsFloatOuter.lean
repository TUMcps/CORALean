module

public import CORALean.ContDynamics.NonlinearSys.Theorems.DynModelFloatEncloses
public import CORALean.ContDynamics.NonlinearSys.Theorems.ReachPolyStepsFloatOuter

@[expose] public section

/-!
# The oracle's `reachPolyStepsFloat` on dynamics trees encloses the real runs

What `nonlinearSys.reachPoly` evaluates, with no hypothesis left on the model: the model the
oracle builds from the request's trees (`dynModelFloat`) encloses their system
(`dynModelFloat_encloses`), so `reachPolyStepsFloat_outer` applies.

## Inputs
* `p` – the tuning of the elementary functions
* `f` – the tree of each component
* `sys` – the system the trees denote
* `U` – the input set
* `options` – the step size and the orders
* `enlarge` – the growth of the error guess
* `fuel` – the bound on the loop rounds
* `maxError` – the largest error accepted, if any
* `order` – the order of the generator columns
* `tensor3` – the orders of the error at tensor order 3, if any

## Hypotheses
* `hsys` – the system's field is the trees' value

## Conclusion
* a run from the start set lies in each step's set over the step and in its end set; there are as
  many steps as asked for
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       25-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearSys.dynModelFloat_reachPolyStepsFloat_outer {p : ℕ} {f : Fin n → DynExpr 𝕋}
    {sys : NonlinearSys n m} (hsys : ∀ x u, sys.f x u = fun i => (f i).eval x u)
    {U : Zonotope (Vec 𝕋 m)} {options : LinearSys.ReachFloatOptions 𝕋} {enlarge : 𝕋} {fuel : ℕ}
    {maxError : Option (Vec 𝕋 n)} {order : ℕ → Array (Array ℕ) → Array ℕ}
    {tensor3 : Option (ℕ × ℕ)} :
    ∀ (k : ℕ) {reduce : Bool} {R : PolyZonotope (Vec 𝕋 n)} {abstrerr : Vec 𝕋 n}
      {ss : List (NonlinearSys.PolyReachStep 𝕋 n)},
      (NonlinearSys.dynModelFloat p n m f).reachPolyStepsFloat U
          options enlarge fuel maxError order tensor3 reduce k R abstrerr
          = some ss →
      ss.length = k ∧ ∀ {x : ℝ → Vec ℝ n} {u : ℝ → Vec ℝ m} {y : ℝ → Vec ℝ sys.q},
        sys.IsTrajectory (S := ExactSet) (Set.Icc 0 (k * toReal options.Δt)) R.toSet U.toSet
          x u y →
        ∀ (j : ℕ) (hj : j < ss.length),
          (∀ t ∈ Set.Icc (j * toReal options.Δt) ((j + 1) * toReal options.Δt),
            x t ∈ ss[j].Rτ.toSet) ∧
            x ((j + 1) * toReal options.Δt) ∈ ss[j].R.toSet :=
  (NonlinearSys.dynModelFloat_encloses hsys).reachPolyStepsFloat_outer

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
