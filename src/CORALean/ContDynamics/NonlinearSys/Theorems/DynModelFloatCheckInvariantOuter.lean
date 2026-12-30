module

public import CORALean.ContDynamics.NonlinearSys.Theorems.CheckInvariantSound
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynModelFloatEncloses

@[expose] public section

/-!
# The oracle's check of an invariant, for the model of the request's trees

What `global.checkInvariant` evaluates, with no hypothesis left on the model.

## Inputs
* `p` – the tuning of the elementary functions
* `f` – the tree of each component
* `sys` – the system the trees denote
* `alg` – abstraction algorithm
* `params` – reachability parameters
* `options` – reachability options
* `C` – rows of the invariant
* `d` – their offsets

## Hypotheses
* `hsys` – the system's field is the trees' value
* `hrun` – the check accepts

## Conclusion
* every run satisfies `C x(t) ≤ d` on the whole horizon
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic ContSet ContSetLike

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m k : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearSys.dynModelFloat_checkInvariant_outer {p : ℕ} {f : Fin n → DynExpr 𝕋}
    {sys : NonlinearSys n m} (hsys : ∀ x u, sys.f x u = fun i => (f i).eval x u)
    {alg : NonlinearSys.LinReachAlg}
    {params : Reach.InputParams (Zonotope (Vec 𝕋 n)) (Zonotope (Vec 𝕋 m)) ℚ}
    {options : LinearSys.ReachFloatOptions 𝕋} {C : Fin k → Fin n → ℚ} {d : Fin k → ℚ}
    (hrun : (NonlinearSys.dynModelFloat p n m f).checkInvariant alg params options C d
      = some true) : -- --- CONCL ---
    ∀ {x : ℝ → Vec ℝ n} {u : ℝ → Vec ℝ m} {y : ℝ → Vec ℝ sys.q},
      sys.IsTrajectory (S := ExactSet) (Set.Icc 0 ((params.tFinal : ℝ) - params.tStart))
        params.X₀.toSet params.U.toSet x u y →
      ∀ t ∈ Set.Icc 0 ((params.tFinal : ℝ) - params.tStart), ∀ i,
        (∑ j, (C i j : ℝ) * x t j) ≤ d i := by -- --- PROOF ---
  exact (NonlinearSys.dynModelFloat_encloses hsys).checkInvariant_sound hrun

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
