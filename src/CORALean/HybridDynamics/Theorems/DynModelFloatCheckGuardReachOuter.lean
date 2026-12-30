module

public import CORALean.HybridDynamics.Theorems.CheckGuardReachSound

@[expose] public section

/-!
# What `global.checkGuardReach` evaluates, with no hypothesis left on the model

## Inputs
* `r` – Taylor precision
* `f` – expression trees of the flow
* `sys` – the system of these trees
* `alg` – abstraction algorithm
* `params` – reachability parameters
* `options` – reachability options
* `tol` – tolerance
* `a` – normal of the hyperplane
* `c` – center of the claimed enclosure
* `d` – offset of the hyperplane
* `G` – generators of the claimed enclosure

## Hypotheses
* `hsys` – the trees are the flow of `sys`
* `hrun` – the check accepts

## Conclusion
* every state on the hyperplane of a run from the start set is within `tol` of the enclosure
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic ContSet ContSetLike

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m p : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearSys.dynModelFloat_checkGuardReach_outer {r : ℕ} {f : Fin (n + 1) → DynExpr 𝕋}
    {sys : NonlinearSys (n + 1) m} (hsys : ∀ x u, sys.f x u = fun i => (f i).eval x u)
    {alg : NonlinearSys.LinReachAlg}
    {params : Reach.InputParams (Zonotope (Vec 𝕋 (n + 1))) (Zonotope (Vec 𝕋 m)) ℚ}
    {options : LinearSys.ReachFloatOptions 𝕋} {tol : ℚ} {a c : Fin (n + 1) → ℚ} {d : ℚ}
    {G : Fin p → Fin (n + 1) → ℚ}
    (hrun : (NonlinearSys.dynModelFloat r (n + 1) m f).checkGuardReach alg params options tol a d
      c G = some true) : -- --- CONCL ---
    ∀ {x : ℝ → Vec ℝ (n + 1)} {u : ℝ → Vec ℝ m} {y : ℝ → Vec ℝ sys.q},
      sys.IsTrajectory (S := ExactSet) (Set.Icc 0 ((params.tFinal : ℝ) - params.tStart))
        params.X₀.toSet params.U.toSet x u y →
      ∀ t ∈ Set.Icc 0 ((params.tFinal : ℝ) - params.tStart),
        (∑ j, (a j : ℝ) * x t j) = d →
        ∃ β : Fin p → ℝ, (∀ k, |β k| ≤ 1) ∧
          ∀ i, |x t i - ((c i : ℝ) + ∑ k, (G k i : ℝ) * β k)| ≤ tol := by -- --- PROOF ---
  exact (NonlinearSys.dynModelFloat_encloses hsys).checkGuardReach_sound hrun

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
