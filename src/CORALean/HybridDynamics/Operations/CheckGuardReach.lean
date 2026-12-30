module

public import CORALean.ContDynamics.NonlinearSys.Operations.ReachAlgFloat
public import CORALean.HybridDynamics.Operations.CheckGuardCut

@[expose] public section

/-!
# `checkGuardReach`: a guard set against the proven reach sets of the flow into the guard

The proven `reachAlgFloat` encloses the flow from the start set; `checkGuardCut` then asks that
the claimed enclosure holds every point of its sets on the hyperplane, up to `tol`.

## Inputs
* `fm` – float Hessian model
* `alg` – abstraction algorithm
* `params` – reachability parameters
* `options` – reachability options
* `tol` – tolerance
* `a` – normal of the hyperplane
* `d` – its offset
* `c` – center of the claimed enclosure
* `G` – its generators

## Output
* whether it is accepted, or none if a step of the reach fails
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m p : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Whether the claimed enclosure holds the proven reach sets on the hyperplane. -/
def NonlinearSys.FloatHessModel.checkGuardReach
    (fm : NonlinearSys.FloatHessModel 𝕋 (n + 1) m) (alg : NonlinearSys.LinReachAlg)
    (params : Reach.InputParams (Zonotope (Vec 𝕋 (n + 1))) (Zonotope (Vec 𝕋 m)) ℚ)
    (options : LinearSys.ReachFloatOptions 𝕋) (tol : ℚ) (a : Fin (n + 1) → ℚ) (d : ℚ)
    (c : Fin (n + 1) → ℚ) (G : Fin p → Fin (n + 1) → ℚ) : Option Bool := do
  let Rs ← fm.reachAlgFloat alg params options                    -- the proven reach sets
  pure ((0 < ToRat.toRat options.Δt : Bool) && !Rs.isEmpty
    && HybridAutomaton.checkGuardCut tol a d c G Rs)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
