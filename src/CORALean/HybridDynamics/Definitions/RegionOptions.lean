module

public import CORALean.ContSet.ZonoBundle.Float.ZonoBundle
public import CORALean.Global.Tensor
public import CORALean.HybridDynamics.Definitions.GuardMethod

@[expose] public section

/-!
# Options of the reach over polynomial zonotopes

`PolyStepMethod` is how a flow is stepped from a polynomial zonotope: linearized
(`linReachPolyLoopFloat`, CORA's `'lin'`), or polynomialized at the given step
(`linReachPolyAdaptivePassFloat`, CORA's `'poly'`). `RegionOptions` are the options of
`RegionAutomaton.reachFloat`, CORA's names in brackets.

## Inputs
* `Δt` – step of every location (`timeStep`)
* `η` – Taylor terms of a step (`taylorTerms`)
* `ρ` – order of the sets after a step (`zonotopeOrder`)
* `step` – how the flow is stepped (`alg`, `tensorOrder`)
* `enlarge` – enlargement of the abstraction error in its loop, CORA's `1.1`
* `rounds` – number of rounds of a step's error loop at most
* `p` – tuning of the elementary functions
* `k` – Newton steps of `pi`
* `roots` – bisections of a root
* `tol` – tolerance of a point on a level set
* `order` – order of equal exponent columns
* `tFinal` – final time
* `final` – locations whose entry is not followed (`finalLoc`)
* `checkFlow` – whether sets the flow does not carry through a guard are left out (`checkFlow`)
* `method` – intersection with a polytope guard (`guardIntersect`, `intervalMethod`)
* `basis` – bases of a crossing of a polytope guard (`enclose`)
* `fuel` – number of queue entries at most
* `split` – halvings of a window that its box does not keep from a guard, at most

## Output
* the options
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- How a flow is stepped: linearized at tensor order 2, or 3 with the orders of the error, or
polynomialized with a reduction factor and the steps of a root. -/
inductive NonlinearSys.PolyStepMethod (𝕋 : Type) where
  | lin (tensor3 : Option (ℕ × ℕ))
  | poly (redFactor : 𝕋) (rootSteps : ℕ)

/-- The options of `RegionAutomaton.reachFloat`. -/
structure RegionOptions (L 𝕋 : Type) [FloatOps 𝕋] (n : ℕ) where
  Δt : L → 𝕋
  η : ℕ
  ρ : ℕ
  step : NonlinearSys.PolyStepMethod 𝕋
  enlarge : 𝕋
  rounds : ℕ
  p : ℕ
  k : ℕ
  roots : ℕ
  tol : 𝕋
  order : ℕ → Array (Array ℕ) → Array ℕ
  tFinal : 𝕋
  final : L → Bool
  checkFlow : Bool
  method : GuardMethod
  basis : L → Option (Vec 𝕋 n) → List (ZonoBundle (Vec 𝕋 n)) → List (Mat 𝕋 n n)
  fuel : ℕ
  split : ℕ := 0

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
