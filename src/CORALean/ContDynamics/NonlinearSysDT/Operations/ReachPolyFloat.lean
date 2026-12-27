module

public import CORALean.ContDynamics.NonlinearSysDT.Operations.LinReachPolyFloat

@[expose] public section

/-!
# The reachable sets of a nonlinear discrete-time system over polynomial zonotopes, in floats

CORA's `nonlinearSysDT/reach` in CORA.cpp's order: `linReachPolyFloat` step after step, each from
the result of the one before. The inputs may change from step to step, as a given trajectory of
inputs and the outputs of a `nonlinearARX` need it.

## Inputs
* `fm` – float model with third derivatives
* `κ` – tensor order
* `oe` – order the deviations are reduced to for the quadratic map
* `ρ` – order of the reachable sets
* `order` – the order of equal exponent columns (CORA's hash order)
* `U` – the inputs at each time point

## Output
* the states after each step with the error of the step, none if a step fails
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The results of `N` steps from the states `R` at the time point `k`. -/
def NonlinearSysDT.reachPolyFloat (fm : NonlinearSys.FloatThirdModel 𝕋 n m) (κ oe ρ : ℕ)
    (order : ℕ → Array (Array ℕ) → Array ℕ)
    (U : ℕ → Zonotope (Vec 𝕋 m)) : ℕ → ℕ → PolyZonotope (Vec 𝕋 n) →
    Option (List ((PolyZonotope (Vec 𝕋 n) × List ℕ) × Zonotope (Vec 𝕋 n)))
  | 0, _, _ => some []
  | N + 1, k, R => do
    let S ← NonlinearSysDT.linReachPolyFloat fm κ oe ρ order (U k) R              -- one step
    let Rs ← NonlinearSysDT.reachPolyFloat fm κ oe ρ order U N (k + 1) S.1.1  -- the rest
    pure (S :: Rs)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
