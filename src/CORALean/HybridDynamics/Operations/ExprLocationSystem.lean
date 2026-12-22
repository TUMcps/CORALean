module

public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExprEval
public import CORALean.ContDynamics.NonlinearSys.NonlinearSys
public import CORALean.HybridDynamics.Definitions.ExprAutomaton

@[expose] public section

/-!
# `ExprLocation.sys`

The nonlinear system `ẋ = f(x, u)` that the expressions of a location denote over the reals. The
float reach never runs it; it is what the theorems of `ExprAutomaton.reachSoundFloat` speak of.

## Inputs
* `ℓ` – location

## Output
* the nonlinear system
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {L 𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The system of a location's flow, its output the origin of `ℝ⁰`; noncomputable since it acts on
real states. -/
noncomputable def ExprLocation.sys (ℓ : ExprLocation L 𝕋 n) : NonlinearSys n ℓ.m where
  f x u i := (ℓ.f i).eval x u
  q := 0
  g _ _ := 0

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
