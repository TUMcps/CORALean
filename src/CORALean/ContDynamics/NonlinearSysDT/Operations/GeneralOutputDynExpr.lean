module

public import CORALean.ContDynamics.NonlinearSysDT.Operations.ComputeGOFloat
public import CORALean.ContDynamics.NonlinearSysDT.Operations.FloatJacModelOfDynExpr
public import CORALean.ContDynamics.NonlinearSysDT.Operations.IsRegularOn

@[expose] public section

/-!
# `NonlinearSysDT.generalOutputDynExpr`

CORA's `nonlinearSysDT/computeGO` for a system given as trees: `computeGOFloat` with the boxes of
the trees and of their derivative trees, accepted where all of them are certified smooth on the
boxes of the nominal run.

## Inputs
* `κ` – tuning of the interval functions
* `f` – trees of the field
* `g` – trees of the output
* `x₀` – initial state
* `u` – input signal
* `K` – number of time points

## Output
* interval parameters, if every tree is certified
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m r : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The general output model along the nominal run of the trees, none if a tree is not certified
smooth on the boxes of the run. -/
def NonlinearSysDT.generalOutputDynExpr [ToRat 𝕋] (κ : ℕ) (f : Fin n → DynExpr 𝕋)
    (g : Fin r → DynExpr 𝕋) (x₀ : Vec 𝕋 n) (u : ℕ → Vec 𝕋 m) (K : ℕ) :
    Option (NonlinearSysDT.GOFloat 𝕋 n m r) :=
  let F := NonlinearSysDT.computeGOFloat (.ofDynExpr κ f) (.ofDynExpr κ g) x₀ u
  if (List.range K).all fun k => NonlinearSysDT.isRegularOn κ f (F.x k) (Interval.point (u k))
      && NonlinearSysDT.isRegularOn κ g (F.x k) (Interval.point (u k)) then some F else none

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
