module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprEncloseFloat
public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprIsRegularCheck
public import CORALean.ContSet.Interval.Float.Operations.Materialise

@[expose] public section

/-!
# `LevelSet.funHanFloat`: the values of a constraint over a box

CORA.cpp's `LevelSet::fun_han` at an interval: the interval extension of the tree. None unless the
tree is certified smooth on the box: outside of the domain of an operation there is no value.

## Inputs
* `p` – tuning of the elementary functions
* `f` – tree of the constraint
* `B` – box; a point is the box with equal ends

## Output
* the range, or none
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- An interval that holds `f(x)` for every `x` of the box. -/
def LevelSet.funHanFloat (p : ℕ) (f : DynExpr 𝕋) (B : Interval (Vec 𝕋 n)) :
    Option (Interval (Vec 𝕋 1)) :=
  let O : Interval (Vec 𝕋 0) := Interval.point Fin.elim0           -- a level set has no input
  if f.isRegularCheck p B O then some (f.encloseFloat p B O).materialise else none

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
