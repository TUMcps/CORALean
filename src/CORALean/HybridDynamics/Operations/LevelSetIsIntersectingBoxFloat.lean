module

public import CORALean.ContSet.LevelSet.Real.LevelSet
public import CORALean.HybridDynamics.Operations.LevelSetFunHanFloat

@[expose] public section

/-!
# `LevelSet.isIntersectingBoxFloat`: whether a level set may meet a box

CORA.cpp's `LevelSet::is_intersecting` on the box of the set: a constraint refutes a common point
if its range lies on the wrong side of zero, by more than the tolerance for `≤` and `=`. Only
`false` is certain.

## Inputs
* `p` – tuning of the elementary functions
* `tol` – tolerance
* `cs` – trees and their comparisons
* `B` – box

## Output
* `false` only if the box certainly has no point of the level set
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

/-- No constraint is certain to fail on the whole box. -/
def LevelSet.isIntersectingBoxFloat (p : ℕ) (tol : 𝕋)
    (cs : List (DynExpr 𝕋 × CORALean.Real.CompOp)) (B : Interval (Vec 𝕋 n)) : Bool :=
  cs.all fun c => match LevelSet.funHanFloat p c.1 B with
    | none => true                                                  -- off its domain
    | some r => match c.2 with
      | .le => !ltStrict tol (r.inf 0)
      | .lt => !le zero (r.inf 0)
      | .eq => !ltStrict tol (r.inf 0) && !ltStrict (r.sup 0) (neg tol)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
