module

public import CORALean.ContSet.LevelSet.Real.LevelSet
public import CORALean.HybridDynamics.Operations.LevelSetFunHanFloat

@[expose] public section

/-!
# `LevelSet.containsBoxFloat`: whether a level set certainly holds a box

CORA.cpp's `LevelSet::contains` at tolerance zero, for an interval and, with equal ends, for a
point: the range of every constraint lies on the right side of zero, both of its ends are zero for
`=`. A tolerance above zero would admit points outside of the set. Only `true` is certain.

## Inputs
* `p` – tuning of the elementary functions
* `cs` – trees and their comparisons
* `B` – box

## Output
* whether the box certainly lies in the level set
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

/-- Every constraint certainly holds on the whole box. -/
def LevelSet.containsBoxFloat (p : ℕ) (cs : List (DynExpr 𝕋 × CORALean.Real.CompOp))
    (B : Interval (Vec 𝕋 n)) : Bool :=
  cs.all fun c => match LevelSet.funHanFloat p c.1 B with
    | none => false                                                 -- off its domain
    | some r => match c.2 with
      | .le => le (r.sup 0) zero
      | .lt => ltStrict (r.sup 0) zero
      | .eq => le (r.sup 0) zero && le zero (r.inf 0)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
