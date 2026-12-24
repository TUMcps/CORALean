module

public import CORALean.ContSet.LevelSet.Float.ExprLevelSet
public import CORALean.Global.ExprFloat

@[expose] public section

/-!
# The complement of a level set with one inequality

CORA.cpp's `LevelSet::complement`: `f ≤ 0` becomes `-f < 0`, and `f < 0` becomes `-f ≤ 0`; the
negation of an expression rounds nothing.

## Inputs
* `L` – a level set of expressions

## Output
* the complement, `none` for several constraints or an equality
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The set of the points outside of `L`. -/
def ExprLevelSet.complement (L : ExprLevelSet 𝕋) : Option (ExprLevelSet 𝕋) :=
  match L.constraints with
  | [(f, .le)] => some ⟨[(f.negFloat, .lt)]⟩
  | [(f, .lt)] => some ⟨[(f.negFloat, .le)]⟩
  | _ => none

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
