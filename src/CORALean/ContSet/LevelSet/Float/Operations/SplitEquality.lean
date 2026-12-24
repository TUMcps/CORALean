module

public import CORALean.ContSet.LevelSet.Float.ExprLevelSet

@[expose] public section

/-!
# The equalities and the inequalities of a level set

CORA.cpp's `LevelSet::split_equality`: the constraints with `=`, and the others, each in their
order.

## Inputs
* `L` – a level set of expressions

## Output
* the two level sets, one without constraints where there is none of its kind
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The equalities of `L` and its inequalities. -/
def ExprLevelSet.splitEquality (L : ExprLevelSet 𝕋) : ExprLevelSet 𝕋 × ExprLevelSet 𝕋 :=
  (⟨L.constraints.filter fun c => decide (c.2 = .eq)⟩,
    ⟨L.constraints.filter fun c => !decide (c.2 = .eq)⟩)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
