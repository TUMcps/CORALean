module

public import CORALean.ContSet.LevelSet.Float.ExprLevelSet
public import CORALean.Global.ExprSubstituteFloat
public import CORALean.Global.StepOf

@[expose] public section

/-!
# A level set in a space of more dimensions

CORA.cpp's `LevelSet::lift`: variable `j` is renamed to `dims j`, the trees rebuilt by their
operators; the other coordinates are free.

## Inputs
* `L` – a level set of expressions
* `dims` – the new number of each variable

## Output
* the lifted set, or why a tree is refused
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The constraint `c` with its variables renamed. -/
@[step_of ExprLevelSet.lift]
def ExprLevelSet.step_rename (dims : List ℕ) (c : ExprData 𝕋 × Real.CompOp) :
    Except String (ExprData 𝕋 × Real.CompOp) := do
  pure (← c.1.substituteFloat (dims.map .var), c.2)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `L` on the coordinates `dims` of a larger space. -/
def ExprLevelSet.lift (L : ExprLevelSet 𝕋) (dims : List ℕ) : Except String (ExprLevelSet 𝕋) := do
  pure ⟨← L.constraints.mapM (ExprLevelSet.step_rename dims)⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
