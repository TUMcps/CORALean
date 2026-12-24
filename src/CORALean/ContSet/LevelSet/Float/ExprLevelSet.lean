module

public import CORALean.ContSet.LevelSet.Real.LevelSet
public import CORALean.Global.ExprEval

@[expose] public section

/-!
# A level set given by expressions

CORA.cpp's `LevelSet`: constraints `f ≤ 0`, `f < 0` or `f = 0` whose `f` are expression trees with
stored constants. A point meets them by the exact value of the trees.

## Inputs
* `𝕋` – the dtype of the constants

## Output
* the type of the level sets, and the points of one
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic

variable {𝕋 : Type}


-- ========================================  MAIN TYPE  ========================================= --

/-- Constraints `f ⋈ 0`, each an expression with its comparison. -/
structure ExprLevelSet (𝕋 : Type) where
  constraints : List (ExprData 𝕋 × Real.CompOp)

/-- The values of the variables at a point, zero beyond its coordinates. -/
def ExprLevelSet.env {n : ℕ} (x : Vec ℝ n) (i : ℕ) : ℝ := if h : i < n then x ⟨i, h⟩ else 0

/-- The points of `n` coordinates that meet every constraint. -/
def ExprLevelSet.toSet [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] (L : ExprLevelSet 𝕋) (n : ℕ) :
    Set (Vec ℝ n) :=
  {x | ∀ c ∈ L.constraints, c.2.holds (c.1.eval (env x))}

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
