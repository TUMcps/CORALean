module

public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExprEval
public import CORALean.ContSet.LevelSet.Real.LevelSet

@[expose] public section

/-!
# The level set of a list of trees

CORA.cpp's `LevelSet(eq, n, ops)`: the constraints `fᵢ(x) ⋈ᵢ 0`, each function a tree in the states
and each comparison one of `≤`, `<` and `=`.

## Inputs
* `n` – dimension
* `cs` – trees and their comparisons

## Output
* the level set
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `{x | ∀ i, fᵢ(x) ⋈ᵢ 0}`, `fᵢ` the value of the `i`-th tree. -/
noncomputable def LevelSet.ofTrees (n : ℕ) (cs : List (DynExpr 𝕋 × CORALean.Real.CompOp)) :
    CORALean.Real.LevelSet n :=
  ⟨cs.length, fun x i => cs[i].1.eval x (Fin.elim0 : Vec ℝ 0), fun i => cs[i].2⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
