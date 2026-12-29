module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprSameFunction
public import CORALean.ContSet.LevelSet.Real.LevelSet
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The constraints of a level set without a redundant one

CORA.cpp's `LevelSet::compact` without a tolerance: of a pair of constraints on one function, or on
`f` and `-f`, one is left, `1 ≤ 0` where no point meets both; more than two stay. The functions are
only taken as equal with a proof, so the points stay the same.

## Inputs
* `n` – dimension

## Output
* the constraints that are left
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   29-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open CORALean.Real (CompOp)
open SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- What is left of two comparisons of one function with zero, `none` if they exclude each other. -/
@[step_of LevelSet.compactTrees]
def LevelSet.step_both (a b : CompOp) : Option CompOp :=
  if a = b then some a
  else if a = .lt ∧ b = .eq ∨ a = .eq ∧ b = .lt then none
  else if a = .lt ∨ b = .lt then some .lt else some .eq


-- =====================================  MAIN DEFINITION  ====================================== --

def LevelSet.compactTrees (n : ℕ) : List (DynExpr 𝕋 × CompOp) → List (DynExpr 𝕋 × CompOp)
  | [(f, a), (g, b)] =>
    if f.sameFunction n 0 0 g then
      match step_both a b with
      | some op => [(f, op)]
      | none => [(.one, .le)]
    else if f.sameFunction n 0 0 (.neg g) then
      -- `f ≤ 0` and `-f ≤ 0`: zero, unless one of them is strict
      if a = .lt ∨ b = .lt then [(.one, .le)] else [(f, .eq)]
    else [(f, a), (g, b)]
  | cs => cs

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
